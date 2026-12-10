/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.ConnectedSet.Traversal.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Axioms
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.ConnectedSet.RungChoices
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.EnlargeStrip
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Counting
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Two choices of rungs with different traversals

Let `F` be the vertex set of a path from `f₁` to `fn`, and suppose every choice of rungs is broad
and every broad choice has exactly one traversal. This file shows that two choices of rungs have
different traversals. Suppose all choices have the same traversal `ij`. Let `A₁` be `N i` minus `S i
j`, and let `A₂` be `N j` minus `S i j`. Choosing rungs through one vertex at a time shows three
things: the attachments of `F` outside `S i j` are exactly `A₁ ∪ A₂`, the vertex `f₁` is complete to
`A₁` and `fn` is complete to `A₂`, and there are no other edges from `F` to `A₁ ∪ A₂`. Then adding
`f₁` to `N i`, `fn` to `N j` and `F` to `S i j` gives a larger strip system, against maximality. The
same enlargement works when `f₁ = fn`.

## Main results

* `hasDifferentTraversals_of_maximal`: two choices with different traversals

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V U : Type*}

/-! ## Two small combinatorial facts -/

/-- In a 3-connected graph every vertex has a neighbour different from any prescribed vertex. -/
theorem exists_adj_ne [Finite U] {J : SimpleGraph U} (hJ : IsKConnected J 3) (a b : U) :
    ∃ w : U, J.Adj a w ∧ w ≠ b := by
  have := Fintype.ofFinite U
  classical
  have h3 : 3 ≤ (J.neighborSet a).ncard :=
    three_le_degree_of_three_connected J hJ a
  by_contra hc
  push Not at hc
  have hsub : J.neighborSet a ⊆ ({b} : Set U) := by
    intro w hw
    exact Set.mem_singleton_iff.mpr (hc w hw)
  have hle : (J.neighborSet a).ncard ≤ ({b} : Set U).ncard :=
    Set.ncard_le_ncard hsub (Set.finite_singleton b)
  rw [Set.ncard_singleton] at hle
  omega

/-- `[a,b,p,q]` has no repeated entry as soon as the four pairwise distinctions that are not
already forced by `a ≠ b` and `p ≠ q` hold. -/
private theorem nodup_four {a b p q : U} (hab : a ≠ b) (hpq : p ≠ q)
    (h1 : a ≠ p) (h2 : a ≠ q) (h3 : b ≠ p) (h4 : b ≠ q) : [a, b, p, q].Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, and_true,
    not_or]
  tauto

/-! ## Reading off the traversal at one rung -/

section Traversal

variable {G : SimpleGraph V} {J : SimpleGraph U} {S : U → U → Set V} {N : U → Set V}
  {F : Set V} {f₁ fn : V} {R : U → U → List V} {p q : U}

/-- If the traversal of the choice `R` is `pq` and the edge `ab` is different from `pq`, then any
vertex of the rung `R_ab` that has a neighbour in `F` is the end of that rung in `N_p` (and its
only neighbour in `F` is `f₁`) or the end in `N_q` (and its only neighbour in `F` is `f_n`). -/
private theorem attachment_of_traversal
    (hR : RungChoice G J S N R) (htrav : IsTraversal G J N F f₁ fn R p q)
    {a b : U} (hab : J.Adj a b) (hne : s(a, b) ≠ s(p, q))
    {x f : V} (hx : x ∈ R a b) (hf : f ∈ F) (hadj : G.Adj x f) :
    (x ∈ N p ∧ f = f₁) ∨ (x ∈ N q ∧ f = fn) := by
  classical
  obtain ⟨hpq, hbullet1, hbullet2, hbullet3⟩ := htrav
  -- The rung of the reversed pair has the same vertex set.
  have hrev : ∀ c d : U, J.Adj c d → ∀ z : V, z ∈ R c d → z ∈ R d c := by
    intro c d hcd z hz
    rw [hR.2 c d hcd, List.mem_reverse]
    exact hz
  -- The first bullet, applied at a neighbour `w ≠ q` of `p`.
  have hcase1 : ∀ w : U, w ≠ q → J.Adj p w → x ∈ R p w → (x ∈ N p ∧ f = f₁) := by
    intro w hwq hpw hxw
    obtain ⟨r, hrR, hrN, -, -, -, huniq⟩ := hbullet1 w hwq hpw
    obtain ⟨hxr, hfr⟩ := huniq x hxw f hf hadj
    exact ⟨hxr ▸ hrN, hfr⟩
  have hcase2 : ∀ w : U, w ≠ p → J.Adj q w → x ∈ R q w → (x ∈ N q ∧ f = fn) := by
    intro w hwp hqw hxw
    obtain ⟨r, hrR, hrN, -, -, -, huniq⟩ := hbullet2 w hwp hqw
    obtain ⟨hxr, hfr⟩ := huniq x hxw f hf hadj
    exact ⟨hxr ▸ hrN, hfr⟩
  by_cases hap : a = p
  · subst hap
    have hbq : b ≠ q := by
      intro h; exact hne (by rw [h])
    exact Or.inl (hcase1 b hbq hab hx)
  · by_cases haq : a = q
    · subst haq
      have hbp : b ≠ p := by
        intro h; exact hne (by rw [h, Sym2.eq_swap])
      exact Or.inr (hcase2 b hbp hab hx)
    · by_cases hbp : b = p
      · subst hbp
        have haq' : a ≠ q := haq
        exact Or.inl (hcase1 a haq' hab.symm (hrev a b hab x hx))
      · by_cases hbq : b = q
        · subst hbq
          exact Or.inr (hcase2 a hap hab.symm (hrev a b hab x hx))
        · -- the two edges are disjoint: the third bullet forbids the edge `xf`
          exfalso
          have hnd : [a, b, p, q].Nodup := nodup_four hab.ne hpq.ne hap haq hbp hbq
          exact hbullet3 a b hab hnd hx hf hadj

end Traversal

/-! ## Two consequences of unique traversals and broad choices, used by the enlargement -/

section Main

variable [Fintype V] [DecidableEq V] [Fintype U]
variable {G : SimpleGraph V} {J : SimpleGraph U} {S : U → U → Set V} {N : U → Set V}

omit [Fintype V] [DecidableEq V] [Fintype U] in
/-- A `uv`-rung has at most one vertex in `N u`. -/
theorem eq_of_mem_rung_of_mem_N {u v : U} {Q : List V} (hQ : IsUVRung G J S N u v Q)
    {x y : V} (hx : x ∈ Q) (hxN : x ∈ N u) (hy : y ∈ Q) (hyN : y ∈ N u) : x = y := by
  obtain ⟨s, -, -, -, huniq⟩ := exists_rung_head hQ
  rw [huniq x hx hxN, huniq y hy hyN]

omit [Fintype U] [Fintype V] [DecidableEq V] in
/-- A choice of rungs whose rung for `ab` passes through a given vertex `x` of `S a b`. -/
private theorem exists_choice_through [Finite U] (hSN : IsJStripSystem G J S N)
    {a b : U} (hab : J.Adj a b) {x : V} (hx : x ∈ S a b) :
    ∃ R : U → U → List V, RungChoice G J S N R ∧ x ∈ R a b := by
  have := Fintype.ofFinite U
  classical
  obtain ⟨R, hR, hRsymm, hmeet⟩ :=
    exists_rung_family_meeting hSN ({x} : Set V)
  obtain ⟨z, hzD, hzR⟩ := hmeet a b hab ⟨x, rfl, hx⟩
  rw [Set.mem_singleton_iff] at hzD
  exact ⟨R, ⟨hR, hRsymm⟩, hzD ▸ hzR⟩

omit [Fintype U] [Fintype V] [DecidableEq V] in
/-- The same with two prescribed vertices on two different edges. -/
private theorem exists_choice_through_two [Finite U] (hSN : IsJStripSystem G J S N)
    {a b c d : U} (hab : J.Adj a b) (hcd : J.Adj c d) (hne : s(a, b) ≠ s(c, d))
    {x y : V} (hx : x ∈ S a b) (hy : y ∈ S c d) :
    ∃ R : U → U → List V, RungChoice G J S N R ∧ x ∈ R a b ∧ y ∈ R c d := by
  have := Fintype.ofFinite U
  classical
  obtain ⟨R, hR, hRsymm, hmeet⟩ :=
    exists_rung_family_meeting hSN
        ({x, y} : Set V)
  refine ⟨R, ⟨hR, hRsymm⟩, ?_, ?_⟩
  · obtain ⟨z, hzD, hzR⟩ := hmeet a b hab ⟨x, by simp, hx⟩
    have hzS : z ∈ S a b := rung_subset_strip (hR a b hab) z hzR
    rcases hzD with hz | hz
    · exact hz ▸ hzR
    · exact absurd (edge_eq_of_mem_strips hSN hab hcd (hz ▸ hzS) hy) hne
  · obtain ⟨z, hzD, hzR⟩ := hmeet c d hcd ⟨y, by simp, hy⟩
    have hzS : z ∈ S c d := rung_subset_strip (hR c d hcd) z hzR
    rcases hzD with hz | hz
    · exact absurd (edge_eq_of_mem_strips hSN hab hcd hx (hz ▸ hzS)) hne
    · exact hz ▸ hzR

variable {F : Set V} {f₁ fn : V} {i j : U}

omit [Fintype U] [DecidableEq V] [Fintype V] in
/-- The orientation of the traversal. The vertex `x₁` is adjacent to exactly one of `f₁` and `fn`,
and this fixes which end of the path is at `N i`. If all choices have the same traversal edge, a
choice whose traversal is the reversed pair `ji` forces `f₁ = fn`, and then the two orientations
say the same thing. -/
private theorem orientation [Finite U] [Finite V] (hSN : IsJStripSystem G J S N)
    (hJ : IsKConnected J 3)
    (hfn : fn ∈ F)
    (hbroadUnique : ∀ R : U → U → List V,
      BroadChoice G J S N (attachments G F (stripSystemVertices J S)) R →
      HasUniqueTraversal G J N F f₁ fn R)
    (hallBroad : ∀ R : U → U → List V, RungChoice G J S N R →
      BroadChoice G J S N (attachments G F (stripSystemVertices J S)) R)
    {R₀ : U → U → List V} (hR₀ : RungChoice G J S N R₀)
    (htrav₀ : IsTraversal G J N F f₁ fn R₀ i j)
    (hsame : ∀ (R : U → U → List V) (p q : U), RungChoice G J S N R →
      IsTraversal G J N F f₁ fn R p q → s(p, q) = s(i, j))
    {R : U → U → List V} {p q : U} (hR : RungChoice G J S N R)
    (htrav : IsTraversal G J N F f₁ fn R p q) :
    (p = i ∧ q = j) ∨ (p = j ∧ q = i ∧ f₁ = fn) := by
  have := Fintype.ofFinite U
  have := Fintype.ofFinite V
  classical
  have hij : J.Adj i j := htrav₀.1
  rcases Sym2.eq_iff.mp (hsame R p q hR htrav) with ⟨hpi, hqj⟩ | ⟨hpj, hqi⟩
  · exact Or.inl ⟨hpi, hqj⟩
  · refine Or.inr ⟨hpj, hqi, ?_⟩
    rw [hpj, hqi] at htrav
    -- `p = j`, `q = i`: we produce a choice of rungs sharing one rung with `R₀` at `i` and one
    -- rung with `R` at `j`, and use the uniqueness of its traversal twice.
    obtain ⟨w, hiw, hwj⟩ := exists_adj_ne hJ i j
    obtain ⟨w', hjw', hw'i⟩ := exists_adj_ne hJ j i
    obtain ⟨y, hyR₀, hyS, hyN, -⟩ :=
      exists_rung_head (hR₀.1 i w hiw)
    obtain ⟨y', hy'R, hy'S, hy'N, -⟩ :=
      exists_rung_head (hR.1 j w' hjw')
    have hedgene : s(i, w) ≠ s(j, w') := by
      intro h
      rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact hij.ne h1
      · exact hw'i h1.symm
    obtain ⟨R₃, hR₃, hyR₃, hy'R₃⟩ :=
      exists_choice_through_two hSN hiw hjw' hedgene hyS hy'S
    obtain ⟨p₃, q₃, htrav₃, -⟩ := hbroadUnique R₃ (hallBroad R₃ hR₃)
    rcases Sym2.eq_iff.mp (hsame R₃ p₃ q₃ hR₃ htrav₃) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rw [h1, h2] at htrav₃
    · -- the traversal of `R₃` is `(i,j)`: compare its second bullet at `w'` with the first
      -- bullet of `R` at `w'`
      obtain ⟨-, -, htr3B, -⟩ := htrav₃
      obtain ⟨-, htrA, -, -⟩ := htrav
      obtain ⟨r, hrR₃, hrN, -, -, hadjr, -⟩ := htr3B w' hw'i hjw'
      have hry : r = y' := eq_of_mem_rung_of_mem_N (hR₃.1 j w' hjw') hrR₃ hrN hy'R₃ hy'N
      subst hry
      obtain ⟨r', hr'R, hr'N, -, -, -, huniq⟩ := htrA w' hw'i hjw'
      exact ((huniq r hy'R fn hfn hadjr).2).symm
    · -- the traversal of `R₃` is `(j,i)`: compare its second bullet at `w` with the first
      -- bullet of `R₀` at `w`
      obtain ⟨-, -, htr3B, -⟩ := htrav₃
      obtain ⟨-, htr0A, -, -⟩ := htrav₀
      obtain ⟨r, hrR₃, hrN, -, -, hadjr, -⟩ := htr3B w hwj hiw
      have hry : r = y := eq_of_mem_rung_of_mem_N (hR₃.1 i w hiw) hrR₃ hrN hyR₃ hyN
      subst hry
      obtain ⟨r', hr'R, hr'N, -, -, -, huniq⟩ := htr0A w hwj hiw
      exact ((huniq r hyR₀ fn hfn hadjr).2).symm

omit [Fintype U] [DecidableEq V] [Fintype V] in
/-- Every attachment of `F` outside the strip `S_ij` is an end in `N_i` of a rung whose only
neighbour in `F` is `f₁`, or an end in `N_j` of a rung whose only neighbour in `F` is `f_n`. -/
private theorem attachment_dichotomy [Finite U] [Finite V] (hSN : IsJStripSystem G J S N)
    (hJ : IsKConnected J 3)
    (hfn : fn ∈ F)
    (hbroadUnique : ∀ R : U → U → List V,
      BroadChoice G J S N (attachments G F (stripSystemVertices J S)) R →
      HasUniqueTraversal G J N F f₁ fn R)
    (hallBroad : ∀ R : U → U → List V, RungChoice G J S N R →
      BroadChoice G J S N (attachments G F (stripSystemVertices J S)) R)
    {R₀ : U → U → List V} (hR₀ : RungChoice G J S N R₀)
    (htrav₀ : IsTraversal G J N F f₁ fn R₀ i j)
    (hsame : ∀ (R : U → U → List V) (p q : U), RungChoice G J S N R →
      IsTraversal G J N F f₁ fn R p q → s(p, q) = s(i, j))
    {x : V} (hxV : x ∈ stripSystemVertices J S) (hxS : x ∉ S i j)
    {f : V} (hf : f ∈ F) (hadj : G.Adj x f) :
    (x ∈ N i ∧ f = f₁) ∨ (x ∈ N j ∧ f = fn) := by
  have := Fintype.ofFinite U
  have := Fintype.ofFinite V
  classical
  have hij : J.Adj i j := htrav₀.1
  obtain ⟨a, b, hab, hxab⟩ : ∃ a b : U, J.Adj a b ∧ x ∈ S a b := by
    simp only [stripSystemVertices, Set.mem_iUnion] at hxV
    obtain ⟨a, b, hab, hx⟩ := hxV
    exact ⟨a, b, hab, hx⟩
  have hedgene : s(a, b) ≠ s(i, j) := by
    intro h
    refine hxS ?_
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hxab
    · rw [strip_symm hSN hab] at hxab
      exact hxab
  obtain ⟨R, hR, hxR⟩ := exists_choice_through hSN hab hxab
  obtain ⟨p, q, htrav, -⟩ := hbroadUnique R (hallBroad R hR)
  have hpq := orientation hSN hJ hfn hbroadUnique hallBroad hR₀ htrav₀ hsame hR htrav
  have hedgene' : s(a, b) ≠ s(p, q) := by
    rw [hsame R p q hR htrav]; exact hedgene
  have hkey := attachment_of_traversal hR htrav hab hedgene' hxR hf hadj
  rcases hpq with ⟨hpi, hqj⟩ | ⟨hpj, hqi, heq⟩
  · rw [hpi, hqj] at hkey
    exact hkey
  · rw [hpj, hqi] at hkey
    rcases hkey with ⟨hxN, hfe⟩ | ⟨hxN, hfe⟩
    · exact Or.inr ⟨hxN, hfe.trans heq⟩
    · exact Or.inl ⟨hxN, hfe.trans heq.symm⟩

omit [Fintype U] [DecidableEq V] [Fintype V] in
private theorem rung_end_adj_left [Finite U] [Finite V] (hSN : IsJStripSystem G J S N)
    (hJ : IsKConnected J 3)
    (hfn : fn ∈ F)
    (hbroadUnique : ∀ R : U → U → List V,
      BroadChoice G J S N (attachments G F (stripSystemVertices J S)) R →
      HasUniqueTraversal G J N F f₁ fn R)
    (hallBroad : ∀ R : U → U → List V, RungChoice G J S N R →
      BroadChoice G J S N (attachments G F (stripSystemVertices J S)) R)
    {R₀ : U → U → List V} (hR₀ : RungChoice G J S N R₀)
    (htrav₀ : IsTraversal G J N F f₁ fn R₀ i j)
    (hsame : ∀ (R : U → U → List V) (p q : U), RungChoice G J S N R →
      IsTraversal G J N F f₁ fn R p q → s(p, q) = s(i, j))
    {w : U} (hiw : J.Adj i w) (hwj : w ≠ j) {y : V} (hyN : y ∈ N i) (hyS : y ∈ S i w) :
    G.Adj y f₁ := by
  have := Fintype.ofFinite U
  have := Fintype.ofFinite V
  classical
  obtain ⟨R, hR, hyR⟩ := exists_choice_through hSN hiw hyS
  obtain ⟨p, q, htrav, -⟩ := hbroadUnique R (hallBroad R hR)
  rcases orientation hSN hJ hfn hbroadUnique hallBroad hR₀ htrav₀ hsame hR htrav with
    ⟨hpi, hqj⟩ | ⟨hpj, hqi, heq⟩
  · rw [hpi, hqj] at htrav
    obtain ⟨r, hrR, hrN, -, -, hadjr, -⟩ := htrav.2.1 w hwj hiw
    have : r = y := eq_of_mem_rung_of_mem_N (hR.1 i w hiw) hrR hrN hyR hyN
    exact this ▸ hadjr
  · rw [hpj, hqi] at htrav
    obtain ⟨-, -, htrB, -⟩ := htrav
    obtain ⟨r, hrR, hrN, -, -, hadjr, -⟩ := htrB w hwj hiw
    have : r = y := eq_of_mem_rung_of_mem_N (hR.1 i w hiw) hrR hrN hyR hyN
    rw [← this, heq]
    exact hadjr

omit [Fintype U] [DecidableEq V] [Fintype V] in
private theorem rung_end_adj_right [Finite U] [Finite V] (hSN : IsJStripSystem G J S N)
    (hJ : IsKConnected J 3)
    (hfn : fn ∈ F)
    (hbroadUnique : ∀ R : U → U → List V,
      BroadChoice G J S N (attachments G F (stripSystemVertices J S)) R →
      HasUniqueTraversal G J N F f₁ fn R)
    (hallBroad : ∀ R : U → U → List V, RungChoice G J S N R →
      BroadChoice G J S N (attachments G F (stripSystemVertices J S)) R)
    {R₀ : U → U → List V} (hR₀ : RungChoice G J S N R₀)
    (htrav₀ : IsTraversal G J N F f₁ fn R₀ i j)
    (hsame : ∀ (R : U → U → List V) (p q : U), RungChoice G J S N R →
      IsTraversal G J N F f₁ fn R p q → s(p, q) = s(i, j))
    {w : U} (hjw : J.Adj j w) (hwi : w ≠ i) {y : V} (hyN : y ∈ N j) (hyS : y ∈ S j w) :
    G.Adj y fn := by
  have := Fintype.ofFinite U
  have := Fintype.ofFinite V
  classical
  obtain ⟨R, hR, hyR⟩ := exists_choice_through hSN hjw hyS
  obtain ⟨p, q, htrav, -⟩ := hbroadUnique R (hallBroad R hR)
  rcases orientation hSN hJ hfn hbroadUnique hallBroad hR₀ htrav₀ hsame hR htrav with
    ⟨hpi, hqj⟩ | ⟨hpj, hqi, heq⟩
  · rw [hpi, hqj] at htrav
    obtain ⟨-, -, htrB, -⟩ := htrav
    obtain ⟨r, hrR, hrN, -, -, hadjr, -⟩ := htrB w hwi hjw
    have : r = y := eq_of_mem_rung_of_mem_N (hR.1 j w hjw) hrR hrN hyR hyN
    exact this ▸ hadjr
  · rw [hpj, hqi] at htrav
    obtain ⟨-, htrA, -, -⟩ := htrav
    obtain ⟨r, hrR, hrN, -, -, hadjr, -⟩ := htrA w hwi hjw
    have : r = y := eq_of_mem_rung_of_mem_N (hR.1 j w hjw) hrR hrN hyR hyN
    rw [← this, ← heq]
    exact hadjr

omit [Fintype U] [DecidableEq V] [Fintype V] in
/-- Every vertex of `S i j ∪ F` lies on an `ij`-rung of the enlarged strip system. -/
private theorem cover_enlarged_strip (hSN : IsJStripSystem G J S N)
    {S' : U → U → Set V} {N' : U → Set V} (hij : J.Adj i j)
    (hf₁F : f₁ ∈ F) (hfnF : fn ∈ F)
    (hFN : ∀ u : U, ∀ z ∈ F, z ∉ N u) (hFS : ∀ z ∈ F, z ∉ S i j)
    {P : List V} (hP : IsPathFrom G P f₁ fn) (hPF : F = {x : V | x ∈ P})
    (hS'uv : S' i j = S i j ∪ F) (hN'u : N' i = N i ∪ {f₁}) (hN'v : N' j = N j ∪ {fn}) :
    ∀ x ∈ S i j ∪ F, ∃ Q : List V, IsUVRung G J S' N' i j Q ∧ x ∈ Q := by
  rintro x (hx | hx)
  · obtain ⟨Q, ⟨-, s, t, hpath, hsub, hNi, hNj⟩, hxQ⟩ := exists_uvRung_of_mem_strip hSN hij hx
    refine ⟨Q, ⟨hij, s, t, hpath, ?_, ?_, ?_⟩, hxQ⟩
    · intro z hz; rw [hS'uv]; exact Or.inl (hsub z hz)
    · intro z hz
      have hzF : z ∉ F := fun hc => hFS z hc (hsub z hz)
      rw [hN'u]
      refine ⟨?_, fun h => Or.inl ((hNi z hz).mpr h)⟩
      rintro (h | h)
      · exact (hNi z hz).mp h
      · exact absurd (Set.mem_singleton_iff.mp h ▸ hf₁F) hzF
    · intro z hz
      have hzF : z ∉ F := fun hc => hFS z hc (hsub z hz)
      rw [hN'v]
      refine ⟨?_, fun h => Or.inl ((hNj z hz).mpr h)⟩
      rintro (h | h)
      · exact (hNj z hz).mp h
      · exact absurd (Set.mem_singleton_iff.mp h ▸ hfnF) hzF
  · refine ⟨P, ⟨hij, f₁, fn, hP, ?_, ?_, ?_⟩, by rw [hPF] at hx; exact hx⟩
    · intro z hz; rw [hS'uv]; exact Or.inr (hPF.symm ▸ hz)
    · intro z hz
      rw [hN'u]
      refine ⟨?_, fun h => Or.inr (Set.mem_singleton_iff.mpr h)⟩
      rintro (h | h)
      · exact absurd h (hFN i z (hPF.symm ▸ hz))
      · exact Set.mem_singleton_iff.mp h
    · intro z hz
      rw [hN'v]
      refine ⟨?_, fun h => Or.inr (Set.mem_singleton_iff.mpr h)⟩
      rintro (h | h)
      · exact absurd h (hFN j z (hPF.symm ▸ hz))
      · exact Set.mem_singleton_iff.mp h

omit [Fintype U] [DecidableEq V] [Fintype V] in
/-- Let `(S, N)` be a maximal `J`-strip system, where `J` is 3-connected, and let `F` be a nonempty
set outside it. Suppose two edges of `J` with four distinct ends have strips meeting the attachments
of `F`. Let `F` be the vertex set of a path from `f₁` to `fn`. If every broad choice of rungs has
exactly one traversal and every choice of rungs is broad, then two choices of rungs have different
traversals. -/
theorem hasDifferentTraversals_of_maximal [Finite U] [Finite V] (hJ : IsKConnected J 3) (hSN :
    IsJStripSystem G J S N)
    (hmax : MaximalStripSystem G J S N)
    (hFcompl : F ⊆ (stripSystemVertices J S)ᶜ) (hFne : F.Nonempty)
    (hdisjActive : ∃ u v u' v' : U, J.Adj u v ∧ J.Adj u' v' ∧ [u, v, u', v'].Nodup ∧
      (attachments G F (stripSystemVertices J S) ∩ S u v).Nonempty ∧
      (attachments G F (stripSystemVertices J S) ∩ S u' v').Nonempty)
    (P : List V) (hP : IsPathFrom G P f₁ fn) (hPF : F = {x : V | x ∈ P})
    (hbroadUnique : ∀ R : U → U → List V,
      BroadChoice G J S N (attachments G F (stripSystemVertices J S)) R →
      HasUniqueTraversal G J N F f₁ fn R)
    (hallBroad : ∀ R : U → U → List V, RungChoice G J S N R →
      BroadChoice G J S N (attachments G F (stripSystemVertices J S)) R) :
    HasDifferentTraversals G J S N F f₁ fn := by
  have := Fintype.ofFinite U
  have := Fintype.ofFinite V
  classical
  by_contra hno
  obtain ⟨R₀, hR₀broad⟩ :=
    exists_broad_choice hSN (attachments G F (stripSystemVertices J S)) hdisjActive
  have hR₀ : RungChoice G J S N R₀ := hR₀broad.1
  obtain ⟨i, j, htrav₀, -⟩ := hbroadUnique R₀ hR₀broad
  have hsame : ∀ (R : U → U → List V) (p q : U), RungChoice G J S N R →
      IsTraversal G J N F f₁ fn R p q → s(p, q) = s(i, j) := by
    intro R p q hR htrav
    by_contra hne
    exact hno ⟨R, R₀, p, q, i, j, hR, hR₀, htrav, htrav₀, hne⟩
  have hij : J.Adj i j := htrav₀.1
  have hf₁F : f₁ ∈ F := by rw [hPF]; exact List.mem_of_mem_head? hP.head?_eq
  have hfnF : fn ∈ F := by rw [hPF]; exact List.mem_of_getLast? hP.getLast?_eq
  have hFdisj : Disjoint F (stripSystemVertices J S) :=
    Set.disjoint_left.mpr fun z hz hz' => (hFcompl hz) hz'
  have hFN : ∀ (u : U), ∀ z ∈ F, z ∉ N u := fun u z hz hzN =>
    hFcompl hz (N_subset_vertices hSN u hzN)
  have hFS : ∀ z ∈ F, z ∉ S i j := fun z hz hzS =>
    hFcompl hz (strip_subset_vertices hij hzS)
  set S' : U → U → Set V := fun a b => if s(a, b) = s(i, j) then S i j ∪ F else S a b with hS'def
  set N' : U → Set V :=
    fun w => if w = i then N i ∪ {f₁} else if w = j then N j ∪ {fn} else N w with hN'def
  have hS'uv : S' i j = S i j ∪ F := ite_eq_left rfl
  have hS'vu : S' j i = S i j ∪ F := ite_eq_left (Sym2.eq_swap)
  have hS'other : ∀ a b : U, J.Adj a b → s(a, b) ≠ s(i, j) → S' a b = S a b :=
    fun a b _ h => ite_eq_right h
  have hN'u : N' i = N i ∪ {f₁} := ite_eq_left rfl
  have hN'v : N' j = N j ∪ {fn} := by simp only [hN'def]; rw [ite_eq_right hij.ne']; simp
  have hN'other : ∀ w : U, w ≠ i → w ≠ j → N' w = N w := fun w h1 h2 => by
    simp only [hN'def]; rw [ite_eq_right h1, ite_eq_right h2]
  have hattach : ∀ f ∈ F, ∀ a b : U, J.Adj a b → s(a, b) ≠ s(i, j) → ∀ y ∈ S a b, G.Adj f y →
      (f ∈ ({f₁} : Set V) ∧ y ∈ N i) ∨ (f ∈ ({fn} : Set V) ∧ y ∈ N j) := by
    intro f hf a b hab hne y hy hadj
    have hyS : y ∉ S i j := fun hc => hne (edge_eq_of_mem_strips hSN hab hij hy hc)
    rcases attachment_dichotomy hSN hJ hfnF hbroadUnique hallBroad hR₀ htrav₀ hsame
        (strip_subset_vertices hab hy) hyS hf hadj.symm with ⟨hyN, hfe⟩ | ⟨hyN, hfe⟩
    · exact Or.inl ⟨Set.mem_singleton_iff.mpr hfe, hyN⟩
    · exact Or.inr ⟨Set.mem_singleton_iff.mpr hfe, hyN⟩
  have hAucomplete : ∀ w : U, J.Adj i w → w ≠ j → ∀ p ∈ ({f₁} : Set V),
      ∀ y ∈ N i ∩ S i w, G.Adj p y := by
    intro w hiw hwj p hp y hy
    rw [Set.mem_singleton_iff] at hp; subst hp
    exact (rung_end_adj_left hSN hJ hfnF hbroadUnique hallBroad hR₀ htrav₀ hsame
      hiw hwj hy.1 hy.2).symm
  have hAvcomplete : ∀ w : U, J.Adj j w → w ≠ i → ∀ p ∈ ({fn} : Set V),
      ∀ y ∈ N j ∩ S j w, G.Adj p y := by
    intro w hjw hwi p hp y hy
    rw [Set.mem_singleton_iff] at hp; subst hp
    exact (rung_end_adj_right hSN hJ hfnF hbroadUnique hallBroad hR₀ htrav₀ hsame
      hjw hwi hy.1 hy.2).symm
  have hcover := cover_enlarged_strip hSN hij hf₁F hfnF hFN hFS hP hPF hS'uv hN'u hN'v
  exact false_of_enlarge_strip_by_set
    G J S N hSN hmax i j hij F hFne hFdisj ({f₁} : Set V) ({fn} : Set V)
    (by rintro z hz; rw [Set.mem_singleton_iff] at hz; exact hz ▸ hf₁F)
    (by rintro z hz; rw [Set.mem_singleton_iff] at hz; exact hz ▸ hfnF)
    S' N' hS'uv hS'vu hS'other hN'u hN'v hN'other hattach hAucomplete hAvcomplete hcover

end Main

end PaperLib.PerfectGraph
