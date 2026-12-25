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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.ConnectedSet.OneVertexEnlargement
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.ConnectedSet.PathOutcome
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.RungChoices
import Mathlib.Tactic.TypeStar

/-!
# The attachments are not all at one vertex

Let `F` be a minimal connected set with nonlocal attachments to a maximal `J`-strip system `(S, N)`,
and let `v` be a vertex of `J`. This file shows that some strip `S a b` with `a ≠ v` and `b ≠ v` has
a vertex with a neighbour in `F`.

Suppose not. Since the attachments are not local, there is an attachment `x ∉ N v`, say in `S v u`,
and an attachment `x'` outside `S v u`, say in `S v c`. Let `y` be a vertex of a strip `S v w` with
`w ≠ u`, and take a choice of rungs through `x`, `x'` and `y`. The attachments on these rungs are
not local, so one of the two outcomes for a choice of rungs holds. The rungs of a traversal have
neighbours in `F` at two disjoint edges, and these cannot both contain `v`. So the other outcome
holds, and it says that on all rungs at `v` except one, the vertices with a neighbour in `F` are the
vertices in `N v`. The exception is the rung through `x`. Hence `y` has a neighbour in `F` exactly
when `y ∈ N v`. If `w = c` and `y ≠ x'`, no choice of rungs contains `x'` and `y`, and we first
replace `x'` by an attachment in the strip of a third edge at `v`. So the vertices with a neighbour
in `F` outside `S v u` are exactly the vertices of `N v`, and then the system is not maximal.

## Main results

* `MinimalNonlocalSet.exists_adj_off_vertex`: a strip away from `v` with a neighbour of `F`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V U : Type*} {G : SimpleGraph V} {J : SimpleGraph U} {S : U → U → Set V}
  {N : U → Set V} {F : Set V} {v : U}

/-- Suppose every strip with a neighbour of `F` belongs to an edge at `v`, and let `R` be a choice
of rungs such that the attachments of `F` on the rungs are not local. Then on all rungs at `v`
except possibly one, the vertices with a neighbour in `F` are exactly the vertices in `N v`. -/
private theorem MinimalNonlocalSet.exists_adj_iff_of_choice [Finite V] [Finite U]
    (h : MinimalNonlocalSet G J S N F)
    (hv : ∀ a b : U, J.Adj a b → ∀ z ∈ S a b, (∃ f ∈ F, G.Adj z f) → a = v ∨ b = v)
    {R : U → U → List V} (hR : RungChoice G J S N R)
    (hX : ¬ LocalForStripSystem J S N (attachments G F (rungUnion J R))) :
    ∃ u : U, ∀ w : U, J.Adj v w → w ≠ u → ∀ z ∈ R v w, ((∃ f ∈ F, G.Adj z f) ↔ z ∈ N v) := by
  have hJ := h.isVertexConnected
  have hRS : ∀ {a b : U} {z : V}, J.Adj a b → z ∈ R a b → z ∈ S a b := fun hab hz =>
    (hR.isUVRung _ _ hab).mem_strip _ hz
  obtain ⟨i, j, hij, ⟨⟨p, hp, hpN⟩, hends⟩ | ⟨P, p₁, p₂, hP, hPF, hT⟩⟩ :=
    h.exists_traversal_or_end hR hX
  · -- two edges at `i` have rungs with a neighbour of `p`, so `i` is `v`
    have hi : ∀ w : U, J.Adj i w → w ≠ j → i = v ∨ w = v := by
      intro w hiw hwj
      obtain ⟨z, hz, hzS, hzN, -⟩ := (hR.isUVRung i w hiw).exists_head
      exact hv i w hiw z hzS ⟨p, hp, hpN w hiw hwj z hz hzN⟩
    have hiv : i = v := by
      obtain ⟨w₁, hiw₁, hw₁j, -⟩ := hJ.exists_adj_ne_ne i j j
      obtain ⟨w₂, hiw₂, hw₂j, hw₂₁⟩ := hJ.exists_adj_ne_ne i j w₁
      exact (hi w₁ hiw₁ hw₁j).elim id fun e =>
        (hi w₂ hiw₂ hw₂j).resolve_right fun e' => hw₂₁ (e'.trans e.symm)
    rw [← hiv]
    refine ⟨j, fun w hiw hwj z hz => ⟨fun hzF => ?_, fun hzN => ⟨p, hp, hpN w hiw hwj z hz hzN⟩⟩⟩
    exact (hends z ⟨mem_rungUnion.mpr ⟨i, w, hiw, hz⟩, hzF⟩).resolve_right fun hzS =>
      hwj (Sym2.congr_right.mp
        (h.isJStripSystem.edge_eq_of_mem_strips hiw hij (hRS hiw hz) hzS))
  · -- a traversal has two disjoint edges whose rungs have a neighbour in `F`
    have hp₁ : p₁ ∈ F := hPF.subset hP.ends_mem.1
    have hp₂ : p₂ ∈ F := hPF.subset hP.ends_mem.2
    obtain ⟨w, w', hiw, hjw', hnd, -, -, ⟨z, hz, hzf⟩, z', hz', hzf'⟩ :=
      hT.exists_disjoint_edges hJ hR hp₁ hp₂ s(i, j)
    exfalso
    rcases hv i w hiw z (hRS hiw hz) ⟨p₁, hp₁, hzf⟩ with rfl | rfl <;>
      rcases hv j w' hjw' z' (hRS hjw' hz') ⟨p₂, hp₂, hzf'⟩ with rfl | rfl <;> simp at hnd

/-- Suppose every strip with a neighbour of `F` belongs to an edge at `v`. Let `x ∈ S v u` and
`x' ∈ S v c` have neighbours in `F`, where `c ≠ u` and `x ∉ N v`. Let `y` be a vertex of `S v w`
with `w ≠ u`, and let `y = x'` if `w = c`. Then `y` has a neighbour in `F` exactly when `y ∈ N v`.
-/
private theorem MinimalNonlocalSet.adj_iff_of_two_adj [Finite V] [Finite U]
    (h : MinimalNonlocalSet G J S N F)
    (hv : ∀ a b : U, J.Adj a b → ∀ z ∈ S a b, (∃ f ∈ F, G.Adj z f) → a = v ∨ b = v)
    {u c w : U} (hvu : J.Adj v u) (hvc : J.Adj v c) (hvw : J.Adj v w) (hcu : c ≠ u) (hwu : w ≠ u)
    {x x' y : V} (hxS : x ∈ S v u) (hxN : x ∉ N v) (hx : ∃ f ∈ F, G.Adj x f)
    (hx'S : x' ∈ S v c) (hx' : ∃ f ∈ F, G.Adj x' f) (hyS : y ∈ S v w) (hy : w = c → y = x') :
    (∃ f ∈ F, G.Adj y f) ↔ y ∈ N v := by
  have hSN := h.isJStripSystem
  have hinj : ∀ {a b p q : U} {z z' : V}, J.Adj v p → J.Adj v q → J.Adj a b → z ∈ S v p →
      z' ∈ S v q → z ∈ S a b → z' ∈ S a b → p = q := fun hvp hvq hab hz hz' hzab hzab' =>
    Sym2.congr_right.mp ((hSN.edge_eq_of_mem_strips hvp hab hz hzab).trans
      (hSN.edge_eq_of_mem_strips hvq hab hz' hzab').symm)
  have hD : ∀ a b : U, J.Adj a b → (({x, x', y} : Set V) ∩ S a b).Subsingleton := by
    rintro a b hab z ⟨hzD, hz⟩ z' ⟨hzD', hz'⟩
    rcases hzD with rfl | rfl | rfl <;> rcases hzD' with rfl | rfl | rfl
    · rfl
    · exact absurd (hinj hvu hvc hab hxS hx'S hz hz') hcu.symm
    · exact absurd (hinj hvu hvw hab hxS hyS hz hz') hwu.symm
    · exact absurd (hinj hvc hvu hab hx'S hxS hz hz') hcu
    · rfl
    · exact (hy (hinj hvw hvc hab hyS hx'S hz' hz)).symm
    · exact absurd (hinj hvw hvu hab hyS hxS hz hz') hwu
    · exact hy (hinj hvw hvc hab hyS hx'S hz hz')
    · rfl
  obtain ⟨R, hR, hRD⟩ := hSN.exists_rungChoice_through {x, x', y} hD
  have hxR := hRD v u hvu x (Or.inl rfl) hxS
  have hx'R := hRD v c hvc x' (Or.inr (Or.inl rfl)) hx'S
  have hyR := hRD v w hvw y (Or.inr (Or.inr rfl)) hyS
  obtain ⟨u₀, hu₀⟩ := h.exists_adj_iff_of_choice hv hR fun hlocal =>
    hSN.not_local_pair_at_vertex hvu hvc hcu.symm hxS hxN hx'S
      (hlocal.mono (Set.insert_subset ⟨mem_rungUnion.mpr ⟨v, u, hvu, hxR⟩, hx⟩
        (Set.singleton_subset_iff.mpr ⟨mem_rungUnion.mpr ⟨v, c, hvc, hx'R⟩, hx'⟩)))
  -- the exceptional rung is the one through `x`
  have huu₀ : u = u₀ := by
    by_contra hne
    exact hxN ((hu₀ u hvu hne x hxR).mp hx)
  exact hu₀ w hvw (by rw [← huu₀]; exact hwu) y hyR

/-- Let `F` be a minimal connected set with nonlocal attachments to `(S, N)`, as in
`MinimalNonlocalSet`, and let `v` be a vertex of `J`. Then some edge `ab` of `J` with `a ≠ v` and
`b ≠ v` has a vertex in its strip with a neighbour in `F`. -/
theorem MinimalNonlocalSet.exists_adj_off_vertex [Finite V] [Finite U]
    (h : MinimalNonlocalSet G J S N F) (v : U) :
    ∃ a b : U, J.Adj a b ∧ a ≠ v ∧ b ≠ v ∧ ∃ z ∈ S a b, ∃ f ∈ F, G.Adj z f := by
  have hSN := h.isJStripSystem
  by_contra hcon
  have hv : ∀ a b : U, J.Adj a b → ∀ z ∈ S a b, (∃ f ∈ F, G.Adj z f) → a = v ∨ b = v := by
    intro a b hab z hz hzF
    by_contra hne
    obtain ⟨ha, hb⟩ := not_or.mp hne
    exact hcon ⟨a, b, hab, ha, hb, z, hz, hzF⟩
  have hat : ∀ z ∈ attachments G F (stripSystemVertices J S), ∃ u : U, J.Adj v u ∧ z ∈ S v u := by
    rintro z ⟨hzV, hzF⟩
    obtain ⟨a, b, hab, hzS⟩ := mem_stripSystemVertices_iff.mp hzV
    rcases hv a b hab z hzS hzF with rfl | rfl
    · exact ⟨_, hab, hzS⟩
    · exact ⟨_, hab.symm, (hSN.symm _ _ hab).subset hzS⟩
  obtain ⟨x, hxX, hxN⟩ : ∃ x ∈ attachments G F (stripSystemVertices J S), x ∉ N v :=
    Set.not_subset.mp fun hsub => h.not_local (Or.inl ⟨v, hsub⟩)
  obtain ⟨u, hvu, hxS⟩ := hat x hxX
  obtain ⟨x', hx'X, hx'S⟩ : ∃ x ∈ attachments G F (stripSystemVertices J S), x ∉ S v u :=
    Set.not_subset.mp fun hsub => h.not_local (Or.inr ⟨v, u, hvu, hsub⟩)
  obtain ⟨c, hvc, hx'c⟩ := hat x' hx'X
  have hcu : c ≠ u := by
    rintro rfl
    exact hx'S hx'c
  -- off the strip `S v u`, the vertices of the strips at `v` with a neighbour in `F` are in `N v`
  have hother : ∀ w : U, J.Adj v w → w ≠ u → ∀ y ∈ S v w,
      ((∃ f ∈ F, G.Adj y f) ↔ y ∈ N v) := by
    intro w hvw hwu y hyS
    by_cases hwc : w = c
    · obtain ⟨b, hvb, hbu, hbc⟩ := h.isVertexConnected.exists_adj_ne_ne v u c
      obtain ⟨z, hzN, hzS⟩ := hSN.stripSystemNuv_nonempty hvb
      have hz := (h.adj_iff_of_two_adj hv hvu hvc hvb hcu hbu hxS hxN hxX.2 hx'c hx'X.2 hzS
        fun e => absurd e hbc).mpr hzN
      exact h.adj_iff_of_two_adj hv hvu hvb hvw hbu hwu hxS hxN hxX.2 hzS hz hyS
        fun e => absurd (e.symm.trans hwc) hbc
    · exact h.adj_iff_of_two_adj hv hvu hvc hvw hcu hwu hxS hxN hxX.2 hx'c hx'X.2 hyS
        fun e => absurd e hwc
  obtain ⟨-, f, hf, hxf⟩ := hxX
  refine h.false_of_adj_iff hvu.symm hf hxf ((hSN.symm v u hvu).subset hxS) hxN
    fun a b hab hne y hyS => ?_
  by_cases ha : a = v
  · rw [ha] at hab hne hyS
    exact hother b hab (fun e => hne (by rw [e, Sym2.eq_swap])) y hyS
  by_cases hb : b = v
  · rw [hb] at hab hne hyS
    exact hother a hab.symm (fun e => hne (by rw [e])) y ((hSN.symm a v hab).subset hyS)
  · exact ⟨fun hyF => ((hv a b hab y hyS hyF).elim ha hb).elim, fun hyN =>
      ((hSN.eq_or_eq_of_mem_strip_of_mem_N hab hyS hyN).elim (fun e => ha e.symm)
        fun e => hb e.symm).elim⟩

end PaperLib.PerfectGraph
