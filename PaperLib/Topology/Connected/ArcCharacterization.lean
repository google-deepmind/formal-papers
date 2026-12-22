/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import PaperLib.Topology.Connected.TopologicalArc

import Mathlib.Order.CountableDenseLinearOrder

/-!
# Cut-Point Order, Moore's Non-Cut-Point Theorem, and the Moore–Bing Arc Characterization

This module proves two classical theorems of continuum theory unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Moore's Non-Cut-Point Theorem (1923)**: in any nontrivial compact connected T₁ space `X` (in
   particular, any compact connected Hausdorff space), there exist at least two distinct non-cut
   points `p ≠ q` (points whose complements `{p}ᶜ` and `{q}ᶜ` are connected). The proof applies
   Zorn's lemma to open cut-point separation pieces bounded away from a fixed open separation
   component (`TopologicalSpace.exists_not_isCutPoint_mem_of_separation`).
2. **Moore–Bing Characterization of the Topological Arc (1920 / 1948)**: a nontrivial compact
   connected Hausdorff second-countable space `X` is a topological arc (`X ≃ₜ unitInterval`) if
   and only if it has exactly two non-cut points (equivalently, every point other than two
   prescribed points `p, q : X` is a cut point). The proof orders `X` via connected components of
   `{x}ᶜ`, identifies the original topology with the order topology by compactness and Hausdorff
   separation, matches a countable dense subset of `Set.Ioo p q` with `Set.Ioo (0 : ℚ) 1` via
   Cantor's back-and-forth isomorphism (`Order.iso_of_countable_dense`), and extends by Dedekind
   cuts to an order isomorphism and homeomorphism `X ≃ₜ unitInterval`.

## Main results

* `TopologicalSpace.isClosed_union_singleton_of_separation`,
  `TopologicalSpace.isConnected_union_singleton_of_separation`,
  `TopologicalSpace.isContinuum_union_singleton_of_separation`: closedness, connectedness, and
  continuum structure of cut-point separation pieces `U ∪ {x}`.
* `TopologicalSpace.exists_not_isCutPoint_mem_of_separation`: core Zorn lemma locating a non-cut
  point in every open piece of a cut-point separation.
* `TopologicalSpace.exists_two_isConnected_compl`: Moore's theorem guaranteeing at least two
  distinct non-cut points in any nontrivial compact connected T₁ space.
* `TopologicalSpace.IsContinuum.exists_not_isCutPoint_of_sdiff_singleton_eq_union`,
  `TopologicalSpace.IsContinuum.exists_ne_and_not_isCutPoint`,
  `TopologicalSpace.IsContinuum.exists_two_not_isCutPoint`: Nadler Theorems 6.6 and 6.17 for
  subcontinua `K ⊆ X` in `T₁` spaces.
* `TopologicalSpace.isTopologicalArc_of_orderTopology`: any nontrivial compact connected
  second-countable linear order with the order topology is a topological arc.
* `TopologicalSpace.isTopologicalArc_of_forall_ne_not_isConnected_compl`,
  `TopologicalSpace.isTopologicalArc_iff_exists_two_nonCutPoints`: the Moore–Bing characterization
  of topological arcs by two non-cut points.
* `TopologicalSpace.isConnected_compl_unitInterval_iff`,
  `TopologicalSpace.exists_two_nonCutPoints_unitInterval`,
  `TopologicalSpace.isConnected_compl_circle`, `TopologicalSpace.not_isTopologicalArc_circle`:
  positive and negative non-cut-point witnesses on `unitInterval` and `Circle`.

## References

* R. L. Moore, *Concerning simple continuous curves*, Trans. Amer. Math. Soc. **21** (1920),
  333–347, `doi:10.1090/s0002-9947-1920-1501148-4`.
* R. L. Moore, *Foundations of Point Set Theory*, Amer. Math. Soc. Colloq. Publ. **13**,
  American Mathematical Society, New York, 1932, `doi:10.1090/coll/013`,
  ISBN 978-0-8218-1013-2.
* R. H. Bing, *Some Characterizations of Arcs and Simple Closed Curves*, Amer. J. Math. **70**
  (1948), 497–506, `doi:10.2307/2372193`.
* S. B. Nadler, Jr., *Continuum Theory: An Introduction*, Marcel Dekker, New York, 1992.
* Mauricio Chacón-Tirado, César Piceno, *Connectivity degrees of complements of closed sets in
  continua*, arXiv:2403.15595 (2024) (source licensed under CC BY 4.0).

## Tags

continuum theory, non-cut point, Moore theorem, Moore–Bing theorem, topological arc, order topology
-/

public section

namespace TopologicalSpace

/-! ### 1. Cut-point separations and Moore's non-cut-point theorem -/

section CutPointSeparations

open Set

private lemma union_singleton_compl_eq {X : Type*} {U V : Set X} {x : X} (hdisj : Disjoint U V)
    (huniv : U ∪ V = ({x}ᶜ : Set X)) : (U ∪ {x})ᶜ = V := by
  ext y
  have hy_disj : ¬ (y ∈ U ∧ y ∈ V) := fun h ↦ disjoint_left.mp hdisj h.1 h.2
  have hy_cov : y ≠ x ↔ y ∈ U ∨ y ∈ V := by
    simpa only [mem_compl_iff, mem_singleton_iff, mem_union] using
      (Set.ext_iff.mp huniv y).symm
  simp only [mem_compl_iff, mem_union, mem_singleton_iff, not_or]
  exact ⟨fun ⟨hyU, hyx⟩ ↦ (hy_cov.mp hyx).resolve_left hyU,
    fun hyV ↦ ⟨fun hyU ↦ hy_disj ⟨hyU, hyV⟩, hy_cov.mpr (Or.inr hyV)⟩⟩

variable {X : Type*} [TopologicalSpace X]

/-- If disjoint open sets `U` and `V` satisfy `U ∪ V = {x}ᶜ`, then `U ∪ {x}` is closed. -/
theorem isClosed_union_singleton_of_separation {U V : Set X} {x : X}
    (hV : IsOpen V) (hdisj : Disjoint U V) (huniv : U ∪ V = ({x}ᶜ : Set X)) :
    IsClosed (U ∪ {x}) :=
  isOpen_compl_iff.mp <| (union_singleton_compl_eq hdisj huniv).symm ▸ hV

private lemma disjoint_of_closed_cover_union_singleton [ConnectedSpace X] {U V A B : Set X} {x : X}
    (hUx_cl : IsClosed (U ∪ {x})) (hVx_cl : IsClosed (V ∪ {x})) (hdisj : Disjoint U V)
    (huniv : U ∪ V = ({x}ᶜ : Set X)) (hA : IsClosed A) (hB : IsClosed B)
    (hAB : U ∪ {x} ⊆ A ∪ B) (h_empty : (U ∪ {x}) ∩ (A ∩ B) = ∅) (hxA : x ∈ A) :
    ¬ ((U ∪ {x}) ∩ B).Nonempty := by
  intro hB_ne
  have hx_not_B : x ∉ B := fun hxB ↦ by
    have hmem : x ∈ (U ∪ {x}) ∩ (A ∩ B) := ⟨Or.inr rfl, hxA, hxB⟩
    rw [h_empty] at hmem
    exact hmem
  let K₁ : Set X := B ∩ (U ∪ {x})
  let K₂ : Set X := (A ∩ (U ∪ {x})) ∪ (V ∪ {x})
  have hcov : (univ : Set X) ⊆ K₁ ∪ K₂ := fun y _ ↦ by
    by_cases hy : y ∈ U ∪ {x}
    · rcases hAB hy with hyA | hyB
      · exact Or.inr (Or.inl ⟨hyA, hy⟩)
      · exact Or.inl ⟨hyB, hy⟩
    · have hyV : y ∈ V := (union_singleton_compl_eq hdisj huniv) ▸ hy
      exact Or.inr (Or.inr (Or.inl hyV))
  obtain ⟨b, hbU, hbB⟩ := hB_ne
  obtain ⟨y, -, hyK₁, hyK₂⟩ := isPreconnected_closed_iff.mp isPreconnected_univ K₁ K₂
    (hB.inter hUx_cl) ((hA.inter hUx_cl).union hVx_cl) hcov
    ⟨b, trivial, hbB, hbU⟩ ⟨x, trivial, Or.inr (Or.inr rfl)⟩
  rcases hyK₁ with ⟨hyB, hyUx⟩
  rcases hyK₂ with ⟨hyA, -⟩ | hyVx
  · have hmem : y ∈ (U ∪ {x}) ∩ (A ∩ B) := ⟨hyUx, hyA, hyB⟩
    rw [h_empty] at hmem
    exact hmem
  · have hy_ne : y ≠ x := fun hyx ↦ hx_not_B (hyx ▸ hyB)
    exact disjoint_left.mp hdisj (hyUx.resolve_right hy_ne) (hyVx.resolve_right hy_ne)

/-- In a connected space `X`, if disjoint open sets `U` and `V` satisfy `U ∪ V = {x}ᶜ`, then
`U ∪ {x}` is connected. -/
theorem isConnected_union_singleton_of_separation [ConnectedSpace X] {U V : Set X} {x : X}
    (hU : IsOpen U) (hV : IsOpen V) (hdisj : Disjoint U V) (huniv : U ∪ V = ({x}ᶜ : Set X)) :
    IsConnected (U ∪ {x}) := by
  have hUx_cl : IsClosed (U ∪ {x}) := isClosed_union_singleton_of_separation hV hdisj huniv
  have hVx_cl : IsClosed (V ∪ {x}) :=
    isClosed_union_singleton_of_separation hU hdisj.symm (union_comm V U ▸ huniv)
  refine ⟨⟨x, Or.inr rfl⟩, isPreconnected_closed_iff.mpr fun A B hA hB hAB hA_ne hB_ne ↦ ?_⟩
  by_contra h_empty
  rw [not_nonempty_iff_eq_empty] at h_empty
  rcases hAB (Or.inr rfl) with hxA | hxB
  · exact disjoint_of_closed_cover_union_singleton hUx_cl hVx_cl hdisj huniv hA hB hAB h_empty
      hxA hB_ne
  · exact disjoint_of_closed_cover_union_singleton hUx_cl hVx_cl hdisj huniv hB hA
      (union_comm A B ▸ hAB) (inter_comm A B ▸ h_empty) hxB hA_ne

/-- In a compact connected space `X`, if disjoint open sets `U` and `V` satisfy `U ∪ V = {x}ᶜ`,
then `U ∪ {x}` is a continuum. -/
theorem isContinuum_union_singleton_of_separation [CompactSpace X] [ConnectedSpace X]
    {U V : Set X} {x : X} (hU : IsOpen U) (hV : IsOpen V) (hdisj : Disjoint U V)
    (huniv : U ∪ V = ({x}ᶜ : Set X)) : IsContinuum (U ∪ {x}) :=
  have hconn := isConnected_union_singleton_of_separation hU hV hdisj huniv
  isContinuum_iff.mpr
    ⟨hconn.nonempty, (isClosed_union_singleton_of_separation hV hdisj huniv).isCompact, hconn⟩

private lemma exists_open_separation_of_not_isConnected {S : Set X} {v₀ : X}
    (hS_open : IsOpen S) (hv₀ : v₀ ∈ S) (hnc : ¬ IsConnected S) :
    ∃ A B : Set X, IsOpen A ∧ IsOpen B ∧ A.Nonempty ∧ B.Nonempty ∧
      Disjoint A B ∧ A ∪ B = S ∧ v₀ ∈ A := by
  have hnot_pre : ¬ IsPreconnected S := fun hp ↦ hnc ⟨⟨v₀, hv₀⟩, hp⟩
  rw [IsPreconnected] at hnot_pre
  push Not at hnot_pre
  obtain ⟨A₀, B₀, hA₀, hB₀, hcov, hA₀_ne, hB₀_ne, hdisj_eq⟩ := hnot_pre
  let A₁ : Set X := S ∩ A₀
  let B₁ : Set X := S ∩ B₀
  have hA₁ : IsOpen A₁ := hS_open.inter hA₀
  have hB₁ : IsOpen B₁ := hS_open.inter hB₀
  have hdisj₁ : Disjoint A₁ B₁ := disjoint_iff_inter_eq_empty.mpr <| by
    ext w
    simp only [A₁, B₁, mem_inter_iff, mem_empty_iff_false, iff_false]
    rintro ⟨⟨hwS, hwA⟩, _, hwB⟩
    have hmem : w ∈ S ∩ (A₀ ∩ B₀) := ⟨hwS, hwA, hwB⟩
    rw [hdisj_eq] at hmem
    exact hmem
  have huniv₁ : A₁ ∪ B₁ = S := Subset.antisymm
    (union_subset inter_subset_left inter_subset_left) fun y hy ↦ by
      rcases hcov hy with hyA | hyB
      · exact Or.inl ⟨hy, hyA⟩
      · exact Or.inr ⟨hy, hyB⟩
  rcases huniv₁.symm ▸ hv₀ with hv₀A | hv₀B
  · exact ⟨A₁, B₁, hA₁, hB₁, hA₀_ne, hB₀_ne, hdisj₁, huniv₁, hv₀A⟩
  · exact ⟨B₁, A₁, hB₁, hA₁, hB₀_ne, hA₀_ne, hdisj₁.symm, union_comm B₁ A₁ ▸ huniv₁, hv₀B⟩

private lemma isConnected_compl_of_open_closed_union [ConnectedSpace X] {y : X} {W : Set X}
    (hW : IsOpen W) (hWy_sub : W ⊆ {y}ᶜ) (hWy_cl : IsClosed (W ∪ {y})) :
    IsConnected (Wᶜ) := by
  let A : Set X := (W ∪ {y})ᶜ
  have hA : IsOpen A := hWy_cl.isOpen_compl
  have hdisj : Disjoint A W := disjoint_left.mpr fun _ hzA hzW ↦ hzA (Or.inl hzW)
  have huniv : A ∪ W = ({y}ᶜ : Set X) := by
    ext z
    simp only [A, mem_union, mem_compl_iff, mem_singleton_iff, not_or]
    exact ⟨fun h ↦ h.elim And.right fun hzW ↦ hWy_sub hzW,
      fun hzy ↦ by_cases (fun hzW ↦ Or.inr hzW) fun hzW ↦ Or.inl ⟨hzW, hzy⟩⟩
  have hEq : A ∪ {y} = Wᶜ := by
    ext z
    simp only [A, mem_union, mem_compl_iff, mem_singleton_iff, not_or]
    exact ⟨fun h ↦ h.elim And.left fun hzy hyW ↦ hWy_sub hyW hzy,
      fun hzW ↦ by_cases (fun hzy ↦ Or.inr hzy) fun hzy ↦ Or.inl ⟨hzW, hzy⟩⟩
  exact hEq ▸ isConnected_union_singleton_of_separation hA hW hdisj huniv

private lemma union_singleton_subset_of_separation_mem {U V W A B : Set X}
    {v₀ z : X} (hv₀ : v₀ ∈ V) (hdisjUV : Disjoint U V) (hWU : W ⊆ U)
    (hWc : IsConnected (Wᶜ)) (hzW : z ∈ W) (hA : IsOpen A) (hB : IsOpen B)
    (hdisjAB : Disjoint A B) (hunivAB : A ∪ B = ({z}ᶜ : Set X)) (hv₀A : v₀ ∈ A) :
    B ∪ {z} ⊆ W := by
  have hv₀Wc : v₀ ∈ Wᶜ := fun hv₀W ↦ disjoint_left.mp hdisjUV (hWU hv₀W) hv₀
  have hWc_sub : Wᶜ ⊆ A ∪ B := fun w hw ↦
    hunivAB.symm ▸ (fun hweq ↦ hw (hweq ▸ hzW) : w ∈ ({z}ᶜ : Set X))
  have hWc_sub_A : Wᶜ ⊆ A :=
    hWc.isPreconnected.subset_left_of_subset_union hA hB hdisjAB hWc_sub ⟨v₀, hv₀Wc, hv₀A⟩
  have hBz_eq : (B ∪ {z})ᶜ = A := union_singleton_compl_eq hdisjAB.symm (union_comm B A ▸ hunivAB)
  exact compl_subset_compl.mp (hBz_eq.symm ▸ hWc_sub_A)

/-- **Core Zorn Non-Cut-Point Lemma**: if open sets `U` and `V` are disjoint and nonempty with
`U ∪ V = {x}ᶜ` in a compact connected T₁ space `X`, then `U` contains at least one non-cut point
`p` (so `{p}ᶜ` is connected). -/
theorem exists_not_isCutPoint_mem_of_separation [CompactSpace X] [ConnectedSpace X] [T1Space X]
    {U V : Set X} {x : X} (hU : IsOpen U) (hV : IsOpen V) (hUne : U.Nonempty)
    (hVne : V.Nonempty) (hdisj : Disjoint U V) (huniv : U ∪ V = ({x}ᶜ : Set X)) :
    ∃ p ∈ U, IsConnected ({p}ᶜ : Set X) := by
  by_contra hcut
  push Not at hcut
  obtain ⟨v₀, hv₀V⟩ := hVne
  -- Step 1: Set up the poset `S` of open cut-point pieces `W ⊆ U ∖ {y}` with `W ∪ {y}` closed.
  let S := { p : X × Set X //
    IsOpen p.2 ∧ p.2.Nonempty ∧ p.2 ⊆ U ∧ p.2 ⊆ {p.1}ᶜ ∧ IsClosed (p.2 ∪ {p.1}) }
  let r : S → S → Prop := fun p q ↦ p = q ∨ q.val.2 ∪ {q.val.1} ⊆ p.val.2
  have hr_trans : ∀ {a b c : S}, r a b → r b c → r a c := by
    intro a b c hab hbc
    rcases hab with rfl | hab
    · exact hbc
    · rcases hbc with rfl | hbc
      · exact Or.inr hab
      · exact Or.inr (hbc.trans (subset_union_left.trans hab))
  -- Any `z` belonging to a piece `a₀ : S` generates a smaller piece `(z, B) : S` lying inside
  -- every piece `a : S` that contains `z`.
  have hstep : ∀ z : X, ∀ a₀ : S, z ∈ a₀.val.2 →
      ∃ s' : S, s'.val.1 = z ∧ ∀ a : S, z ∈ a.val.2 → s'.val.2 ∪ {s'.val.1} ⊆ a.val.2 := by
    intro z a₀ hza₀
    have hzU : z ∈ U := a₀.property.2.2.1 hza₀
    have hv₀_ne : v₀ ≠ z := fun h ↦ disjoint_left.mp hdisj hzU (h ▸ hv₀V)
    obtain ⟨A, B, hA, hB, _, hBne, hdisjAB, hunivAB, hv₀A⟩ :=
      exists_open_separation_of_not_isConnected isClosed_singleton.isOpen_compl hv₀_ne
        (hcut z hzU)
    have hsub_piece : ∀ a : S, z ∈ a.val.2 → B ∪ {z} ⊆ a.val.2 := fun a hza ↦
      union_singleton_subset_of_separation_mem hv₀V hdisj a.property.2.2.1
        (isConnected_compl_of_open_closed_union a.property.1 a.property.2.2.2.1 a.property.2.2.2.2)
        hza hA hB hdisjAB hunivAB hv₀A
    have hBU : B ⊆ U := subset_union_left.trans ((hsub_piece a₀ hza₀).trans a₀.property.2.2.1)
    have hBzc : B ⊆ ({z}ᶜ : Set X) := hunivAB ▸ subset_union_right
    have hBz_cl : IsClosed (B ∪ {z}) :=
      isClosed_union_singleton_of_separation hA hdisjAB.symm (union_comm B A ▸ hunivAB)
    exact ⟨⟨(z, B), hB, hBne, hBU, hBzc, hBz_cl⟩, rfl, hsub_piece⟩
  have hUx_sub : U ⊆ ({x}ᶜ : Set X) := huniv ▸ subset_union_left
  let s₀ : S := ⟨(x, U), hU, hUne, Subset.rfl, hUx_sub,
    isClosed_union_singleton_of_separation hV hdisj huniv⟩
  have hS_ne : Nonempty S := ⟨s₀⟩
  -- Step 2: Show every nonempty chain in `(S, r)` has an upper bound using compact intersection.
  have hchains : ∀ c : Set S, IsChain r c → c.Nonempty → ∃ ub : S, ∀ a ∈ c, r a ub := by
    intro c hc hc_ne
    by_cases hmax : ∃ m ∈ c, ∀ a ∈ c, r a m
    · obtain ⟨m, _, hm⟩ := hmax; exact ⟨m, hm⟩
    have hnot_max : ∀ a ∈ c, ∃ b ∈ c, b.val.2 ∪ {b.val.1} ⊆ a.val.2 := by
      intro a ha
      have hna : ¬ ∀ b ∈ c, r b a := fun h ↦ hmax ⟨a, ha, h⟩
      push Not at hna
      obtain ⟨b, hb, hba⟩ := hna
      have hne : a ≠ b := fun heq ↦ hba (heq ▸ Or.inl rfl)
      have hab : r a b := (hc ha hb hne).resolve_right hba
      exact ⟨b, hb, hab.resolve_left hne⟩
    have hc_subtype_ne : Nonempty c := hc_ne.to_subtype
    have hdir : Directed (· ⊇ ·) (fun p : c ↦ p.val.val.2 ∪ {p.val.val.1}) := by
      intro a b
      by_cases hab : a = b
      · subst hab; exact ⟨a, Subset.rfl, Subset.rfl⟩
      · rcases hc a.property b.property (Subtype.coe_injective.ne hab) with h | h
        · obtain heq | hsub := h
          · exact absurd (Subtype.ext heq) hab
          · exact ⟨b, hsub.trans subset_union_left, Subset.rfl⟩
        · obtain heq | hsub := h
          · exact absurd (Subtype.ext heq).symm hab
          · exact ⟨a, Subset.rfl, hsub.trans subset_union_left⟩
    obtain ⟨z, hz_inter⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      (fun p : c ↦ p.val.val.2 ∪ {p.val.val.1}) hdir (fun p ↦ ⟨p.val.val.1, Or.inr rfl⟩)
      (fun p ↦ p.val.property.2.2.2.2.isCompact) (fun p ↦ p.val.property.2.2.2.2)
    have hz_mem : ∀ a ∈ c, z ∈ a.val.2 := fun a ha ↦ by
      obtain ⟨b, hb, hba⟩ := hnot_max a ha
      exact hba (mem_iInter.mp hz_inter ⟨b, hb⟩)
    obtain ⟨a₀, ha₀⟩ := hc_ne
    obtain ⟨ub, -, hub_sub⟩ := hstep z a₀ (hz_mem a₀ ha₀)
    exact ⟨ub, fun a ha ↦ Or.inr (hub_sub a (hz_mem a ha))⟩
  -- Step 3: Apply Zorn's lemma to obtain a maximal element `m`, and split at any `z ∈ m.1.2`.
  obtain ⟨m, hm_max⟩ := exists_maximal_of_nonempty_chains_bounded hchains hr_trans
  obtain ⟨z, hzm⟩ := m.property.2.1
  obtain ⟨m', hm'_z, hm'_sub⟩ := hstep z m hzm
  rcases hm_max m' (Or.inr (hm'_sub m hzm)) with heq | hm_sub
  · have hzy : z = m.val.1 := hm'_z.symm.trans (congrArg (fun s : S ↦ s.val.1) heq)
    exact m.property.2.2.2.1 (hzy ▸ hzm) rfl
  · have hm_in_m : m.val.1 ∈ m.val.2 := hm'_sub m hzm (subset_union_left (hm_sub (Or.inr rfl)))
    exact m.property.2.2.2.1 hm_in_m rfl

/-- **Moore's Non-Cut-Point Theorem (1923)**: every nontrivial compact connected T₁ space contains
at least two distinct non-cut points `p ≠ q` with connected complements `{p}ᶜ` and `{q}ᶜ`. -/
theorem exists_two_isConnected_compl [CompactSpace X] [ConnectedSpace X] [T1Space X]
    [Nontrivial X] :
    ∃ p q : X, p ≠ q ∧ IsConnected ({p}ᶜ : Set X) ∧ IsConnected ({q}ᶜ : Set X) := by
  by_cases hall : ∀ x : X, IsConnected ({x}ᶜ : Set X)
  · obtain ⟨p, q, hpq⟩ := exists_pair_ne X
    exact ⟨p, q, hpq, hall p, hall q⟩
  · push Not at hall
    obtain ⟨x₀, hx₀⟩ := hall
    obtain ⟨v₀, hv₀⟩ := exists_ne x₀
    obtain ⟨U, V, hU, hV, hUne, hVne, hdisj, huniv, _⟩ :=
      exists_open_separation_of_not_isConnected isClosed_singleton.isOpen_compl hv₀ hx₀
    obtain ⟨p, hpU, hp⟩ := exists_not_isCutPoint_mem_of_separation hU hV hUne hVne hdisj huniv
    obtain ⟨q, hqV, hq⟩ := exists_not_isCutPoint_mem_of_separation hV hU hVne hUne hdisj.symm
      (union_comm V U ▸ huniv)
    exact ⟨p, q, fun heq ↦ disjoint_left.mp hdisj hpU (heq ▸ hqV), hp, hq⟩

private lemma not_isCutPoint_of_isConnected_compl_subtype {K : Set X}
    {x : K} (hx_conn : IsConnected ({x}ᶜ : Set K)) : ¬ K.IsCutPoint x.val := by
  intro hcut
  have himg : (Subtype.val : K → X) '' ({x}ᶜ : Set K) = K \ {x.val} := by
    ext y
    simp only [mem_image, mem_compl_iff, mem_singleton_iff, mem_sdiff, Subtype.exists]
    exact ⟨fun ⟨z, hzK, hzx, hzy⟩ ↦ ⟨hzy ▸ hzK, fun h ↦ hzx (Subtype.ext (hzy.trans h))⟩,
      fun ⟨hyK, hyx⟩ ↦ ⟨y, hyK, fun h ↦ hyx (congrArg Subtype.val h), rfl⟩⟩
  have hpre : IsPreconnected (K \ {x.val}) :=
    himg ▸ (hx_conn.image Subtype.val continuous_subtypeVal.continuousOn).isPreconnected
  exact hcut.2.2 hpre

/-- **Nadler Theorem 6.6**: if `K` is a continuum in a `T₁` space, `p ∈ K`, and
`K \ {p} = A ∪ B` where `A` is nonempty and `A, B` are separated (`Disjoint (closure A) B` and
`Disjoint A (closure B)`), then `A` contains a non-cut point of `K`. -/
theorem IsContinuum.exists_not_isCutPoint_of_sdiff_singleton_eq_union [T1Space X]
    {K A B : Set X} {p : X} (hK : IsContinuum K) (hpK : p ∈ K)
    (hsdiff : K \ {p} = A ∪ B) (hA_ne : A.Nonempty)
    (hAB : Disjoint (closure A) B) (hBA : Disjoint A (closure B)) :
    ∃ x ∈ A, ¬ K.IsCutPoint x := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  have : ConnectedSpace K := isConnected_iff_connectedSpace.mp hK.isConnected
  by_cases hB_ne : B.Nonempty
  · let U : Set K := Subtype.val ⁻¹' ((closure B ∪ {p})ᶜ)
    let V : Set K := Subtype.val ⁻¹' ((closure A ∪ {p})ᶜ)
    have hU : IsOpen U :=
      (isClosed_closure.union isClosed_singleton).isOpen_compl.preimage continuous_subtypeVal
    have hV : IsOpen V :=
      (isClosed_closure.union isClosed_singleton).isOpen_compl.preimage continuous_subtypeVal
    have hU_eq : U = Subtype.val ⁻¹' A := by
      ext y
      simp only [U, mem_preimage, mem_compl_iff, mem_union, mem_singleton_iff, not_or]
      constructor
      · rintro ⟨hnB, hyp⟩
        rcases (hsdiff ▸ ⟨y.property, hyp⟩ : y.val ∈ A ∪ B) with hyA | hyB
        · exact hyA
        · exact absurd (subset_closure hyB) hnB
      · intro hyA
        exact ⟨fun hclB ↦ disjoint_left.mp hBA hyA hclB,
          (hsdiff ▸ Or.inl hyA : y.val ∈ K \ {p}).2⟩
    have hV_eq : V = Subtype.val ⁻¹' B := by
      ext y
      simp only [V, mem_preimage, mem_compl_iff, mem_union, mem_singleton_iff, not_or]
      constructor
      · rintro ⟨hnA, hyp⟩
        rcases (hsdiff ▸ ⟨y.property, hyp⟩ : y.val ∈ A ∪ B) with hyA | hyB
        · exact absurd (subset_closure hyA) hnA
        · exact hyB
      · intro hyB
        exact ⟨fun hclA ↦ disjoint_left.mp hAB hclA hyB,
          (hsdiff ▸ Or.inr hyB : y.val ∈ K \ {p}).2⟩
    obtain ⟨a, haA⟩ := hA_ne
    obtain ⟨b, hbB⟩ := hB_ne
    have hUne : U.Nonempty :=
      ⟨⟨a, (hsdiff ▸ Or.inl haA : a ∈ K \ {p}).1⟩, hU_eq.symm ▸ haA⟩
    have hVne : V.Nonempty :=
      ⟨⟨b, (hsdiff ▸ Or.inr hbB : b ∈ K \ {p}).1⟩, hV_eq.symm ▸ hbB⟩
    have hdisj_AB : Disjoint A B := hAB.mono_left subset_closure
    have hdisj : Disjoint U V := by
      rw [hU_eq, hV_eq]
      exact disjoint_left.mpr fun y hyA hyB ↦ disjoint_left.mp hdisj_AB hyA hyB
    have huniv : U ∪ V = ({(⟨p, hpK⟩ : K)}ᶜ : Set K) := by
      rw [hU_eq, hV_eq]
      ext y
      simp only [mem_union, mem_preimage, mem_compl_iff, mem_singleton_iff, Subtype.ext_iff]
      exact (Set.ext_iff.mp hsdiff y.val).symm.trans ⟨fun h ↦ h.2, fun h ↦ ⟨y.property, h⟩⟩
    obtain ⟨x, hxU, hx_conn⟩ := exists_not_isCutPoint_mem_of_separation hU hV hUne hVne hdisj huniv
    exact ⟨x.val, (Set.ext_iff.mp hU_eq x).mp hxU,
      not_isCutPoint_of_isConnected_compl_subtype hx_conn⟩
  · rw [not_nonempty_iff_eq_empty] at hB_ne
    subst hB_ne
    rw [union_empty] at hsdiff
    obtain ⟨a, haA⟩ := hA_ne
    have haKp : a ∈ K \ {p} := hsdiff ▸ haA
    have : Nontrivial K := ⟨⟨⟨a, haKp.1⟩, ⟨p, hpK⟩, fun h ↦ haKp.2 (congrArg Subtype.val h)⟩⟩
    obtain ⟨x, y, hxy, hx_conn, hy_conn⟩ := exists_two_isConnected_compl (X := K)
    by_cases hxp : x.val = p
    · have hyp : y.val ≠ p := fun h ↦ hxy (Subtype.ext (hxp.trans h.symm))
      exact ⟨y.val, hsdiff ▸ ⟨y.property, hyp⟩, not_isCutPoint_of_isConnected_compl_subtype hy_conn⟩
    · exact ⟨x.val, hsdiff ▸ ⟨x.property, hxp⟩, not_isCutPoint_of_isConnected_compl_subtype hx_conn⟩

/-- **Nadler Theorem 6.17 (two non-cut points)**: every nondegenerate continuum in a `T₁` space
contains at least two distinct non-cut points. -/
theorem IsContinuum.exists_two_not_isCutPoint [T1Space X] {K : Set X} (hK : IsContinuum K)
    (hnt : K.Nontrivial) :
    ∃ x y : X, x ∈ K ∧ y ∈ K ∧ x ≠ y ∧ ¬ K.IsCutPoint x ∧ ¬ K.IsCutPoint y := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  have : ConnectedSpace K := isConnected_iff_connectedSpace.mp hK.isConnected
  have : Nontrivial K := nontrivial_coe_sort.mpr hnt
  obtain ⟨x, y, hxy, hx_conn, hy_conn⟩ := exists_two_isConnected_compl (X := K)
  exact ⟨x.val, y.val, x.property, y.property, Subtype.coe_injective.ne hxy,
    not_isCutPoint_of_isConnected_compl_subtype hx_conn,
    not_isCutPoint_of_isConnected_compl_subtype hy_conn⟩

/-- **Nadler Theorem 6.17 (distinct non-cut point)**: in a `T₁` space, for any nondegenerate
continuum `K` and any point `p : X`, there exists a non-cut point `x ∈ K` with `x ≠ p`. -/
theorem IsContinuum.exists_ne_and_not_isCutPoint [T1Space X] {K : Set X} (hK : IsContinuum K)
    (hnt : K.Nontrivial) (p : X) : ∃ x ∈ K, x ≠ p ∧ ¬ K.IsCutPoint x := by
  obtain ⟨x, y, hxK, hyK, hxy, hx_not, hy_not⟩ := hK.exists_two_not_isCutPoint hnt
  by_cases hxp : x = p
  · exact ⟨y, hyK, fun hyp ↦ hxy (hxp.trans hyp.symm), hy_not⟩
  · exact ⟨x, hxK, hxp, hx_not⟩

end CutPointSeparations

/-! ### 2. Order-topological recognition and the Moore–Bing arc characterization -/

section ArcCharacterization

open Set

variable {X : Type*}

private lemma exists_isLUB_of_compact_orderTopology [LinearOrder X] [TopologicalSpace X]
    [OrderTopology X] [CompactSpace X] {S : Set X} (hS : S.Nonempty) :
    ∃ x : X, IsLUB S x := by
  obtain ⟨m, hm_cl, hm_max⟩ := isClosed_closure.isCompact.exists_isGreatest hS.closure
  exact ⟨m, fun _ hs ↦ hm_max (subset_closure hs), fun _ hu ↦ closure_minimal hu isClosed_Iic hm_cl⟩

private lemma exists_mem_dense_rat_btwn {D : Type*} [LinearOrder D] (e : D ≃o Ioo (0 : ℚ) 1)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) :
    ∃ d : D, a < ((e d : ℚ) : ℝ) ∧ ((e d : ℚ) : ℝ) < b := by
  obtain ⟨q, haq, hqb⟩ := exists_rat_btwn hab
  have hq : q ∈ Ioo (0 : ℚ) 1 :=
    ⟨by exact_mod_cast ha.trans_lt haq, by exact_mod_cast hqb.trans_le hb⟩
  obtain ⟨d, hd⟩ := e.surjective ⟨q, hq⟩
  have hdq : ((e d : ℚ) : ℝ) = q := by simp [hd]
  exact ⟨d, hdq ▸ haq, hdq ▸ hqb⟩

private lemma nonempty_orderIso_unitInterval_of_dense_iso [LinearOrder X] [DenselyOrdered X]
    [TopologicalSpace X] [OrderTopology X] [CompactSpace X] {bot top : X}
    (hbot : ∀ x : X, bot ≤ x) (htop : ∀ x : X, x ≤ top) (D : Set X) (hDd : Dense D)
    (hD_bot : bot ∉ D) (e : D ≃o Ioo (0 : ℚ) 1) : Nonempty (X ≃o unitInterval) := by
  let S_below (x : X) : Set ℝ :=
    insert (0 : ℝ) ((fun d : D ↦ ((e d : ℚ) : ℝ)) '' { d : D | (d : X) ≤ x })
  let f (x : X) : ℝ := sSup (S_below x)
  have hSne : ∀ x : X, (S_below x).Nonempty := fun x ↦ ⟨0, mem_insert 0 _⟩
  have hUb : ∀ x : X, 1 ∈ upperBounds (S_below x) := by
    rintro x r (rfl | ⟨d, -, rfl⟩)
    · exact zero_le_one
    · exact (Rat.cast_le.mpr (e d).property.2.le).trans_eq Rat.cast_one
  have hBdd : ∀ x : X, BddAbove (S_below x) := fun x ↦ ⟨1, hUb x⟩
  have hf0 : ∀ x : X, 0 ≤ f x := fun x ↦ le_csSup (hBdd x) (mem_insert 0 _)
  have hf1 : ∀ x : X, f x ≤ 1 := fun x ↦ csSup_le (hSne x) (hUb x)
  let F (x : X) : unitInterval := ⟨f x, hf0 x, hf1 x⟩
  -- Step 1: Strict monotonicity of the Dedekind-cut map `F` via density of `D`.
  have hF_strict : StrictMono F := by
    intro x y hxy
    rw [← Subtype.coe_lt_coe]
    obtain ⟨d₁, hd₁D, hd₁I⟩ := hDd.exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr hxy)
    obtain ⟨d₂, hd₂D, hd₂I⟩ := hDd.exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr hd₁I.2)
    have hfx_le : f x ≤ ((e ⟨d₁, hd₁D⟩ : ℚ) : ℝ) := by
      refine csSup_le (hSne x) ?_
      rintro r (rfl | ⟨d, hd_le, rfl⟩)
      · exact Rat.cast_nonneg.mpr (e ⟨d₁, hd₁D⟩).property.1.le
      · exact Rat.cast_le.mpr
          (e.strictMono (Subtype.mk_lt_mk.mpr (lt_of_le_of_lt hd_le hd₁I.1))).le
    have hd₁_lt_d₂ : ((e ⟨d₁, hd₁D⟩ : ℚ) : ℝ) < ((e ⟨d₂, hd₂D⟩ : ℚ) : ℝ) :=
      Rat.cast_lt.mpr (e.strictMono (Subtype.mk_lt_mk.mpr hd₂I.1))
    have hd₂_le_fy : ((e ⟨d₂, hd₂D⟩ : ℚ) : ℝ) ≤ f y :=
      le_csSup (hBdd y) (Or.inr ⟨⟨d₂, hd₂D⟩, hd₂I.2.le, rfl⟩)
    exact lt_of_le_of_lt hfx_le (lt_of_lt_of_le hd₁_lt_d₂ hd₂_le_fy)
  -- Step 2: Surjectivity of `F` onto `unitInterval` by compact least upper bounds.
  have hF_surj : Function.Surjective F := by
    intro t
    by_cases ht0 : (t : ℝ) = 0
    · refine ⟨bot, Subtype.ext ?_⟩
      have hS_bot : S_below bot = {0} := by
        refine Subset.antisymm ?_ (singleton_subset_iff.mpr (mem_insert 0 _))
        rintro r (rfl | ⟨d, hd_le, rfl⟩)
        · exact mem_singleton 0
        · exact absurd ((le_antisymm hd_le (hbot d.val)) ▸ d.property) hD_bot
      simp only [F, f, hS_bot, csSup_singleton, ht0]
    by_cases ht1 : (t : ℝ) = 1
    · refine ⟨top, Subtype.ext ?_⟩
      dsimp only [F]
      rw [ht1]
      refine le_antisymm (hf1 top) ?_
      by_contra! hlt
      obtain ⟨d, hmd, _⟩ := exists_mem_dense_rat_btwn e
        (le_max_left 0 (f top)) le_rfl (max_lt zero_lt_one hlt)
      have hq_le : ((e d : ℚ) : ℝ) ≤ f top :=
        le_csSup (hBdd top) (Or.inr ⟨d, htop d.val, rfl⟩)
      exact hmd.not_ge (hq_le.trans (le_max_right 0 (f top)))
    have ht_pos : 0 < (t : ℝ) := lt_of_le_of_ne t.property.1 (Ne.symm ht0)
    have ht_lt1 : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 ht1
    let SA : Set X := { a : X | ∃ d : D, (d : X) = a ∧ ((e d : ℚ) : ℝ) < (t : ℝ) }
    have hSA_ne : SA.Nonempty := by
      obtain ⟨d, _, hdt⟩ := exists_mem_dense_rat_btwn e le_rfl ht_lt1.le ht_pos
      exact ⟨d.val, d, rfl, hdt⟩
    obtain ⟨x₀, hx₀_lub⟩ := exists_isLUB_of_compact_orderTopology hSA_ne
    refine ⟨x₀, Subtype.ext (le_antisymm ?_ ?_)⟩
    · by_contra! hgt
      obtain ⟨r, hr_mem, htr⟩ := (lt_csSup_iff (hBdd x₀) (hSne x₀)).mp hgt
      rcases hr_mem with rfl | ⟨d, hd_le, rfl⟩
      · exact htr.not_ge ht_pos.le
      · obtain ⟨d', htd', hd'd⟩ := exists_mem_dense_rat_btwn e
          ht_pos.le ((Rat.cast_le.mpr (e d).property.2.le).trans_eq Rat.cast_one) htr
        have hd'_lt_d : d' < d := e.strictMono.lt_iff_lt.mp (by exact_mod_cast hd'd)
        have hd'_lt_x₀ : (d' : X) < x₀ := lt_of_lt_of_le hd'_lt_d hd_le
        have hnot_ub : ¬ ((d' : X) ∈ upperBounds SA) :=
          fun hub ↦ hd'_lt_x₀.not_ge (hx₀_lub.2 hub)
        rw [upperBounds, mem_ofPred_eq] at hnot_ub
        push Not at hnot_ub
        obtain ⟨_, ⟨d₀, rfl, hd₀t⟩, hd'_lt_d₀⟩ := hnot_ub
        have hd'_lt_ed₀ : ((e d' : ℚ) : ℝ) < ((e d₀ : ℚ) : ℝ) :=
          Rat.cast_lt.mpr (e.strictMono (Subtype.coe_lt_coe.mp hd'_lt_d₀))
        exact htd'.not_ge (hd'_lt_ed₀.trans hd₀t).le
    · by_contra! hlt
      obtain ⟨d, hmd, hdt⟩ := exists_mem_dense_rat_btwn e
        (le_max_left 0 (f x₀)) ht_lt1.le (max_lt ht_pos hlt)
      have hd_SA : (d : X) ∈ SA := ⟨d, rfl, hdt⟩
      have hq_le : ((e d : ℚ) : ℝ) ≤ f x₀ :=
        le_csSup (hBdd x₀) (Or.inr ⟨d, hx₀_lub.1 hd_SA, rfl⟩)
      exact hmd.not_ge (hq_le.trans (le_max_right 0 (f x₀)))
  exact ⟨hF_strict.orderIsoOfSurjective F hF_surj⟩

/-- Any nontrivial compact connected second-countable linear order equipped with its order topology
is a topological arc (`Nonempty (X ≃ₜ unitInterval)`). -/
theorem isTopologicalArc_of_orderTopology [LinearOrder X] [TopologicalSpace X]
    [OrderTopology X] [CompactSpace X] [ConnectedSpace X] [SecondCountableTopology X]
    [Nontrivial X] : IsTopologicalArc X := by
  obtain ⟨bot, -, hbot⟩ := isCompact_univ.exists_isLeast (univ_nonempty (α := X))
  obtain ⟨top, -, htop⟩ := isCompact_univ.exists_isGreatest (univ_nonempty (α := X))
  have hbot_mem : ∀ x : X, bot ≤ x := fun x ↦ hbot (mem_univ x)
  have htop_mem : ∀ x : X, x ≤ top := fun x ↦ htop (mem_univ x)
  have hbt : bot < top := by
    refine lt_of_le_of_ne (hbot_mem top) fun heq ↦ ?_
    obtain ⟨a, b, hab⟩ := exists_pair_ne X
    exact hab (le_antisymm ((htop_mem a).trans (heq ▸ hbot_mem b))
      ((htop_mem b).trans (heq ▸ hbot_mem a)))
  have : DenselyOrdered X := denselyOrdered_of_preconnectedSpace
  obtain ⟨D, hDc, hDd, hD_bot, hD_top⟩ := exists_countable_dense_no_bot_top X
  have : Countable D := hDc.to_subtype
  have : Nonempty D := by
    obtain ⟨d, hdD, _⟩ := hDd.exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr hbt)
    exact ⟨⟨d, hdD⟩⟩
  have : DenselyOrdered D := ⟨fun ⟨_, _⟩ ⟨_, _⟩ hab ↦ by
    obtain ⟨c, hcD, hcI⟩ := hDd.exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr hab)
    exact ⟨⟨c, hcD⟩, hcI.1, hcI.2⟩⟩
  have : NoMinOrder D := ⟨fun ⟨_, ha⟩ ↦ by
    have hba : bot < _ := (hbot_mem _).lt_of_ne fun heq ↦ hD_bot bot hbot_mem (heq ▸ ha)
    obtain ⟨b, hbD, hbI⟩ := hDd.exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr hba)
    exact ⟨⟨b, hbD⟩, hbI.2⟩⟩
  have : NoMaxOrder D := ⟨fun ⟨_, ha⟩ ↦ by
    have hat : _ < top := (htop_mem _).lt_of_ne fun heq ↦ hD_top top htop_mem (heq ▸ ha)
    obtain ⟨b, hbD, hbI⟩ := hDd.exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr hat)
    exact ⟨⟨b, hbD⟩, hbI.1⟩⟩
  have : DenselyOrdered (Ioo (0 : ℚ) 1) := ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ hab ↦ by
    obtain ⟨c, hac, hcb⟩ := exists_between (show (a : ℚ) < b from hab)
    exact ⟨⟨c, ha.1.trans hac, hcb.trans hb.2⟩, hac, hcb⟩⟩
  have : Nonempty (Ioo (0 : ℚ) 1) := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
  obtain ⟨e⟩ := Order.iso_of_countable_dense D (Ioo (0 : ℚ) 1)
  obtain ⟨F⟩ := nonempty_orderIso_unitInterval_of_dense_iso hbot_mem htop_mem D hDd
    (fun h ↦ hD_bot bot hbot_mem h) e
  exact isTopologicalArc_iff.mpr ⟨F.toHomeomorph⟩

section SeparationOrderHelpers

variable [TopologicalSpace X]

private noncomputable def sepPiece (p x : X) : Set X := connectedComponentIn ({x}ᶜ) p

private structure SepCarrier (α : Type*) where
  val : α

private lemma ne_and_isConnected_compl_of_forall_ne [CompactSpace X] [ConnectedSpace X]
    [T2Space X] [Nontrivial X] {p q : X}
    (hpq_cut : ∀ z : X, z ≠ p → z ≠ q → ¬ IsConnected ({z}ᶜ : Set X)) :
    p ≠ q ∧ IsConnected ({p}ᶜ : Set X) ∧ IsConnected ({q}ᶜ : Set X) := by
  obtain ⟨a, b, hab, ha, hb⟩ := exists_two_isConnected_compl (X := X)
  have ha_mem : a = p ∨ a = q := by
    by_contra! h; exact hpq_cut a h.1 h.2 ha
  have hb_mem : b = p ∨ b = q := by
    by_contra! h; exact hpq_cut b h.1 h.2 hb
  have hpq : p ≠ q := by
    intro heq
    subst heq
    rcases ha_mem with h1 | h1 <;> rcases hb_mem with h2 | h2 <;> exact hab (h1.trans h2.symm)
  refine ⟨hpq, ?_, ?_⟩
  · rcases ha_mem with rfl | rfl
    · exact ha
    · rcases hb_mem with rfl | rfl
      · exact hb
      · exact absurd rfl hab
  · rcases ha_mem with rfl | rfl
    · rcases hb_mem with rfl | rfl
      · exact absurd rfl hab
      · exact hb
    · exact ha

private lemma not_both_mem_of_separation [CompactSpace X] [ConnectedSpace X] [T2Space X]
    {p q x : X} (hpq_cut : ∀ z : X, z ≠ p → z ≠ q → ¬ IsConnected ({z}ᶜ : Set X))
    {A B : Set X} (hA : IsOpen A) (hB : IsOpen B) (hBne : B.Nonempty) (hdisj : Disjoint A B)
    (huniv : A ∪ B = ({x}ᶜ : Set X)) (hpA : p ∈ A) (hqA : q ∈ A) : False := by
  obtain ⟨r, hrB, hr_conn⟩ := exists_not_isCutPoint_mem_of_separation hB hA hBne ⟨p, hpA⟩
    hdisj.symm (union_comm B A ▸ huniv)
  have hrp : r ≠ p := fun heq ↦ disjoint_left.mp hdisj (heq ▸ hpA) hrB
  have hrq : r ≠ q := fun heq ↦ disjoint_left.mp hdisj (heq ▸ hqA) hrB
  exact hpq_cut r hrp hrq hr_conn

private lemma isConnected_piece_of_separation [CompactSpace X] [ConnectedSpace X] [T2Space X]
    {p q x : X} (hpq_cut : ∀ z : X, z ≠ p → z ≠ q → ¬ IsConnected ({z}ᶜ : Set X))
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hdisj : Disjoint U V)
    (huniv : U ∪ V = ({x}ᶜ : Set X)) (hpU : p ∈ U) (hqV : q ∈ V) : IsConnected U := by
  by_contra hnc
  obtain ⟨U₁, U₂, hU₁, hU₂, _, hU₂ne, hdisjU, hunivU, hpU₁⟩ :=
    exists_open_separation_of_not_isConnected hU hpU hnc
  have hU₁V_open : IsOpen (U₁ ∪ V) := hU₁.union hV
  have hdisj_sep : Disjoint (U₁ ∪ V) U₂ := by
    rw [disjoint_union_left]
    exact ⟨hdisjU, (hdisj.mono_left (hunivU ▸ subset_union_right)).symm⟩
  have huniv_sep : (U₁ ∪ V) ∪ U₂ = ({x}ᶜ : Set X) := by
    rw [union_right_comm, hunivU, huniv]
  exact not_both_mem_of_separation hpq_cut hU₁V_open hU₂ hU₂ne hdisj_sep huniv_sep
    (Or.inl hpU₁) (Or.inr hqV)

private lemma sepPiece_separation [CompactSpace X] [ConnectedSpace X] [T2Space X]
    {p q : X} (hpq : p ≠ q) (hp : IsConnected ({p}ᶜ : Set X))
    (hq : IsConnected ({q}ᶜ : Set X))
    (hpq_cut : ∀ z : X, z ≠ p → z ≠ q → ¬ IsConnected ({z}ᶜ : Set X)) (x : X) :
    IsOpen (sepPiece p x) ∧ IsOpen (sepPiece q x) ∧ Disjoint (sepPiece p x) (sepPiece q x) ∧
      sepPiece p x ∪ sepPiece q x = ({x}ᶜ : Set X) ∧
      IsConnected (sepPiece p x ∪ {x}) ∧ IsConnected (sepPiece q x ∪ {x}) := by
  by_cases hxp : x = p
  · obtain rfl : x = p := hxp
    have hL : sepPiece x x = ∅ := connectedComponentIn_eq_empty (fun h ↦ h rfl)
    have hR : sepPiece q x = ({x}ᶜ : Set X) := hp.isPreconnected.connectedComponentIn hpq.symm
    rw [hL, hR]
    refine ⟨isOpen_empty, isClosed_singleton.isOpen_compl, disjoint_bot_left, empty_union _,
      ?_, ?_⟩
    · simpa using isConnected_singleton
    · simpa [compl_union_self] using isConnected_univ
  by_cases hxq : x = q
  · obtain rfl : x = q := hxq
    have hL : sepPiece p x = ({x}ᶜ : Set X) := hq.isPreconnected.connectedComponentIn hpq
    have hR : sepPiece x x = ∅ := connectedComponentIn_eq_empty (fun h ↦ h rfl)
    rw [hL, hR]
    refine ⟨isClosed_singleton.isOpen_compl, isOpen_empty, disjoint_bot_right, union_empty _,
      ?_, ?_⟩
    · simpa [compl_union_self] using isConnected_univ
    · simpa using isConnected_singleton
  obtain ⟨U, V, hU, hV, _, hVne, hdisj, huniv, hpU⟩ :=
    exists_open_separation_of_not_isConnected isClosed_singleton.isOpen_compl
      (Ne.symm hxp : p ∈ ({x}ᶜ : Set X)) (hpq_cut x hxp hxq)
  have hqV : q ∈ V := by
    have hq_mem : q ∈ U ∪ V := huniv.symm ▸ (Ne.symm hxq : q ∈ ({x}ᶜ : Set X))
    refine hq_mem.resolve_left fun hqU ↦ ?_
    exact not_both_mem_of_separation hpq_cut hU hV hVne hdisj huniv hpU hqU
  have hU_conn : IsConnected U :=
    isConnected_piece_of_separation hpq_cut hU hV hdisj huniv hpU hqV
  have hpq_cut' : ∀ z : X, z ≠ q → z ≠ p → ¬ IsConnected ({z}ᶜ : Set X) :=
    fun z hzq hzp ↦ hpq_cut z hzp hzq
  have hV_conn : IsConnected V :=
    isConnected_piece_of_separation hpq_cut' hV hU hdisj.symm (union_comm V U ▸ huniv) hqV hpU
  have hU_eq : sepPiece p x = U := by
    refine Subset.antisymm ?_ (hU_conn.isPreconnected.subset_connectedComponentIn hpU
      (huniv ▸ subset_union_left))
    exact isPreconnected_connectedComponentIn.subset_left_of_subset_union hU hV hdisj
      (huniv ▸ connectedComponentIn_subset _ _)
      ⟨p, mem_connectedComponentIn (huniv ▸ Or.inl hpU), hpU⟩
  have hV_eq : sepPiece q x = V := by
    refine Subset.antisymm ?_ (hV_conn.isPreconnected.subset_connectedComponentIn hqV
      (huniv ▸ subset_union_right))
    exact isPreconnected_connectedComponentIn.subset_right_of_subset_union hU hV hdisj
      (huniv ▸ connectedComponentIn_subset _ _)
      ⟨q, mem_connectedComponentIn (huniv ▸ Or.inr hqV), hqV⟩
  rw [hU_eq, hV_eq]
  exact ⟨hU, hV, hdisj, huniv, isConnected_union_singleton_of_separation hU hV hdisj huniv,
    isConnected_union_singleton_of_separation hV hU hdisj.symm (union_comm V U ▸ huniv)⟩

private lemma sepPiece_subset_of_mem [CompactSpace X] [ConnectedSpace X] [T2Space X]
    {p q : X} (hpq : p ≠ q) (hp : IsConnected ({p}ᶜ : Set X))
    (hq : IsConnected ({q}ᶜ : Set X))
    (hpq_cut : ∀ z : X, z ≠ p → z ≠ q → ¬ IsConnected ({z}ᶜ : Set X))
    {x y : X} (hxy : x ∈ sepPiece p y) :
    sepPiece p x ∪ {x} ⊆ sepPiece p y ∧ y ∈ sepPiece q x := by
  have hy_spec := sepPiece_separation hpq hp hq hpq_cut y
  have hx_spec := sepPiece_separation hpq hp hq hpq_cut x
  have hxy_ne : x ≠ y := fun heq ↦ (connectedComponentIn_subset ({y}ᶜ) p hxy) heq
  have hyp : y ≠ p := by
    rintro rfl
    have hempty : sepPiece y y = ∅ := connectedComponentIn_eq_empty (fun h ↦ h rfl)
    rw [hempty] at hxy
    exact hxy
  by_cases hxp : x = p
  · obtain rfl : x = p := hxp
    have hL_empty : sepPiece x x = ∅ := connectedComponentIn_eq_empty (fun h ↦ h rfl)
    have hR_compl : sepPiece q x = ({x}ᶜ : Set X) :=
      hp.isPreconnected.connectedComponentIn hpq.symm
    have hx_in_Ly : x ∈ sepPiece x y := mem_connectedComponentIn (Ne.symm hyp)
    refine ⟨?_, ?_⟩
    · rw [hL_empty, empty_union, singleton_subset_iff]; exact hx_in_Ly
    · rw [hR_compl]; exact hxy_ne.symm
  have hxq : x ≠ q := by
    rintro rfl
    have hq_in_Ry : x ∈ sepPiece x y := mem_connectedComponentIn hxy_ne
    exact disjoint_left.mp hy_spec.2.2.1 hxy hq_in_Ry
  have hyx_R : y ∈ sepPiece q x := by
    have hRy_sub : sepPiece q y ∪ {y} ⊆ ({x}ᶜ : Set X) := by
      rintro w (hw | rfl)
      · exact fun hwx ↦ disjoint_left.mp hy_spec.2.2.1 (hwx ▸ hxy) hw
      · exact hxy_ne.symm
    rw [← hx_spec.2.2.2.1] at hRy_sub
    have hq_mem : q ∈ (sepPiece q y ∪ {y}) ∩ sepPiece q x := by
      by_cases hyq : y = q
      · obtain rfl : y = q := hyq
        exact ⟨Or.inr rfl, mem_connectedComponentIn (Ne.symm hxq)⟩
      · exact ⟨Or.inl (mem_connectedComponentIn (Ne.symm hyq)),
          mem_connectedComponentIn (Ne.symm hxq)⟩
    have hsub := hy_spec.2.2.2.2.2.isPreconnected.subset_right_of_subset_union
      hx_spec.1 hx_spec.2.1 hx_spec.2.2.1 hRy_sub ⟨q, hq_mem⟩
    exact hsub (Or.inr rfl)
  refine ⟨?_, hyx_R⟩
  have hLx_sub : sepPiece p x ∪ {x} ⊆ ({y}ᶜ : Set X) := by
    rintro w (hw | rfl)
    · exact fun hwy ↦ disjoint_left.mp hx_spec.2.2.1 hw (hwy ▸ hyx_R)
    · exact hxy_ne
  rw [← hy_spec.2.2.2.1] at hLx_sub
  have hp_mem : p ∈ (sepPiece p x ∪ {x}) ∩ sepPiece p y :=
    ⟨Or.inl (mem_connectedComponentIn (Ne.symm hxp)), mem_connectedComponentIn (Ne.symm hyp)⟩
  exact hx_spec.2.2.2.2.1.isPreconnected.subset_left_of_subset_union
    hy_spec.1 hy_spec.2.1 hy_spec.2.2.1 hLx_sub ⟨p, hp_mem⟩

end SeparationOrderHelpers

variable {X : Type*}

/-- **Moore–Bing Characterization of the Topological Arc (Sufficiency)**: in a nontrivial compact
connected Hausdorff second-countable space `X`, if all points other than `p` and `q` are cut points
(i.e. `{z}ᶜ` is disconnected for every `z ≠ p, q`), then `X` is a topological arc. -/
theorem isTopologicalArc_of_forall_ne_not_isConnected_compl [TopologicalSpace X] [CompactSpace X]
    [ConnectedSpace X] [T2Space X] [SecondCountableTopology X] [Nontrivial X] (p q : X)
    (hpq_cut : ∀ z : X, z ≠ p → z ≠ q → ¬ IsConnected ({z}ᶜ : Set X)) :
    IsTopologicalArc X := by
  classical
  obtain ⟨hpq, hp, hq⟩ := ne_and_isConnected_compl_of_forall_ne hpq_cut
  have hpq_cut' : ∀ z : X, z ≠ q → z ≠ p → ¬ IsConnected ({z}ᶜ : Set X) :=
    fun z hzq hzp ↦ hpq_cut z hzp hzq
  have hmem_iff : ∀ x y : X, x ∈ sepPiece p y ↔ y ∈ sepPiece q x := fun x y ↦
    ⟨fun h ↦ (sepPiece_subset_of_mem hpq hp hq hpq_cut h).2,
      fun h ↦ (sepPiece_subset_of_mem hpq.symm hq hp hpq_cut' h).2⟩
  have hlt_irrefl : ∀ x : X, x ∉ sepPiece p x := fun x hx ↦
    (connectedComponentIn_subset ({x}ᶜ) p hx) rfl
  let lo : LinearOrder X :=
    { le := fun x y ↦ x = y ∨ x ∈ sepPiece p y
      lt := fun x y ↦ x ∈ sepPiece p y
      le_refl := fun _ ↦ Or.inl rfl
      le_trans := by
        rintro x y z (rfl | hxy) (rfl | hyz)
        · exact Or.inl rfl
        · exact Or.inr hyz
        · exact Or.inr hxy
        · exact Or.inr ((sepPiece_subset_of_mem hpq hp hq hpq_cut hyz).1 (Or.inl hxy))
      lt_iff_le_not_ge := by
        intro x y
        refine ⟨fun hxy ↦ ⟨Or.inr hxy, fun hyx ↦ ?_⟩, fun ⟨hxy, hyx⟩ ↦ ?_⟩
        · rcases hyx with rfl | hyx
          · exact hlt_irrefl _ hxy
          · have hR := (sepPiece_subset_of_mem hpq hp hq hpq_cut hxy).2
            exact disjoint_left.mp (sepPiece_separation hpq hp hq hpq_cut x).2.2.1 hyx hR
        · exact hxy.resolve_left fun heq ↦ hyx (Or.inl heq.symm)
      le_antisymm := by
        intro x y hxy hyx
        rcases hxy with rfl | hxy
        · rfl
        · rcases hyx with rfl | hyx
          · exact absurd hxy (hlt_irrefl _)
          · have hR := (sepPiece_subset_of_mem hpq hp hq hpq_cut hxy).2
            exact absurd hyx (fun h ↦ disjoint_left.mp
              (sepPiece_separation hpq hp hq hpq_cut x).2.2.1 h hR)
      le_total := by
        intro x y
        by_cases heq : x = y
        · exact Or.inl (Or.inl heq)
        · have hy_cov : y ∈ sepPiece p x ∪ sepPiece q x := by
            rw [(sepPiece_separation hpq hp hq hpq_cut x).2.2.2.1]
            exact Ne.symm heq
          rcases hy_cov with hyL | hyR
          · exact Or.inr (Or.inr hyL)
          · exact Or.inl (Or.inr ((hmem_iff x y).mpr hyR))
      toDecidableLE := fun _ _ ↦ Classical.propDecidable _ }
  let instLO : LinearOrder (SepCarrier X) :=
    @LinearOrder.lift' (SepCarrier X) X lo SepCarrier.val fun ⟨_⟩ ⟨_⟩ h ↦ congrArg SepCarrier.mk h
  let instTS : TopologicalSpace (SepCarrier X) := Preorder.topology (SepCarrier X)
  have instOT : OrderTopology (SepCarrier X) := ⟨rfl⟩
  let eqv : X ≃ SepCarrier X := ⟨SepCarrier.mk, SepCarrier.val, fun _ ↦ rfl, fun ⟨_⟩ ↦ rfl⟩
  have hCont : Continuous eqv := by
    rw [OrderTopology.continuous_iff]
    intro ⟨a⟩
    have ha_spec := sepPiece_separation hpq hp hq hpq_cut a
    have hIoi_eq : (eqv ⁻¹' Ioi ⟨a⟩) = sepPiece q a := by
      ext b
      exact hmem_iff a b
    have hIio_eq : (eqv ⁻¹' Iio ⟨a⟩) = sepPiece p a := rfl
    exact ⟨hIoi_eq ▸ ha_spec.2.1, hIio_eq ▸ ha_spec.1⟩
  let h : X ≃ₜ SepCarrier X := hCont.homeoOfEquivCompactToT2
  have instComp : CompactSpace (SepCarrier X) := h.compactSpace
  have instConn : ConnectedSpace (SepCarrier X) := h.connectedSpace_iff.mp ‹ConnectedSpace X›
  have instSec : SecondCountableTopology (SepCarrier X) := h.symm.secondCountableTopology
  have instNt : Nontrivial (SepCarrier X) := eqv.injective.nontrivial
  obtain ⟨f⟩ := isTopologicalArc_iff.mp (isTopologicalArc_of_orderTopology (X := SepCarrier X))
  exact isTopologicalArc_iff.mpr ⟨h.trans f⟩

/-- **Moore–Bing Characterization of the Topological Arc (1920 / 1948)**: a nontrivial compact
connected Hausdorff second-countable space `X` is a topological arc (`X ≃ₜ unitInterval`) if and
only if there exist two distinct points `p ≠ q` such that `{z}ᶜ` is connected if and only if
`z = p ∨ z = q`. -/
theorem isTopologicalArc_iff_exists_two_nonCutPoints [TopologicalSpace X] [CompactSpace X]
    [ConnectedSpace X] [T2Space X] [SecondCountableTopology X] [Nontrivial X] :
    IsTopologicalArc X ↔
      ∃ p q : X, p ≠ q ∧ ∀ z : X, IsConnected ({z}ᶜ : Set X) ↔ z = p ∨ z = q := by
  refine ⟨fun hX ↦ ?_, ?_⟩
  · obtain ⟨h⟩ := isTopologicalArc_iff.mp hX
    refine ⟨h.symm 0, h.symm 1, h.symm.injective.ne zero_ne_one, fun z ↦ ?_⟩
    rw [← hX.mem_endPoints_iff_isConnected_compl z, endPoints_of_homeomorph_unitInterval h.symm]
    rfl
  · rintro ⟨p, q, _, hpq⟩
    refine isTopologicalArc_of_forall_ne_not_isConnected_compl p q fun z hzp hzq hz ↦ ?_
    rcases (hpq z).mp hz with rfl | rfl
    · exact hzp rfl
    · exact hzq rfl

end ArcCharacterization

/-! ### 3. Domain witnesses on `unitInterval` and `Circle` -/

section Witnesses

open Set

/-- Positive witness: on `unitInterval`, `{t}ᶜ` is connected if and only if `t = 0` or `t = 1`. -/
theorem isConnected_compl_unitInterval_iff (t : unitInterval) :
    IsConnected ({t}ᶜ : Set unitInterval) ↔ t = 0 ∨ t = 1 := by
  rw [← isTopologicalArc_unitInterval.mem_endPoints_iff_isConnected_compl t,
    endPoints_unitInterval]
  rfl

/-- Positive non-vacuity witness for the Moore–Bing non-cut-point characterization on
`unitInterval`. -/
theorem exists_two_nonCutPoints_unitInterval :
    ∃ p q : unitInterval, p ≠ q ∧
      ∀ t : unitInterval, IsConnected ({t}ᶜ : Set unitInterval) ↔ t = p ∨ t = q :=
  ⟨0, 1, zero_ne_one, isConnected_compl_unitInterval_iff⟩

/-- Negative witness: every point complement `{z}ᶜ` on `Circle` is connected, so `Circle` has
no cut points. -/
theorem isConnected_compl_circle (z : Circle) : IsConnected ({z}ᶜ : Set Circle) := by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  have himg : Circle.exp '' Ioo t (t + 2 * Real.pi) = ({Circle.exp t}ᶜ : Set Circle) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨s, hs, rfl⟩ hst
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp hst
      have h0 : (0 : ℝ) < (m : ℝ) * (2 * Real.pi) := by linarith [hs.1]
      have h1 : (m : ℝ) * (2 * Real.pi) < ((1 : ℤ) : ℝ) * (2 * Real.pi) := by
        calc
          (m : ℝ) * (2 * Real.pi) = s - t := by linarith [hm]
          _ < 1 * (2 * Real.pi) := by linarith [hs.2]
          _ = ((1 : ℤ) : ℝ) * (2 * Real.pi) := by norm_num
      have hm_pos : (0 : ℤ) < m := Int.cast_pos.mp (pos_of_mul_pos_left h0 Real.two_pi_pos.le)
      have hm_lt1 : m < (1 : ℤ) := Int.cast_lt.mp (lt_of_mul_lt_mul_right h1 Real.two_pi_pos.le)
      omega
    · intro w hw
      let u : Circle := w / Circle.exp t
      have hu : u ≠ 1 := fun h ↦ hw (div_eq_one.mp h)
      let θ : ℝ := Complex.arg (u : ℂ)
      have hθ_ne : θ ≠ 0 := Circle.arg_eq_zero.not.mpr hu
      have hθ_gt : -Real.pi < θ := Complex.neg_pi_lt_arg (u : ℂ)
      have hθ_le : θ ≤ Real.pi := Complex.arg_le_pi (u : ℂ)
      rcases lt_or_gt_of_ne hθ_ne with hθ_neg | hθ_pos
      · refine ⟨t + (θ + 2 * Real.pi), ⟨by linarith, by linarith⟩, ?_⟩
        rw [Circle.exp_add, Circle.exp_add_two_pi, Circle.exp_arg, mul_comm]
        exact div_mul_cancel w (Circle.exp t)
      · refine ⟨t + θ, ⟨by linarith, by linarith [Real.pi_pos]⟩, ?_⟩
        rw [Circle.exp_add, Circle.exp_arg, mul_comm]
        exact div_mul_cancel w (Circle.exp t)
  exact himg ▸ (isConnected_Ioo (by linarith [Real.two_pi_pos])).image Circle.exp
    Circle.exp.continuous.continuousOn

/-- Negative witness: `Circle` is a compact connected metric space (with second-countable topology)
that is not a topological arc, illustrating sharpness of the two-non-cut-point characterization. -/
theorem not_isTopologicalArc_circle : ¬ IsTopologicalArc Circle := by
  intro h
  have : Nontrivial Circle := ⟨⟨1, -1, (Circle.neg_ne_self 1).symm⟩⟩
  obtain ⟨p, q, _, hpq⟩ := isTopologicalArc_iff_exists_two_nonCutPoints.mp h
  have h1 : (1 : Circle) = p ∨ (1 : Circle) = q := (hpq 1).mp (isConnected_compl_circle 1)
  have h2 : (-1 : Circle) = p ∨ (-1 : Circle) = q := (hpq (-1)).mp (isConnected_compl_circle (-1))
  let i : Circle := Circle.exp (Real.pi / 2)
  have hi : i = p ∨ i = q := (hpq i).mp (isConnected_compl_circle i)
  have h1_ne_neg1 : (1 : Circle) ≠ -1 := (Circle.neg_ne_self 1).symm
  have h1_ne_i : (1 : Circle) ≠ i := fun heq ↦ by
    have him := congrArg (fun z : Circle ↦ (z : ℂ).im) heq
    simp [i, Circle.coe_exp, Complex.exp_mul_I] at him
  have hneg1_ne_i : (-1 : Circle) ≠ i := fun heq ↦ by
    have him := congrArg (fun z : Circle ↦ (z : ℂ).im) heq
    simp [i, Circle.coe_exp, Complex.exp_mul_I] at him
  rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2 <;> rcases hi with hi | hi <;>
    first
    | exact h1_ne_neg1 h2.symm
    | exact h1_ne_i hi.symm
    | exact hneg1_ne_i (h2.trans hi.symm)

end Witnesses

end TopologicalSpace
