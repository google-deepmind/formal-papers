/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.Order.ScottLawson

import Mathlib.NumberTheory.Real.Irrational

/-!
# Local Directed-Complete Posets and Local Domains

Under standard Lean axioms, this module introduces unpointed *locally directed-complete preorders*
(`Order.IsLocalDirectedComplete`, called *local dcpos* when the order is antisymmetric) and *local
domains* (`Order.IsLocalDomain`), extending Mislove's domain theory of bounded-above directed
subsets on top of `Order.IsDirectedComplete` and `Order.IsContinuousPreorder`.

Whereas `Order.IsDirectedComplete` requires every nonempty upward-directed subset to admit a least
upper bound, `Order.IsLocalDirectedComplete` requires least upper bounds only for nonempty
upward-directed subsets that are bounded above (`BddAbove`). Combining local directed completeness
with `Order.IsContinuousPreorder` gives `Order.IsLocalDomain`.

## Main definitions

* `Order.IsLocalDirectedComplete`: mixin class asserting that every nonempty upward-directed
  bounded-above subset admits a least upper bound.
* `Order.localDirectedSup`: chosen least upper bound of a nonempty upward-directed bounded-above
  subset in a locally directed-complete preorder.
* `Order.IsLocalDomain`: unpointed local domain mixin combining `Order.IsLocalDirectedComplete`
  and `Order.IsContinuousPreorder`.

## Main results

* `Order.isLocalDirectedComplete_iff`, `Order.isLUB_localDirectedSup`,
  `Order.existsUnique_isLUB_of_bddAbove`: unfolding characterization, least-upper-bound property,
  and uniqueness in partial orders.
* `Order.instIsLocalDirectedCompleteOfIsDirectedComplete`,
  `Order.instIsLocalDirectedCompleteOfConditionallyCompleteLattice`,
  `Order.instIsLocalDirectedCompleteProd`, `Order.instIsLocalDirectedCompletePi`,
  `Order.IsLocalDirectedComplete.of_orderIso`, `Order.isLocalDirectedComplete_iff_of_orderIso`:
  permanence from directed-complete preorders, conditionally complete lattices, binary and indexed
  products, and order isomorphisms.
* `Order.isLocalDomain_iff`, `Order.instIsLocalDomainOfDirectedCompleteOfContinuous`,
  `Order.IsLocalDomain.of_orderIso`, `Order.isLocalDomain_iff_of_orderIso`: characterization,
  inheritance from continuous dcpos, and invariance under order isomorphism.
* `Order.isLocalDirectedComplete_nat`, `Order.isLocalDomain_nat`,
  `Order.not_isLocalDirectedComplete_rat`, `Order.not_isLocalDomain_rat`: positive and negative
  `[Nontrivial]` separating benchmarks (`ℕ` is a local domain that is not a dcpo, whereas `ℚ` fails
  local directed completeness).

## References

* G. Gierz, K. H. Hofmann, K. Keimel, J. D. Lawson, M. W. Mislove, and D. S. Scott,
  *A Compendium of Continuous Lattices*, Springer-Verlag, Berlin–New York (1980),
  ISBN `3-540-10111-X`, MR614752, `doi:10.1007/978-3-642-67678-9`.
* S. Abramsky and A. Jung, *Domain Theory*, in *Handbook of Logic in Computer Science, Vol. 3:
  Semantic Structures* (S. Abramsky, D. M. Gabbay, and T. S. E. Maibaum, eds.), Clarendon Press,
  Oxford (1994), 1–168, ISBN `0-19-853762-X`, MR1365749.
* J. Goubault-Larrecq, *Non-Hausdorff Topology and Domain Theory*, Cambridge University Press
  (2013), `doi:10.1017/cbo9781139524438`.
* Kai Wang, Dexue Zhang, *The bounded ideal monad on the category of quasi-metric spaces and its
  algebras*, arXiv:2410.04674 (2024) (source licensed under CC BY 4.0).

## Tags

domain theory, local dcpo, local domain, directed completeness, continuous poset
-/

public section

open Set

namespace Order

section LocalDirectedComplete

/-- A preorder `P` is *locally directed-complete* (a *local dcpo* when `P` is a partial order) if
every nonempty upward-directed subset `D : Set P` that is bounded above (`BddAbove D`) admits a
least upper bound in `P`. -/
class IsLocalDirectedComplete (P : Type*) [Preorder P] : Prop where
  /-- Every nonempty upward-directed bounded-above subset has a least upper bound. -/
  exists_isLUB_of_bddAbove :
    ∀ ⦃D : Set P⦄, D.Nonempty → DirectedOn (· ≤ ·) D → BddAbove D → ∃ u : P, IsLUB D u

/-- Unfolding characterization of `Order.IsLocalDirectedComplete`. -/
@[simp, grind =]
theorem isLocalDirectedComplete_iff {P : Type*} [Preorder P] :
    IsLocalDirectedComplete P ↔
      ∀ ⦃D : Set P⦄, D.Nonempty → DirectedOn (· ≤ ·) D → BddAbove D → ∃ u : P, IsLUB D u :=
  ⟨fun h ↦ h.exists_isLUB_of_bddAbove, fun h ↦ ⟨h⟩⟩

/-- Choose a least upper bound of a nonempty upward-directed bounded-above subset in a locally
directed-complete preorder. -/
noncomputable def localDirectedSup {P : Type*} [Preorder P] [IsLocalDirectedComplete P] (D : Set P)
    (hne : D.Nonempty) (hdir : DirectedOn (· ≤ ·) D) (hbdd : BddAbove D) : P :=
  (IsLocalDirectedComplete.exists_isLUB_of_bddAbove hne hdir hbdd).choose

/-- `Order.localDirectedSup D hne hdir hbdd` is a least upper bound of `D`. -/
theorem isLUB_localDirectedSup {P : Type*} [Preorder P] [IsLocalDirectedComplete P] {D : Set P}
    (hne : D.Nonempty) (hdir : DirectedOn (· ≤ ·) D) (hbdd : BddAbove D) :
    IsLUB D (localDirectedSup D hne hdir hbdd) :=
  (IsLocalDirectedComplete.exists_isLUB_of_bddAbove hne hdir hbdd).choose_spec

/-- In a locally directed-complete partial order, every nonempty upward-directed bounded-above
subset has a unique least upper bound. -/
theorem existsUnique_isLUB_of_bddAbove {P : Type*} [PartialOrder P] [IsLocalDirectedComplete P]
    {D : Set P} (hne : D.Nonempty) (hdir : DirectedOn (· ≤ ·) D) (hbdd : BddAbove D) :
    ∃! u : P, IsLUB D u :=
  ⟨localDirectedSup D hne hdir hbdd, isLUB_localDirectedSup hne hdir hbdd,
    fun _ hu ↦ hu.unique (isLUB_localDirectedSup hne hdir hbdd)⟩

/-- Every directed-complete preorder is locally directed-complete. -/
instance instIsLocalDirectedCompleteOfIsDirectedComplete {P : Type*} [Preorder P]
    [IsDirectedComplete P] : IsLocalDirectedComplete P where
  exists_isLUB_of_bddAbove _ hne hdir _ := IsDirectedComplete.exists_isLUB hne hdir

/-- Every conditionally complete lattice is locally directed-complete. -/
instance instIsLocalDirectedCompleteOfConditionallyCompleteLattice {L : Type*}
    [ConditionallyCompleteLattice L] : IsLocalDirectedComplete L where
  exists_isLUB_of_bddAbove D hne _ hbdd := ⟨sSup D, isLUB_csSup hne hbdd⟩

/-- A binary product of locally directed-complete preorders is locally directed-complete. -/
instance instIsLocalDirectedCompleteProd {P Q : Type*} [Preorder P] [Preorder Q]
    [IsLocalDirectedComplete P] [IsLocalDirectedComplete Q] :
    IsLocalDirectedComplete (P × Q) where
  exists_isLUB_of_bddAbove D hne hdir hbdd := by
    rcases hbdd with ⟨⟨b₁, b₂⟩, hb⟩
    have hbdd₁ : BddAbove (Prod.fst '' D) := by
      refine ⟨b₁, ?_⟩
      rintro _ ⟨p, hp, rfl⟩
      exact (hb hp).1
    have hbdd₂ : BddAbove (Prod.snd '' D) := by
      refine ⟨b₂, ?_⟩
      rintro _ ⟨p, hp, rfl⟩
      exact (hb hp).2
    obtain ⟨u₁, hu₁⟩ := IsLocalDirectedComplete.exists_isLUB_of_bddAbove (hne.image Prod.fst)
      (directedOn_image.mpr (hdir.mono fun _ _ h ↦ h.1)) hbdd₁
    obtain ⟨u₂, hu₂⟩ := IsLocalDirectedComplete.exists_isLUB_of_bddAbove (hne.image Prod.snd)
      (directedOn_image.mpr (hdir.mono fun _ _ h ↦ h.2)) hbdd₂
    refine ⟨(u₁, u₂), ⟨fun p hp ↦ ⟨hu₁.1 ⟨p, hp, rfl⟩, hu₂.1 ⟨p, hp, rfl⟩⟩, ?_⟩⟩
    rintro ⟨c₁, c₂⟩ hc
    refine ⟨hu₁.2 ?_, hu₂.2 ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact (hc hp).1
    · rintro _ ⟨p, hp, rfl⟩
      exact (hc hp).2

/-- An indexed product of locally directed-complete preorders is locally directed-complete. -/
instance instIsLocalDirectedCompletePi {ι : Type*} {P : ι → Type*} [∀ i, Preorder (P i)]
    [∀ i, IsLocalDirectedComplete (P i)] : IsLocalDirectedComplete (∀ i, P i) where
  exists_isLUB_of_bddAbove D hne hdir hbdd := by
    rcases hbdd with ⟨b, hb⟩
    have hbdd_i : ∀ i, BddAbove ((fun f : ∀ j, P j ↦ f i) '' D) := fun i ↦ by
      refine ⟨b i, ?_⟩
      rintro _ ⟨f, hf, rfl⟩
      exact hb hf i
    choose u hu using fun i ↦ IsLocalDirectedComplete.exists_isLUB_of_bddAbove
      (hne.image fun f : ∀ j, P j ↦ f i)
      (directedOn_image.mpr (hdir.mono fun _ _ h ↦ h i)) (hbdd_i i)
    refine ⟨u, ⟨fun f hf i ↦ (hu i).1 ⟨f, hf, rfl⟩, fun c hc i ↦ (hu i).2 ?_⟩⟩
    rintro _ ⟨f, hf, rfl⟩
    exact hc hf i

/-- Any preorder order-isomorphic to a locally directed-complete preorder is locally
directed-complete. -/
theorem IsLocalDirectedComplete.of_orderIso {P Q : Type*} [Preorder P] [Preorder Q]
    [IsLocalDirectedComplete P] (e : P ≃o Q) : IsLocalDirectedComplete Q where
  exists_isLUB_of_bddAbove D hne hdir hbdd := by
    rcases hbdd with ⟨b, hb⟩
    have hpre_ne : (e.symm '' D).Nonempty := hne.image e.symm
    have hpre_dir : DirectedOn (· ≤ ·) (e.symm '' D) :=
      directedOn_image.mpr (hdir.mono fun _ _ h ↦ e.symm.monotone h)
    have hpre_bdd : BddAbove (e.symm '' D) := by
      refine ⟨e.symm b, ?_⟩
      rintro _ ⟨q, hq, rfl⟩
      exact e.symm.monotone (hb hq)
    obtain ⟨u, hu⟩ :=
      IsLocalDirectedComplete.exists_isLUB_of_bddAbove hpre_ne hpre_dir hpre_bdd
    refine ⟨e u, ⟨fun q hq ↦ ?_, fun c hc ↦ ?_⟩⟩
    · have hmem : e.symm q ∈ e.symm '' D := ⟨q, hq, rfl⟩
      simpa using e.monotone (hu.1 hmem)
    · rw [← e.le_symm_apply]
      refine hu.2 ?_
      rintro _ ⟨q, hq, rfl⟩
      exact e.symm.monotone (hc hq)

/-- Local directed completeness is invariant under order isomorphism. -/
theorem isLocalDirectedComplete_iff_of_orderIso {P Q : Type*} [Preorder P] [Preorder Q]
    (e : P ≃o Q) : IsLocalDirectedComplete P ↔ IsLocalDirectedComplete Q :=
  ⟨fun h ↦ @IsLocalDirectedComplete.of_orderIso P Q _ _ h e,
    fun h ↦ @IsLocalDirectedComplete.of_orderIso Q P _ _ h e.symm⟩

end LocalDirectedComplete

section LocalDomain

/-- A preorder `P` is a *local domain* (in the unpointed sense, without requiring a least element)
if it is both locally directed-complete and order-continuous (`Order.IsContinuousPreorder`). -/
class IsLocalDomain (P : Type*) [Preorder P] : Prop extends
  IsLocalDirectedComplete P, IsContinuousPreorder P

/-- Unfolding characterization of `Order.IsLocalDomain`. -/
@[simp, grind =]
theorem isLocalDomain_iff {P : Type*} [Preorder P] :
    IsLocalDomain P ↔ IsLocalDirectedComplete P ∧ IsContinuousPreorder P :=
  ⟨fun h ↦ ⟨h.toIsLocalDirectedComplete, h.toIsContinuousPreorder⟩,
    fun ⟨h₁, h₂⟩ ↦ @IsLocalDomain.mk P _ h₁ h₂⟩

/-- Every continuous directed-complete preorder is a local domain. -/
instance instIsLocalDomainOfDirectedCompleteOfContinuous {P : Type*} [Preorder P]
    [IsDirectedComplete P] [IsContinuousPreorder P] : IsLocalDomain P where

private lemma wayBelow_of_orderIso {P Q : Type*} [Preorder P] [Preorder Q] (e : P ≃o Q)
    {x y : P} (h : WayBelow x y) : WayBelow (e x) (e y) := by
  rw [wayBelow_iff] at h ⊢
  intro D u hne hdir hlub hyu
  have hne' : (e.symm '' D).Nonempty := hne.image e.symm
  have hdir' : DirectedOn (· ≤ ·) (e.symm '' D) :=
    directedOn_image.mpr (hdir.mono fun _ _ hle ↦ e.symm.monotone hle)
  have hlub' : IsLUB (e.symm '' D) (e.symm u) :=
    ⟨fun _ ⟨q, hq, hqe⟩ ↦ hqe ▸ e.symm.monotone (hlub.1 hq),
      fun p hp ↦ (e.symm_apply_le).mpr
        (hlub.2 fun q hq ↦ (e.symm_apply_le).mp (hp ⟨q, hq, rfl⟩))⟩
  obtain ⟨p, ⟨q, hqD, rfl⟩, hxp⟩ :=
    h (e.symm u) hne' hdir' hlub' ((e.le_symm_apply).mpr hyu)
  exact ⟨q, hqD, (e.le_symm_apply).mp hxp⟩

private lemma wayBelow_iff_of_orderIso {P Q : Type*} [Preorder P] [Preorder Q] (e : P ≃o Q)
    {x y : P} : WayBelow (e x) (e y) ↔ WayBelow x y :=
  ⟨fun h ↦ by simpa using wayBelow_of_orderIso e.symm h, wayBelow_of_orderIso e⟩

private lemma isContinuousPreorder_of_orderIso {P Q : Type*} [Preorder P] [Preorder Q]
    [IsContinuousPreorder P] (e : P ≃o Q) : IsContinuousPreorder Q where
  nonempty_wayBelow b := by
    obtain ⟨a, ha⟩ := IsContinuousPreorder.nonempty_wayBelow (e.symm b)
    refine ⟨e a, ?_⟩
    have ha' : WayBelow (e a) (e (e.symm b)) := (wayBelow_iff_of_orderIso e).mpr ha
    simpa using ha'
  directedOn_wayBelow b q₁ hq₁ q₂ hq₂ := by
    have hp₁ : WayBelow (e.symm q₁) (e.symm b) :=
      (wayBelow_iff_of_orderIso e).mp (by simpa using hq₁)
    have hp₂ : WayBelow (e.symm q₂) (e.symm b) :=
      (wayBelow_iff_of_orderIso e).mp (by simpa using hq₂)
    obtain ⟨p, hp, hle₁, hle₂⟩ :=
      IsContinuousPreorder.directedOn_wayBelow (e.symm b) _ hp₁ _ hp₂
    refine ⟨e p, ?_, ?_, ?_⟩
    · have hp' : WayBelow (e p) (e (e.symm b)) := (wayBelow_iff_of_orderIso e).mpr hp
      simpa using hp'
    · simpa using e.monotone hle₁
    · simpa using e.monotone hle₂
  isLUB_wayBelow b := by
    have hset : {q : Q | WayBelow q b} = e '' {p : P | WayBelow p (e.symm b)} := by
      ext q
      constructor
      · intro hq
        refine ⟨e.symm q, ?_, e.apply_symm_apply q⟩
        exact (wayBelow_iff_of_orderIso e).mp (by simpa using hq)
      · rintro ⟨p, hp, rfl⟩
        have hp' : WayBelow (e p) (e (e.symm b)) := (wayBelow_iff_of_orderIso e).mpr hp
        simpa using hp'
    rw [hset]
    have hlub := IsContinuousPreorder.isLUB_wayBelow (e.symm b)
    refine ⟨fun _ ⟨p, hp, hpe⟩ ↦ hpe ▸ ?_, fun c hc ↦ ?_⟩
    · simpa using e.monotone (hlub.1 hp)
    · rw [← e.symm.le_iff_le]
      exact hlub.2 fun p hp ↦ (e.le_symm_apply).mpr (hc ⟨p, hp, rfl⟩)

/-- Any preorder order-isomorphic to a local domain is a local domain. -/
theorem IsLocalDomain.of_orderIso {P Q : Type*} [Preorder P] [Preorder Q] [IsLocalDomain P]
    (e : P ≃o Q) : IsLocalDomain Q :=
  @IsLocalDomain.mk Q _ (IsLocalDirectedComplete.of_orderIso e)
    (isContinuousPreorder_of_orderIso e)

/-- Being a local domain is invariant under order isomorphism. -/
theorem isLocalDomain_iff_of_orderIso {P Q : Type*} [Preorder P] [Preorder Q] (e : P ≃o Q) :
    IsLocalDomain P ↔ IsLocalDomain Q :=
  ⟨fun h ↦ @IsLocalDomain.of_orderIso P Q _ _ h e,
    fun h ↦ @IsLocalDomain.of_orderIso Q P _ _ h e.symm⟩

/-- Positive `[Nontrivial]` benchmark: `ℕ` is locally directed-complete (even though
`¬ Order.IsDirectedComplete ℕ`). -/
theorem isLocalDirectedComplete_nat : IsLocalDirectedComplete ℕ :=
  inferInstance

/-- Positive `[Nontrivial]` benchmark: `ℕ` is a local domain (even though
`¬ Order.IsDirectedComplete ℕ`). -/
theorem isLocalDomain_nat : IsLocalDomain ℕ :=
  @IsLocalDomain.mk ℕ _ inferInstance inferInstance

/-- Negative `[Nontrivial]` benchmark: `ℚ` is not locally directed-complete because
`{q : ℚ | 0 < q ∧ q ^ 2 < 2}` is nonempty, upward-directed, and bounded above by `2`, yet has no
least upper bound in `ℚ`. -/
theorem not_isLocalDirectedComplete_rat : ¬ IsLocalDirectedComplete ℚ := by
  intro h
  set D : Set ℚ := {q : ℚ | 0 < q ∧ q ^ 2 < 2}
  have hne : D.Nonempty := ⟨1, by norm_num [D]⟩
  have hdir : DirectedOn (· ≤ ·) D := by
    intro x hx y hy
    refine ⟨max x y, ?_, le_max_left x y, le_max_right x y⟩
    rcases le_total x y with hxy | hyx
    · simpa [max_eq_right hxy] using hy
    · simpa [max_eq_left hyx] using hx
  have hbdd : BddAbove D := by
    refine ⟨2, fun q hq ↦ ?_⟩
    nlinarith [hq.1, hq.2]
  obtain ⟨u, hu⟩ := @IsLocalDirectedComplete.exists_isLUB_of_bddAbove ℚ _ h D hne hdir hbdd
  have hu_ge_one : (1 : ℚ) ≤ u := hu.1 (by norm_num [D])
  have hu_pos : (0 : ℚ) < u := lt_of_lt_of_le zero_lt_one hu_ge_one
  have hu_ne_two : u ^ 2 ≠ 2 := by
    intro hsq
    have hsqR : ((u : ℝ)) ^ 2 = 2 := by exact_mod_cast hsq
    have habs : |(u : ℝ)| = √2 := by
      rw [← Real.sqrt_sq_eq_abs, hsqR]
    have huR : (u : ℝ) = √2 := by
      rwa [abs_of_pos (by exact_mod_cast hu_pos)] at habs
    exact irrational_sqrt_two ⟨u, huR⟩
  rcases lt_or_gt_of_ne hu_ne_two with hlt | hgt
  · set ε : ℚ := min 1 ((2 - u ^ 2) / (2 * u + 1))
    have hε_pos : 0 < ε := by
      refine lt_min zero_lt_one (div_pos (by linarith) (by linarith))
    have hε_le_one : ε ≤ 1 := min_le_left _ _
    have hε_bound : ε * (2 * u + 1) ≤ 2 - u ^ 2 := by
      have hpos_denom : 0 < 2 * u + 1 := by linarith
      have hle : ε ≤ (2 - u ^ 2) / (2 * u + 1) := min_le_right _ _
      exact (le_div_iff₀ hpos_denom).mp hle
    set δ : ℚ := ε / 2
    have hδ_pos : 0 < δ := half_pos hε_pos
    have hδ_lt_ε : δ < ε := half_lt_self hε_pos
    have hmem : u + δ ∈ D := by
      refine ⟨by linarith, ?_⟩
      calc
        (u + δ) ^ 2 = u ^ 2 + δ * (2 * u + δ) := by ring
        _ < u ^ 2 + ε * (2 * u + 1) := by nlinarith
        _ ≤ 2 := by linarith
    have hle : u + δ ≤ u := hu.1 hmem
    linarith
  · set δ : ℚ := (u ^ 2 - 2) / (2 * u)
    have hδ_pos : 0 < δ := div_pos (by linarith) (by linarith)
    have htwo_u_δ : 2 * u * δ = u ^ 2 - 2 := by
      have hne0 : 2 * u ≠ 0 := by linarith
      dsimp [δ]
      field_simp [hne0]
    have hu_sub_pos : 0 < u - δ := by nlinarith
    have hub : u - δ ∈ upperBounds D := by
      intro q hq
      have hsq : (u - δ) ^ 2 > 2 := by nlinarith
      by_contra hnot
      push Not at hnot
      have hqsq : q ^ 2 > (u - δ) ^ 2 := by nlinarith [hq.1]
      linarith [hq.2]
    have hle : u ≤ u - δ := hu.2 hub
    linarith

/-- Negative `[Nontrivial]` benchmark: `ℚ` is not a local domain. -/
theorem not_isLocalDomain_rat : ¬ IsLocalDomain ℚ :=
  fun h ↦ not_isLocalDirectedComplete_rat h.toIsLocalDirectedComplete

end LocalDomain

end Order
