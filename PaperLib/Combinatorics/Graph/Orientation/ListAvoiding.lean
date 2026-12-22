/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Graph.Degree
public import PaperLib.Combinatorics.Graph.Eulerian
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Real.Basic
public import TauCeti.Combinatorics.Graph.Orientation.Hakimi
public import TauCeti.Combinatorics.Graph.Regular.Basic

/-!
# List-Avoiding Orientations, Intervals, Balanced Orientations, and Cut Criteria

This module develops foundational infrastructure under standard Lean axioms for orientations of
finite multigraphs whose outdegrees avoid vertex-dependent sets of forbidden natural numbers.

## Main declarations

* `Graph.Orientation.IsAvoiding`, `Graph.Orientation.badVertexFinset`,
  `Graph.Orientation.isAvoiding_reverse_iff`, `Graph.Orientation.combinePartition`,
  `Graph.reflectForbidden`: list-avoiding orientations, duality under orientation reversal, and
  edge-disjoint decomposition.
* `Graph.IsOutDegreeInterval`, `Graph.IsHole`, `Graph.IsHome`, `Graph.IsEndInterval`,
  `Graph.exists_isHole_mem`, `Graph.exists_home_Icc_of_forall_hole_isEndInterval`: interval
  decomposition of `{0, ..., d}` relative to a forbidden set `F`.
* `Graph.exists_orientation_outdegree_mem_Icc_iff_edgeCut`,
  `Graph.exists_orientation_outdegree_mem_Icc_floor_ceil`,
  `Graph.exists_orientation_outdegree_le_one_of_degree_le_two`: subset degree--cut form of
  Frank--Gyárfás bounded outdegrees, balanced orientations, and bounded outdegrees on
  multigraphs of maximum degree at most 2.
* `Graph.IsIndepSet`, `Graph.IsDegenerate`, `Graph.maxAverageDegree`,
  `Graph.maxAverageDegree_le_two_mul_iff`,
  `Graph.exists_orientation_outdegree_le_or_indegree_le_iff`: independent vertex sets, degeneracy,
  maximum average degree, and the Alon--Bollobás--Gyárfás--Lehel--Scott partition characterization.
* `Graph.RegularForbiddenOutDegreeConjecture`, `Graph.ForbiddenOutDegreeConjecture`,
  `Graph.NoConsecutiveForbiddenOrientationHypothesis`,
  `Graph.exists_loopless_forall_isHole_card_le_one_not_isAvoiding`: canonical `Prop` definitions
  of the Akbari--Dalirrooyfard--Ehsani--Ozeki--Sherkati constant-list regular and generalized
  list-avoiding orientation conjectures, the Ma--Lu unit-hole list-avoiding orientation hypothesis,
  and strict list-size sharpness on `K₃`.

## References

* Owen Henderschedt, Jessica McDonald, *On orientations with forbidden out-degrees*,
  arXiv:2406.05095 (2024) (source licensed under CC BY 4.0).
-/

public section

open Finset Set
open scoped Graph

namespace Graph

universe u v

/-! ### List-Avoiding Orientations, Reversal, and Edge-Cut Splitting -/

section ListAvoiding

variable {α : Type u} {β : Type v} {G : Graph α β}

namespace Orientation

/-- An orientation `o` of a finite-edge multigraph `G` is `F`-avoiding if the outdegree of every
actual vertex `v` lies outside `F v`. -/
def IsAvoiding [Fintype E(G)] (o : G.Orientation) (F : V(G) → Finset ℕ) : Prop :=
  ∀ v : V(G), o.outdegree v ∉ F v

/-- Unfolding characterization of `Graph.Orientation.IsAvoiding`. -/
theorem isAvoiding_def [Fintype E(G)] (o : G.Orientation) (F : V(G) → Finset ℕ) :
    o.IsAvoiding F ↔ ∀ v : V(G), o.outdegree v ∉ F v :=
  Iff.rfl

/-- The finset of vertices whose outdegree under `o` falls in the forbidden set `F v`. -/
noncomputable def badVertexFinset [Fintype E(G)] [Fintype V(G)] (o : G.Orientation)
    (F : V(G) → Finset ℕ) : Finset V(G) :=
  by
    classical
    exact Finset.univ.filter fun v ↦ o.outdegree v ∈ F v

/-- Membership characterization for `Graph.Orientation.badVertexFinset`. -/
@[simp, grind =]
theorem mem_badVertexFinset [Fintype E(G)] [Fintype V(G)] (o : G.Orientation)
    (F : V(G) → Finset ℕ) (v : V(G)) :
    v ∈ o.badVertexFinset F ↔ o.outdegree v ∈ F v := by
  classical
  simp [badVertexFinset]

/-- An orientation `o` is `F`-avoiding if and only if its bad-vertex finset is empty. -/
theorem isAvoiding_iff_badVertexFinset_eq_empty [Fintype E(G)] [Fintype V(G)]
    (o : G.Orientation) (F : V(G) → Finset ℕ) :
    o.IsAvoiding F ↔ o.badVertexFinset F = ∅ := by
  simp [isAvoiding_def, Finset.eq_empty_iff_forall_notMem]

/-- Anti-monotonicity of `Graph.Orientation.IsAvoiding` in the forbidden list `F`. -/
theorem isAvoiding_mono [Fintype E(G)] {o : G.Orientation} {F₁ F₂ : V(G) → Finset ℕ}
    (hsub : ∀ v, F₁ v ⊆ F₂ v) (ho : o.IsAvoiding F₂) : o.IsAvoiding F₁ :=
  fun v hv ↦ ho v (hsub v hv)

/-- Outdegree of `v` under `o.reverse` equals `G.degree v - o.outdegree v`. -/
theorem outdegree_reverse_eq_degree_sub [Fintype E(G)] (o : G.Orientation) (v : V(G)) :
    o.reverse.outdegree v = G.degree v - o.outdegree v := by
  have h := o.indegree_add_outdegree_eq_degree v
  rw [← o.outdegree_reverse v] at h
  omega

/-- Reversing an orientation transforms `F`-avoidance into avoidance of `{d - i | i ∈ F}`. -/
theorem isAvoiding_reverse_iff [Fintype E(G)] (o : G.Orientation) (F : V(G) → Finset ℕ) :
    o.reverse.IsAvoiding F ↔
      ∀ v : V(G), G.degree v - o.outdegree v ∉ F v := by
  simp [isAvoiding_def, o.outdegree_reverse_eq_degree_sub]

/-- Combine orientations on two complementary edge sets `E₁` and `E₂` covering `E(G)`. -/
noncomputable def combinePartition (G : Graph α β) {E₁ E₂ : Set β}
    (hcov : E(G) ⊆ E₁ ∪ E₂)
    (o₁ : (G.restrict E₁).Orientation) (o₂ : (G.restrict E₂).Orientation) :
    G.Orientation where
  tail e := by
    classical
    by_cases h1 : e.val ∈ E₁
    · exact ⟨(o₁.tail ⟨e.val, e.property, h1⟩).val,
        (G.restrict_le : G.restrict E₁ ≤
            G).vertexSet_mono (o₁.tail ⟨e.val, e.property, h1⟩).property⟩
    · have h2 : e.val ∈ E₂ := (hcov e.property).resolve_left h1
      exact ⟨(o₂.tail ⟨e.val, e.property, h2⟩).val,
        (G.restrict_le : G.restrict E₂ ≤
            G).vertexSet_mono (o₂.tail ⟨e.val, e.property, h2⟩).property⟩
  head e := by
    classical
    by_cases h1 : e.val ∈ E₁
    · exact ⟨(o₁.head ⟨e.val, e.property, h1⟩).val,
        (G.restrict_le : G.restrict E₁ ≤
            G).vertexSet_mono (o₁.head ⟨e.val, e.property, h1⟩).property⟩
    · have h2 : e.val ∈ E₂ := (hcov e.property).resolve_left h1
      exact ⟨(o₂.head ⟨e.val, e.property, h2⟩).val,
        (G.restrict_le : G.restrict E₂ ≤
            G).vertexSet_mono (o₂.head ⟨e.val, e.property, h2⟩).property⟩
  isLink e := by
    classical
    by_cases h1 : e.val ∈ E₁
    · simp only [dite_eq_left h1]
      exact (o₁.isLink ⟨e.val, e.property, h1⟩).mono (G.restrict_le : G.restrict E₁ ≤ G)
    · have h2 : e.val ∈ E₂ := (hcov e.property).resolve_left h1
      simp only [dite_eq_right h1]
      exact (o₂.isLink ⟨e.val, e.property, h2⟩).mono (G.restrict_le : G.restrict E₂ ≤ G)

/-- Outdegree of `v` under `combinePartition` equals the sum of outdegrees in `G.restrict E₁` and
`G.restrict E₂`. -/
theorem outdegree_combinePartition [Fintype E(G)] {E₁ E₂ : Set β}
    (hdisj : Disjoint E₁ E₂) (hcov : E(G) ⊆ E₁ ∪ E₂)
    (o₁ : (G.restrict E₁).Orientation) (o₂ : (G.restrict E₂).Orientation)
    [Fintype E(G.restrict E₁)] [Fintype E(G.restrict E₂)]
    [DecidablePred (· ∈ V(G.restrict E₁))] [DecidablePred (· ∈ V(G.restrict E₂))] (v : V(G)) :
    (combinePartition G hcov o₁ o₂).outdegree v =
      (if hv : v.val ∈ V(G.restrict E₁) then o₁.outdegree ⟨v.val, hv⟩ else 0) +
      (if hv : v.val ∈ V(G.restrict E₂) then o₂.outdegree ⟨v.val, hv⟩ else 0) := by
  classical
  let o := combinePartition G hcov o₁ o₂
  let S := Finset.univ.filter fun e : E(G) ↦ o.tail e = v
  let S₁ := S.filter fun e : E(G) ↦ e.val ∈ E₁
  let S₂ := S.filter fun e : E(G) ↦ e.val ∉ E₁
  have hS : S = S₁ ∪ S₂ := by
    ext e
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]
    tauto
  have hdisjS : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    exact (Finset.mem_filter.mp he2).2 (Finset.mem_filter.mp he1).2
  have hcard1 : S₁.card =
      if hv : v.val ∈ V(G.restrict E₁) then o₁.outdegree ⟨v.val, hv⟩ else 0 := by
    by_cases hv : v.val ∈ V(G.restrict E₁)
    · rw [dite_eq_left hv, o₁.outdegree_def]
      refine Finset.card_bij (fun e he ↦ ⟨e.val, e.property, (Finset.mem_filter.mp he).2⟩) ?_ ?_ ?_
      · intro e he
        obtain ⟨heS, he1⟩ := Finset.mem_filter.mp he
        have htail : o.tail e = v := (Finset.mem_filter.mp heS).2
        simp only [o, combinePartition, dite_eq_left he1] at htail
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext (congrArg Subtype.val htail)⟩
      · intro e₁ _ e₂ _ h
        exact Subtype.ext (Subtype.mk.inj h)
      · rintro ⟨e, heG, he1⟩ heo1
        have htail : o₁.tail ⟨e, heG, he1⟩ = ⟨v.val, hv⟩ := (Finset.mem_filter.mp heo1).2
        refine ⟨⟨e, heG⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, he1⟩, rfl⟩
        simp only [o, combinePartition, dite_eq_left he1]
        exact Subtype.ext (congrArg Subtype.val htail)
    · rw [dite_eq_right hv, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro e he
      obtain ⟨heS, he1⟩ := Finset.mem_filter.mp he
      have htail : o.tail e = v := (Finset.mem_filter.mp heS).2
      simp only [o, combinePartition, dite_eq_left he1] at htail
      have hmem := (o₁.tail ⟨e.val, e.property, he1⟩).property
      rw [congrArg Subtype.val htail] at hmem
      exact hv hmem
  have hcard2 : S₂.card =
      if hv : v.val ∈ V(G.restrict E₂) then o₂.outdegree ⟨v.val, hv⟩ else 0 := by
    by_cases hv : v.val ∈ V(G.restrict E₂)
    · rw [dite_eq_left hv, o₂.outdegree_def]
      refine Finset.card_bij
        (fun e he ↦ ⟨e.val, e.property, (hcov e.property).resolve_left
            (Finset.mem_filter.mp he).2⟩) ?_ ?_ ?_
      · intro e he
        obtain ⟨heS, he1⟩ := Finset.mem_filter.mp he
        have htail : o.tail e = v := (Finset.mem_filter.mp heS).2
        simp only [o, combinePartition, dite_eq_right he1] at htail
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext (congrArg Subtype.val htail)⟩
      · intro e₁ _ e₂ _ h
        exact Subtype.ext (Subtype.mk.inj h)
      · rintro ⟨e, heG, he2⟩ heo2
        have h1 : e ∉ E₁ := fun h1 ↦ Set.disjoint_left.mp hdisj h1 he2
        have htail : o₂.tail ⟨e, heG, he2⟩ = ⟨v.val, hv⟩ := (Finset.mem_filter.mp heo2).2
        refine ⟨⟨e, heG⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, h1⟩, rfl⟩
        simp only [o, combinePartition, dite_eq_right h1]
        exact Subtype.ext (congrArg Subtype.val htail)
    · rw [dite_eq_right hv, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro e he
      obtain ⟨heS, he1⟩ := Finset.mem_filter.mp he
      have htail : o.tail e = v := (Finset.mem_filter.mp heS).2
      simp only [o, combinePartition, dite_eq_right he1] at htail
      have hmem := (o₂.tail ⟨e.val, e.property, (hcov e.property).resolve_left he1⟩).property
      rw [congrArg Subtype.val htail] at hmem
      exact hv hmem
  rw [o.outdegree_def]
  change S.card = _
  rw [hS, Finset.card_union_of_disjoint hdisjS, hcard1, hcard2]

end Orientation

/-- Reversing forbidden outdegrees replaces `F v` with its complement in `Finset.range (d + 1)`. -/
noncomputable def reflectForbidden (G : Graph α β) (F : V(G) → Finset ℕ) (v : V(G)) : Finset ℕ :=
  (Finset.range (G.degree v + 1)).filter fun i ↦ G.degree v - i ∈ F v

/-- Membership characterization for `Graph.reflectForbidden`. -/
@[simp]
theorem mem_reflectForbidden (F : V(G) → Finset ℕ) (v : V(G)) {i : ℕ} :
    i ∈ reflectForbidden G F v ↔ i ≤ G.degree v ∧ G.degree v - i ∈ F v := by
  simp [reflectForbidden]

/-- When `F v ⊆ {0, ..., G.degree v}`, `reflectForbidden G F v` has the same cardinality as
`F v`. -/
theorem card_reflectForbidden (F : V(G) → Finset ℕ)
    (hF : ∀ v, ∀ x ∈ F v, x ≤ G.degree v) (v : V(G)) :
    (reflectForbidden G F v).card = (F v).card := by
  refine Finset.card_bij (fun i _ ↦ G.degree v - i) ?_ ?_ ?_
  · intro i hi
    exact (mem_reflectForbidden F v).mp hi |>.2
  · intro i₁ hi₁ i₂ hi₂ heq
    have h₁ : i₁ ≤ G.degree v := ((mem_reflectForbidden F v).mp hi₁).1
    have h₂ : i₂ ≤ G.degree v := ((mem_reflectForbidden F v).mp hi₂).1
    omega
  · intro y hy
    have hyd : y ≤ G.degree v := hF v y hy
    refine ⟨G.degree v - y, (mem_reflectForbidden F v).mpr ⟨Nat.sub_le _ _, ?_⟩, ?_⟩
    · rw [Nat.sub_sub_self hyd]
      exact hy
    · exact Nat.sub_sub_self hyd

/-- Reversing an orientation that avoids `reflectForbidden G F` yields an `F`-avoiding
orientation. -/
theorem Orientation.isAvoiding_reverse_of_isAvoiding_reflect [Fintype E(G)]
    {o : G.Orientation} {F : V(G) → Finset ℕ}
    (ho : o.IsAvoiding (reflectForbidden G F)) :
    o.reverse.IsAvoiding F := by
  intro v hmem
  have hle : o.outdegree v ≤ G.degree v := by
    have := o.indegree_add_outdegree_eq_degree v
    omega
  have hout : o.reverse.outdegree v = G.degree v - o.outdegree v :=
    o.outdegree_reverse_eq_degree_sub v
  rw [hout] at hmem
  exact ho v ((mem_reflectForbidden F v).mpr ⟨hle, hmem⟩)

end ListAvoiding

/-! ### Holes, Homes, and End-Intervals -/

section Intervals

/-- `I` is a nonempty integer subinterval of `{0, ..., d}`. -/
def IsOutDegreeInterval (I : Finset ℕ) (d : ℕ) : Prop :=
  ∃ a b, a ≤ b ∧ b ≤ d ∧ I = Finset.Icc a b

/-- Unfolding characterization of `Graph.IsOutDegreeInterval`. -/
theorem isOutDegreeInterval_def (I : Finset ℕ) (d : ℕ) :
    IsOutDegreeInterval I d ↔ ∃ a b, a ≤ b ∧ b ≤ d ∧ I = Finset.Icc a b :=
  Iff.rfl

/-- A hole of `F` in `{0, ..., d}` is a maximal nonempty subinterval contained in `F`. -/
def IsHole (F : Finset ℕ) (d : ℕ) (I : Finset ℕ) : Prop :=
  ∃ a b, a ≤ b ∧ b ≤ d ∧ I = Finset.Icc a b ∧
    Finset.Icc a b ⊆ F ∧ (a = 0 ∨ a - 1 ∉ F) ∧ (b = d ∨ b + 1 ∉ F)

/-- Unfolding characterization of `Graph.IsHole`. -/
theorem isHole_def (F : Finset ℕ) (d : ℕ) (I : Finset ℕ) :
    IsHole F d I ↔ ∃ a b, a ≤ b ∧ b ≤ d ∧ I = Finset.Icc a b ∧
      Finset.Icc a b ⊆ F ∧ (a = 0 ∨ a - 1 ∉ F) ∧ (b = d ∨ b + 1 ∉ F) :=
  Iff.rfl

/-- A home of `F` in `{0, ..., d}` is a maximal nonempty subinterval disjoint from `F`. -/
def IsHome (F : Finset ℕ) (d : ℕ) (I : Finset ℕ) : Prop :=
  ∃ a b, a ≤ b ∧ b ≤ d ∧ I = Finset.Icc a b ∧
    Disjoint (Finset.Icc a b) F ∧ (a = 0 ∨ a - 1 ∈ F) ∧ (b = d ∨ b + 1 ∈ F)

/-- Unfolding characterization of `Graph.IsHome`. -/
theorem isHome_def (F : Finset ℕ) (d : ℕ) (I : Finset ℕ) :
    IsHome F d I ↔ ∃ a b, a ≤ b ∧ b ≤ d ∧ I = Finset.Icc a b ∧
      Disjoint (Finset.Icc a b) F ∧ (a = 0 ∨ a - 1 ∈ F) ∧ (b = d ∨ b + 1 ∈ F) :=
  Iff.rfl

/-- An interval in `{0, ..., d}` is an end-interval if it contains `0` or `d`. -/
def IsEndInterval (I : Finset ℕ) (d : ℕ) : Prop :=
  0 ∈ I ∨ d ∈ I

/-- Unfolding characterization of `Graph.IsEndInterval`. -/
theorem isEndInterval_def (I : Finset ℕ) (d : ℕ) :
    IsEndInterval I d ↔ 0 ∈ I ∨ d ∈ I :=
  Iff.rfl

/-- Endpoint characterization of `Graph.IsEndInterval` on `Finset.Icc a b` (`a ≤ b ≤ d`). -/
theorem IsOutDegreeInterval.isEndInterval_iff {I : Finset ℕ} {d a b : ℕ}
    (hab : a ≤ b) (hbd : b ≤ d) (hI : I = Finset.Icc a b) :
    IsEndInterval I d ↔ a = 0 ∨ b = d := by
  subst hI
  simp only [isEndInterval_def, Finset.mem_Icc]
  omega

/-- Every element `x ≤ d` with `x ∈ F` lies in a hole of `F` in `{0, ..., d}`. -/
theorem exists_isHole_mem {F : Finset ℕ} {d x : ℕ} (hxd : x ≤ d) (hxF : x ∈ F) :
    ∃ a b, a ≤ x ∧ x ≤ b ∧ b ≤ d ∧ Finset.Icc a b ⊆ F ∧
      (a = 0 ∨ a - 1 ∉ F) ∧ (b = d ∨ b + 1 ∉ F) := by
  let lefts : Finset ℕ := (Finset.range (x + 1)).filter fun a ↦ ∀ z ∈ Finset.Icc a x, z ∈ F
  have hx_left : x ∈ lefts := by
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.lt_succ_self x, fun z hz ↦ ?_⟩
    rw [Finset.mem_Icc] at hz
    have hzx : z = x := by omega
    exact hzx ▸ hxF
  let a := lefts.min' ⟨x, hx_left⟩
  have ha_mem : a ∈ lefts := lefts.min'_mem ⟨x, hx_left⟩
  have hax : a ≤ x := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp ha_mem).1)
  have ha_sub : ∀ z ∈ Finset.Icc a x, z ∈ F := (Finset.mem_filter.mp ha_mem).2
  have ha_bd : a = 0 ∨ a - 1 ∉ F := by
    by_cases ha0 : a = 0
    · exact .inl ha0
    · refine .inr fun hprev ↦ ?_
      have hmin : a - 1 ∈ lefts := by
        rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, fun z hz ↦ ?_⟩
        rw [Finset.mem_Icc] at hz
        rcases eq_or_lt_of_le hz.1 with rfl | hlt
        · exact hprev
        · exact ha_sub z (Finset.mem_Icc.mpr ⟨by omega, hz.2⟩)
      have hle := lefts.min'_le (a - 1) hmin
      omega
  let rights : Finset ℕ := (Finset.Icc x d).filter fun b ↦ ∀ z ∈ Finset.Icc x b, z ∈ F
  have hx_right : x ∈ rights := by
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨le_rfl, hxd⟩, fun z hz ↦ ?_⟩
    rw [Finset.mem_Icc] at hz
    have hzx : z = x := by omega
    exact hzx ▸ hxF
  let b := rights.max' ⟨x, hx_right⟩
  have hb_mem : b ∈ rights := rights.max'_mem ⟨x, hx_right⟩
  have hxb : x ≤ b := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb_mem).1).1
  have hbd : b ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb_mem).1).2
  have hb_sub : ∀ z ∈ Finset.Icc x b, z ∈ F := (Finset.mem_filter.mp hb_mem).2
  have hb_bd : b = d ∨ b + 1 ∉ F := by
    by_cases hbd' : b = d
    · exact .inl hbd'
    · refine .inr fun hnext ↦ ?_
      have hmax : b + 1 ∈ rights := by
        rw [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨by omega, by omega⟩, fun z hz ↦ ?_⟩
        rw [Finset.mem_Icc] at hz
        rcases eq_or_lt_of_le hz.2 with rfl | hlt
        · exact hnext
        · exact hb_sub z (Finset.mem_Icc.mpr ⟨hz.1, by omega⟩)
      have hle := rights.le_max' (b + 1) hmax
      omega
  refine ⟨a, b, hax, hxb, hbd, fun z hz ↦ ?_, ha_bd, hb_bd⟩
  rw [Finset.mem_Icc] at hz
  by_cases hzx : z ≤ x
  · exact ha_sub z (Finset.mem_Icc.mpr ⟨hz.1, hzx⟩)
  · exact hb_sub z (Finset.mem_Icc.mpr ⟨by omega, hz.2⟩)

/-- If every hole of `F` in `{0, ..., d}` is an end-interval and `#(F ∩ Icc 0 d) ≤ d`, then
`{0, ..., d} \ F` is a single nonempty interval `[l, u] ⊆ {0, ..., d}` with
`l + d - u = #(F ∩ Icc 0 d)`. -/
theorem exists_home_Icc_of_forall_hole_isEndInterval {F : Finset ℕ} {d : ℕ}
    (hcard : (F ∩ Finset.Icc 0 d).card ≤ d)
    (hend : ∀ I, IsHole F d I → IsEndInterval I d) :
    ∃ l u, l ≤ u ∧ u ≤ d ∧ l + d - u = (F ∩ Finset.Icc 0 d).card ∧
      ∀ x ≤ d, x ∉ F ↔ l ≤ x ∧ x ≤ u := by
  have hne : (Finset.Icc 0 d \ F).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
    have hsub : Finset.Icc 0 d ⊆ F ∩ Finset.Icc 0 d :=
      Finset.subset_inter hempty Finset.Subset.rfl
    have hcard_icc := Finset.card_le_card hsub
    simp at hcard_icc
    omega
  let l := (Finset.Icc 0 d \ F).min' hne
  let u := (Finset.Icc 0 d \ F).max' hne
  have hl_mem := (Finset.Icc 0 d \ F).min'_mem hne
  have hu_mem := (Finset.Icc 0 d \ F).max'_mem hne
  rw [Finset.mem_sdiff, Finset.mem_Icc] at hl_mem hu_mem
  have hlu : l ≤ u := (Finset.Icc 0 d \ F).min'_le u ((Finset.Icc 0 d \ F).max'_mem hne)
  have hud : u ≤ d := hu_mem.1.2
  have hnotF : ∀ x, l ≤ x → x ≤ u → x ∉ F := by
    intro x hlx hxu hxF
    have hxd : x ≤ d := hxu.trans hud
    obtain ⟨a, b, hax, hxb, hbd, habF, ha0, hbd'⟩ := exists_isHole_mem hxd hxF
    have hI : IsHole F d (Finset.Icc a b) :=
      ⟨a, b, hax.trans hxb, hbd, rfl, habF, ha0, hbd'⟩
    have hendI := (IsOutDegreeInterval.isEndInterval_iff (hax.trans hxb) hbd rfl).mp (hend _ hI)
    rcases hendI with rfl | rfl
    · exact hl_mem.2 (habF (Finset.mem_Icc.mpr ⟨Nat.zero_le l, by omega⟩))
    · exact hu_mem.2 (habF (Finset.mem_Icc.mpr ⟨by omega, hud⟩))
  have hiff : ∀ x ≤ d, x ∉ F ↔ l ≤ x ∧ x ≤ u := by
    intro x hxd
    refine ⟨fun hxF ↦ ⟨?_, ?_⟩, fun ⟨hlx, hxu⟩ ↦ hnotF x hlx hxu⟩
    · exact (Finset.Icc 0 d \ F).min'_le x
        (Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le x, hxd⟩, hxF⟩)
    · exact (Finset.Icc 0 d \ F).le_max' x
        (Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le x, hxd⟩, hxF⟩)
  have hpart : F ∩ Finset.Icc 0 d = Finset.range l ∪ Finset.Ioc u d := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_Icc, Nat.zero_le, true_and, Finset.mem_union,
      Finset.mem_range, Finset.mem_Ioc]
    constructor
    · rintro ⟨hxF, hxd⟩
      by_cases hxl : x < l
      · exact .inl hxl
      · refine .inr ⟨?_, hxd⟩
        by_contra hxu
        have h1 : l ≤ x := by omega
        have h2 : x ≤ u := by omega
        exact hnotF x h1 h2 hxF
    · rintro (hxl | ⟨hux, hxd⟩)
      · have hxd : x ≤ d := by omega
        refine ⟨?_, hxd⟩
        by_contra hxn
        have := (hiff x hxd).mp hxn
        omega
      · refine ⟨?_, hxd⟩
        by_contra hxn
        have := (hiff x hxd).mp hxn
        omega
  have hdisj : Disjoint (Finset.range l) (Finset.Ioc u d) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_range, Finset.mem_Ioc] at hx1 hx2
    omega
  have hcard_eq : (F ∩ Finset.Icc 0 d).card = l + d - u := by
    rw [hpart, Finset.card_union_of_disjoint hdisj, Finset.card_range, Nat.card_Ioc]
    omega
  exact ⟨l, u, hlu, hud, hcard_eq.symm, hiff⟩

end Intervals

/-! ### Subset Degree--Cut Frank--Gyárfás Theorem and Balanced Orientations -/

section FrankGyarfasCut

variable {α : Type u} {β : Type v} {G : Graph α β}

private lemma sum_subtype_vertexSet_eq {M : Type*} [AddCommMonoid M]
    (S : Finset α) (hSV : (S : Set α) ⊆ V(G)) [DecidablePred (· ∈ V(G))] (f : α → M) :
    ∑ v ∈ S.subtype (· ∈ V(G)), f v.val = ∑ x ∈ S, f x :=
  Finset.sum_subtype_of_mem f fun _ hx ↦ hSV hx

private lemma card_subtype_eq_of_subset [DecidablePred (· ∈ V(G))]
    (S : Finset α) (hSV : (S : Set α) ⊆ V(G)) :
    (S.subtype (· ∈ V(G))).card = S.card := by
  have := sum_subtype_vertexSet_eq (G := G) S hSV (fun _ ↦ (1 : ℕ))
  simpa using this

private lemma edgeCut_map_compl [Fintype V(G)] [DecidableEq α] [DecidablePred (· ∈ V(G))]
    (T : Finset α) :
    let S' : Finset V(G) := T.subtype (· ∈ V(G))
    let U : Finset α := (S'ᶜ).map ⟨Subtype.val, Subtype.val_injective⟩
    G.edgeCut (U : Set α) = G.edgeCut (T : Set α) := by
  intro S' U
  ext e
  simp only [mem_edgeCut_iff, Finset.mem_coe, Finset.mem_map, Function.Embedding.coeFn_mk,
    Subtype.exists, Finset.mem_compl, Finset.mem_subtype, not_exists, not_and, U, S']
  constructor
  · rintro ⟨x, y, hxy, ⟨x', _, hnx, rfl⟩, hyU⟩
    refine ⟨y, x', hxy.symm, ?_, hnx⟩
    by_contra hyT
    exact hyU y hxy.right_mem hyT rfl
  · rintro ⟨x, y, hxy, hxT, hyT⟩
    refine ⟨y, x, hxy.symm, ⟨y, hxy.right_mem, hyT, rfl⟩, ?_⟩
    rintro z _ hz rfl
    exact hz hxT

private lemma card_incidentEdges_eq_ncard_induce_add_ncard_edgeCut
    [Fintype E(G)] [Finite V(G)] [DecidablePred (· ∈ V(G))]
    (S : Finset α) (hSV : (S : Set α) ⊆ V(G)) :
    (G.incidentEdges (S.subtype (· ∈ V(G)))).card =
      E(G.induce (S : Set α)).ncard + (G.edgeCut (S : Set α)).ncard := by
  classical
  cases nonempty_fintype V(G)
  let S' : Finset V(G) := S.subtype (· ∈ V(G))
  have hcomp : (G.incidentEdges S').card + (G.internalEdges S'ᶜ).card = Fintype.card E(G) :=
    G.card_incidentEdges_add_card_internalEdges_compl S'
  have htot : ∑ v : V(G), G.degree v.val = 2 * Fintype.card E(G) := by
    simpa using G.sum_degree_eq_two_mul_card_edgeSet
  let T : Finset α := (S'ᶜ).map ⟨Subtype.val, Subtype.val_injective⟩
  have hTV : (T : Set α) ⊆ V(G) := by
    intro x hx
    obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hx
    exact v.property
  have hT_sub : T.subtype (· ∈ V(G)) = S'ᶜ := by ext v; simp [T, S']
  have hdegS := G.sum_degree_eq_two_mul_ncard_induce_add_ncard_edgeCut hSV
  have hdegT := G.sum_degree_eq_two_mul_ncard_induce_add_ncard_edgeCut hTV
  have hcardT : (G.internalEdges S'ᶜ).card = E(G.induce (T : Set α)).ncard := by
    rw [← hT_sub]
    exact G.card_internalEdges_subtype_eq_ncard_induce T
  have hcut_eq : G.edgeCut (T : Set α) = G.edgeCut (S : Set α) := edgeCut_map_compl S
  rw [hcut_eq] at hdegT
  have hsum_split :
      (∑ x ∈ S, G.degree x) + ∑ x ∈ T, G.degree x = ∑ v : V(G), G.degree v.val := by
    rw [← sum_subtype_vertexSet_eq S hSV G.degree,
      ← sum_subtype_vertexSet_eq T hTV G.degree, hT_sub]
    exact Finset.sum_add_sum_compl S' (fun v : V(G) ↦ G.degree v.val)
  change (G.incidentEdges S').card = _
  omega

/-- Subset degree--cut characterization of bounded-outdegree orientations: for `l ≤ u` on `V(G)`,
there exists an orientation `o` with `l v ≤ o.outdegree v ≤ u v` for all `v` iff every vertex
subset `S ⊆ V(G)` satisfies `l(S) ≤ |E(G[S])| + |δ(S)|` and `|E(G[S])| ≤ u(S)`. -/
theorem exists_orientation_outdegree_mem_Icc_iff_edgeCut
    [Fintype E(G)] [Finite V(G)] {l u : V(G) → ℕ} (hlu : l ≤ u) :
    (∃ o : G.Orientation, ∀ v : V(G), o.outdegree v ∈ Set.Icc (l v) (u v)) ↔
      (∀ (S : Finset α) (_hSV : (S : Set α) ⊆ V(G)) [DecidablePred (· ∈ V(G))],
        (∑ v ∈ S.subtype (· ∈ V(G)), l v) ≤
          E(G.induce (S : Set α)).ncard + (G.edgeCut (S : Set α)).ncard) ∧
      (∀ (S : Finset α) (_hSV : (S : Set α) ⊆ V(G)) [DecidablePred (· ∈ V(G))],
        E(G.induce (S : Set α)).ncard ≤ ∑ v ∈ S.subtype (· ∈ V(G)), u v) := by
  classical
  cases nonempty_fintype V(G)
  rw [G.exists_orientation_outdegree_mem_Icc_iff hlu]
  have bridge : ∀ (S : Finset V(G)),
      ∃ T : Finset α, (T : Set α) ⊆ V(G) ∧ T.subtype (· ∈ V(G)) = S := by
    intro S
    refine ⟨S.map ⟨Subtype.val, Subtype.val_injective⟩, ?_, ?_⟩
    · intro x hx
      obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hx
      exact v.property
    · ext v
      simp
  constructor
  · rintro ⟨hupper, hlower⟩
    refine ⟨fun S hSV _ ↦ ?_, fun S _ _ ↦ ?_⟩
    · convert (hlower (S.subtype (· ∈ V(G)))).trans_eq
        (card_incidentEdges_eq_ncard_induce_add_ncard_edgeCut S hSV)
    · convert hupper (S.subtype (· ∈ V(G)))
      exact (G.card_internalEdges_subtype_eq_ncard_induce S).symm
  · rintro ⟨hlower, hupper⟩
    refine ⟨fun S ↦ ?_, fun S ↦ ?_⟩
    · obtain ⟨T, hTV, rfl⟩ := bridge S
      rw [G.card_internalEdges_subtype_eq_ncard_induce T]
      exact hupper T hTV
    · obtain ⟨T, hTV, rfl⟩ := bridge S
      rw [card_incidentEdges_eq_ncard_induce_add_ncard_edgeCut T hTV]
      exact hlower T hTV

/-- **Balanced orientation via Frank--Gyárfás**: every finite multigraph `G` admits an
orientation `o` satisfying `G.degree v / 2 ≤ o.outdegree v ≤ (G.degree v + 1) / 2` for every
`v ∈ V(G)`. -/
theorem exists_orientation_outdegree_mem_Icc_floor_ceil
    [Fintype E(G)] [Finite V(G)] :
    ∃ o : G.Orientation, ∀ v : V(G),
      o.outdegree v ∈ Set.Icc (G.degree v / 2) ((G.degree v + 1) / 2) := by
  classical
  let l : V(G) → ℕ := fun v ↦ G.degree v.val / 2
  let u : V(G) → ℕ := fun v ↦ (G.degree v.val + 1) / 2
  have hlu : l ≤ u := fun v ↦ by simp only [l, u]; omega
  refine (G.exists_orientation_outdegree_mem_Icc_iff_edgeCut hlu).mpr ⟨?_, ?_⟩
  · intro S hSV _
    have hdeg := G.sum_degree_eq_two_mul_ncard_induce_add_ncard_edgeCut hSV
    have hsum_deg : ∑ x ∈ S, G.degree x = ∑ v ∈ S.subtype (· ∈ V(G)), G.degree v.val :=
      (sum_subtype_vertexSet_eq S hSV G.degree).symm
    have hsum_l : ∑ v ∈ S.subtype (· ∈ V(G)), 2 * l v ≤
        ∑ v ∈ S.subtype (· ∈ V(G)), G.degree v.val :=
      Finset.sum_le_sum fun v _ ↦ by simp only [l]; omega
    rw [← Finset.mul_sum] at hsum_l
    omega
  · intro S hSV _
    have hdeg := G.sum_degree_eq_two_mul_ncard_induce_add_ncard_edgeCut hSV
    have hsum_deg : ∑ x ∈ S, G.degree x = ∑ v ∈ S.subtype (· ∈ V(G)), G.degree v.val :=
      (sum_subtype_vertexSet_eq S hSV G.degree).symm
    have hsum_u : ∑ v ∈ S.subtype (· ∈ V(G)), G.degree v.val ≤
        ∑ v ∈ S.subtype (· ∈ V(G)), 2 * u v :=
      Finset.sum_le_sum fun v _ ↦ by simp only [u]; omega
    rw [← Finset.mul_sum] at hsum_u
    omega

/-- Any finite multigraph `G` with `G.degree v ≤ 2` for all `v` admits an orientation with
`o.outdegree v ≤ 1` for all `v`. -/
theorem exists_orientation_outdegree_le_one_of_degree_le_two
    [Fintype E(G)] [Finite V(G)] (hmax : ∀ v : V(G), G.degree v.val ≤ 2) :
    ∃ o : G.Orientation, ∀ v : V(G), o.outdegree v ≤ 1 := by
  obtain ⟨o, ho⟩ := G.exists_orientation_outdegree_mem_Icc_floor_ceil
  refine ⟨o, fun v ↦ ?_⟩
  have h1 := (ho v).2
  have h2 := hmax v
  omega

end FrankGyarfasCut

/-! ### Independent Sets, Degeneracy, Maximum Average Degree, and Partition Orientations -/

section MaximumAverageDegree

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- A vertex subset `S` of a multigraph `G` is an independent set if `S ⊆ V(G)` and no two
vertices of `S` (not necessarily distinct, so excluding loops on `S`) are adjacent in `G`. -/
def IsIndepSet (G : Graph α β) (S : Set α) : Prop :=
  S ⊆ V(G) ∧ ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → ¬ G.Adj x y

/-- Unfolding characterization of `Graph.IsIndepSet`. -/
theorem isIndepSet_def (G : Graph α β) (S : Set α) :
    G.IsIndepSet S ↔ S ⊆ V(G) ∧ ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → ¬ G.Adj x y :=
  Iff.rfl

/-- Implicit-argument characterization of `Graph.IsIndepSet`. -/
theorem isIndepSet_iff {S : Set α} :
    G.IsIndepSet S ↔ S ⊆ V(G) ∧ ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → ¬ G.Adj x y :=
  Iff.rfl

/-- Every independent vertex set of `G` is contained in `V(G)`. -/
theorem IsIndepSet.subset_vertexSet {S : Set α} (h : G.IsIndepSet S) : S ⊆ V(G) :=
  h.1

/-- No two vertices of an independent set `S` are adjacent in `G`. -/
theorem IsIndepSet.not_adj {S : Set α} (h : G.IsIndepSet S) {x y : α}
    (hx : x ∈ S) (hy : y ∈ S) : ¬ G.Adj x y :=
  h.2 hx hy

/-- Subsets of an independent set are independent. -/
theorem IsIndepSet.anti {S T : Set α} (hT : G.IsIndepSet T) (hST : S ⊆ T) :
    G.IsIndepSet S :=
  ⟨hST.trans hT.1, fun _ hx _ hy ↦ hT.2 (hST hx) (hST hy)⟩

/-- The empty set is an independent set in every multigraph. -/
theorem isIndepSet_empty (G : Graph α β) : G.IsIndepSet ∅ :=
  ⟨Set.empty_subset _, fun _ hx ↦ False.elim hx⟩

/-- Adjoining a vertex `v ∈ V(G)` non-adjacent to every vertex of an independent set `S` in a
loopless multigraph yields an independent set. -/
theorem IsIndepSet.insert [G.Loopless] {S : Set α} {v : α}
    (hS : G.IsIndepSet S) (hv : v ∈ V(G)) (hadj : ∀ u ∈ S, ¬ G.Adj v u) :
    G.IsIndepSet (insert v S) := by
  refine ⟨Set.insert_subset hv hS.1, ?_⟩
  rintro x (rfl | hx) y (rfl | hy)
  · exact G.not_adj_self _
  · exact hadj y hy
  · exact fun h ↦ hadj x hx h.symm
  · exact hS.2 hx hy

/-- An independent vertex set induces an edgeless subgraph. -/
theorem IsIndepSet.edgeSet_induce_eq_empty {S : Set α} (h : G.IsIndepSet S) :
    E(G.induce S) = ∅ := by
  ext e
  simp only [edgeSet_induce, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists,
    not_and]
  intro x y hxy hxS hyS
  exact h.2 hxS hyS hxy.adj

/-- A subset `S` is an independent set of `G` if and only if `S ⊆ V(G)` and `G.induce S` has no
edges. -/
theorem isIndepSet_iff_edgeSet_induce_eq_empty {S : Set α} :
    G.IsIndepSet S ↔ S ⊆ V(G) ∧ E(G.induce S) = ∅ := by
  refine ⟨fun h ↦ ⟨h.1, h.edgeSet_induce_eq_empty⟩, fun ⟨hSV, hE⟩ ↦ ⟨hSV, ?_⟩⟩
  intro x hx y hy hadj
  obtain ⟨e, hxy⟩ := hadj
  have he : e ∈ E(G.induce S) := by
    simp only [edgeSet_induce, Set.mem_ofPred_eq]
    exact ⟨x, y, hxy, hx, hy⟩
  rw [hE] at he
  exact he

/-- A multigraph `G` is `k`-degenerate if every nonempty subgraph `H ≤ G` contains a vertex of
degree at most `k` in `H`. -/
def IsDegenerate (G : Graph α β) (k : ℕ) : Prop :=
  ∀ H : Graph α β, H ≤ G → V(H).Nonempty → ∃ v ∈ V(H), H.degree v ≤ k

/-- Unfolding characterization of `Graph.IsDegenerate`. -/
theorem isDegenerate_def (G : Graph α β) (k : ℕ) :
    G.IsDegenerate k ↔
      ∀ H : Graph α β, H ≤ G → V(H).Nonempty → ∃ v ∈ V(H), H.degree v ≤ k :=
  Iff.rfl

/-- Subgraphs of a `k`-degenerate multigraph are `k`-degenerate. -/
theorem IsDegenerate.mono {G H : Graph α β} {k : ℕ} (hG : G.IsDegenerate k) (hHG : H ≤ G) :
    H.IsDegenerate k :=
  fun K hKH hne ↦ hG K (hKH.trans hHG) hne

/-- Maximum average degree `max { 2 * |E(H)| / |V(H)| : H ≤ G, V(H) ≠ ∅ }` in `ℝ`
(defaulting to `0` on empty graphs via `sSup ∅ = 0`). -/
noncomputable def maxAverageDegree (G : Graph α β) : ℝ :=
  sSup { q : ℝ | ∃ H : Graph α β, H ≤ G ∧ V(H).Nonempty ∧
    q = (2 * (E(H).ncard : ℝ)) / (V(H).ncard : ℝ) }

/-- Unfolding equation for `Graph.maxAverageDegree`. -/
theorem maxAverageDegree_def (G : Graph α β) :
    G.maxAverageDegree =
      sSup { q : ℝ | ∃ H : Graph α β, H ≤ G ∧ V(H).Nonempty ∧
        q = (2 * (E(H).ncard : ℝ)) / (V(H).ncard : ℝ) } :=
  (rfl)

/-- Every edgeless multigraph has maximum average degree `0`. -/
theorem maxAverageDegree_eq_zero_of_edgeSet_eq_empty (hE : E(G) = ∅) :
    G.maxAverageDegree = 0 := by
  rw [maxAverageDegree_def]
  have hsub : { q : ℝ | ∃ H : Graph α β, H ≤ G ∧ V(H).Nonempty ∧
      q = (2 * (E(H).ncard : ℝ)) / (V(H).ncard : ℝ) } ⊆ {0} := by
    rintro q ⟨H, hHG, _, rfl⟩
    have hEH : E(H) = ∅ := Set.eq_empty_of_subset hHG.edgeSet_mono hE
    simp [hEH]
  rcases Set.subset_singleton_iff_eq.mp hsub with hempty | hzero
  · rw [hempty, Real.sSup_empty]
  · rw [hzero, csSup_singleton]

/-- The induced subgraph on any independent set has maximum average degree `0`. -/
theorem IsIndepSet.maxAverageDegree_induce_eq_zero {S : Set α} (h : G.IsIndepSet S) :
    (G.induce S).maxAverageDegree = 0 :=
  maxAverageDegree_eq_zero_of_edgeSet_eq_empty h.edgeSet_induce_eq_empty

/-- Internal-edge characterization of `G.maxAverageDegree ≤ 2 * a` on finite multigraphs. -/
theorem maxAverageDegree_le_two_mul_iff [Fintype E(G)] [Finite V(G)] (a : ℕ) :
    G.maxAverageDegree ≤ 2 * (a : ℝ) ↔
      ∀ S : Finset V(G), (G.internalEdges S).card ≤ a * S.card := by
  classical
  cases nonempty_fintype V(G)
  have hbdd : BddAbove { q : ℝ | ∃ H : Graph α β, H ≤ G ∧ V(H).Nonempty ∧
      q = (2 * (E(H).ncard : ℝ)) / (V(H).ncard : ℝ) } := by
    refine ⟨2 * (E(G).ncard : ℝ), ?_⟩
    rintro q ⟨H, hHG, hVH, rfl⟩
    have hVfin : V(H).Finite := (Set.toFinite V(G)).subset hHG.vertexSet_mono
    have hVpos : 0 < V(H).ncard := hVH.ncard_pos hVfin
    have h1 : (1 : ℝ) ≤ (V(H).ncard : ℝ) := by exact_mod_cast hVpos
    have hE : (E(H).ncard : ℝ) ≤ (E(G).ncard : ℝ) := by
      exact_mod_cast Set.ncard_le_ncard hHG.edgeSet_mono (Set.toFinite E(G))
    have hnum : (2 * (E(H).ncard : ℝ)) / (V(H).ncard : ℝ) ≤
        (2 * (E(G).ncard : ℝ)) / 1 := by
      gcongr
    simpa using hnum
  constructor
  · intro hmad S
    by_cases hS : S = ∅
    · subst hS; simp
    · obtain ⟨v, hv⟩ := Finset.ne_empty_iff_nonempty.mp hS
      let T : Finset α := S.map ⟨Subtype.val, Subtype.val_injective⟩
      have hTV : (T : Set α) ⊆ V(G) := by
        intro x hx; obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hx; exact w.property
      have hT_sub : T.subtype (· ∈ V(G)) = S := by ext w; simp [T]
      let H := G.induce (T : Set α)
      have hVHne : V(H).Nonempty := ⟨v.val, Finset.mem_coe.mpr
        (Finset.mem_map.mpr ⟨v, hv, rfl⟩)⟩
      have hq : ((2 * (E(H).ncard : ℝ)) / (V(H).ncard : ℝ)) ≤ G.maxAverageDegree :=
        le_csSup hbdd ⟨H, G.induce_le hTV, hVHne, rfl⟩
      have hle : (2 * (E(H).ncard : ℝ)) / (V(H).ncard : ℝ) ≤ 2 * (a : ℝ) :=
        hq.trans hmad
      have hVeq : (V(H).ncard : ℝ) = S.card := by
        rw [vertexSet_induce, Set.ncard_coe_finset, Finset.card_map]
      have hEeq : (E(H).ncard : ℝ) = (G.internalEdges S).card := by
        rw [← hT_sub, G.card_internalEdges_subtype_eq_ncard_induce T]
      rw [hVeq, hEeq] at hle
      have hSpos : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr ⟨v, hv⟩
      rw [div_le_iff₀ hSpos] at hle
      have hr : ((G.internalEdges S).card : ℝ) ≤ ((a * S.card : ℕ) : ℝ) := by
        have h1 : ((G.internalEdges S).card : ℝ) ≤ (a : ℝ) * (S.card : ℝ) :=
          le_of_mul_le_mul_left (by simpa [mul_assoc] using hle) zero_lt_two
        simpa [Nat.cast_mul] using h1
      exact Nat.cast_le.mp hr
  · intro hint
    refine Real.sSup_le ?_ (by positivity)
    rintro q ⟨H, hHG, hVH, rfl⟩
    have hVfin : V(H).Finite := (Set.toFinite V(G)).subset hHG.vertexSet_mono
    have hVpos : (0 : ℝ) < V(H).ncard := by
      exact_mod_cast hVH.ncard_pos hVfin
    let S : Finset V(G) := Finset.univ.filter fun v ↦ v.val ∈ V(H)
    have hScard : S.card = V(H).ncard := by
      rw [← Set.ncard_coe_finset]
      have : (S : Set V(G)) = Subtype.val ⁻¹' V(H) := by ext v; simp [S]
      rw [this, ← Set.ncard_image_of_injective _ Subtype.val_injective]
      congr 1
      ext x
      simp [hHG.vertexSet_mono]
    have hEcard : E(H).ncard ≤ (G.internalEdges S).card := by
      have hsub : E(H) ⊆ Subtype.val '' ((G.internalEdges S : Finset E(G)) : Set E(G)) :=
        fun e he ↦ by
          obtain ⟨x, y, hxy⟩ := H.exists_isLink_of_mem_edgeSet he
          have hxyG := hxy.mono hHG
          exact ⟨⟨e, hxyG.edge_mem⟩, Finset.mem_coe.mpr (G.mem_internalEdges.mpr
            ⟨⟨x, hxyG.left_mem⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy.left_mem⟩,
             ⟨y, hxyG.right_mem⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy.right_mem⟩,
             hxyG⟩), rfl⟩
      have hnc := Set.ncard_le_ncard hsub ((G.internalEdges S).finite_toSet.image _)
      rwa [Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset] at hnc
    have hnat : E(H).ncard ≤ a * V(H).ncard := hScard ▸ hEcard.trans (hint S)
    rw [div_le_iff₀ hVpos]
    have hr : (E(H).ncard : ℝ) ≤ (a : ℝ) * (V(H).ncard : ℝ) := by exact_mod_cast hnat
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left hr zero_le_two

/-- Induced-subgraph characterization of `G.maxAverageDegree ≤ 2 * a` on finite multigraphs. -/
theorem maxAverageDegree_le_two_mul_iff_induce [Finite E(G)] [Finite V(G)] (a : ℕ) :
    G.maxAverageDegree ≤ 2 * (a : ℝ) ↔
      ∀ (S : Finset α), (S : Set α) ⊆ V(G) → E(G.induce (S : Set α)).ncard ≤ a * S.card := by
  classical
  cases nonempty_fintype E(G)
  rw [G.maxAverageDegree_le_two_mul_iff a]
  constructor
  · intro h S hSV
    have hsub := G.card_internalEdges_subtype_eq_ncard_induce S
    have hcard : (S.subtype (· ∈ V(G))).card = S.card := card_subtype_eq_of_subset S hSV
    rw [← hsub, ← hcard]
    exact h _
  · intro h S
    let T : Finset α := S.map ⟨Subtype.val, Subtype.val_injective⟩
    have hTV : (T : Set α) ⊆ V(G) := by
      intro x hx; obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hx; exact w.property
    have hT_sub : T.subtype (· ∈ V(G)) = S := by ext w; simp [T]
    have h1 := G.card_internalEdges_subtype_eq_ncard_induce T
    rw [hT_sub] at h1
    have h2 := h T hTV
    simp only [T, Finset.card_map] at h2
    exact h1 ▸ h2

private lemma edgeSet_induce_eq_of_subset (G : Graph α β) {U S : Set α} (hSU : S ⊆ U) :
    E((G.induce U).induce S) = E(G.induce S) := by
  ext e
  simp only [edgeSet_induce, Set.mem_ofPred_eq, induce_isLink]
  constructor
  · rintro ⟨x, y, ⟨hxy, _, _⟩, hxS, hyS⟩
    exact ⟨x, y, hxy, hxS, hyS⟩
  · rintro ⟨x, y, hxy, hxS, hyS⟩
    exact ⟨x, y, ⟨hxy, hSU hxS, hSU hyS⟩, hxS, hyS⟩

/-- **Alon--Bollobás--Gyárfás--Lehel--Scott (2007)**: a finite multigraph `G` admits an orientation
where every vertex `v` satisfies `o.outdegree v ≤ a ∨ o.indegree v ≤ b` iff there exists a vertex
partition `(V₁, V₂)` with `mad(G[V₁]) ≤ 2a` and `mad(G[V₂]) ≤ 2b`. -/
theorem exists_orientation_outdegree_le_or_indegree_le_iff
    [Fintype E(G)] [Finite V(G)] (a b : ℕ) :
    (∃ o : G.Orientation, ∀ v : V(G), o.outdegree v ≤ a ∨ o.indegree v ≤ b) ↔
      ∃ V₁ V₂ : Set α, Disjoint V₁ V₂ ∧ V₁ ∪ V₂ = V(G) ∧
        (G.induce V₁).maxAverageDegree ≤ 2 * (a : ℝ) ∧
        (G.induce V₂).maxAverageDegree ≤ 2 * (b : ℝ) := by
  classical
  cases nonempty_fintype V(G)
  constructor
  · rintro ⟨o, ho⟩
    let V₁ : Set α := { x : α | ∃ hx : x ∈ V(G), o.outdegree ⟨x, hx⟩ ≤ a }
    let V₂ : Set α := V(G) \ V₁
    have hdisj : Disjoint V₁ V₂ := Set.disjoint_sdiff_right
    have hsub₁ : V₁ ⊆ V(G) := fun _ hx ↦ hx.1
    have hsub₂ : V₂ ⊆ V(G) := Set.sdiff_subset
    have hunion : V₁ ∪ V₂ = V(G) := by
      ext x
      simp only [Set.mem_union, Set.mem_sdiff, V₂]
      exact ⟨fun h ↦ h.elim (fun hx ↦ hsub₁ hx) And.left,
        fun hx ↦ by by_cases hx1 : x ∈ V₁ <;> tauto⟩
    have hm1 : (G.induce V₁).maxAverageDegree ≤ 2 * (a : ℝ) := by
      have hE1 : Finite E(G.induce V₁) :=
        Set.Finite.to_subtype ((Set.toFinite E(G)).subset (G.induce_le hsub₁).edgeSet_mono)
      have hV1 : Finite V(G.induce V₁) :=
        Set.Finite.to_subtype ((Set.toFinite V(G)).subset (G.induce_le hsub₁).vertexSet_mono)
      rw [maxAverageDegree_le_two_mul_iff_induce]
      intro S hSV1
      have hSV : (S : Set α) ⊆ V(G) := hSV1.trans (vertexSet_induce G V₁ ▸ hsub₁)
      let S' : Finset V(G) := S.subtype (· ∈ V(G))
      have hS' : S'.card = S.card := card_subtype_eq_of_subset S hSV
      have h1 : E((G.induce V₁).induce (S : Set α)).ncard ≤ (G.internalEdges S').card := by
        rw [G.card_internalEdges_subtype_eq_ncard_induce S,
          edgeSet_induce_eq_of_subset G (vertexSet_induce G V₁ ▸ hSV1)]
      have h2 : (G.internalEdges S').card ≤ ∑ v ∈ S', o.outdegree v := by
        simpa only [o.indegree_reverse] using o.reverse.card_internalEdges_le_sum_indegree S'
      have h3 : ∑ v ∈ S', o.outdegree v ≤ ∑ _v ∈ S', a :=
        Finset.sum_le_sum fun v hv ↦ (hSV1 (Finset.mem_subtype.mp hv)).2
      rw [Finset.sum_const, smul_eq_mul, hS'] at h3
      exact (h1.trans (h2.trans h3)).trans_eq (mul_comm S.card a)
    have hm2 : (G.induce V₂).maxAverageDegree ≤ 2 * (b : ℝ) := by
      have hE2 : Finite E(G.induce V₂) :=
        Set.Finite.to_subtype ((Set.toFinite E(G)).subset (G.induce_le hsub₂).edgeSet_mono)
      have hV2 : Finite V(G.induce V₂) :=
        Set.Finite.to_subtype ((Set.toFinite V(G)).subset (G.induce_le hsub₂).vertexSet_mono)
      rw [maxAverageDegree_le_two_mul_iff_induce]
      intro S hSV2
      have hSV : (S : Set α) ⊆ V(G) := hSV2.trans (vertexSet_induce G V₂ ▸ hsub₂)
      let S' : Finset V(G) := S.subtype (· ∈ V(G))
      have hS' : S'.card = S.card := card_subtype_eq_of_subset S hSV
      have h1 : E((G.induce V₂).induce (S : Set α)).ncard ≤ (G.internalEdges S').card := by
        rw [G.card_internalEdges_subtype_eq_ncard_induce S,
          edgeSet_induce_eq_of_subset G (vertexSet_induce G V₂ ▸ hSV2)]
      have h2 : (G.internalEdges S').card ≤ ∑ v ∈ S', o.indegree v :=
        o.card_internalEdges_le_sum_indegree S'
      have h3 : ∑ v ∈ S', o.indegree v ≤ ∑ _v ∈ S', b :=
        Finset.sum_le_sum fun v hv ↦ by
          have hv2 := hSV2 (Finset.mem_subtype.mp hv)
          rcases ho v with ha | hb
          · exact absurd ⟨v.property, ha⟩ hv2.2
          · exact hb
      rw [Finset.sum_const, smul_eq_mul, hS'] at h3
      exact (h1.trans (h2.trans h3)).trans_eq (mul_comm S.card b)
    exact ⟨V₁, V₂, hdisj, hunion, hm1, hm2⟩
  · rintro ⟨V₁, V₂, hdisj, hunion, hm1, hm2⟩
    have hsub₁ : V₁ ⊆ V(G) := hunion ▸ Set.subset_union_left
    have hsub₂ : V₂ ⊆ V(G) := hunion ▸ Set.subset_union_right
    have hE1 : Finite E(G.induce V₁) :=
      Set.Finite.to_subtype ((Set.toFinite E(G)).subset (G.induce_le hsub₁).edgeSet_mono)
    have hV1 : Finite V(G.induce V₁) :=
      Set.Finite.to_subtype ((Set.toFinite V(G)).subset (G.induce_le hsub₁).vertexSet_mono)
    have hE2 : Finite E(G.induce V₂) :=
      Set.Finite.to_subtype ((Set.toFinite E(G)).subset (G.induce_le hsub₂).edgeSet_mono)
    have hV2 : Finite V(G.induce V₂) :=
      Set.Finite.to_subtype ((Set.toFinite V(G)).subset (G.induce_le hsub₂).vertexSet_mono)
    let _ := Fintype.ofFinite E(G.induce V₁)
    let _ := Fintype.ofFinite E(G.induce V₂)
    have hint1 : ∀ S : Finset V(G.induce V₁),
        ((G.induce V₁).internalEdges S).card ≤ ∑ _v ∈ S, a := by
      intro S
      have h1 := ((G.induce V₁).maxAverageDegree_le_two_mul_iff a).mp hm1 S
      simpa [Finset.sum_const, smul_eq_mul, mul_comm] using h1
    have hint2 : ∀ S : Finset V(G.induce V₂),
        ((G.induce V₂).internalEdges S).card ≤ ∑ _v ∈ S, b := by
      intro S
      have h1 := ((G.induce V₂).maxAverageDegree_le_two_mul_iff b).mp hm2 S
      simpa [Finset.sum_const, smul_eq_mul, mul_comm] using h1
    obtain ⟨o₁, ho₁⟩ := (G.induce V₁).exists_orientation_outdegree_le_iff (fun _ ↦ a) |>.mpr hint1
    obtain ⟨o₂, ho₂⟩ := (G.induce V₂).exists_orientation_indegree_le_iff (fun _ ↦ b) |>.mpr hint2
    have hchoose : ∀ e : E(G),
        ∃ u w : V(G), G.IsLink e.val u.val w.val ∧
          ((∃ he1 : e.val ∈ E(G.induce V₁), (o₁.tail ⟨e.val, he1⟩).val = u.val) ∨
           (∃ he2 : e.val ∈ E(G.induce V₂), (o₂.tail ⟨e.val, he2⟩).val = u.val) ∨
           (u.val ∈ V₂ ∧ w.val ∈ V₁)) := by
      intro e
      obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet e.property
      by_cases hx1 : x ∈ V₁ <;> by_cases hy1 : y ∈ V₁
      · have he1 : e.val ∈ E(G.induce V₁) := ⟨x, y, hxy, hx1, hy1⟩
        let u := (o₁.tail ⟨e.val, he1⟩).val
        let w := (o₁.head ⟨e.val, he1⟩).val
        have huw : G.IsLink e.val u w := (o₁.isLink ⟨e.val, he1⟩).1
        exact ⟨⟨u, huw.left_mem⟩, ⟨w, huw.right_mem⟩, huw, .inl ⟨he1, rfl⟩⟩
      · have hy2 : y ∈ V₂ := (Set.mem_union _ _ _).mp (hunion ▸ hxy.right_mem) |>.resolve_left hy1
        exact ⟨⟨y, hxy.right_mem⟩, ⟨x, hxy.left_mem⟩, hxy.symm, .inr (.inr ⟨hy2, hx1⟩)⟩
      · have hx2 : x ∈ V₂ := (Set.mem_union _ _ _).mp (hunion ▸ hxy.left_mem) |>.resolve_left hx1
        exact ⟨⟨x, hxy.left_mem⟩, ⟨y, hxy.right_mem⟩, hxy, .inr (.inr ⟨hx2, hy1⟩)⟩
      · have hx2 : x ∈ V₂ := (Set.mem_union _ _ _).mp (hunion ▸ hxy.left_mem) |>.resolve_left hx1
        have hy2 : y ∈ V₂ := (Set.mem_union _ _ _).mp (hunion ▸ hxy.right_mem) |>.resolve_left hy1
        have he2 : e.val ∈ E(G.induce V₂) := ⟨x, y, hxy, hx2, hy2⟩
        let u := (o₂.tail ⟨e.val, he2⟩).val
        let w := (o₂.head ⟨e.val, he2⟩).val
        have huw : G.IsLink e.val u w := (o₂.isLink ⟨e.val, he2⟩).1
        exact ⟨⟨u, huw.left_mem⟩, ⟨w, huw.right_mem⟩, huw, .inr (.inl ⟨he2, rfl⟩)⟩
    choose u w huw hprop using hchoose
    let o : G.Orientation := ⟨u, w, huw⟩
    refine ⟨o, fun v ↦ ?_⟩
    by_cases hv1 : v.val ∈ V₁
    · refine .inl ?_
      let A : Finset E(G) := Finset.univ.filter fun e ↦ o.tail e = v
      let B : Finset E(G.induce V₁) := Finset.univ.filter fun e ↦ o₁.tail e = ⟨v.val, hv1⟩
      have hsub : Subtype.val '' (A : Set E(G)) ⊆ Subtype.val '' (B : Set E(G.induce V₁)) := by
        rintro _ ⟨e, he, rfl⟩
        have he' := (Finset.mem_filter.mp (Finset.mem_coe.mp he)).2
        rcases hprop e with ⟨he1, htail⟩ | ⟨he2, htail⟩ | ⟨hu2, _⟩
        · exact ⟨⟨e.val, he1⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Subtype.ext (htail.trans (congrArg Subtype.val he'))⟩), rfl⟩
        · exfalso
          have h2 : (o₂.tail ⟨e.val, he2⟩).val ∈ V₂ := (o₂.tail ⟨e.val, he2⟩).property
          rw [htail, congrArg Subtype.val he'] at h2
          exact Set.disjoint_left.mp hdisj hv1 h2
        · exfalso
          have h1 : (u e).val = v.val := congrArg Subtype.val he'
          exact Set.disjoint_left.mp hdisj hv1 (h1 ▸ hu2)
      have hnc := Set.ncard_le_ncard hsub (B.finite_toSet.image _)
      rw [Set.ncard_image_of_injective _ Subtype.val_injective,
        Set.ncard_image_of_injective _ Subtype.val_injective,
        Set.ncard_coe_finset, Set.ncard_coe_finset] at hnc
      rw [← o.outdegree_def, ← o₁.outdegree_def] at hnc
      exact hnc.trans (ho₁ ⟨v.val, hv1⟩)
    · have hv12 : v.val ∈ V₁ ∪ V₂ := by rw [hunion]; exact v.property
      have hv2 : v.val ∈ V₂ := hv12.resolve_left hv1
      refine .inr ?_
      let A : Finset E(G) := Finset.univ.filter fun e ↦ o.head e = v
      let B : Finset E(G.induce V₂) := Finset.univ.filter fun e ↦ o₂.head e = ⟨v.val, hv2⟩
      have hsub : Subtype.val '' (A : Set E(G)) ⊆ Subtype.val '' (B : Set E(G.induce V₂)) := by
        rintro _ ⟨e, he, rfl⟩
        have he' := (Finset.mem_filter.mp (Finset.mem_coe.mp he)).2
        rcases hprop e with ⟨he1, htail1⟩ | ⟨he2, htail⟩ | ⟨_, hw1⟩
        · exfalso
          have hlinkG : G.IsLink e.val (u e).val (w e).val := o.isLink e
          have hlink1 : G.IsLink e.val (o₁.tail ⟨e.val, he1⟩).val (o₁.head ⟨e.val, he1⟩).val :=
            (o₁.isLink ⟨e.val, he1⟩).1
          rw [htail1] at hlink1
          have hweq : (w e).val = (o₁.head ⟨e.val, he1⟩).val := hlinkG.right_unique hlink1
          have h1 : (w e).val = v.val := congrArg Subtype.val he'
          have hmem : (o₁.head ⟨e.val, he1⟩).val ∈ V₁ := (o₁.head ⟨e.val, he1⟩).property
          rw [← hweq, h1] at hmem
          exact hv1 hmem
        · have hlinkG : G.IsLink e.val (u e).val (w e).val := o.isLink e
          have hlink2 : G.IsLink e.val (o₂.tail ⟨e.val, he2⟩).val (o₂.head ⟨e.val, he2⟩).val :=
            (o₂.isLink ⟨e.val, he2⟩).1
          have hhead2 : (o₂.head ⟨e.val, he2⟩).val = v.val := by
            have h1 := hlink2
            rw [htail] at h1
            exact (hlinkG.right_unique h1).symm.trans (congrArg Subtype.val he')
          exact ⟨⟨e.val, he2⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Subtype.ext hhead2⟩), rfl⟩
        · exfalso
          have h1 : (w e).val = v.val := congrArg Subtype.val he'
          exact hv1 (h1 ▸ hw1)
      have hnc := Set.ncard_le_ncard hsub (B.finite_toSet.image _)
      rw [Set.ncard_image_of_injective _ Subtype.val_injective,
        Set.ncard_image_of_injective _ Subtype.val_injective,
        Set.ncard_coe_finset, Set.ncard_coe_finset] at hnc
      rw [← o.indegree_def, ← o₂.indegree_def] at hnc
      exact hnc.trans (ho₂ ⟨v.val, hv2⟩)

end MaximumAverageDegree

/-! ### Canonical Open Conjectures and Preprint Hypotheses -/

section OpenConjectures

/-- **Constant-List Regular Forbidden Outdegree Conjecture** (Akbari, Dalirrooyfard, Ehsani, Ozeki,
and Sherkati, 2020): every `d`-regular finite loopless multigraph `G` and every forbidden list
`F ⊆ {0, ..., d}` with `2 * #F < d` admits an `F`-avoiding orientation. -/
def RegularForbiddenOutDegreeConjecture : Prop :=
  ∀ {α : Type u} {β : Type v} (G : Graph α β) [G.Loopless] [Fintype E(G)] [Finite V(G)] (d : ℕ),
    G.IsRegularOfDegree d → ∀ (F : Finset ℕ), F ⊆ Finset.range (d + 1) →
    2 * F.card < d → ∃ o : G.Orientation, o.IsAvoiding (fun _ ↦ F)

/-- Unfolding characterization of `Graph.RegularForbiddenOutDegreeConjecture`. -/
theorem regularForbiddenOutDegreeConjecture_def :
    RegularForbiddenOutDegreeConjecture.{u, v} ↔
      ∀ {α : Type u} {β : Type v} (G : Graph α β) [G.Loopless] [Fintype E(G)] [Finite V(G)]
        (d : ℕ), G.IsRegularOfDegree d → ∀ (F : Finset ℕ),
        F ⊆ Finset.range (d + 1) → 2 * F.card < d →
        ∃ o : G.Orientation, o.IsAvoiding (fun _ ↦ F) :=
  Iff.rfl

/-- Characterization of `Graph.RegularForbiddenOutDegreeConjecture`. -/
theorem regularForbiddenOutDegreeConjecture_iff :
    RegularForbiddenOutDegreeConjecture.{u, v} ↔
      ∀ {α : Type u} {β : Type v} (G : Graph α β) [G.Loopless] [Fintype E(G)] [Finite V(G)]
        (d : ℕ), G.IsRegularOfDegree d → ∀ (F : Finset ℕ),
        F ⊆ Finset.range (d + 1) → 2 * F.card < d →
        ∃ o : G.Orientation, o.IsAvoiding (fun _ ↦ F) :=
  Iff.rfl

/-- **Generalized Forbidden Outdegree Conjecture** (Akbari, Dalirrooyfard, Ehsani, Ozeki, and
Sherkati, 2020): every finite loopless multigraph `G` and every vertex-indexed forbidden list
`F : V(G) → Finset ℕ` with `2 * #(F v) < G.degree v` for all `v` admits an `F`-avoiding
orientation. -/
def ForbiddenOutDegreeConjecture : Prop :=
  ∀ {α : Type u} {β : Type v} (G : Graph α β) [G.Loopless] [Fintype E(G)] [Finite V(G)]
    (F : V(G) → Finset ℕ), (∀ v : V(G), 2 * (F v).card < G.degree v) →
    ∃ o : G.Orientation, o.IsAvoiding F

/-- Unfolding characterization of `Graph.ForbiddenOutDegreeConjecture`. -/
theorem forbiddenOutDegreeConjecture_def :
    ForbiddenOutDegreeConjecture.{u, v} ↔
      ∀ {α : Type u} {β : Type v} (G : Graph α β) [G.Loopless] [Fintype E(G)] [Finite V(G)]
        (F : V(G) → Finset ℕ), (∀ v : V(G), 2 * (F v).card < G.degree v) →
        ∃ o : G.Orientation, o.IsAvoiding F :=
  Iff.rfl

/-- Characterization of `Graph.ForbiddenOutDegreeConjecture`. -/
theorem forbiddenOutDegreeConjecture_iff :
    ForbiddenOutDegreeConjecture.{u, v} ↔
      ∀ {α : Type u} {β : Type v} (G : Graph α β) [G.Loopless] [Fintype E(G)] [Finite V(G)]
        (F : V(G) → Finset ℕ), (∀ v : V(G), 2 * (F v).card < G.degree v) →
        ∃ o : G.Orientation, o.IsAvoiding F :=
  Iff.rfl

/-- **No-Consecutive Forbidden Outdegree Hypothesis** (Ma and Lu, 2023 preprint, *A
characterization on orientations of graphs avoiding given lists on out-degrees*): for every finite
loopless multigraph `G` and every `F : V(G) → Finset ℕ` satisfying `2 * #(F v) < G.degree v` whose
holes in `{0, ..., G.degree v}` all have cardinality at most `1`, `G` admits an `F`-avoiding
orientation. -/
def NoConsecutiveForbiddenOrientationHypothesis : Prop :=
  ∀ {α : Type u} {β : Type v} (G : Graph α β) [G.Loopless] [Fintype E(G)] [Finite V(G)]
    (F : V(G) → Finset ℕ),
    (∀ v : V(G), 2 * (F v).card < G.degree v) →
    (∀ v : V(G), ∀ I, IsHole (F v) (G.degree v) I → I.card ≤ 1) →
    ∃ o : G.Orientation, o.IsAvoiding F

/-- Unfolding characterization of `Graph.NoConsecutiveForbiddenOrientationHypothesis`. -/
theorem noConsecutiveForbiddenOrientationHypothesis_def :
    NoConsecutiveForbiddenOrientationHypothesis.{u, v} ↔
      ∀ {α : Type u} {β : Type v} (G : Graph α β) [G.Loopless] [Fintype E(G)] [Finite V(G)]
        (F : V(G) → Finset ℕ),
        (∀ v : V(G), 2 * (F v).card < G.degree v) →
        (∀ v : V(G), ∀ I, IsHole (F v) (G.degree v) I → I.card ≤ 1) →
        ∃ o : G.Orientation, o.IsAvoiding F :=
  Iff.rfl

/-- Characterization of `Graph.NoConsecutiveForbiddenOrientationHypothesis`. -/
theorem noConsecutiveForbiddenOrientationHypothesis_iff :
    NoConsecutiveForbiddenOrientationHypothesis.{u, v} ↔
      ∀ {α : Type u} {β : Type v} (G : Graph α β) [G.Loopless] [Fintype E(G)] [Finite V(G)]
        (F : V(G) → Finset ℕ),
        (∀ v : V(G), 2 * (F v).card < G.degree v) →
        (∀ v : V(G), ∀ I, IsHole (F v) (G.degree v) I → I.card ≤ 1) →
        ∃ o : G.Orientation, o.IsAvoiding F :=
  Iff.rfl

/-- `ForbiddenOutDegreeConjecture` implies `NoConsecutiveForbiddenOrientationHypothesis`. -/
theorem ForbiddenOutDegreeConjecture.noConsecutiveForbiddenOrientationHypothesis
    (h : ForbiddenOutDegreeConjecture.{u, v}) :
    NoConsecutiveForbiddenOrientationHypothesis.{u, v} :=
  fun G _ _ _ F hcard _ ↦ h G F hcard

/-- Sharpness of the strict list-size bound `2 * #(F v) < G.degree v` for unit-hole lists: on the
triangle `K₃`, `F v = {1}` satisfies `2 * #(F v) = G.degree v` and every hole of `F v` in
`{0, 1, 2}` has cardinality `1` (with neither `0` nor `2` in `F v`), yet `K₃` admits no
`F`-avoiding orientation because all allowed outdegrees in `{0, 2}` are even while `|E(K₃)| = 3`
is odd. -/
theorem exists_loopless_forall_isHole_card_le_one_not_isAvoiding :
    ∃ (G : Graph (Fin 3) (Sym2 (Fin 3))) (_ : G.Loopless) (_ : Fintype E(G)) (_ : Finite V(G))
      (F : V(G) → Finset ℕ),
      (∀ v : V(G), 2 * (F v).card ≤ G.degree v.val) ∧
      (∀ v : V(G), ∀ I, IsHole (F v) (G.degree v.val) I → I.card ≤ 1) ∧
      ¬ ∃ o : G.Orientation, o.IsAvoiding F := by
  classical
  let G : Graph (Fin 3) (Sym2 (Fin 3)) := Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3))
  have hdeg : ∀ v : V(G), G.degree v.val = 2 := by
    intro v
    rw [Graph.degree_ofSimpleGraph]
    simp
  let F : V(G) → Finset ℕ := fun _ ↦ {1}
  refine ⟨G, inferInstance, Fintype.ofFinite E(G), inferInstance, F, ?_, ?_, ?_⟩
  · intro v
    rw [hdeg v]
    simp [F]
  · rintro v I ⟨a, b, hab, _, hI, hsub, _, _⟩
    subst hI
    have ha : a = 1 := Finset.mem_singleton.mp (hsub (Finset.left_mem_Icc.mpr hab))
    have hb : b = 1 := Finset.mem_singleton.mp (hsub (Finset.right_mem_Icc.mpr hab))
    subst ha hb
    simp
  · rintro ⟨o, ho⟩
    let _ : Fintype V(G) := Fintype.ofFinite V(G)
    let _ : Fintype E(G) := Fintype.ofFinite E(G)
    have hmod : ∀ v : V(G), o.outdegree v % 2 = 0 := by
      intro v
      have hle : o.outdegree v ≤ 2 := by
        have := o.indegree_add_outdegree_eq_degree v
        have hd := hdeg v
        omega
      have hne1 : o.outdegree v ≠ 1 := by
        have := ho v
        simpa [F] using this
      omega
    have hsum_mod : (∑ v : V(G), o.outdegree v) % 2 = 0 := by
      rw [Finset.sum_nat_mod]
      simp [hmod]
    rw [o.sum_outdegree] at hsum_mod
    have htot : ∑ v : V(G), G.degree v.val = 2 * Fintype.card E(G) := by
      simpa using G.sum_degree_eq_two_mul_card_edgeSet
    have hcardV : Fintype.card V(G) = 3 :=
      (Fintype.card_of_bijective (f := fun i : Fin 3 ↦ (⟨i, by simp [G]⟩ : V(G)))
        ⟨fun _ _ h ↦ Subtype.mk.inj h, fun v ↦ ⟨v.val, Subtype.ext rfl⟩⟩).symm
    simp only [hdeg, Finset.sum_const, Finset.card_univ, hcardV, smul_eq_mul] at htot
    omega

end OpenConjectures

end Graph
