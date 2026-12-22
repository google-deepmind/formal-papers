/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.Partition.Noncrossing
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Logic.Relation

/-!
# Linear Arc Diagrams, $k$-Crossings, and $k$-Nestings of Finite Set Partitions

This module develops the linear arc-diagram representation of finite set partitions
`Finpartition s` over an arbitrary finite subset `s : Finset α` of a linearly ordered type `α`,
together with $k$-crossings, $k$-nestings, $k$-noncrossing partitions, and $k$-nonnesting
partitions following Chen, Deng, Du, Stanley, and Yan (2007).

In the linear representation of a partition $P$ of $s$, each block
$B = \{x_0 < x_1 < \dots < x_m\}$ is encoded by the directed chain of consecutive pairs
$(x_0, x_1), \dots, (x_{m-1}, x_m)$. This yields a canonical bijection between `Finpartition s`
and valid arc sets $A \subseteq s \times s$ (strictly increasing pairs with out-degree and
in-degree at most $1$). Under this representation, a $2$-noncrossing partition coincides with a
classical Kreweras non-crossing partition (`Finpartition.IsNoncrossing`), while $k$-crossings
and $k$-nestings generalize crossings and nestings to arbitrary $k \in \mathbb{N}$.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `Finpartition.IsArc`, `Finpartition.arcs`: linear-representation arcs `(i, j)` of
  `P : Finpartition s` and the finite set of all arcs of `P`.
* `Finpartition.IsArcSet`, `Finpartition.ofArcSet`, `Finpartition.equivArcSet`: valid arc sets
  on `s`, reconstruction of a partition from a valid arc set, and the canonical equivalence
  `Finpartition s ≃ {A : Finset (α × α) // IsArcSet s A}`.
* `Finpartition.HasKCrossing`, `Finpartition.IsKNoncrossing`, `Finpartition.HasKNesting`,
  `Finpartition.IsKNonnesting`: $k$-crossings, $k$-noncrossing partitions, $k$-nestings, and
  $k$-nonnesting partitions, together with decidability instances.
* `Finpartition.rainbowFin6`: the $3$-nested, $2$-noncrossing rainbow partition
  `{{0, 5}, {1, 4}, {2, 3}}` on `Fin 6`.

## Main results

* `Finpartition.IsArc.right_unique`, `Finpartition.IsArc.left_unique`,
  `Finpartition.SameBlock.exists_isArc_le`, `Finpartition.sameBlock_iff_reflTransGen_isArc`:
  out-degree and in-degree uniqueness, next-element arc existence, and directed reachability.
* `Finpartition.isArcSet_arcs`, `Finpartition.isArc_ofArcSet_iff`,
  `Finpartition.arcs_ofArcSet`, `Finpartition.ofArcSet_arcs`, `Finpartition.arcs_eq_empty_iff`:
  bijection properties between `Finpartition s` and valid arc sets.
* `Finpartition.hasKCrossing_succ_iff`, `Finpartition.hasKNesting_succ_iff`,
  `Finpartition.IsKNoncrossing.mono`, `Finpartition.IsKNonnesting.mono`: endpoint
  characterizations and parameter monotonicity.
* `Finpartition.isArc_comap_iff`, `Finpartition.isKNoncrossing_comap_iff`,
  `Finpartition.isKNonnesting_comap_iff`, `Finpartition.isKNoncrossing_comap_orderIso_iff`,
  `Finpartition.isKNonnesting_comap_orderIso_iff`: invariance under strictly monotone pullbacks
  and order isomorphisms.
* `Finpartition.isKNoncrossing_two_iff_isNoncrossing`: equivalence between $2$-noncrossing
  partitions (`IsKNoncrossing 2`) and classical non-crossing partitions (`IsNoncrossing`).
* `Finpartition.isKNonnesting_bot_fin`, `Finpartition.isKNonnesting_top_fin`,
  `Finpartition.exists_isKNoncrossing_two_and_not_isKNonnesting_three`: extremal non-nesting
  results for `⊥` and `⊤` and separation of $2$-noncrossing from $3$-nonnesting.

## References

* W. Y. C. Chen, E. Y. P. Deng, R. R. X. Du, R. P. Stanley, and C. H. Yan,
  *Crossings and nestings of matchings and partitions*, Trans. Amer. Math. Soc. **359** (2007),
  1555–1575, doi:10.1090/s0002-9947-06-04210-3.
* G. Kreweras, *Sur les partitions non croisées d'un cycle*, Discrete Math. **1** (1972),
  333–350, doi:10.1016/0012-365x(72)90041-6.
* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge Studies in Advanced
  Mathematics 49, Cambridge University Press, 2012, ISBN 978-1-107-60262-5.
* Sherry H. F. Yan, *Ascent sequences and 3-nonnesting set partitions*, arXiv:1208.1915 (2012)
  (source licensed under CC BY 3.0).
-/

public section

open scoped Finset

namespace Finpartition

section LinearArcs

variable {α : Type*} [LinearOrder α] {s : Finset α}

/-- An ordered pair `(i, j)` is an *arc* of the linear representation of a finite partition `P`
of `s` if `i < j`, `i` and `j` lie in the same block of `P`, and no element `z ∈ s` strictly
between `i` and `j` lies in the same block of `P` as `i`. -/
def IsArc (P : Finpartition s) (i j : α) : Prop :=
  i < j ∧ P.SameBlock i j ∧ ∀ z ∈ s, i < z → z < j → ¬ P.SameBlock i z

/-- Definitional characterization of `Finpartition.IsArc`. -/
theorem isArc_def (P : Finpartition s) (i j : α) :
    P.IsArc i j = (i < j ∧ P.SameBlock i j ∧ ∀ z ∈ s, i < z → z < j → ¬ P.SameBlock i z) := by
  rfl

/-- Characterization of `Finpartition.IsArc`. -/
@[simp, grind =]
theorem isArc_iff (P : Finpartition s) (i j : α) :
    P.IsArc i j ↔ i < j ∧ P.SameBlock i j ∧ ∀ z ∈ s, i < z → z < j → ¬ P.SameBlock i z := by
  rfl

/-- Decidability of `Finpartition.IsArc` over a finite linearly ordered set. -/
instance instDecidableIsArc (P : Finpartition s) (i j : α) : Decidable (P.IsArc i j) :=
  decidable_of_iff _ (P.isArc_iff i j).symm

/-- Every arc `(i, j)` of `P` satisfies `i < j`. -/
theorem IsArc.lt {P : Finpartition s} {i j : α} (h : P.IsArc i j) : i < j := h.1

/-- Every arc `(i, j)` of `P` has distinct endpoints `i ≠ j`. -/
theorem IsArc.ne {P : Finpartition s} {i j : α} (h : P.IsArc i j) : i ≠ j := h.lt.ne

/-- Endpoints of an arc `(i, j)` of `P` lie in the same block of `P`. -/
theorem IsArc.sameBlock {P : Finpartition s} {i j : α} (h : P.IsArc i j) : P.SameBlock i j :=
  h.2.1

/-- The left endpoint `i` of an arc `(i, j)` of `P : Finpartition s` belongs to `s`. -/
theorem IsArc.fst_mem {P : Finpartition s} {i j : α} (h : P.IsArc i j) : i ∈ s :=
  h.sameBlock.fst_mem

/-- The right endpoint `j` of an arc `(i, j)` of `P : Finpartition s` belongs to `s`. -/
theorem IsArc.snd_mem {P : Finpartition s} {i j : α} (h : P.IsArc i j) : j ∈ s :=
  h.sameBlock.snd_mem

/-- No element `z ∈ s` strictly between `i` and `j` lies in the same block as `i` when
`P.IsArc i j`. -/
theorem IsArc.not_sameBlock_between {P : Finpartition s} {i j z : α} (h : P.IsArc i j)
    (hz : z ∈ s) (hiz : i < z) (hzj : z < j) : ¬ P.SameBlock i z :=
  h.2.2 z hz hiz hzj

/-- If `P.IsArc i j` and `z` lies in the same block as `i` with `i < z`, then `j ≤ z`. -/
theorem IsArc.le_of_sameBlock_of_lt {P : Finpartition s} {i j z : α} (h : P.IsArc i j)
    (hiz : P.SameBlock i z) (hlt : i < z) : j ≤ z := by
  by_contra! hzj
  exact h.not_sameBlock_between hiz.snd_mem hlt hzj hiz

/-- If `P.IsArc i j` and `z` lies in the same block as `j` with `z < j`, then `z ≤ i`. -/
theorem IsArc.le_of_sameBlock_of_lt_right {P : Finpartition s} {i j z : α} (h : P.IsArc i j)
    (hzj : P.SameBlock z j) (hlt : z < j) : z ≤ i := by
  by_contra! hiz
  exact h.not_sameBlock_between hzj.fst_mem hiz hlt (h.sameBlock.trans hzj.symm)

/-- Right-uniqueness of linear-representation arcs: each left endpoint `i` has at most one
outgoing arc `(i, j)` in `P`. -/
theorem IsArc.right_unique {P : Finpartition s} {i j₁ j₂ : α}
    (h₁ : P.IsArc i j₁) (h₂ : P.IsArc i j₂) : j₁ = j₂ :=
  le_antisymm (h₁.le_of_sameBlock_of_lt h₂.sameBlock h₂.lt)
    (h₂.le_of_sameBlock_of_lt h₁.sameBlock h₁.lt)

/-- Left-uniqueness of linear-representation arcs: each right endpoint `j` has at most one
incoming arc `(i, j)` in `P`. -/
theorem IsArc.left_unique {P : Finpartition s} {i₁ i₂ j : α}
    (h₁ : P.IsArc i₁ j) (h₂ : P.IsArc i₂ j) : i₁ = i₂ :=
  le_antisymm (h₂.le_of_sameBlock_of_lt_right h₁.sameBlock h₁.lt)
    (h₁.le_of_sameBlock_of_lt_right h₂.sameBlock h₂.lt)

/-- Whenever `a < b` lie in the same block of `P`, there is an outgoing arc `(a, c)` of `P` with
`c ≤ b`. -/
theorem SameBlock.exists_isArc_le {P : Finpartition s} {a b : α}
    (hab : P.SameBlock a b) (hlt : a < b) : ∃ c, P.IsArc a c ∧ c ≤ b := by
  let T : Finset α := {z ∈ P.part a | a < z}
  have hbT : b ∈ T := Finset.mem_filter.mpr ⟨(P.sameBlock_iff_mem_part b a).mp hab.symm, hlt⟩
  let c : α := T.min' ⟨b, hbT⟩
  rcases Finset.mem_filter.mp (T.min'_mem ⟨b, hbT⟩) with ⟨hc_part, hac_lt⟩
  have hac_same : P.SameBlock a c := ((P.sameBlock_iff_mem_part c a).mpr hc_part).symm
  refine ⟨c, ⟨hac_lt, hac_same, fun z _ haz hzc hsame ↦ ?_⟩, T.min'_le b hbT⟩
  have hzT : z ∈ T := Finset.mem_filter.mpr ⟨(P.sameBlock_iff_mem_part z a).mp hsame.symm, haz⟩
  exact not_le_of_gt hzc (T.min'_le z hzT)

/-- Directed arc reachability `Relation.ReflTransGen P.IsArc a b` implies `a ≤ b`. -/
theorem le_of_reflTransGen_isArc {P : Finpartition s} {a b : α}
    (h : Relation.ReflTransGen P.IsArc a b) : a ≤ b := by
  induction h with
  | refl => exact le_rfl
  | tail _ hcb ih => exact ih.trans hcb.lt.le

private lemma reflTransGen_isArc_of_sameBlock_aux {P : Finpartition s} :
    ∀ n : ℕ, ∀ {a b : α}, #{z ∈ s | a < z ∧ z ≤ b} = n → a ≤ b →
      P.SameBlock a b → Relation.ReflTransGen P.IsArc a b := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b hcard hab hsame
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact .refl
    · obtain ⟨c, hac, hcb⟩ := hsame.exists_isArc_le hlt
      have hlt_card : #{z ∈ s | c < z ∧ z ≤ b} < n := by
        rw [← hcard]
        refine Finset.card_lt_card ⟨fun z hz ↦ ?_, fun hsub ↦ ?_⟩
        · rcases Finset.mem_filter.mp hz with ⟨hzs, hcz, hzb⟩
          exact Finset.mem_filter.mpr ⟨hzs, hac.lt.trans hcz, hzb⟩
        · have hc_mem : c ∈ {z ∈ s | a < z ∧ z ≤ b} :=
            Finset.mem_filter.mpr ⟨hac.snd_mem, hac.lt, hcb⟩
          exact (lt_irrefl c) ((Finset.mem_filter.mp (hsub hc_mem)).2.1)
      exact .head hac (ih _ hlt_card rfl hcb (hac.sameBlock.symm.trans hsame))

/-- For `a ∈ s` and `a ≤ b`, `a` and `b` lie in the same block of `P` if and only if `b` is
reachable from `a` along a directed chain of arcs of `P`. -/
theorem sameBlock_iff_reflTransGen_isArc {P : Finpartition s} {a b : α}
    (ha : a ∈ s) (hab : a ≤ b) :
    P.SameBlock a b ↔ Relation.ReflTransGen P.IsArc a b := by
  refine ⟨reflTransGen_isArc_of_sameBlock_aux _ rfl hab, fun h ↦ ?_⟩
  clear hab
  induction h with
  | refl => exact P.sameBlock_refl ha
  | tail _ hcb ih => exact ih.trans hcb.sameBlock

/-- The finite set of linear-representation arcs `(i, j) ∈ s ×ˢ s` of a partition `P` of `s`. -/
def arcs (P : Finpartition s) : Finset (α × α) :=
  (s ×ˢ s).filter fun p ↦ P.IsArc p.1 p.2

/-- Definitional unfolding of `Finpartition.arcs`. -/
theorem arcs_def (P : Finpartition s) : P.arcs = (s ×ˢ s).filter fun p ↦ P.IsArc p.1 p.2 := by
  rfl

/-- Membership characterization for `Finpartition.arcs`. -/
@[simp, grind =]
theorem mem_arcs {P : Finpartition s} {p : α × α} : p ∈ P.arcs ↔ P.IsArc p.1 p.2 := by
  rw [arcs_def, Finset.mem_filter, Finset.mem_product]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨h.fst_mem, h.snd_mem⟩, h⟩⟩

/-- The discrete partition `⊥` has no arcs. -/
theorem not_isArc_bot {i j : α} : ¬ (⊥ : Finpartition s).IsArc i j :=
  fun h ↦ not_sameBlock_bot_of_ne h.ne h.sameBlock

/-- The arc set of the discrete partition `⊥` is empty. -/
@[simp]
theorem arcs_bot (s : Finset α) : (⊥ : Finpartition s).arcs = ∅ := by
  ext p
  exact ⟨fun hp ↦ (not_isArc_bot (mem_arcs.mp hp)).elim,
    fun hp ↦ (Finset.notMem_empty p hp).elim⟩

end LinearArcs

section ArcSetBijection

variable {α : Type*} [LinearOrder α]

/-- A finite set `A : Finset (α × α)` is a *valid arc set* (`Finpartition.IsArcSet`) on
`s : Finset α` if every `(i, j) ∈ A` satisfies `i ∈ s`, `j ∈ s`, and `i < j`, and `A` is both
right-unique (out-degree at most `1`) and left-unique (in-degree at most `1`). -/
def IsArcSet (s : Finset α) (A : Finset (α × α)) : Prop :=
  (∀ p ∈ A, p.1 ∈ s ∧ p.2 ∈ s ∧ p.1 < p.2) ∧
    (∀ i j₁ j₂, (i, j₁) ∈ A → (i, j₂) ∈ A → j₁ = j₂) ∧
    (∀ i₁ i₂ j, (i₁, j) ∈ A → (i₂, j) ∈ A → i₁ = i₂)

/-- Definitional characterization of `Finpartition.IsArcSet`. -/
theorem isArcSet_def (s : Finset α) (A : Finset (α × α)) :
    IsArcSet s A =
      ((∀ p ∈ A, p.1 ∈ s ∧ p.2 ∈ s ∧ p.1 < p.2) ∧
        (∀ i j₁ j₂, (i, j₁) ∈ A → (i, j₂) ∈ A → j₁ = j₂) ∧
        (∀ i₁ i₂ j, (i₁, j) ∈ A → (i₂, j) ∈ A → i₁ = i₂)) := by
  rfl

/-- Characterization of `Finpartition.IsArcSet`. -/
@[simp, grind =]
theorem isArcSet_iff (s : Finset α) (A : Finset (α × α)) :
    IsArcSet s A ↔
      (∀ p ∈ A, p.1 ∈ s ∧ p.2 ∈ s ∧ p.1 < p.2) ∧
        (∀ i j₁ j₂, (i, j₁) ∈ A → (i, j₂) ∈ A → j₁ = j₂) ∧
        (∀ i₁ i₂ j, (i₁, j) ∈ A → (i₂, j) ∈ A → i₁ = i₂) := by
  rfl

private lemma isArcSet_iff_bounded (s : Finset α) (A : Finset (α × α)) :
    IsArcSet s A ↔
      (∀ p ∈ A, p.1 ∈ s ∧ p.2 ∈ s ∧ p.1 < p.2) ∧
        (∀ p ∈ A, ∀ q ∈ A, p.1 = q.1 → p.2 = q.2) ∧
        (∀ p ∈ A, ∀ q ∈ A, p.2 = q.2 → p.1 = q.1) := by
  rw [isArcSet_iff]
  refine and_congr_right' (and_congr ?_ ?_)
  · exact ⟨fun h p hp q hq hpq ↦ h p.1 p.2 q.2 hp (hpq ▸ hq),
      fun h i j₁ j₂ h₁ h₂ ↦ h (i, j₁) h₁ (i, j₂) h₂ rfl⟩
  · exact ⟨fun h p hp q hq hpq ↦ h p.1 q.1 p.2 hp (hpq ▸ hq),
      fun h i₁ i₂ j h₁ h₂ ↦ h (i₁, j) h₁ (i₂, j) h₂ rfl⟩

/-- Decidability of `Finpartition.IsArcSet` for arbitrary linearly ordered types `α`. -/
instance instDecidableIsArcSet (s : Finset α) (A : Finset (α × α)) :
    Decidable (IsArcSet s A) :=
  decidable_of_iff
    ((∀ p ∈ A, p.1 ∈ s ∧ p.2 ∈ s ∧ p.1 < p.2) ∧
      (∀ p ∈ A, ∀ q ∈ A, p.1 = q.1 → p.2 = q.2) ∧
      (∀ p ∈ A, ∀ q ∈ A, p.2 = q.2 → p.1 = q.1))
    (by exact (isArcSet_iff_bounded s A).symm)

/-- Left endpoint membership for a valid arc set. -/
theorem IsArcSet.fst_mem {s : Finset α} {A : Finset (α × α)}
    (hA : IsArcSet s A) {i j : α} (h : (i, j) ∈ A) : i ∈ s := (hA.1 (i, j) h).1

/-- Right endpoint membership for a valid arc set. -/
theorem IsArcSet.snd_mem {s : Finset α} {A : Finset (α × α)}
    (hA : IsArcSet s A) {i j : α} (h : (i, j) ∈ A) : j ∈ s := (hA.1 (i, j) h).2.1

/-- Strict increase `i < j` for every pair `(i, j)` in a valid arc set. -/
theorem IsArcSet.lt {s : Finset α} {A : Finset (α × α)}
    (hA : IsArcSet s A) {i j : α} (h : (i, j) ∈ A) : i < j := (hA.1 (i, j) h).2.2

/-- Outgoing-arc uniqueness in a valid arc set. -/
theorem IsArcSet.right_unique {s : Finset α} {A : Finset (α × α)}
    (hA : IsArcSet s A) {i j₁ j₂ : α} (h₁ : (i, j₁) ∈ A) (h₂ : (i, j₂) ∈ A) : j₁ = j₂ :=
  hA.2.1 i j₁ j₂ h₁ h₂

/-- Incoming-arc uniqueness in a valid arc set. -/
theorem IsArcSet.left_unique {s : Finset α} {A : Finset (α × α)}
    (hA : IsArcSet s A) {i₁ i₂ j : α} (h₁ : (i₁, j) ∈ A) (h₂ : (i₂, j) ∈ A) : i₁ = i₂ :=
  hA.2.2 i₁ i₂ j h₁ h₂

/-- The arc set `P.arcs` of a finite partition `P : Finpartition s` is a valid arc set on `s`. -/
theorem isArcSet_arcs {s : Finset α} (P : Finpartition s) : IsArcSet s P.arcs := by
  rw [isArcSet_iff]
  refine ⟨fun p hp ↦ ?_, fun _ _ _ h₁ h₂ ↦ ?_, fun _ _ _ h₁ h₂ ↦ ?_⟩
  · have h := mem_arcs.mp hp
    exact ⟨h.fst_mem, h.snd_mem, h.lt⟩
  · exact (mem_arcs.mp h₁).right_unique (mem_arcs.mp h₂)
  · exact (mem_arcs.mp h₁).left_unique (mem_arcs.mp h₂)

private def ArcRel (A : Finset (α × α)) (u v : α) : Prop := (u, v) ∈ A

private def ArcConn (A : Finset (α × α)) (x y : α) : Prop :=
  Relation.ReflTransGen (ArcRel A) x y ∨ Relation.ReflTransGen (ArcRel A) y x

private lemma le_of_reflTransGen_arcRel {s : Finset α} {A : Finset (α × α)}
    (hA : IsArcSet s A) {x y : α} (h : Relation.ReflTransGen (ArcRel A) x y) : x ≤ y := by
  induction h with
  | refl => exact le_rfl
  | tail _ hbc ih => exact ih.trans (hA.lt hbc).le

private lemma forward_confluence_arcRel {s : Finset α} {A : Finset (α × α)}
    (hA : IsArcSet s A) {x y z : α}
    (hxy : Relation.ReflTransGen (ArcRel A) x y) (hxz : Relation.ReflTransGen (ArcRel A) x z) :
    ArcConn A y z := by
  induction hxy using Relation.ReflTransGen.head_induction_on generalizing z with
  | refl => exact Or.inl hxz
  | head hx₁ h₁y ih =>
    rcases Relation.ReflTransGen.cases_head hxz with rfl | ⟨w, hxw, hwz⟩
    · exact Or.inr (.head hx₁ h₁y)
    · obtain rfl := hA.right_unique hx₁ hxw
      exact ih hwz

private lemma backward_confluence_arcRel {s : Finset α} {A : Finset (α × α)}
    (hA : IsArcSet s A) {x y z : α}
    (hxz : Relation.ReflTransGen (ArcRel A) x z) (hyz : Relation.ReflTransGen (ArcRel A) y z) :
    ArcConn A x y := by
  induction hxz generalizing y with
  | refl => exact Or.inr hyz
  | tail hxz' hz'z ih =>
    cases hyz with
    | refl => exact Or.inl (hxz'.tail hz'z)
    | tail hyz'' hz''z =>
      obtain rfl := hA.left_unique hz'z hz''z
      exact ih hyz''

omit [LinearOrder α] in
private lemma arcConn_refl (A : Finset (α × α)) (x : α) : ArcConn A x x := Or.inl .refl

omit [LinearOrder α] in
private lemma arcConn_symm {A : Finset (α × α)} {x y : α} (h : ArcConn A x y) :
    ArcConn A y x := h.symm

private lemma arcConn_trans {s : Finset α} {A : Finset (α × α)} (hA : IsArcSet s A)
    {x y z : α} (hxy : ArcConn A x y) (hyz : ArcConn A y z) : ArcConn A x z := by
  rcases hxy with hxy | hyx <;> rcases hyz with hyz | hzy
  · exact Or.inl (hxy.trans hyz)
  · exact backward_confluence_arcRel hA hxy hzy
  · exact forward_confluence_arcRel hA hyx hyz
  · exact Or.inr (hzy.trans hyx)

private lemma eqvGen_arcRel_iff {s : Finset α} {A : Finset (α × α)} (hA : IsArcSet s A)
    {x y : α} : Relation.EqvGen (ArcRel A) x y ↔ ArcConn A x y := by
  have toEqv : ∀ {u v : α}, Relation.ReflTransGen (ArcRel A) u v →
      Relation.EqvGen (ArcRel A) u v := by
    intro u v huv
    induction huv with
    | refl => exact .refl _
    | tail _ hbc ih => exact .trans _ _ _ ih (.rel _ _ hbc)
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim toEqv fun hyx ↦ .symm _ _ (toEqv hyx)⟩
  induction h with
  | rel _ _ huv => exact Or.inl (.single huv)
  | refl u => exact arcConn_refl A u
  | symm _ _ _ ih => exact arcConn_symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact arcConn_trans hA ih₁ ih₂

private noncomputable def arcBlock (s : Finset α) (A : Finset (α × α)) (x : α) : Finset α :=
  have := Classical.propDecidable
  s.filter (ArcConn A x)

omit [LinearOrder α] in
private lemma mem_arcBlock {s : Finset α} {A : Finset (α × α)} {x y : α} :
    y ∈ arcBlock s A x ↔ y ∈ s ∧ ArcConn A x y := by
  simp [arcBlock]

private lemma arcBlock_eq_of_arcConn {s : Finset α} {A : Finset (α × α)}
    (hA : IsArcSet s A) {x y : α} (h : ArcConn A x y) :
    arcBlock s A x = arcBlock s A y := by
  ext z
  simp only [mem_arcBlock]
  exact ⟨fun ⟨hz, hxz⟩ ↦ ⟨hz, arcConn_trans hA (arcConn_symm h) hxz⟩,
    fun ⟨hz, hyz⟩ ↦ ⟨hz, arcConn_trans hA h hyz⟩⟩

/-- Reconstructs a finite partition `Finpartition s` from a valid arc set `A` on `s`, partitioning
`s` into the connected components (single directed chains) generated by `A`. -/
noncomputable def ofArcSet {s : Finset α} (A : Finset (α × α))
    (hA : IsArcSet s A) : Finpartition s where
  parts := s.image (arcBlock s A)
  supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr fun B₁ hB₁ B₂ hB₂ hne ↦ by
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hB₁) with ⟨x, -, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hB₂) with ⟨y, -, rfl⟩
    refine Finset.disjoint_left.mpr fun z hzx hzy ↦ hne ?_
    exact arcBlock_eq_of_arcConn hA
      (arcConn_trans hA (mem_arcBlock.mp hzx).2 (arcConn_symm (mem_arcBlock.mp hzy).2))
  sup_parts := le_antisymm
    (Finset.sup_le fun B hB ↦ by
      rcases Finset.mem_image.mp hB with ⟨x, -, rfl⟩
      exact fun y hy ↦ (mem_arcBlock.mp hy).1)
    (fun x hx ↦ Finset.mem_sup.mpr ⟨arcBlock s A x, Finset.mem_image_of_mem _ hx,
      mem_arcBlock.mpr ⟨hx, arcConn_refl A x⟩⟩)
  bot_notMem hbot := by
    rcases Finset.mem_image.mp hbot with ⟨x, hx, hempty⟩
    have hx_mem : x ∈ arcBlock s A x := mem_arcBlock.mpr ⟨hx, arcConn_refl A x⟩
    rw [hempty, Finset.bot_eq_empty] at hx_mem
    exact Finset.notMem_empty x hx_mem

/-- Two elements `x` and `y` lie in the same block of `ofArcSet A hA` if and only if `x, y ∈ s`
and one is reachable from the other along a directed chain in `A` (every component is a single
directed chain). -/
theorem sameBlock_ofArcSet_iff {s : Finset α} {A : Finset (α × α)} (hA : IsArcSet s A)
    {x y : α} :
    (ofArcSet A hA).SameBlock x y ↔
      x ∈ s ∧ y ∈ s ∧
        (Relation.ReflTransGen (fun u v ↦ (u, v) ∈ A) x y ∨
          Relation.ReflTransGen (fun u v ↦ (u, v) ∈ A) y x) := by
  rw [sameBlock_iff]
  change (∃ B ∈ s.image (arcBlock s A), x ∈ B ∧ y ∈ B) ↔ x ∈ s ∧ y ∈ s ∧ ArcConn A x y
  refine ⟨fun ⟨B, hB, hxB, hyB⟩ ↦ ?_, fun ⟨hx, hy, hconn⟩ ↦ ?_⟩
  · rcases Finset.mem_image.mp hB with ⟨w, -, rfl⟩
    rcases mem_arcBlock.mp hxB with ⟨hx, hwx⟩
    rcases mem_arcBlock.mp hyB with ⟨hy, hwy⟩
    exact ⟨hx, hy, arcConn_trans hA (arcConn_symm hwx) hwy⟩
  · exact ⟨arcBlock s A x, Finset.mem_image_of_mem _ hx,
      mem_arcBlock.mpr ⟨hx, arcConn_refl A x⟩, mem_arcBlock.mpr ⟨hy, hconn⟩⟩

/-- Two elements `x` and `y` lie in the same block of `ofArcSet A hA` if and only if `x, y ∈ s`
and `x, y` lie in the equivalence relation generated by `A`. -/
theorem sameBlock_ofArcSet_iff_eqvGen {s : Finset α} {A : Finset (α × α)} (hA : IsArcSet s A)
    {x y : α} :
    (ofArcSet A hA).SameBlock x y ↔
      x ∈ s ∧ y ∈ s ∧ Relation.EqvGen (fun u v ↦ (u, v) ∈ A) x y := by
  rw [sameBlock_ofArcSet_iff hA]
  exact and_congr_right' (and_congr_right' (eqvGen_arcRel_iff hA).symm)

/-- The linear-representation arcs of `ofArcSet A hA` are precisely the pairs in `A`. -/
theorem isArc_ofArcSet_iff {s : Finset α} {A : Finset (α × α)} (hA : IsArcSet s A)
    {i j : α} : (ofArcSet A hA).IsArc i j ↔ (i, j) ∈ A := by
  refine ⟨fun h ↦ ?_, fun hij ↦ ?_⟩
  · rcases (sameBlock_ofArcSet_iff hA).mp h.sameBlock with ⟨-, -, hij_path | hji_path⟩
    · rcases Relation.ReflTransGen.cases_head hij_path with rfl | ⟨k, hik, hkj⟩
      · exact (h.ne rfl).elim
      · rcases eq_or_lt_of_le (le_of_reflTransGen_arcRel hA hkj) with rfl | hkj_lt
        · exact hik
        · have hik_same : (ofArcSet A hA).SameBlock i k :=
            (sameBlock_ofArcSet_iff hA).mpr ⟨hA.fst_mem hik, hA.snd_mem hik, Or.inl (.single hik)⟩
          exact (h.not_sameBlock_between (hA.snd_mem hik) (hA.lt hik) hkj_lt hik_same).elim
    · exact (not_lt_of_ge (le_of_reflTransGen_arcRel hA hji_path) h.lt).elim
  · refine ⟨hA.lt hij, (sameBlock_ofArcSet_iff hA).mpr
      ⟨hA.fst_mem hij, hA.snd_mem hij, Or.inl (.single hij)⟩, fun z _ hiz hzj hsame ↦ ?_⟩
    rcases (sameBlock_ofArcSet_iff hA).mp hsame with ⟨-, -, hiz_path | hzi_path⟩
    · rcases Relation.ReflTransGen.cases_head hiz_path with rfl | ⟨k, hik, hkz⟩
      · exact (lt_irrefl i hiz).elim
      · obtain rfl := hA.right_unique hij hik
        exact not_lt_of_ge (le_of_reflTransGen_arcRel hA hkz) hzj
    · exact not_lt_of_ge (le_of_reflTransGen_arcRel hA hzi_path) hiz

/-- Reconstructing a partition from a valid arc set `A` recovers `A` as its arc set. -/
@[simp]
theorem arcs_ofArcSet {s : Finset α} (A : Finset (α × α)) (hA : IsArcSet s A) :
    (ofArcSet A hA).arcs = A := by
  ext ⟨i, j⟩
  rw [mem_arcs, isArc_ofArcSet_iff hA]

/-- Reconstructing a partition from `P.arcs` recovers `P`. -/
@[simp]
theorem ofArcSet_arcs {s : Finset α} (P : Finpartition s) :
    ofArcSet P.arcs (isArcSet_arcs P) = P := by
  have hrel : (fun u v : α ↦ (u, v) ∈ P.arcs) = P.IsArc := by ext u v; exact mem_arcs
  refine le_antisymm (le_iff_sameBlock.mpr fun i hi j hj h ↦ ?_)
    (le_iff_sameBlock.mpr fun i hi j hj h ↦ ?_)
  · rw [sameBlock_ofArcSet_iff (isArcSet_arcs P), hrel] at h
    rcases h.2.2 with hij | hji
    · exact (sameBlock_iff_reflTransGen_isArc hi (le_of_reflTransGen_isArc hij)).mpr hij
    · exact ((sameBlock_iff_reflTransGen_isArc hj (le_of_reflTransGen_isArc hji)).mpr hji).symm
  · rw [sameBlock_ofArcSet_iff (isArcSet_arcs P), hrel]
    rcases le_total i j with hij | hji
    · exact ⟨hi, hj, Or.inl ((sameBlock_iff_reflTransGen_isArc hi hij).mp h)⟩
    · exact ⟨hi, hj, Or.inr ((sameBlock_iff_reflTransGen_isArc hj hji).mp h.symm)⟩

/-- Canonical bijection between finite partitions of `s` and valid arc sets on `s`. -/
noncomputable def equivArcSet (s : Finset α) :
    Finpartition s ≃ {A : Finset (α × α) // IsArcSet s A} where
  toFun P := ⟨P.arcs, isArcSet_arcs P⟩
  invFun A := ofArcSet A.val A.property
  left_inv := ofArcSet_arcs
  right_inv A := Subtype.ext (arcs_ofArcSet A.val A.property)

/-- The underlying arc set of `Finpartition.equivArcSet s P` is `P.arcs`. -/
@[simp]
theorem equivArcSet_apply (s : Finset α) (P : Finpartition s) :
    (equivArcSet s P).val = P.arcs := by
  rfl

/-- Unfolding of `(equivArcSet s).symm`. -/
theorem equivArcSet_symm_apply (s : Finset α)
    (A : {A : Finset (α × α) // IsArcSet s A}) :
    (equivArcSet s).symm A = ofArcSet A.val A.property := by
  rfl

/-- The arc set of `(Finpartition.equivArcSet s).symm A` recovers `A.1`. -/
@[simp]
theorem arcs_equivArcSet_symm (s : Finset α)
    (A : {A : Finset (α × α) // IsArcSet s A}) :
    ((equivArcSet s).symm A).arcs = A.val := by
  rw [equivArcSet_symm_apply, arcs_ofArcSet]

/-- A partition `P : Finpartition s` has empty arc set if and only if `P = ⊥`. -/
theorem arcs_eq_empty_iff {s : Finset α} {P : Finpartition s} :
    P.arcs = ∅ ↔ P = ⊥ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ arcs_bot s⟩
  have hbot : (equivArcSet s P).val = (equivArcSet s ⊥).val := by
    rw [equivArcSet_apply, equivArcSet_apply, h, arcs_bot]
  exact (equivArcSet s).injective (Subtype.ext hbot)

end ArcSetBijection

section KCrossingAndKNesting

variable {α : Type*} [LinearOrder α]

private lemma strictMono_fin_two_ite {a b : α} (hab : a < b) :
    StrictMono (fun r : Fin 2 ↦ if r = 0 then a else b) := by
  intro i j hij
  obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  exact hab

private lemma strictAnti_fin_two_ite {a b : α} (hab : b < a) :
    StrictAnti (fun r : Fin 2 ↦ if r = 0 then a else b) := by
  intro i j hij
  obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  exact hab

variable {s : Finset α}

/-- A partition `P` of `s` *has a $k$-crossing* if there exist $k$ arcs
$(f(0), g(0)), \dots, (f(k-1), g(k-1))$ of `P` with $f$ strictly increasing, $g$ strictly
increasing, and $f(r_1) < g(r_2)$ for all $r_1, r_2 \in \{0, \dots, k-1\}$. -/
def HasKCrossing (P : Finpartition s) (k : ℕ) : Prop :=
  ∃ f g : Fin k → α, StrictMono f ∧ StrictMono g ∧
    (∀ r : Fin k, P.IsArc (f r) (g r)) ∧ ∀ r₁ r₂ : Fin k, f r₁ < g r₂

/-- Definitional characterization of `Finpartition.HasKCrossing`. -/
theorem hasKCrossing_def (P : Finpartition s) (k : ℕ) :
    P.HasKCrossing k =
      (∃ f g : Fin k → α, StrictMono f ∧ StrictMono g ∧
        (∀ r : Fin k, P.IsArc (f r) (g r)) ∧ ∀ r₁ r₂ : Fin k, f r₁ < g r₂) := by
  rfl

/-- Characterization of `Finpartition.HasKCrossing`. -/
@[simp, grind =]
theorem hasKCrossing_iff (P : Finpartition s) (k : ℕ) :
    P.HasKCrossing k ↔
      ∃ f g : Fin k → α, StrictMono f ∧ StrictMono g ∧
        (∀ r : Fin k, P.IsArc (f r) (g r)) ∧ ∀ r₁ r₂ : Fin k, f r₁ < g r₂ := by
  rfl

/-- Every partition vacuously has a $0$-crossing. -/
theorem hasKCrossing_zero (P : Finpartition s) : P.HasKCrossing 0 := by
  rw [hasKCrossing_iff]
  exact ⟨Fin.elim0, Fin.elim0, fun r ↦ r.elim0, fun r ↦ r.elim0, fun r ↦ r.elim0, fun r ↦ r.elim0⟩

/-- Endpoint characterization of $(k + 1)$-crossings: `f(0) < ... < f(k) < g(0) < ... < g(k)`. -/
theorem hasKCrossing_succ_iff (P : Finpartition s) (k : ℕ) :
    P.HasKCrossing (k + 1) ↔
      ∃ f g : Fin (k + 1) → α, StrictMono f ∧ StrictMono g ∧
        (∀ r : Fin (k + 1), P.IsArc (f r) (g r)) ∧ f (Fin.last k) < g 0 := by
  rw [hasKCrossing_iff]
  refine ⟨fun ⟨f, g, hf, hg, harc, hlt⟩ ↦ ⟨f, g, hf, hg, harc, hlt (Fin.last k) 0⟩,
    fun ⟨f, g, hf, hg, harc, hlt⟩ ↦ ⟨f, g, hf, hg, harc, fun r₁ r₂ ↦ ?_⟩⟩
  exact (hf.monotone (Fin.le_last r₁)).trans_lt (hlt.trans_le (hg.monotone (Fin.zero_le r₂)))

/-- Explicit four-point characterization of $2$-crossings (`i₁ < i₂ < j₁ < j₂`). -/
theorem hasKCrossing_two_iff (P : Finpartition s) :
    P.HasKCrossing 2 ↔
      ∃ i₁ i₂ j₁ j₂ : α,
        i₁ < i₂ ∧ i₂ < j₁ ∧ j₁ < j₂ ∧ P.IsArc i₁ j₁ ∧ P.IsArc i₂ j₂ := by
  rw [hasKCrossing_iff]
  refine ⟨fun ⟨f, g, hf, hg, harc, hlt⟩ ↦
      ⟨f 0, f 1, g 0, g 1, hf Fin.zero_lt_one, hlt 1 0, hg Fin.zero_lt_one, harc 0, harc 1⟩,
    fun ⟨i₁, i₂, j₁, j₂, hi, hij, hj, h₁, h₂⟩ ↦ ?_⟩
  refine ⟨fun r ↦ if r = 0 then i₁ else i₂, fun r ↦ if r = 0 then j₁ else j₂,
    strictMono_fin_two_ite hi, strictMono_fin_two_ite hj, ?_, ?_⟩
  · intro r
    fin_cases r <;> assumption
  · intro r₁ r₂
    fin_cases r₁ <;> fin_cases r₂
    · exact hi.trans hij
    · exact hi.trans (hij.trans hj)
    · exact hij
    · exact hij.trans hj

/-- A partition `P` of `s` is *$k$-noncrossing* if it has no $k$-crossing. -/
def IsKNoncrossing (P : Finpartition s) (k : ℕ) : Prop := ¬ P.HasKCrossing k

/-- Definitional characterization of `Finpartition.IsKNoncrossing`. -/
theorem isKNoncrossing_def (P : Finpartition s) (k : ℕ) :
    P.IsKNoncrossing k = ¬ P.HasKCrossing k := by
  rfl

/-- Characterization of `Finpartition.IsKNoncrossing`. -/
@[simp, grind =]
theorem isKNoncrossing_iff (P : Finpartition s) (k : ℕ) :
    P.IsKNoncrossing k ↔ ¬ P.HasKCrossing k := by
  rfl

/-- A partition `P` of `s` *has a $k$-nesting* if there exist $k$ arcs
$(f(0), g(0)), \dots, (f(k-1), g(k-1))$ of `P` with $f$ strictly increasing and $g$ strictly
decreasing. -/
def HasKNesting (P : Finpartition s) (k : ℕ) : Prop :=
  ∃ f g : Fin k → α, StrictMono f ∧ StrictAnti g ∧ ∀ r : Fin k, P.IsArc (f r) (g r)

/-- Definitional characterization of `Finpartition.HasKNesting`. -/
theorem hasKNesting_def (P : Finpartition s) (k : ℕ) :
    P.HasKNesting k =
      (∃ f g : Fin k → α, StrictMono f ∧ StrictAnti g ∧ ∀ r : Fin k, P.IsArc (f r) (g r)) := by
  rfl

/-- Characterization of `Finpartition.HasKNesting`. -/
@[simp, grind =]
theorem hasKNesting_iff (P : Finpartition s) (k : ℕ) :
    P.HasKNesting k ↔
      ∃ f g : Fin k → α, StrictMono f ∧ StrictAnti g ∧ ∀ r : Fin k, P.IsArc (f r) (g r) := by
  rfl

/-- Every partition vacuously has a $0$-nesting. -/
theorem hasKNesting_zero (P : Finpartition s) : P.HasKNesting 0 := by
  rw [hasKNesting_iff]
  exact ⟨Fin.elim0, Fin.elim0, fun r ↦ r.elim0, fun r ↦ r.elim0, fun r ↦ r.elim0⟩

/-- Explicit total-order characterization of $(k + 1)$-nestings:
`f(0) < ... < f(k) < g(k) < ... < g(0)`. -/
theorem hasKNesting_succ_iff (P : Finpartition s) (k : ℕ) :
    P.HasKNesting (k + 1) ↔
      ∃ f g : Fin (k + 1) → α, StrictMono f ∧ StrictAnti g ∧
        (∀ r : Fin (k + 1), P.IsArc (f r) (g r)) ∧
        (∀ r₁ r₂ : Fin (k + 1), f r₁ < g r₂) ∧ f (Fin.last k) < g (Fin.last k) := by
  rw [hasKNesting_iff]
  refine ⟨fun ⟨f, g, hf, hg, harc⟩ ↦ ⟨f, g, hf, hg, harc, fun r₁ r₂ ↦ ?_,
      (harc (Fin.last k)).lt⟩,
    fun ⟨f, g, hf, hg, harc, _, _⟩ ↦ ⟨f, g, hf, hg, harc⟩⟩
  exact (hf.monotone (Fin.le_last r₁)).trans_lt
    ((harc (Fin.last k)).lt.trans_le (hg.antitone (Fin.le_last r₂)))

/-- Explicit four-point characterization of $2$-nestings (`i₁ < i₂ < j₂ < j₁`). -/
theorem hasKNesting_two_iff (P : Finpartition s) :
    P.HasKNesting 2 ↔
      ∃ i₁ i₂ j₁ j₂ : α,
        i₁ < i₂ ∧ i₂ < j₂ ∧ j₂ < j₁ ∧ P.IsArc i₁ j₁ ∧ P.IsArc i₂ j₂ := by
  rw [hasKNesting_iff]
  refine ⟨fun ⟨f, g, hf, hg, harc⟩ ↦
      ⟨f 0, f 1, g 0, g 1, hf Fin.zero_lt_one, (harc 1).lt, hg Fin.zero_lt_one, harc 0, harc 1⟩,
    fun ⟨i₁, i₂, j₁, j₂, hi, hij, hj, h₁, h₂⟩ ↦ ?_⟩
  refine ⟨fun r ↦ if r = 0 then i₁ else i₂, fun r ↦ if r = 0 then j₁ else j₂,
    strictMono_fin_two_ite hi, strictAnti_fin_two_ite hj, fun r ↦ ?_⟩
  fin_cases r <;> assumption

/-- A partition `P` of `s` is *$k$-nonnesting* if it has no $k$-nesting. -/
def IsKNonnesting (P : Finpartition s) (k : ℕ) : Prop := ¬ P.HasKNesting k

/-- Definitional characterization of `Finpartition.IsKNonnesting`. -/
theorem isKNonnesting_def (P : Finpartition s) (k : ℕ) :
    P.IsKNonnesting k = ¬ P.HasKNesting k := by
  rfl

/-- Characterization of `Finpartition.IsKNonnesting`. -/
@[simp, grind =]
theorem isKNonnesting_iff (P : Finpartition s) (k : ℕ) :
    P.IsKNonnesting k ↔ ¬ P.HasKNesting k := by
  rfl

private lemma hasKCrossing_iff_piFinset (P : Finpartition s) (k : ℕ) :
    P.HasKCrossing k ↔
      ∃ f ∈ Fintype.piFinset fun _ : Fin k ↦ s,
      ∃ g ∈ Fintype.piFinset fun _ : Fin k ↦ s,
        (∀ a b : Fin k, a < b → f a < f b) ∧
        (∀ a b : Fin k, a < b → g a < g b) ∧
        (∀ r : Fin k, P.IsArc (f r) (g r)) ∧
        ∀ r₁ r₂ : Fin k, f r₁ < g r₂ := by
  rw [hasKCrossing_iff]
  exact ⟨fun ⟨f, g, hf, hg, harc, hlt⟩ ↦
      ⟨f, Fintype.mem_piFinset.mpr fun r ↦ (harc r).fst_mem,
        g, Fintype.mem_piFinset.mpr fun r ↦ (harc r).snd_mem, hf, hg, harc, hlt⟩,
    fun ⟨f, _, g, _, hf, hg, harc, hlt⟩ ↦ ⟨f, g, hf, hg, harc, hlt⟩⟩

private lemma hasKNesting_iff_piFinset (P : Finpartition s) (k : ℕ) :
    P.HasKNesting k ↔
      ∃ f ∈ Fintype.piFinset fun _ : Fin k ↦ s,
      ∃ g ∈ Fintype.piFinset fun _ : Fin k ↦ s,
        (∀ a b : Fin k, a < b → f a < f b) ∧
        (∀ a b : Fin k, a < b → g b < g a) ∧
        ∀ r : Fin k, P.IsArc (f r) (g r) := by
  rw [hasKNesting_iff]
  exact ⟨fun ⟨f, g, hf, hg, harc⟩ ↦
      ⟨f, Fintype.mem_piFinset.mpr fun r ↦ (harc r).fst_mem,
        g, Fintype.mem_piFinset.mpr fun r ↦ (harc r).snd_mem, hf, hg, harc⟩,
    fun ⟨f, _, g, _, hf, hg, harc⟩ ↦ ⟨f, g, hf, hg, harc⟩⟩

/-- Decidability of `Finpartition.HasKCrossing` for any linearly ordered type `α`. -/
instance instDecidableHasKCrossing (P : Finpartition s) (k : ℕ) :
    Decidable (P.HasKCrossing k) :=
  decidable_of_iff
    (∃ f ∈ Fintype.piFinset fun _ : Fin k ↦ s,
      ∃ g ∈ Fintype.piFinset fun _ : Fin k ↦ s,
        (∀ a b : Fin k, a < b → f a < f b) ∧
        (∀ a b : Fin k, a < b → g a < g b) ∧
        (∀ r : Fin k, P.IsArc (f r) (g r)) ∧
        ∀ r₁ r₂ : Fin k, f r₁ < g r₂)
    (by exact (hasKCrossing_iff_piFinset P k).symm)

/-- Decidability of `Finpartition.IsKNoncrossing` for any linearly ordered type `α`. -/
instance instDecidableIsKNoncrossing (P : Finpartition s) (k : ℕ) :
    Decidable (P.IsKNoncrossing k) :=
  decidable_of_iff (¬ P.HasKCrossing k) (P.isKNoncrossing_iff k).symm

/-- Decidability of `Finpartition.HasKNesting` for any linearly ordered type `α`. -/
instance instDecidableHasKNesting (P : Finpartition s) (k : ℕ) :
    Decidable (P.HasKNesting k) :=
  decidable_of_iff
    (∃ f ∈ Fintype.piFinset fun _ : Fin k ↦ s,
      ∃ g ∈ Fintype.piFinset fun _ : Fin k ↦ s,
        (∀ a b : Fin k, a < b → f a < f b) ∧
        (∀ a b : Fin k, a < b → g b < g a) ∧
        ∀ r : Fin k, P.IsArc (f r) (g r))
    (by exact (hasKNesting_iff_piFinset P k).symm)

/-- Decidability of `Finpartition.IsKNonnesting` for any linearly ordered type `α`. -/
instance instDecidableIsKNonnesting (P : Finpartition s) (k : ℕ) :
    Decidable (P.IsKNonnesting k) :=
  decidable_of_iff (¬ P.HasKNesting k) (P.isKNonnesting_iff k).symm

/-- Antitonicity of `HasKCrossing` in `k`: a $k_2$-crossing restricts to a $k_1$-crossing for
`k₁ ≤ k₂`. -/
theorem HasKCrossing.anti {P : Finpartition s} {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) (h : P.HasKCrossing k₂) : P.HasKCrossing k₁ := by
  rcases (P.hasKCrossing_iff k₂).mp h with ⟨f, g, hf, hg, harc, hlt⟩
  exact (P.hasKCrossing_iff k₁).mpr ⟨f ∘ Fin.castLE hk, g ∘ Fin.castLE hk,
    fun _ _ hab ↦ hf (by simpa using hab), fun _ _ hab ↦ hg (by simpa using hab),
    fun r ↦ harc (Fin.castLE hk r), fun r₁ r₂ ↦ hlt (Fin.castLE hk r₁) (Fin.castLE hk r₂)⟩

/-- Monotonicity of `IsKNoncrossing` in `k`: if `k₁ ≤ k₂` and `P` is $k_1$-noncrossing, then `P`
is $k_2$-noncrossing. -/
theorem IsKNoncrossing.mono {P : Finpartition s} {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) (h : P.IsKNoncrossing k₁) : P.IsKNoncrossing k₂ := by
  rw [isKNoncrossing_iff] at h ⊢
  exact fun hc ↦ h (hc.anti hk)

/-- Antitonicity of `HasKNesting` in `k`: a $k_2$-nesting restricts to a $k_1$-nesting for
`k₁ ≤ k₂`. -/
theorem HasKNesting.anti {P : Finpartition s} {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) (h : P.HasKNesting k₂) : P.HasKNesting k₁ := by
  rcases (P.hasKNesting_iff k₂).mp h with ⟨f, g, hf, hg, harc⟩
  exact (P.hasKNesting_iff k₁).mpr ⟨f ∘ Fin.castLE hk, g ∘ Fin.castLE hk,
    fun _ _ hab ↦ hf (by simpa using hab), fun _ _ hab ↦ hg (by simpa using hab),
    fun r ↦ harc (Fin.castLE hk r)⟩

/-- Monotonicity of `IsKNonnesting` in `k`: if `k₁ ≤ k₂` and `P` is $k_1$-nonnesting, then `P` is
$k_2$-nonnesting. -/
theorem IsKNonnesting.mono {P : Finpartition s} {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) (h : P.IsKNonnesting k₁) : P.IsKNonnesting k₂ := by
  rw [isKNonnesting_iff] at h ⊢
  exact fun hn ↦ h (hn.anti hk)

end KCrossingAndKNesting

section OrderInvariance

variable {α β : Type*} [LinearOrder α] [LinearOrder β] {s : Finset α}

private lemma lt_iff_of_strictMonoOn {f : α → β} (hf : StrictMonoOn f s)
    {x y : α} (hx : x ∈ s) (hy : y ∈ s) : f x < f y ↔ x < y := by
  refine ⟨fun hlt ↦ ?_, hf hx hy⟩
  by_contra! hle
  rcases eq_or_lt_of_le hle with rfl | hyx
  · exact lt_irrefl _ hlt
  · exact lt_asymm hlt (hf hy hx hyx)

private lemma sameBlock_comap_iff {f : α → β} (P : Finpartition (s.image f))
    {x y : α} (hx : x ∈ s) :
    (P.comap f).SameBlock x y ↔ y ∈ s ∧ P.SameBlock (f x) (f y) := by
  rw [sameBlock_comm, sameBlock_iff_mem_part, mem_part_comap hx, ← sameBlock_iff_mem_part,
    sameBlock_comm]

/-- Pulling back a partition along a map `f` strictly monotone on `s` preserves and reflects
linear-representation arcs. -/
theorem isArc_comap_iff {f : α → β} (hf : StrictMonoOn f s) (P : Finpartition (s.image f))
    {i j : α} :
    (P.comap f).IsArc i j ↔ i ∈ s ∧ j ∈ s ∧ P.IsArc (f i) (f j) := by
  refine ⟨fun h ↦ ?_, fun ⟨hi, hj, h⟩ ↦ ?_⟩
  · have hi : i ∈ s := h.fst_mem
    have hj : j ∈ s := h.snd_mem
    refine ⟨hi, hj, hf hi hj h.lt, ((sameBlock_comap_iff P hi).mp h.sameBlock).2, ?_⟩
    intro w hw hfiw hwfj hsame
    rcases Finset.mem_image.mp hw with ⟨z, hz, rfl⟩
    exact h.not_sameBlock_between hz ((lt_iff_of_strictMonoOn hf hi hz).mp hfiw)
      ((lt_iff_of_strictMonoOn hf hz hj).mp hwfj) ((sameBlock_comap_iff P hi).mpr ⟨hz, hsame⟩)
  · refine ⟨(lt_iff_of_strictMonoOn hf hi hj).mp h.lt,
      (sameBlock_comap_iff P hi).mpr ⟨hj, h.sameBlock⟩, fun z hz hiz hzj hsame ↦ ?_⟩
    exact h.not_sameBlock_between (Finset.mem_image_of_mem f hz) (hf hi hz hiz) (hf hz hj hzj)
      ((sameBlock_comap_iff P hi).mp hsame).2

omit [LinearOrder α] in
private lemma lift_tuple_image {f : α → β} {k : ℕ} {u' : Fin k → β}
    (hmem : ∀ r, u' r ∈ s.image f) : ∃ u : Fin k → α, (∀ r, u r ∈ s) ∧ ∀ r, f (u r) = u' r := by
  classical
  have hex : ∀ r, ∃ x ∈ s, f x = u' r := fun r ↦ Finset.mem_image.mp (hmem r)
  exact ⟨fun r ↦ (hex r).choose, fun r ↦ (hex r).choose_spec.1, fun r ↦ (hex r).choose_spec.2⟩

/-- Invariance of `HasKCrossing` under pullback along a map `f` strictly monotone on `s`. -/
theorem hasKCrossing_comap_iff {f : α → β} (hf : StrictMonoOn f s)
    (P : Finpartition (s.image f)) (k : ℕ) :
    (P.comap f).HasKCrossing k ↔ P.HasKCrossing k := by
  rw [hasKCrossing_iff, hasKCrossing_iff]
  refine ⟨fun ⟨u, v, hu, hv, harc, hlt⟩ ↦ ?_, fun ⟨u', v', hu', hv', harc', hlt'⟩ ↦ ?_⟩
  · have hus : ∀ r, u r ∈ s := fun r ↦ ((isArc_comap_iff hf P).mp (harc r)).1
    have hvs : ∀ r, v r ∈ s := fun r ↦ ((isArc_comap_iff hf P).mp (harc r)).2.1
    exact ⟨f ∘ u, f ∘ v, fun a b hab ↦ hf (hus a) (hus b) (hu hab),
      fun a b hab ↦ hf (hvs a) (hvs b) (hv hab),
      fun r ↦ ((isArc_comap_iff hf P).mp (harc r)).2.2,
      fun r₁ r₂ ↦ hf (hus r₁) (hvs r₂) (hlt r₁ r₂)⟩
  · obtain ⟨u, hus, hfu⟩ := lift_tuple_image fun r ↦ (harc' r).fst_mem
    obtain ⟨v, hvs, hfv⟩ := lift_tuple_image fun r ↦ (harc' r).snd_mem
    exact ⟨u, v,
      fun a b hab ↦ (lt_iff_of_strictMonoOn hf (hus a) (hus b)).mp
        (by rw [hfu, hfu]; exact hu' hab),
      fun a b hab ↦ (lt_iff_of_strictMonoOn hf (hvs a) (hvs b)).mp
        (by rw [hfv, hfv]; exact hv' hab),
      fun r ↦ (isArc_comap_iff hf P).mpr ⟨hus r, hvs r, by rw [hfu, hfv]; exact harc' r⟩,
      fun r₁ r₂ ↦ (lt_iff_of_strictMonoOn hf (hus r₁) (hvs r₂)).mp
        (by rw [hfu, hfv]; exact hlt' r₁ r₂)⟩

/-- Invariance of `IsKNoncrossing` under pullback along a map `f` strictly monotone on `s`. -/
theorem isKNoncrossing_comap_iff {f : α → β} (hf : StrictMonoOn f s)
    (P : Finpartition (s.image f)) (k : ℕ) :
    (P.comap f).IsKNoncrossing k ↔ P.IsKNoncrossing k := by
  rw [isKNoncrossing_iff, isKNoncrossing_iff]
  exact not_congr (hasKCrossing_comap_iff hf P k)

/-- Invariance of `HasKNesting` under pullback along a map `f` strictly monotone on `s`. -/
theorem hasKNesting_comap_iff {f : α → β} (hf : StrictMonoOn f s)
    (P : Finpartition (s.image f)) (k : ℕ) :
    (P.comap f).HasKNesting k ↔ P.HasKNesting k := by
  rw [hasKNesting_iff, hasKNesting_iff]
  refine ⟨fun ⟨u, v, hu, hv, harc⟩ ↦ ?_, fun ⟨u', v', hu', hv', harc'⟩ ↦ ?_⟩
  · have hus : ∀ r, u r ∈ s := fun r ↦ ((isArc_comap_iff hf P).mp (harc r)).1
    have hvs : ∀ r, v r ∈ s := fun r ↦ ((isArc_comap_iff hf P).mp (harc r)).2.1
    exact ⟨f ∘ u, f ∘ v, fun a b hab ↦ hf (hus a) (hus b) (hu hab),
      fun a b hab ↦ hf (hvs b) (hvs a) (hv hab),
      fun r ↦ ((isArc_comap_iff hf P).mp (harc r)).2.2⟩
  · obtain ⟨u, hus, hfu⟩ := lift_tuple_image fun r ↦ (harc' r).fst_mem
    obtain ⟨v, hvs, hfv⟩ := lift_tuple_image fun r ↦ (harc' r).snd_mem
    exact ⟨u, v,
      fun a b hab ↦ (lt_iff_of_strictMonoOn hf (hus a) (hus b)).mp
        (by rw [hfu, hfu]; exact hu' hab),
      fun a b hab ↦ (lt_iff_of_strictMonoOn hf (hvs b) (hvs a)).mp
        (by rw [hfv, hfv]; exact hv' hab),
      fun r ↦ (isArc_comap_iff hf P).mpr ⟨hus r, hvs r, by rw [hfu, hfv]; exact harc' r⟩⟩

/-- Invariance of `IsKNonnesting` under pullback along a map `f` strictly monotone on `s`. -/
theorem isKNonnesting_comap_iff {f : α → β} (hf : StrictMonoOn f s)
    (P : Finpartition (s.image f)) (k : ℕ) :
    (P.comap f).IsKNonnesting k ↔ P.IsKNonnesting k := by
  rw [isKNonnesting_iff, isKNonnesting_iff]
  exact not_congr (hasKNesting_comap_iff hf P k)

/-- Order-isomorphism invariance of `IsKNoncrossing` along `e : α ≃o β`. -/
theorem isKNoncrossing_comap_orderIso_iff (e : α ≃o β)
    (P : Finpartition (s.image e)) (k : ℕ) :
    (P.comap e).IsKNoncrossing k ↔ P.IsKNoncrossing k :=
  isKNoncrossing_comap_iff (e.strictMono.strictMonoOn s) P k

/-- Order-isomorphism invariance of `IsKNonnesting` along `e : α ≃o β`. -/
theorem isKNonnesting_comap_orderIso_iff (e : α ≃o β)
    (P : Finpartition (s.image e)) (k : ℕ) :
    (P.comap e).IsKNonnesting k ↔ P.IsKNonnesting k :=
  isKNonnesting_comap_iff (e.strictMono.strictMonoOn s) P k

end OrderInvariance

section BridgeAndWitnesses

variable {α : Type*} [LinearOrder α] {s : Finset α}

private lemma exists_isArc_straddle {P : Finpartition s} {a b c : α}
    (hac : P.SameBlock a c) (hab : a < b) (hbc : b < c) (hnot : ¬ P.SameBlock a b) :
    ∃ i j : α, P.IsArc i j ∧ P.SameBlock a i ∧ a ≤ i ∧ i < b ∧ b < j ∧ j ≤ c := by
  let L : Finset α := {x ∈ P.part a | x < b}
  have haL : a ∈ L := Finset.mem_filter.mpr ⟨P.mem_part hac.fst_mem, hab⟩
  let i : α := L.max' ⟨a, haL⟩
  rcases Finset.mem_filter.mp (L.max'_mem ⟨a, haL⟩) with ⟨hi_part, hib⟩
  have hai_same : P.SameBlock a i := ((P.sameBlock_iff_mem_part i a).mpr hi_part).symm
  obtain ⟨j, hij_arc, hjc⟩ := (hai_same.symm.trans hac).exists_isArc_le (hib.trans hbc)
  have haj_same : P.SameBlock a j := hai_same.trans hij_arc.sameBlock
  have hbj : b < j := by
    by_contra! hjb
    rcases eq_or_lt_of_le hjb with rfl | hjb_lt
    · exact hnot haj_same
    · have hjL : j ∈ L :=
        Finset.mem_filter.mpr ⟨(P.sameBlock_iff_mem_part j a).mp haj_same.symm, hjb_lt⟩
      exact not_lt_of_ge (L.le_max' j hjL) hij_arc.lt
  exact ⟨i, j, hij_arc, hai_same, L.le_max' a haL, hib, hbj, hjc⟩

/-- A partition `P : Finpartition s` is $2$-noncrossing in the arc-diagram sense if and only if
`P` is non-crossing in the classical Kreweras sense (`Finpartition.IsNoncrossing`). -/
theorem isKNoncrossing_two_iff_isNoncrossing (P : Finpartition s) :
    P.IsKNoncrossing 2 ↔ P.IsNoncrossing := by
  rw [isKNoncrossing_iff, hasKCrossing_two_iff, isNoncrossing_iff_sameBlock]
  refine ⟨fun h a _ b _ c _ d _ hab hbc hcd hac hbd ↦ ?_,
    fun h ⟨i₁, i₂, j₁, j₂, hi, hij, hj, h₁, h₂⟩ ↦ ?_⟩
  · by_contra hnot_ab
    obtain ⟨i₁, j₁, harc₁, hai₁, -, hi₁b, hbj₁, hj₁c⟩ :=
      exists_isArc_straddle hac hab hbc hnot_ab
    have hnot_bj₁ : ¬ P.SameBlock b j₁ := fun hbj₁_same ↦
      hnot_ab ((hai₁.trans harc₁.sameBlock).trans hbj₁_same.symm)
    obtain ⟨i₂, j₂, harc₂, -, hbi₂, hi₂j₁, hj₁j₂, -⟩ :=
      exists_isArc_straddle hbd hbj₁ (hj₁c.trans_lt hcd) hnot_bj₁
    exact h ⟨i₁, i₂, j₁, j₂, hi₁b.trans_le hbi₂, hi₂j₁, hj₁j₂, harc₁, harc₂⟩
  · exact h₁.not_sameBlock_between h₂.fst_mem hi hij
      (h i₁ h₁.fst_mem i₂ h₂.fst_mem j₁ h₁.snd_mem j₂ h₂.snd_mem
        hi hij hj h₁.sameBlock h₂.sameBlock)

/-- For every `k ≥ 1`, the discrete partition `⊥` is $k$-nonnesting. -/
theorem isKNonnesting_bot_of_pos (s : Finset α) {k : ℕ} (hk : 0 < k) :
    (⊥ : Finpartition s).IsKNonnesting k := by
  have h1 : (⊥ : Finpartition s).IsKNonnesting 1 := by
    rw [isKNonnesting_iff, hasKNesting_iff]
    rintro ⟨f, g, -, -, harc⟩
    exact not_isArc_bot (harc 0)
  exact h1.mono hk

/-- For every `k ≥ 2`, the indiscrete top partition `⊤` is $k$-nonnesting (its arcs form a single
strictly increasing chain, so right endpoints of distinct arcs are strictly increasing). -/
theorem isKNonnesting_top_of_two_le (s : Finset α) {k : ℕ} (hk : 2 ≤ k) :
    (⊤ : Finpartition s).IsKNonnesting k := by
  have h2 : (⊤ : Finpartition s).IsKNonnesting 2 := by
    rw [isKNonnesting_iff, hasKNesting_two_iff]
    rintro ⟨i₁, i₂, j₁, j₂, hi, hij, hj, h₁, h₂⟩
    exact h₁.not_sameBlock_between h₂.fst_mem hi (hij.trans hj)
      (sameBlock_top h₁.fst_mem h₂.fst_mem)
  exact h2.mono hk

/-- On `Fin n`, the discrete partition `⊥` is $2$-nonnesting. -/
theorem isKNonnesting_bot_fin (n : ℕ) :
    (⊥ : Finpartition (Finset.univ : Finset (Fin n))).IsKNonnesting 2 :=
  isKNonnesting_bot_of_pos _ (by omega)

/-- On `Fin n`, the indiscrete partition `⊤` is $2$-nonnesting. -/
theorem isKNonnesting_top_fin (n : ℕ) :
    (⊤ : Finpartition (Finset.univ : Finset (Fin n))).IsKNonnesting 2 :=
  isKNonnesting_top_of_two_le _ (le_refl 2)

/-- The rainbow partition `{{0, 5}, {1, 4}, {2, 3}}` of `Fin 6`, consisting of three mutually
nested arcs `(0, 5)`, `(1, 4)`, and `(2, 3)`. -/
def rainbowFin6 : Finpartition (Finset.univ : Finset (Fin 6)) where
  parts := {{0, 5}, {1, 4}, {2, 3}}
  supIndep := by
    refine Set.PairwiseDisjoint.supIndep fun x hx y hy hxy ↦ ?_
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact (hxy rfl).elim | decide
  sup_parts := by decide
  bot_notMem := by decide

private lemma arcs_rainbowFin6 : rainbowFin6.arcs = {(0, 5), (1, 4), (2, 3)} := by
  decide

/-- The rainbow partition `{{0, 5}, {1, 4}, {2, 3}}` on `Fin 6` has a $3$-nesting and is
therefore not $3$-nonnesting. -/
theorem not_isKNonnesting_three_rainbowFin6 : ¬ rainbowFin6.IsKNonnesting 3 := by
  rw [isKNonnesting_iff, not_not, hasKNesting_iff]
  refine ⟨fun r ↦ ⟨r.val, by omega⟩, fun r ↦ ⟨5 - r.val, by omega⟩, fun _ _ h ↦ h, ?_, by decide⟩
  intro a b hab
  change (5 - b.val : ℕ) < 5 - a.val
  omega

/-- The rainbow partition `{{0, 5}, {1, 4}, {2, 3}}` on `Fin 6` is $2$-noncrossing (hence
non-crossing). -/
theorem isKNoncrossing_two_rainbowFin6 : rainbowFin6.IsKNoncrossing 2 := by
  rw [isKNoncrossing_iff, hasKCrossing_two_iff]
  rintro ⟨i₁, i₂, j₁, j₂, hi, hij, hj, h₁, h₂⟩
  have hm₁ : (i₁, j₁) ∈ ({(0, 5), (1, 4), (2, 3)} : Finset (Fin 6 × Fin 6)) := by
    rwa [← arcs_rainbowFin6, mem_arcs]
  have hm₂ : (i₂, j₂) ∈ ({(0, 5), (1, 4), (2, 3)} : Finset (Fin 6 × Fin 6)) := by
    rwa [← arcs_rainbowFin6, mem_arcs]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm₁ hm₂
  rcases hm₁ with h₁' | h₁' | h₁' <;> rcases hm₂ with h₂' | h₂' | h₂' <;>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₁' <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₂' <;> omega

/-- Concrete separation witness on `Fin 6`: `rainbowFin6` (`{{0, 5}, {1, 4}, {2, 3}}`) is
$2$-noncrossing (`IsNoncrossing`) yet fails to be $3$-nonnesting. -/
theorem exists_isKNoncrossing_two_and_not_isKNonnesting_three :
    ∃ P : Finpartition (Finset.univ : Finset (Fin 6)),
      P.IsKNoncrossing 2 ∧ ¬ P.IsKNonnesting 3 :=
  ⟨rainbowFin6, isKNoncrossing_two_rainbowFin6, not_isKNonnesting_three_rainbowFin6⟩

end BridgeAndWitnesses

end Finpartition
