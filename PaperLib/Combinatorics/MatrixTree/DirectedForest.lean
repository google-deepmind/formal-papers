/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.MatrixTree.Directed
public import PaperLib.Combinatorics.MatrixTree.DirectedLaplacian
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Spanning In-Forests and the Chebotarev–Shamis Directed Matrix-Forest Theorem

Develops spanning converging forests (`IsInForest`), forest roots (`IsInForestRoot`,
`inForestRoots`, `inForestRoot`), rooted and separated in-forest predicates (`IsRootedInForestAt`,
`IsSeparatedInForestAt`), size-graded forest weight enumerators (`inForestWeightSum`,
`rootedInForestWeightSum`, `separatedInForestWeightSum`), forest dimension (`inForestDim`), and
the Chebotarev–Shamis Directed Matrix-Forest Theorem (`det_one_add_smul_outLaplacianMatrix`,
`adjugate_one_add_smul_outLaplacianMatrix`, `inv_one_add_smul_outLaplacianMatrix_apply`) over
arbitrary commutative rings and over `ℝ` under standard Lean axioms, together with the Cayley
spanning in-forest enumerator on complete loopless digraphs (`completeLooplessDigraph`).

## Main declarations

- `DirectedMultigraph.IsInForest`, `DirectedMultigraph.inForestRoots`,
  `DirectedMultigraph.inForestRoot`, `DirectedMultigraph.IsInForest.card_add_card_inForestRoots`,
  `DirectedMultigraph.isInArborescence_iff_isInForest_and_inForestRoots_eq_singleton`
- `DirectedMultigraph.inForestWeightSum`, `DirectedMultigraph.rootedInForestWeightSum`,
  `DirectedMultigraph.separatedInForestWeightSum`, `DirectedMultigraph.sum_rootedInForestWeightSum`,
  `DirectedMultigraph.sum_separatedInForestWeightSum_sub_two`
- `DirectedMultigraph.inForestDim`,
  `DirectedMultigraph.exists_isInArborescence_iff_inForestDim_eq_one`
- `DirectedMultigraph.det_one_add_smul_outLaplacianMatrix`,
  `DirectedMultigraph.adjugate_one_add_smul_outLaplacianMatrix`,
  `DirectedMultigraph.inv_one_add_smul_outLaplacianMatrix_apply`
- `DirectedMultigraph.completeLooplessDigraph`,
  `DirectedMultigraph.inForestWeightSum_completeLooplessDigraph_one`,
  `DirectedMultigraph.inForestWeightSum_completeLooplessDigraph_sub_two`

## References

* Faezeh Khodabandehlou, Christian Maes, Karel Netočný, *On the Poisson equation for
  nonreversible Markov jump processes*, arXiv:2310.19219 (2023) (source licensed under CC BY
  4.0).
-/

public section

open scoped BigOperators Matrix

namespace DirectedMultigraph

/-! ### Spanning In-Forests, Roots, Cardinality, and Single-Root Equivalence -/

section InForest

variable {V E : Type*}

/-- An edge subset `F` of `G` is a spanning converging forest (in-forest) if every vertex has
out-degree at most `1` in `F` and `F` contains no directed cycles. -/
def IsInForest (G : DirectedMultigraph V E) (F : Finset E) : Prop :=
  (∀ v : V, ∀ e₁ ∈ F, ∀ e₂ ∈ F, G.src e₁ = v → G.src e₂ = v → e₁ = e₂) ∧
    ∀ v : V, ¬ Relation.TransGen (fun x y ↦ ∃ e ∈ F, G.src e = x ∧ G.tgt e = y) v v

theorem isInForest_def (G : DirectedMultigraph V E) (F : Finset E) :
    G.IsInForest F ↔
      (∀ v : V, ∀ e₁ ∈ F, ∀ e₂ ∈ F, G.src e₁ = v → G.src e₂ = v → e₁ = e₂) ∧
      ∀ v : V, ¬ Relation.TransGen (fun x y ↦ ∃ e ∈ F, G.src e = x ∧ G.tgt e = y) v v := Iff.rfl

@[simp]
theorem isInForest_empty (G : DirectedMultigraph V E) : G.IsInForest ∅ := by
  refine ⟨fun _ _ h _ _ _ _ ↦ absurd h (Finset.notMem_empty _), fun _ hcyc ↦ ?_⟩
  obtain ⟨_, ⟨_, he, -⟩, -⟩ := Relation.TransGen.head'_iff.mp hcyc
  exact Finset.notMem_empty _ he

/-- A vertex `r` is a root of `F` if no edge of `F` has source `r`. -/
def IsInForestRoot (G : DirectedMultigraph V E) (F : Finset E) (r : V) : Prop :=
  ∀ e ∈ F, G.src e ≠ r

theorem isInForestRoot_def (G : DirectedMultigraph V E) (F : Finset E) (r : V) :
    G.IsInForestRoot F r ↔ ∀ e ∈ F, G.src e ≠ r := Iff.rfl

@[simp]
theorem isInForestRoot_empty (G : DirectedMultigraph V E) (r : V) : G.IsInForestRoot ∅ r :=
  fun _ he ↦ absurd he (Finset.notMem_empty _)

/-- Finset of roots (vertices of out-degree `0` in `F`) of an edge subset `F`. -/
noncomputable def inForestRoots [Fintype V] (G : DirectedMultigraph V E) (F : Finset E) :
    Finset V :=
  @Finset.filter V (G.IsInForestRoot F) (Classical.decPred _) Finset.univ

theorem inForestRoots_def [Fintype V] (G : DirectedMultigraph V E) (F : Finset E) :
    G.inForestRoots F =
      @Finset.filter V (G.IsInForestRoot F) (Classical.decPred _) Finset.univ := by rfl

@[simp, grind =]
theorem mem_inForestRoots [Fintype V] (G : DirectedMultigraph V E) (F : Finset E) (r : V) :
    r ∈ G.inForestRoots F ↔ G.IsInForestRoot F r := by simp [inForestRoots]

@[simp, grind =]
theorem inForestRoots_empty [Fintype V] (G : DirectedMultigraph V E) :
    G.inForestRoots ∅ = Finset.univ := by ext r; simp

@[simp, grind =]
theorem reachesIn_empty_iff (G : DirectedMultigraph V E) (x y : V) :
    G.ReachesIn ∅ x y ↔ x = y := by
  rw [reachesIn_def]
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ Relation.ReflTransGen.refl⟩
  rcases Relation.ReflTransGen.cases_head h with rfl | ⟨_, ⟨_, he, -⟩, -⟩
  · rfl
  · exact absurd he (Finset.notMem_empty _)

private theorem reachesIn_eq_of_isInForestRoot {G : DirectedMultigraph V E} {F : Finset E}
    {r y : V} (hr : G.IsInForestRoot F r) (h : G.ReachesIn F r y) : r = y := by
  rcases Relation.ReflTransGen.cases_head ((G.reachesIn_def F r y).mp h) with
    rfl | ⟨_, ⟨e, he, hs, -⟩, -⟩
  · rfl
  · exact absurd hs (hr e he)

private theorem root_unique_of_outdeg_le_one {G : DirectedMultigraph V E} {F : Finset E}
    (hOut : ∀ v : V, ∀ e₁ ∈ F, ∀ e₂ ∈ F, G.src e₁ = v → G.src e₂ = v → e₁ = e₂)
    {v r₁ r₂ : V} (hr₁ : G.IsInForestRoot F r₁) (h₁ : G.ReachesIn F v r₁)
    (hr₂ : G.IsInForestRoot F r₂) (h₂ : G.ReachesIn F v r₂) : r₁ = r₂ := by
  rw [reachesIn_def] at h₁ h₂
  induction h₁ using Relation.ReflTransGen.head_induction_on with
  | refl => exact reachesIn_eq_of_isInForestRoot hr₁ ((G.reachesIn_def F r₁ r₂).mpr h₂)
  | @head a b hab _ ih =>
    rcases hab with ⟨e₁, he₁, hs₁, ht₁⟩
    rcases Relation.ReflTransGen.cases_head h₂ with rfl | ⟨c, ⟨e₂, he₂, hs₂, ht₂⟩, hcr₂⟩
    · exact absurd hs₁ (hr₂ e₁ he₁)
    · exact ih ((ht₁.symm.trans ((congrArg G.tgt (hOut a e₁ he₁ e₂ he₂ hs₁ hs₂)).trans ht₂)) ▸ hcr₂)

private theorem transGen_preserve_of_outdeg_le_one {G : DirectedMultigraph V E} {F : Finset E}
    (hOut : ∀ v : V, ∀ e₁ ∈ F, ∀ e₂ ∈ F, G.src e₁ = v → G.src e₂ = v → e₁ = e₂) {v w : V}
    (hcyc : Relation.TransGen (fun x y ↦ ∃ e ∈ F, G.src e = x ∧ G.tgt e = y) v v)
    (hreach : G.ReachesIn F v w) :
    Relation.TransGen (fun x y ↦ ∃ e ∈ F, G.src e = x ∧ G.tgt e = y) w w := by
  rw [reachesIn_def] at hreach
  induction hreach with
  | refl => exact hcyc
  | @tail b c _ hbc ih =>
    obtain ⟨z, ⟨e₂, he₂, hs₂, ht₂⟩, hzb⟩ := Relation.TransGen.head'_iff.mp ih
    rcases hbc with ⟨e₁, he₁, hs₁, ht₁⟩
    have hzc : z = c := ht₂ ▸ ht₁ ▸ congrArg G.tgt (hOut b e₁ he₁ e₂ he₂ hs₁ hs₂).symm
    subst hzc; exact Relation.TransGen.tail' hzb ⟨e₁, he₁, hs₁, ht₁⟩

/-- In a spanning in-forest on a finite vertex type, every vertex reaches a unique root. -/
theorem IsInForest.existsUnique_root_reachesIn [Finite V] {G : DirectedMultigraph V E}
    {F : Finset E} (hF : G.IsInForest F) (v : V) :
    ∃! r : V, G.IsInForestRoot F r ∧ G.ReachesIn F v r := by
  classical
  cases nonempty_fintype V
  refine existsUnique_of_exists_of_unique ?_
    (fun r₁ r₂ ⟨hr₁, h₁⟩ ⟨hr₂, h₂⟩ ↦ root_unique_of_outdeg_le_one hF.1 hr₁ h₁ hr₂ h₂)
  let step : V → V → Prop := fun x y ↦ ∃ e ∈ F, G.src e = x ∧ G.tgt e = y
  let next : V → V := fun x ↦
    if hx : ∃ e ∈ F, G.src e = x then G.tgt (Classical.choose hx) else x
  have hstep_next : ∀ x, (∃ e ∈ F, G.src e = x) → step x (next x) := fun x hx ↦
    ⟨_, (Classical.choose_spec hx).1, (Classical.choose_spec hx).2, by simp [next, hx]⟩
  have hreach_iter : ∀ k, G.ReachesIn F v (next^[k] v) := fun k ↦ by
    induction k with
    | zero => exact ReachesIn.refl G F v
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      by_cases hk : ∃ e ∈ F, G.src e = next^[k] v
      · exact ih.trans ((G.reachesIn_def F _ _).mpr
          (Relation.ReflTransGen.single (hstep_next _ hk)))
      · simp [next, hk, ih]
  by_cases hex : ∃ k ≤ Fintype.card V, ¬ ∃ e ∈ F, G.src e = next^[k] v
  · obtain ⟨k, _, hk⟩ := hex
    exact ⟨next^[k] v, fun e he hs ↦ hk ⟨e, he, hs⟩, hreach_iter k⟩
  · push Not at hex
    obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin (Fintype.card V + 1) ↦ next^[i.val] v) (by simp)
    have hcyc_of : ∀ {a b : ℕ}, a < b → b ≤ Fintype.card V → next^[a] v = next^[b] v →
        False := fun {a b} hlt _ hab ↦ by
      have htrans : ∀ m, 0 < m → m ≤ b - a →
          Relation.TransGen step (next^[a] v) (next^[a + m] v) := fun m hmpos hmk ↦ by
        induction m with
        | zero => omega
        | succ m ih =>
          have hs : step (next^[a + m] v) (next^[a + m + 1] v) := by
            rw [Function.iterate_succ_apply']; exact hstep_next _ (hex _ (by omega))
          rcases Nat.eq_zero_or_pos m with rfl | hm'
          · exact Relation.TransGen.single hs
          · exact Relation.TransGen.tail' (ih hm' (by omega)).to_reflTransGen hs
      have hcyc := htrans (b - a) (Nat.sub_pos_of_lt hlt) le_rfl
      rw [Nat.add_sub_cancel' hlt.le, ← hab] at hcyc
      exact hF.2 _ hcyc
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
    · exact (hcyc_of hlt (Nat.le_of_lt_succ j.isLt) heq).elim
    · exact (hcyc_of hlt (Nat.le_of_lt_succ i.isLt) heq.symm).elim

/-- On a finite vertex type, `F` is a spanning in-forest of `G` if and only if every vertex has
out-degree at most `1` in `F` and every vertex reaches a unique root of `F`. -/
theorem isInForest_iff_existsUnique_root_reachesIn [Finite V] (G : DirectedMultigraph V E)
    (F : Finset E) :
    G.IsInForest F ↔
      (∀ v : V, ∀ e₁ ∈ F, ∀ e₂ ∈ F, G.src e₁ = v → G.src e₂ = v → e₁ = e₂) ∧
      ∀ v : V, ∃! r : V, G.IsInForestRoot F r ∧ G.ReachesIn F v r := by
  refine ⟨fun hF ↦ ⟨hF.1, hF.existsUnique_root_reachesIn⟩,
    fun ⟨hOut, hRoot⟩ ↦ ⟨hOut, fun v hcyc ↦ ?_⟩⟩
  obtain ⟨r, ⟨hr, hvr⟩, -⟩ := hRoot v
  obtain ⟨_, ⟨e, he, hsr, -⟩, -⟩ :=
    Relation.TransGen.head'_iff.mp (transGen_preserve_of_outdeg_le_one hOut hcyc hvr)
  exact hr e he hsr

/-- The unique root of `F` reached from `v` in a spanning in-forest `hF : G.IsInForest F`. -/
noncomputable def inForestRoot [Finite V] {G : DirectedMultigraph V E} {F : Finset E}
    (hF : G.IsInForest F) (v : V) : V :=
  (hF.existsUnique_root_reachesIn v).choose

theorem inForestRoot_def [Finite V] {G : DirectedMultigraph V E} {F : Finset E}
    (hF : G.IsInForest F) (v : V) :
    G.inForestRoot hF v = (hF.existsUnique_root_reachesIn v).choose := by rfl

theorem inForestRoot_spec [Finite V] {G : DirectedMultigraph V E} {F : Finset E}
    (hF : G.IsInForest F) (v : V) :
    G.IsInForestRoot F (G.inForestRoot hF v) ∧ G.ReachesIn F v (G.inForestRoot hF v) :=
  (hF.existsUnique_root_reachesIn v).choose_spec.1

@[simp]
theorem isInForestRoot_inForestRoot [Finite V] {G : DirectedMultigraph V E} {F : Finset E}
    (hF : G.IsInForest F) (v : V) : G.IsInForestRoot F (G.inForestRoot hF v) :=
  (inForestRoot_spec hF v).1

@[simp]
theorem reachesIn_inForestRoot [Finite V] {G : DirectedMultigraph V E} {F : Finset E}
    (hF : G.IsInForest F) (v : V) : G.ReachesIn F v (G.inForestRoot hF v) :=
  (inForestRoot_spec hF v).2

theorem inForestRoot_eq_iff [Finite V] {G : DirectedMultigraph V E} {F : Finset E}
    (hF : G.IsInForest F) (v r : V) :
    G.inForestRoot hF v = r ↔ G.IsInForestRoot F r ∧ G.ReachesIn F v r :=
  ⟨fun h ↦ h ▸ inForestRoot_spec hF v,
    fun hr ↦ ((hF.existsUnique_root_reachesIn v).choose_spec.2 r hr).symm⟩

/-- Every spanning in-forest on a finite vertex type satisfies `|F| + |roots(F)| = |V|`. -/
theorem IsInForest.card_add_card_inForestRoots [Fintype V] {G : DirectedMultigraph V E}
    {F : Finset E} (hF : G.IsInForest F) :
    F.card + (G.inForestRoots F).card = Fintype.card V := by
  classical
  have hinj : Set.InjOn G.src F := fun e₁ he₁ e₂ he₂ h ↦ hF.1 (G.src e₂) e₁ he₁ e₂ he₂ h rfl
  have hdisj : Disjoint (F.image G.src) (G.inForestRoots F) := Finset.disjoint_left.mpr
    fun _ hv hr ↦ by
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hv
      exact (mem_inForestRoots G F _).mp hr e he rfl
  have hunion : F.image G.src ∪ G.inForestRoots F = Finset.univ := by
    ext v; simp only [Finset.mem_union, Finset.mem_image, mem_inForestRoots, isInForestRoot_def,
      Finset.mem_univ, iff_true]
    exact em (∃ e ∈ F, G.src e = v) |>.imp id fun h e he hs ↦ h ⟨e, he, hs⟩
  rw [← Finset.card_image_of_injOn hinj, ← Finset.card_union_of_disjoint hdisj, hunion,
    Finset.card_univ]

theorem IsInForest.card_le_card [Fintype V] {G : DirectedMultigraph V E} {F : Finset E}
    (hF : G.IsInForest F) : F.card ≤ Fintype.card V := by
  have h := hF.card_add_card_inForestRoots; omega

theorem IsInForest.inForestRoots_nonempty [Fintype V] [Nonempty V] {G : DirectedMultigraph V E}
    {F : Finset E} (hF : G.IsInForest F) : (G.inForestRoots F).Nonempty :=
  let ⟨v⟩ := ‹Nonempty V›
  ⟨G.inForestRoot hF v, (mem_inForestRoots G F _).mpr (isInForestRoot_inForestRoot hF v)⟩

theorem IsInForest.card_le_card_sub_one [Fintype V] [Nonempty V] {G : DirectedMultigraph V E}
    {F : Finset E} (hF : G.IsInForest F) : F.card ≤ Fintype.card V - 1 := by
  have hcard := hF.card_add_card_inForestRoots
  have hpos : 1 ≤ (G.inForestRoots F).card := Finset.card_pos.mpr hF.inForestRoots_nonempty
  omega

theorem IsInArborescence.isInForest {G : DirectedMultigraph V E} {r : V} {T : Finset E}
    (hT : G.IsInArborescence r T) : G.IsInForest T := by
  have hnc := (G.isInArborescence_iff_no_cycle r T).mp hT
  refine ⟨fun v e₁ he₁ e₂ he₂ hs₁ hs₂ ↦ ?_, hnc.2.2⟩
  obtain ⟨_, -, huniq⟩ := hnc.2.1 v (hs₁ ▸ hnc.1 e₁ he₁)
  exact (huniq e₁ ⟨he₁, hs₁⟩).trans (huniq e₂ ⟨he₂, hs₂⟩).symm

theorem IsInArborescence.eq_of_isInArborescence {G : DirectedMultigraph V E} {r₁ r₂ : V}
    {T : Finset E} (h₁ : G.IsInArborescence r₁ T) (h₂ : G.IsInArborescence r₂ T) :
    r₁ = r₂ :=
  reachesIn_eq_of_isInForestRoot h₁.1 (h₂.2.2 r₁)

/-- On a finite vertex type, `F` is an `r`-rooted in-arborescence if and only if `F` is a
spanning in-forest with `G.inForestRoots F = {r}`. -/
theorem isInArborescence_iff_isInForest_and_inForestRoots_eq_singleton [Fintype V]
    (G : DirectedMultigraph V E) (r : V) (F : Finset E) :
    G.IsInArborescence r F ↔ G.IsInForest F ∧ G.inForestRoots F = {r} := by
  refine ⟨fun hT ↦ ⟨hT.isInForest, ?_⟩, fun ⟨hF, hroots⟩ ↦ ?_⟩
  · ext v; simp only [mem_inForestRoots, isInForestRoot_def, Finset.mem_singleton]
    refine ⟨fun hv ↦ by by_contra hne; obtain ⟨e, ⟨he, hs⟩, -⟩ := hT.2.1 v hne; exact hv e he hs,
      fun h ↦ h ▸ hT.1⟩
  · rw [isInArborescence_iff_card_and_reaches]
    have hcard := hF.card_add_card_inForestRoots
    rw [hroots, Finset.card_singleton] at hcard
    exact ⟨hcard, fun v ↦ Finset.mem_singleton.mp
      (hroots ▸ (mem_inForestRoots G F _).mpr (isInForestRoot_inForestRoot hF v)) ▸
      reachesIn_inForestRoot hF v⟩

/-- On a nonempty finite vertex type, spanning in-forests of size `|V| - 1` are precisely the
spanning in-arborescences of `G`. -/
theorem isInForest_and_card_eq_sub_one_iff [Fintype V] [Nonempty V]
    (G : DirectedMultigraph V E) (F : Finset E) :
    (G.IsInForest F ∧ F.card = Fintype.card V - 1) ↔ ∃ r : V, G.IsInArborescence r F := by
  refine ⟨fun ⟨hF, hc⟩ ↦ ?_,
    fun ⟨r, hT⟩ ↦ ⟨hT.isInForest, by have h := hT.card_eq_card_sub_one; omega⟩⟩
  have hsum := hF.card_add_card_inForestRoots
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp (by omega : (G.inForestRoots F).card = 1)
  exact ⟨r, (G.isInArborescence_iff_isInForest_and_inForestRoots_eq_singleton r F).mpr ⟨hF, hr⟩⟩

end InForest

/-! ### Rooted and Separated In-Forests and Forest Weight Enumerators -/

section ForestWeights

variable {V E R : Type*}

private theorem filter_classical {α : Type*} (p : α → Prop) [DecidablePred p] (s : Finset α) :
    @Finset.filter α p (Classical.decPred p) s = s.filter p := by ext; simp

/-- `F` is a spanning in-forest rooted at `y` on the component of `x` if `F` is an in-forest, `y`
is a root of `F`, and `x` reaches `y` along `F`. -/
def IsRootedInForestAt (G : DirectedMultigraph V E) (F : Finset E) (x y : V) : Prop :=
  G.IsInForest F ∧ G.IsInForestRoot F y ∧ G.ReachesIn F x y

theorem isRootedInForestAt_def (G : DirectedMultigraph V E) (F : Finset E) (x y : V) :
    G.IsRootedInForestAt F x y ↔
      G.IsInForest F ∧ G.IsInForestRoot F y ∧ G.ReachesIn F x y := Iff.rfl

@[simp, grind =]
theorem isRootedInForestAt_self (G : DirectedMultigraph V E) (F : Finset E) (y : V) :
    G.IsRootedInForestAt F y y ↔ G.IsInForest F ∧ G.IsInForestRoot F y := by
  simp [isRootedInForestAt_def, ReachesIn.refl]

/-- `F` is a spanning in-forest separating `x` from root `y` if `F` is an in-forest, `y` is a root
of `F`, and `x` does not reach `y` along `F`. -/
def IsSeparatedInForestAt (G : DirectedMultigraph V E) (F : Finset E) (x y : V) : Prop :=
  G.IsInForest F ∧ G.IsInForestRoot F y ∧ ¬ G.ReachesIn F x y

theorem isSeparatedInForestAt_def (G : DirectedMultigraph V E) (F : Finset E) (x y : V) :
    G.IsSeparatedInForestAt F x y ↔
      G.IsInForest F ∧ G.IsInForestRoot F y ∧ ¬ G.ReachesIn F x y := Iff.rfl

@[simp]
theorem not_isSeparatedInForestAt_self (G : DirectedMultigraph V E) (F : Finset E) (y : V) :
    ¬ G.IsSeparatedInForestAt F y y := by simp [isSeparatedInForestAt_def, ReachesIn.refl]

/-- Sum of edge-weight products over all spanning in-forests of `G` with `m` edges. -/
noncomputable def inForestWeightSum [Fintype E] [CommRing R]
    (G : DirectedMultigraph V E) (w : E → R) (m : ℕ) : R :=
  ∑ F ∈ @Finset.filter _ (fun F : Finset E ↦ G.IsInForest F ∧ F.card = m)
    (Classical.decPred _) Finset.univ, ∏ e ∈ F, w e

theorem inForestWeightSum_def [Fintype E] [CommRing R]
    (G : DirectedMultigraph V E) (w : E → R) (m : ℕ) :
    G.inForestWeightSum w m =
      ∑ F ∈ @Finset.filter _ (fun F : Finset E ↦ G.IsInForest F ∧ F.card = m)
        (Classical.decPred _) Finset.univ, ∏ e ∈ F, w e := by rfl

theorem inForestWeightSum_map [Fintype E] [CommRing R] {S : Type*} [CommRing S]
    (G : DirectedMultigraph V E) (w : E → R) (m : ℕ) (φ : R →+* S) :
    φ (G.inForestWeightSum w m) = G.inForestWeightSum (φ ∘ w) m := by
  simp only [inForestWeightSum, map_sum, map_prod, Function.comp_apply]

/-- Sum of edge-weight products over spanning `m`-edge in-forests `F` with
`G.IsRootedInForestAt F x y`. -/
noncomputable def rootedInForestWeightSum [Fintype E] [CommRing R]
    (G : DirectedMultigraph V E) (w : E → R) (m : ℕ) (x y : V) : R :=
  ∑ F ∈ @Finset.filter _ (fun F : Finset E ↦ G.IsRootedInForestAt F x y ∧ F.card = m)
    (Classical.decPred _) Finset.univ, ∏ e ∈ F, w e

theorem rootedInForestWeightSum_def [Fintype E] [CommRing R]
    (G : DirectedMultigraph V E) (w : E → R) (m : ℕ) (x y : V) :
    G.rootedInForestWeightSum w m x y =
      ∑ F ∈ @Finset.filter _ (fun F : Finset E ↦ G.IsRootedInForestAt F x y ∧ F.card = m)
        (Classical.decPred _) Finset.univ, ∏ e ∈ F, w e := by rfl

theorem rootedInForestWeightSum_map [Fintype E] [CommRing R] {S : Type*} [CommRing S]
    (G : DirectedMultigraph V E) (w : E → R) (m : ℕ) (x y : V) (φ : R →+* S) :
    φ (G.rootedInForestWeightSum w m x y) = G.rootedInForestWeightSum (φ ∘ w) m x y := by
  simp only [rootedInForestWeightSum, map_sum, map_prod, Function.comp_apply]

/-- Sum of edge-weight products over spanning `m`-edge in-forests `F` with
`G.IsSeparatedInForestAt F x y`. -/
noncomputable def separatedInForestWeightSum [Fintype E] [CommRing R]
    (G : DirectedMultigraph V E) (w : E → R) (m : ℕ) (x y : V) : R :=
  ∑ F ∈ @Finset.filter _ (fun F : Finset E ↦ G.IsSeparatedInForestAt F x y ∧ F.card = m)
    (Classical.decPred _) Finset.univ, ∏ e ∈ F, w e

theorem separatedInForestWeightSum_def [Fintype E] [CommRing R]
    (G : DirectedMultigraph V E) (w : E → R) (m : ℕ) (x y : V) :
    G.separatedInForestWeightSum w m x y =
      ∑ F ∈ @Finset.filter _ (fun F : Finset E ↦ G.IsSeparatedInForestAt F x y ∧ F.card = m)
        (Classical.decPred _) Finset.univ, ∏ e ∈ F, w e := by rfl

theorem separatedInForestWeightSum_map [Fintype E] [CommRing R] {S : Type*} [CommRing S]
    (G : DirectedMultigraph V E) (w : E → R) (m : ℕ) (x y : V) (φ : R →+* S) :
    φ (G.separatedInForestWeightSum w m x y) =
      G.separatedInForestWeightSum (φ ∘ w) m x y := by
  simp only [separatedInForestWeightSum, map_sum, map_prod, Function.comp_apply]

@[simp, grind =]
theorem inForestWeightSum_zero [Fintype E] [CommRing R]
    (G : DirectedMultigraph V E) (w : E → R) : G.inForestWeightSum w 0 = 1 := by
  have hfilt : @Finset.filter _ (fun F : Finset E ↦ G.IsInForest F ∧ F.card = 0)
      (Classical.decPred _) Finset.univ = {∅} := by ext F; simp +contextual
  rw [inForestWeightSum_def, hfilt, Finset.sum_singleton, Finset.prod_empty]

theorem rootedInForestWeightSum_zero [Fintype E] [DecidableEq V] [CommRing R]
    (G : DirectedMultigraph V E) (w : E → R) (x y : V) :
    G.rootedInForestWeightSum w 0 x y = if x = y then 1 else 0 := by
  split_ifs with hxy
  · subst hxy
    have hfilt : @Finset.filter _ (fun F : Finset E ↦ G.IsRootedInForestAt F x x ∧ F.card = 0)
        (Classical.decPred _) Finset.univ = {∅} := by ext F; simp +contextual
    rw [rootedInForestWeightSum_def, hfilt, Finset.sum_singleton, Finset.prod_empty]
  · rw [rootedInForestWeightSum_def]
    refine Finset.sum_eq_zero fun F hF ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_eq_zero] at hF
    exact absurd ((G.reachesIn_empty_iff x y).mp (hF.2 ▸ hF.1.2.2)) hxy

@[simp, grind =]
theorem separatedInForestWeightSum_self [Fintype E] [CommRing R]
    (G : DirectedMultigraph V E) (w : E → R) (m : ℕ) (y : V) :
    G.separatedInForestWeightSum w m y y = 0 := by
  rw [separatedInForestWeightSum_def]
  refine Finset.sum_eq_zero fun F hF ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hF
  exact absurd hF.1 (G.not_isSeparatedInForestAt_self F y)

/-- Partition of `m`-edge in-forest weights across the unique root `y` reached from `x`. -/
theorem sum_rootedInForestWeightSum [Fintype V] [Fintype E] [CommRing R]
    (G : DirectedMultigraph V E) (w : E → R) (m : ℕ) (x : V) :
    ∑ y : V, G.rootedInForestWeightSum w m x y = G.inForestWeightSum w m := by
  classical
  simp_rw [rootedInForestWeightSum_def, inForestWeightSum_def, filter_classical]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun F ↦
    if hF : G.IsInForest F then G.inForestRoot hF x else x) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext F; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun ⟨⟨hF, hroot, hreach⟩, hm⟩ ↦ ?_, fun ⟨⟨hF, hm⟩, heq⟩ ↦ ?_⟩
  · exact ⟨⟨hF, hm⟩, by simp [hF, inForestRoot_eq_iff, hroot, hreach]⟩
  · simp only [hF, ↓reduceDIte, inForestRoot_eq_iff] at heq; exact ⟨⟨hF, heq.1, heq.2⟩, hm⟩

theorem rootedInForestWeightSum_sub_one_eq_arborescenceWeightSum [Fintype V] [Nonempty V]
    [Fintype E] [CommRing R] (G : DirectedMultigraph V E) (w : E → R) (x y : V) :
    G.rootedInForestWeightSum w (Fintype.card V - 1) x y = G.arborescenceWeightSum w y := by
  rw [rootedInForestWeightSum_def, arborescenceWeightSum_def]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext F; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun ⟨⟨hF, hy, _⟩, hc⟩ ↦ ?_,
    fun hT ↦ ⟨⟨hT.isInForest, hT.1, hT.2.2 x⟩, by have hc := hT.card_eq_card_sub_one; omega⟩⟩
  obtain ⟨r, hr⟩ := (G.isInForest_and_card_eq_sub_one_iff F).mp ⟨hF, hc⟩
  have hroots := ((G.isInArborescence_iff_isInForest_and_inForestRoots_eq_singleton r F).mp hr).2
  exact Finset.mem_singleton.mp (hroots ▸ (G.mem_inForestRoots F y).mpr hy) ▸ hr

theorem inForestWeightSum_sub_one_eq_sum_arborescenceWeightSum [Fintype V] [Nonempty V]
    [Fintype E] [CommRing R] (G : DirectedMultigraph V E) (w : E → R) :
    G.inForestWeightSum w (Fintype.card V - 1) = ∑ r : V, G.arborescenceWeightSum w r := by
  obtain ⟨x⟩ := ‹Nonempty V›
  rw [← G.sum_rootedInForestWeightSum w (Fintype.card V - 1) x]
  exact Finset.sum_congr rfl fun r _ ↦
    G.rootedInForestWeightSum_sub_one_eq_arborescenceWeightSum w x r

theorem rootedInForestWeightSum_self_sub_eq_separatedInForestWeightSum [Fintype E] [CommRing R]
    (G : DirectedMultigraph V E) (w : E → R) (m : ℕ) (x y : V) :
    G.rootedInForestWeightSum w m y y - G.rootedInForestWeightSum w m x y =
      G.separatedInForestWeightSum w m x y := by
  classical
  simp_rw [rootedInForestWeightSum_def, separatedInForestWeightSum_def, filter_classical]
  let base := Finset.univ.filter (fun F : Finset E ↦ G.IsRootedInForestAt F y y ∧ F.card = m)
  have h1 : Finset.univ.filter (fun F : Finset E ↦ G.IsRootedInForestAt F x y ∧ F.card = m) =
      base.filter (fun F ↦ G.ReachesIn F x y) := by
    ext F; simp only [base, Finset.mem_filter, Finset.mem_univ, true_and, isRootedInForestAt_self,
      isRootedInForestAt_def]; tauto
  have h2 : Finset.univ.filter (fun F : Finset E ↦ G.IsSeparatedInForestAt F x y ∧ F.card = m) =
      base.filter (fun F ↦ ¬ G.ReachesIn F x y) := by
    ext F; simp only [base, Finset.mem_filter, Finset.mem_univ, true_and, isRootedInForestAt_self,
      isSeparatedInForestAt_def]; tauto
  rw [h1, h2, ← Finset.sum_filter_add_sum_filter_not base (fun F ↦ G.ReachesIn F x y),
    add_sub_cancel_left]

/-- Two-tree separated partition: when `2 ≤ |V|`, every `(|V| - 2)`-edge in-forest has a unique
root `y` separated from `x`. -/
theorem sum_separatedInForestWeightSum_sub_two [Fintype V] [Fintype E] [CommRing R]
    (G : DirectedMultigraph V E) (w : E → R) (hV : 2 ≤ Fintype.card V) (x : V) :
    ∑ y : V, G.separatedInForestWeightSum w (Fintype.card V - 2) x y =
      G.inForestWeightSum w (Fintype.card V - 2) := by
  classical
  simp_rw [separatedInForestWeightSum_def, inForestWeightSum_def, filter_classical]
  let s := Finset.univ.filter (fun F : Finset E ↦ G.IsInForest F ∧ F.card = Fintype.card V - 2)
  have hsub : ∀ y : V, (∑ F ∈ Finset.univ.filter
        (fun F : Finset E ↦ G.IsSeparatedInForestAt F x y ∧ F.card = Fintype.card V - 2),
        ∏ e ∈ F, w e) = ∑ F ∈ s, if G.IsSeparatedInForestAt F x y then ∏ e ∈ F, w e else 0 :=
    fun y ↦ by
      rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext F; simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, isSeparatedInForestAt_def]
      tauto
  simp_rw [hsub]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun F hF ↦ ?_
  obtain ⟨hFor, hc⟩ := (Finset.mem_filter.mp hF).2
  rw [← Finset.sum_filter]
  have hfilt : Finset.univ.filter (fun y : V ↦ G.IsSeparatedInForestAt F x y) =
      (G.inForestRoots F).erase (G.inForestRoot hFor x) := by
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, isSeparatedInForestAt_def,
      Finset.mem_erase, mem_inForestRoots]
    exact ⟨fun ⟨_, hy, hnr⟩ ↦ ⟨fun heq ↦ hnr (heq ▸ reachesIn_inForestRoot hFor x), hy⟩,
      fun ⟨hne, hy⟩ ↦ ⟨hFor, hy, fun hr ↦ hne ((inForestRoot_eq_iff hFor x y).mpr ⟨hy, hr⟩).symm⟩⟩
  have hrcard : (G.inForestRoots F).card = 2 := by
    have hsum := hFor.card_add_card_inForestRoots; omega
  have hcard1 : ((G.inForestRoots F).erase (G.inForestRoot hFor x)).card = 1 := by
    rw [Finset.card_erase_of_mem ((G.mem_inForestRoots F _).mpr (isInForestRoot_inForestRoot hFor
      x)), hrcard]
  rw [hfilt, Finset.sum_const, hcard1, one_smul]

end ForestWeights

/-! ### Forest Dimension -/

section ForestDim

variable {V E R : Type*}

/-- Minimum number of roots among all spanning in-forests of `G`. -/
noncomputable def inForestDim [Fintype V] (G : DirectedMultigraph V E) : ℕ :=
  sInf {k : ℕ | ∃ F : Finset E, G.IsInForest F ∧ (G.inForestRoots F).card = k}

theorem inForestDim_def [Fintype V] (G : DirectedMultigraph V E) :
    G.inForestDim =
      sInf {k : ℕ | ∃ F : Finset E, G.IsInForest F ∧ (G.inForestRoots F).card = k} := by rfl

/-- Existence of a spanning in-forest achieving the minimum root count `G.inForestDim` (and
maximum edge count `|V| - G.inForestDim`). -/
theorem exists_isInForest_card_inForestRoots_eq_inForestDim [Fintype V]
    (G : DirectedMultigraph V E) :
    ∃ F : Finset E,
      G.IsInForest F ∧ (G.inForestRoots F).card = G.inForestDim ∧
        F.card = Fintype.card V - G.inForestDim := by
  have hne : {k : ℕ | ∃ F : Finset E, G.IsInForest F ∧ (G.inForestRoots F).card = k}.Nonempty :=
    ⟨_, ∅, G.isInForest_empty, rfl⟩
  obtain ⟨F, hF, hcard⟩ :
      ∃ F : Finset E, G.IsInForest F ∧ (G.inForestRoots F).card = G.inForestDim :=
    Nat.sInf_mem hne
  exact ⟨F, hF, hcard, Nat.eq_sub_of_add_eq (hcard ▸ hF.card_add_card_inForestRoots)⟩

theorem IsInForest.inForestDim_le_card_inForestRoots [Fintype V]
    {G : DirectedMultigraph V E} {F : Finset E} (hF : G.IsInForest F) :
    G.inForestDim ≤ (G.inForestRoots F).card :=
  Nat.sInf_le ⟨F, hF, rfl⟩

theorem IsInForest.card_le_card_sub_inForestDim [Fintype V]
    {G : DirectedMultigraph V E} {F : Finset E} (hF : G.IsInForest F) :
    F.card ≤ Fintype.card V - G.inForestDim := by
  have hsum := hF.card_add_card_inForestRoots
  have hle := hF.inForestDim_le_card_inForestRoots
  omega

theorem inForestDim_le_card [Fintype V] (G : DirectedMultigraph V E) :
    G.inForestDim ≤ Fintype.card V := by
  simpa using G.isInForest_empty.inForestDim_le_card_inForestRoots

theorem one_le_inForestDim [Fintype V] [Nonempty V] (G : DirectedMultigraph V E) :
    1 ≤ G.inForestDim := by
  obtain ⟨F, hF, hcard, -⟩ := G.exists_isInForest_card_inForestRoots_eq_inForestDim
  exact hcard ▸ Finset.card_pos.mpr hF.inForestRoots_nonempty

theorem inForestWeightSum_eq_zero_of_gt [Fintype V] [Fintype E] [CommRing R]
    (G : DirectedMultigraph V E) (w : E → R) {m : ℕ}
    (hm : Fintype.card V - G.inForestDim < m) : G.inForestWeightSum w m = 0 := by
  rw [inForestWeightSum_def]
  refine Finset.sum_eq_zero fun F hF ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hF
  have hle := hF.1.card_le_card_sub_inForestDim; omega

theorem rootedInForestWeightSum_eq_zero_of_gt [Fintype V] [Fintype E] [CommRing R]
    (G : DirectedMultigraph V E) (w : E → R) (x y : V) {m : ℕ}
    (hm : Fintype.card V - G.inForestDim < m) : G.rootedInForestWeightSum w m x y = 0 := by
  rw [rootedInForestWeightSum_def]
  refine Finset.sum_eq_zero fun F hF ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hF
  have hle := hF.1.1.card_le_card_sub_inForestDim; omega

theorem inForestWeightSum_pos_of_pos [Fintype V] [Fintype E] [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (G : DirectedMultigraph V E) {w : E → R} (hw : ∀ e : E, 0 < w e) :
    0 < G.inForestWeightSum w (Fintype.card V - G.inForestDim) := by
  rw [inForestWeightSum_def]
  obtain ⟨F₀, hF₀, -, hc₀⟩ := G.exists_isInForest_card_inForestRoots_eq_inForestDim
  refine Finset.sum_pos' (fun _ _ ↦ Finset.prod_nonneg fun e _ ↦ (hw e).le) ⟨F₀, ?_,
    Finset.prod_pos fun e _ ↦ hw e⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hF₀, hc₀⟩

/-- On a nonempty finite vertex type, `G` admits a spanning in-arborescence if and only if
`G.inForestDim = 1`. -/
theorem exists_isInArborescence_iff_inForestDim_eq_one [Fintype V] [Nonempty V]
    (G : DirectedMultigraph V E) :
    (∃ r : V, ∃ T : Finset E, G.IsInArborescence r T) ↔ G.inForestDim = 1 := by
  refine ⟨fun ⟨r, T, hT⟩ ↦ ?_, fun h1 ↦ ?_⟩
  · have hroots :=
      ((G.isInArborescence_iff_isInForest_and_inForestRoots_eq_singleton r T).mp hT).2
    have hle := hT.isInForest.inForestDim_le_card_inForestRoots
    rw [hroots, Finset.card_singleton] at hle
    have hge := G.one_le_inForestDim; omega
  · obtain ⟨T, hT, hrc, -⟩ := G.exists_isInForest_card_inForestRoots_eq_inForestDim
    obtain ⟨r, hr⟩ := Finset.card_eq_one.mp (h1 ▸ hrc)
    exact ⟨r, T,
      (G.isInArborescence_iff_isInForest_and_inForestRoots_eq_singleton r T).mpr ⟨hT, hr⟩⟩

end ForestDim

/-! ### Chebotarev–Shamis Directed Matrix-Forest Theorem -/

section MatrixForest

variable {V E R : Type*}

private def coneGen (G : DirectedMultigraph V E) (g : V → Option V) :
    DirectedMultigraph (Option V) (E ⊕ V) where
  src := Sum.elim (fun e ↦ some (G.src e)) some
  tgt := Sum.elim (fun e ↦ some (G.tgt e)) g

private noncomputable def coneArcSet [Fintype V] [DecidableEq V] [DecidableEq E]
    (G : DirectedMultigraph V E) (F : Finset E) : Finset (E ⊕ V) :=
  F.image Sum.inl ∪ (G.inForestRoots F).image Sum.inr

private def coneInl [Fintype E] [DecidableEq V] [DecidableEq E]
    (T : Finset (E ⊕ V)) : Finset E :=
  Finset.univ.filter fun e ↦ Sum.inl e ∈ T

@[simp]
private theorem mem_coneInl [Fintype E] [DecidableEq V] [DecidableEq E]
    (T : Finset (E ⊕ V)) (e : E) : e ∈ coneInl T ↔ Sum.inl e ∈ T := by simp [coneInl]

@[simp]
private theorem coneInl_coneArcSet [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : DirectedMultigraph V E) (F : Finset E) : coneInl (coneArcSet G F) = F := by
  ext e; simp [coneArcSet]

private def someEquivNeNoneV : V ≃ {z : Option V // z ≠ none} where
  toFun u := ⟨some u, Option.some_ne_none u⟩
  invFun z := z.val.get (Option.isSome_iff_ne_none.mpr z.property)
  left_inv _ := rfl
  right_inv z := Subtype.ext (Option.some_get (Option.isSome_iff_ne_none.mpr z.property))

@[simp]
private theorem coe_someEquivNeNoneV (u : V) : (someEquivNeNoneV u : Option V) = some u := rfl

private theorem disjoint_coneArcSet [Fintype V] [DecidableEq V] [DecidableEq E]
    (G : DirectedMultigraph V E) (F : Finset E) :
    Disjoint (F.image (Sum.inl : E → E ⊕ V)) ((G.inForestRoots F).image Sum.inr) := by
  rw [Finset.disjoint_left]; rintro _ ha hb
  obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨_, _, h⟩ := Finset.mem_image.mp hb; cases h

private theorem card_coneArcSet [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : DirectedMultigraph V E} {F : Finset E} (hF : G.IsInForest F) :
    (coneArcSet G F).card + 1 = Fintype.card (Option V) := by
  rw [coneArcSet, Finset.card_union_of_disjoint (disjoint_coneArcSet G F),
    Finset.card_image_of_injective _ Sum.inl_injective,
    Finset.card_image_of_injective _ Sum.inr_injective,
    hF.card_add_card_inForestRoots, Fintype.card_option]

private theorem prod_coneArcSet [Fintype V] [DecidableEq V] [DecidableEq E] [CommRing R]
    (G : DirectedMultigraph V E) (F : Finset E) (wE : E → R) :
    (∏ a ∈ coneArcSet G F, (Sum.elim wE (fun _ ↦ (1 : R)) : E ⊕ V → R) a) =
      ∏ e ∈ F, wE e := by
  rw [coneArcSet, Finset.prod_union (disjoint_coneArcSet G F),
    Finset.prod_image (fun _ _ _ _ h ↦ Sum.inl_injective h),
    Finset.prod_image (fun _ _ _ _ h ↦ Sum.inr_injective h)]; simp

private theorem reachesIn_coneGen {G : DirectedMultigraph V E} {g : V → Option V}
    {F : Finset E} (T : Finset (E ⊕ V)) (hsub : ∀ e ∈ F, Sum.inl e ∈ T) {u v : V}
    (h : G.ReachesIn F u v) : (coneGen G g).ReachesIn T (some u) (some v) := by
  rw [reachesIn_def] at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
    rcases hbc with ⟨e, he, hs, ht⟩
    exact ih.tail ⟨Sum.inl e, hsub e he, by simp [coneGen, hs], by simp [coneGen, ht]⟩

private theorem transGen_coneGen [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : DirectedMultigraph V E} {g : V → Option V} {T : Finset (E ⊕ V)} {a b : V}
    (h : Relation.TransGen (fun x y ↦ ∃ e ∈ coneInl T, G.src e = x ∧ G.tgt e = y) a b) :
    Relation.TransGen (fun x y ↦ ∃ c ∈ T, (coneGen G g).src c = x ∧ (coneGen G g).tgt c = y)
      (some a) (some b) := by
  induction h with
  | single hstep =>
    rcases hstep with ⟨e, he, hs, ht⟩
    exact Relation.TransGen.single ⟨Sum.inl e, (mem_coneInl T e).mp he,
      by simp [coneGen, hs], by simp [coneGen, ht]⟩
  | @tail x y _ hxy ih =>
    rcases hxy with ⟨e, he, hs, ht⟩
    exact ih.tail ⟨Sum.inl e, (mem_coneInl T e).mp he,
      by simp [coneGen, hs], by simp [coneGen, ht]⟩

private theorem coneGen_isInArborescence_imp [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] {G : DirectedMultigraph V E} {g : V → Option V} {T : Finset (E ⊕ V)}
    (hT : (coneGen G g).IsInArborescence none T) :
    G.IsInForest (coneInl T) ∧ T = coneArcSet G (coneInl T) := by
  have hnc := ((coneGen G g).isInArborescence_iff_no_cycle none T).mp hT
  have hF : G.IsInForest (coneInl T) := by
    refine ⟨fun v e₁ he₁ e₂ he₂ hs₁ hs₂ ↦ ?_,
      fun v hcyc ↦ hnc.2.2 (some v) (transGen_coneGen hcyc)⟩
    obtain ⟨_, -, huniq⟩ := hnc.2.1 (some v) (Option.some_ne_none v)
    exact Sum.inl_injective ((huniq (Sum.inl e₁) ⟨(mem_coneInl T e₁).mp he₁,
      by simp [coneGen, hs₁]⟩).trans (huniq (Sum.inl e₂) ⟨(mem_coneInl T e₂).mp he₂,
      by simp [coneGen, hs₂]⟩).symm)
  refine ⟨hF, ?_⟩; ext a; cases a with
  | inl e => simp [coneArcSet]
  | inr v =>
    simp only [coneArcSet, Finset.mem_union, Finset.mem_image, reduceCtorEq, and_false,
      exists_false, Sum.inr.injEq, exists_eq_right, false_or, mem_inForestRoots,
      isInForestRoot_def, mem_coneInl]
    obtain ⟨a₀, ⟨ha₀, hsa₀⟩, huniq⟩ := hnc.2.1 (some v) (Option.some_ne_none v)
    refine ⟨fun hv e he hs ↦ ?_, fun hroot ↦ ?_⟩
    · cases (huniq (Sum.inl e) ⟨he, by simp [coneGen, hs]⟩).trans
        (huniq (Sum.inr v) ⟨hv, rfl⟩).symm
    · cases a₀ with
      | inl e =>
        simp only [coneGen, Sum.elim_inl, Option.some.injEq] at hsa₀
        exact absurd hsa₀ (hroot e ha₀)
      | inr u =>
        simp only [coneGen, Sum.elim_inr, Option.some.injEq] at hsa₀; exact hsa₀ ▸ ha₀

private theorem outLaplacianMatrix_coneGen_some [Fintype V] [Fintype E] [DecidableEq V]
    [CommRing R] (G : DirectedMultigraph V E) (g : V → Option V) (wE : E → R) (u v : V) :
    (coneGen G g).outLaplacianMatrix (Sum.elim wE (fun _ ↦ (1 : R))) (some u) (some v) =
      G.outLaplacianMatrix wE u v + (if u = v then 1 else 0) -
        (if g u = some v then 1 else 0) := by
  classical
  simp only [outLaplacianMatrix_apply, Option.some.injEq]
  have hout : ∑ a ∈ (coneGen G g).outEdges (some u),
      (Sum.elim wE (fun _ ↦ (1 : R)) : E ⊕ V → R) a = (∑ e ∈ G.outEdges u, wE e) + 1 := by
    have hp : (coneGen G g).outEdges (some u) = (G.outEdges u).image Sum.inl ∪ {Sum.inr u} := by
      ext a; cases a <;> simp [outEdges_def, coneGen, eq_comm]
    rw [hp, Finset.sum_union (by simp), Finset.sum_image (fun _ _ _ _ h ↦ Sum.inl_injective h),
      Finset.sum_singleton]; rfl
  have hfilt : ∑ a ∈ ((coneGen G g).outEdges (some u)).filter
      (fun a ↦ (coneGen G g).tgt a = some v),
      (Sum.elim wE (fun _ ↦ (1 : R)) : E ⊕ V → R) a =
      (∑ e ∈ (G.outEdges u).filter (fun e ↦ G.tgt e = v), wE e) +
        if g u = some v then 1 else 0 := by
    have hp : ((coneGen G g).outEdges (some u)).filter (fun a ↦ (coneGen G g).tgt a = some v) =
        ((G.outEdges u).filter (fun e ↦ G.tgt e = v)).image Sum.inl ∪
          if g u = some v then {Sum.inr u} else ∅ := by
      ext a; cases a with
      | inl e => split_ifs <;> simp [outEdges_def, coneGen]
      | inr z =>
        simp only [Finset.mem_filter, outEdges_def, Finset.mem_univ, true_and, coneGen,
          Sum.elim_inr, Option.some.injEq, Finset.mem_union, Finset.mem_image, reduceCtorEq,
          and_false, exists_false, false_or]
        split_ifs with hg
        · simp only [Finset.mem_singleton, Sum.inr.injEq]
          exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hg⟩⟩
        · simp only [Finset.notMem_empty, iff_false, not_and]; rintro rfl; exact hg
    have hdisj : Disjoint (((G.outEdges u).filter (fun e ↦ G.tgt e = v)).image
        (Sum.inl : E → E ⊕ V)) (if g u = some v then {Sum.inr u} else ∅) := by
      split_ifs <;> simp
    rw [hp, Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h ↦ Sum.inl_injective h)]
    split_ifs <;> simp
  rw [hout, hfilt]; split_ifs <;> ring

private theorem coneGen_submatrix_det [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    [CommRing R] (G : DirectedMultigraph V E) (g : V → Option V) (P : Finset E → Prop)
    (w wE : E → R) (α : R) (hP : ∀ F, P F → G.IsInForest F)
    (hzero : ∀ T, (coneGen G g).IsInArborescence none T → ¬ P (coneInl T) →
      (∏ a ∈ T, (Sum.elim wE (fun _ ↦ (1 : R)) : E ⊕ V → R) a) = 0)
    (harb : ∀ F, P F → (coneGen G g).IsInArborescence none (coneArcSet G F))
    (hwE : ∀ F, P F → ∀ e ∈ F, wE e = α * w e) :
    ((((coneGen G g).outLaplacianMatrix (Sum.elim wE fun _ ↦ (1 : R))).submatrix
      Subtype.val Subtype.val).submatrix someEquivNeNoneV someEquivNeNoneV).det =
      ∑ m ∈ Finset.range (Fintype.card V + 1), α ^ m *
        ∑ F ∈ @Finset.filter _ (fun F ↦ P F ∧ F.card = m) (Classical.decPred _) Finset.univ,
          ∏ e ∈ F, w e := by
  classical
  rw [Matrix.det_submatrix_equiv_self someEquivNeNoneV,
    det_submatrix_outLaplacianMatrix_eq_arborescenceWeightSum, arborescenceWeightSum_def,
    filter_classical]
  let arb := Finset.univ.filter ((coneGen G g).IsInArborescence none)
  rw [← Finset.sum_filter_add_sum_filter_not arb (fun T ↦ P (coneInl T)),
    Finset.sum_eq_zero (fun T hT ↦ hzero T (Finset.mem_filter.mp (Finset.mem_filter.mp hT).1).2
      (Finset.mem_filter.mp hT).2), add_zero]
  have hbij : (∑ T ∈ arb.filter (fun T ↦ P (coneInl T)),
      ∏ a ∈ T, (Sum.elim wE (fun _ ↦ (1 : R)) : E ⊕ V → R) a) =
      ∑ F ∈ Finset.univ.filter P, α ^ F.card * ∏ e ∈ F, w e := by
    refine Finset.sum_bij (fun T _ ↦ coneInl T)
      (fun T hT ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hT).2⟩)
      (fun T₁ hT₁ T₂ hT₂ heq ↦ ?_) (fun F hF ↦ ?_) (fun T hT ↦ ?_)
    · rw [(coneGen_isInArborescence_imp (Finset.mem_filter.mp (Finset.mem_filter.mp hT₁).1).2).2,
        (coneGen_isInArborescence_imp (Finset.mem_filter.mp (Finset.mem_filter.mp hT₂).1).2).2,
        heq]
    · have hPF := (Finset.mem_filter.mp hF).2
      exact ⟨coneArcSet G F, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        harb F hPF⟩, (coneInl_coneArcSet G F).symm ▸ hPF⟩, coneInl_coneArcSet G F⟩
    · obtain ⟨hTa, hPT⟩ := Finset.mem_filter.mp hT
      obtain ⟨_, hTeq⟩ := coneGen_isInArborescence_imp (Finset.mem_filter.mp hTa).2
      conv_lhs => rw [hTeq]
      rw [prod_coneArcSet G (coneInl T) wE,
        Finset.prod_congr rfl (fun e he ↦ hwE (coneInl T) hPT e he),
        Finset.prod_mul_distrib, Finset.prod_const]
  rw [hbij, ← Finset.sum_fiberwise_of_maps_to (g := Finset.card)
    (t := Finset.range (Fintype.card V + 1)) (fun F hF ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le (hP F (Finset.mem_filter.mp hF).2).card_le_card))]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum]
  have hfeq : @Finset.filter _ (fun F ↦ P F ∧ F.card = m) (Classical.decPred _) Finset.univ =
      (Finset.univ.filter P).filter (fun F ↦ F.card = m) := by ext F; simp
  refine (Finset.sum_congr hfeq fun F hF ↦ ?_).symm
  rw [(Finset.mem_filter.mp hF).2]

/-- **Chebotarev–Shamis Directed Matrix-Forest Theorem (`Finset.range (|V| + 1)` form)**: over any
commutative ring `R`, `det (1 + α • G.outLaplacianMatrix w)` equals the generating polynomial of
spanning in-forest edge-weight sums. -/
theorem det_one_add_smul_outLaplacianMatrix_eq_sum_range [Fintype V] [Fintype E] [DecidableEq V]
    [CommRing R] (G : DirectedMultigraph V E) (w : E → R) (α : R) :
    (1 + α • G.outLaplacianMatrix w).det =
      ∑ m ∈ Finset.range (Fintype.card V + 1), α ^ m * G.inForestWeightSum w m := by
  classical
  let g₀ : V → Option V := fun _ ↦ none
  have hsub : 1 + α • G.outLaplacianMatrix w =
      (((coneGen G g₀).outLaplacianMatrix (Sum.elim (fun e ↦ α * w e) fun _ ↦ 1)).submatrix
        Subtype.val Subtype.val).submatrix someEquivNeNoneV someEquivNeNoneV := by
    ext u v; dsimp only [g₀]
    rw [Matrix.submatrix_apply, Matrix.submatrix_apply, coe_someEquivNeNoneV, coe_someEquivNeNoneV,
      outLaplacianMatrix_coneGen_some]
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
      reduceCtorEq, ↓reduceIte, sub_zero, outLaplacianMatrix_apply, ← Finset.mul_sum]
    split_ifs <;> ring
  rw [hsub, coneGen_submatrix_det G g₀ G.IsInForest w (fun e ↦ α * w e) α (fun _ h ↦ h)
    (fun T hT hnot ↦ absurd (coneGen_isInArborescence_imp hT).1 hnot) (fun F hFor ↦ ?_)
    (fun _ _ _ _ ↦ rfl)]
  · exact Finset.sum_congr rfl fun m _ ↦ by rw [inForestWeightSum_def]
  · rw [isInArborescence_iff_card_and_reaches]
    refine ⟨card_coneArcSet hFor, fun z ↦ ?_⟩
    cases z with
    | none => exact ReachesIn.refl _ _ none
    | some v =>
      exact (reachesIn_coneGen (g := g₀) (coneArcSet G F)
        (fun e he ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem _ he))
        (reachesIn_inForestRoot hFor v)).trans (ReachesIn.single (G := coneGen G g₀)
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _
          ((G.mem_inForestRoots F _).mpr (isInForestRoot_inForestRoot hFor v)))))

/-- **Chebotarev–Shamis Directed Matrix-Forest Theorem**: over any commutative ring `R`,
`det (1 + α • G.outLaplacianMatrix w)` equals the forest polynomial truncated at the maximum
spanning in-forest size `|V| - G.inForestDim`. -/
theorem det_one_add_smul_outLaplacianMatrix [Fintype V] [Fintype E] [DecidableEq V] [CommRing R]
    (G : DirectedMultigraph V E) (w : E → R) (α : R) :
    (1 + α • G.outLaplacianMatrix w).det =
      ∑ m ∈ Finset.range (Fintype.card V - G.inForestDim + 1),
        α ^ m * G.inForestWeightSum w m := by
  rw [G.det_one_add_smul_outLaplacianMatrix_eq_sum_range w α]
  refine (Finset.sum_subset (Finset.range_mono (by omega)) fun m _ hnot ↦ ?_).symm
  rw [Finset.mem_range, not_lt] at hnot
  rw [G.inForestWeightSum_eq_zero_of_gt w (by omega), mul_zero]

/-- **Chebotarev–Shamis Adjugate Matrix-Forest Theorem (`Finset.range (|V| + 1)` form)**: over
any commutative ring `R`, the `(x, y)` entry of `(1 + α • G.outLaplacianMatrix w).adjugate`
equals the generating polynomial of spanning in-forests rooted at `y` on the component of `x`. -/
theorem adjugate_one_add_smul_outLaplacianMatrix_eq_sum_range [Fintype V] [Fintype E]
    [DecidableEq V] [CommRing R] (G : DirectedMultigraph V E) (w : E → R) (α : R) (x y : V) :
    (1 + α • G.outLaplacianMatrix w).adjugate x y =
      ∑ m ∈ Finset.range (Fintype.card V + 1), α ^ m * G.rootedInForestWeightSum w m x y := by
  classical
  let A := 1 + α • G.outLaplacianMatrix w
  rw [Matrix.adjugate_apply]
  let wy : E → R := fun e ↦ if G.src e = y then 0 else w e
  have hLy_row : ∀ u v : V, G.outLaplacianMatrix wy u v =
      if u = y then 0 else G.outLaplacianMatrix w u v := fun u v ↦ by
    by_cases huy : u = y
    · subst huy; simp only [↓reduceIte, outLaplacianMatrix_apply]
      have h1 : ∑ e ∈ G.outEdges u, wy e = 0 :=
        Finset.sum_eq_zero fun e he ↦ by simp [wy, (G.mem_outEdges u e).mp he]
      have h2 : ∑ e ∈ (G.outEdges u).filter (fun e ↦ G.tgt e = v), wy e = 0 :=
        Finset.sum_eq_zero fun e he ↦ by
          simp [wy, (G.mem_outEdges u e).mp (Finset.mem_filter.mp he).1]
      simp only [h1, h2, ite_self, sub_zero]
    · simp only [huy, ↓reduceIte, outLaplacianMatrix_apply]
      have h1 : ∑ e ∈ G.outEdges u, wy e = ∑ e ∈ G.outEdges u, w e :=
        Finset.sum_congr rfl fun e he ↦ by simp [wy, (G.mem_outEdges u e).mp he, huy]
      have h2 : ∑ e ∈ (G.outEdges u).filter (fun e ↦ G.tgt e = v), wy e =
          ∑ e ∈ (G.outEdges u).filter (fun e ↦ G.tgt e = v), w e :=
        Finset.sum_congr rfl fun e he ↦ by
          simp [wy, (G.mem_outEdges u e).mp (Finset.mem_filter.mp he).1, huy]
      rw [h1, h2]
  have hM₁_eq : A.updateRow y (Pi.single y 1) = 1 + α • G.outLaplacianMatrix wy := by
    ext u v; dsimp only [A]
    by_cases huy : u = y
    · subst huy; rw [Matrix.updateRow_self]
      simp only [Pi.single_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
        smul_eq_mul, hLy_row, ↓reduceIte, mul_zero, add_zero, eq_comm]
    · rw [Matrix.updateRow_ne huy]
      simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, hLy_row,
        huy, ↓reduceIte]
  have hwy_sum : ∀ m, G.inForestWeightSum wy m = G.rootedInForestWeightSum w m y y := fun m ↦ by
    simp_rw [inForestWeightSum_def, rootedInForestWeightSum_def, filter_classical]
    let s := Finset.univ.filter (fun F : Finset E ↦ G.IsInForest F ∧ F.card = m)
    rw [← Finset.sum_filter_add_sum_filter_not s (fun F ↦ G.IsInForestRoot F y)]
    have hz : (∑ F ∈ s.filter (fun F ↦ ¬ G.IsInForestRoot F y), ∏ e ∈ F, wy e) = 0 := by
      refine Finset.sum_eq_zero fun F hF ↦ ?_
      have hnot := (Finset.mem_filter.mp hF).2; rw [isInForestRoot_def] at hnot; push Not at hnot
      obtain ⟨e, he, hs'⟩ := hnot; exact Finset.prod_eq_zero he (by simp [wy, hs'])
    rw [hz, add_zero]
    refine Finset.sum_congr ?_ fun F hF ↦ Finset.prod_congr rfl fun e he ↦ ?_
    · ext F; simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, isRootedInForestAt_self]
      tauto
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hF
      simp [wy, hF.1.2.1 e he]
  have hM₁_det : (A.updateRow y (Pi.single y 1)).det =
      ∑ m ∈ Finset.range (Fintype.card V + 1), α ^ m * G.rootedInForestWeightSum w m y y := by
    rw [hM₁_eq, G.det_one_add_smul_outLaplacianMatrix_eq_sum_range wy α]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [hwy_sum]
  rcases eq_or_ne x y with rfl | hxy
  · exact hM₁_det
  · let g₂ : V → Option V := fun u ↦ if u = y then some x else none
    let M₂ := A.updateRow y (Pi.single y 1 - Pi.single x 1)
    have hM₂_sub : M₂ =
        (((coneGen G g₂).outLaplacianMatrix (Sum.elim (fun e ↦ α * wy e) fun _ ↦ 1)).submatrix
          Subtype.val Subtype.val).submatrix someEquivNeNoneV someEquivNeNoneV := by
      ext u v
      have hmul : G.outLaplacianMatrix (fun e ↦ α * wy e) u v =
          α * G.outLaplacianMatrix wy u v := by
        simp only [outLaplacianMatrix_apply, ← Finset.mul_sum]; split_ifs <;> ring
      dsimp only [M₂, A, g₂]
      rw [Matrix.submatrix_apply, Matrix.submatrix_apply, coe_someEquivNeNoneV,
        coe_someEquivNeNoneV, outLaplacianMatrix_coneGen_some, hmul]
      by_cases huy : u = y
      · subst huy; rw [Matrix.updateRow_self]
        simp only [Pi.sub_apply, Pi.single_apply, hLy_row, ↓reduceIte, mul_zero, zero_add,
          Option.some.injEq, eq_comm]
      · rw [Matrix.updateRow_ne huy]
        simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, hLy_row,
          huy, ↓reduceIte, reduceCtorEq, sub_zero]; ring
    have hM₂_det : M₂.det =
        ∑ m ∈ Finset.range (Fintype.card V + 1), α ^ m * G.separatedInForestWeightSum w m x y := by
      rw [hM₂_sub, coneGen_submatrix_det G g₂ (fun F ↦ G.IsSeparatedInForestAt F x y) w
        (fun e ↦ α * wy e) α (fun _ h ↦ h.1) (fun T hT hnot ↦ ?_) (fun F hF ↦ ?_)
        (fun F hF e he ↦ by simp [wy, hF.2.1 e he])]
      · exact Finset.sum_congr rfl fun m _ ↦ by rw [separatedInForestWeightSum_def]
      · obtain ⟨hFor, hTeq⟩ := coneGen_isInArborescence_imp hT
        by_cases hy : G.IsInForestRoot (coneInl T) y
        · have hreach : G.ReachesIn (coneInl T) x y := by
            by_contra hnr; exact hnot ⟨hFor, hy, hnr⟩
          have hxy_r := reachesIn_coneGen (g := g₂) T (fun e he ↦ (mem_coneInl T e).mp he) hreach
          have hinry : Sum.inr y ∈ T := hTeq ▸ Finset.mem_union_right _
            (Finset.mem_image_of_mem _ ((G.mem_inForestRoots _ y).mpr hy))
          exact False.elim ((((coneGen G g₂).isInArborescence_iff_no_cycle none T).mp hT).2.2
            (some y) (Relation.TransGen.head' ⟨Sum.inr y, hinry, rfl, by simp [coneGen, g₂]⟩
              (((coneGen G g₂).reachesIn_def T _ _).mp hxy_r)))
        · rw [isInForestRoot_def] at hy; push Not at hy
          obtain ⟨e, he, hs⟩ := hy
          exact Finset.prod_eq_zero ((mem_coneInl T e).mp he) (by simp [wy, hs])
      · obtain ⟨hFor, hy, hnr⟩ := hF
        rw [isInArborescence_iff_card_and_reaches]
        have hroot_none : ∀ r : V, G.IsInForestRoot F r → r ≠ y →
            (coneGen G g₂).ReachesIn (coneArcSet G F) (some r) none := fun r hr hry ↦
          ((coneGen G g₂).reachesIn_def _ (some r) none).mpr (Relation.ReflTransGen.single
            ⟨Sum.inr r, Finset.mem_union_right _ (Finset.mem_image_of_mem _
              ((G.mem_inForestRoots F r).mpr hr)), rfl, by simp [coneGen, g₂, hry]⟩)
        have hx_none := (reachesIn_coneGen (g := g₂) (coneArcSet G F)
          (fun e he ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem _ he))
          (reachesIn_inForestRoot hFor x)).trans (hroot_none _ (isInForestRoot_inForestRoot hFor x)
          fun heq ↦ hnr (heq ▸ reachesIn_inForestRoot hFor x))
        have hy_none := (((coneGen G g₂).reachesIn_def _ (some y) (some x)).mpr
          (Relation.ReflTransGen.single ⟨Sum.inr y, Finset.mem_union_right _
            (Finset.mem_image_of_mem _ ((G.mem_inForestRoots F y).mpr hy)), rfl,
            by simp [coneGen, g₂]⟩)).trans hx_none
        refine ⟨card_coneArcSet hFor, fun z ↦ ?_⟩
        cases z with
        | none => exact ReachesIn.refl _ _ none
        | some v =>
          have hv := reachesIn_coneGen (g := g₂) (coneArcSet G F)
            (fun e he ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem _ he))
            (reachesIn_inForestRoot hFor v)
          by_cases hrv : G.inForestRoot hFor v = y
          · exact (hrv ▸ hv).trans hy_none
          · exact hv.trans (hroot_none _ (isInForestRoot_inForestRoot hFor v) hrv)
    have hdet_add := Matrix.det_updateRow_add A y (Pi.single y 1 - Pi.single x 1) (Pi.single x 1)
    rw [sub_add_cancel, hM₁_det, show (A.updateRow y (Pi.single y 1 - Pi.single x 1)).det = M₂.det
      from rfl, hM₂_det] at hdet_add
    rw [eq_sub_of_add_eq' hdet_add.symm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← mul_sub, ← G.rootedInForestWeightSum_self_sub_eq_separatedInForestWeightSum w m x y,
      sub_sub_cancel]

/-- **Chebotarev–Shamis Adjugate Matrix-Forest Theorem**: over any commutative ring `R`,
`(1 + α • G.outLaplacianMatrix w).adjugate x y` equals the rooted forest polynomial truncated at
`|V| - G.inForestDim`. -/
theorem adjugate_one_add_smul_outLaplacianMatrix [Fintype V] [Fintype E] [DecidableEq V]
    [CommRing R] (G : DirectedMultigraph V E) (w : E → R) (α : R) (x y : V) :
    (1 + α • G.outLaplacianMatrix w).adjugate x y =
      ∑ m ∈ Finset.range (Fintype.card V - G.inForestDim + 1),
        α ^ m * G.rootedInForestWeightSum w m x y := by
  rw [G.adjugate_one_add_smul_outLaplacianMatrix_eq_sum_range w α x y]
  refine (Finset.sum_subset (Finset.range_mono (by omega)) fun m _ hnot ↦ ?_).symm
  rw [Finset.mem_range, not_lt] at hnot
  rw [G.rootedInForestWeightSum_eq_zero_of_gt w x y (by omega), mul_zero]

theorem one_le_det_one_add_smul_outLaplacianMatrix [Fintype V] [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) {w : E → ℝ} {α : ℝ} (hα : 0 ≤ α) (hw : ∀ e, 0 ≤ w e) :
    1 ≤ (1 + α • G.outLaplacianMatrix w).det := by
  rw [G.det_one_add_smul_outLaplacianMatrix_eq_sum_range w α, Finset.sum_range_succ']
  simp only [pow_zero, one_mul, inForestWeightSum_zero]
  have hnn : 0 ≤ ∑ k ∈ Finset.range (Fintype.card V),
      α ^ (k + 1) * G.inForestWeightSum w (k + 1) :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (pow_nonneg hα _) (by
      rw [inForestWeightSum_def]
      exact Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun e _ ↦ hw e)
  linarith

theorem det_one_add_smul_outLaplacianMatrix_pos [Fintype V] [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) {w : E → ℝ} {α : ℝ} (hα : 0 ≤ α) (hw : ∀ e, 0 ≤ w e) :
    0 < (1 + α • G.outLaplacianMatrix w).det :=
  lt_of_lt_of_le zero_lt_one (G.one_le_det_one_add_smul_outLaplacianMatrix hα hw)

theorem isUnit_one_add_smul_outLaplacianMatrix [Fintype V] [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) {w : E → ℝ} {α : ℝ} (hα : 0 ≤ α) (hw : ∀ e, 0 ≤ w e) :
    IsUnit (1 + α • G.outLaplacianMatrix w) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (G.det_one_add_smul_outLaplacianMatrix_pos hα hw).ne')

/-- **Chebotarev–Shamis Forest-Accessibility Matrix Formula**: over `ℝ` with `0 ≤ α` and
`w ≥ 0`, the `(x, y)` entry of `(1 + α • G.outLaplacianMatrix w)⁻¹` equals the ratio of the
rooted forest polynomial for `(x, y)` to the total forest polynomial. -/
theorem inv_one_add_smul_outLaplacianMatrix_apply [Fintype V] [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) {w : E → ℝ} {α : ℝ} (hα : 0 ≤ α) (hw : ∀ e, 0 ≤ w e)
    (x y : V) :
    (1 + α • G.outLaplacianMatrix w)⁻¹ x y =
      (∑ m ∈ Finset.range (Fintype.card V - G.inForestDim + 1),
          α ^ m * G.rootedInForestWeightSum w m x y) /
        ∑ m ∈ Finset.range (Fintype.card V - G.inForestDim + 1),
          α ^ m * G.inForestWeightSum w m := by
  let L := 1 + α • G.outLaplacianMatrix w
  have hdet : L.det ≠ 0 := (G.det_one_add_smul_outLaplacianMatrix_pos hα hw).ne'
  have hmul : L⁻¹ * (L * L.adjugate) = L⁻¹ * (L.det • 1) := congrArg (L⁻¹ * ·) L.mul_adjugate
  rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul L (isUnit_iff_ne_zero.mpr hdet),
    Matrix.one_mul] at hmul
  have hentry := congrFun (congrFun hmul x) y
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hentry
  rw [← G.det_one_add_smul_outLaplacianMatrix w α,
    ← G.adjugate_one_add_smul_outLaplacianMatrix w α x y]
  exact (eq_div_iff hdet).mpr hentry.symm

theorem inv_one_add_smul_outLaplacianMatrix_nonneg [Fintype V] [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) {w : E → ℝ} {α : ℝ} (hα : 0 ≤ α) (hw : ∀ e, 0 ≤ w e)
    (x y : V) :
    0 ≤ (1 + α • G.outLaplacianMatrix w)⁻¹ x y := by
  rw [G.inv_one_add_smul_outLaplacianMatrix_apply hα hw x y,
    ← G.det_one_add_smul_outLaplacianMatrix w α]
  refine div_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (pow_nonneg hα _) ?_)
    (G.det_one_add_smul_outLaplacianMatrix_pos hα hw).le
  rw [rootedInForestWeightSum_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun e _ ↦ hw e

theorem sum_inv_one_add_smul_outLaplacianMatrix [Fintype V] [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) {w : E → ℝ} {α : ℝ} (hα : 0 ≤ α) (hw : ∀ e, 0 ≤ w e)
    (x : V) :
    ∑ y : V, (1 + α • G.outLaplacianMatrix w)⁻¹ x y = 1 := by
  simp_rw [G.inv_one_add_smul_outLaplacianMatrix_apply hα hw x, div_eq_mul_inv, ← Finset.sum_mul]
  have hnum : (∑ y : V, ∑ m ∈ Finset.range (Fintype.card V - G.inForestDim + 1),
      α ^ m * G.rootedInForestWeightSum w m x y) =
      ∑ m ∈ Finset.range (Fintype.card V - G.inForestDim + 1),
        α ^ m * G.inForestWeightSum w m := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [← Finset.mul_sum, G.sum_rootedInForestWeightSum]
  rw [hnum, mul_inv_cancel₀]
  rw [← G.det_one_add_smul_outLaplacianMatrix w α]
  exact (G.det_one_add_smul_outLaplacianMatrix_pos hα hw).ne'

end MatrixForest

/-! ### Cayley Spanning In-Forest Count on Complete Loopless Digraphs and Concrete Witnesses -/

section CompleteDigraph

/-- Complete loopless directed graph on `V`, with one directed arc `(u, v)` for each ordered pair
of distinct vertices `u ≠ v`. -/
def completeLooplessDigraph (V : Type*) :
    DirectedMultigraph V {p : V × V // p.1 ≠ p.2} where
  src e := e.val.1
  tgt e := e.val.2

theorem completeLooplessDigraph_def (V : Type*) :
    completeLooplessDigraph V = ⟨fun e ↦ e.val.1, fun e ↦ e.val.2⟩ := by rfl

@[simp, grind =]
theorem completeLooplessDigraph_src {V : Type*} (e : {p : V × V // p.1 ≠ p.2}) :
    (completeLooplessDigraph V).src e = e.val.1 := by rfl

@[simp, grind =]
theorem completeLooplessDigraph_tgt {V : Type*} (e : {p : V × V // p.1 ≠ p.2}) :
    (completeLooplessDigraph V).tgt e = e.val.2 := by rfl

private theorem det_two_block {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (A : Matrix V V R) (r₀ : V) (c : R) (hrr : A r₀ r₀ = 1)
    (hcol : ∀ u, u ≠ r₀ → A u r₀ = 0)
    (hdiag : ∀ u, u ≠ r₀ → ∀ v, v ≠ r₀ → A u v = if u = v then c else 0) :
    A.det = c ^ (Fintype.card V - 1) := by
  let b : V → ℕ := fun u ↦ if u = r₀ then 0 else 1
  have htri : A.BlockTriangular b := fun i j hij ↦ by
    dsimp only [b] at hij; split_ifs at hij with hj hi hi <;> first | omega | exact hj ▸ hcol i hi
  rw [htri.det]
  have hb0 : (A.toSquareBlock b 0).det = 1 := by
    have hblk0 : A.toSquareBlock b 0 = 1 := by
      ext u v
      have hu : u.val = r₀ := by
          have h := u.property; dsimp only [b] at h; split_ifs at h with hr; exact hr
      have hv : v.val = r₀ := by
          have h := v.property; dsimp only [b] at h; split_ifs at h with hr; exact hr
      have huv : u = v := Subtype.ext (hu.trans hv.symm)
      subst huv; simp [hu, hrr]
    rw [hblk0, Matrix.det_one]
  have hb1 : (A.toSquareBlock b 1).det = c ^ (Fintype.card V - 1) := by
    have hblk1 : A.toSquareBlock b 1 = c • 1 := by
      ext u v
      have hu : u.val ≠ r₀ := fun hr ↦ by have h := u.property; simp [b, hr] at h
      have hv : v.val ≠ r₀ := fun hr ↦ by have h := v.property; simp [b, hr] at h
      rcases eq_or_ne u v with rfl | huv
      · simp [hdiag u.val hu u.val hu]
      · have huv' : u.val ≠ v.val := fun h ↦ huv (Subtype.ext h)
        simp [hdiag u.val hu v.val hv, huv', huv]
    have hcard1 : Fintype.card {i : V // b i = 1} = Fintype.card V - 1 := by
      have heq : Fintype.card {i : V // b i = 1} = Fintype.card {i : V // i ≠ r₀} :=
        Fintype.card_congr (Equiv.subtypeEquivRight fun i ↦ by simp [b])
      have h1 : Fintype.card {i : V // i = r₀} = 1 :=
        Fintype.card_eq_one_iff.mpr ⟨⟨r₀, rfl⟩, fun x ↦ Subtype.ext x.property⟩
      rw [heq, Fintype.card_subtype_compl, h1]
    rw [hblk1, Matrix.det_smul, Matrix.det_one, mul_one, hcard1]
  by_cases hex : ∃ u : V, u ≠ r₀
  · obtain ⟨u₁, hu₁⟩ := hex
    have himg : (Finset.univ : Finset V).image b = {0, 1} := by
      ext k; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      refine ⟨fun ⟨u, hu⟩ ↦ by dsimp only [b] at hu; split_ifs at hu <;> omega, fun hk ↦ ?_⟩
      rcases hk with rfl | rfl <;> [exact ⟨r₀, by simp [b]⟩; exact ⟨u₁, by simp [b, hu₁]⟩]
    rw [himg, Finset.prod_pair (by decide), hb0, hb1, one_mul]
  · push Not at hex
    have himg : (Finset.univ : Finset V).image b = {0} := by
      ext k; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun ⟨u, hu⟩ ↦ by simp [b, hex u] at hu; exact hu.symm, fun hk ↦ ⟨r₀, by simp [b, hk]⟩⟩
    rw [himg, Finset.prod_singleton, hb0, Fintype.card_eq_one_iff.mpr ⟨r₀, hex⟩,
      Nat.sub_self, pow_zero]

/-- Closed-form determinant `(1 + n * α) ^ (n - 1)` of `1 + α • L` on the complete loopless
directed graph on a nonempty finite vertex type `V`. -/
theorem det_one_add_smul_outLaplacianMatrix_completeLooplessDigraph (V : Type*) [Fintype V]
    [DecidableEq V] [Nonempty V] {R : Type*} [CommRing R] (α : R) :
    (1 + α • (completeLooplessDigraph V).outLaplacianMatrix (fun _ ↦ (1 : R))).det =
      (1 + (Fintype.card V : R) * α) ^ (Fintype.card V - 1) := by
  obtain ⟨r₀⟩ := ‹Nonempty V›
  let n := Fintype.card V
  let M := 1 + α • (completeLooplessDigraph V).outLaplacianMatrix (fun _ ↦ (1 : R))
  have hM : ∀ u v : V, M u v = (if u = v then 1 + (n : R) * α else 0) - α := fun u v ↦ by
    simp only [M, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
      outLaplacianMatrix_apply]
    have hout : ((completeLooplessDigraph V).outEdges u).card = n - 1 := by
      rw [Finset.card_bij (fun e _ ↦ e.val.2)
        (fun e he ↦ Finset.mem_erase.mpr
          ⟨(((completeLooplessDigraph V).mem_outEdges u e).mp he) ▸ e.property.symm,
              Finset.mem_univ _⟩)
        (fun e₁ he₁ e₂ he₂ h ↦ Subtype.ext (Prod.ext
          ((((completeLooplessDigraph V).mem_outEdges u e₁).mp he₁).trans
            (((completeLooplessDigraph V).mem_outEdges u e₂).mp he₂).symm) h))
        (fun z hz ↦ ⟨⟨(u, z), (Finset.mem_erase.mp hz).1.symm⟩,
          ((completeLooplessDigraph V).mem_outEdges u _).mpr rfl, rfl⟩),
        Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
    by_cases huv : u = v
    · subst huv
      have hfilt : ((completeLooplessDigraph V).outEdges u).filter
          (fun e ↦ (completeLooplessDigraph V).tgt e = u) = ∅ := by
        ext e; simp only [Finset.mem_filter, outEdges_def, Finset.mem_univ, true_and,
          completeLooplessDigraph_src, completeLooplessDigraph_tgt, Finset.notMem_empty, iff_false,
          not_and]; intro hs ht; exact e.property (hs.trans ht.symm)
      rw [hfilt, Finset.sum_empty, Finset.sum_const, hout]
      simp only [↓reduceIte, nsmul_eq_mul, mul_one]
      rw [Nat.cast_sub Fintype.card_pos, Nat.cast_one]; ring
    · have hfilt : ((completeLooplessDigraph V).outEdges u).filter
          (fun e ↦ (completeLooplessDigraph V).tgt e = v) = {⟨(u, v), huv⟩} := by
        ext ⟨⟨a, b⟩, _⟩; simp [outEdges_def, Subtype.ext_iff]
      simp only [huv, ↓reduceIte, hfilt, Finset.sum_singleton]; ring
  let M' := M.updateCol r₀ (fun _ ↦ 1)
  have hM'_det : M'.det = M.det := by
    have h := Matrix.det_updateCol_sum M r₀ (fun _ : V ↦ (1 : R))
    have hcol : (fun u ↦ ∑ v : V, (1 : R) • M u v) = fun _ ↦ 1 := by
      ext u; simp only [M, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
        one_mul, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        ← Finset.mul_sum, sum_row_outLaplacianMatrix, mul_zero, add_zero]
    rw [hcol, one_smul] at h; exact h
  let E : Matrix V V R := Matrix.of fun u w ↦ if u = w then 1 else if w = r₀ then -1 else 0
  have hE_det : E.det = 1 := by
    rw [← Matrix.det_transpose]
    simpa using det_two_block Eᵀ r₀ (1 : R) (by simp [E]) (fun u hu ↦ by simp [E, hu.symm, hu])
      (fun u hu v _ ↦ by
        rcases eq_or_ne u v with rfl | huv
        · simp [E]
        · simp [E, hu, huv, huv.symm])
  have hEM'_apply : ∀ u v : V, (E * M') u v =
      if u = r₀ then M' r₀ v else if u = v then 1 + (n : R) * α else 0 := fun u v ↦ by
    rw [Matrix.mul_apply]
    by_cases hur : u = r₀
    · subst hur
      rw [Finset.sum_eq_single u (fun w _ hwu ↦ by simp [E, hwu.symm, hwu])
        (fun h ↦ absurd (Finset.mem_univ u) h)]; simp [E]
    · have hpair : (∑ w : V, E u w * M' w v) = E u u * M' u v + E u r₀ * M' r₀ v := by
        rw [← Finset.sum_subset (Finset.subset_univ ({u, r₀} : Finset V)), Finset.sum_pair hur]
        intro w _ hw; rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
        simp [E, Ne.symm hw.1, hw.2]
      rw [hpair]; simp only [E, Matrix.of_apply, ↓reduceIte, hur, one_mul, neg_one_mul,
        ← sub_eq_add_neg]
      by_cases hvr : v = r₀
      · subst hvr; simp [M', hur]
      · simp only [M', Matrix.updateCol_ne hvr, hM, Ne.symm hvr, ↓reduceIte, zero_sub]; ring
  calc M.det = 1 * M'.det := by rw [one_mul, hM'_det]
    _ = (E * M').det := by rw [← hE_det, Matrix.det_mul]
    _ = (1 + (n : R) * α) ^ (n - 1) :=
        det_two_block (E * M') r₀ (1 + (n : R) * α) (by simp [hEM'_apply, M'])
          (fun u hu ↦ by simp [hEM'_apply, hu]) (fun u hu v _ ↦ by simp [hEM'_apply, hu])

/-- Number of `m`-edge spanning in-forests of the complete loopless directed graph on `V`
(`1 ≤ |V|`, `m ≤ |V| - 1`): `(|V| - 1).choose m * |V| ^ m`. -/
theorem inForestWeightSum_completeLooplessDigraph_one (V : Type*) [Fintype V] [DecidableEq V]
    [Nonempty V] {m : ℕ} (hm : m ≤ Fintype.card V - 1) :
    (completeLooplessDigraph V).inForestWeightSum (fun _ ↦ (1 : ℤ)) m =
      (((Fintype.card V - 1).choose m : ℕ) * Fintype.card V ^ m : ℤ) := by
  let G := completeLooplessDigraph V
  let n := Fintype.card V
  have h1 := G.det_one_add_smul_outLaplacianMatrix_eq_sum_range
    (fun _ ↦ (1 : Polynomial ℤ)) Polynomial.X
  have h2 := det_one_add_smul_outLaplacianMatrix_completeLooplessDigraph V
    (Polynomial.X : Polynomial ℤ)
  have hcoeff := congrArg (fun p : Polynomial ℤ ↦ p.coeff m) (h1.symm.trans h2)
  have hlhs : (∑ k ∈ Finset.range (n + 1), (Polynomial.X : Polynomial ℤ) ^ k *
      G.inForestWeightSum (fun _ ↦ (1 : Polynomial ℤ)) k).coeff m =
      G.inForestWeightSum (fun _ ↦ (1 : ℤ)) m := by
    rw [← Polynomial.lcoeff_apply, map_sum]; simp only [Polynomial.lcoeff_apply]
    have hterm : ∀ k, ((Polynomial.X : Polynomial ℤ) ^ k *
        G.inForestWeightSum (fun _ ↦ (1 : Polynomial ℤ)) k).coeff m =
        if m = k then G.inForestWeightSum (fun _ ↦ (1 : ℤ)) k else 0 := fun k ↦ by
      have hm' : G.inForestWeightSum (fun _ ↦ (1 : Polynomial ℤ)) k =
          Polynomial.C (G.inForestWeightSum (fun _ ↦ (1 : ℤ)) k) := by
        simpa [Function.comp_def] using (G.inForestWeightSum_map (fun _ ↦ (1 : ℤ)) k
          Polynomial.C).symm
      rw [hm', mul_comm, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; split_ifs <;> simp
    simp_rw [hterm]
    have hmem : m ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    simp only [Finset.sum_ite_eq, hmem, ↓reduceIte]
  have hrhs : ((1 + (n : Polynomial ℤ) * Polynomial.X) ^ (n - 1)).coeff m =
      (((n - 1).choose m : ℕ) * n ^ m : ℤ) := by
    have hn_eq : (n : Polynomial ℤ) = Polynomial.C (n : ℤ) := by simp
    rw [hn_eq, add_comm (1 : Polynomial ℤ), add_pow, ← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply]
    have hterm : ∀ i, ((Polynomial.C (n : ℤ) * Polynomial.X) ^ i * 1 ^ (n - 1 - i) *
        ((n - 1).choose i : Polynomial ℤ)).coeff m =
        if m = i then (((n - 1).choose i : ℕ) * n ^ i : ℤ) else 0 := fun i ↦ by
      have hcast : ((n - 1).choose i : Polynomial ℤ) = Polynomial.C ((n - 1).choose i : ℤ) := by
        simp
      rw [one_pow, mul_one, mul_pow, ← Polynomial.C_pow, hcast, mul_right_comm, ← Polynomial.C_mul,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; split_ifs <;> simp [mul_comm]
    simp_rw [hterm]
    have hmem : m ∈ Finset.range (n - 1 + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hm)
    simp only [Finset.sum_ite_eq, hmem, ↓reduceIte]
  exact hlhs.symm.trans (hcoeff.trans hrhs)

/-- Cayley count of `(|V| - 2)`-edge (two-component) spanning in-forests of the complete loopless
directed graph on `V` (`2 ≤ |V|`): `(|V| - 1) * |V| ^ (|V| - 2)`. -/
theorem inForestWeightSum_completeLooplessDigraph_sub_two (V : Type*) [Fintype V] [DecidableEq V]
    (hV : 2 ≤ Fintype.card V) :
    (completeLooplessDigraph V).inForestWeightSum (fun _ ↦ (1 : ℤ)) (Fintype.card V - 2) =
      ((Fintype.card V - 1 : ℕ) * Fintype.card V ^ (Fintype.card V - 2) : ℤ) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  rw [inForestWeightSum_completeLooplessDigraph_one V (by omega),
    ← Nat.choose_symm (by omega : Fintype.card V - 2 ≤ Fintype.card V - 1),
    show Fintype.card V - 1 - (Fintype.card V - 2) = 1 by omega, Nat.choose_one_right]

/-- Concrete witness on `Fin 2`: single directed edge `0 → 1` of weight `2` at `α = 1`, verifying
`inForestDim = 1`, `det (1 + L) = 3`, and `(1 + L)⁻¹ 0 = ![1/3, 2/3]`. -/
theorem witness_inForest_fin_two :
    let G : DirectedMultigraph (Fin 2) Unit := ⟨fun _ ↦ 0, fun _ ↦ 1⟩
    let w : Unit → ℝ := fun _ ↦ 2
    G.inForestDim = 1 ∧
      (1 + (1 : ℝ) • G.outLaplacianMatrix w).det = 3 ∧
      (1 + (1 : ℝ) • G.outLaplacianMatrix w)⁻¹ 0 0 = 1 / 3 ∧
      (1 + (1 : ℝ) • G.outLaplacianMatrix w)⁻¹ 0 1 = 2 / 3 := by
  intro G w
  have harb : G.IsInArborescence 1 {()} := by
    rw [G.isInArborescence_iff_card_and_reaches 1 {()}]
    refine ⟨rfl, fun v ↦ ?_⟩
    fin_cases v
    · exact ReachesIn.single (G := G) (Finset.mem_singleton_self ())
    · exact ReachesIn.refl G {()} 1
  have hdim : G.inForestDim = 1 :=
    G.exists_isInArborescence_iff_inForestDim_eq_one.mp ⟨1, {()}, harb⟩
  have hFor1 : ∀ F : Finset Unit, (G.IsInForest F ∧ F.card = 1) ↔ F = {()} := fun F ↦
    ⟨fun ⟨_, hc⟩ ↦ by obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp hc; cases e; rfl,
      fun h ↦ h ▸ ⟨harb.isInForest, rfl⟩⟩
  have hw1 : G.inForestWeightSum w 1 = 2 := by
    rw [inForestWeightSum_def]
    have hf : @Finset.filter _ (fun F : Finset Unit ↦ G.IsInForest F ∧ F.card = 1)
        (Classical.decPred _) Finset.univ = {{()}} := by ext F; simp [hFor1]
    rw [hf, Finset.sum_singleton, Finset.prod_singleton]
  have hr00_1 : G.rootedInForestWeightSum w 1 0 0 = 0 := by
    rw [rootedInForestWeightSum_def]
    refine Finset.sum_eq_zero fun F hF ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hF
    cases (hFor1 F).mp ⟨hF.1.1, hF.2⟩
    exact absurd rfl (hF.1.2.1 () (Finset.mem_singleton_self ()))
  have hr01_1 : G.rootedInForestWeightSum w 1 0 1 = 2 := by
    have hsum := G.sum_rootedInForestWeightSum w 1 0
    rw [Fin.sum_univ_two, hr00_1, zero_add, hw1] at hsum; exact hsum
  refine ⟨hdim, ?_, ?_, ?_⟩
  · rw [G.det_one_add_smul_outLaplacianMatrix w 1, hdim]
    norm_num [Finset.sum_range_succ, G.inForestWeightSum_zero w, hw1]
  · rw [G.inv_one_add_smul_outLaplacianMatrix_apply zero_le_one (fun _ ↦ by norm_num) 0 0, hdim]
    norm_num [Finset.sum_range_succ, G.rootedInForestWeightSum_zero w 0 0,
      G.inForestWeightSum_zero w, hr00_1, hw1]
  · rw [G.inv_one_add_smul_outLaplacianMatrix_apply zero_le_one (fun _ ↦ by norm_num) 0 1, hdim]
    norm_num [Finset.sum_range_succ, G.rootedInForestWeightSum_zero w 0 1,
      G.inForestWeightSum_zero w, hr01_1, hw1]

/-- Concrete witness on `Fin 3`: complete loopless digraph has `6` two-tree spanning in-forests,
`9` spanning in-arborescences, and `det (1 + 2 • L) = 49`. -/
theorem witness_completeLooplessDigraph_fin_three :
    let G := completeLooplessDigraph (Fin 3)
    G.inForestWeightSum (fun _ ↦ (1 : ℤ)) 1 = 6 ∧
      G.inForestWeightSum (fun _ ↦ (1 : ℤ)) 2 = 9 ∧
      (1 + (2 : ℤ) • G.outLaplacianMatrix (fun _ ↦ (1 : ℤ))).det = 49 := by
  dsimp only; refine ⟨?_, ?_, ?_⟩
  · simpa using inForestWeightSum_completeLooplessDigraph_sub_two (Fin 3) (by decide)
  · rw [inForestWeightSum_completeLooplessDigraph_one (Fin 3) (m := 2) (by decide)]
    norm_num [Nat.choose]
  · rw [det_one_add_smul_outLaplacianMatrix_completeLooplessDigraph (Fin 3) (2 : ℤ)]; norm_num

end CompleteDigraph

end DirectedMultigraph
