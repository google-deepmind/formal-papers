module

public import PaperLib.Optimization.GameTheory.Basic
public import PaperLib.Topology.Semicontinuity.TransferContinuity

import Mathlib.Order.Zorn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Iterated Strict Dominance and Dufwenberg–Stegeman Uniqueness

Iterated elimination of strictly dominated pure strategies in strategic-form games over player
indices `ι`, strategy spaces `X : ι → Type*`, and preordered or real-valued payoffs
`u : ι → (∀ j, X j) → β`:

- **Dominance over opponent subsets**: `StrictDominatesRel` and `WeaklyDominatesRel`, order
  calculus, equilibrium exclusions, and bridges to `StrictlyDominatesOn` and `IsNashEquilibriumOn`.
- **Pure-strategy reductions**: `IsPureReduction`, `IsFastPureReduction`, `fastPureReduction`,
  `IsIteratedPureReduction`, `IsMaximalPureReduction`, `IsGKZReduction`, and survival of
  undominated strategies (`mem_of_isIteratedPureReduction_of_not_strictDominatesRel`).
- **Dufwenberg–Stegeman lemma & uniqueness**: without $T_2$, compact own-upper-pseudocontinuous
  and own-upper-semicontinuous games admit maximal dominators, satisfy the Gilboa–Kalai–Zemel
  reduction property, and have unique nonempty maximal reductions
  (`IsMaximalPureReduction.eq_of_nonempty_of_isUpperPseudocontinuousOn`).
- **Compact continuous games**: `fastPureReductionSeq` preserves compactness/nonemptiness and yields
  `existsUnique_isMaximalPureReduction_of_continuousOn` without $T_2$.
- **Witnesses**: Prisoner's Dilemma and discontinuous `morganScalzoDomPayoff` on `[0, 1]^2`.

## Main declarations

- `GameTheory.StrictDominatesRel`, `GameTheory.WeaklyDominatesRel`,
  `GameTheory.strictDominatesRel_iff_strictlyDominatesOn`
- `GameTheory.IsPureReduction`, `GameTheory.IsFastPureReduction`, `GameTheory.fastPureReduction`,
  `GameTheory.IsIteratedPureReduction`, `GameTheory.IsMaximalPureReduction`,
  `GameTheory.IsGKZReduction`,
  `GameTheory.mem_of_isIteratedPureReduction_of_not_strictDominatesRel`
- `GameTheory.IsCompact.exists_mem_maximal_strictDominatesRel_of_isUpperPseudocontinuousOn`,
  `GameTheory.IsCompact.exists_mem_maximal_strictDominatesRel_of_upperSemicontinuousOn`,
  `GameTheory.IsCompact.isGKZReduction_of_isIteratedPureReduction_of_isUpperPseudocontinuousOn`,
  `GameTheory.IsMaximalPureReduction.eq_of_nonempty_of_isUpperPseudocontinuousOn`,
  `GameTheory.IsMaximalPureReduction.eq_of_nonempty_of_upperSemicontinuousOn`
- `GameTheory.fastPureReductionSeq`,
  `GameTheory.IsCompact.isCompact_fastPureReduction_of_continuousOn`,
  `GameTheory.IsCompact.nonempty_fastPureReduction_of_continuousOn`,
  `GameTheory.exists_isMaximalPureReduction_of_continuousOn`,
  `GameTheory.existsUnique_isMaximalPureReduction_of_continuousOn`
- `GameTheory.existsUnique_isMaximalPureReduction_prisonersDilemma`,
  `GameTheory.morganScalzoDomPayoff`,
  `GameTheory.existsUnique_isMaximalPureReduction_morganScalzoDomPayoff`

## References

* Monica Patriche, *On the maximal reduction of games*, arXiv:1303.6991 (2013) (source licensed
  under CC BY 3.0).
-/

@[expose] public section

namespace GameTheory

open Topology

/-! ### 1. Strict and weak dominance relations over opponent subsets -/

section DominanceRelations

variable {ι : Type*} {X : ι → Type*} {β : Type*} [DecidableEq ι] [Preorder β]

/-- Strategy $y \in X_i$ strictly dominates $x \in X_i$ for player $i$ relative to opponent
subsets $(H_j)_{j \ne i}$. -/
def StrictDominatesRel (H : ∀ i, Set (X i)) (u : ι → (∀ j, X j) → β) (i : ι) (y x : X i) : Prop :=
  (∀ j, j ≠ i → (H j).Nonempty) ∧
    ∀ s : ∀ j, X j, (∀ j, j ≠ i → s j ∈ H j) →
      u i (Function.update s i x) < u i (Function.update s i y)

/-- Definitional equality for `StrictDominatesRel`. -/
theorem strictDominatesRel_def (H : ∀ i, Set (X i)) (u : ι → (∀ j, X j) → β) (i : ι) (y x : X i) :
    StrictDominatesRel H u i y x = ((∀ j, j ≠ i → (H j).Nonempty) ∧
      ∀ s : ∀ j, X j, (∀ j, j ≠ i → s j ∈ H j) →
        u i (Function.update s i x) < u i (Function.update s i y)) := rfl

/-- Logical characterization of `StrictDominatesRel`. -/
@[simp, grind =] theorem strictDominatesRel_iff {H : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → β}
    {i : ι} {y x : X i} : StrictDominatesRel H u i y x ↔ (∀ j, j ≠ i → (H j).Nonempty) ∧
      ∀ s : ∀ j, X j, (∀ j, j ≠ i → s j ∈ H j) →
        u i (Function.update s i x) < u i (Function.update s i y) := Iff.rfl

/-- Opponent nonemptiness extracted from `StrictDominatesRel`. -/
theorem StrictDominatesRel.nonempty_opp {H : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → β} {i : ι}
    {y x : X i} (h : StrictDominatesRel H u i y x) {j : ι} (hj : j ≠ i) : (H j).Nonempty := h.1 j hj

/-- Strict payoff inequality extracted from `StrictDominatesRel`. -/
theorem StrictDominatesRel.lt_of_mem {H : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → β} {i : ι}
    {y x : X i} (h : StrictDominatesRel H u i y x) {s : ∀ j, X j} (hs : ∀ j, j ≠ i → s j ∈ H j) :
    u i (Function.update s i x) < u i (Function.update s i y) := h.2 s hs

/-- Strategy $y \in X_i$ weakly dominates $x \in X_i$ for player $i$ relative to $(H_j)_{j \ne i}$.
-/
def WeaklyDominatesRel (H : ∀ i, Set (X i)) (u : ι → (∀ j, X j) → β) (i : ι) (y x : X i) : Prop :=
  ∀ s : ∀ j, X j, (∀ j, j ≠ i → s j ∈ H j) →
    u i (Function.update s i x) ≤ u i (Function.update s i y)

/-- Definitional equality for `WeaklyDominatesRel`. -/
theorem weaklyDominatesRel_def (H : ∀ i, Set (X i)) (u : ι → (∀ j, X j) → β) (i : ι) (y x : X i) :
    WeaklyDominatesRel H u i y x = (∀ s : ∀ j, X j, (∀ j, j ≠ i → s j ∈ H j) →
      u i (Function.update s i x) ≤ u i (Function.update s i y)) := rfl

/-- Logical characterization of `WeaklyDominatesRel`. -/
@[simp, grind =] theorem weaklyDominatesRel_iff {H : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → β}
    {i : ι} {y x : X i} : WeaklyDominatesRel H u i y x ↔ ∀ s : ∀ j, X j, (∀ j, j ≠ i → s j ∈ H j) →
      u i (Function.update s i x) ≤ u i (Function.update s i y) := Iff.rfl

/-- Weak payoff inequality extracted from `WeaklyDominatesRel`. -/
theorem WeaklyDominatesRel.le_of_mem {H : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → β} {i : ι}
    {y x : X i} (h : WeaklyDominatesRel H u i y x) {s : ∀ j, X j} (hs : ∀ j, j ≠ i → s j ∈ H j) :
    u i (Function.update s i x) ≤ u i (Function.update s i y) := h s hs

/-- `StrictDominatesRel` implies `StrictlyDominatesOn` when $y, x \in H_i$. -/
theorem StrictDominatesRel.strictlyDominatesOn {H : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → β}
    {i : ι} {y x : X i} (h : StrictDominatesRel H u i y x) (hy : y ∈ H i) (hx : x ∈ H i) :
    StrictlyDominatesOn H u i y x :=
  strictlyDominatesOn_iff.mpr ⟨hy, hx, fun _ hs ↦ h.lt_of_mem fun j _ ↦ hs j trivial⟩

/-- `StrictlyDominatesOn` implies `StrictDominatesRel` when opponent sets are nonempty. -/
theorem StrictlyDominatesOn.strictDominatesRel {H : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → β}
    {i : ι} {y x : X i} (h : StrictlyDominatesOn H u i y x) (hne : ∀ j, j ≠ i → (H j).Nonempty) :
    StrictDominatesRel H u i y x := by
  rw [strictlyDominatesOn_iff] at h; refine ⟨hne, fun s hs ↦ ?_⟩
  have hs' : Function.update s i y ∈ Set.pi Set.univ H := fun j _ ↦ by
    by_cases hji : j = i
    · subst hji; simpa only [Function.update_self] using h.1
    · simpa only [Function.update_of_ne hji] using hs j hji
  simpa only [Function.update_idem] using h.2.2 (Function.update s i y) hs'

/-- Equivalence between `StrictDominatesRel` and `StrictlyDominatesOn`. -/
theorem strictDominatesRel_iff_strictlyDominatesOn {H : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → β}
    {i : ι} {y x : X i} (hy : y ∈ H i) (hx : x ∈ H i) (hne : ∀ j, j ≠ i → (H j).Nonempty) :
    StrictDominatesRel H u i y x ↔ StrictlyDominatesOn H u i y x :=
  ⟨fun h ↦ h.strictlyDominatesOn hy hx, fun h ↦ h.strictDominatesRel hne⟩

omit [DecidableEq ι] [Preorder β] in
private lemma exists_opp_mem {H : ∀ i, Set (X i)} {i : ι} (x₀ : X i)
    (hne : ∀ j, j ≠ i → (H j).Nonempty) : ∃ s : ∀ j, X j, ∀ j, j ≠ i → s j ∈ H j := by
  classical
  refine ⟨fun j ↦ if h : j = i then h ▸ x₀ else (hne j h).choose, fun j hj ↦ ?_⟩
  dsimp only; split_ifs with h
  · exact (hj h).elim
  · exact (hne j hj).choose_spec

/-- `StrictDominatesRel` is irreflexive. -/
theorem StrictDominatesRel.irrefl {H : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → β} {i : ι}
    {x : X i} : ¬ StrictDominatesRel H u i x x := fun h ↦
  let ⟨_, hs⟩ := exists_opp_mem x h.1; lt_irrefl _ (h.lt_of_mem hs)

/-- `StrictDominatesRel` is asymmetric. -/
theorem StrictDominatesRel.asymm {H : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → β} {i : ι} {y x : X i}
    (h : StrictDominatesRel H u i y x) : ¬ StrictDominatesRel H u i x y := fun h' ↦
  let ⟨_, hs⟩ := exists_opp_mem x h.1; lt_asymm (h.lt_of_mem hs) (h'.lt_of_mem hs)

/-- `StrictDominatesRel` is transitive. -/
theorem StrictDominatesRel.trans {H : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → β} {i : ι}
    {z y x : X i} (hzy : StrictDominatesRel H u i z y) (hyx : StrictDominatesRel H u i y x) :
    StrictDominatesRel H u i z x := ⟨hzy.1, fun _ hs ↦ (hyx.lt_of_mem hs).trans (hzy.lt_of_mem hs)⟩

/-- Strict dominance relative to $H$ implies weak dominance relative to $H$. -/
theorem StrictDominatesRel.weaklyDominatesRel {H : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → β}
    {i : ι} {y x : X i} (h : StrictDominatesRel H u i y x) : WeaklyDominatesRel H u i y x :=
  fun _ hs ↦ (h.lt_of_mem hs).le

/-- `WeaklyDominatesRel` is reflexive. -/
theorem WeaklyDominatesRel.refl {H : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → β} {i : ι} {x : X i} :
    WeaklyDominatesRel H u i x x := fun _ _ ↦ le_rfl

/-- `WeaklyDominatesRel` is transitive. -/
theorem WeaklyDominatesRel.trans {H : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → β} {i : ι}
    {z y x : X i} (hzy : WeaklyDominatesRel H u i z y) (hyx : WeaklyDominatesRel H u i y x) :
    WeaklyDominatesRel H u i z x := fun _ hs ↦ (hyx.le_of_mem hs).trans (hzy.le_of_mem hs)

/-- Strict dominance followed by weak dominance yields strict dominance. -/
theorem StrictDominatesRel.trans_weakly {H : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → β} {i : ι}
    {z y x : X i} (hzy : StrictDominatesRel H u i z y) (hyx : WeaklyDominatesRel H u i y x) :
    StrictDominatesRel H u i z x :=
  ⟨hzy.1, fun _ hs ↦ (hyx.le_of_mem hs).trans_lt (hzy.lt_of_mem hs)⟩

/-- Weak dominance followed by strict dominance yields strict dominance. -/
theorem WeaklyDominatesRel.trans_strict {H : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → β} {i : ι}
    {z y x : X i} (hzy : WeaklyDominatesRel H u i z y) (hyx : StrictDominatesRel H u i y x) :
    StrictDominatesRel H u i z x :=
  ⟨hyx.1, fun _ hs ↦ (hyx.lt_of_mem hs).trans_le (hzy.le_of_mem hs)⟩

/-- `StrictDominatesRel` is antitone in $H$ when $H'_{-i}$ is nonempty. -/
theorem StrictDominatesRel.mono {H H' : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → β} {i : ι}
    {y x : X i} (h : StrictDominatesRel H u i y x) (hsub : ∀ j, j ≠ i → H' j ⊆ H j)
    (hne : ∀ j, j ≠ i → (H' j).Nonempty) : StrictDominatesRel H' u i y x :=
  ⟨hne, fun _ hs ↦ h.lt_of_mem fun j hj ↦ hsub j hj (hs j hj)⟩

/-- `WeaklyDominatesRel` is antitone in $H$. -/
theorem WeaklyDominatesRel.mono {H H' : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → β} {i : ι}
    {y x : X i} (h : WeaklyDominatesRel H u i y x) (hsub : ∀ j, j ≠ i → H' j ⊆ H j) :
    WeaklyDominatesRel H' u i y x := fun _ hs ↦ h.le_of_mem fun j hj ↦ hsub j hj (hs j hj)

/-- A strictly dominated strategy is never a constrained best response on $H$. -/
theorem StrictDominatesRel.not_isBestResponseOn {H : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → β}
    {i : ι} {s : ∀ j, X j} {y x : X i} (hdom : StrictDominatesRel H u i y x) (hy : y ∈ H i)
    (hs : ∀ j, j ≠ i → s j ∈ H j) : ¬ IsBestResponseOn H u i s x := fun hbr ↦
  not_lt_of_ge ((isBestResponseOn_iff.mp hbr).2 y hy) (hdom.lt_of_mem hs)

/-- No constrained pure Nash equilibrium on $H$ plays a strictly dominated strategy. -/
theorem StrictDominatesRel.ne_of_isNashEquilibriumOn {H : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → β}
    {i : ι} {s : ∀ j, X j} {y x : X i} (hdom : StrictDominatesRel H u i y x) (hy : y ∈ H i)
    (hne : IsNashEquilibriumOn H u s) : s i ≠ x := fun hsx ↦
  hdom.not_isBestResponseOn hy (fun j _ ↦ hne.mem j)
    (hsx ▸ isNashEquilibriumOn_iff_forall_isBestResponseOn.mp hne i)

end DominanceRelations

/-! ### 2. Pure strategy reductions -/

section PureStrategyReductions

variable {ι : Type*} {X : ι → Type*} {β : Type*} [DecidableEq ι] [Preorder β]

/-- Dufwenberg–Stegeman pure reduction $G \to H$. -/
def IsPureReduction (u : ι → (∀ j, X j) → β) (G H : ∀ i, Set (X i)) : Prop :=
  (∀ i, H i ⊆ G i) ∧ ∀ i, ∀ x ∈ G i, x ∉ H i → ∃ y ∈ G i, StrictDominatesRel G u i y x

/-- Definitional equality for `IsPureReduction`. -/
theorem isPureReduction_def (u : ι → (∀ j, X j) → β) (G H : ∀ i, Set (X i)) :
    IsPureReduction u G H = ((∀ i, H i ⊆ G i) ∧
      ∀ i, ∀ x ∈ G i, x ∉ H i → ∃ y ∈ G i, StrictDominatesRel G u i y x) := rfl

/-- Logical characterization of `IsPureReduction`. -/
@[simp, grind =] theorem isPureReduction_iff {u : ι → (∀ j, X j) → β} {G H : ∀ i, Set (X i)} :
    IsPureReduction u G H ↔ (∀ i, H i ⊆ G i) ∧
      ∀ i, ∀ x ∈ G i, x ∉ H i → ∃ y ∈ G i, StrictDominatesRel G u i y x := Iff.rfl

/-- Reflexivity of `IsPureReduction` ($G \to G$). -/
theorem IsPureReduction.refl (u : ι → (∀ j, X j) → β) (G : ∀ i, Set (X i)) :
    IsPureReduction u G G := ⟨fun _ ↦ Set.Subset.rfl, fun _ _ hx hnx ↦ (hnx hx).elim⟩

/-- Coordinatewise inclusion $H_i \subseteq G_i$ from `IsPureReduction u G H`. -/
theorem IsPureReduction.subset {u : ι → (∀ j, X j) → β} {G H : ∀ i, Set (X i)}
    (h : IsPureReduction u G H) (i : ι) : H i ⊆ G i := h.1 i

/-- Constrained pure Nash equilibria on $G$ remain equilibria on any pure reduction $H$. -/
theorem IsPureReduction.isNashEquilibriumOn {u : ι → (∀ j, X j) → β} {G H : ∀ i, Set (X i)}
    {s : ∀ j, X j} (h : IsPureReduction u G H) (hne : IsNashEquilibriumOn G u s) :
    IsNashEquilibriumOn H u s := by
  rw [isNashEquilibriumOn_iff] at hne ⊢
  refine ⟨fun i ↦ by_contra fun hns ↦ ?_, fun i y hy ↦ hne.2 i y (h.subset i hy)⟩
  obtain ⟨y, hyG, hdom⟩ := h.2 i (s i) (hne.1 i) hns
  exact hdom.ne_of_isNashEquilibriumOn hyG (isNashEquilibriumOn_iff.mpr hne) rfl

/-- Fast pure reduction: $G \to H$ deleting every strategy strictly dominated relative to $G$. -/
def IsFastPureReduction (u : ι → (∀ j, X j) → β) (G H : ∀ i, Set (X i)) : Prop :=
  IsPureReduction u G H ∧ ∀ i, ∀ y ∈ G i, ∀ x ∈ G i, StrictDominatesRel G u i y x → x ∉ H i

/-- Definitional equality for `IsFastPureReduction`. -/
theorem isFastPureReduction_def (u : ι → (∀ j, X j) → β) (G H : ∀ i, Set (X i)) :
    IsFastPureReduction u G H = (IsPureReduction u G H ∧
      ∀ i, ∀ y ∈ G i, ∀ x ∈ G i, StrictDominatesRel G u i y x → x ∉ H i) := rfl

/-- Logical characterization of `IsFastPureReduction`. -/
@[simp, grind =] theorem isFastPureReduction_iff {u : ι → (∀ j, X j) → β} {G H : ∀ i, Set (X i)} :
    IsFastPureReduction u G H ↔ IsPureReduction u G H ∧
      ∀ i, ∀ y ∈ G i, ∀ x ∈ G i, StrictDominatesRel G u i y x → x ∉ H i := Iff.rfl

/-- Canonical one-step fast pure reduction deleting all strategies strictly dominated in $G$. -/
def fastPureReduction (u : ι → (∀ j, X j) → β) (G : ∀ i, Set (X i)) (i : ι) : Set (X i) :=
  {x ∈ G i | ¬ ∃ y ∈ G i, StrictDominatesRel G u i y x}

/-- Definitional equality for `fastPureReduction`. -/
theorem fastPureReduction_def (u : ι → (∀ j, X j) → β) (G : ∀ i, Set (X i)) (i : ι) :
    fastPureReduction u G i = {x ∈ G i | ¬ ∃ y ∈ G i, StrictDominatesRel G u i y x} := rfl

/-- Membership characterization for `fastPureReduction`. -/
@[simp, grind =] theorem mem_fastPureReduction_iff {u : ι → (∀ j, X j) → β} {G : ∀ i, Set (X i)}
    {i : ι} {x : X i} :
    x ∈ fastPureReduction u G i ↔ x ∈ G i ∧ ¬ ∃ y ∈ G i, StrictDominatesRel G u i y x := Iff.rfl

/-- `fastPureReduction u G i` is a subset of `G i`. -/
theorem fastPureReduction_subset (u : ι → (∀ j, X j) → β) (G : ∀ i, Set (X i)) (i : ι) :
    fastPureReduction u G i ⊆ G i := fun _ hx ↦ hx.1

/-- `fastPureReduction u G` satisfies `IsFastPureReduction u G`. -/
theorem isFastPureReduction_fastPureReduction (u : ι → (∀ j, X j) → β) (G : ∀ i, Set (X i)) :
    IsFastPureReduction u G (fastPureReduction u G) :=
  ⟨⟨fastPureReduction_subset u G, fun _ _ hx hnx ↦
      by rw [mem_fastPureReduction_iff] at hnx; push Not at hnx; exact hnx hx⟩,
    fun _ _ hy _ _ hdom hxmem ↦ hxmem.2 ⟨_, hy, hdom⟩⟩

/-- Any fast pure reduction of $G$ equals `fastPureReduction u G`. -/
theorem IsFastPureReduction.eq_fastPureReduction {u : ι → (∀ j, X j) → β} {G H : ∀ i, Set (X i)}
    (h : IsFastPureReduction u G H) : H = fastPureReduction u G :=
  funext fun i ↦ Set.ext fun x ↦ ⟨fun hx ↦ ⟨h.1.subset i hx,
    fun ⟨y, hy, hd⟩ ↦ h.2 i y hy x (h.1.subset i hx) hd hx⟩,
    fun ⟨hxG, hndom⟩ ↦ by_contra fun hnx ↦ hndom (h.1.2 i x hxG hnx)⟩

/-- Iterated pure reduction $G \to^* H$. -/
def IsIteratedPureReduction (u : ι → (∀ j, X j) → β) (G H : ∀ i, Set (X i)) : Prop :=
  ∃ A : ℕ → ∀ i, Set (X i),
    A 0 = G ∧ (∀ t, IsPureReduction u (A t) (A (t + 1))) ∧ ∀ i, H i = ⋂ t, A t i

/-- Definitional equality for `IsIteratedPureReduction`. -/
theorem isIteratedPureReduction_def (u : ι → (∀ j, X j) → β) (G H : ∀ i, Set (X i)) :
    IsIteratedPureReduction u G H = (∃ A : ℕ → ∀ i, Set (X i),
      A 0 = G ∧ (∀ t, IsPureReduction u (A t) (A (t + 1))) ∧ ∀ i, H i = ⋂ t, A t i) := rfl

/-- Logical characterization of `IsIteratedPureReduction`. -/
@[grind =] theorem isIteratedPureReduction_iff {u : ι → (∀ j, X j) → β} {G H : ∀ i, Set (X i)} :
    IsIteratedPureReduction u G H ↔ ∃ A : ℕ → ∀ i, Set (X i),
      A 0 = G ∧ (∀ t, IsPureReduction u (A t) (A (t + 1))) ∧ ∀ i, H i = ⋂ t, A t i := Iff.rfl

private lemma iteratedPureReduction_stage_subset {u : ι → (∀ j, X j) → β}
    {G : ∀ i, Set (X i)} {A : ℕ → ∀ i, Set (X i)} (hA0 : A 0 = G)
    (hAstep : ∀ t, IsPureReduction u (A t) (A (t + 1))) (t : ℕ) (j : ι) : A t j ⊆ G j := by
  induction t with | zero => rw [hA0] | succ t ih => exact ((hAstep t).subset j).trans ih

private lemma oneStep_reduction_seq {u : ι → (∀ j, X j) → β} {G H : ∀ i, Set (X i)}
    (h : IsPureReduction u G H) :
    (∀ t, IsPureReduction u (if t = 0 then G else H) (if t + 1 = 0 then G else H)) ∧
      ∀ i, H i = ⋂ t, (if t = 0 then G else H) i :=
  ⟨fun t ↦ by cases t <;> simpa only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero,
      and_false] using (by first | exact h | exact IsPureReduction.refl u H),
    fun i ↦ Set.Subset.antisymm (fun x hx ↦ Set.mem_iInter.mpr fun t ↦ by
      cases t <;> [simpa only [↓reduceIte] using h.subset i hx;
        simpa only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] using hx])
      (Set.iInter_subset (fun t ↦ (if t = 0 then G else H) i) 1)⟩

/-- Reflexivity of iterated pure reduction ($G \to^* G$). -/
theorem IsIteratedPureReduction.refl (u : ι → (∀ j, X j) → β) (G : ∀ i, Set (X i)) :
    IsIteratedPureReduction u G G :=
  ⟨fun _ ↦ G, rfl, fun _ ↦ IsPureReduction.refl u G, fun i ↦ (Set.iInter_const (G i)).symm⟩

/-- Coordinatewise inclusion $H_i \subseteq G_i$ for $G \to^* H$. -/
theorem IsIteratedPureReduction.subset {u : ι → (∀ j, X j) → β} {G H : ∀ i, Set (X i)}
    (h : IsIteratedPureReduction u G H) (i : ι) : H i ⊆ G i :=
  let ⟨A, hA0, _, hAi⟩ := h; hAi i ▸ hA0 ▸ Set.iInter_subset (fun t ↦ A t i) 0

/-- Every one-step pure reduction $G \to H$ is an iterated pure reduction $G \to^* H$. -/
theorem IsIteratedPureReduction.of_isPureReduction {u : ι → (∀ j, X j) → β} {G H : ∀ i, Set (X i)}
    (h : IsPureReduction u G H) : IsIteratedPureReduction u G H :=
  ⟨fun t ↦ if t = 0 then G else H, rfl, (oneStep_reduction_seq h).1, (oneStep_reduction_seq h).2⟩

/-- Prepending $G \to H$ to $H \to^* K$ yields $G \to^* K$. -/
theorem IsIteratedPureReduction.of_isPureReduction_trans {u : ι → (∀ j, X j) → β}
    {G H K : ∀ i, Set (X i)} (hGH : IsPureReduction u G H) (hHK : IsIteratedPureReduction u H K) :
    IsIteratedPureReduction u G K := by
  have hHKsub := hHK.subset; obtain ⟨A, hA0, hAstep, hAi⟩ := hHK
  let B : ℕ → ∀ i, Set (X i) := fun t ↦ match t with | 0 => G | n + 1 => A n
  refine ⟨B, rfl, fun t ↦ ?_, fun i ↦ Set.Subset.antisymm (Set.subset_iInter fun t ↦ ?_)
    fun x hx ↦ hAi i ▸ Set.mem_iInter.mpr fun n ↦ Set.mem_iInter.mp hx (n + 1)⟩
  · cases t with | zero => simpa only [B, hA0] using hGH | succ n => exact hAstep n
  · cases t with
    | zero => exact (hHKsub i).trans (hGH.subset i)
    | succ n => exact hAi i ▸ Set.iInter_subset (fun m ↦ A m i) n

/-- Constrained pure Nash equilibria on $G$ persist on any iterated pure reduction $H$. -/
theorem IsIteratedPureReduction.isNashEquilibriumOn {u : ι → (∀ j, X j) → β}
    {G H : ∀ i, Set (X i)} {s : ∀ j, X j} (h : IsIteratedPureReduction u G H)
    (hne : IsNashEquilibriumOn G u s) : IsNashEquilibriumOn H u s := by
  have hsub := h.subset; obtain ⟨A, hA0, hAstep, hAi⟩ := h
  have hAt : ∀ t, IsNashEquilibriumOn (A t) u s := fun t ↦ by
    induction t with
    | zero => exact hA0 ▸ hne
    | succ t ih => exact (hAstep t).isNashEquilibriumOn ih
  rw [isNashEquilibriumOn_iff]
  exact ⟨fun i ↦ hAi i ▸ Set.mem_iInter.mpr fun t ↦ (hAt t).mem i,
    fun i y hy ↦ (isNashEquilibriumOn_iff.mp hne).2 i y (hsub i hy)⟩

/-- Maximal iterated pure reduction: $G \to^* H$ and no nontrivial $H \to H'$ exists. -/
def IsMaximalPureReduction (u : ι → (∀ j, X j) → β) (G H : ∀ i, Set (X i)) : Prop :=
  IsIteratedPureReduction u G H ∧ ∀ H', IsPureReduction u H H' → H' = H

/-- Definitional equality for `IsMaximalPureReduction`. -/
theorem isMaximalPureReduction_def (u : ι → (∀ j, X j) → β) (G H : ∀ i, Set (X i)) :
    IsMaximalPureReduction u G H =
      (IsIteratedPureReduction u G H ∧ ∀ H', IsPureReduction u H H' → H' = H) := rfl

/-- Logical characterization of `IsMaximalPureReduction`. -/
@[grind =] theorem isMaximalPureReduction_iff {u : ι → (∀ j, X j) → β} {G H : ∀ i, Set (X i)} :
    IsMaximalPureReduction u G H ↔
      IsIteratedPureReduction u G H ∧ ∀ H', IsPureReduction u H H' → H' = H := Iff.rfl

/-- No strategy in a maximal reduction $H$ is strictly dominated relative to $H$ by $y \in H_i$. -/
theorem IsMaximalPureReduction.not_strictDominatesRel {u : ι → (∀ j, X j) → β}
    {G H : ∀ i, Set (X i)} (h : IsMaximalPureReduction u G H) {i : ι} {y x : X i}
    (hy : y ∈ H i) (hx : x ∈ H i) : ¬ StrictDominatesRel H u i y x := fun hdom ↦ by
  let H' := Function.update H i (H i \ {x})
  have hred : IsPureReduction u H H' := ⟨fun j ↦ by
    by_cases hji : j = i
    · subst hji; simp only [H', Function.update_self, Set.sdiff_subset]
    · simp only [H', Function.update_of_ne hji, Set.Subset.rfl], fun j z hz hnz ↦ by
    by_cases hji : j = i
    · subst hji; simp only [H', Function.update_self, Set.mem_sdiff, Set.mem_singleton_iff,
        not_and, not_not] at hnz; exact ⟨y, hy, (hnz hz) ▸ hdom⟩
    · simp only [H', Function.update_of_ne hji] at hnz; exact (hnz hz).elim⟩
  have hmem : x ∈ H' i := (h.2 H' hred) ▸ hx
  simp only [H', Function.update_self, Set.mem_sdiff, Set.mem_singleton_iff, not_true_eq_false,
    and_false] at hmem

/-- Maximal iterated pure reductions are characterized by absence of internal strict dominance. -/
theorem isMaximalPureReduction_iff_no_strictDominatesRel {u : ι → (∀ j, X j) → β}
    {G H : ∀ i, Set (X i)} : IsMaximalPureReduction u G H ↔ IsIteratedPureReduction u G H ∧
      ∀ i, ∀ y ∈ H i, ∀ x ∈ H i, ¬ StrictDominatesRel H u i y x :=
  ⟨fun h ↦ ⟨h.1, fun _ _ hy _ hx ↦ h.not_strictDominatesRel hy hx⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ hred ↦ funext fun i ↦ Set.Subset.antisymm (hred.subset i)
      fun x hx ↦ by_contra fun hnx ↦ let ⟨y, hy, hd⟩ := hred.2 i x hx hnx; h2 i y hy x hx hd⟩⟩

/-- A maximal iterated pure reduction is a fixed point of `fastPureReduction u`. -/
theorem IsMaximalPureReduction.eq_fastPureReduction {u : ι → (∀ j, X j) → β}
    {G H : ∀ i, Set (X i)} (h : IsMaximalPureReduction u G H) : fastPureReduction u H = H :=
  funext fun i ↦ Set.Subset.antisymm (fastPureReduction_subset u H i)
    fun _ hx ↦ ⟨hx, fun ⟨_, hy, hdom⟩ ↦ h.not_strictDominatesRel hy hx hdom⟩

/-- Gilboa–Kalai–Zemel reduction $G \Rightarrow H$. -/
def IsGKZReduction (u : ι → (∀ j, X j) → β) (G H : ∀ i, Set (X i)) : Prop :=
  (∀ i, H i ⊆ G i) ∧ ∀ i, ∀ x ∈ G i, x ∉ H i → ∃ y ∈ H i, StrictDominatesRel H u i y x

/-- Definitional equality for `IsGKZReduction`. -/
theorem isGKZReduction_def (u : ι → (∀ j, X j) → β) (G H : ∀ i, Set (X i)) :
    IsGKZReduction u G H = ((∀ i, H i ⊆ G i) ∧
      ∀ i, ∀ x ∈ G i, x ∉ H i → ∃ y ∈ H i, StrictDominatesRel H u i y x) := rfl

/-- Logical characterization of `IsGKZReduction`. -/
@[simp, grind =] theorem isGKZReduction_iff {u : ι → (∀ j, X j) → β} {G H : ∀ i, Set (X i)} :
    IsGKZReduction u G H ↔ (∀ i, H i ⊆ G i) ∧
      ∀ i, ∀ x ∈ G i, x ∉ H i → ∃ y ∈ H i, StrictDominatesRel H u i y x := Iff.rfl

/-- Reflexivity of `IsGKZReduction` ($G \Rightarrow G$). -/
theorem IsGKZReduction.refl (u : ι → (∀ j, X j) → β) (G : ∀ i, Set (X i)) :
    IsGKZReduction u G G := ⟨fun _ ↦ Set.Subset.rfl, fun _ _ hx hnx ↦ (hnx hx).elim⟩

/-- Coordinatewise inclusion $H_i \subseteq G_i$ from `IsGKZReduction u G H`. -/
theorem IsGKZReduction.subset {u : ι → (∀ j, X j) → β} {G H : ∀ i, Set (X i)}
    (h : IsGKZReduction u G H) (i : ι) : H i ⊆ G i := h.1 i

/-- Constrained pure Nash equilibria on $H$ lift to $G$ whenever $G \Rightarrow H$. -/
theorem IsGKZReduction.isNashEquilibriumOn {u : ι → (∀ j, X j) → β} {G H : ∀ i, Set (X i)}
    {s : ∀ j, X j} (h : IsGKZReduction u G H) (hne : IsNashEquilibriumOn H u s) :
    IsNashEquilibriumOn G u s := by
  rw [isNashEquilibriumOn_iff] at hne ⊢
  refine ⟨fun i ↦ h.subset i (hne.1 i), fun i z hzG ↦ ?_⟩
  by_cases hzH : z ∈ H i
  · exact hne.2 i z hzH
  · obtain ⟨y, hyH, hdom⟩ := h.2 i z hzG hzH
    exact (hdom.lt_of_mem fun j _ ↦ hne.1 j).le.trans (hne.2 i y hyH)

/-- Any $z^* \in G_i$ undominated in $G_i$ relative to $H$ survives $G \to^* H$ when $H_{-i}$ is
nonempty. -/
theorem mem_of_isIteratedPureReduction_of_not_strictDominatesRel {G H : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → β} (hiter : IsIteratedPureReduction u G H) {i : ι}
    (hne : ∀ j, j ≠ i → (H j).Nonempty) {zStar : X i} (hzG : zStar ∈ G i)
    (hmax : ∀ z ∈ G i, ¬ StrictDominatesRel H u i z zStar) : zStar ∈ H i := by
  obtain ⟨A, hA0, hAstep, hAi⟩ := hiter
  have hmem_t : ∀ t, zStar ∈ A t i := fun t ↦ by
    induction t with
    | zero => simpa only [hA0] using hzG
    | succ t ih =>
      by_contra hnt; obtain ⟨z, hzAt, hzdom⟩ := (hAstep t).2 i zStar ih hnt
      exact hmax z (iteratedPureReduction_stage_subset hA0 hAstep t i hzAt)
        (hzdom.mono (fun j _ ↦ hAi j ▸ Set.iInter_subset (fun s ↦ A s j) t) hne)
  exact hAi i ▸ Set.mem_iInter.mpr hmem_t

end PureStrategyReductions

/-! ### 3. Dufwenberg–Stegeman lemma and uniqueness of maximal reductions -/

section DufwenbergStegemanLemma

variable {ι : Type*} {X : ι → Type*} {β : Type*} [DecidableEq ι]

private lemma directed_weaklyDominatesRel_of_chain [Preorder β] {H : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → β} {i : ι} {α Y : Type*} (val : α → X i) (C : Set α)
    (hC : IsChain (fun a b ↦ a = b ∨ StrictDominatesRel H u i (val b) (val a)) C)
    {F : C → Set Y} (hF_mono : ∀ ⦃c₁ c₂ : C⦄,
      WeaklyDominatesRel H u i (val c₂.val) (val c₁.val) → F c₂ ⊆ F c₁) :
    Directed (· ⊇ ·) F := fun c₁ c₂ ↦ by
  by_cases h12 : c₁ = c₂
  · subst h12; exact ⟨c₁, Set.Subset.rfl, Set.Subset.rfl⟩
  · rcases hC c₁.property c₂.property (fun h ↦ h12 (Subtype.ext h)) with (heq | h) | (heq | h)
    · exact ⟨c₂, hF_mono (heq ▸ WeaklyDominatesRel.refl), Set.Subset.rfl⟩
    · exact ⟨c₂, hF_mono h.weaklyDominatesRel, Set.Subset.rfl⟩
    · exact ⟨c₁, Set.Subset.rfl, hF_mono (heq ▸ WeaklyDominatesRel.refl)⟩
    · exact ⟨c₁, Set.Subset.rfl, hF_mono h.weaklyDominatesRel⟩

private lemma exists_maximal_strictDominatesRel_of_chain_inter [Preorder β] {G H : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → β} {i : ι} {y x : X i} (P : X i → Prop)
    (hstep : ∀ m ∈ G i, ∃ z₁ ∈ G i, WeaklyDominatesRel H u i z₁ m ∧ P z₁)
    (hchain : ∀ C : Set {z : X i // z ∈ G i ∧ WeaklyDominatesRel H u i z y ∧ P z},
      C.Nonempty → IsChain (fun a b ↦ a = b ∨ StrictDominatesRel H u i b.val a.val) C →
      ∃ m ∈ G i, ∀ c ∈ C, WeaklyDominatesRel H u i m c.val)
    (hy : y ∈ G i) (hdom : StrictDominatesRel H u i y x) :
    ∃ zStar ∈ G i, (∀ z ∈ G i, ¬ StrictDominatesRel H u i z zStar) ∧
      StrictDominatesRel H u i zStar x := by
  let S := {z : X i // z ∈ G i ∧ WeaklyDominatesRel H u i z y ∧ P z}
  let r : S → S → Prop := fun a b ↦ a = b ∨ StrictDominatesRel H u i b.val a.val
  have hr_trans : ∀ {a b c : S}, r a b → r b c → r a c := by
    rintro a b c (rfl | hba) (rfl | hcb)
    · exact Or.inl rfl
    · exact Or.inr hcb
    · exact Or.inr hba
    · exact Or.inr (hcb.trans hba)
  have hbounded : ∀ C : Set S, IsChain r C → ∃ ub : S, ∀ a ∈ C, r a ub := fun C hCchain ↦ by
    rcases C.eq_empty_or_nonempty with rfl | hCne
    · obtain ⟨z₀, hz₀G, hz₀y, hPz₀⟩ := hstep y hy
      exact ⟨⟨z₀, hz₀G, hz₀y, hPz₀⟩, fun _ ha ↦ ha.elim⟩
    · by_cases hmax : ∃ m ∈ C, ∀ a ∈ C, r a m
      · obtain ⟨m, _, hm⟩ := hmax; exact ⟨m, hm⟩
      · push Not at hmax
        obtain ⟨m, hmG, hmc⟩ := hchain C hCne hCchain
        obtain ⟨z₁, hz₁G, hz₁m, hPz₁⟩ := hstep m hmG; obtain ⟨c₀, hc₀⟩ := hCne
        refine ⟨⟨z₁, hz₁G, (hz₁m.trans (hmc c₀ hc₀)).trans c₀.property.2.1, hPz₁⟩, fun c hc ↦ ?_⟩
        obtain ⟨a, haC, hnac⟩ := hmax c hc; have hca_ne : c ≠ a := fun h ↦ hnac (Or.inl h.symm)
        have hca : StrictDominatesRel H u i a.val c.val := by
          rcases hCchain hc haC hca_ne with (rfl | h) | h <;>
            first | exact (hca_ne rfl).elim | exact h | exact (hnac h).elim
        exact Or.inr ((hz₁m.trans (hmc a haC)).trans_strict hca)
  obtain ⟨zStar, hzStar⟩ := exists_maximal_of_chains_bounded hbounded hr_trans
  refine ⟨zStar.val, zStar.property.1, fun z hzG hzdom ↦ ?_, zStar.property.2.1.trans_strict hdom⟩
  obtain ⟨w₀, hw₀G, hw₀z, hPw₀⟩ := hstep z hzG
  have hw₀Star : StrictDominatesRel H u i w₀ zStar.val := hw₀z.trans_strict hzdom
  rcases hzStar ⟨w₀, hw₀G, hw₀Star.weaklyDominatesRel.trans zStar.property.2.1, hPw₀⟩
      (Or.inr hw₀Star) with heq | hStarw
  · have hweq : w₀ = zStar.val := congrArg Subtype.val heq
    rw [hweq] at hw₀Star; exact StrictDominatesRel.irrefl hw₀Star
  · exact hw₀Star.asymm hStarw

private lemma isGKZReduction_of_iterated_lemma [Preorder β] {G H : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → β} (hiter : IsIteratedPureReduction u G H) (hne : ∀ j, (H j).Nonempty)
    (hlemma : ∀ i, ∀ y ∈ G i, ∀ x : X i, StrictDominatesRel H u i y x →
      ∃ zStar ∈ H i, (∀ z ∈ G i, ¬ StrictDominatesRel H u i z zStar) ∧
        StrictDominatesRel H u i zStar x) : IsGKZReduction u G H := by
  have hsub := hiter.subset; obtain ⟨A, hA0, hAstep, hAi⟩ := hiter
  refine ⟨hsub, fun i x hxG hxH ↦ ?_⟩
  have hex : ∃ t, x ∈ A t i ∧ x ∉ A (t + 1) i := by
    classical
    have hnex : ∃ t, x ∉ A t i := not_forall.mp fun hall ↦ hxH (hAi i ▸ Set.mem_iInter.mpr hall)
    let t₀ := Nat.find hnex; have ht₀_not : x ∉ A t₀ i := Nat.find_spec hnex
    cases h0 : t₀ with
    | zero => rw [h0, hA0] at ht₀_not; exact (ht₀_not hxG).elim
    | succ k => exact ⟨k, by_contra fun hk ↦ by have hle := Nat.find_min' hnex hk; omega,
        h0 ▸ ht₀_not⟩
  obtain ⟨t, hxAt, hxAt1⟩ := hex; obtain ⟨y, hyAt, hydom⟩ := (hAstep t).2 i x hxAt hxAt1
  obtain ⟨zStar, hzH, _, hzdom⟩ := hlemma i y
    (iteratedPureReduction_stage_subset hA0 hAstep t i hyAt) x
    (hydom.mono (fun j _ ↦ hAi j ▸ Set.iInter_subset (fun s ↦ A s j) t) fun j _ ↦ hne j)
  exact ⟨zStar, hzH, hzdom⟩

private lemma isClosed_weaklyDominatesRel_of_isUpperPseudocontinuousOn
    [∀ j, TopologicalSpace (X j)] {G H : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ} {i : ι}
    (hupc : ∀ s : ∀ j, X j, (∀ j, j ≠ i → s j ∈ H j) →
      IsUpperPseudocontinuousOn (fun z ↦ u i (Function.update s i z)) (G i))
    {z : X i} (hz : z ∈ G i) : IsClosed {w : ↥(G i) | WeaklyDominatesRel H u i w.val z} := by
  have hEq : {w : ↥(G i) | WeaklyDominatesRel H u i w.val z} =
      ⋂ s : {s : ∀ j, X j // ∀ j, j ≠ i → s j ∈ H j},
        {w : ↥(G i) | (G i).domRestrict (fun v ↦ u i (Function.update s.val i v)) ⟨z, hz⟩ ≤
          (G i).domRestrict (fun v ↦ u i (Function.update s.val i v)) w} := by
    ext w; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.domRestrict_apply,
      weaklyDominatesRel_iff, Subtype.forall]
  rw [hEq]
  exact isClosed_iInter fun s ↦ isUpperPseudocontinuous_iff_isClosed_le.mp
    (isUpperPseudocontinuous_domRestrict_iff.mpr (hupc s.val s.property)) ⟨z, hz⟩

/-- **Dufwenberg–Stegeman Lemma (own-upper-pseudocontinuous form)**: without $T_2$, for $G \to^* H$
of a compact own-upper-pseudocontinuous game, $y \in G_i$ strictly dominating $x$ yields an
undominated dominator $z^* \in H_i$ of $x$. -/
theorem IsCompact.exists_mem_maximal_strictDominatesRel_of_isUpperPseudocontinuousOn
    [∀ j, TopologicalSpace (X j)] {G H : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ} {i : ι}
    (hGi : IsCompact (G i))
    (hupc : ∀ s : ∀ j, X j, (∀ j, j ≠ i → s j ∈ H j) →
      IsUpperPseudocontinuousOn (fun z ↦ u i (Function.update s i z)) (G i))
    (hiter : IsIteratedPureReduction u G H) {y x : X i} (hy : y ∈ G i)
    (hdom : StrictDominatesRel H u i y x) :
    ∃ zStar ∈ H i, (∀ z ∈ G i, ¬ StrictDominatesRel H u i z zStar) ∧
      StrictDominatesRel H u i zStar x := by
  have hKc : CompactSpace ↥(G i) := isCompact_iff_compactSpace.mp hGi
  obtain ⟨zStar, hzG, hmax, hzdom⟩ := exists_maximal_strictDominatesRel_of_chain_inter
    (G := G) (H := H) (u := u) (fun _ ↦ True)
    (fun m hm ↦ ⟨m, hm, WeaklyDominatesRel.refl, trivial⟩) (fun C hCne hCchain ↦ by
      let _ : Nonempty C := hCne.to_subtype
      let F : C → Set ↥(G i) := fun c ↦ {w : ↥(G i) | WeaklyDominatesRel H u i w.val c.val.val}
      have hF_cl : ∀ c : C, IsClosed (F c) := fun c ↦
        isClosed_weaklyDominatesRel_of_isUpperPseudocontinuousOn hupc c.val.property.1
      obtain ⟨⟨m, hmG⟩, hm⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed F
        (directed_weaklyDominatesRel_of_chain Subtype.val C hCchain
          fun _ _ hw _ hx ↦ hx.trans hw)
              (fun c ↦ ⟨⟨c.val.val, c.val.property.1⟩, WeaklyDominatesRel.refl⟩)
        (fun c ↦ (hF_cl c).isCompact) hF_cl
      exact ⟨m, hmG, fun c hc ↦ Set.mem_iInter.mp hm ⟨c, hc⟩⟩) hy hdom
  exact ⟨zStar, mem_of_isIteratedPureReduction_of_not_strictDominatesRel hiter hdom.1 hzG hmax,
    hmax, hzdom⟩

/-- **Dufwenberg–Stegeman Lemma (own-upper-semicontinuous form)**. -/
theorem IsCompact.exists_mem_maximal_strictDominatesRel_of_upperSemicontinuousOn
    [∀ j, TopologicalSpace (X j)] {G H : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ} {i : ι}
    (hGi : IsCompact (G i))
    (husc : ∀ s : ∀ j, X j, (∀ j, j ≠ i → s j ∈ H j) →
      UpperSemicontinuousOn (fun z ↦ u i (Function.update s i z)) (G i))
    (hiter : IsIteratedPureReduction u G H) {y x : X i} (hy : y ∈ G i)
    (hdom : StrictDominatesRel H u i y x) :
    ∃ zStar ∈ H i, (∀ z ∈ G i, ¬ StrictDominatesRel H u i z zStar) ∧
      StrictDominatesRel H u i zStar x :=
  IsCompact.exists_mem_maximal_strictDominatesRel_of_isUpperPseudocontinuousOn hGi
    (fun s hs ↦ (husc s hs).isUpperPseudocontinuousOn) hiter hy hdom

/-- Without $T_2$, every nonempty iterated pure reduction $G \to^* H$ of a compact
own-upper-pseudocontinuous game is a GKZ reduction $G \Rightarrow H$. -/
theorem IsCompact.isGKZReduction_of_isIteratedPureReduction_of_isUpperPseudocontinuousOn
    [∀ j, TopologicalSpace (X j)] {G H : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ}
    (hcomp : ∀ i, IsCompact (G i))
    (hupc : ∀ i, ∀ s : ∀ j, X j, (∀ j, j ≠ i → s j ∈ H j) →
      IsUpperPseudocontinuousOn (fun z ↦ u i (Function.update s i z)) (G i))
    (hiter : IsIteratedPureReduction u G H) (hne : ∀ i, (H i).Nonempty) : IsGKZReduction u G H :=
  isGKZReduction_of_iterated_lemma hiter hne fun i _ hy _ hdom ↦
    IsCompact.exists_mem_maximal_strictDominatesRel_of_isUpperPseudocontinuousOn (hcomp i)
      (hupc i) hiter hy hdom

private lemma isIteratedPureReduction_subset_maximal [Preorder β] {u : ι → (∀ j, X j) → β}
    {G H₁ H₂ : ∀ i, Set (X i)} (h₁ : IsIteratedPureReduction u G H₁)
    (h₂ : IsMaximalPureReduction u G H₂) (hne₂ : ∀ j, (H₂ j).Nonempty)
    (hlemma : ∀ i, ∀ y ∈ G i, ∀ x : X i, StrictDominatesRel H₂ u i y x →
      ∃ zStar ∈ H₂ i, (∀ z ∈ G i, ¬ StrictDominatesRel H₂ u i z zStar) ∧
        StrictDominatesRel H₂ u i zStar x) : ∀ i, H₂ i ⊆ H₁ i := by
  obtain ⟨A, hA0, hAstep, hAi⟩ := h₁
  have hsub_t : ∀ t i, H₂ i ⊆ A t i := fun t ↦ by
    induction t with
    | zero => rw [hA0]; exact h₂.1.subset
    | succ t ih =>
      intro i x hx; by_contra hnx
      obtain ⟨y, hyAt, hdom⟩ := (hAstep t).2 i x (ih i hx) hnx
      obtain ⟨zStar, hzH₂, _, hzdom⟩ := hlemma i y
        (iteratedPureReduction_stage_subset hA0 hAstep t i hyAt) x
        (hdom.mono (fun j _ ↦ ih j) fun j _ ↦ hne₂ j)
      exact h₂.not_strictDominatesRel hzH₂ hx hzdom
  exact fun i _ hx ↦ hAi i ▸ Set.mem_iInter.mpr fun t ↦ hsub_t t i hx

/-- **Dufwenberg–Stegeman Uniqueness Theorem (own-upper-pseudocontinuous form)** without $T_2$. -/
theorem IsMaximalPureReduction.eq_of_nonempty_of_isUpperPseudocontinuousOn
    [∀ j, TopologicalSpace (X j)] {u : ι → (∀ j, X j) → ℝ} {G H₁ H₂ : ∀ i, Set (X i)}
    (hmax₁ : IsMaximalPureReduction u G H₁) (hmax₂ : IsMaximalPureReduction u G H₂)
    (hne₁ : ∀ j, (H₁ j).Nonempty) (hne₂ : ∀ j, (H₂ j).Nonempty) (hcomp : ∀ i, IsCompact (G i))
    (hupc : ∀ i, ∀ s : ∀ j, X j, (∀ j, j ≠ i → s j ∈ G j) →
      IsUpperPseudocontinuousOn (fun z ↦ u i (Function.update s i z)) (G i)) : H₁ = H₂ :=
  funext fun i ↦ Set.Subset.antisymm
    (isIteratedPureReduction_subset_maximal hmax₂.1 hmax₁ hne₁ (fun j _ hy _ hdom ↦
      IsCompact.exists_mem_maximal_strictDominatesRel_of_isUpperPseudocontinuousOn (hcomp j)
        (fun s hs ↦ hupc j s (fun k hk ↦ hmax₁.1.subset k (hs k hk))) hmax₁.1 hy hdom) i)
    (isIteratedPureReduction_subset_maximal hmax₁.1 hmax₂ hne₂ (fun j _ hy _ hdom ↦
      IsCompact.exists_mem_maximal_strictDominatesRel_of_isUpperPseudocontinuousOn (hcomp j)
        (fun s hs ↦ hupc j s (fun k hk ↦ hmax₂.1.subset k (hs k hk))) hmax₂.1 hy hdom) i)

/-- **Dufwenberg–Stegeman Uniqueness Theorem (own-upper-semicontinuous form)** without $T_2$. -/
theorem IsMaximalPureReduction.eq_of_nonempty_of_upperSemicontinuousOn
    [∀ j, TopologicalSpace (X j)] {u : ι → (∀ j, X j) → ℝ} {G H₁ H₂ : ∀ i, Set (X i)}
    (hmax₁ : IsMaximalPureReduction u G H₁) (hmax₂ : IsMaximalPureReduction u G H₂)
    (hne₁ : ∀ j, (H₁ j).Nonempty) (hne₂ : ∀ j, (H₂ j).Nonempty) (hcomp : ∀ i, IsCompact (G i))
    (husc : ∀ i, ∀ s : ∀ j, X j, (∀ j, j ≠ i → s j ∈ G j) →
      UpperSemicontinuousOn (fun z ↦ u i (Function.update s i z)) (G i)) : H₁ = H₂ :=
  hmax₁.eq_of_nonempty_of_isUpperPseudocontinuousOn hmax₂ hne₁ hne₂ hcomp
    fun i s hs ↦ (husc i s hs).isUpperPseudocontinuousOn

end DufwenbergStegemanLemma

/-! ### 4. Existence, compactness, and uniqueness for compact continuous games -/

section CompactContinuousGames

variable {ι : Type*} {X : ι → Type*} {β : Type*} [DecidableEq ι]

/-- Iterated fast pure reduction sequence starting from $G$. -/
def fastPureReductionSeq [Preorder β] (u : ι → (∀ j, X j) → β)
    (G : ∀ i, Set (X i)) : ℕ → ∀ i, Set (X i)
  | 0 => G
  | t + 1 => fastPureReduction u (fastPureReductionSeq u G t)

/-- Base case of `fastPureReductionSeq`. -/
@[simp, grind =] theorem fastPureReductionSeq_zero [Preorder β] (u : ι → (∀ j, X j) → β)
    (G : ∀ i, Set (X i)) : fastPureReductionSeq u G 0 = G := rfl

/-- Successor step of `fastPureReductionSeq`. -/
@[simp, grind =] theorem fastPureReductionSeq_succ [Preorder β] (u : ι → (∀ j, X j) → β)
    (G : ∀ i, Set (X i)) (t : ℕ) :
    fastPureReductionSeq u G (t + 1) = fastPureReduction u (fastPureReductionSeq u G t) := rfl

/-- `fastPureReductionSeq` is coordinatewise antitone in $t$. -/
theorem fastPureReductionSeq_antitone [Preorder β] (u : ι → (∀ j, X j) → β)
    (G : ∀ i, Set (X i)) (i : ι) : Antitone (fun t ↦ fastPureReductionSeq u G t i) :=
  antitone_nat_of_succ_le fun t ↦ fastPureReduction_subset u (fastPureReductionSeq u G t) i

/-- Every stage of `fastPureReductionSeq` is contained in $G$. -/
theorem fastPureReductionSeq_subset [Preorder β] (u : ι → (∀ j, X j) → β)
    (G : ∀ i, Set (X i)) (t : ℕ) (i : ι) : fastPureReductionSeq u G t i ⊆ G i :=
  fastPureReductionSeq_antitone u G i (Nat.zero_le t)

private lemma continuous_update_fn [∀ j, TopologicalSpace (X j)] {α : Type*}
    [TopologicalSpace α] (i : ι) {f : α → ∀ j, X j} {g : α → X i}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun a ↦ Function.update (f a) i (g a)) := continuous_pi fun j ↦ by
  by_cases hji : j = i
  · subst hji; simp only [Function.update_self]; exact hg
  · simp only [Function.update_of_ne hji]; exact (continuous_apply j).comp hf

private lemma update_mem_pi {S : ∀ j, Set (X j)} {i : ι} {z : X i} {s : ∀ j, X j}
    (hz : z ∈ S i) (hs : ∀ j, j ≠ i → s j ∈ S j) : Function.update s i z ∈ Set.pi Set.univ S :=
  fun j _ ↦ by
    by_cases hji : j = i
    · subst hji; simpa only [Function.update_self] using hz
    · simpa only [Function.update_of_ne hji] using hs j hji

private lemma isClosed_domRestrict_fastPureReduction_of_continuousOn
    [∀ j, TopologicalSpace (X j)] {S : ∀ j, Set (X j)} {u : ι → (∀ j, X j) → ℝ} {i : ι}
    (hcomp : ∀ j, IsCompact (S j)) (hne : ∀ j, (S j).Nonempty)
    (hcont : ContinuousOn (u i) (Set.pi Set.univ S)) :
    IsClosed {q : ↥(S i) | q.val ∈ fastPureReduction u S i} := by
  rw [← isOpen_compl_iff]
  have hcompl : ({q : ↥(S i) | q.val ∈ fastPureReduction u S i}ᶜ : Set ↥(S i)) =
      ⋃ y : ↥(S i), {q : ↥(S i) | StrictDominatesRel S u i y.val q.val} := Set.ext fun q ↦ by
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, mem_fastPureReduction_iff, q.property,
        true_and,
      not_not, Set.mem_iUnion]
    exact ⟨fun ⟨y, hy, hd⟩ ↦ ⟨⟨y, hy⟩, hd⟩, fun ⟨⟨y, hy⟩, hd⟩ ↦ ⟨y, hy, hd⟩⟩
  rw [hcompl]; refine isOpen_iUnion fun ⟨y, hy⟩ ↦ isOpen_iff_mem_nhds.mpr fun q₀ hq₀ ↦ ?_
  let K : Set (∀ j, X j) := Set.pi Set.univ S
  have : CompactSpace ↥K := isCompact_iff_compactSpace.mp (isCompact_univ_pi hcomp)
  let U : Set (↥(S i) × ↥K) :=
    {pq | u i (Function.update pq.2.val i pq.1.val) < u i (Function.update pq.2.val i y)}
  have hU_open : IsOpen U := isOpen_lt
    (hcont.comp_continuous (continuous_update_fn i (continuous_subtypeVal.comp continuous_snd)
      (continuous_subtypeVal.comp continuous_fst))
      fun pq ↦ update_mem_pi pq.1.property fun j _ ↦ pq.2.property j trivial)
    (hcont.comp_continuous (continuous_update_fn i (continuous_subtypeVal.comp continuous_snd)
      continuous_const) fun pq ↦ update_mem_pi hy fun j _ ↦ pq.2.property j trivial)
  obtain ⟨V, _, hVo, _, hq₀V, hW_univ, hVW⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_univ hU_open (show ({q₀} : Set ↥(S i)) ×ˢ (Set.univ : Set ↥K) ⊆ U by
      rintro ⟨q, s⟩ ⟨hq, _⟩; obtain rfl : q = q₀ :=
          hq; exact hq₀.lt_of_mem fun j _ ↦ s.property j trivial)
  refine Filter.mem_of_superset (hVo.mem_nhds (hq₀V (Set.mem_singleton q₀))) fun q hqV ↦
    ⟨fun j _ ↦ hne j, fun s hs ↦ ?_⟩
  simpa only [U, Set.mem_ofPred_eq, Function.update_idem] using
    hVW (Set.mk_mem_prod hqV (hW_univ (Set.mem_univ (⟨Function.update s i y,
      update_mem_pi hy hs⟩ : ↥K))))

/-- One step of `fastPureReduction` preserves compactness in compact continuous games. -/
theorem IsCompact.isCompact_fastPureReduction_of_continuousOn
    [∀ j, TopologicalSpace (X j)] {G : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ} {i : ι}
    (hcomp : ∀ j, IsCompact (G j)) (hne : ∀ j, (G j).Nonempty)
    (hcont : ContinuousOn (u i) (Set.pi Set.univ G)) : IsCompact (fastPureReduction u G i) := by
  have hGc : CompactSpace ↥(G i) := isCompact_iff_compactSpace.mp (hcomp i)
  have himg : Subtype.val '' {q : ↥(G i) | q.val ∈ fastPureReduction u G i} =
      fastPureReduction u G i := Set.ext fun x ↦ ⟨fun ⟨⟨_, _⟩, hx, rfl⟩ ↦ hx,
    fun hx ↦ ⟨⟨x, fastPureReduction_subset u G i hx⟩, hx, rfl⟩⟩
  exact himg ▸ (isClosed_domRestrict_fastPureReduction_of_continuousOn hcomp hne
    hcont).isCompact.image continuous_subtypeVal

/-- One step of `fastPureReduction` preserves nonemptiness in compact continuous games. -/
theorem IsCompact.nonempty_fastPureReduction_of_continuousOn
    [∀ j, TopologicalSpace (X j)] {G : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ} {i : ι}
    (hcomp : ∀ j, IsCompact (G j)) (hne : ∀ j, (G j).Nonempty)
    (hcont : ContinuousOn (u i) (Set.pi Set.univ G)) : (fastPureReduction u G i).Nonempty := by
  by_contra hemp; obtain ⟨x, hxG⟩ := hne i
  obtain ⟨y, hyG, hdom⟩ :=
    (isFastPureReduction_fastPureReduction u G).1.2 i x hxG fun h ↦ hemp ⟨x, h⟩
  obtain ⟨zStar, hzG, hmax, _⟩ :=
    IsCompact.exists_mem_maximal_strictDominatesRel_of_isUpperPseudocontinuousOn (hcomp i)
      (fun s hs ↦ ((hcont.comp (continuous_update_fn i continuous_const continuous_id).continuousOn
        fun z hz ↦ update_mem_pi hz hs).upperSemicontinuousOn).isUpperPseudocontinuousOn)
      (IsIteratedPureReduction.refl u G) hyG hdom
  exact hemp ⟨zStar, hzG, fun ⟨z, hz, hzdom⟩ ↦ hmax z hz hzdom⟩

private lemma fastPureReductionSeq_invariants_of_continuousOn
    [∀ j, TopologicalSpace (X j)] {G : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ}
    (hcomp : ∀ j, IsCompact (G j)) (hne : ∀ j, (G j).Nonempty)
    (hcont : ∀ i, ContinuousOn (u i) (Set.pi Set.univ G)) :
    ∀ t i, IsClosed {p : ↥(G i) | p.val ∈ fastPureReductionSeq u G t i} ∧
      IsCompact (fastPureReductionSeq u G t i) ∧
      (fastPureReductionSeq u G t i).Nonempty := fun t ↦ by
  induction t with
  | zero =>
    intro i; simp only [fastPureReductionSeq_zero]
    have hcl0 : IsClosed {p : ↥(G i) | p.val ∈ G i} := by
      rw [show {p : ↥(G i) | p.val ∈ G i} =
          Set.univ from Set.eq_univ_iff_forall.mpr fun p ↦ p.property]
      exact isClosed_univ
    exact ⟨hcl0, hcomp i, hne i⟩
  | succ t ih =>
    intro i
    have hcomp_t : ∀ j, IsCompact (fastPureReductionSeq u G t j) := fun j ↦ (ih j).2.1
    have hne_t : ∀ j, (fastPureReductionSeq u G t j).Nonempty := fun j ↦ (ih j).2.2
    have hcont_t : ContinuousOn (u i) (Set.pi Set.univ (fastPureReductionSeq u G t)) :=
      (hcont i).mono (Set.pi_mono fun j _ ↦ fastPureReductionSeq_subset u G t j)
    have hcl_sub := isClosed_domRestrict_fastPureReduction_of_continuousOn hcomp_t hne_t hcont_t
    rw [← isOpen_compl_iff, isOpen_induced_iff] at hcl_sub
    obtain ⟨U, hUo, hUeq⟩ := hcl_sub
    have hEq : {p : ↥(G i) | p.val ∈ fastPureReductionSeq u G (t + 1) i} =
        {p : ↥(G i) | p.val ∈ fastPureReductionSeq u G t i} ∩ (Subtype.val ⁻¹' U)ᶜ :=
            Set.ext fun p ↦
      ⟨fun hp ↦ ⟨fastPureReduction_subset u _ i hp, fun hpU ↦ by
        have hm : (⟨p.val, fastPureReduction_subset u _ i hp⟩ :
            ↥(fastPureReductionSeq u G t i)) ∈ Subtype.val ⁻¹' U := hpU
        rw [hUeq] at hm; exact hm hp⟩,
      fun ⟨hpt, hpU⟩ ↦ by_contra fun hnp ↦ hpU (hUeq ▸ hnp : (⟨p.val, hpt⟩ :
        ↥(fastPureReductionSeq u G t i)) ∈ Subtype.val ⁻¹' U)⟩
    exact ⟨hEq ▸ (ih i).1.inter (hUo.preimage continuous_subtypeVal).isClosed_compl,
      IsCompact.isCompact_fastPureReduction_of_continuousOn hcomp_t hne_t hcont_t,
      IsCompact.nonempty_fastPureReduction_of_continuousOn hcomp_t hne_t hcont_t⟩

/-- Every stage `fastPureReductionSeq u G t i` is compact for a compact continuous game. -/
theorem isCompact_fastPureReductionSeq_of_continuousOn [∀ j, TopologicalSpace (X j)]
    {G : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ} (hcomp : ∀ j, IsCompact (G j))
    (hne : ∀ j, (G j).Nonempty) (hcont : ∀ i, ContinuousOn (u i) (Set.pi Set.univ G))
    (t : ℕ) (i : ι) : IsCompact (fastPureReductionSeq u G t i) :=
  (fastPureReductionSeq_invariants_of_continuousOn hcomp hne hcont t i).2.1

/-- Every stage `fastPureReductionSeq u G t i` is nonempty for a compact continuous game. -/
theorem nonempty_fastPureReductionSeq_of_continuousOn [∀ j, TopologicalSpace (X j)]
    {G : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ} (hcomp : ∀ j, IsCompact (G j))
    (hne : ∀ j, (G j).Nonempty) (hcont : ∀ i, ContinuousOn (u i) (Set.pi Set.univ G))
    (t : ℕ) (i : ι) : (fastPureReductionSeq u G t i).Nonempty :=
  (fastPureReductionSeq_invariants_of_continuousOn hcomp hne hcont t i).2.2

/-- The limit `⋂ t, fastPureReductionSeq u G t i` is compact for a compact continuous game. -/
theorem isCompact_iInter_fastPureReductionSeq_of_continuousOn [∀ j, TopologicalSpace (X j)]
    {G : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ} (hcomp : ∀ j, IsCompact (G j))
    (hne : ∀ j, (G j).Nonempty) (hcont : ∀ i, ContinuousOn (u i) (Set.pi Set.univ G))
    (i : ι) : IsCompact (⋂ t, fastPureReductionSeq u G t i) := by
  have hGc : CompactSpace ↥(G i) := isCompact_iff_compactSpace.mp (hcomp i)
  have himg : Subtype.val '' (⋂ t, {p : ↥(G i) | p.val ∈ fastPureReductionSeq u G t i}) =
      ⋂ t, fastPureReductionSeq u G t i := Set.ext fun x ↦
    ⟨fun ⟨⟨_, _⟩, hx, rfl⟩ ↦ by simpa only [Set.mem_iInter, Set.mem_ofPred_eq] using hx,
      fun hx ↦ ⟨⟨x, fastPureReductionSeq_subset u G 0 i (Set.mem_iInter.mp hx 0)⟩,
        Set.mem_iInter.mpr fun t ↦ Set.mem_iInter.mp hx t, rfl⟩⟩
  exact himg ▸ (isClosed_iInter fun t ↦
    (fastPureReductionSeq_invariants_of_continuousOn hcomp hne hcont t i).1).isCompact.image
    continuous_subtypeVal

/-- The limit `⋂ t, fastPureReductionSeq u G t i` is nonempty for a compact continuous game. -/
theorem nonempty_iInter_fastPureReductionSeq_of_continuousOn [∀ j, TopologicalSpace (X j)]
    {G : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ} (hcomp : ∀ j, IsCompact (G j))
    (hne : ∀ j, (G j).Nonempty) (hcont : ∀ i, ContinuousOn (u i) (Set.pi Set.univ G))
    (i : ι) : (⋂ t, fastPureReductionSeq u G t i).Nonempty := by
  have hGc : CompactSpace ↥(G i) := isCompact_iff_compactSpace.mp (hcomp i)
  have hinv := fastPureReductionSeq_invariants_of_continuousOn hcomp hne hcont
  obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun t ↦ {p : ↥(G i) | p.val ∈ fastPureReductionSeq u G t i})
    (fun t _ hp ↦ fastPureReduction_subset u (fastPureReductionSeq u G t) i hp)
    (fun t ↦ let ⟨x, hx⟩ := (hinv t i).2.2; ⟨⟨x, fastPureReductionSeq_subset u G t i hx⟩, hx⟩)
    (hinv 0 i).1.isCompact fun t ↦ (hinv t i).1
  exact ⟨p.val, Set.mem_iInter.mpr fun t ↦ Set.mem_iInter.mp hp t⟩

/-- The limit of `fastPureReductionSeq u G` is a maximal iterated pure reduction for a compact
jointly continuous game. -/
theorem isMaximalPureReduction_iInter_fastPureReductionSeq_of_continuousOn
    [∀ j, TopologicalSpace (X j)] {G : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ}
    (hcomp : ∀ j, IsCompact (G j)) (hne : ∀ j, (G j).Nonempty)
    (hcont : ∀ i, ContinuousOn (u i) (Set.pi Set.univ G)) :
    IsMaximalPureReduction u G (fun i ↦ ⋂ t, fastPureReductionSeq u G t i) := by
  let H : ∀ i, Set (X i) := fun i ↦ ⋂ t, fastPureReductionSeq u G t i
  have hiter : IsIteratedPureReduction u G H := ⟨fastPureReductionSeq u G, rfl,
    fun t ↦ (isFastPureReduction_fastPureReduction u (fastPureReductionSeq u G t)).1, fun _ ↦ rfl⟩
  rw [isMaximalPureReduction_iff_no_strictDominatesRel]; refine ⟨hiter, fun i y hyH x hxH hdom ↦ ?_⟩
  let K : Set (∀ j, X j) := Set.pi Set.univ G
  have : CompactSpace ↥K := isCompact_iff_compactSpace.mp (isCompact_univ_pi hcomp)
  have hinv := fastPureReductionSeq_invariants_of_continuousOn hcomp hne hcont
  let C : ℕ → Set ↥K :=
      fun t ↦ ⋂ j : ι, (fun q : ↥K ↦ (⟨q.val j, q.property j trivial⟩ : ↥(G j))) ⁻¹'
    {p : ↥(G j) | p.val ∈ fastPureReductionSeq u G t j}
  let W : Set ↥K := {q : ↥K | u i (Function.update q.val i x) < u i (Function.update q.val i y)}
  have hW_open : IsOpen W := isOpen_lt
    ((hcont i).comp_continuous (continuous_update_fn i continuous_subtypeVal continuous_const)
      fun q ↦ update_mem_pi (hiter.subset i hxH) fun j _ ↦ q.property j trivial)
    ((hcont i).comp_continuous (continuous_update_fn i continuous_subtypeVal continuous_const)
      fun q ↦ update_mem_pi (hiter.subset i hyH) fun j _ ↦ q.property j trivial)
  let F : ℕ → Set ↥K := fun t ↦ C t ∩ Wᶜ
  have hF_empty : (⋂ t, F t) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun q hq ↦
    (Set.mem_iInter.mp hq 0).2 (hdom.lt_of_mem fun j _ ↦
      Set.mem_iInter.mpr fun t ↦ Set.mem_iInter.mp (Set.mem_iInter.mp hq t).1 j)
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subfamily_closed F
    (fun t ↦ (isClosed_iInter fun j ↦ (hinv t j).1.preimage (Continuous.subtype_mk
      ((continuous_apply j).comp continuous_subtypeVal) _)).inter hW_open.isClosed_compl)
    (Set.disjoint_left.mpr fun q _ hq ↦ by rw [hF_empty] at hq; exact hq)
  let t₀ : ℕ := T.sup id
  have hF_anti : Antitone F := antitone_nat_of_succ_le fun t q hq ↦
    ⟨Set.mem_iInter.mpr fun j ↦ fastPureReduction_subset u _ j (Set.mem_iInter.mp hq.1 j), hq.2⟩
  have hFt₀_empty : F t₀ = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun q hq ↦
    Set.disjoint_left.mp hT (Set.mem_univ q)
      (Set.mem_iInter₂.mpr fun t ht ↦ hF_anti (Finset.le_sup (f := id) ht) hq)
  refine (Set.mem_iInter.mp hxH (t₀ + 1)).2 ⟨y, Set.mem_iInter.mp hyH t₀,
    fun j _ ↦ (hinv t₀ j).2.2, fun s hs ↦ ?_⟩
  let s' : ∀ j, X j := Function.update s i y
  have hs'K : s' ∈ K := update_mem_pi (hiter.subset i hyH) fun j hj ↦
    fastPureReductionSeq_subset u G t₀ j (hs j hj)
  have hs'C : ⟨s', hs'K⟩ ∈ C t₀ := Set.mem_iInter.mpr fun j ↦ by
    by_cases hji : j = i
    · subst hji; simpa only [Set.mem_preimage, Set.mem_ofPred_eq, s', Function.update_self]
        using Set.mem_iInter.mp hyH t₀
    · simpa only [Set.mem_preimage, Set.mem_ofPred_eq, s', Function.update_of_ne hji]
        using hs j hji
  have hs'W : ⟨s', hs'K⟩ ∈ W := by
    by_contra hns'W
    have hmemF : ⟨s', hs'K⟩ ∈ F t₀ := ⟨hs'C, hns'W⟩; rw [hFt₀_empty] at hmemF; exact hmemF
  simpa only [W, Set.mem_ofPred_eq, s', Function.update_idem] using hs'W

/-- In a compact nonempty jointly continuous game (without assuming $T_2$), there exists a maximal
iterated pure reduction whose strategy sets are compact and nonempty. -/
theorem exists_isMaximalPureReduction_of_continuousOn [∀ j, TopologicalSpace (X j)]
    {G : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ} (hcomp : ∀ j, IsCompact (G j))
    (hne : ∀ j, (G j).Nonempty) (hcont : ∀ i, ContinuousOn (u i) (Set.pi Set.univ G)) :
    ∃ H : ∀ i, Set (X i), (∀ i, IsCompact (H i) ∧ (H i).Nonempty) ∧
      IsMaximalPureReduction u G H :=
  ⟨fun i ↦ ⋂ t, fastPureReductionSeq u G t i,
    fun i ↦ ⟨isCompact_iInter_fastPureReductionSeq_of_continuousOn hcomp hne hcont i,
      nonempty_iInter_fastPureReductionSeq_of_continuousOn hcomp hne hcont i⟩,
    isMaximalPureReduction_iInter_fastPureReductionSeq_of_continuousOn hcomp hne hcont⟩

/-- **Dufwenberg–Stegeman Existence and Uniqueness Theorem**: every compact nonempty jointly
continuous game (without assuming $T_2$) admits a unique nonempty maximal iterated pure
reduction. -/
theorem existsUnique_isMaximalPureReduction_of_continuousOn [∀ j, TopologicalSpace (X j)]
    {G : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ} (hcomp : ∀ j, IsCompact (G j))
    (hne : ∀ j, (G j).Nonempty) (hcont : ∀ i, ContinuousOn (u i) (Set.pi Set.univ G)) :
    ∃! H : ∀ i, Set (X i), (∀ i, (H i).Nonempty) ∧ IsMaximalPureReduction u G H := by
  let H₀ : ∀ i, Set (X i) := fun i ↦ ⋂ t, fastPureReductionSeq u G t i
  have hne₀ := nonempty_iInter_fastPureReductionSeq_of_continuousOn hcomp hne hcont
  have hmax₀ := isMaximalPureReduction_iInter_fastPureReductionSeq_of_continuousOn hcomp hne hcont
  refine ⟨H₀, ⟨hne₀, hmax₀⟩, fun H ⟨hneH, hmaxH⟩ ↦ ?_⟩
  exact hmaxH.eq_of_nonempty_of_isUpperPseudocontinuousOn hmax₀ hneH hne₀ hcomp fun i s hs ↦
    ((hcont i).comp (continuous_update_fn i continuous_const continuous_id).continuousOn
      fun z hz ↦ update_mem_pi hz hs).upperSemicontinuousOn.isUpperPseudocontinuousOn

end CompactContinuousGames

/-! ### 5. Concrete non-vacuity and separation witnesses -/

section ConcreteWitnesses

/-- In the Prisoner's Dilemma, action `1` strictly dominates `0` relative to `fun _ ↦ Set.univ`. -/
theorem strictDominatesRel_prisonersDilemma (i : Fin 2) :
    StrictDominatesRel (fun _ ↦ Set.univ) prisonersDilemmaPayoff i 1 0 :=
  (strictlyDominatesOn_prisonersDilemma i).strictDominatesRel fun _ _ ↦ ⟨0, trivial⟩

/-- One step of `fastPureReduction` on the Prisoner's Dilemma yields `fun _ ↦ {1}`. -/
theorem fastPureReduction_prisonersDilemma :
    fastPureReduction prisonersDilemmaPayoff (fun _ ↦ Set.univ) = fun _ ↦ ({1} : Set (Fin 2)) := by
  funext i; ext x; rw [mem_fastPureReduction_iff, Set.mem_singleton_iff]
  rcases (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) x with rfl | rfl
  · exact ⟨fun ⟨_, h⟩ ↦ (h ⟨1, trivial, strictDominatesRel_prisonersDilemma i⟩).elim,
      fun h ↦ by omega⟩
  · refine ⟨fun _ ↦ rfl, fun _ ↦ ⟨trivial, fun ⟨y, _, hdom⟩ ↦ ?_⟩⟩
    rcases (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) y with rfl | rfl
    · exact not_strictlyDominatesOn_zero_one_prisonersDilemma i
        ((strictDominatesRel_iff_strictlyDominatesOn (H := fun _ ↦ Set.univ)
          trivial trivial fun _ _ ↦ ⟨0, trivial⟩).mp hdom)
    · exact StrictDominatesRel.irrefl hdom

/-- Mutual defection `fun _ ↦ {1}` is a maximal iterated pure reduction of the Prisoner's
Dilemma. -/
theorem isMaximalPureReduction_prisonersDilemma :
    IsMaximalPureReduction prisonersDilemmaPayoff (fun _ ↦ Set.univ)
      (fun _ ↦ ({1} : Set (Fin 2))) := by
  rw [isMaximalPureReduction_iff_no_strictDominatesRel]
  refine ⟨IsIteratedPureReduction.of_isPureReduction ?_, fun _ _ hy _ hx hdom ↦ ?_⟩
  · rw [← fastPureReduction_prisonersDilemma]
    exact (isFastPureReduction_fastPureReduction prisonersDilemmaPayoff (fun _ ↦ Set.univ)).1
  · rw [Set.mem_singleton_iff] at hy hx; subst hy hx; exact StrictDominatesRel.irrefl hdom

/-- Characterization of maximal iterated pure reductions in the Prisoner's Dilemma. -/
theorem isMaximalPureReduction_prisonersDilemma_iff (H : Fin 2 → Set (Fin 2)) :
    IsMaximalPureReduction prisonersDilemmaPayoff (fun _ ↦ Set.univ) H ↔
      H = fun _ ↦ ({1} : Set (Fin 2)) := by
  refine ⟨fun hmax ↦ ?_, fun h ↦ h ▸ isMaximalPureReduction_prisonersDilemma⟩
  obtain ⟨A, hA0, hAstep, hAi⟩ := hmax.1
  have h1 : ∀ t i, (1 : Fin 2) ∈ A t i := fun t ↦ by
    induction t with
    | zero => intro i; rw [hA0]; trivial
    | succ t ih =>
      intro i; by_contra h1_not
      obtain ⟨y, _, hdom⟩ := (hAstep t).2 i 1 (ih i) h1_not
      have hlt := hdom.lt_of_mem (s := fun _ ↦ 1) fun j _ ↦ ih j
      rcases (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) i with rfl | rfl <;>
        rcases (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) y with rfl | rfl <;>
        first
        | exact StrictDominatesRel.irrefl hdom
        | (simp only [prisonersDilemmaPayoff_zero, prisonersDilemmaPayoff_one,
            Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
            Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), one_ne_zero, zero_ne_one,
            ↓reduceIte, add_zero] at hlt; linarith)
  have h1H : ∀ i, (1 : Fin 2) ∈ H i := fun i ↦ hAi i ▸ Set.mem_iInter.mpr fun t ↦ h1 t i
  have h0H : ∀ i, (0 : Fin 2) ∉ H i := fun i h0 ↦ hmax.not_strictDominatesRel (h1H i) h0
    ((strictDominatesRel_prisonersDilemma i).mono (fun _ _ _ _ ↦ trivial) fun j _ ↦ ⟨1, h1H j⟩)
  funext i; ext x
  rcases (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) x with rfl | rfl
  · exact ⟨fun h ↦ (h0H i h).elim, fun h ↦ by simp only [Set.mem_singleton_iff] at h; omega⟩
  · exact ⟨fun _ ↦ rfl, fun _ ↦ h1H i⟩

/-- Existence and uniqueness of the maximal iterated pure reduction in the Prisoner's Dilemma. -/
theorem existsUnique_isMaximalPureReduction_prisonersDilemma :
    ∃! H : Fin 2 → Set (Fin 2),
      IsMaximalPureReduction prisonersDilemmaPayoff (fun _ ↦ Set.univ) H :=
  ⟨fun _ ↦ {1}, isMaximalPureReduction_prisonersDilemma,
    fun H hmax ↦ (isMaximalPureReduction_prisonersDilemma_iff H).mp hmax⟩

/-- Discontinuous two-player compact game on `[0, 1] × [0, 1]` using `morganScalzoStep`. -/
noncomputable def morganScalzoDomPayoff (i : Fin 2) (x : Fin 2 → ℝ) : ℝ :=
  if i = 0 then morganScalzoStep (x 0) else -((x 1 - x 0) ^ 2)

/-- Definitional equality for `morganScalzoDomPayoff`. -/
theorem morganScalzoDomPayoff_def (i : Fin 2) (x : Fin 2 → ℝ) :
    morganScalzoDomPayoff i x =
      if i = 0 then morganScalzoStep (x 0) else -((x 1 - x 0) ^ 2) := rfl

/-- Player `0` payoff evaluation in `morganScalzoDomPayoff`. -/
@[simp, grind =] theorem morganScalzoDomPayoff_zero (x : Fin 2 → ℝ) :
    morganScalzoDomPayoff 0 x = morganScalzoStep (x 0) := rfl

/-- Player `1` payoff evaluation in `morganScalzoDomPayoff`. -/
@[simp, grind =] theorem morganScalzoDomPayoff_one (x : Fin 2 → ℝ) :
    morganScalzoDomPayoff 1 x = -((x 1 - x 0) ^ 2) := rfl

/-- Player `0`'s unilateral payoff section in `morganScalzoDomPayoff` fails `UpperSemicontinuousOn`
on `[0, 1]`. -/
theorem not_upperSemicontinuousOn_morganScalzoDomPayoff_zero (s : Fin 2 → ℝ) :
    ¬ UpperSemicontinuousOn (fun z ↦ morganScalzoDomPayoff 0 (Function.update s 0 z))
      (Set.Icc (0 : ℝ) 1) := fun husc ↦ by
  have hfun : (fun z ↦ morganScalzoDomPayoff 0 (Function.update s 0 z)) = morganScalzoStep :=
    funext fun z ↦ by simp only [morganScalzoDomPayoff_zero, Function.update_self]
  rw [hfun] at husc
  have hlt0 : morganScalzoStep 0 < 1 / 2 := by rw [morganScalzoStep_zero]; norm_num
  obtain ⟨U, hUo, h0U, hUs⟩ := mem_nhdsWithin.mp (husc 0 ⟨le_rfl, zero_le_one⟩ (1 / 2) hlt0)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hUo 0 h0U
  let z : ℝ := min (δ / 2) (1 / 2)
  have hz_pos : 0 < z := lt_min (half_pos hδ) (by norm_num)
  have hz_lt : morganScalzoStep z < 1 / 2 := hUs ⟨hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hz_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)),
    hz_pos.le, (min_le_right _ _).trans (by norm_num)⟩
  rw [morganScalzoStep_of_pos hz_pos] at hz_lt; linarith

/-- Player `0`'s payoff in `morganScalzoDomPayoff` is not jointly continuous on `[0, 1]^2`. -/
theorem not_continuousOn_morganScalzoDomPayoff_zero :
    ¬ ContinuousOn (morganScalzoDomPayoff 0)
      (Set.pi Set.univ fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) := fun hcont ↦
  not_upperSemicontinuousOn_morganScalzoDomPayoff_zero (fun _ ↦ 0) (hcont.comp
    (continuous_update_fn 0 continuous_const continuous_id).continuousOn
    fun _ hz ↦ update_mem_pi hz fun _ _ ↦ ⟨le_rfl, zero_le_one⟩).upperSemicontinuousOn

/-- Every unilateral payoff section in `morganScalzoDomPayoff` is upper pseudo-continuous on
`[0, 1]`. -/
theorem isUpperPseudocontinuousOn_morganScalzoDomPayoff (i : Fin 2) (s : Fin 2 → ℝ) :
    IsUpperPseudocontinuousOn (fun z ↦ morganScalzoDomPayoff i (Function.update s i z))
      (Set.Icc (0 : ℝ) 1) := by
  rcases (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) i with rfl | rfl
  · have hfun : (fun z ↦ morganScalzoDomPayoff 0 (Function.update s 0 z)) = morganScalzoStep :=
      funext fun z ↦ by simp only [morganScalzoDomPayoff_zero, Function.update_self]
    exact hfun ▸ isPseudocontinuous_morganScalzoStep.2.isUpperPseudocontinuousOn _
  · have hcont : Continuous (fun z ↦ morganScalzoDomPayoff 1 (Function.update s 1 z)) := by
      simp only [morganScalzoDomPayoff_one, Function.update_self,
        Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      exact ((continuous_id.sub continuous_const).pow 2).neg
    exact hcont.isPseudocontinuous.2.isUpperPseudocontinuousOn _

private lemma strictDominatesRel_morganScalzo_zero {H : Fin 2 → Set ℝ} (h1ne : (H 1).Nonempty)
    {z : ℝ} (hz : z < 1) : StrictDominatesRel H morganScalzoDomPayoff 0 1 z := by
  refine ⟨fun j hj ↦ ?_, fun s _ ↦ ?_⟩
  · rcases (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) j with rfl | rfl
    · exact (hj rfl).elim
    · exact h1ne
  · simp only [morganScalzoDomPayoff_zero, Function.update_self,
      morganScalzoStep_of_pos zero_lt_one]
    by_cases hz0 : z ≤ 0
    · rw [morganScalzoStep_of_nonpos hz0]; norm_num
    · rw [morganScalzoStep_of_pos (not_le.mp hz0)]; linarith

private lemma not_dom_morganScalzo_one {H : Fin 2 → Set ℝ} {x y : ℝ}
    (hsx : ∀ j, j ≠ 1 → (fun _ : Fin 2 ↦ x) j ∈ H j)
    (hdom : StrictDominatesRel H morganScalzoDomPayoff 1 y x) : False := by
  have hlt := hdom.lt_of_mem (s := fun _ ↦ x) hsx
  simp only [morganScalzoDomPayoff_one, Function.update_self,
    Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), sub_self, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, neg_zero] at hlt
  linarith [sq_nonneg (y - x)]

/-- One step of `fastPureReduction` on `morganScalzoDomPayoff` eliminates `[0, 1)` for player `0`
while leaving `[0, 1]` intact for player `1`. -/
theorem fastPureReduction_morganScalzoDomPayoff :
    fastPureReduction morganScalzoDomPayoff (fun _ ↦ Set.Icc (0 : ℝ) 1) =
      fun i ↦ if i = 0 then ({1} : Set ℝ) else Set.Icc (0 : ℝ) 1 := by
  funext i; ext x; rw [mem_fastPureReduction_iff]
  rcases (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) i with rfl | rfl
  · simp only [↓reduceIte, Set.mem_singleton_iff, Set.mem_Icc]
    refine ⟨fun ⟨⟨_, hx1⟩, hnd⟩ ↦ by_contra fun hne1 ↦ hnd ⟨1, ⟨zero_le_one, le_rfl⟩,
        strictDominatesRel_morganScalzo_zero (H := fun _ ↦ Set.Icc (0 : ℝ) 1)
          ⟨0, le_rfl, zero_le_one⟩ (lt_of_le_of_ne hx1 hne1)⟩, ?_⟩
    rintro rfl; refine ⟨⟨zero_le_one, le_rfl⟩, fun ⟨y, _, hdom⟩ ↦ ?_⟩
    have hlt := hdom.lt_of_mem (s := fun _ ↦ 0) fun _ _ ↦ ⟨le_rfl, zero_le_one⟩
    simp only [morganScalzoDomPayoff_zero, Function.update_self,
      morganScalzoStep_of_pos zero_lt_one] at hlt
    by_cases hy0 : y ≤ 0
    · rw [morganScalzoStep_of_nonpos hy0] at hlt; linarith
    · rw [morganScalzoStep_of_pos (not_le.mp hy0)] at hlt; linarith
  · rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, fun ⟨_, _, hdom⟩ ↦
      not_dom_morganScalzo_one (fun _ _ ↦ hx) hdom⟩⟩

/-- Two steps of `fastPureReductionSeq` on `morganScalzoDomPayoff` reduce `[0, 1] × [0, 1]` to
`fun _ ↦ {1}`. -/
theorem fastPureReductionSeq_morganScalzoDomPayoff_two :
    fastPureReductionSeq morganScalzoDomPayoff (fun _ ↦ Set.Icc (0 : ℝ) 1) 2 =
      fun _ ↦ ({1} : Set ℝ) := by
  change fastPureReduction morganScalzoDomPayoff
    (fastPureReduction morganScalzoDomPayoff (fun _ ↦ Set.Icc (0 : ℝ) 1)) = fun _ ↦ {1}
  rw [fastPureReduction_morganScalzoDomPayoff]
  funext i; ext x; rw [mem_fastPureReduction_iff, Set.mem_singleton_iff]
  rcases (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) i with rfl | rfl
  · simp only [↓reduceIte, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun ⟨_, hy, hdom⟩ ↦
      StrictDominatesRel.irrefl (h ▸ hy ▸ hdom)⟩⟩
  · rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    refine ⟨fun ⟨⟨_, hx1⟩, hnd⟩ ↦ by_contra fun hne1 ↦
        hnd ⟨1, ⟨zero_le_one, le_rfl⟩, fun j hj ↦ ?_, fun s hs ↦ ?_⟩, ?_⟩
    · rcases (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) j with rfl | rfl
      · exact ⟨1, rfl⟩
      · exact (hj rfl).elim
    · have hs0 : s 0 = 1 := hs 0 (by decide)
      simp only [morganScalzoDomPayoff_one, Function.update_self,
        Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), hs0, sub_self, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, neg_lt_zero]
      exact sq_pos_of_ne_zero (sub_ne_zero.mpr hne1)
    · rintro rfl
      refine ⟨⟨zero_le_one, le_rfl⟩, fun ⟨_, _, hdom⟩ ↦
        not_dom_morganScalzo_one (fun j _ ↦ ?_) hdom⟩
      rcases (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) j with rfl | rfl
      · exact rfl
      · exact ⟨zero_le_one, le_rfl⟩

/-- `fun _ ↦ {1}` is a maximal iterated pure reduction of `morganScalzoDomPayoff` on
`[0, 1] × [0, 1]`. -/
theorem isMaximalPureReduction_morganScalzoDomPayoff :
    IsMaximalPureReduction morganScalzoDomPayoff (fun _ ↦ Set.Icc (0 : ℝ) 1)
      (fun _ ↦ ({1} : Set ℝ)) := by
  have hstep0 := (isFastPureReduction_fastPureReduction morganScalzoDomPayoff
    (fun _ ↦ Set.Icc (0 : ℝ) 1)).1
  have hstep1 : IsPureReduction morganScalzoDomPayoff
      (fastPureReductionSeq morganScalzoDomPayoff (fun _ ↦ Set.Icc (0 : ℝ) 1) 1)
      (fun _ ↦ ({1} : Set ℝ)) := by
    rw [← fastPureReductionSeq_morganScalzoDomPayoff_two]
    exact (isFastPureReduction_fastPureReduction _ _).1
  rw [isMaximalPureReduction_iff_no_strictDominatesRel]
  refine ⟨IsIteratedPureReduction.of_isPureReduction_trans hstep0
    (IsIteratedPureReduction.of_isPureReduction hstep1), fun _ _ hy _ hx hdom ↦ ?_⟩
  rw [Set.mem_singleton_iff] at hy hx; subst hy hx; exact StrictDominatesRel.irrefl hdom

/-- Unique nonempty maximal iterated pure reduction for `morganScalzoDomPayoff`. -/
theorem existsUnique_isMaximalPureReduction_morganScalzoDomPayoff :
    ∃! H : Fin 2 → Set ℝ, (∀ i, (H i).Nonempty) ∧
      IsMaximalPureReduction morganScalzoDomPayoff (fun _ ↦ Set.Icc (0 : ℝ) 1) H :=
  ⟨fun _ ↦ {1}, ⟨fun _ ↦ ⟨1, rfl⟩, isMaximalPureReduction_morganScalzoDomPayoff⟩,
    fun _ ⟨hneH, hmaxH⟩ ↦ hmaxH.eq_of_nonempty_of_isUpperPseudocontinuousOn
      isMaximalPureReduction_morganScalzoDomPayoff hneH (fun _ ↦ ⟨1, rfl⟩)
      (fun _ ↦ isCompact_Icc) fun i s _ ↦ isUpperPseudocontinuousOn_morganScalzoDomPayoff i s⟩

end ConcreteWitnesses

end GameTheory

end
