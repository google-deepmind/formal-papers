/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.Order.ScottLawson
public import Mathlib.Order.Sum.Order

/-!
# Weak Way-Below Relation, Exact Posets, Weak Domains, and the WWB Topology

Under standard Lean axioms, this module develops the weak way-below relation
`PaperLib.Order.WeakWayBelow` ($x \ll_w y$, testing only against nonempty upward-directed subsets
whose least upper bound is $y$ itself), its lower and upper cones `PaperLib.Order.weakWayBelowIio`
($\twoheaddownarrow_w x$) and `PaperLib.Order.weakWayBelowIoi` ($\twoheaduparrow_w x$), Mushburn's
basic properties (`PaperLib.Order.WayBelow.weakWayBelow`, `PaperLib.Order.WeakWayBelow.le`,
`PaperLib.Order.WeakWayBelow.mono_left`, `PaperLib.Order.bot_weakWayBelow`), coincidence with
`Order.WayBelow` on continuous preorders
(`PaperLib.Order.weakWayBelow_iff_wayBelow_of_isContinuousPreorder`), and the Coecke–Martin
characterization (`PaperLib.Order.weakWayBelow_iff_wayBelow_iff_trans_right`).

It then defines exact preorders (`PaperLib.Order.IsExact`), preorders with weakly increasing
$\ll_w$ (`PaperLib.Order.IsWeaklyIncreasing`), and weak domains (`PaperLib.Order.IsWeakDomain`),
establishes the Shen–Wu–Zhao characterization of exact preorders
(`PaperLib.Order.isExact_iff_exists_directedOn_subset_weakWayBelowIio`) and weak way-below
interpolation (`PaperLib.Order.WeakWayBelow.exists_between`), constructs Mushburn's weak way-below
topology (`PaperLib.Topology.wwb`, `PaperLib.Topology.wwbBasis`,
`PaperLib.Topology.HasWWBTopology`) with Mushburn's basis and Scott-coarsening theorems
(`PaperLib.Topology.hasWWBTopology_of_isExact`, `PaperLib.Topology.wwb_le_scott_of_isExact`,
`PaperLib.Topology.isOpen_wwb_of_isOpen_scott_of_isExact`), and proves the Shen–Wu–Zhao theorem
recovering `Order.WayBelow` and `Order.IsContinuousPreorder` under the Scott-closure
meet-continuity condition (`PaperLib.Order.wayBelow_of_weakWayBelow_of_scottClosure`,
`PaperLib.Order.isContinuousPreorder_of_exact_weaklyIncreasing_scottClosure`), together with
`[Nontrivial]` separation witnesses.

## Main definitions

- `PaperLib.Order.WeakWayBelow`, `PaperLib.Order.weakWayBelowIio`,
  `PaperLib.Order.weakWayBelowIoi`: the weak way-below relation $x \ll_w y$ and its lower and
  upper cones.
- `PaperLib.Order.IsExact`, `PaperLib.Order.IsWeaklyIncreasing`, `PaperLib.Order.IsWeakDomain`:
  exact preorders, preorders with weakly increasing $\ll_w$, and weak domains.
- `PaperLib.Topology.wwbBasis`, `PaperLib.Topology.wwb`, `PaperLib.Topology.HasWWBTopology`:
  the weak way-below (WWB) topology and its canonical upper-cone subbasis.

## Main results

- `PaperLib.Order.WayBelow.weakWayBelow`, `PaperLib.Order.WeakWayBelow.le`,
  `PaperLib.Order.WeakWayBelow.mono_left`, `PaperLib.Order.bot_weakWayBelow`: Mushburn's basic
  laws for $\ll_w$.
- `PaperLib.Order.weakWayBelow_iff_wayBelow_of_isContinuousPreorder`,
  `PaperLib.Order.weakWayBelow_iff_wayBelow_iff_trans_right`: coincidence of $\ll_w$ and $\ll$
  on continuous preorders and Coecke–Martin's right-monotonicity characterization.
- `PaperLib.Order.isExact_iff_exists_directedOn_subset_weakWayBelowIio`,
  `PaperLib.Order.WeakWayBelow.exists_between`: Shen–Wu–Zhao's directed-subset characterization of
  exact preorders and interpolation of $\ll_w$.
- `PaperLib.Topology.hasWWBTopology_of_isExact`, `PaperLib.Topology.isOpen_iff_wwb_of_isExact`,
  `PaperLib.Topology.wwb_le_scott_of_isExact`,
  `PaperLib.Topology.isOpen_wwb_of_isOpen_scott_of_isExact`,
  `PaperLib.Topology.wwb_eq_scott_of_isContinuousPreorder`: Mushburn's basis theorem, openness
  characterization, comparison with the Scott topology, and equality on continuous preorders.
- `PaperLib.Order.wayBelow_of_weakWayBelow_of_scottClosure`,
  `PaperLib.Order.isContinuousPreorder_of_exact_weaklyIncreasing_scottClosure`: the Shen–Wu–Zhao
  continuity recovery theorem from Scott-closure meet-continuity.
- `[Nontrivial]` separation witnesses: `PaperLib.Order.isWeakDomain_bool`,
  `PaperLib.Topology.hasWWBTopology_bool`, `PaperLib.Order.not_isWeakDomain_nat`,
  `PaperLib.Order.not_isExact_withTop_nat_sum_nat`,
  `PaperLib.Order.isWeakDomain_punctured_bool_mul_withTop_nat`,
  `PaperLib.Topology.wwb_lt_scott_punctured_bool_mul_withTop_nat`,
  `PaperLib.Order.isExact_withTop_punctured`, and
  `PaperLib.Order.not_isWeaklyIncreasing_withTop_punctured`.

## References

* [G. Gierz, K. H. Hofmann, K. Keimel, J. D. Lawson, M. W. Mislove, and D. S. Scott,
  *A Compendium of Continuous Lattices*][gierz_et_al_1980], Springer-Verlag, Berlin-New York
  (1980), ISBN 3-540-10111-X, MR614752, `doi:10.1007/978-3-642-67678-9`.
* [J. Goubault-Larrecq, *Non-Hausdorff Topology and Domain Theory*][goubault_larrecq_2013],
  Cambridge University Press (2013), `doi:10.1017/cbo9781139524438`.
* Zhaorong He, Zhongqiang Yang, Dongsheng Zhao, *Quasiexact posets and the moderate
  meet-continuity*, arXiv:2211.14707 (2022) (source licensed under CC BY 4.0).

## Tags

domain theory, weak way-below, exact poset, weak domain, weak way-below topology, Scott topology
-/

public section

open Order Topology Set
open scoped Topology

namespace PaperLib

namespace Order

/-! ### Weak Way-Below Relation, Cones, and Mushburn–Coecke–Martin Properties -/

section WeakWayBelow

variable {P : Type*} [Preorder P]

/-- In a preorder `P`, `x` is *weak way below* `y` (`WeakWayBelow x y`) if every nonempty
upward-directed subset `D : Set P` having `y` as a least upper bound contains an element `d ∈ D`
with `x ≤ d`. -/
@[expose]
def WeakWayBelow (x y : P) : Prop :=
  ∀ ⦃D : Set P⦄, D.Nonempty → DirectedOn (· ≤ ·) D → IsLUB D y → ∃ d ∈ D, x ≤ d

/-- Unfolding equation for `PaperLib.Order.WeakWayBelow`. -/
theorem weakWayBelow_def (x y : P) :
    WeakWayBelow x y =
      (∀ ⦃D : Set P⦄, D.Nonempty → DirectedOn (· ≤ ·) D → IsLUB D y → ∃ d ∈ D, x ≤ d) :=
  rfl

/-- Characterization of `PaperLib.Order.WeakWayBelow`. -/
@[grind =]
theorem weakWayBelow_iff {x y : P} :
    WeakWayBelow x y ↔
      ∀ ⦃D : Set P⦄, D.Nonempty → DirectedOn (· ≤ ·) D → IsLUB D y → ∃ d ∈ D, x ≤ d :=
  Iff.rfl

/-- The weak way-below lower cone `{y : P | WeakWayBelow y x}` of an element `x` in a preorder
`P`. -/
@[expose]
def weakWayBelowIio (x : P) : Set P :=
  {y : P | WeakWayBelow y x}

/-- Unfolding equation for `PaperLib.Order.weakWayBelowIio`. -/
theorem weakWayBelowIio_def (x : P) : weakWayBelowIio x = {y : P | WeakWayBelow y x} :=
  rfl

/-- Membership in `PaperLib.Order.weakWayBelowIio x` is equivalent to
`PaperLib.Order.WeakWayBelow y x`. -/
@[simp, grind =]
theorem mem_weakWayBelowIio_iff {x y : P} : y ∈ weakWayBelowIio x ↔ WeakWayBelow y x :=
  Iff.rfl

/-- The weak way-below upper cone `{y : P | WeakWayBelow x y}` of an element `x` in a preorder
`P`. -/
@[expose]
def weakWayBelowIoi (x : P) : Set P :=
  {y : P | WeakWayBelow x y}

/-- Unfolding equation for `PaperLib.Order.weakWayBelowIoi`. -/
theorem weakWayBelowIoi_def (x : P) : weakWayBelowIoi x = {y : P | WeakWayBelow x y} :=
  rfl

/-- Membership in `PaperLib.Order.weakWayBelowIoi x` is equivalent to
`PaperLib.Order.WeakWayBelow x y`. -/
@[simp, grind =]
theorem mem_weakWayBelowIoi_iff {x y : P} : y ∈ weakWayBelowIoi x ↔ WeakWayBelow x y :=
  Iff.rfl

/-- If `x` is way below `y`, then `x` is weak way below `y`. -/
theorem WayBelow.weakWayBelow {x y : P} (h : WayBelow x y) : WeakWayBelow x y :=
  fun _ hne hdir hlub ↦ (wayBelow_iff.mp h) y hne hdir hlub le_rfl

/-- In any preorder `P`, `WeakWayBelow x y` implies `x ≤ y`. -/
theorem WeakWayBelow.le {x y : P} (h : WeakWayBelow x y) : x ≤ y := by
  obtain ⟨d, hd, hxd⟩ :=
    (weakWayBelow_iff.mp h) (Set.singleton_nonempty y) (directedOn_singleton y) isLUB_singleton
  exact hxd.trans (Set.mem_singleton_iff.mp hd).le

/-- `WeakWayBelow` is antitone in its left argument. -/
theorem WeakWayBelow.mono_left {x y z : P} (hxy : x ≤ y) (hyz : WeakWayBelow y z) :
    WeakWayBelow x z :=
  fun _ hne hdir hlub ↦
    let ⟨d, hdD, hyd⟩ := (weakWayBelow_iff.mp hyz) hne hdir hlub
    ⟨d, hdD, hxy.trans hyd⟩

/-- In a preorder with a bottom element `⊥`, `⊥` is weak way below every element `x`. -/
@[simp 1100]
theorem bot_weakWayBelow [OrderBot P] (x : P) : WeakWayBelow ⊥ x :=
  fun _ ⟨d, hd⟩ _ _ ↦ ⟨d, hd, bot_le⟩

/-- For every `x : P`, the weak way-below lower cone `weakWayBelowIio x` is a lower set. -/
theorem isLowerSet_weakWayBelowIio (x : P) : IsLowerSet (weakWayBelowIio x) :=
  fun _ _ hy'y hy ↦ hy.mono_left hy'y

/-- Every weak way-below lower cone `weakWayBelowIio x` is contained in `Set.Iic x`. -/
theorem weakWayBelowIio_subset_Iic (x : P) : weakWayBelowIio x ⊆ Set.Iic x :=
  fun _ hy ↦ hy.le

/-- `weakWayBelowIoi` is antitone: `x₁ ≤ x₂` implies `weakWayBelowIoi x₂ ⊆ weakWayBelowIoi x₁`. -/
theorem weakWayBelowIoi_antitone : Antitone (weakWayBelowIoi : P → Set P) :=
  fun _ _ h₁₂ _ h₂y ↦ h₂y.mono_left h₁₂

/-- Every weak way-below upper cone `weakWayBelowIoi x` is contained in `Set.Ici x`. -/
theorem weakWayBelowIoi_subset_Ici (x : P) : weakWayBelowIoi x ⊆ Set.Ici x :=
  fun _ hxy ↦ hxy.le

/-- In any continuous preorder `P`, `WeakWayBelow x y` coincides with `WayBelow x y`. -/
theorem weakWayBelow_iff_wayBelow_of_isContinuousPreorder [IsContinuousPreorder P] {x y : P} :
    WeakWayBelow x y ↔ WayBelow x y := by
  refine ⟨fun hxy ↦ ?_, WayBelow.weakWayBelow⟩
  obtain ⟨w, hw, hxw⟩ := (weakWayBelow_iff.mp hxy)
    (IsContinuousPreorder.nonempty_wayBelow y)
    (IsContinuousPreorder.directedOn_wayBelow y)
    (IsContinuousPreorder.isLUB_wayBelow y)
  exact hw.mono hxw le_rfl

/-- **Coecke–Martin Characterization**: on any preorder `P`, `WeakWayBelow` coincides with
`WayBelow` if and only if `WeakWayBelow` is monotone in its right argument. -/
theorem weakWayBelow_iff_wayBelow_iff_trans_right :
    (∀ x y : P, WeakWayBelow x y ↔ WayBelow x y) ↔
      (∀ x y z : P, WeakWayBelow x y → y ≤ z → WeakWayBelow x z) := by
  refine ⟨fun h x y z hxy hyz ↦ ?_, fun h x y ↦ ⟨fun hxy D u hne hdir hlub hyu ↦ ?_, ?_⟩⟩
  · exact ((h x z).mpr (((h x y).mp hxy).mono le_rfl hyz))
  · exact (weakWayBelow_iff.mp (h x y u hxy hyu)) hne hdir hlub
  · exact WayBelow.weakWayBelow

end WeakWayBelow

/-! ### Exact Preorders, Weakly Increasing $\ll_w$, and Weak Domains -/

/-- A preorder `P` is *exact* if for every `x : P`, the weak way-below lower cone
`weakWayBelowIio x` is nonempty, upward-directed, and has `x` as a least upper bound. -/
class IsExact (P : Type*) [Preorder P] : Prop where
  /-- Every element has at least one element weak way below it. -/
  nonempty_weakWayBelow : ∀ x : P, (weakWayBelowIio x).Nonempty
  /-- The weak way-below lower cone of every element is upward-directed. -/
  directedOn_weakWayBelow : ∀ x : P, DirectedOn (· ≤ ·) (weakWayBelowIio x)
  /-- Every element is a least upper bound of its weak way-below lower cone. -/
  isLUB_weakWayBelow : ∀ x : P, IsLUB (weakWayBelowIio x) x

/-- A preorder `P` has *weakly increasing* weak way-below relation (`IsWeaklyIncreasing P`) if
`WeakWayBelow x y`, `y ≤ z`, and `WeakWayBelow z u` imply `WeakWayBelow x z`. -/
class IsWeaklyIncreasing (P : Type*) [Preorder P] : Prop where
  /-- Weak right-monotonicity of `WeakWayBelow` witnessed by an upper `WeakWayBelow` step. -/
  weakWayBelow_of_le_of_weakWayBelow :
    ∀ ⦃x y z u : P⦄, WeakWayBelow x y → y ≤ z → WeakWayBelow z u → WeakWayBelow x z

/-- A partial order `P` is a *weak domain* if it is directed-complete, exact, and has weakly
increasing weak way-below relation. -/
class IsWeakDomain (P : Type*) [PartialOrder P] : Prop extends
    IsDirectedComplete P, IsExact P, IsWeaklyIncreasing P

section ExactAndWeakDomains

variable {P : Type*} [Preorder P]

/-- Unfolding characterization of `Order.IsExact`. -/
@[grind =]
theorem isExact_iff :
    IsExact P ↔
      (∀ x : P, (weakWayBelowIio x).Nonempty) ∧
        (∀ x : P, DirectedOn (· ≤ ·) (weakWayBelowIio x)) ∧
        (∀ x : P, IsLUB (weakWayBelowIio x) x) :=
  ⟨fun h ↦ ⟨h.nonempty_weakWayBelow, h.directedOn_weakWayBelow, h.isLUB_weakWayBelow⟩,
    fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-- Every continuous preorder is exact. -/
theorem IsExact.of_isContinuousPreorder [IsContinuousPreorder P] : IsExact P := by
  have hset : ∀ x : P, weakWayBelowIio x = {y : P | WayBelow y x} := fun x ↦ by
    ext y
    exact weakWayBelow_iff_wayBelow_of_isContinuousPreorder
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩ <;> rw [hset x]
  · exact IsContinuousPreorder.nonempty_wayBelow x
  · exact IsContinuousPreorder.directedOn_wayBelow x
  · exact IsContinuousPreorder.isLUB_wayBelow x

/-- Unfolding characterization of `Order.IsWeaklyIncreasing`. -/
@[grind =]
theorem isWeaklyIncreasing_iff :
    IsWeaklyIncreasing P ↔
      ∀ ⦃x y z u : P⦄, WeakWayBelow x y → y ≤ z → WeakWayBelow z u → WeakWayBelow x z :=
  ⟨fun h ↦ h.weakWayBelow_of_le_of_weakWayBelow, fun h ↦ ⟨h⟩⟩

/-- Every continuous preorder has weakly increasing weak way-below relation. -/
theorem IsWeaklyIncreasing.of_isContinuousPreorder [IsContinuousPreorder P] :
    IsWeaklyIncreasing P := by
  refine ⟨fun x y z _ hxy hyz _ ↦ ?_⟩
  rw [weakWayBelow_iff_wayBelow_of_isContinuousPreorder] at hxy ⊢
  exact hxy.mono le_rfl hyz

/-- Unfolding characterization of `Order.IsWeakDomain`. -/
@[grind =]
theorem isWeakDomain_iff {Q : Type*} [PartialOrder Q] :
    IsWeakDomain Q ↔ IsDirectedComplete Q ∧ IsExact Q ∧ IsWeaklyIncreasing Q :=
  ⟨fun h ↦ ⟨h.toIsDirectedComplete, h.toIsExact, h.toIsWeaklyIncreasing⟩,
    fun ⟨h₁, h₂, h₃⟩ ↦ @IsWeakDomain.mk Q _ h₁ h₂ h₃⟩

/-- **Shen–Wu–Zhao Characterization of Exact Preorders**: a preorder `P` is exact if and only if
every element `x : P` is a least upper bound of some nonempty upward-directed subset
`D ⊆ weakWayBelowIio x`. -/
theorem isExact_iff_exists_directedOn_subset_weakWayBelowIio :
    IsExact P ↔
      ∀ x : P, ∃ D : Set P,
        D.Nonempty ∧ DirectedOn (· ≤ ·) D ∧ D ⊆ weakWayBelowIio x ∧ IsLUB D x := by
  refine ⟨fun h x ↦ ⟨weakWayBelowIio x, h.nonempty_weakWayBelow x, h.directedOn_weakWayBelow x,
    Subset.rfl, h.isLUB_weakWayBelow x⟩, fun h ↦ ?_⟩
  choose D hDne hDdir hDsub hDlub using h
  refine ⟨fun x ↦ (hDne x).mono (hDsub x), fun x a ha b hb ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨d₁, hd₁, had₁⟩ := (weakWayBelow_iff.mp ha) (hDne x) (hDdir x) (hDlub x)
    obtain ⟨d₂, hd₂, hbd₂⟩ := (weakWayBelow_iff.mp hb) (hDne x) (hDdir x) (hDlub x)
    obtain ⟨d, hd, hd₁d, hd₂d⟩ := hDdir x d₁ hd₁ d₂ hd₂
    exact ⟨d, hDsub x hd, had₁.trans hd₁d, hbd₂.trans hd₂d⟩
  · exact ⟨fun _ hy ↦ WeakWayBelow.le hy,
      fun b hb ↦ (hDlub x).2 fun d hd ↦ hb (hDsub x hd)⟩

/-- **Weak Way-Below Interpolation**: in any exact preorder `P` with weakly increasing
`WeakWayBelow`, if `WeakWayBelow x y` then there exists `w : P` with `WeakWayBelow x w` and
`WeakWayBelow w y`. -/
theorem WeakWayBelow.exists_between [IsExact P] [IsWeaklyIncreasing P] {x y : P}
    (hxy : WeakWayBelow x y) : ∃ w : P, WeakWayBelow x w ∧ WeakWayBelow w y := by
  let A : Set P := {w : P | ∃ c : P, WeakWayBelow w c ∧ WeakWayBelow c y}
  have hAne : A.Nonempty := by
    obtain ⟨c, hcy⟩ := IsExact.nonempty_weakWayBelow y
    obtain ⟨w, hwc⟩ := IsExact.nonempty_weakWayBelow c
    exact ⟨w, c, hwc, hcy⟩
  have hAdir : DirectedOn (· ≤ ·) A := by
    rintro w₁ ⟨c₁, hw₁c₁, hc₁y⟩ w₂ ⟨c₂, hw₂c₂, hc₂y⟩
    obtain ⟨c, hcy, hc₁c, hc₂c⟩ := IsExact.directedOn_weakWayBelow y c₁ hc₁y c₂ hc₂y
    have hw₁c : WeakWayBelow w₁ c :=
      IsWeaklyIncreasing.weakWayBelow_of_le_of_weakWayBelow hw₁c₁ hc₁c hcy
    have hw₂c : WeakWayBelow w₂ c :=
      IsWeaklyIncreasing.weakWayBelow_of_le_of_weakWayBelow hw₂c₂ hc₂c hcy
    obtain ⟨w, hwc, hw₁w, hw₂w⟩ := IsExact.directedOn_weakWayBelow c w₁ hw₁c w₂ hw₂c
    exact ⟨w, ⟨c, hwc, hcy⟩, hw₁w, hw₂w⟩
  have hAlub : IsLUB A y := by
    refine ⟨fun _ ⟨_, hwc, hcy⟩ ↦ hwc.le.trans hcy.le, fun b hb ↦ ?_⟩
    exact (IsExact.isLUB_weakWayBelow y).2 fun c hcy ↦
      (IsExact.isLUB_weakWayBelow c).2 fun w hwc ↦ hb ⟨c, hwc, hcy⟩
  obtain ⟨w₀, ⟨c, hw₀c, hcy⟩, hxw₀⟩ := (weakWayBelow_iff.mp hxy) hAne hAdir hAlub
  exact ⟨c, hw₀c.mono_left hxw₀, hcy⟩

end ExactAndWeakDomains

end Order

/-! ### Weak Way-Below (WWB) Topology -/

namespace Topology

section WWBTopology

/-- The family of weak way-below upper cones `PaperLib.Order.weakWayBelowIoi x` (`x : P`) forming
the canonical subbasis (and basis for exact preorders) of Mushburn's weak way-below topology. -/
@[expose]
def wwbBasis (P : Type*) [Preorder P] : Set (Set P) :=
  Set.range (Order.weakWayBelowIoi : P → Set P)

/-- Unfolding equation for `PaperLib.Topology.wwbBasis`. -/
theorem wwbBasis_def (P : Type*) [Preorder P] :
    wwbBasis P = Set.range (Order.weakWayBelowIoi : P → Set P) :=
  rfl

/-- **Weak Way-Below (WWB) Topology**: the topology on a preorder `P` generated by all weak
way-below upper cones `PaperLib.Order.weakWayBelowIoi x`. -/
@[expose, instance_reducible]
def wwb (P : Type*) [Preorder P] : TopologicalSpace P :=
  TopologicalSpace.generateFrom (wwbBasis P)

/-- Unfolding equation for `PaperLib.Topology.wwb`. -/
theorem wwb_def (P : Type*) [Preorder P] :
    wwb P = TopologicalSpace.generateFrom (wwbBasis P) :=
  rfl

/-- Predicate stating that `PaperLib.Topology.wwbBasis P` is a topological basis for
`PaperLib.Topology.wwb P`. -/
@[expose]
def HasWWBTopology (P : Type*) [Preorder P] : Prop :=
  @TopologicalSpace.IsTopologicalBasis P (wwb P) (wwbBasis P)

/-- Unfolding equation for `PaperLib.Topology.HasWWBTopology`. -/
theorem hasWWBTopology_def (P : Type*) [Preorder P] :
    HasWWBTopology P = @TopologicalSpace.IsTopologicalBasis P (wwb P) (wwbBasis P) :=
  rfl

section WWBTopologyAPI

variable {P : Type*} [Preorder P]

/-- Membership in `PaperLib.Topology.wwbBasis P` means being `PaperLib.Order.weakWayBelowIoi x`
for some `x : P`. -/
@[grind =]
theorem mem_wwbBasis_iff {U : Set P} :
    U ∈ wwbBasis P ↔ ∃ x : P, Order.weakWayBelowIoi x = U :=
  Iff.rfl

/-- Characterization of `PaperLib.Topology.HasWWBTopology`. -/
@[grind =]
theorem hasWWBTopology_iff :
    HasWWBTopology P ↔ @TopologicalSpace.IsTopologicalBasis P (wwb P) (wwbBasis P) :=
  Iff.rfl

/-- Every weak way-below upper cone `PaperLib.Order.weakWayBelowIoi x` is open in the WWB
topology. -/
theorem isOpen_weakWayBelowIoi_wwb (x : P) : IsOpen[wwb P] (Order.weakWayBelowIoi x) :=
  TopologicalSpace.GenerateOpen.basic _ (mem_wwbBasis_iff.mpr ⟨x, rfl⟩)

/-- **Mushburn's Basis Theorem**: on any exact preorder `P`, the weak way-below upper cones
`PaperLib.Order.weakWayBelowIoi x` form a topological basis for the WWB topology
`PaperLib.Topology.wwb P`. -/
theorem hasWWBTopology_of_isExact [Order.IsExact P] : HasWWBTopology P := by
  refine @TopologicalSpace.IsTopologicalBasis.mk P (wwb P) (wwbBasis P) ?_ ?_ rfl
  · rintro _ ⟨x₁, rfl⟩ _ ⟨x₂, rfl⟩ y ⟨hy₁, hy₂⟩
    obtain ⟨x₃, hy₃, hx₁₃, hx₂₃⟩ := Order.IsExact.directedOn_weakWayBelow y x₁ hy₁ x₂ hy₂
    exact ⟨Order.weakWayBelowIoi x₃, ⟨x₃, rfl⟩, hy₃,
      Set.subset_inter (Order.weakWayBelowIoi_antitone hx₁₃)
        (Order.weakWayBelowIoi_antitone hx₂₃)⟩
  · refine Set.sUnion_eq_univ_iff.mpr fun y ↦ ?_
    obtain ⟨x, hxy⟩ := Order.IsExact.nonempty_weakWayBelow y
    exact ⟨Order.weakWayBelowIoi x, ⟨x, rfl⟩, hxy⟩

/-- On any exact preorder `P`, a set `U` is open in `PaperLib.Topology.wwb P` if and only if every
`y ∈ U` admits `x` with `PaperLib.Order.WeakWayBelow x y` and
`PaperLib.Order.weakWayBelowIoi x ⊆ U`. -/
theorem isOpen_iff_wwb_of_isExact [Order.IsExact P] {U : Set P} :
    IsOpen[wwb P] U ↔ ∀ y ∈ U, ∃ x : P, Order.WeakWayBelow x y ∧ Order.weakWayBelowIoi x ⊆ U := by
  have hB : @TopologicalSpace.IsTopologicalBasis P (wwb P) (wwbBasis P) :=
    hasWWBTopology_of_isExact
  rw [@TopologicalSpace.IsTopologicalBasis.isOpen_iff P (wwb P) U (wwbBasis P) hB]
  constructor
  · intro h y hyU
    obtain ⟨_, ⟨x, rfl⟩, hxy, hxU⟩ := h y hyU
    exact ⟨x, hxy, hxU⟩
  · intro h y hyU
    obtain ⟨x, hxy, hxU⟩ := h y hyU
    exact ⟨Order.weakWayBelowIoi x, ⟨x, rfl⟩, hxy, hxU⟩

/-- **Mushburn's Comparison Theorem**: on any exact preorder `P`, the WWB topology is finer than
the Scott topology (`wwb P ≤ scott P Set.univ`). -/
theorem wwb_le_scott_of_isExact [Order.IsExact P] : wwb P ≤ scott P Set.univ := by
  intro U hU
  let tS : TopologicalSpace P := scott P Set.univ
  have hIS : @IsScott P Set.univ _ tS := ⟨rfl⟩
  have hUboth := (@IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn P Set.univ _ tS U hIS).mp hU
  have hUinacc : DirSupInacc U := dirSupInaccOn_univ.mp hUboth.2
  rw [@isOpen_iff_forall_mem_open P (wwb P) U]
  intro y hyU
  obtain ⟨x, hxy, hxU⟩ := hUinacc (Order.IsExact.nonempty_weakWayBelow y)
    (Order.IsExact.directedOn_weakWayBelow y) (Order.IsExact.isLUB_weakWayBelow y) hyU
  exact ⟨Order.weakWayBelowIoi x,
    (Order.weakWayBelowIoi_subset_Ici x).trans (hUboth.1.Ici_subset hxU),
    isOpen_weakWayBelowIoi_wwb x, hxy⟩

/-- Every Scott-open set in an exact preorder `P` is open in the WWB topology
`PaperLib.Topology.wwb P`. -/
theorem isOpen_wwb_of_isOpen_scott_of_isExact [Order.IsExact P] {U : Set P}
    (hU : IsOpen[scott P Set.univ] U) : IsOpen[wwb P] U :=
  wwb_le_scott_of_isExact U hU

/-- On any continuous preorder `P`, the WWB topology coincides with the Scott topology. -/
theorem wwb_eq_scott_of_isContinuousPreorder [IsContinuousPreorder P] :
    wwb P = scott P Set.univ := by
  have hEx : Order.IsExact P := Order.IsExact.of_isContinuousPreorder
  have hBasisW : @TopologicalSpace.IsTopologicalBasis P (wwb P) (wwbBasis P) :=
    hasWWBTopology_of_isExact
  let tS : TopologicalSpace P := scott P Set.univ
  have hIS : @IsScott P Set.univ _ tS := ⟨rfl⟩
  have hBasisS : @TopologicalSpace.IsTopologicalBasis P tS (Set.range wayBelowIoi) :=
    @IsScott.isTopologicalBasis_wayBelowIoi P _ tS hIS _
  have hEqRange : wwbBasis P = Set.range (wayBelowIoi : P → Set P) := by
    ext U
    simp only [mem_wwbBasis_iff, Set.mem_range]
    refine exists_congr fun x ↦ ?_
    have hcone : Order.weakWayBelowIoi x = wayBelowIoi x := by
      ext y
      exact Order.weakWayBelow_iff_wayBelow_of_isContinuousPreorder
    rw [hcone]
  have hwEq := @TopologicalSpace.IsTopologicalBasis.eq_generateFrom P (wwb P) (wwbBasis P) hBasisW
  have hsEq := @TopologicalSpace.IsTopologicalBasis.eq_generateFrom P tS
    (Set.range wayBelowIoi) hBasisS
  rw [hwEq, hEqRange, ← hsEq]

end WWBTopologyAPI

end WWBTopology

end Topology

/-! ### Shen–Wu–Zhao Theorem: Recovering Continuity via Scott-Closure Meet-Continuity -/

namespace Order

section ShenWuZhao

/-- **Shen–Wu–Zhao Theorem (Way-Below Recovery)**: in an exact preorder `P` with weakly increasing
`WeakWayBelow`, if every `x ≤ u` with `IsLUB D u` (for nonempty upward-directed `D`) lies in the
Scott closure of `lowerClosure D ∩ Set.Iic x`, then `WeakWayBelow` implies `WayBelow`. -/
theorem wayBelow_of_weakWayBelow_of_scottClosure {P : Type*} [Preorder P] [IsExact P]
    [IsWeaklyIncreasing P]
    (hMC : ∀ ⦃x : P⦄ ⦃D : Set P⦄ ⦃u : P⦄, D.Nonempty → DirectedOn (· ≤ ·) D → IsLUB D u →
      x ≤ u → x ∈ @closure P (scott P Set.univ) ((lowerClosure D : Set P) ∩ Set.Iic x))
    ⦃x y : P⦄ (hxy : WeakWayBelow x y) : WayBelow x y := by
  intro D u hDne hDdir hDlub hyu
  obtain ⟨w, hxw, hwy⟩ := hxy.exists_between
  let F : Set P := {z : P | z ≤ w ∧ ¬ WeakWayBelow x z}
  have hFlow : IsLowerSet F := by
    rintro z' z hz'z ⟨hzw, hnot⟩
    refine ⟨hz'z.trans hzw, fun hxz' ↦ hnot ?_⟩
    exact IsWeaklyIncreasing.weakWayBelow_of_le_of_weakWayBelow hxz' hz'z (hwy.mono_left hzw)
  have hFdir : DirSupClosed F := by
    intro E hEF hEne hEdir v hElub
    refine ⟨hElub.2 fun e he ↦ (hEF he).1, fun hxv ↦ ?_⟩
    obtain ⟨w', hxw', hw'v⟩ := hxv.exists_between
    obtain ⟨e, heE, hw'e⟩ := (weakWayBelow_iff.mp hw'v) hEne hEdir hElub
    have heF := hEF heE
    exact heF.2 (IsWeaklyIncreasing.weakWayBelow_of_le_of_weakWayBelow
      hxw' hw'e (hwy.mono_left heF.1))
  let tS : TopologicalSpace P := scott P Set.univ
  have hIS : @IsScott P Set.univ _ tS := ⟨rfl⟩
  have hFcl : IsClosed[tS] F :=
    (@IsScott.isClosed_iff_isLowerSet_and_dirSupClosed P _ tS F hIS).mpr ⟨hFlow, hFdir⟩
  by_contra hno
  push Not at hno
  have hsub : ((lowerClosure D : Set P) ∩ Set.Iic w) ⊆ F := by
    rintro z ⟨⟨d, hdD, hzd⟩, hzw⟩
    exact ⟨hzw, fun hxz ↦ hno d hdD (hxz.le.trans hzd)⟩
  have hwcl : w ∈ @closure P tS ((lowerClosure D : Set P) ∩ Set.Iic w) :=
    hMC hDne hDdir hDlub (hwy.le.trans hyu)
  have hcl : @closure P tS ((lowerClosure D : Set P) ∩ Set.Iic w) ⊆ F :=
    @closure_minimal P tS _ F hsub hFcl
  exact (hcl hwcl).2 hxw

/-- **Shen–Wu–Zhao Continuity Theorem**: an exact preorder `P` with weakly increasing
`WeakWayBelow` satisfying the Scott-closure meet-continuity condition is a continuous preorder. -/
theorem isContinuousPreorder_of_exact_weaklyIncreasing_scottClosure {P : Type*} [Preorder P]
    [IsExact P] [IsWeaklyIncreasing P]
    (hMC : ∀ ⦃x : P⦄ ⦃D : Set P⦄ ⦃u : P⦄, D.Nonempty → DirectedOn (· ≤ ·) D → IsLUB D u →
      x ≤ u → x ∈ @closure P (scott P Set.univ) ((lowerClosure D : Set P) ∩ Set.Iic x)) :
    IsContinuousPreorder P := by
  have hset : ∀ a : P, {x : P | WayBelow x a} = weakWayBelowIio a := fun a ↦ by
    ext x
    exact ⟨WayBelow.weakWayBelow, fun h ↦ wayBelow_of_weakWayBelow_of_scottClosure hMC h⟩
  refine ⟨fun a ↦ ?_, fun a ↦ ?_, fun a ↦ ?_⟩ <;> rw [hset a]
  · exact IsExact.nonempty_weakWayBelow a
  · exact IsExact.directedOn_weakWayBelow a
  · exact IsExact.isLUB_weakWayBelow a

end ShenWuZhao

/-! ### `[Nontrivial]` Positive and Negative Witnesses -/

section Witnesses

/-- Positive `[Nontrivial]` witness: `Bool` is an exact poset. -/
theorem isExact_bool : IsExact Bool := by
  have : IsContinuousPreorder Bool := inferInstance
  exact IsExact.of_isContinuousPreorder

/-- Positive `[Nontrivial]` witness: `Bool` has weakly increasing `WeakWayBelow`. -/
theorem isWeaklyIncreasing_bool : IsWeaklyIncreasing Bool := by
  have : IsContinuousPreorder Bool := inferInstance
  exact IsWeaklyIncreasing.of_isContinuousPreorder

/-- Positive `[Nontrivial]` witness: `Bool` is a weak domain. -/
theorem isWeakDomain_bool : IsWeakDomain Bool :=
  { toIsDirectedComplete := inferInstance
    toIsExact := isExact_bool
    toIsWeaklyIncreasing := isWeaklyIncreasing_bool }

/-- Positive `[Nontrivial]` witness: `ℕ` is an exact poset. -/
theorem isExact_nat : IsExact ℕ :=
  IsExact.of_isContinuousPreorder

/-- Positive `[Nontrivial]` witness: `ℕ` has weakly increasing `WeakWayBelow`. -/
theorem isWeaklyIncreasing_nat : IsWeaklyIncreasing ℕ :=
  IsWeaklyIncreasing.of_isContinuousPreorder

/-- Separation witness: `ℕ` is exact and has weakly increasing `WeakWayBelow`, yet is not a weak
domain because `ℕ` is not directed-complete. -/
theorem not_isWeakDomain_nat : ¬ IsWeakDomain ℕ :=
  fun h ↦ not_isDirectedComplete_nat h.toIsDirectedComplete

/-- On `WithTop (ℕ ⊕ ℕ)`, no element is weak way below `⊤`, because `⊤` is the least upper bound
of both disjoint infinite chains `Sum.inl '' Set.univ` and `Sum.inr '' Set.univ`. -/
theorem weakWayBelowIio_top_withTop_nat_sum_nat :
    weakWayBelowIio (⊤ : WithTop (ℕ ⊕ ℕ)) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  let inl : ℕ → WithTop (ℕ ⊕ ℕ) := fun n ↦ ((Sum.inl n : ℕ ⊕ ℕ) : WithTop (ℕ ⊕ ℕ))
  let inr : ℕ → WithTop (ℕ ⊕ ℕ) := fun n ↦ ((Sum.inr n : ℕ ⊕ ℕ) : WithTop (ℕ ⊕ ℕ))
  have dir_of_mono : ∀ f : ℕ → WithTop (ℕ ⊕ ℕ), Monotone f → DirectedOn (· ≤ ·) (Set.range f) := by
    rintro f hf _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    exact ⟨f (max m n), ⟨max m n, rfl⟩, hf (le_max_left m n), hf (le_max_right m n)⟩
  have hD₁dir : DirectedOn (· ≤ ·) (Set.range inl) :=
    dir_of_mono inl fun _ _ h ↦ WithTop.coe_le_coe.mpr (Sum.inl_le_inl_iff.mpr h)
  have hD₂dir : DirectedOn (· ≤ ·) (Set.range inr) :=
    dir_of_mono inr fun _ _ h ↦ WithTop.coe_le_coe.mpr (Sum.inr_le_inr_iff.mpr h)
  have hD₁lub : IsLUB (Set.range inl) (⊤ : WithTop (ℕ ⊕ ℕ)) := by
    refine ⟨fun _ _ ↦ le_top, fun u hu ↦ ?_⟩
    cases u with
    | top => exact le_rfl
    | coe s =>
      rcases s with n | m
      · have hn : n + 1 ≤ n := Sum.inl_le_inl_iff.mp (WithTop.coe_le_coe.mp (hu ⟨n + 1, rfl⟩))
        omega
      · exact False.elim (Sum.not_inl_le_inr (WithTop.coe_le_coe.mp (hu ⟨0, rfl⟩)))
  have hD₂lub : IsLUB (Set.range inr) (⊤ : WithTop (ℕ ⊕ ℕ)) := by
    refine ⟨fun _ _ ↦ le_top, fun u hu ↦ ?_⟩
    cases u with
    | top => exact le_rfl
    | coe s =>
      rcases s with n | m
      · exact False.elim (Sum.not_inr_le_inl (WithTop.coe_le_coe.mp (hu ⟨0, rfl⟩)))
      · have hm : m + 1 ≤ m := Sum.inr_le_inr_iff.mp (WithTop.coe_le_coe.mp (hu ⟨m + 1, rfl⟩))
        omega
  obtain ⟨_, ⟨n, rfl⟩, hxn⟩ :=
    (weakWayBelow_iff.mp hx) (Set.range_nonempty inl) hD₁dir hD₁lub
  obtain ⟨_, ⟨m, rfl⟩, hxm⟩ :=
    (weakWayBelow_iff.mp hx) (Set.range_nonempty inr) hD₂dir hD₂lub
  cases x with
  | top => exact WithTop.coe_ne_top (top_le_iff.mp hxn)
  | coe s =>
    rcases s with k | k
    · exact Sum.not_inl_le_inr (WithTop.coe_le_coe.mp hxm)
    · exact Sum.not_inr_le_inl (WithTop.coe_le_coe.mp hxn)

/-- Negative `[Nontrivial]` witness: `WithTop (ℕ ⊕ ℕ)` is not exact, since `weakWayBelowIio ⊤`
is empty. -/
theorem not_isExact_withTop_nat_sum_nat : ¬ IsExact (WithTop (ℕ ⊕ ℕ)) := by
  intro h
  obtain ⟨x, hx⟩ := h.nonempty_weakWayBelow ⊤
  rw [weakWayBelowIio_top_withTop_nat_sum_nat] at hx
  exact hx

/-- Negative `[Nontrivial]` witness: `WithTop (ℕ ⊕ ℕ)` is not a weak domain. -/
theorem not_isWeakDomain_withTop_nat_sum_nat : ¬ IsWeakDomain (WithTop (ℕ ⊕ ℕ)) :=
  fun h ↦ not_isExact_withTop_nat_sum_nat h.toIsExact

private lemma punctured_eq_top_of_snd_top
    {x : {p : Bool × WithTop ℕ // p ≠ (false, ⊤)}} (hx : x.val.2 = ⊤) :
    x = ⟨(true, ⊤), by decide⟩ := by
  rcases x with ⟨⟨b, w⟩, hbw⟩
  cases b
  · exact False.elim (hbw (Prod.ext rfl hx))
  · exact Subtype.ext (Prod.ext rfl hx)

private lemma punctured_le_top (x : {p : Bool × WithTop ℕ // p ≠ (false, ⊤)}) :
    x ≤ ⟨(true, ⊤), by decide⟩ :=
  ⟨Bool.le_true _, le_top⟩

private lemma punctured_exists_ub_of_fin_nat
    {D : Set {p : Bool × WithTop ℕ // p ≠ (false, ⊤)}}
    (hDne : D.Nonempty) (hDdir : DirectedOn (· ≤ ·) D)
    (hfin : ∀ d ∈ D, d.val.2 ≠ ⊤) (hbdd : ∃ m : ℕ, ∀ d ∈ D, d.val.2 ≤ ↑m) :
    ∃ d ∈ D, ∀ e ∈ D, e ≤ d := by
  classical
  obtain ⟨m, hm⟩ := hbdd
  let S : Set ℕ := {k : ℕ | ∃ d ∈ D, d.val.2 = ↑k}
  have hSne : S.Nonempty := by
    obtain ⟨d₀, hd₀⟩ := hDne
    cases hw : d₀.val.2 with
    | top => exact False.elim (hfin d₀ hd₀ hw)
    | coe k => exact ⟨k, d₀, hd₀, hw⟩
  have hSbdd : BddAbove S := ⟨m, fun k ⟨d, hdD, hdk⟩ ↦ by
    have hdm := hm d hdD
    rw [hdk] at hdm
    exact WithTop.coe_le_coe.mp hdm⟩
  let M : ℕ := sSup S
  obtain ⟨d₁, hd₁D, hd₁M⟩ := Nat.sSup_mem hSne hSbdd
  have hle_M : ∀ e ∈ D, e.val.2 ≤ ↑M := fun e heD ↦ by
    cases hew : e.val.2 with
    | top => exact False.elim (hfin e heD hew)
    | coe k => exact WithTop.coe_le_coe.mpr (le_csSup hSbdd ⟨e, heD, hew⟩)
  by_cases htrue : ∃ d₀ ∈ D, d₀.val.1 = true
  · obtain ⟨d₀, hd₀D, hd₀t⟩ := htrue
    obtain ⟨d, hdD, hd₀d, hd₁d⟩ := hDdir d₀ hd₀D d₁ hd₁D
    have hdt : d.val.1 = true := Bool.eq_true_of_true_le (hd₀t ▸ hd₀d.1)
    have hdM : d.val.2 = ↑M := by
      cases hw : d.val.2 with
      | top => exact False.elim (hfin d hdD hw)
      | coe k =>
        have hkM : k ≤ M := le_csSup hSbdd ⟨d, hdD, hw⟩
        have hMk : M ≤ k := by
          have h : d₁.val.2 ≤ d.val.2 := hd₁d.2
          rw [hd₁M, hw] at h
          exact WithTop.coe_le_coe.mp h
        exact WithTop.coe_eq_coe.mpr (le_antisymm hkM hMk)
    exact ⟨d, hdD, fun e heD ↦ ⟨hdt ▸ Bool.le_true _, hdM ▸ hle_M e heD⟩⟩
  · push Not at htrue
    refine ⟨d₁, hd₁D, fun e heD ↦ ⟨?_, hd₁M ▸ hle_M e heD⟩⟩
    have hef : e.val.1 = false := Bool.eq_false_iff.mpr (htrue e heD)
    change e.val.1 ≤ d₁.val.1
    rw [hef]
    exact Bool.false_le _

private lemma punctured_isLUB_top_of_unbdd
    {D : Set {p : Bool × WithTop ℕ // p ≠ (false, ⊤)}}
    (hunbdd : ∀ m : ℕ, ∃ d ∈ D, (↑m : WithTop ℕ) < d.val.2) :
    IsLUB D ⟨(true, ⊤), by decide⟩ := by
  refine ⟨fun d _ ↦ ⟨Bool.le_true _, le_top⟩, fun ⟨⟨b, w⟩, hbw⟩ hu ↦ ?_⟩
  cases w with
  | top =>
    cases b with
    | false => exact False.elim (hbw rfl)
    | true => exact ⟨le_rfl, le_rfl⟩
  | coe m =>
    obtain ⟨d, hdD, hmd⟩ := hunbdd m
    exact False.elim (not_lt_of_ge (hu hdD).2 hmd)

private lemma punctured_isDirectedComplete :
    IsDirectedComplete {p : Bool × WithTop ℕ // p ≠ (false, ⊤)} := by
  let P := {p : Bool × WithTop ℕ // p ≠ (false, ⊤)}
  let topP : P := ⟨(true, ⊤), by decide⟩
  refine ⟨fun D hDne hDdir ↦ ?_⟩
  by_cases htop : topP ∈ D
  · exact ⟨topP, fun d _ ↦ ⟨Bool.le_true _, le_top⟩, fun _ hu ↦ hu htop⟩
  · have hfin : ∀ d ∈ D, d.val.2 ≠ ⊤ := fun d hd hw ↦ by
      rw [punctured_eq_top_of_snd_top hw] at hd; exact htop hd
    by_cases hbdd : ∃ m : ℕ, ∀ d ∈ D, d.val.2 ≤ ↑m
    · obtain ⟨d, hdD, hdub⟩ := punctured_exists_ub_of_fin_nat hDne hDdir hfin hbdd
      exact ⟨d, hdub, fun _ hu ↦ hu hdD⟩
    · push Not at hbdd
      exact ⟨topP, punctured_isLUB_top_of_unbdd hbdd⟩

private lemma punctured_weakWayBelow_self_of_ne_top
    {x : {p : Bool × WithTop ℕ // p ≠ (false, ⊤)}} (hx : x.val.2 ≠ ⊤) :
    WeakWayBelow x x := by
  intro D hDne hDdir hDlub
  cases hw : x.val.2 with
  | top => exact False.elim (hx hw)
  | coe m =>
    by_cases htop : (⟨(true, ⊤), by decide⟩ : {p : Bool × WithTop ℕ // p ≠ (false, ⊤)}) ∈ D
    · exact ⟨⟨(true, ⊤), by decide⟩, htop, ⟨Bool.le_true _, le_top⟩⟩
    · have hfin : ∀ d ∈ D, d.val.2 ≠ ⊤ := fun d hd hdt ↦ htop (punctured_eq_top_of_snd_top hdt ▸ hd)
      have hbdd : ∃ k : ℕ, ∀ d ∈ D, d.val.2 ≤ ↑k :=
        ⟨m, fun d hd ↦ by
          have hle := (hDlub.1 hd).2
          rwa [hw] at hle⟩
      obtain ⟨d, hdD, hdub⟩ := punctured_exists_ub_of_fin_nat hDne hDdir hfin hbdd
      exact ⟨d, hdD, hDlub.2 hdub⟩

private lemma punctured_weakWayBelow_false_top (k : ℕ) :
    WeakWayBelow (⟨(false, ↑k), by simp⟩ : {p : Bool × WithTop ℕ // p ≠ (false, ⊤)})
      ⟨(true, ⊤), by decide⟩ := by
  intro D _ _ hDlub
  by_contra hno
  push Not at hno
  have hub : ∀ d ∈ D, d ≤ (⟨(true, ↑k), by simp⟩ :
      {p : Bool × WithTop ℕ // p ≠ (false, ⊤)}) := by
    intro d hd
    refine ⟨Bool.le_true _, ?_⟩
    by_contra hk
    push Not at hk
    exact hno d hd ⟨Bool.false_le _, hk.le⟩
  have hle := (hDlub.2 hub).2
  exact WithTop.coe_ne_top (top_le_iff.mp hle)

private lemma punctured_not_weakWayBelow_true_top (k : ℕ) :
    ¬ WeakWayBelow (⟨(true, ↑k), by simp⟩ : {p : Bool × WithTop ℕ // p ≠ (false, ⊤)})
      ⟨(true, ⊤), by decide⟩ := by
  let P := {p : Bool × WithTop ℕ // p ≠ (false, ⊤)}
  intro h
  let f : ℕ → P := fun n ↦ ⟨(false, ↑n), by simp⟩
  have hDdir : DirectedOn (· ≤ ·) (Set.range f) := by
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    exact ⟨f (max m n), ⟨max m n, rfl⟩,
      ⟨le_rfl, WithTop.coe_le_coe.mpr (le_max_left m n)⟩,
      ⟨le_rfl, WithTop.coe_le_coe.mpr (le_max_right m n)⟩⟩
  have hDlub : IsLUB (Set.range f) ⟨(true, ⊤), by decide⟩ :=
    punctured_isLUB_top_of_unbdd fun m ↦ ⟨f (m + 1), ⟨m + 1, rfl⟩,
      WithTop.coe_lt_coe.mpr (Nat.lt_succ_self m)⟩
  obtain ⟨_, ⟨n, rfl⟩, hle⟩ := (weakWayBelow_iff.mp h) (Set.range_nonempty f) hDdir hDlub
  have htf : true ≤ false := hle.1
  exact absurd htf (by decide)

private lemma punctured_not_weakWayBelow_top_top :
    ¬ WeakWayBelow (⟨(true, ⊤), by decide⟩ : {p : Bool × WithTop ℕ // p ≠ (false, ⊤)})
      ⟨(true, ⊤), by decide⟩ :=
  fun h ↦ punctured_not_weakWayBelow_true_top 0
    (h.mono_left ⟨Bool.le_true _, le_top⟩)

private lemma punctured_eq_false_coe_of_wwb_top
    {a : {p : Bool × WithTop ℕ // p ≠ (false, ⊤)}}
    (ha : WeakWayBelow a ⟨(true, ⊤), by decide⟩) :
    ∃ m : ℕ, a = ⟨(false, ↑m), by simp⟩ := by
  rcases a with ⟨⟨b, w⟩, hbw⟩
  cases w with
  | top =>
    cases b
    · exact False.elim (hbw rfl)
    · exact False.elim (punctured_not_weakWayBelow_top_top ha)
  | coe m =>
    cases b
    · exact ⟨m, rfl⟩
    · exact False.elim (punctured_not_weakWayBelow_true_top m ha)

private lemma punctured_isExact :
    IsExact {p : Bool × WithTop ℕ // p ≠ (false, ⊤)} := by
  let P := {p : Bool × WithTop ℕ // p ≠ (false, ⊤)}
  let topP : P := ⟨(true, ⊤), by decide⟩
  let botP : P := ⟨(false, ↑(0 : ℕ)), by simp⟩
  have hbot_wwb : ∀ x : P, WeakWayBelow botP x :=
    fun x D ⟨d, hd⟩ _ _ ↦ ⟨d, hd, ⟨Bool.false_le _, bot_le⟩⟩
  refine ⟨fun x ↦ ⟨botP, hbot_wwb x⟩, fun x a ha b hb ↦ ?_, fun x ↦ ?_⟩
  · by_cases htop : x = topP
    · subst htop
      obtain ⟨ma, rfl⟩ := punctured_eq_false_coe_of_wwb_top ha
      obtain ⟨mb, rfl⟩ := punctured_eq_false_coe_of_wwb_top hb
      exact ⟨⟨(false, ↑(max ma mb)), by simp⟩,
        punctured_weakWayBelow_false_top (max ma mb),
        ⟨le_rfl, WithTop.coe_le_coe.mpr (le_max_left ma mb)⟩,
        ⟨le_rfl, WithTop.coe_le_coe.mpr (le_max_right ma mb)⟩⟩
    · have hxfin : x.val.2 ≠ ⊤ := fun hw ↦ htop (punctured_eq_top_of_snd_top hw)
      exact ⟨x, punctured_weakWayBelow_self_of_ne_top hxfin, ha.le, hb.le⟩
  · refine ⟨fun _ hy ↦ hy.le, fun u hu ↦ ?_⟩
    by_cases htop : x = topP
    · subst htop
      cases hu1 : u.val.2 with
      | top => rw [punctured_eq_top_of_snd_top hu1]
      | coe m =>
        have hle := (hu (punctured_weakWayBelow_false_top (m + 1))).2
        change (↑(m + 1) : WithTop ℕ) ≤ u.val.2 at hle
        rw [hu1] at hle
        exact False.elim (Nat.not_succ_le_self m (WithTop.coe_le_coe.mp hle))
    · have hxfin : x.val.2 ≠ ⊤ := fun hw ↦ htop (punctured_eq_top_of_snd_top hw)
      exact hu (punctured_weakWayBelow_self_of_ne_top hxfin)

private lemma punctured_isWeaklyIncreasing :
    IsWeaklyIncreasing {p : Bool × WithTop ℕ // p ≠ (false, ⊤)} := by
  let P := {p : Bool × WithTop ℕ // p ≠ (false, ⊤)}
  let topP : P := ⟨(true, ⊤), by decide⟩
  refine ⟨fun x y z u hxy hyz hzu ↦ ?_⟩
  by_cases htop : z = topP
  · subst htop
    have hu_le : u ≤ topP := Subtype.coe_le_coe.mp ⟨Bool.le_true _, le_top⟩
    have hu_eq : u = topP := le_antisymm hu_le hzu.le
    subst hu_eq
    exact False.elim (punctured_not_weakWayBelow_top_top hzu)
  · have hzfin : z.val.2 ≠ ⊤ := fun hw ↦ htop (punctured_eq_top_of_snd_top hw)
    exact (punctured_weakWayBelow_self_of_ne_top hzfin).mono_left (hxy.le.trans hyz)

/-- Non-continuous weak domain witness: `{p : Bool × WithTop ℕ // p ≠ (false, ⊤)}` is a
`[Nontrivial]` weak domain (`PaperLib.Order.IsWeakDomain`), even though its WWB topology strictly
refines its Scott topology (`PaperLib.Topology.wwb_lt_scott_punctured_bool_mul_withTop_nat`), so it
cannot be a continuous preorder. This shows that `PaperLib.Order.IsWeakDomain` strictly generalizes
continuous dcpos and that the Scott-closure hypothesis in the Shen–Wu–Zhao theorem cannot be
dropped. -/
theorem isWeakDomain_punctured_bool_mul_withTop_nat :
    IsWeakDomain {p : Bool × WithTop ℕ // p ≠ (false, ⊤)} :=
  { toIsDirectedComplete := punctured_isDirectedComplete
    toIsExact := punctured_isExact
    toIsWeaklyIncreasing := punctured_isWeaklyIncreasing }

/-- For elements `a b : Q` of any preorder `Q`, `WeakWayBelow` in `WithTop Q` coincides with
`WeakWayBelow` in `Q`. -/
theorem withTop_weakWayBelow_coe_iff {Q : Type*} [Preorder Q] {a b : Q} :
    WeakWayBelow (a : WithTop Q) (b : WithTop Q) ↔ WeakWayBelow a b := by
  refine ⟨fun h D₀ hD₀ne hD₀dir hD₀lub ↦ ?_, fun h D hDne hDdir hDlub ↦ ?_⟩
  · let D : Set (WithTop Q) := ((↑) : Q → WithTop Q) '' D₀
    have hDne : D.Nonempty := hD₀ne.image _
    have hDdir : DirectedOn (· ≤ ·) D :=
      directedOn_image.mpr (hD₀dir.mono fun _ _ hle ↦ WithTop.coe_le_coe.mpr hle)
    have hDlub : IsLUB D (b : WithTop Q) := by
      refine ⟨?_, fun u hu ↦ ?_⟩
      · rintro _ ⟨q, hq, rfl⟩
        exact WithTop.coe_le_coe.mpr (hD₀lub.1 hq)
      · cases u with
        | top => exact le_top
        | coe c =>
          exact WithTop.coe_le_coe.mpr (hD₀lub.2 fun q hq ↦ WithTop.coe_le_coe.mp (hu ⟨q, hq, rfl⟩))
    obtain ⟨_, ⟨q, hq, rfl⟩, haq⟩ := (weakWayBelow_iff.mp h) hDne hDdir hDlub
    exact ⟨q, hq, WithTop.coe_le_coe.mp haq⟩
  · let D₀ : Set Q := {q : Q | (q : WithTop Q) ∈ D}
    have hD₀_eq : D = ((↑) : Q → WithTop Q) '' D₀ := by
      ext d
      cases d with
      | top =>
        refine ⟨fun hd ↦ ?_, fun ⟨_, _, hp⟩ ↦ absurd hp WithTop.coe_ne_top⟩
        exact absurd (hDlub.1 hd) (not_le_of_gt (WithTop.coe_lt_top b))
      | coe q => exact ⟨fun hq ↦ ⟨q, hq, rfl⟩, fun ⟨r, hr, hrq⟩ ↦ WithTop.coe_inj.mp hrq ▸ hr⟩
    have hD₀ne : D₀.Nonempty := by
      obtain ⟨d, hd⟩ := hDne
      rw [hD₀_eq] at hd
      exact ⟨hd.choose, hd.choose_spec.1⟩
    have hD₀dir : DirectedOn (· ≤ ·) D₀ := by
      intro p hp q hq
      obtain ⟨d, hdD, hpd, hqd⟩ := hDdir (p : WithTop Q) hp (q : WithTop Q) hq
      rw [hD₀_eq] at hdD
      obtain ⟨r, hrD₀, rfl⟩ := hdD
      exact ⟨r, hrD₀, WithTop.coe_le_coe.mp hpd, WithTop.coe_le_coe.mp hqd⟩
    have hD₀lub : IsLUB D₀ b :=
      ⟨fun _ hq ↦ WithTop.coe_le_coe.mp (hDlub.1 hq), fun _ hc ↦
        WithTop.coe_le_coe.mp (hDlub.2 fun _ hd ↦ by
          rw [hD₀_eq] at hd
          obtain ⟨q, hq, rfl⟩ := hd
          exact WithTop.coe_le_coe.mpr (hc hq))⟩
    obtain ⟨q, hqD₀, haq⟩ := (weakWayBelow_iff.mp h) hD₀ne hD₀dir hD₀lub
    exact ⟨(q : WithTop Q), hqD₀, WithTop.coe_le_coe.mpr haq⟩

private lemma withTop_weakWayBelow_top_of_exists_top {Q : Type*} [Preorder Q]
    (t : Q) (ht : ∀ q : Q, q ≤ t) (x : WithTop Q) : WeakWayBelow x (⊤ : WithTop Q) := by
  intro D _ _ hDlub
  by_cases htop : (⊤ : WithTop Q) ∈ D
  · exact ⟨⊤, htop, le_top⟩
  · have hle : (⊤ : WithTop Q) ≤ (t : WithTop Q) := hDlub.2 fun d hd ↦ by
      cases d with
      | top => exact False.elim (htop hd)
      | coe q => exact WithTop.coe_le_coe.mpr (ht q)
    exact absurd hle (not_le_of_gt (WithTop.coe_lt_top t))

/-- Separation witness (exactness half): `WithTop {p : Bool × WithTop ℕ // p ≠ (false, ⊤)}` is
exact (`PaperLib.Order.IsExact`). -/
theorem isExact_withTop_punctured :
    IsExact (WithTop {p : Bool × WithTop ℕ // p ≠ (false, ⊤)}) := by
  let P := {p : Bool × WithTop ℕ // p ≠ (false, ⊤)}
  let topP : P := ⟨(true, ⊤), by decide⟩
  have hExP : IsExact P := punctured_isExact
  have htop_wwb : ∀ x : WithTop P, WeakWayBelow x (⊤ : WithTop P) :=
    withTop_weakWayBelow_top_of_exists_top topP punctured_le_top
  have hcoe_eq : ∀ b : P,
      weakWayBelowIio (b : WithTop P) = ((↑) : P → WithTop P) '' weakWayBelowIio b := fun b ↦ by
    ext x
    cases x with
    | top =>
      refine ⟨fun hx ↦ ?_, by rintro ⟨_, _, h⟩; exact absurd h WithTop.coe_ne_top⟩
      have htopb : (⊤ : WithTop P) ≤ (b : WithTop P) := hx.le
      exact False.elim (WithTop.coe_ne_top (top_le_iff.mp htopb))
    | coe a =>
      simp only [mem_weakWayBelowIio_iff, Set.mem_image, WithTop.coe_inj, exists_eq_right]
      exact withTop_weakWayBelow_coe_iff
  refine ⟨fun x ↦ ?_, fun x a ha b hb ↦ ?_, fun x ↦ ?_⟩
  · cases x with
    | top => exact ⟨⊤, htop_wwb ⊤⟩
    | coe b =>
      obtain ⟨a, ha⟩ := hExP.nonempty_weakWayBelow b
      exact ⟨(a : WithTop P), withTop_weakWayBelow_coe_iff.mpr ha⟩
  · cases x with
    | top => exact ⟨⊤, htop_wwb ⊤, le_top, le_top⟩
    | coe c =>
      rw [hcoe_eq c] at ha hb ⊢
      obtain ⟨a₀, ha₀, rfl⟩ := ha
      obtain ⟨b₀, hb₀, rfl⟩ := hb
      obtain ⟨d₀, hd₀, ha₀d, hb₀d⟩ := hExP.directedOn_weakWayBelow c a₀ ha₀ b₀ hb₀
      exact ⟨(d₀ : WithTop P), ⟨d₀, hd₀, rfl⟩,
        WithTop.coe_le_coe.mpr ha₀d, WithTop.coe_le_coe.mpr hb₀d⟩
  · cases x with
    | top => exact ⟨fun _ _ ↦ le_top, fun _ hu ↦ hu (htop_wwb ⊤)⟩
    | coe c =>
      rw [hcoe_eq c]
      refine ⟨by rintro _ ⟨a, ha, rfl⟩; exact WithTop.coe_le_coe.mpr ha.le, fun u hu ↦ ?_⟩
      cases u with
      | top => exact le_top
      | coe d =>
        exact WithTop.coe_le_coe.mpr
          ((hExP.isLUB_weakWayBelow c).2 fun a ha ↦ WithTop.coe_le_coe.mp (hu ⟨a, ha, rfl⟩))

/-- Separation witness: `WithTop {p : Bool × WithTop ℕ // p ≠ (false, ⊤)}` is exact
(`PaperLib.Order.isExact_withTop_punctured`), yet is not weakly increasing
(`¬ PaperLib.Order.IsWeaklyIncreasing`): adding an isolated top element breaks
`PaperLib.Order.IsWeaklyIncreasing` while preserving `PaperLib.Order.IsExact`. -/
theorem not_isWeaklyIncreasing_withTop_punctured :
    ¬ IsWeaklyIncreasing (WithTop {p : Bool × WithTop ℕ // p ≠ (false, ⊤)}) := by
  let P := {p : Bool × WithTop ℕ // p ≠ (false, ⊤)}
  let topP : P := ⟨(true, ⊤), by decide⟩
  let x₀ : WithTop P := ((⟨(true, ↑(0 : ℕ)), by decide⟩ : P) : WithTop P)
  let y₀ : WithTop P := (topP : WithTop P)
  intro h
  have hxx : WeakWayBelow x₀ x₀ :=
    withTop_weakWayBelow_coe_iff.mpr (punctured_weakWayBelow_self_of_ne_top (by decide))
  have hxy : x₀ ≤ y₀ := WithTop.coe_le_coe.mpr ⟨le_rfl, le_top⟩
  have hytop : WeakWayBelow y₀ (⊤ : WithTop P) :=
    withTop_weakWayBelow_top_of_exists_top topP punctured_le_top y₀
  have hnot : ¬ WeakWayBelow x₀ y₀ := fun hxy0 ↦
    punctured_not_weakWayBelow_true_top 0 (withTop_weakWayBelow_coe_iff.mp hxy0)
  exact hnot (h.weakWayBelow_of_le_of_weakWayBelow hxx hxy hytop)

end Witnesses

end Order

namespace Topology

/-- Positive `[Nontrivial]` witness: `Bool` has the WWB topology (with basis of weak way-below upper
cones). -/
theorem hasWWBTopology_bool : HasWWBTopology Bool :=
  @hasWWBTopology_of_isExact Bool _ Order.isExact_bool

/-- Strict separation witness for Mushburn's comparison theorem: on the non-continuous weak domain
`{p : Bool × WithTop ℕ // p ≠ (false, ⊤)}`, the WWB topology is strictly finer than the Scott
topology (`wwb < scott`), because `PaperLib.Order.weakWayBelowIoi ⟨(true, 0), _⟩` is `wwb`-open yet
not an upper set. -/
theorem wwb_lt_scott_punctured_bool_mul_withTop_nat :
    let P := {p : Bool × WithTop ℕ // p ≠ (false, ⊤)}
    wwb P < scott P Set.univ := by
  let P := {p : Bool × WithTop ℕ // p ≠ (false, ⊤)}
  have instEx : Order.IsExact P := Order.isWeakDomain_punctured_bool_mul_withTop_nat.toIsExact
  refine lt_of_le_of_ne (@wwb_le_scott_of_isExact P _ instEx) fun heq ↦ ?_
  let x₀ : P := ⟨(true, ↑(0 : ℕ)), by decide⟩
  let topP : P := ⟨(true, ⊤), by decide⟩
  let U : Set P := Order.weakWayBelowIoi x₀
  have hU_wwb : IsOpen[wwb P] U := isOpen_weakWayBelowIoi_wwb x₀
  have hU_scott : IsOpen[scott P Set.univ] U := heq ▸ hU_wwb
  let tS : TopologicalSpace P := scott P Set.univ
  have hIS : @IsScott P Set.univ _ tS := ⟨rfl⟩
  have hU_up :=
    (@IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn P Set.univ _ tS U hIS).mp hU_scott |>.1
  have hx₀U : x₀ ∈ U := Order.punctured_weakWayBelow_self_of_ne_top (by decide)
  have hle : x₀ ≤ topP := ⟨le_rfl, le_top⟩
  exact Order.punctured_not_weakWayBelow_true_top 0 (hU_up hle hx₀U)

end Topology

end PaperLib
