/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Order.CompleteLattice.CompleteIrreducible
public import Mathlib.Order.CompleteLatticeIntervals
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Hom.CompleteLattice

/-!
# Metric Irreducibility and Weak Join-Irreducibility

This module develops weak join-irreducibility (retaining minimal elements) and metric
irreducibility (`PaperLib.Metric.IsDistIrredOn`, `PaperLib.Metric.IsCompleteDistIrredOn`,
`PaperLib.Metric.cmli`) on semilattices and complete lattices equipped with distance functions or
pseudometrics:

1. **Weak join-irreducibility (`PaperLib.Order`)**: `PaperLib.Order.IsWeakSupIrred` and
   `PaperLib.Order.IsWeakCompleteSupIrred`, bridged to `SupIrred` and `CompleteSupIrred`, with
   order isomorphism invariance (`PaperLib.OrderIso.isWeakSupIrred_iff`,
   `PaperLib.OrderIso.isWeakCompleteSupIrred_iff`) and universe-polymorphic indexed-supremum
   characterizations.
2. **Metric irreducibility (`PaperLib.Metric`)**: `PaperLib.Metric.IsDistIrredOn`,
   `PaperLib.Metric.IsDistIrred`, `PaperLib.Metric.IsCompleteDistIrredOn`,
   `PaperLib.Metric.IsCompleteDistIrred`, and the subset `PaperLib.Metric.cmli` of completely
   metric-irreducible elements, proving that discrete metrics recover weak (complete)
   join-irreducibility (`PaperLib.Metric.isDistIrredOn_discrete_iff`,
   `PaperLib.Metric.isCompleteDistIrredOn_discrete_iff`), that every metric-irreducible element in
   a separated metric lattice is weakly join-irreducible
   (`PaperLib.Metric.IsDistIrred.isWeakSupIrred`), and that the unit interval `[0, 1]` separates
   complete metric irreducibility from complete join-irreducibility
   (`PaperLib.Metric.isCompleteDistIrred_one_Icc_zero_one`,
   `PaperLib.Order.not_isWeakCompleteSupIrred_one_Icc_zero_one`).

## Main declarations

- `PaperLib.Order.IsWeakSupIrred`, `PaperLib.Order.IsWeakCompleteSupIrred`,
  `PaperLib.Order.supIrred_iff_not_isMin_and_isWeakSupIrred`,
  `PaperLib.Order.completeSupIrred_iff_not_isMin_and_isWeakCompleteSupIrred`,
  `PaperLib.Order.IsWeakCompleteSupIrred.iSup`, `PaperLib.Order.isWeakCompleteSupIrred_iff_iSup`.
- `PaperLib.Metric.IsDistIrredOn`, `PaperLib.Metric.IsDistIrred`,
  `PaperLib.Metric.IsCompleteDistIrredOn`, `PaperLib.Metric.IsCompleteDistIrred`,
  `PaperLib.Metric.cmliOn`, `PaperLib.Metric.cmli`,
  `PaperLib.Metric.IsCompleteDistIrredOn.iInf_le_dist_iSup`,
  `PaperLib.Metric.isCompleteDistIrredOn_iff_iSup`, `PaperLib.Metric.isCompleteDistIrred_iff_iSup`,
  `PaperLib.Metric.IsDistIrred.isWeakSupIrred`, `PaperLib.Metric.isDistIrredOn_discrete_iff`,
  `PaperLib.Metric.isCompleteDistIrredOn_discrete_iff`.
- `PaperLib.Metric.isCompleteDistIrred_one_Icc_zero_one`,
  `PaperLib.Order.not_isWeakCompleteSupIrred_one_Icc_zero_one`,
  `PaperLib.Order.not_isWeakSupIrred_top_bool_prod`,
  `PaperLib.Metric.not_isDistIrredOn_top_bool_prod`.

## References

- Garrett Birkhoff, *Lattice Theory*, AMS Colloquium Publications, vol. 25, American Mathematical
  Society, 1940, `doi:10.1090/coll/025`.
- George Grätzer, *Lattice Theory: Foundation*, Springer, Basel, 2011,
  `doi:10.1007/978-3-0348-0018-1`, ISBN `978-3-0348-0018-1`.
- B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed., Cambridge
  University Press, New York, 2002, `doi:10.1017/cbo9780511809088`, ISBN `0-521-78451-4`.
* Andreas Lochmann, *Irreducible Elements in Metric Lattices*, arXiv:1005.5155 (2010) (source
  licensed under CC BY 3.0).
-/

public section

open Set

namespace PaperLib

namespace Order

/-! ### Weak join-irreducibility and weak complete join-irreducibility -/

section WeakSupIrred

variable {α β : Type*} [SemilatticeSup α] [SemilatticeSup β]

/-- An element `p` of a join-semilattice `α` is weakly join-irreducible if whenever
`a ⊔ b = p`, one has `a = p` or `b = p` (retaining minimal elements such as `⊥`). -/
@[expose]
def IsWeakSupIrred (p : α) : Prop :=
  ∀ a b : α, a ⊔ b = p → a = p ∨ b = p

/-- Definitional unfolding of `PaperLib.Order.IsWeakSupIrred`. -/
lemma isWeakSupIrred_def (p : α) :
    IsWeakSupIrred p = ∀ a b : α, a ⊔ b = p → a = p ∨ b = p := rfl

/-- Characterization of `PaperLib.Order.IsWeakSupIrred`. -/
lemma isWeakSupIrred_iff {p : α} :
    IsWeakSupIrred p ↔ ∀ a b : α, a ⊔ b = p → a = p ∨ b = p := Iff.rfl

/-- Mathlib's `SupIrred p` holds if and only if `p` is non-minimal and weakly
join-irreducible. -/
theorem supIrred_iff_not_isMin_and_isWeakSupIrred {p : α} :
    SupIrred p ↔ ¬ IsMin p ∧ IsWeakSupIrred p :=
  ⟨fun ⟨hmin, h⟩ ↦ ⟨hmin, fun _ _ hab ↦ h hab⟩,
    fun ⟨hmin, h⟩ ↦ ⟨hmin, fun _ _ hab ↦ h _ _ hab⟩⟩

/-- In a join-semilattice with bottom, `⊥` is weakly join-irreducible. -/
theorem isWeakSupIrred_bot {γ : Type*} [SemilatticeSup γ] [OrderBot γ] :
    IsWeakSupIrred (⊥ : γ) := by
  intro _ _ hab
  exact Or.inl (le_bot_iff.mp (le_sup_left.trans_eq hab))

end WeakSupIrred

end Order

namespace OrderIso

variable {α β : Type*} [SemilatticeSup α] [SemilatticeSup β]

/-- Order isomorphisms preserve and reflect weak join-irreducibility. -/
@[simp, grind =]
theorem isWeakSupIrred_iff (e : α ≃o β) {p : α} :
    Order.IsWeakSupIrred (e p) ↔ Order.IsWeakSupIrred p := by
  refine ⟨fun h a b hab ↦ ?_, fun h a b hab ↦ ?_⟩
  · have h' := h (e a) (e b) (by rw [← map_sup, hab])
    exact h'.imp (fun ha ↦ e.injective ha) (fun hb ↦ e.injective hb)
  · have h' := h (e.symm a) (e.symm b) (by rw [← map_sup, hab, e.symm_apply_apply])
    exact h'.imp (fun ha ↦ e.symm.injective (ha.trans (e.symm_apply_apply p).symm))
      (fun hb ↦ e.symm.injective (hb.trans (e.symm_apply_apply p).symm))

end OrderIso

namespace Order

section WeakCompleteSupIrred

variable {α : Type*} {β : Type*} [CompleteLattice α] [CompleteLattice β]

/-- An element `p` of a complete lattice `α` is weakly completely join-irreducible if whenever
`p = sSup S` for a nonempty subset `S : Set α`, one has `p ∈ S`. -/
@[expose]
def IsWeakCompleteSupIrred (p : α) : Prop :=
  ∀ S : Set α, S.Nonempty → sSup S = p → p ∈ S

/-- Definitional unfolding of `PaperLib.Order.IsWeakCompleteSupIrred`. -/
lemma isWeakCompleteSupIrred_def (p : α) :
    IsWeakCompleteSupIrred p = ∀ S : Set α, S.Nonempty → sSup S = p → p ∈ S := rfl

/-- Characterization of `PaperLib.Order.IsWeakCompleteSupIrred`. -/
lemma isWeakCompleteSupIrred_iff {p : α} :
    IsWeakCompleteSupIrred p ↔ ∀ S : Set α, S.Nonempty → sSup S = p → p ∈ S := Iff.rfl

/-- Forward indexed-supremum property for `PaperLib.Order.IsWeakCompleteSupIrred` across arbitrary
nonempty index universes. -/
theorem IsWeakCompleteSupIrred.iSup {p : α} (hp : IsWeakCompleteSupIrred p)
    {J : Type*} [Nonempty J] (f : J → α) (hf : (⨆ j, f j) = p) :
    ∃ j, f j = p :=
  hp (Set.range f) (Set.range_nonempty f) (by rwa [sSup_range])

end WeakCompleteSupIrred

/-- Indexed-supremum characterization of `PaperLib.Order.IsWeakCompleteSupIrred`. -/
theorem isWeakCompleteSupIrred_iff_iSup.{u} {α : Type u} [CompleteLattice α] {p : α} :
    IsWeakCompleteSupIrred p ↔
      ∀ {J : Type u} [Nonempty J] (f : J → α), (⨆ j, f j) = p → ∃ j, f j = p := by
  refine ⟨fun hp J _ f hf ↦ hp.iSup f hf, fun h S hS hSp ↦ ?_⟩
  have : Nonempty S := hS.to_subtype
  obtain ⟨⟨x, hx⟩, hxp⟩ := h (fun y : S ↦ (y : α)) (by simpa [sSup_eq_iSup'] using hSp)
  exact hxp ▸ hx

section WeakCompleteSupIrred

variable {α : Type*} {β : Type*} [CompleteLattice α] [CompleteLattice β]

/-- `CompleteSupIrred p` holds if and only if `p` is non-minimal and weakly completely
join-irreducible. -/
theorem completeSupIrred_iff_not_isMin_and_isWeakCompleteSupIrred {p : α} :
    CompleteSupIrred p ↔ ¬ IsMin p ∧ IsWeakCompleteSupIrred p := by
  refine ⟨fun hp ↦ ⟨fun hmin ↦ hp.ne_bot (bot_unique (hmin bot_le)), fun S _ hS ↦ hp S hS.symm⟩,
    fun ⟨hmin, hp⟩ S hS ↦ ?_⟩
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exfalso
    rw [sSup_empty] at hS
    exact hmin (hS ▸ isMin_bot)
  · exact hp S hne hS.symm

/-- In a complete lattice, `⊥` is weakly completely join-irreducible. -/
theorem isWeakCompleteSupIrred_bot : IsWeakCompleteSupIrred (⊥ : α) := by
  intro S ⟨x, hx⟩ hS
  have hxbot : x = ⊥ := le_bot_iff.mp ((le_sSup hx).trans_eq hS)
  exact hxbot ▸ hx

/-- Every weakly completely join-irreducible element is weakly join-irreducible. -/
theorem IsWeakCompleteSupIrred.isWeakSupIrred {p : α} (hp : IsWeakCompleteSupIrred p) :
    IsWeakSupIrred p := by
  intro a b hab
  have hmem : p ∈ ({a, b} : Set α) := hp {a, b} (Set.insert_nonempty a {b}) (by rw [sSup_pair, hab])
  simpa [eq_comm] using hmem

end WeakCompleteSupIrred

end Order

namespace OrderIso

variable {α β : Type*} [CompleteLattice α] [CompleteLattice β]

/-- Order isomorphisms between complete lattices preserve and reflect weak complete
join-irreducibility. -/
@[simp, grind =]
theorem isWeakCompleteSupIrred_iff (e : α ≃o β) {p : α} :
    Order.IsWeakCompleteSupIrred (e p) ↔ Order.IsWeakCompleteSupIrred p := by
  refine ⟨fun h S hS hSp ↦ ?_, fun h T hT hTp ↦ ?_⟩
  · have hmem : e p ∈ e '' S :=
      h (e '' S) (hS.image e) (by rw [← map_sSup e, hSp])
    rcases hmem with ⟨y, hy, hyx⟩
    rwa [← e.injective hyx]
  · have hmem : p ∈ e.symm '' T :=
      h (e.symm '' T) (hT.image e.symm) (by rw [← map_sSup e.symm, hTp, e.symm_apply_apply])
    rcases hmem with ⟨y, hy, hyx⟩
    rw [← hyx, e.apply_symm_apply]
    exact hy

end OrderIso

namespace Metric

/-! ### Metric irreducibility and complete metric irreducibility -/

section DistIrred

variable {α β : Type*} [SemilatticeSup α] [SemilatticeSup β]

/-- An element `p` of a join-semilattice `α` is `d`-irreducible with respect to
`d : α → α → ℝ` if `min (d p f) (d p g) ≤ d p (f ⊔ g)` for all `f, g : α`. -/
@[expose]
def IsDistIrredOn (d : α → α → ℝ) (p : α) : Prop :=
  ∀ f g : α, min (d p f) (d p g) ≤ d p (f ⊔ g)

/-- Definitional unfolding of `PaperLib.Metric.IsDistIrredOn`. -/
lemma isDistIrredOn_def (d : α → α → ℝ) (p : α) :
    IsDistIrredOn d p = ∀ f g : α, min (d p f) (d p g) ≤ d p (f ⊔ g) := rfl

/-- Characterization of `PaperLib.Metric.IsDistIrredOn`. -/
lemma isDistIrredOn_iff {d : α → α → ℝ} {p : α} :
    IsDistIrredOn d p ↔ ∀ f g : α, min (d p f) (d p g) ≤ d p (f ⊔ g) := Iff.rfl

/-- An element `p` of a join-semilattice with `Dist` is `d`-irreducible if
`min (dist p f) (dist p g) ≤ dist p (f ⊔ g)` for all `f, g`. -/
@[expose]
def IsDistIrred [Dist α] (p : α) : Prop :=
  IsDistIrredOn dist p

/-- Definitional unfolding of `PaperLib.Metric.IsDistIrred`. -/
lemma isDistIrred_def [Dist α] (p : α) :
    IsDistIrred p = IsDistIrredOn dist p := rfl

/-- Characterization of `PaperLib.Metric.IsDistIrred`. -/
lemma isDistIrred_iff [Dist α] {p : α} :
    IsDistIrred p ↔ ∀ f g : α, min (dist p f) (dist p g) ≤ dist p (f ⊔ g) := Iff.rfl

/-- Invariance of `PaperLib.Metric.IsDistIrredOn` under a distance-preserving order isomorphism. -/
theorem isDistIrredOn_of_orderIso_isometry {d₁ : α → α → ℝ} {d₂ : β → β → ℝ}
    (e : α ≃o β) (he : ∀ x y, d₂ (e x) (e y) = d₁ x y) {p : α} :
    IsDistIrredOn d₂ (e p) ↔ IsDistIrredOn d₁ p := by
  refine ⟨fun h f g ↦ ?_, fun h f g ↦ ?_⟩
  · have h' := h (e f) (e g)
    rwa [← map_sup, he, he, he] at h'
  · have h' := h (e.symm f) (e.symm g)
    have he' : ∀ y : β, d₁ p (e.symm y) = d₂ (e p) y := fun y ↦ by
      rw [← he p (e.symm y), e.apply_symm_apply]
    rwa [← map_sup, he', he', he'] at h'

/-- Every `d`-irreducible element with respect to a nonnegative separated distance `d` is
weakly join-irreducible. -/
theorem IsDistIrredOn.isWeakSupIrred {d : α → α → ℝ}
    (hnonneg : ∀ x y : α, 0 ≤ d x y) (hsep : ∀ x y : α, d x y = 0 ↔ x = y)
    {p : α} (hp : IsDistIrredOn d p) :
    Order.IsWeakSupIrred p := by
  intro f g hfg
  have hle : min (d p f) (d p g) ≤ 0 := by
    simpa [hfg, (hsep p p).mpr rfl] using hp f g
  rcases min_le_iff.mp hle with hf | hg
  · exact Or.inl ((hsep p f).mp (le_antisymm hf (hnonneg p f))).symm
  · exact Or.inr ((hsep p g).mp (le_antisymm hg (hnonneg p g))).symm

/-- Every `d`-irreducible element in a metric join-semilattice is weakly join-irreducible. -/
theorem IsDistIrred.isWeakSupIrred {γ : Type*} [SemilatticeSup γ] [MetricSpace γ]
    {p : γ} (hp : IsDistIrred p) :
    Order.IsWeakSupIrred p :=
  IsDistIrredOn.isWeakSupIrred (fun _ _ ↦ dist_nonneg) (fun _ _ ↦ dist_eq_zero) hp

/-- For a scaled discrete distance (`c > 0`), `d`-irreducibility coincides with weak
join-irreducibility. -/
theorem isDistIrredOn_discrete_iff {d : α → α → ℝ} {c : ℝ} (hc : 0 < c)
    (hdiag : ∀ x : α, d x x = 0) (hoff : ∀ x y : α, x ≠ y → d x y = c) {p : α} :
    IsDistIrredOn d p ↔ Order.IsWeakSupIrred p := by
  classical
  have hnonneg : ∀ x y : α, 0 ≤ d x y := fun x y ↦ by
    by_cases hxy : x = y
    · subst hxy; rw [hdiag]
    · rw [hoff x y hxy]; exact hc.le
  have hsep : ∀ x y : α, d x y = 0 ↔ x = y := fun x y ↦ by
    by_cases hxy : x = y
    · subst hxy; exact ⟨fun _ ↦ rfl, fun _ ↦ hdiag _⟩
    · exact ⟨fun h ↦ absurd h (by rw [hoff x y hxy]; exact hc.ne'), fun h ↦ absurd h hxy⟩
  refine ⟨IsDistIrredOn.isWeakSupIrred hnonneg hsep, fun hp f g ↦ ?_⟩
  by_cases hpf : p = f
  · subst hpf; rw [hdiag]; exact (min_le_left _ _).trans (hnonneg _ _)
  · by_cases hpg : p = g
    · subst hpg; rw [hdiag]; exact (min_le_right _ _).trans (hnonneg _ _)
    · have hne : p ≠ f ⊔ g := fun h ↦ by
        rcases hp f g h.symm with rfl | rfl
        · exact hpf rfl
        · exact hpg rfl
      rw [hoff p f hpf, hoff p g hpg, hoff p (f ⊔ g) hne, min_self]

/-- Under a unit discrete metric (`∀ x ≠ y, dist x y = 1`), `d`-irreducibility coincides with
weak join-irreducibility. -/
theorem isDistIrred_discrete_iff {γ : Type*} [SemilatticeSup γ] [MetricSpace γ]
    (hdist : ∀ x y : γ, x ≠ y → dist x y = 1) {p : γ} :
    IsDistIrred p ↔ Order.IsWeakSupIrred p :=
  isDistIrredOn_discrete_iff zero_lt_one dist_self hdist

end DistIrred

section CompleteDistIrred

variable {α β : Type*} [CompleteLattice α] [CompleteLattice β]

/-- An element `p` of a complete lattice `α` is completely `d`-irreducible with respect to
`d : α → α → ℝ` if `sInf ((fun f ↦ d p f) '' S) ≤ d p (sSup S)` for every nonempty `S`. -/
@[expose]
def IsCompleteDistIrredOn (d : α → α → ℝ) (p : α) : Prop :=
  ∀ S : Set α, S.Nonempty → sInf ((fun f ↦ d p f) '' S) ≤ d p (sSup S)

/-- Definitional unfolding of `PaperLib.Metric.IsCompleteDistIrredOn`. -/
lemma isCompleteDistIrredOn_def (d : α → α → ℝ) (p : α) :
    IsCompleteDistIrredOn d p =
      ∀ S : Set α, S.Nonempty → sInf ((fun f ↦ d p f) '' S) ≤ d p (sSup S) := rfl

/-- Characterization of `PaperLib.Metric.IsCompleteDistIrredOn`. -/
lemma isCompleteDistIrredOn_iff {d : α → α → ℝ} {p : α} :
    IsCompleteDistIrredOn d p ↔
      ∀ S : Set α, S.Nonempty → sInf ((fun f ↦ d p f) '' S) ≤ d p (sSup S) := Iff.rfl

/-- An element `p` of a complete lattice with `Dist` is completely `d`-irreducible if
`sInf ((dist p) '' S) ≤ dist p (sSup S)` for every nonempty `S : Set α`. -/
@[expose]
def IsCompleteDistIrred [Dist α] (p : α) : Prop :=
  IsCompleteDistIrredOn dist p

/-- Definitional unfolding of `PaperLib.Metric.IsCompleteDistIrred`. -/
lemma isCompleteDistIrred_def [Dist α] (p : α) :
    IsCompleteDistIrred p = IsCompleteDistIrredOn dist p := rfl

/-- Characterization of `PaperLib.Metric.IsCompleteDistIrred`. -/
lemma isCompleteDistIrred_iff [Dist α] {p : α} :
    IsCompleteDistIrred p ↔
      ∀ S : Set α, S.Nonempty → sInf ((dist p) '' S) ≤ dist p (sSup S) := Iff.rfl

/-- Forward indexed-supremum inequality for `PaperLib.Metric.IsCompleteDistIrredOn` across
arbitrary nonempty index universes. -/
theorem IsCompleteDistIrredOn.iInf_le_dist_iSup {d : α → α → ℝ} {p : α}
    (hp : IsCompleteDistIrredOn d p) {J : Type*} [Nonempty J] (f : J → α) :
    (⨅ j, d p (f j)) ≤ d p (⨆ j, f j) := by
  have hmem := hp (Set.range f) (Set.range_nonempty f)
  rwa [← Set.range_comp, sSup_range] at hmem

/-- Subset of all completely `d`-irreducible elements of `α` with respect to `d`. -/
@[expose]
def cmliOn (d : α → α → ℝ) : Set α :=
  {p | IsCompleteDistIrredOn d p}

/-- Definitional unfolding of `PaperLib.Metric.cmliOn`. -/
lemma cmliOn_def (d : α → α → ℝ) :
    cmliOn d = {p | IsCompleteDistIrredOn d p} := rfl

/-- Membership characterization of `PaperLib.Metric.cmliOn`. -/
@[simp, grind =]
lemma mem_cmliOn_iff {d : α → α → ℝ} {p : α} :
    p ∈ cmliOn d ↔ IsCompleteDistIrredOn d p := Iff.rfl

end CompleteDistIrred

section Cmli

/-- Indexed-supremum characterization of `PaperLib.Metric.IsCompleteDistIrredOn`. -/
theorem isCompleteDistIrredOn_iff_iSup.{u} {α : Type u} [CompleteLattice α]
    {d : α → α → ℝ} {p : α} :
    IsCompleteDistIrredOn d p ↔
      ∀ {J : Type u} [Nonempty J] (f : J → α), (⨅ j, d p (f j)) ≤ d p (⨆ j, f j) := by
  refine ⟨fun hp J _ f ↦ hp.iInf_le_dist_iSup f, fun h S hS ↦ ?_⟩
  have : Nonempty S := hS.to_subtype
  have h' := h (fun y : S ↦ (y : α))
  have hrange : Set.range (fun y : S ↦ d p y.val) = (fun f ↦ d p f) '' S := by
    ext r; simp
  simpa [iInf, hrange, sSup_eq_iSup'] using h'

/-- Indexed-supremum characterization of `PaperLib.Metric.IsCompleteDistIrred`. -/
theorem isCompleteDistIrred_iff_iSup.{u} {α : Type u} [CompleteLattice α] [Dist α] {p : α} :
    IsCompleteDistIrred p ↔
      ∀ {J : Type u} [Nonempty J] (f : J → α), (⨅ j, dist p (f j)) ≤ dist p (⨆ j, f j) :=
  isCompleteDistIrredOn_iff_iSup

/-- Subset of all completely `d`-irreducible elements of `α` with respect to `dist`. -/
@[expose]
def cmli (α : Type*) [CompleteLattice α] [Dist α] : Set α :=
  {p | IsCompleteDistIrred p}

/-- Definitional unfolding of `PaperLib.Metric.cmli`. -/
lemma cmli_def (α : Type*) [CompleteLattice α] [Dist α] :
    cmli α = {p | IsCompleteDistIrred p} := rfl

/-- Membership characterization of `PaperLib.Metric.cmli`. -/
@[simp, grind =]
lemma mem_cmli_iff {α : Type*} [CompleteLattice α] [Dist α] {p : α} :
    p ∈ cmli α ↔ IsCompleteDistIrred p := Iff.rfl

end Cmli

section CompleteDistIrred

variable {α β : Type*} [CompleteLattice α] [CompleteLattice β]

/-- Every completely `d`-irreducible element is `d`-irreducible. -/
theorem IsCompleteDistIrredOn.isDistIrredOn {d : α → α → ℝ} {p : α}
    (hp : IsCompleteDistIrredOn d p) :
    IsDistIrredOn d p := by
  intro f g
  have hS := hp {f, g} (Set.insert_nonempty f {g})
  have him : (fun x ↦ d p x) '' ({f, g} : Set α) = {d p f, d p g} := by
    ext r; simp
  rw [sSup_pair, him, sInf_pair] at hS
  exact hS

/-- Every completely `d`-irreducible element is `d`-irreducible. -/
theorem IsCompleteDistIrred.isDistIrred [Dist α] {p : α} (hp : IsCompleteDistIrred p) :
    IsDistIrred p :=
  IsCompleteDistIrredOn.isDistIrredOn hp

/-- Every completely `d`-irreducible element for a nonnegative separated distance is weakly
join-irreducible. -/
theorem IsCompleteDistIrredOn.isWeakSupIrred {d : α → α → ℝ}
    (hnonneg : ∀ x y : α, 0 ≤ d x y) (hsep : ∀ x y : α, d x y = 0 ↔ x = y)
    {p : α} (hp : IsCompleteDistIrredOn d p) :
    Order.IsWeakSupIrred p :=
  hp.isDistIrredOn.isWeakSupIrred hnonneg hsep

/-- Every completely `d`-irreducible element in a metric complete lattice is weakly
join-irreducible. -/
theorem IsCompleteDistIrred.isWeakSupIrred {γ : Type*} [CompleteLattice γ] [MetricSpace γ]
    {p : γ} (hp : IsCompleteDistIrred p) :
    Order.IsWeakSupIrred p :=
  hp.isDistIrred.isWeakSupIrred

/-- Invariance of `Metric.IsCompleteDistIrredOn` under a distance-preserving order
isomorphism. -/
theorem isCompleteDistIrredOn_of_orderIso_isometry {d₁ : α → α → ℝ} {d₂ : β → β → ℝ}
    (e : α ≃o β) (he : ∀ x y, d₂ (e x) (e y) = d₁ x y) {p : α} :
    IsCompleteDistIrredOn d₂ (e p) ↔ IsCompleteDistIrredOn d₁ p := by
  refine ⟨fun h S hS ↦ ?_, fun h T hT ↦ ?_⟩
  · have h' := h (e '' S) (hS.image e)
    have him : (fun y ↦ d₂ (e p) y) '' (e '' S) = (fun x ↦ d₁ p x) '' S := by
      ext r; simp [he]
    rwa [him, ← map_sSup e, he] at h'
  · have h' := h (e.symm '' T) (hT.image e.symm)
    have him : (fun x ↦ d₁ p x) '' (e.symm '' T) = (fun y ↦ d₂ (e p) y) '' T := by
      ext r
      simp only [Set.mem_image, exists_exists_and_eq_and]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y, hy, by rw [← he p (e.symm y), e.apply_symm_apply]⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y, hy, by rw [← he p (e.symm y), e.apply_symm_apply]⟩
    have hsup : d₁ p (sSup (e.symm '' T)) = d₂ (e p) (sSup T) := by
      rw [← map_sSup e.symm, ← he p (e.symm (sSup T)), e.apply_symm_apply]
    rwa [him, hsup] at h'

/-- For a scaled discrete distance (`c > 0`), complete `d`-irreducibility coincides with weak
complete join-irreducibility. -/
theorem isCompleteDistIrredOn_discrete_iff {d : α → α → ℝ} {c : ℝ} (hc : 0 < c)
    (hdiag : ∀ x : α, d x x = 0) (hoff : ∀ x y : α, x ≠ y → d x y = c) {p : α} :
    IsCompleteDistIrredOn d p ↔ Order.IsWeakCompleteSupIrred p := by
  classical
  have hnonneg : ∀ x y : α, 0 ≤ d x y := fun x y ↦ by
    by_cases hxy : x = y
    · subst hxy; rw [hdiag]
    · rw [hoff x y hxy]; exact hc.le
  refine ⟨fun hp S hS hSp ↦ ?_, fun hp S hS ↦ ?_⟩
  · by_contra hpS
    have him : (fun f ↦ d p f) '' S = {c} := by
      ext r
      simp only [Set.mem_image, Set.mem_singleton_iff]
      constructor
      · rintro ⟨f, hfS, rfl⟩
        exact hoff p f (fun h ↦ hpS (h ▸ hfS))
      · rintro rfl
        obtain ⟨f, hfS⟩ := hS
        exact ⟨f, hfS, hoff p f (fun h ↦ hpS (h ▸ hfS))⟩
    have hle := hp S hS
    rw [him, csInf_singleton, hSp, hdiag p] at hle
    exact hc.not_ge hle
  · by_cases hpS : sSup S = p
    · have hp_mem : p ∈ S := hp S hS hpS
      have h0 : 0 ∈ (fun f ↦ d p f) '' S := ⟨p, hp_mem, hdiag p⟩
      have hbd : BddBelow ((fun f ↦ d p f) '' S) :=
        ⟨0, by rintro _ ⟨g, _, rfl⟩; exact hnonneg p g⟩
      calc sInf ((fun f ↦ d p f) '' S)
        _ ≤ 0 := csInf_le hbd h0
        _ = d p (sSup S) := by rw [hpS, hdiag p]
    · rw [hoff p (sSup S) (Ne.symm hpS)]
      obtain ⟨f, hfS⟩ := hS
      have hbd : BddBelow ((fun f ↦ d p f) '' S) :=
        ⟨0, by rintro _ ⟨g, _, rfl⟩; exact hnonneg p g⟩
      have hfc : d p f ≤ c := by
        by_cases hpf : p = f
        · subst hpf; rw [hdiag]; exact hc.le
        · rw [hoff p f hpf]
      exact (csInf_le hbd ⟨f, hfS, rfl⟩).trans hfc

/-- Under a unit discrete metric (`∀ x ≠ y, dist x y = 1`), complete `d`-irreducibility
coincides with weak complete join-irreducibility. -/
theorem isCompleteDistIrred_discrete_iff {γ : Type*} [CompleteLattice γ] [MetricSpace γ]
    (hdist : ∀ x y : γ, x ≠ y → dist x y = 1) {p : γ} :
    IsCompleteDistIrred p ↔ Order.IsWeakCompleteSupIrred p :=
  isCompleteDistIrredOn_discrete_iff zero_lt_one dist_self hdist

end CompleteDistIrred

/-! ### Separating witnesses -/

section Witnesses

/-- On `[0, 1]` with the standard metric and complete lattice order, `1` is completely
`d`-irreducible. -/
private theorem isCompleteDistIrred_one_Icc_zero_one :
    let _ : Fact ((0 : ℝ) ≤ 1) := ⟨zero_le_one⟩
    IsCompleteDistIrred (⟨1, zero_le_one, le_rfl⟩ : Set.Icc (0 : ℝ) 1) := by
  intro _ S hS
  have hcoe_sup : ((sSup S : Set.Icc (0 : ℝ) 1) : ℝ) = sSup ((↑) '' S : Set ℝ) :=
    Set.Icc.coe_sSup zero_le_one hS
  have hS_im_ne : ((↑) '' S : Set ℝ).Nonempty := hS.image Subtype.val
  have him_bdd :
      BddBelow ((fun f ↦ dist (⟨1, zero_le_one, le_rfl⟩ : Set.Icc (0 : ℝ) 1) f) '' S) :=
    ⟨0, by rintro _ ⟨_, _, rfl⟩; exact dist_nonneg⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨r, ⟨f, hfS, rfl⟩, hrf⟩ :=
    exists_lt_of_lt_csSup hS_im_ne (sub_lt_self (sSup ((↑) '' S : Set ℝ)) hε)
  have hdist_f :
      dist (⟨1, zero_le_one, le_rfl⟩ : Set.Icc (0 : ℝ) 1) f = 1 - (f : ℝ) := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr f.property.2)]
  have hdist_sup :
      dist (⟨1, zero_le_one, le_rfl⟩ : Set.Icc (0 : ℝ) 1) (sSup S) =
        1 - sSup ((↑) '' S : Set ℝ) := by
    rw [Subtype.dist_eq, Real.dist_eq, hcoe_sup,
      abs_of_nonneg (sub_nonneg.mpr (csSup_le hS_im_ne fun _ ⟨x, _, hx⟩ ↦ hx ▸ x.property.2))]
  calc sInf ((fun g ↦ dist (⟨1, zero_le_one, le_rfl⟩ : Set.Icc (0 : ℝ) 1) g) '' S)
    _ ≤ dist (⟨1, zero_le_one, le_rfl⟩ : Set.Icc (0 : ℝ) 1) f :=
      csInf_le him_bdd ⟨f, hfS, rfl⟩
    _ = 1 - (f : ℝ) := hdist_f
    _ ≤ (1 - sSup ((↑) '' S : Set ℝ)) + ε := by linarith
    _ = dist (⟨1, zero_le_one, le_rfl⟩ : Set.Icc (0 : ℝ) 1) (sSup S) + ε := by
      rw [hdist_sup]

end Witnesses

end Metric

namespace Order

section Witnesses

/-- On `[0, 1]` with the complete lattice order, `1` is not weakly completely
join-irreducible, as witnessed by `{1 - 1 / (n + 1) | n : ℕ}`. -/
private theorem not_isWeakCompleteSupIrred_one_Icc_zero_one :
    let _ : Fact ((0 : ℝ) ≤ 1) := ⟨zero_le_one⟩
    ¬ IsWeakCompleteSupIrred (⟨1, zero_le_one, le_rfl⟩ : Set.Icc (0 : ℝ) 1) := by
  intro _ h
  let f : ℕ → Set.Icc (0 : ℝ) 1 := fun n ↦
    ⟨1 - 1 / ((n : ℝ) + 1), by
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hle : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) hpos.le
      linarith, by
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      linarith [div_pos one_pos hpos]⟩
  have hsup : (⨆ n : ℕ, f n) = ⟨1, zero_le_one, le_rfl⟩ := by
    apply Subtype.ext
    rw [Set.Icc.coe_iSup zero_le_one]
    apply le_antisymm
    · refine ciSup_le fun n ↦ (f n).property.2
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      have hfn : (1 : ℝ) ≤ (f n : ℝ) + ε := by
        dsimp [f]
        linarith
      have hbdd : BddAbove (Set.range fun k : ℕ ↦ (f k : ℝ)) :=
        ⟨1, by rintro _ ⟨k, rfl⟩; exact (f k).property.2⟩
      linarith [hfn, le_ciSup hbdd n]
  obtain ⟨n, hn⟩ := h.iSup f hsup
  have hlt : (f n : ℝ) < 1 := by
    dsimp [f]
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    linarith [div_pos one_pos hpos]
  exact hlt.ne (congrArg Subtype.val hn)

/-- On `Bool × Bool`, `(true, true)` is not weakly join-irreducible. -/
private theorem not_isWeakSupIrred_top_bool_prod :
    ¬ IsWeakSupIrred (true, true) := by
  intro h
  rcases h (true, false) (false, true) (by decide) with h1 | h2
  · cases h1
  · cases h2

end Witnesses

end Order

namespace Metric

section Witnesses

/-- On `Bool × Bool` with any nonnegative separated distance, `(true, true)` is not
`d`-irreducible. -/
private theorem not_isDistIrredOn_top_bool_prod {d : (Bool × Bool) → (Bool × Bool) → ℝ}
    (hnonneg : ∀ x y, 0 ≤ d x y) (hsep : ∀ x y, d x y = 0 ↔ x = y) :
    ¬ IsDistIrredOn d (true, true) :=
  fun h ↦ Order.not_isWeakSupIrred_top_bool_prod (h.isWeakSupIrred hnonneg hsep)

end Witnesses

end Metric

end PaperLib
