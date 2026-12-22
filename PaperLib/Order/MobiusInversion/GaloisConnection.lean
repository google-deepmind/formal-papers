module

public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Interval
public import Mathlib.Order.Closure

import TauCeti.Data.Finset.Basic

/-!
# Rota's Galois Connection Theorem and Closure-Operator Möbius Reduction

This module develops Gian-Carlo Rota's covariant and antitone Galois connection theorems for
incidence-algebra Möbius functions, their specializations to Galois insertions and Galois
coinsertions (including fiber vanishing at non-image basepoints and closed conditional evaluations),
Rota's closure-operator Möbius reduction on the subposet `c.Closeds` of closed elements, the
join-closure operator `ClosureOperator.supClosureOperator` recovering Weisner's cancellation
theorem, and domain-authentic finite witnesses over `ℤ`:

- **Covariant Galois connection support localization and Rota's fiber identity**: for any Galois
  connection `l ⊣ u` between locally finite partial orders over an associative unital ring `𝕜`,
  comparable preimages localize inside closed intervals
  (`GaloisConnection.mem_Icc_of_le_of_apply_eq`,
  `GaloisConnection.mem_Icc_of_le_of_apply_eq_right`) and the Möbius fiber sums coincide
  (`GaloisConnection.sum_Icc_filter_eq_mu`).
- **Bounded global fiber sums and antitone Galois connections**: global fiber identities on bounded
  locally finite partial orders (`GaloisConnection.sum_Icc_bot_top_filter_le_eq_mu`,
  `GaloisConnection.sum_Icc_bot_top_filter_eq_top_mu_bot`) and the dual fiber identity for mutually
  antitone adjunctions `y ≤ f x ↔ x ≤ g y` (`IncidenceAlgebra.sum_Icc_filter_eq_mu_of_antitone_gc`).
- **Galois insertions and Galois coinsertions**: exact Möbius pullbacks, non-image fiber vanishing,
  and conditional `ite` evaluations (`GaloisInsertion.mu_eq_sum_Icc_filter`,
  `GaloisInsertion.sum_Icc_filter_eq_zero_of_notMem_range`,
  `GaloisInsertion.sum_Icc_filter_eq_zero_of_u_l_ne`,
  `GaloisInsertion.sum_Icc_filter_eq_ite`, and dual `GaloisCoinsertion.*` theorems).
- **Rota's closure-operator Möbius reduction and Weisner specialization**: exact reduction of
  `IncidenceAlgebra.mu 𝕜 x y` on `c.Closeds` to ambient `c`-fiber Möbius sums
  (`ClosureOperator.mu_closeds_eq_sum_Icc_filter`), unconditional vanishing of `c`-fiber sums from
  any non-closed basepoint (`ClosureOperator.sum_Icc_filter_closure_eq_zero_of_not_isClosed`),
  bounded specializations, and the join-closure operator `ClosureOperator.supClosureOperator`
  recovering Weisner's theorem (`ClosureOperator.sum_Icc_bot_top_filter_sup_eq_top_mu_bot_eq_zero`,
  `ClosureOperator.sum_Icc_filter_sup_eq_mu_eq_zero`).

## Main declarations

- `GaloisConnection.mem_Icc_of_le_of_apply_eq`,
  `GaloisConnection.mem_Icc_of_le_of_apply_eq_right`,
  `GaloisConnection.sum_Icc_filter_eq_mu`: interval localization of preimages and Rota's covariant
  Galois connection theorem for Möbius functions.
- `GaloisConnection.sum_Icc_bot_top_filter_le_eq_mu`,
  `GaloisConnection.sum_Icc_bot_top_filter_eq_top_mu_bot`,
  `IncidenceAlgebra.sum_Icc_filter_eq_mu_of_antitone_gc`: bounded global fiber identities and the
  antitone Galois connection Möbius identity.
- `GaloisInsertion.mu_eq_sum_Icc_filter`,
  `GaloisInsertion.sum_Icc_filter_eq_zero_of_notMem_range`,
  `GaloisInsertion.sum_Icc_filter_eq_zero_of_u_l_ne`,
  `GaloisInsertion.sum_Icc_filter_eq_ite`,
  `GaloisCoinsertion.mu_eq_sum_Icc_filter`,
  `GaloisCoinsertion.sum_Icc_filter_eq_zero_of_notMem_range`,
  `GaloisCoinsertion.sum_Icc_filter_eq_zero_of_l_u_ne`,
  `GaloisCoinsertion.sum_Icc_filter_eq_ite`: Möbius reduction, non-image vanishing, and closed
  `ite` formulas for Galois insertions and coinsertions.
- `ClosureOperator.mu_closeds_eq_sum_Icc_filter`,
  `ClosureOperator.sum_Icc_filter_closure_eq_zero_of_not_isClosed`,
  `ClosureOperator.sum_Icc_bot_top_filter_closure_eq_top_mu_bot_eq_zero`,
  `ClosureOperator.mu_closeds_bot_top_eq_sum_Icc_filter`,
  `ClosureOperator.supClosureOperator`,
  `ClosureOperator.sum_Icc_filter_sup_eq_mu_eq_zero`,
  `ClosureOperator.sum_Icc_bot_top_filter_sup_eq_top_mu_bot_eq_zero`: Rota's closure-operator Möbius
  reduction and Weisner's theorem via join-closure.
-/

@[expose] public section

open Finset OrderDual IncidenceAlgebra

/-! ### 1. Rota's Covariant Galois Connection Theorem -/

namespace GaloisConnection

section SupportLocalization

/-- For a covariant Galois connection `l ⊣ u` on a locally finite preorder `α`, every `x` with
`a ≤ x` and `l x = b` lies in the finite closed interval `Finset.Icc a (u b)`. -/
theorem mem_Icc_of_le_of_apply_eq {α β : Type*} [Preorder α] [LocallyFiniteOrder α] [Preorder β]
    {l : α → β} {u : β → α} {a x : α} {b : β}
    (gc : GaloisConnection l u) (hax : a ≤ x) (hlx : l x = b) :
    x ∈ Finset.Icc a (u b) :=
  mem_Icc.mpr ⟨hax, (gc x b).mp hlx.le⟩

/-- For a covariant Galois connection `l ⊣ u` into a locally finite preorder `β`, every `y` with
`y ≤ b` and `u y = a` lies in the finite closed interval `Finset.Icc (l a) b`. -/
theorem mem_Icc_of_le_of_apply_eq_right {α β : Type*} [Preorder α] [Preorder β]
    [LocallyFiniteOrder β] {l : α → β} {u : β → α} {a : α} {y b : β}
    (gc : GaloisConnection l u) (hyb : y ≤ b) (huy : u y = a) :
    y ∈ Finset.Icc (l a) b :=
  mem_Icc.mpr ⟨(gc a y).mpr huy.symm.le, hyb⟩

end SupportLocalization

section RotaGalois

variable {𝕜 α β : Type*} [Ring 𝕜]
  [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α]
  [PartialOrder β] [LocallyFiniteOrder β] [DecidableEq β]
  {l : α → β} {u : β → α}

/-- **Rota's Galois connection theorem**: for any covariant Galois connection `l ⊣ u` between
locally finite partial orders `α` and `β` and any associative unital ring `𝕜`, the Möbius fiber sum
of `mu 𝕜 a x` over `{x ∈ [a, u b] | l x = b}` equals the Möbius fiber sum of `mu 𝕜 y b` over
`{y ∈ [l a, b] | u y = a}`. -/
theorem sum_Icc_filter_eq_mu (gc : GaloisConnection l u) (a : α) (b : β) :
    ∑ x ∈ (Finset.Icc a (u b)).filter (fun x ↦ l x = b), mu 𝕜 a x =
      ∑ y ∈ (Finset.Icc (l a) b).filter (fun y ↦ u y = a), mu 𝕜 y b := by
  classical
  have hleft :
      ∑ x ∈ (Finset.Icc a (u b)).filter (fun x ↦ l x = b), mu 𝕜 a x =
        ∑ x ∈ Finset.Icc a (u b), ∑ y ∈ Finset.Icc (l a) b,
          if l x ≤ y then mu 𝕜 a x * mu 𝕜 y b else 0 := by
    rw [sum_filter]
    refine sum_congr rfl fun x hx ↦ ?_
    obtain ⟨hax, _⟩ := mem_Icc.mp hx
    have hlax : l a ≤ l x := gc.monotone_l hax
    rw [← sum_filter, ← mul_sum]
    have hset : (Finset.Icc (l a) b).filter (fun y ↦ l x ≤ y) = Finset.Icc (l x) b := by
      ext y
      simp only [mem_filter, mem_Icc]
      exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨hlax.trans h.1, h.2⟩, h.1⟩⟩
    rw [hset, sum_Icc_mu_left]
    split_ifs <;> simp
  have hright :
      ∑ y ∈ (Finset.Icc (l a) b).filter (fun y ↦ u y = a), mu 𝕜 y b =
        ∑ y ∈ Finset.Icc (l a) b, ∑ x ∈ Finset.Icc a (u b),
          if l x ≤ y then mu 𝕜 a x * mu 𝕜 y b else 0 := by
    rw [sum_filter]
    refine sum_congr rfl fun y hy ↦ ?_
    obtain ⟨_, hyb⟩ := mem_Icc.mp hy
    have huyb : u y ≤ u b := gc.monotone_u hyb
    rw [← sum_filter, ← sum_mul]
    have hset : (Finset.Icc a (u b)).filter (fun x ↦ l x ≤ y) = Finset.Icc a (u y) := by
      ext x
      simp only [mem_filter, mem_Icc, gc x y]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans huyb⟩, h.2⟩⟩
    rw [hset, sum_Icc_mu_right]
    by_cases huy : u y = a
    · simp [huy]
    · simp [huy, Ne.symm huy]
  rw [hleft, hright, sum_comm]

end RotaGalois

/-! ### 2. Bounded Global Fiber Identities and Antitone Galois Connections -/

section BoundedGalois

variable {𝕜 α β : Type*} [Ring 𝕜]
  [PartialOrder α] [BoundedOrder α] [LocallyFiniteOrder α] [DecidableEq α]
  [PartialOrder β] [BoundedOrder β] [LocallyFiniteOrder β] [DecidableEq β]
  {l : α → β} {u : β → α}

/-- **Bounded global fiber identity**: for a covariant Galois connection `l ⊣ u` between bounded
locally finite partial orders over a ring `𝕜`, summing `mu 𝕜 a x` globally over `x ∈ [⊥, ⊤]` with
`a ≤ x` and `l x = b` equals summing `mu 𝕜 y b` globally over `y ∈ [⊥, ⊤]` with `y ≤ b` and
`u y = a`. -/
theorem sum_Icc_bot_top_filter_le_eq_mu [DecidableLE α] [DecidableLE β]
    (gc : GaloisConnection l u) (a : α) (b : β) :
    ∑ x ∈ (Finset.Icc (⊥ : α) ⊤).filter (fun x ↦ a ≤ x ∧ l x = b), mu 𝕜 a x =
      ∑ y ∈ (Finset.Icc (⊥ : β) ⊤).filter (fun y ↦ y ≤ b ∧ u y = a), mu 𝕜 y b := by
  have hset₁ :
      (Finset.Icc (⊥ : α) ⊤).filter (fun x ↦ a ≤ x ∧ l x = b) =
        (Finset.Icc a (u b)).filter (fun x ↦ l x = b) := by
    ext x
    simp only [mem_filter, mem_Icc, bot_le, le_top, and_self, true_and]
    exact ⟨fun ⟨hax, hlx⟩ ↦ ⟨mem_Icc.mp (gc.mem_Icc_of_le_of_apply_eq hax hlx), hlx⟩,
      fun ⟨⟨hax, _⟩, hlx⟩ ↦ ⟨hax, hlx⟩⟩
  have hset₂ :
      (Finset.Icc (⊥ : β) ⊤).filter (fun y ↦ y ≤ b ∧ u y = a) =
        (Finset.Icc (l a) b).filter (fun y ↦ u y = a) := by
    ext y
    simp only [mem_filter, mem_Icc, bot_le, le_top, and_self, true_and]
    exact ⟨fun ⟨hyb, huy⟩ ↦ ⟨mem_Icc.mp (gc.mem_Icc_of_le_of_apply_eq_right hyb huy), huy⟩,
      fun ⟨⟨_, hyb⟩, huy⟩ ↦ ⟨hyb, huy⟩⟩
  rw [hset₁, hset₂, gc.sum_Icc_filter_eq_mu]

/-- Global extremal specialization of Rota's Galois connection theorem on bounded locally finite
partial orders: the fiber sum of `mu 𝕜 ⊥ x` over `l x = ⊤` equals the fiber sum of `mu 𝕜 y ⊤` over
`u y = ⊥`. -/
theorem sum_Icc_bot_top_filter_eq_top_mu_bot (gc : GaloisConnection l u) :
    ∑ x ∈ (Finset.Icc (⊥ : α) ⊤).filter (fun x ↦ l x = ⊤), mu 𝕜 ⊥ x =
      ∑ y ∈ (Finset.Icc (⊥ : β) ⊤).filter (fun y ↦ u y = ⊥), mu 𝕜 y ⊤ := by
  classical
  simpa [bot_le, le_top] using gc.sum_Icc_bot_top_filter_le_eq_mu (𝕜 := 𝕜) (⊥ : α) (⊤ : β)

end BoundedGalois

end GaloisConnection

namespace IncidenceAlgebra

section AntitoneGalois

/-- Under a mutually antitone Galois adjunction `∀ x y, y ≤ f x ↔ x ≤ g y`, any `x` satisfying
`a ≤ x` and `f x = b` lies in `Finset.Icc a (g b)`. -/
theorem mem_Icc_of_le_of_antitone_gc_left {α β : Type*} [Preorder α] [LocallyFiniteOrder α]
    [Preorder β] {f : α → β} {g : β → α} (hf : ∀ x y, y ≤ f x ↔ x ≤ g y)
    {a x : α} {b : β} (hax : a ≤ x) (hfx : f x = b) :
    x ∈ Finset.Icc a (g b) :=
  mem_Icc.mpr ⟨hax, (hf x b).mp hfx.symm.le⟩

/-- Under a mutually antitone Galois adjunction `∀ x y, y ≤ f x ↔ x ≤ g y`, any `y` satisfying
`b ≤ y` and `g y = a` lies in `Finset.Icc b (f a)`. -/
theorem mem_Icc_of_le_of_antitone_gc_right {α β : Type*} [Preorder α] [Preorder β]
    [LocallyFiniteOrder β] {f : α → β} {g : β → α} (hf : ∀ x y, y ≤ f x ↔ x ≤ g y)
    {a : α} {b y : β} (hby : b ≤ y) (hgy : g y = a) :
    y ∈ Finset.Icc b (f a) :=
  mem_Icc.mpr ⟨hby, (hf a y).mpr hgy.symm.le⟩

/-- **Antitone Galois connection theorem for Möbius functions**: if `f : α → β` and `g : β → α`
between locally finite partial orders satisfy `∀ x y, y ≤ f x ↔ x ≤ g y`, then over any associative
unital ring `𝕜` and for all `a : α` and `b : β`,
`∑ x ∈ [a, g b] with f x = b, mu 𝕜 a x = ∑ y ∈ [b, f a] with g y = a, mu 𝕜 b y`. -/
theorem sum_Icc_filter_eq_mu_of_antitone_gc {𝕜 α β : Type*} [Ring 𝕜]
    [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α]
    [PartialOrder β] [LocallyFiniteOrder β] [DecidableEq β]
    {f : α → β} {g : β → α} (hf : ∀ x y, y ≤ f x ↔ x ≤ g y) (a : α) (b : β) :
    ∑ x ∈ (Finset.Icc a (g b)).filter (fun x ↦ f x = b), mu 𝕜 a x =
      ∑ y ∈ (Finset.Icc b (f a)).filter (fun y ↦ g y = a), mu 𝕜 b y := by
  have hgc : GaloisConnection (toDual ∘ f) (g ∘ ofDual) := fun x y ↦ hf x (ofDual y)
  have h := hgc.sum_Icc_filter_eq_mu (𝕜 := 𝕜) a (toDual b)
  simp only [Function.comp_apply, ofDual_toDual, toDual.injective.eq_iff] at h
  rw [h, Icc_toDual, filter_map, sum_map]
  simp only [Function.comp_def, Equiv.coe_toEmbedding, ofDual_toDual, mu_toDual]
  rfl

end AntitoneGalois

end IncidenceAlgebra

/-! ### 3. Galois Insertions, Galois Coinsertions, and Non-Image Fiber Vanishing -/

namespace GaloisInsertion

section ImageCharacterization

/-- For a Galois insertion `l ⊣ u` into a partial order `β`, an element `a : α` belongs to
`Set.range u` if and only if `u (l a) = a`. -/
theorem mem_range_u_iff {α β : Type*} [Preorder α] [PartialOrder β] {l : α → β} {u : β → α}
    (gi : GaloisInsertion l u) {a : α} :
    a ∈ Set.range u ↔ u (l a) = a :=
  ⟨by rintro ⟨b, rfl⟩; rw [gi.l_u_eq], fun h ↦ ⟨l a, h⟩⟩

end ImageCharacterization

section Mobius

variable {𝕜 α β : Type*} [Ring 𝕜]
  [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α]
  [PartialOrder β] [LocallyFiniteOrder β] [DecidableEq β]
  {l : α → β} {u : β → α}

/-- **Möbius reduction for Galois insertions**: if `gi : GaloisInsertion l u`, then for all
`b₁ b₂ : β`, `mu 𝕜 b₁ b₂` equals the fiber sum of `mu 𝕜 (u b₁) x` over `x ∈ [u b₁, u b₂]` with
`l x = b₂`. -/
theorem mu_eq_sum_Icc_filter (gi : GaloisInsertion l u) (b₁ b₂ : β) :
    mu 𝕜 b₁ b₂ =
      ∑ x ∈ (Finset.Icc (u b₁) (u b₂)).filter (fun x ↦ l x = b₂), mu 𝕜 (u b₁) x := by
  rw [gi.gc.sum_Icc_filter_eq_mu, gi.l_u_eq]
  by_cases hb : b₁ ≤ b₂
  · have hset : (Finset.Icc b₁ b₂).filter (fun y ↦ u y = u b₁) = {b₁} := by
      ext y
      simp only [mem_filter, mem_Icc, gi.u_injective.eq_iff, mem_singleton]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨h.symm.le, h ▸ hb⟩, h⟩⟩
    rw [hset, sum_singleton]
  · have hset : (Finset.Icc b₁ b₂).filter (fun y ↦ u y = u b₁) = ∅ := by
      rw [Icc_eq_empty hb, filter_empty]
    rw [hset, sum_empty, apply_eq_zero_of_not_le hb]

/-- **Non-image fiber vanishing for Galois insertions (range form)**: if `a ∉ Set.range u`, then
for every `b : β` the fiber Möbius sum over `{x ∈ [a, u b] | l x = b}` vanishes. -/
theorem sum_Icc_filter_eq_zero_of_notMem_range (gi : GaloisInsertion l u)
    {a : α} (ha : a ∉ Set.range u) (b : β) :
    ∑ x ∈ (Finset.Icc a (u b)).filter (fun x ↦ l x = b), mu 𝕜 a x = 0 := by
  rw [gi.gc.sum_Icc_filter_eq_mu]
  exact sum_eq_zero fun y hy ↦ (ha ⟨y, (mem_filter.mp hy).2⟩).elim

/-- **Non-image fiber vanishing for Galois insertions (fixed-point form)**: if `u (l a) ≠ a`, then
for every `b : β` the fiber Möbius sum over `{x ∈ [a, u b] | l x = b}` vanishes. -/
theorem sum_Icc_filter_eq_zero_of_u_l_ne (gi : GaloisInsertion l u)
    {a : α} (ha : u (l a) ≠ a) (b : β) :
    ∑ x ∈ (Finset.Icc a (u b)).filter (fun x ↦ l x = b), mu 𝕜 a x = 0 :=
  gi.sum_Icc_filter_eq_zero_of_notMem_range (mt gi.mem_range_u_iff.mp ha) b

/-- Complete conditional formula for the fiber Möbius sum of a Galois insertion `l ⊣ u`: for all
`a : α` and `b : β`, the sum equals `mu 𝕜 (l a) b` when `u (l a) = a` and `0` otherwise. -/
theorem sum_Icc_filter_eq_ite (gi : GaloisInsertion l u) (a : α) (b : β) :
    ∑ x ∈ (Finset.Icc a (u b)).filter (fun x ↦ l x = b), mu 𝕜 a x =
      if u (l a) = a then mu 𝕜 (l a) b else 0 := by
  split_ifs with ha
  · have h := (gi.mu_eq_sum_Icc_filter (𝕜 := 𝕜) (l a) b).symm
    rwa [ha] at h
  · exact gi.sum_Icc_filter_eq_zero_of_u_l_ne ha b

end Mobius

end GaloisInsertion

namespace GaloisCoinsertion

section ImageCharacterization

/-- For a Galois coinsertion `l ⊣ u` from a partial order `α`, an element `b : β` belongs to
`Set.range l` if and only if `l (u b) = b`. -/
theorem mem_range_l_iff {α β : Type*} [PartialOrder α] [Preorder β] {l : α → β} {u : β → α}
    (gci : GaloisCoinsertion l u) {b : β} :
    b ∈ Set.range l ↔ l (u b) = b :=
  ⟨by rintro ⟨a, rfl⟩; rw [gci.u_l_eq], fun h ↦ ⟨u b, h⟩⟩

end ImageCharacterization

section Mobius

variable {𝕜 α β : Type*} [Ring 𝕜]
  [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α]
  [PartialOrder β] [LocallyFiniteOrder β] [DecidableEq β]
  {l : α → β} {u : β → α}

/-- **Möbius reduction for Galois coinsertions**: if `gci : GaloisCoinsertion l u`, then for all
`a₁ a₂ : α`, `mu 𝕜 a₁ a₂` equals the fiber sum of `mu 𝕜 y (l a₂)` over `y ∈ [l a₁, l a₂]` with
`u y = a₁`. -/
theorem mu_eq_sum_Icc_filter (gci : GaloisCoinsertion l u) (a₁ a₂ : α) :
    mu 𝕜 a₁ a₂ =
      ∑ y ∈ (Finset.Icc (l a₁) (l a₂)).filter (fun y ↦ u y = a₁), mu 𝕜 y (l a₂) := by
  rw [← gci.gc.sum_Icc_filter_eq_mu, gci.u_l_eq]
  by_cases ha : a₁ ≤ a₂
  · have hset : (Finset.Icc a₁ a₂).filter (fun x ↦ l x = l a₂) = {a₂} := by
      ext x
      simp only [mem_filter, mem_Icc, gci.l_injective.eq_iff, mem_singleton]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨h ▸ ha, h.le⟩, h⟩⟩
    rw [hset, sum_singleton]
  · have hset : (Finset.Icc a₁ a₂).filter (fun x ↦ l x = l a₂) = ∅ := by
      rw [Icc_eq_empty ha, filter_empty]
    rw [hset, sum_empty, apply_eq_zero_of_not_le ha]

/-- **Non-image fiber vanishing for Galois coinsertions (range form)**: if `b ∉ Set.range l`, then
for every `a : α` the fiber Möbius sum over `{y ∈ [l a, b] | u y = a}` vanishes. -/
theorem sum_Icc_filter_eq_zero_of_notMem_range (gci : GaloisCoinsertion l u)
    (a : α) {b : β} (hb : b ∉ Set.range l) :
    ∑ y ∈ (Finset.Icc (l a) b).filter (fun y ↦ u y = a), mu 𝕜 y b = 0 := by
  rw [← gci.gc.sum_Icc_filter_eq_mu]
  exact sum_eq_zero fun x hx ↦ (hb ⟨x, (mem_filter.mp hx).2⟩).elim

/-- **Non-image fiber vanishing for Galois coinsertions (fixed-point form)**: if `l (u b) ≠ b`,
then for every `a : α` the fiber Möbius sum over `{y ∈ [l a, b] | u y = a}` vanishes. -/
theorem sum_Icc_filter_eq_zero_of_l_u_ne (gci : GaloisCoinsertion l u)
    (a : α) {b : β} (hb : l (u b) ≠ b) :
    ∑ y ∈ (Finset.Icc (l a) b).filter (fun y ↦ u y = a), mu 𝕜 y b = 0 :=
  gci.sum_Icc_filter_eq_zero_of_notMem_range a (mt gci.mem_range_l_iff.mp hb)

/-- Complete conditional formula for the fiber Möbius sum of a Galois coinsertion `l ⊣ u`: for all
`a : α` and `b : β`, the sum equals `mu 𝕜 a (u b)` when `l (u b) = b` and `0` otherwise. -/
theorem sum_Icc_filter_eq_ite (gci : GaloisCoinsertion l u) (a : α) (b : β) :
    ∑ y ∈ (Finset.Icc (l a) b).filter (fun y ↦ u y = a), mu 𝕜 y b =
      if l (u b) = b then mu 𝕜 a (u b) else 0 := by
  split_ifs with hb
  · have h := (gci.mu_eq_sum_Icc_filter (𝕜 := 𝕜) a (u b)).symm
    rwa [hb] at h
  · exact gci.sum_Icc_filter_eq_zero_of_l_u_ne a hb

end Mobius

end GaloisCoinsertion

/-! ### 4. Rota's Closure-Operator Möbius Reduction and Join-Closure Weisner Specialization -/

namespace ClosureOperator

section ClosureMobius

variable {𝕜 α : Type*} [Ring 𝕜] [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α]

/-- **Rota's closure-operator Möbius reduction**: for any closure operator `c` on a locally finite
partial order `α` and any associative unital ring `𝕜`, the Möbius function of the subposet
`c.Closeds` of `c`-closed elements satisfies
`mu 𝕜 x y = ∑ z ∈ [x.1, y.1] with c z = y.1, mu 𝕜 x.1 z` for all `x y : c.Closeds`. -/
theorem mu_closeds_eq_sum_Icc_filter (c : ClosureOperator α) [DecidablePred c.IsClosed]
    (x y : c.Closeds) :
    mu 𝕜 x y = ∑ z ∈ (Finset.Icc x.val y.val).filter (fun z ↦ c z = y.val), mu 𝕜 x.val z := by
  have h := c.gi.mu_eq_sum_Icc_filter (𝕜 := 𝕜) x y
  simpa [Subtype.ext_iff, toCloseds] using h

/-- **Non-closed basepoint fiber vanishing**: if `a : α` is not `c`-closed (`¬ c.IsClosed a`), then
for every `y : α` (whether `y` is `c`-closed or not), the fiber Möbius sum of `mu 𝕜 a z` over
`{z ∈ [a, y] | c z = y}` vanishes. -/
theorem sum_Icc_filter_closure_eq_zero_of_not_isClosed (c : ClosureOperator α)
    {a : α} (ha : ¬ c.IsClosed a) (y : α) :
    ∑ z ∈ (Finset.Icc a y).filter (fun z ↦ c z = y), mu 𝕜 a z = 0 := by
  classical
  by_cases hy : c.IsClosed y
  · have hul : (↑(c.toCloseds a) : α) ≠ a := fun h ↦ ha (c.isClosed_iff.mpr h)
    have h := c.gi.sum_Icc_filter_eq_zero_of_u_l_ne (𝕜 := 𝕜) hul ⟨y, hy⟩
    simpa [Subtype.ext_iff, toCloseds] using h
  · refine sum_eq_zero fun z hz ↦ ?_
    have hczy : c z = y := (mem_filter.mp hz).2
    exact (hy (hczy ▸ c.isClosed_closure z)).elim

/-- Complete conditional evaluation of the `c`-fiber Möbius sum over `{z ∈ [a, y] | c z = y}` for
all `a y : α`: it equals `mu 𝕜 ⟨a, ha⟩ ⟨y, hy⟩` when both `a` and `y` are `c`-closed, and `0`
otherwise. -/
theorem sum_Icc_filter_closure_eq_ite (c : ClosureOperator α) [DecidablePred c.IsClosed]
    (a y : α) :
    ∑ z ∈ (Finset.Icc a y).filter (fun z ↦ c z = y), mu 𝕜 a z =
      if ha : c.IsClosed a then
        if hy : c.IsClosed y then mu 𝕜 (⟨a, ha⟩ : c.Closeds) ⟨y, hy⟩ else 0
      else 0 := by
  split_ifs with ha hy
  · exact (c.mu_closeds_eq_sum_Icc_filter ⟨a, ha⟩ ⟨y, hy⟩).symm
  · refine sum_eq_zero fun z hz ↦ ?_
    have hczy : c z = y := (mem_filter.mp hz).2
    exact (hy (hczy ▸ c.isClosed_closure z)).elim
  · exact c.sum_Icc_filter_closure_eq_zero_of_not_isClosed ha y

end ClosureMobius

section BoundedClosure

variable {𝕜 α : Type*} [Ring 𝕜] [PartialOrder α] [BoundedOrder α] [LocallyFiniteOrder α]
  [DecidableEq α]

/-- On a bounded locally finite partial order `α`, if `c ⊥ ≠ ⊥`, then the global top-fiber Möbius
sum `∑ z ∈ [⊥, ⊤] with c z = ⊤, mu 𝕜 ⊥ z` vanishes. -/
theorem sum_Icc_bot_top_filter_closure_eq_top_mu_bot_eq_zero (c : ClosureOperator α)
    (hbot : c ⊥ ≠ ⊥) :
    ∑ z ∈ (Finset.Icc (⊥ : α) ⊤).filter (fun z ↦ c z = ⊤), mu 𝕜 ⊥ z = 0 :=
  c.sum_Icc_filter_closure_eq_zero_of_not_isClosed (mt c.isClosed_iff.mp hbot) ⊤

/-- On a bounded locally finite partial order `α` where `⊥` is `c`-closed, the Möbius value
`mu 𝕜 ⟨⊥, hbot⟩ ⟨⊤, c.isClosed_top⟩` in `c.Closeds` equals the global top-fiber Möbius sum
`∑ z ∈ [⊥, ⊤] with c z = ⊤, mu 𝕜 ⊥ z`. -/
theorem mu_closeds_bot_top_eq_sum_Icc_filter (c : ClosureOperator α) [DecidablePred c.IsClosed]
    (hbot : c.IsClosed (⊥ : α)) :
    mu 𝕜 (⟨⊥, hbot⟩ : c.Closeds) ⟨⊤, c.isClosed_top⟩ =
      ∑ z ∈ (Finset.Icc (⊥ : α) ⊤).filter (fun z ↦ c z = ⊤), mu 𝕜 ⊥ z :=
  c.mu_closeds_eq_sum_Icc_filter ⟨⊥, hbot⟩ ⟨⊤, c.isClosed_top⟩

end BoundedClosure

section SupClosure

/-- The join-closure operator `z ↦ z ⊔ a` on a join-semilattice `α`, whose closed elements are
precisely the upper ray `{x : α | a ≤ x}`. -/
def supClosureOperator {α : Type*} [SemilatticeSup α] (a : α) : ClosureOperator α where
  toFun z := z ⊔ a
  monotone' _ _ h := sup_le_sup_right h a
  le_closure' _ := le_sup_left
  idempotent' z := by rw [sup_assoc, sup_idem]

/-- Function-level unfolding of `ClosureOperator.supClosureOperator`. -/
theorem supClosureOperator_def {α : Type*} [SemilatticeSup α] (a : α) :
    ⇑(supClosureOperator a) = fun z ↦ z ⊔ a :=
  rfl

/-- Pointwise evaluation of `ClosureOperator.supClosureOperator`. -/
@[simp, grind =]
theorem supClosureOperator_apply {α : Type*} [SemilatticeSup α] (a z : α) :
    supClosureOperator a z = z ⊔ a :=
  rfl

/-- An element `x` is closed under `ClosureOperator.supClosureOperator a` if and only if `a ≤ x`. -/
@[simp, grind =]
theorem isClosed_supClosureOperator_iff {α : Type*} [SemilatticeSup α] {a x : α} :
    (supClosureOperator a).IsClosed x ↔ a ≤ x := by
  change x ⊔ a = x ↔ a ≤ x
  exact sup_eq_left

/-- **Interval Weisner cancellation via Rota's closure theorem**: in any locally finite
join-semilattice `α` over a ring `𝕜`, if `¬ a ≤ u` (in particular whenever `u < a`), then for every
`v : α` the Möbius sum `∑ z ∈ [u, v] with z ⊔ a = v, mu 𝕜 u z` vanishes. -/
theorem sum_Icc_filter_sup_eq_mu_eq_zero {𝕜 α : Type*} [Ring 𝕜] [SemilatticeSup α]
    [LocallyFiniteOrder α] [DecidableEq α] {a u : α} (hau : ¬ a ≤ u) (v : α) :
    ∑ z ∈ (Finset.Icc u v).filter (fun z ↦ z ⊔ a = v), mu 𝕜 u z = 0 := by
  have hnot : ¬ (supClosureOperator a).IsClosed u := by
    rwa [isClosed_supClosureOperator_iff]
  exact (supClosureOperator a).sum_Icc_filter_closure_eq_zero_of_not_isClosed hnot v

/-- **Weisner's theorem recovered from Rota's closure-operator reduction**: in any bounded locally
finite join-semilattice `α` over a ring `𝕜`, for every `a ≠ ⊥`,
`∑ z ∈ [⊥, ⊤] with z ⊔ a = ⊤, mu 𝕜 ⊥ z = 0`. -/
theorem sum_Icc_bot_top_filter_sup_eq_top_mu_bot_eq_zero {𝕜 α : Type*} [Ring 𝕜] [SemilatticeSup α]
    [BoundedOrder α] [LocallyFiniteOrder α] [DecidableEq α] {a : α} (ha : a ≠ ⊥) :
    ∑ z ∈ (Finset.Icc (⊥ : α) ⊤).filter (fun z ↦ z ⊔ a = ⊤), mu 𝕜 ⊥ z = 0 := by
  refine (supClosureOperator a).sum_Icc_bot_top_filter_closure_eq_top_mu_bot_eq_zero ?_
  rw [supClosureOperator_apply, bot_sup_eq]
  exact ha

end SupClosure

/-! ### 5. Domain-Authentic `[Nontrivial]` Witnesses -/

section Witnesses

private lemma mu_finset_of_subset_aux {𝕜 ι : Type*} [Ring 𝕜] [DecidableEq ι] {s t : Finset ι}
    (hst : s ⊆ t) : mu 𝕜 s t = (-1 : 𝕜) ^ (#t - #s) := by
  let ν : IncidenceAlgebra 𝕜 (Finset ι) :=
    ⟨fun a b ↦ if a ⊆ b then (-1 : 𝕜) ^ (#b - #a) else 0, fun _ _ h ↦ ite_eq_right h⟩
  have hν : ν * zeta 𝕜 = 1 := by
    ext a b hab
    change ∑ u ∈ Icc a b, (if a ⊆ u then (-1 : 𝕜) ^ (#u - #a) else 0) * zeta 𝕜 u b =
      if a = b then 1 else 0
    have hsum :
        ∑ u ∈ Icc a b, (if a ⊆ u then (-1 : 𝕜) ^ (#u - #a) else 0) * zeta 𝕜 u b =
          ∑ u ∈ Icc a b, (-1 : 𝕜) ^ (#u - #a) := by
      refine sum_congr rfl fun u hu ↦ ?_
      obtain ⟨hau, hub⟩ := mem_Icc.1 hu
      rw [ite_eq_left hau, zeta_of_le hub, mul_one]
    rw [hsum, sum_Icc_neg_one_pow_card_sub_card_left]
  have heq : ν = mu 𝕜 := left_inv_eq_right_inv hν (zeta_mul_mu (𝕜 := 𝕜) (α := Finset ι))
  have hval := (congr_fun (DFunLike.congr_fun heq s) t).symm
  simpa [ν, hst] using hval

/-- Finite closure operator on `Finset (Fin 3)` that leaves subsets disjoint from `{0, 1}` fixed
and adjoins `{0, 1}` to any subset meeting `{0, 1}`. -/
def pairMeetClosure : ClosureOperator (Finset (Fin 3)) :=
  ClosureOperator.ofPred
    (fun s ↦ if ({0, 1} : Finset (Fin 3)) ∩ s = ∅ then s else s ∪ {0, 1})
    (fun t ↦ ({0, 1} : Finset (Fin 3)) ∩ t = ∅ ∨ ({0, 1} : Finset (Fin 3)) ⊆ t)
    (fun s ↦ by
      split_ifs
      · exact Subset.rfl
      · exact subset_union_left)
    (fun s ↦ by
      split_ifs with h
      · exact Or.inl h
      · exact Or.inr subset_union_right)
    (fun s t hst ht ↦ by
      split_ifs with hs
      · exact hst
      · rcases ht with ht0 | ht1
        · exfalso
          have hsub : ({0, 1} : Finset (Fin 3)) ∩ s ⊆ ({0, 1} : Finset (Fin 3)) ∩ t :=
            inter_subset_inter Subset.rfl hst
          rw [ht0, subset_empty] at hsub
          exact hs hsub
        · exact union_subset hst ht1)

/-- Function-level unfolding of `ClosureOperator.pairMeetClosure`. -/
theorem pairMeetClosure_def :
    ⇑pairMeetClosure =
      fun s : Finset (Fin 3) ↦
        if ({0, 1} : Finset (Fin 3)) ∩ s = ∅ then s else s ∪ {0, 1} :=
  rfl

/-- Pointwise evaluation of `ClosureOperator.pairMeetClosure`. -/
@[simp, grind =]
theorem pairMeetClosure_apply (s : Finset (Fin 3)) :
    pairMeetClosure s = if ({0, 1} : Finset (Fin 3)) ∩ s = ∅ then s else s ∪ {0, 1} :=
  rfl

/-- Characterization of closed subsets under `ClosureOperator.pairMeetClosure`. -/
@[simp, grind =]
theorem isClosed_pairMeetClosure_iff {s : Finset (Fin 3)} :
    pairMeetClosure.IsClosed s ↔
      ({0, 1} : Finset (Fin 3)) ∩ s = ∅ ∨ ({0, 1} : Finset (Fin 3)) ⊆ s :=
  Iff.rfl

/-- Computable decidability of `pairMeetClosure.IsClosed`. -/
instance instDecidablePredPairMeetClosure : DecidablePred pairMeetClosure.IsClosed :=
  fun s ↦ decidable_of_iff
    (({0, 1} : Finset (Fin 3)) ∩ s = ∅ ∨ ({0, 1} : Finset (Fin 3)) ⊆ s)
    isClosed_pairMeetClosure_iff.symm

/-- Domain-authentic non-vacuity and separation witness on `Finset (Fin 3)` over `ℤ`: for the
closure operator `pairMeetClosure` (closing any subset meeting `{0, 1}` to contain `{0, 1}`), both
`Finset (Fin 3)` and `pairMeetClosure.Closeds` are `[Nontrivial]`, the closed-poset Möbius
invariant `mu ℤ ⟨∅, _⟩ ⟨univ, _⟩ = 1 ≠ 0` strictly disagrees with the ambient Boolean Möbius value
`mu ℤ ∅ univ = -1`, and at the non-closed singleton `{0}` the top-fiber Möbius sum vanishes. -/
theorem exists_finset_fin3_closure_mobius_witness :
    ∃ hbot : pairMeetClosure.IsClosed (∅ : Finset (Fin 3)),
      Nontrivial (Finset (Fin 3)) ∧
      Nontrivial pairMeetClosure.Closeds ∧
      mu ℤ (⟨∅, hbot⟩ : pairMeetClosure.Closeds) ⟨Finset.univ, pairMeetClosure.isClosed_top⟩ =
        1 ∧
      mu ℤ (⟨∅, hbot⟩ : pairMeetClosure.Closeds) ⟨Finset.univ, pairMeetClosure.isClosed_top⟩ ≠
        0 ∧
      mu ℤ (∅ : Finset (Fin 3)) Finset.univ = -1 ∧
      mu ℤ (⟨∅, hbot⟩ : pairMeetClosure.Closeds) ⟨Finset.univ, pairMeetClosure.isClosed_top⟩ ≠
        mu ℤ (∅ : Finset (Fin 3)) Finset.univ ∧
      ¬ pairMeetClosure.IsClosed ({0} : Finset (Fin 3)) ∧
      ∑ z ∈ (Finset.Icc ({0} : Finset (Fin 3)) Finset.univ).filter
        (fun z ↦ pairMeetClosure z = Finset.univ), mu ℤ ({0} : Finset (Fin 3)) z = 0 := by
  have hbot : pairMeetClosure.IsClosed (∅ : Finset (Fin 3)) :=
    isClosed_pairMeetClosure_iff.mpr (Or.inl (by decide))
  have hnot : ¬ pairMeetClosure.IsClosed ({0} : Finset (Fin 3)) := by
    rw [isClosed_pairMeetClosure_iff]
    decide
  have hmu_closeds :
      mu ℤ (⟨∅, hbot⟩ : pairMeetClosure.Closeds) ⟨Finset.univ, pairMeetClosure.isClosed_top⟩ =
        1 := by
    rw [pairMeetClosure.mu_closeds_eq_sum_Icc_filter]
    have hcongr :
        ∑ z ∈ (Finset.Icc (∅ : Finset (Fin 3)) Finset.univ).filter
          (fun z ↦ pairMeetClosure z = Finset.univ), mu ℤ (∅ : Finset (Fin 3)) z =
        ∑ z ∈ (Finset.Icc (∅ : Finset (Fin 3)) Finset.univ).filter
          (fun z ↦ pairMeetClosure z = Finset.univ), (-1 : ℤ) ^ #z := by
      refine sum_congr rfl fun z _ ↦ ?_
      rw [mu_finset_of_subset_aux (empty_subset z), card_empty, Nat.sub_zero]
    rw [hcongr]
    decide
  have hmu_amb : mu ℤ (∅ : Finset (Fin 3)) Finset.univ = -1 := by
    rw [mu_finset_of_subset_aux (empty_subset Finset.univ)]
    decide
  refine ⟨hbot, inferInstance, ?_, hmu_closeds, ?_, hmu_amb, ?_, hnot,
    pairMeetClosure.sum_Icc_filter_closure_eq_zero_of_not_isClosed hnot Finset.univ⟩
  · exact ⟨⟨∅, hbot⟩, ⟨Finset.univ, pairMeetClosure.isClosed_top⟩,
      fun h ↦ (by decide : (∅ : Finset (Fin 3)) ≠ Finset.univ) (congrArg Subtype.val h)⟩
  · rw [hmu_closeds]
    decide
  · rw [hmu_closeds, hmu_amb]
    decide

/-- Non-vacuity and non-tautology witness for `ClosureOperator.supClosureOperator` on
`Finset (Fin 3)`: for `a = {0}`, `{0, 2}` is `supClosureOperator {0}`-closed whereas `{1}` is not,
and Weisner's top-fiber sum vanishes over `ℤ`. -/
theorem exists_supClosureOperator_nonvacuity_witness :
    Nontrivial (Finset (Fin 3)) ∧
      (supClosureOperator ({0} : Finset (Fin 3))).IsClosed ({0, 2} : Finset (Fin 3)) ∧
      ¬ (supClosureOperator ({0} : Finset (Fin 3))).IsClosed ({1} : Finset (Fin 3)) ∧
      ∑ z ∈ (Finset.Icc (∅ : Finset (Fin 3)) Finset.univ).filter
        (fun z ↦ z ∪ {0} = Finset.univ), mu ℤ (∅ : Finset (Fin 3)) z = 0 := by
  refine ⟨inferInstance, ?_, ?_, ?_⟩
  · rw [isClosed_supClosureOperator_iff]
    decide
  · rw [isClosed_supClosureOperator_iff]
    decide
  · exact sum_Icc_bot_top_filter_sup_eq_top_mu_bot_eq_zero (a := ({0} : Finset (Fin 3))) (by decide)

end Witnesses

end ClosureOperator
