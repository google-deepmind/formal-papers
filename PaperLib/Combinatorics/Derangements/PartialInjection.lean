module

public import Mathlib.RingTheory.Polynomial.Pochhammer
public import TauCeti.GroupTheory.Perm.OrbitCount.Basic

import PaperLib.Combinatorics.Enumerative.Twelvefold
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Partial-Injection Cycle Splitting and Rising-Factorial Identity

Given a finite type `α`, a subset `s : Finset α`, and an injection `ψ : ↥s ↪ α`, this module
splits every permutation `σ : Equiv.Perm α` extending `ψ` into its closed cycles inside `s`
(`Equiv.Perm.closedCycleCount s ψ`) and an induced first-exit permutation on `{x : α // x ∉ s}`
(`Equiv.Perm.permExtendInjEquiv s ψ`), proves the additive orbit-count law
`Equiv.Perm.orbitCount_permExtendInjEquiv`, deduces the closed-cycle rising-factorial generating
identity `Equiv.Perm.sum_pow_closedCycleCount_eq_ascPochhammer` by Pochhammer cancellation in
`ℤ[X]`, and records sigma-fiber additivity `Equiv.Perm.closedCycleCount_sigma`.

## Main declarations

- `Equiv.Perm.closedCycleCount`: number of closed cycles contained in `s` of `ψ : ↥s ↪ α`.
- `Equiv.Perm.permExtendInjEquiv`: canonical equivalence
  `{σ : Perm α // ∀ x : ↥s, σ x.1 = ψ x} ≃ Perm {x : α // x ∉ s}`.
- `Equiv.Perm.orbitCount_permExtendInjEquiv`: additive splitting
  `TauCeti.orbitCount σ.1 = closedCycleCount s ψ + TauCeti.orbitCount (permExtendInjEquiv s ψ σ)`.
- `Equiv.Perm.sum_pow_closedCycleCount_eq_ascPochhammer`:
  `∑ ψ : ↥s ↪ α, x ^ closedCycleCount s ψ = (ascPochhammer R s.card).eval (x + (|α| - |s|))`.
- `Equiv.Perm.closedCycleCount_sigma`: fiberwise additivity of `closedCycleCount` on
  `Σ i : ι, Fin (k i)`.

## References

* Shalosh B. Ekhad, Doron Zeilberger, *Efficient Weighted Counting of Multiset Derangements*,
  arXiv:2501.04189 (2025) (source licensed under CC BY 4.0).
-/

public section

open Finset
open scoped Polynomial

namespace Equiv.Perm

section PartialInjectionSplitting

private def stepMap {α : Type*} [DecidableEq α] (s : Finset α) (ψ : ↥s ↪ α) (x : α) : α :=
  if hx : x ∈ s then ψ ⟨x, hx⟩ else x

private lemma stepMap_of_mem {α : Type*} [DecidableEq α] {s : Finset α} {ψ : ↥s ↪ α} {x : α}
    (hx : x ∈ s) : stepMap s ψ x = ψ ⟨x, hx⟩ := dite_eq_left hx

private lemma stepMap_of_notMem {α : Type*} [DecidableEq α] {s : Finset α} {ψ : ↥s ↪ α} {x : α}
    (hx : x ∉ s) : stepMap s ψ x = x := dite_eq_right hx

private lemma iterate_stepMap_eq_of_notMem {α : Type*} [DecidableEq α] {s : Finset α}
    {ψ : ↥s ↪ α} {x : α} {m k : ℕ} (hm : (stepMap s ψ)^[m] x ∉ s) (hmk : m ≤ k) :
    (stepMap s ψ)^[k] x = (stepMap s ψ)^[m] x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk
  rw [add_comm, Function.iterate_add_apply]
  clear hmk
  induction d with
  | zero => rfl
  | succ d ih => rw [Function.iterate_succ_apply', ih, stepMap_of_notMem hm]

private lemma iterate_stepMap_cancel {α : Type*} [Fintype α] [DecidableEq α] {s : Finset α}
    {ψ : ↥s ↪ α} {x y : α}
    (hx : ∀ k ≤ Fintype.card α, (stepMap s ψ)^[k] x ∈ s)
    (hy : ∀ k ≤ Fintype.card α, (stepMap s ψ)^[k] y ∈ s) :
    ∀ {i j : ℕ}, i ≤ j → j ≤ Fintype.card α →
      (stepMap s ψ)^[i] x = (stepMap s ψ)^[j] y → x = (stepMap s ψ)^[j - i] y
  | 0, _, _, _, heq => by simpa using heq
  | i + 1, j, hij, hj, heq => by
    have hj1 : j = (j - 1) + 1 := by omega
    rw [Function.iterate_succ_apply', hj1, Function.iterate_succ_apply',
      stepMap_of_mem (hx i (by omega)), stepMap_of_mem (hy (j - 1) (by omega))] at heq
    have hprev := congrArg (Subtype.val : ↥s → α) (ψ.injective heq)
    simpa [show j - 1 - i = j - (i + 1) by omega] using
      iterate_stepMap_cancel hx hy (by omega : i ≤ j - 1) (by omega) hprev

private lemma perm_iterate_eq_stepMap {α : Type*} [DecidableEq α] {s : Finset α} {ψ : ↥s ↪ α}
    (σ : {σ : Perm α // ∀ x : ↥s, σ x.val = ψ x}) (x : α) :
    ∀ k : ℕ, (∀ j < k, (stepMap s ψ)^[j] x ∈ s) → (σ.val ^ k) x = (stepMap s ψ)^[k] x
  | 0, _ => rfl
  | k + 1, hk => by
    have ih := perm_iterate_eq_stepMap σ x k fun j hj ↦ hk j (Nat.lt_succ_of_lt hj)
    have hmem : (stepMap s ψ)^[k] x ∈ s := hk k (Nat.lt_succ_self k)
    rw [pow_succ', Perm.mul_apply, ih, Function.iterate_succ_apply', stepMap_of_mem hmem,
      σ.property ⟨_, hmem⟩]

section FintypeCarrier

variable {α : Type*} [Fintype α] [DecidableEq α]

private def endPt (s : Finset α) (ψ : ↥s ↪ α) (x : α) : α :=
  (stepMap s ψ)^[Fintype.card α] x

private lemma endPt_notMem_of_notMem_range {s : Finset α} {ψ : ↥s ↪ α} {b : α}
    (hb : b ∉ Set.range ψ) : endPt s ψ b ∉ s := by
  intro hmem
  dsimp [endPt] at hmem
  have hall : ∀ k ≤ Fintype.card α, (stepMap s ψ)^[k] b ∈ s := fun k hk ↦ by
    by_contra hnot
    rw [iterate_stepMap_eq_of_notMem hnot hk] at hmem
    exact hnot hmem
  have hnotinj : ¬ Function.Injective
      (fun k : Fin (Fintype.card α + 1) ↦ (stepMap s ψ)^[k.val] b) := fun hinj ↦ by
    have := Fintype.card_le_of_injective _ hinj; rw [Fintype.card_fin] at this; omega
  obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hnotinj
  wlog hlt : i.val < j.val generalizing i j
  · exact this j i hij.symm hne.symm
      (lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Fin.val_ne_of_ne hne).symm)
  have hper := iterate_stepMap_cancel hall hall hlt.le (by omega) hij
  rw [show j.val - i.val = (j.val - i.val - 1) + 1 by omega, Function.iterate_succ_apply',
    stepMap_of_mem (hall _ (by omega))] at hper
  exact hb ⟨_, hper.symm⟩

private lemma endPt_injOn {s : Finset α} {ψ : ↥s ↪ α} {b₁ b₂ : α}
    (hb₁ : b₁ ∉ Set.range ψ) (hb₂ : b₂ ∉ Set.range ψ) (heq : endPt s ψ b₁ = endPt s ψ b₂) :
    b₁ = b₂ := by
  classical
  have ex₁ : ∃ k, (stepMap s ψ)^[k] b₁ ∉ s := ⟨Fintype.card α, endPt_notMem_of_notMem_range hb₁⟩
  have ex₂ : ∃ k, (stepMap s ψ)^[k] b₂ ∉ s := ⟨Fintype.card α, endPt_notMem_of_notMem_range hb₂⟩
  set m₁ := Nat.find ex₁; set m₂ := Nat.find ex₂
  have hmatch : (stepMap s ψ)^[m₁] b₁ = (stepMap s ψ)^[m₂] b₂ := by
    rw [← iterate_stepMap_eq_of_notMem (Nat.find_spec ex₁) (Nat.find_min' ex₁
        (endPt_notMem_of_notMem_range hb₁)),
      ← iterate_stepMap_eq_of_notMem (Nat.find_spec ex₂) (Nat.find_min' ex₂
        (endPt_notMem_of_notMem_range hb₂))]
    exact heq
  have hback : ∀ k ≤ min m₁ m₂, (stepMap s ψ)^[m₁ - k] b₁ = (stepMap s ψ)^[m₂ - k] b₂ := by
    intro k hk; induction k with
    | zero => simpa using hmatch
    | succ k ih =>
      have hk' := ih (by omega)
      have hs₁ : (stepMap s ψ)^[m₁ - (k + 1)] b₁ ∈ s := not_not.mp (Nat.find_min ex₁ (by omega))
      have hs₂ : (stepMap s ψ)^[m₂ - (k + 1)] b₂ ∈ s := not_not.mp (Nat.find_min ex₂ (by omega))
      rw [show m₁ - k = (m₁ - (k + 1)) + 1 by omega, show m₂ - k = (m₂ - (k + 1)) + 1 by omega,
        Function.iterate_succ_apply', Function.iterate_succ_apply', stepMap_of_mem hs₁,
        stepMap_of_mem hs₂] at hk'
      exact congrArg (Subtype.val : ↥s → α) (ψ.injective hk')
  rcases le_total m₁ m₂ with hle | hle
  · have hstep := hback m₁ (le_min le_rfl hle)
    rw [Nat.sub_self, Function.iterate_zero_apply] at hstep
    by_cases hlt : m₁ = m₂
    · simpa [hlt] using hstep
    · have hs₂ : (stepMap s ψ)^[m₂ - m₁ - 1] b₂ ∈ s := not_not.mp (Nat.find_min ex₂ (by omega))
      rw [show m₂ - m₁ = (m₂ - m₁ - 1) + 1 by omega, Function.iterate_succ_apply',
        stepMap_of_mem hs₂] at hstep
      exact absurd ⟨_, hstep.symm⟩ hb₁
  · have hstep := hback m₂ (le_min hle le_rfl)
    rw [Nat.sub_self, Function.iterate_zero_apply] at hstep
    by_cases hlt : m₁ = m₂
    · simpa [hlt] using hstep
    · have hs₁ : (stepMap s ψ)^[m₁ - m₂ - 1] b₁ ∈ s := not_not.mp (Nat.find_min ex₁ (by omega))
      rw [show m₁ - m₂ = (m₁ - m₂ - 1) + 1 by omega, Function.iterate_succ_apply',
        stepMap_of_mem hs₁] at hstep
      exact absurd ⟨_, hstep⟩ hb₂

private noncomputable def endPtEquiv (s : Finset α) (ψ : ↥s ↪ α) :
    {b : α // b ∉ Set.range ψ} ≃ {a : α // a ∉ s} :=
  Equiv.ofBijective (fun b ↦ ⟨endPt s ψ b.val, endPt_notMem_of_notMem_range b.property⟩) <|
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun b₁ b₂ h ↦ Subtype.ext (endPt_injOn b₁.property b₂.property (congrArg Subtype.val h)), by
        have hr : Fintype.card (Set.range ψ) = Fintype.card ↥s :=
          (Fintype.card_congr (Equiv.ofInjective ψ ψ.injective)).symm
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, hr]⟩

private def closedCyclePred (s : Finset α) (ψ : ↥s ↪ α) (x : α) : Prop :=
  (stepMap s ψ)^[Fintype.card α] x ∈ s

private lemma closedCyclePred_mem {s : Finset α} {ψ : ↥s ↪ α} {x : α}
    (hx : closedCyclePred s ψ x) : x ∈ s := by
  by_contra hnot
  exact hnot
    (by simpa [closedCyclePred, iterate_stepMap_eq_of_notMem hnot (Nat.zero_le _)] using hx)

private lemma closedCyclePred_stepMap_iff {s : Finset α} {ψ : ↥s ↪ α} (x : α) :
    closedCyclePred s ψ (stepMap s ψ x) ↔ closedCyclePred s ψ x := by
  dsimp [closedCyclePred]
  rw [← Function.iterate_succ_apply]
  constructor
  · intro h; by_contra hnot
    rw [Function.iterate_succ_apply', stepMap_of_notMem hnot] at h; exact hnot h
  · intro h
    have hall : ∀ k ≤ Fintype.card α, (stepMap s ψ)^[k] x ∈ s := fun k hk ↦ by
      by_contra hnot
      rw [iterate_stepMap_eq_of_notMem hnot hk] at h
      exact hnot h
    have hnotinj : ¬ Function.Injective
        (fun k : Fin (Fintype.card α + 1) ↦ (stepMap s ψ)^[k.val] x) := fun hinj ↦ by
      have := Fintype.card_le_of_injective _ hinj; rw [Fintype.card_fin] at this; omega
    obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hnotinj
    wlog hlt : i.val < j.val generalizing i j
    · exact this j i hij.symm hne.symm
        (lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Fin.val_ne_of_ne hne).symm)
    have hper := iterate_stepMap_cancel hall hall hlt.le (by omega) hij
    rw [show (Fintype.card α).succ =
        (Fintype.card α + 1 - (j.val - i.val)) + (j.val - i.val) by omega,
      Function.iterate_add_apply, ← hper]
    exact hall _ (by omega)

private lemma closedCyclePred_iff_forall {s : Finset α} {ψ : ↥s ↪ α} {x : α} :
    closedCyclePred s ψ x ↔ ∀ k : ℕ, (stepMap s ψ)^[k] x ∈ s := by
  refine ⟨fun h k ↦ ?_, fun h ↦ h _⟩
  have hk : closedCyclePred s ψ ((stepMap s ψ)^[k] x) := by
    induction k with
    | zero => exact h
    | succ k ih => rw [Function.iterate_succ_apply']; exact (closedCyclePred_stepMap_iff _).mpr ih
  exact closedCyclePred_mem hk

private noncomputable def closedPerm (s : Finset α) (ψ : ↥s ↪ α) :
    Perm {x : α // closedCyclePred s ψ x} := by
  classical
  exact Equiv.ofBijective
    (fun x ↦ ⟨stepMap s ψ x.val, (closedCyclePred_stepMap_iff x.val).mpr x.property⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun x y h ↦ by
      have h' := congrArg (Subtype.val : {x : α // closedCyclePred s ψ x} → α) h
      dsimp at h'
      rw [stepMap_of_mem (closedCyclePred_mem x.property),
        stepMap_of_mem (closedCyclePred_mem y.property)] at h'
      exact Subtype.ext (congrArg (Subtype.val : ↥s → α) (ψ.injective h')), rfl⟩)

/-- Number of closed cycles contained in `s` of a partial injection `ψ : ↥s ↪ α`. -/
noncomputable def closedCycleCount (s : Finset α) (ψ : ↥s ↪ α) : ℕ :=
  TauCeti.orbitCount (closedPerm s ψ)

private noncomputable def extBijEquiv (s : Finset α) (ψ : ↥s ↪ α) :
    {σ : Perm α // ∀ x : ↥s, σ x.val = ψ x} ≃ ({x : α // x ∉ s} ≃ {y : α // y ∉ Set.range ψ}) where
  toFun σ := Equiv.ofBijective (fun x ↦ ⟨σ.val x.val, by
    rintro ⟨y, hy⟩; exact x.property (σ.val.injective ((σ.property y).trans hy) ▸ y.property)⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h ↦ Subtype.ext (σ.val.injective (congrArg Subtype.val h)), by
        have hr : Fintype.card (Set.range ψ) = Fintype.card ↥s :=
          (Fintype.card_congr (Equiv.ofInjective ψ ψ.injective)).symm
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, hr]⟩)
  invFun f := ⟨Equiv.ofBijective
    (fun x ↦ if hx : x ∈ s then ψ ⟨x, hx⟩ else (f ⟨x, hx⟩).val)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun x₁ x₂ h ↦ by
      dsimp at h; split_ifs at h with h₁ h₂ h₂
      · exact congrArg (Subtype.val : ↥s → α) (ψ.injective h)
      · exact False.elim ((f ⟨x₂, h₂⟩).property ⟨⟨x₁, h₁⟩, h⟩)
      · exact False.elim ((f ⟨x₁, h₁⟩).property ⟨⟨x₂, h₂⟩, h.symm⟩)
      · exact congrArg Subtype.val (f.injective (Subtype.ext h)), rfl⟩),
    fun x ↦ by simp [x.property]⟩
  left_inv σ := Subtype.ext (by
    ext x; change (if hx : x ∈ s then ψ ⟨x, hx⟩ else σ.val x) = σ.val x
    split_ifs with hx
    · exact (σ.property ⟨x, hx⟩).symm
    · rfl)
  right_inv f := by
    ext x; change (if hx : x.val ∈ s then ψ ⟨x.val, hx⟩ else (f ⟨x.val, hx⟩).val) = (f x).val
    rw [dite_eq_right x.property]

/-- **Partial-injection cycle splitting equivalence**: permutations of `α` extending `ψ : ↥s ↪ α`
are canonically equivalent to permutations of `{x : α // x ∉ s}` via first exit along `ψ`. -/
noncomputable def permExtendInjEquiv (s : Finset α) (ψ : ↥s ↪ α) :
    {σ : Perm α // ∀ x : ↥s, σ x.val = ψ x} ≃ Perm {x : α // x ∉ s} :=
  (extBijEquiv s ψ).trans (Equiv.equivCongr (Equiv.refl _) (endPtEquiv s ψ))

private lemma perm_zpow_closedPerm {s : Finset α} {ψ : ↥s ↪ α}
    (σ : {σ : Perm α // ∀ x : ↥s, σ x.val = ψ x}) (x : {x : α // closedCyclePred s ψ x})
    (k : ℤ) : ((σ.val ^ k) x.val) = ((closedPerm s ψ ^ k) x).val := by
  have hsem : Function.Semiconj (Subtype.val : {y : α // closedCyclePred s ψ y} → α)
      (closedPerm s ψ) σ.val := fun y ↦ by
    dsimp [closedPerm]
    rw [stepMap_of_mem (closedCyclePred_mem y.property), σ.property ⟨y.val, closedCyclePred_mem
        y.property⟩]
  exact (hsem.perm_zpow_right k x).symm

/-- Orbit-count splitting for `Equiv.Perm.permExtendInjEquiv`:
`orbitCount σ.1 = closedCycleCount s ψ + orbitCount (permExtendInjEquiv s ψ σ)`. -/
theorem orbitCount_permExtendInjEquiv (s : Finset α) (ψ : ↥s ↪ α)
    (σ : {σ : Perm α // ∀ x : ↥s, σ x.val = ψ x}) :
    TauCeti.orbitCount σ.val =
      closedCycleCount s ψ + TauCeti.orbitCount (permExtendInjEquiv s ψ σ) := by
  classical
  let τ := permExtendInjEquiv s ψ σ
  have hclosed_iff : ∀ x y : {z : α // closedCyclePred s ψ z},
      (closedPerm s ψ).SameCycle x y ↔ σ.val.SameCycle x.val y.val := fun x y ↦
    ⟨fun ⟨k, hk⟩ ↦ ⟨k, by rw [perm_zpow_closedPerm, hk]⟩,
     fun ⟨k, hk⟩ ↦ ⟨k, Subtype.ext (by rw [← perm_zpow_closedPerm, hk])⟩⟩
  have hclosed_disj : ∀ (x : {z : α // closedCyclePred s ψ z}) (a : {z : α // z ∉ s}),
      ¬ σ.val.SameCycle x.val a.val := fun x a ⟨k, hk⟩ ↦ by
    rw [perm_zpow_closedPerm] at hk; exact a.property (hk ▸ closedCyclePred_mem
        ((closedPerm s ψ ^ k) x).property)
  have hexit_cycle : ∀ z : α, ¬ closedCyclePred s ψ z →
      endPt s ψ z ∉ s ∧ σ.val.SameCycle z (endPt s ψ z) := fun z hz ↦ by
    have ex : ∃ k, (stepMap s ψ)^[k] z ∉ s := ⟨Fintype.card α, hz⟩
    set m := Nat.find ex
    have hend : endPt s ψ z = (stepMap s ψ)^[m] z :=
      iterate_stepMap_eq_of_notMem (Nat.find_spec ex) (Nat.find_min' ex hz)
    refine ⟨hend ▸ Nat.find_spec ex, ⟨m, ?_⟩⟩
    rw [zpow_natCast, hend, perm_iterate_eq_stepMap σ z m]
    intro j hj; exact not_not.mp (Nat.find_min ex hj)
  have hτ_step : ∀ a : {z : α // z ∉ s}, σ.val.SameCycle a.val (τ a).val := fun a ↦ by
    have hnot : ¬ closedCyclePred s ψ (σ.val a.val) := by
      refine endPt_notMem_of_notMem_range ?_
      rintro ⟨y, hy⟩; exact a.property (σ.val.injective ((σ.property y).trans hy) ▸ y.property)
    have h1 : σ.val.SameCycle a.val (σ.val a.val) :=
      Equiv.Perm.sameCycle_apply_right.mpr (SameCycle.refl _ _)
    exact h1.trans (hexit_cycle _ hnot).2
  have hopen_iff : ∀ a₁ a₂ : {z : α // z ∉ s}, τ.SameCycle a₁ a₂ ↔
      σ.val.SameCycle a₁.val a₂.val := by
    intro a₁ a₂; refine ⟨fun h ↦ h.map_of_forall_sameCycle_apply hτ_step, fun ⟨z, hz⟩ ↦ ?_⟩
    obtain ⟨k, hkpos, hk⟩ := (isOfFinOrder_of_finite σ.val).exists_pow_eq_one
    let r : ℕ := (z % (k : ℤ)).toNat
    have hr : (r : ℤ) = z % (k : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg z (by exact_mod_cast hkpos.ne'))
    have hpowk : σ.val ^ (k : ℤ) = 1 := by exact_mod_cast hk
    have hn : (σ.val ^ r) a₁.val = a₂.val := by
      rw [← zpow_natCast, hr]; conv_rhs => rw [← hz, ← Int.mul_ediv_add_emod z k, zpow_add,
        zpow_mul, hpowk, one_zpow, one_mul]
    have hind : ∀ N : ℕ, ∀ u v : {z : α // z ∉ s}, (σ.val ^ N) u.val = v.val → τ.SameCycle u v := by
      intro N; induction N using Nat.strong_induction_on with
      | _ N ih =>
        intro u v huv; cases N with
        | zero => rw [pow_zero, one_apply] at huv; exact Subtype.ext huv ▸ SameCycle.refl τ u
        | succ N' =>
          let b := σ.val u.val
          have hb : b ∉ Set.range ψ := by
            rintro ⟨y, hy⟩; exact u.property (σ.val.injective
                ((σ.property y).trans hy) ▸ y.property)
          have hex : ∃ k, (stepMap s ψ)^[k] b ∉ s :=
            ⟨Fintype.card α, endPt_notMem_of_notMem_range hb⟩
          set m := Nat.find hex
          have hm : m ≤ Fintype.card α := Nat.find_min' hex (endPt_notMem_of_notMem_range hb)
          have hN' : m ≤ N' := by
            by_contra hlt
            have hmem : (stepMap s ψ)^[N'] b ∈ s := not_not.mp (Nat.find_min hex (by omega))
            have heq := perm_iterate_eq_stepMap σ b N' fun j hj ↦
              not_not.mp (Nat.find_min hex (by omega))
            rw [pow_succ, Perm.mul_apply] at huv; change (σ.val ^ N') b = v.val at huv
            rw [heq] at huv; exact v.property (huv ▸ hmem)
          have hstep_m : (σ.val ^ (m + 1)) u.val = (τ u).val := by
            rw [pow_succ, Perm.mul_apply]
            have htau : (τ u).val = endPt s ψ b := rfl
            rw [htau, perm_iterate_eq_stepMap σ b m fun j hj ↦ not_not.mp (Nat.find_min hex hj),
              endPt, iterate_stepMap_eq_of_notMem (Nat.find_spec hex) hm]
          have hrem : (σ.val ^ (N' - m)) (τ u).val = v.val := by
            rw [← hstep_m, ← Perm.mul_apply, ← pow_add, show N' - m + (m + 1) = N' + 1 by omega]
            exact huv
          have hstep1 : τ.SameCycle u (τ u) :=
            Equiv.Perm.sameCycle_apply_right.mpr (SameCycle.refl _ _)
          exact hstep1.trans (ih (N' - m) (by omega) (τ u) v hrem)
    exact hind r a₁ a₂ hn
  let eQ : Quotient (SameCycle.setoid (closedPerm s ψ)) ⊕ Quotient (SameCycle.setoid τ) ≃
      Quotient (SameCycle.setoid σ.val) :=
    Equiv.ofBijective (Sum.elim
      (Quotient.lift (fun x ↦ Quotient.mk _ x.val)
        fun _ _ h ↦ Quotient.sound ((hclosed_iff _ _).mp h))
      (Quotient.lift (fun a ↦ Quotient.mk _ a.val)
        fun _ _ h ↦ Quotient.sound ((hopen_iff _ _).mp h)))
      ⟨by
        rintro (q₁ | q₁) (q₂ | q₂) hq <;>
          (induction q₁ using Quotient.ind; induction q₂ using Quotient.ind)
        · exact congrArg Sum.inl (Quotient.sound ((hclosed_iff _ _).mpr (Quotient.exact hq)))
        · exact False.elim (hclosed_disj _ _ (Quotient.exact hq))
        · exact False.elim (hclosed_disj _ _ (Quotient.exact hq).symm)
        · exact congrArg Sum.inr (Quotient.sound ((hopen_iff _ _).mpr (Quotient.exact hq))),
      fun q ↦ by
        induction q using Quotient.ind with
        | _ z =>
          by_cases hz : closedCyclePred s ψ z
          · exact ⟨Sum.inl (Quotient.mk _ ⟨z, hz⟩), rfl⟩
          · obtain ⟨ha, hsc⟩ := hexit_cycle z hz
            exact ⟨Sum.inr (Quotient.mk _ ⟨endPt s ψ z, ha⟩), Quotient.sound hsc.symm⟩⟩
  rw [TauCeti.orbitCount_def, closedCycleCount, TauCeti.orbitCount_def, TauCeti.orbitCount_def,
    ← Nat.card_sum, Nat.card_congr eQ]

/-- **Rising-factorial identity for partial injections**: summing `x ^ closedCycleCount s ψ`
over all injections `ψ : ↥s ↪ α` yields `(ascPochhammer R s.card).eval (x + (|α| - |s|))`. -/
theorem sum_pow_closedCycleCount_eq_ascPochhammer {R : Type*} [CommRing R]
    (x : R) (s : Finset α) :
    ∑ ψ : ↥s ↪ α, x ^ closedCycleCount s ψ =
      (ascPochhammer R s.card).eval (x + ((Fintype.card α - s.card : ℕ) : R)) := by
  classical
  have hpoly : ∑ ψ : ↥s ↪ α, (Polynomial.X : ℤ[X]) ^ closedCycleCount s ψ =
      (ascPochhammer ℤ s.card).comp (Polynomial.X + ((Fintype.card α - s.card : ℕ) : ℤ[X])) := by
    let ePerm : Perm α ≃ Σ ψ : (↥s ↪ α), {σ : Perm α // ∀ x : ↥s, σ x.val = ψ x} :=
      { toFun := fun σ ↦
          ⟨⟨fun x ↦ σ x.val, fun _ _ h ↦ Subtype.ext (σ.injective h)⟩, ⟨σ, fun _ ↦ rfl⟩⟩
        invFun := fun p ↦ p.2.val
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨ψ, ⟨σ, hσ⟩⟩ ↦ by
          have hψ : (⟨fun x ↦ σ x.val, fun _ _ h ↦ Subtype.ext (σ.injective h)⟩ : ↥s ↪ α) = ψ :=
            Function.Embedding.ext fun y ↦ hσ y
          refine Sigma.ext hψ ((Subtype.heq_iff_coe_eq ?_).mpr rfl)
          intro τ; simp [Function.Embedding.ext_iff.mp hψ] }
    have hsum : ascPochhammer ℤ (Fintype.card α) =
        (∑ ψ : ↥s ↪ α, (Polynomial.X : ℤ[X]) ^ closedCycleCount s ψ) *
          ascPochhammer ℤ (Fintype.card α - s.card) := by
      rw [← sum_X_pow_orbitCount ℤ, ← (ePerm.trans (Equiv.sigmaCongrRight fun ψ ↦
          permExtendInjEquiv s ψ)).symm.sum_comp, Fintype.sum_sigma]
      have hfib : ∀ ψ : ↥s ↪ α,
          (∑ τ : Perm {x : α // x ∉ s}, (Polynomial.X : ℤ[X]) ^ TauCeti.orbitCount
            (((ePerm.trans (Equiv.sigmaCongrRight fun ψ ↦
              permExtendInjEquiv s ψ)).symm ⟨ψ, τ⟩))) =
          (Polynomial.X : ℤ[X]) ^ closedCycleCount s ψ *
            ascPochhammer ℤ (Fintype.card α - s.card) := fun ψ ↦ by
        have hcard : Fintype.card {x : α // x ∉ s} = Fintype.card α - s.card := by
          rw [Fintype.card_subtype_compl, Fintype.card_coe]
        rw [← hcard, ← sum_X_pow_orbitCount ℤ, Finset.mul_sum]
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        let σ := (permExtendInjEquiv s ψ).symm τ
        have hτ : permExtendInjEquiv s ψ σ = τ := (permExtendInjEquiv s ψ).apply_symm_apply τ
        have horb := orbitCount_permExtendInjEquiv s ψ σ
        rw [hτ] at horb
        change (Polynomial.X : ℤ[X]) ^ TauCeti.orbitCount σ.val = _
        rw [horb, pow_add]
      simp_rw [hfib, ← Finset.sum_mul]
    have hmul := ascPochhammer_mul ℤ (Fintype.card α - s.card) s.card
    rw [Nat.sub_add_cancel s.card_le_univ] at hmul
    have hcast : ((Fintype.card α - s.card : ℕ) : ℤ[X]) =
        ((Fintype.card α - s.card : ℕ) : ℤ[X]) := rfl
    rw [← hmul, mul_comm (ascPochhammer ℤ (Fintype.card α - s.card))] at hsum
    exact mul_right_cancel₀ (monic_ascPochhammer ℤ (Fintype.card α - s.card)).ne_zero hsum.symm
  have haev := congrArg (Polynomial.aeval x) hpoly
  rw [map_sum] at haev
  simp only [map_pow, Polynomial.aeval_X] at haev
  rw [haev, Polynomial.aeval_comp, map_add, Polynomial.aeval_X, map_natCast,
    Polynomial.aeval_def, ← ascPochhammer_map (Int.castRingHom R) s.card, Polynomial.eval_map]
  rfl

end FintypeCarrier

section SigmaAdditivity

private theorem orbitCount_sigmaCongr {ι : Type*} [Fintype ι] {β : ι → Type*}
    [∀ i, Finite (β i)] (π : Perm (Σ i, β i)) (πi : ∀ i, Perm (β i))
    (hπ : ∀ i b, π ⟨i, b⟩ = ⟨i, πi i b⟩) :
    TauCeti.orbitCount π = ∑ i : ι, TauCeti.orbitCount (πi i) := by
  have hzpow : ∀ (z : ℤ) (i : ι) (b : β i), (π ^ z) ⟨i, b⟩ = ⟨i, (πi i ^ z) b⟩ := fun z i b ↦
    (Function.Semiconj.perm_zpow_right (show Function.Semiconj (Sigma.mk i) (πi i) π from
      fun b' ↦ (hπ i b').symm) z b).symm
  let e : (Σ i : ι, Quotient (SameCycle.setoid (πi i))) ≃ Quotient (SameCycle.setoid π) :=
    Equiv.ofBijective (fun p ↦ Quotient.lift (fun b ↦ Quotient.mk _ ⟨p.1, b⟩)
      (fun b₁ b₂ (h : (πi p.1).SameCycle b₁ b₂) ↦ by
        obtain ⟨z, hz⟩ := h; exact Quotient.sound ⟨z, by rw [hzpow, hz]⟩) p.2)
      ⟨by
        rintro ⟨i, q₁⟩ ⟨j, q₂⟩ hq
        induction q₁ using Quotient.ind; induction q₂ using Quotient.ind
        obtain ⟨z, hz⟩ := Quotient.exact hq; rw [hzpow] at hz
        obtain rfl : i = j := congrArg Sigma.fst hz
        exact Sigma.ext rfl (heq_of_eq (Quotient.sound
          (show (πi i).SameCycle _ _ from ⟨z, eq_of_heq (Sigma.ext_iff.mp hz).2⟩))),
      fun q ↦ by
        induction q using Quotient.ind with | _ x => exact ⟨⟨x.1, Quotient.mk _ x.2⟩, rfl⟩⟩
  simp_rw [TauCeti.orbitCount_def]
  rw [← Nat.card_congr e, Nat.card_sigma]

/-- Fiberwise additivity of `closedCycleCount` for fiber-preserving partial injections on
`Σ i : ι, Fin (k i)`. -/
theorem closedCycleCount_sigma {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ι → ℕ}
    (f : (i : ι) → Finset (Fin (k i))) (ψ : (i : ι) → (↥(f i) ↪ Fin (k i))) :
    let s := Finset.univ.sigma f
    let Φ : ↥s ↪ (Σ i, Fin (k i)) :=
      ⟨fun v ↦ ⟨v.val.1, ψ v.val.1 ⟨v.val.2, (mem_sigma.mp v.property).2⟩⟩, by
        rintro ⟨⟨i, a⟩, ha⟩ ⟨⟨j, b⟩, hb⟩ h; dsimp at h
        obtain rfl : i = j := congrArg Sigma.fst h
        have hb' := congrArg (Subtype.val : ↥(f i) → Fin (k i))
          ((ψ i).injective (eq_of_heq (Sigma.ext_iff.mp h).2))
        exact Subtype.ext (Sigma.ext rfl (heq_of_eq hb'))⟩
    closedCycleCount s Φ = ∑ i : ι, closedCycleCount (f i) (ψ i) := by
  intro s Φ
  have hstep : ∀ (n : ℕ) (i : ι) (b : Fin (k i)),
      (stepMap s Φ)^[n] ⟨i, b⟩ = ⟨i, (stepMap (f i) (ψ i))^[n] b⟩ := by
    intro n i b; induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      by_cases hb : (stepMap (f i) (ψ i))^[n] b ∈ f i
      · rw [stepMap_of_mem (mem_sigma.mpr ⟨mem_univ i, hb⟩), stepMap_of_mem hb]; rfl
      · rw [stepMap_of_notMem (by simp [s, mem_sigma, hb]), stepMap_of_notMem hb]
  have hpred : ∀ (i : ι) (b : Fin (k i)),
      closedCyclePred s Φ ⟨i, b⟩ ↔ closedCyclePred (f i) (ψ i) b := fun i b ↦ by
    simp only [closedCyclePred_iff_forall, hstep]; simp [s]
  let eC : (Σ i : ι, {b : Fin (k i) // closedCyclePred (f i) (ψ i) b}) ≃
      {v : Σ i, Fin (k i) // closedCyclePred s Φ v} :=
    { toFun := fun ⟨i, ⟨b, hb⟩⟩ ↦ ⟨⟨i, b⟩, (hpred i b).mpr hb⟩
      invFun := fun ⟨⟨i, b⟩, hv⟩ ↦ ⟨i, ⟨b, (hpred i b).mp hv⟩⟩
      left_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  rw [closedCycleCount, ← Equiv.orbitCount_permCongr eC.symm]
  refine orbitCount_sigmaCongr (eC.symm.permCongr (closedPerm s Φ))
    (fun i ↦ closedPerm (f i) (ψ i)) fun i b ↦ ?_
  have hmem1 : (⟨i, b.val⟩ : Σ i, Fin (k i)) ∈ s :=
    mem_sigma.mpr ⟨mem_univ i, closedCyclePred_mem b.property⟩
  have hst : (closedPerm s Φ (eC ⟨i, b⟩)).val = (eC ⟨i, closedPerm (f i) (ψ i) b⟩).val := by
    change stepMap s Φ ⟨i, b.val⟩ = ⟨i, stepMap (f i) (ψ i) b.val⟩
    rw [stepMap_of_mem hmem1, stepMap_of_mem (closedCyclePred_mem b.property)]; rfl
  exact (congrArg eC.symm (Subtype.ext hst)).trans (eC.symm_apply_apply _)

end SigmaAdditivity

end PartialInjectionSplitting

end Equiv.Perm
