/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Data.Finsupp.WellFounded

/-!
# Positive-Prefix Truncation and Orders on Multivariate Formal Power Series

This module develops positive-prefix truncation `[P]_+` on integer-coefficient multivariate formal
power series `MvPowerSeries ι ℤ`, together with the termwise partial order `≤_term`, the
minimal-discrepancy relation `⪯_min`, and the univariate lexicographic order `≤_lex` on
`PowerSeries ℤ`.

## Main declarations

* `MvPowerSeries.posPrefixSupport`, `MvPowerSeries.posPrefix`,
  `MvPowerSeries.coeff_posPrefix_of_mem`, `MvPowerSeries.coeff_posPrefix_of_notMem`: positive-prefix
  support and truncation `[P]_+` on `MvPowerSeries ι ℤ`.
* `MvPowerSeries.posPrefix_eq_self_iff`, `MvPowerSeries.posPrefix_one_sub_monomial_mul_posPrefix`,
  `MvPowerSeries.posPrefix_foldl_one_sub_monomial`: characterization of fixed points and iterated
  positive-prefix absorption `[(1 - X^δ) [Q]_+]_+ = [(1 - X^δ) Q]_+`.
* `MvPowerSeries.TermwiseLE`, `MvPowerSeries.MinDiscrepancyLE`, `PowerSeries.LexLE`: termwise
  partial order, minimal-discrepancy relation, and univariate lexicographic order.
* `MvPowerSeries.eq_of_minDiscrepancyLE_of_termwiseLE`,
  `MvPowerSeries.minDiscrepancyLE_posPrefix_one_sub_monomial_mul`,
  `PowerSeries.minDiscrepancyLE_iff_lexLE`: minimal-discrepancy squeeze theorem, inductive step for
  multiplication by `1 - X^δ`, and equivalence with `PowerSeries.LexLE` in the univariate case.
* `MvPowerSeries.posPrefix_witness_one`, `MvPowerSeries.posPrefix_absorption_witness`: concrete
  univariate witnesses.

## References

* Ralf Fröberg, *Hilbert series of generic ideals in products of projective spaces*,
  arXiv:2102.11516 (2021) (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. Positive-prefix truncation and absorption on `MvPowerSeries ι ℤ` -/

namespace MvPowerSeries

variable {ι : Type*}

/-- The downward-closed positive-prefix support `{α | ∀ β ≤ α, 0 < coeff β P}` of an
integer-coefficient multivariate formal power series `P : MvPowerSeries ι ℤ`. -/
def posPrefixSupport (P : MvPowerSeries ι ℤ) : Set (ι →₀ ℕ) :=
  {α : ι →₀ ℕ | ∀ β : ι →₀ ℕ, β ≤ α → 0 < coeff β P}

/-- Unfolding identity for `MvPowerSeries.posPrefixSupport`. -/
theorem posPrefixSupport_def (P : MvPowerSeries ι ℤ) :
    posPrefixSupport P = {α : ι →₀ ℕ | ∀ β : ι →₀ ℕ, β ≤ α → 0 < coeff β P} := (rfl)

@[simp]
theorem mem_posPrefixSupport_iff (P : MvPowerSeries ι ℤ) (α : ι →₀ ℕ) :
    α ∈ posPrefixSupport P ↔ ∀ β : ι →₀ ℕ, β ≤ α → 0 < coeff β P := (Iff.rfl)

/-- Positive-prefix truncation `[P]_+` of `P : MvPowerSeries ι ℤ`: retains `coeff α P` when
`coeff β P > 0` for all `β ≤ α` in the coordinatewise order, and sets all other coefficients
to `0`. -/
noncomputable def posPrefix (P : MvPowerSeries ι ℤ) : MvPowerSeries ι ℤ :=
  fun α ↦ by
    classical
    exact if α ∈ posPrefixSupport P then coeff α P else 0

/-- Unfolding identity for `MvPowerSeries.posPrefix`. -/
theorem posPrefix_def (P : MvPowerSeries ι ℤ) :
    posPrefix P = fun α ↦ by
      classical
      exact if α ∈ posPrefixSupport P then coeff α P else 0 := (rfl)

/-- Coefficient of `[P]_+` inside the positive-prefix support. -/
theorem coeff_posPrefix_of_mem {P : MvPowerSeries ι ℤ} {α : ι →₀ ℕ}
    (h : α ∈ posPrefixSupport P) : coeff α (posPrefix P) = coeff α P := by
  classical
  change (if α ∈ posPrefixSupport P then coeff α P else 0) = coeff α P
  simp only [h, ↓reduceIte]

/-- Coefficient of `[P]_+` outside the positive-prefix support. -/
theorem coeff_posPrefix_of_notMem {P : MvPowerSeries ι ℤ} {α : ι →₀ ℕ}
    (h : α ∉ posPrefixSupport P) : coeff α (posPrefix P) = 0 := by
  classical
  change (if α ∈ posPrefixSupport P then coeff α P else 0) = 0
  simp only [h, ↓reduceIte]

/-- Every coefficient of `[P]_+` is nonnegative. -/
theorem coeff_posPrefix_nonneg (P : MvPowerSeries ι ℤ) (α : ι →₀ ℕ) :
    0 ≤ coeff α (posPrefix P) := by
  classical
  by_cases h : α ∈ posPrefixSupport P
  · rw [coeff_posPrefix_of_mem h]
    exact le_of_lt (h α le_rfl)
  · rw [coeff_posPrefix_of_notMem h]

/-- If `coeff α [P]_+ > 0`, then every `β ≤ α` satisfies `coeff β P > 0` and
`coeff β [P]_+ = coeff β P`. -/
theorem coeff_pos_of_posPrefix_pos {P : MvPowerSeries ι ℤ} {α β : ι →₀ ℕ}
    (hα : 0 < coeff α (posPrefix P)) (hβα : β ≤ α) :
    0 < coeff β P ∧ coeff β (posPrefix P) = coeff β P := by
  by_cases h : α ∈ posPrefixSupport P
  · have hβ : β ∈ posPrefixSupport P := fun γ hγ ↦ h γ (hγ.trans hβα)
    exact ⟨h β hβα, coeff_posPrefix_of_mem hβ⟩
  · rw [coeff_posPrefix_of_notMem h] at hα
    exact (lt_irrefl 0 hα).elim

/-- Upward vanishing of `[P]_+`: if `coeff β [P]_+ = 0` and `β ≤ α`, then `coeff α [P]_+ = 0`. -/
theorem coeff_posPrefix_eq_zero_of_le {P : MvPowerSeries ι ℤ} {α β : ι →₀ ℕ}
    (hβ : coeff β (posPrefix P) = 0) (hβα : β ≤ α) :
    coeff α (posPrefix P) = 0 := by
  by_contra hne
  have hpos : 0 < coeff α (posPrefix P) :=
    lt_of_le_of_ne (coeff_posPrefix_nonneg P α) (Ne.symm hne)
  have ⟨h1, h2⟩ := coeff_pos_of_posPrefix_pos hpos hβα
  omega

/-- `[P]_+ = P` if and only if `P` has nonnegative coefficients and satisfies upward vanishing. -/
theorem posPrefix_eq_self_iff (P : MvPowerSeries ι ℤ) :
    posPrefix P = P ↔
      (∀ α, 0 ≤ coeff α P) ∧ (∀ α β, β ≤ α → coeff β P = 0 → coeff α P = 0) := by
  constructor
  · intro h
    refine ⟨fun α ↦ ?_, fun α β hβα hβ ↦ ?_⟩
    · rw [← h]; exact coeff_posPrefix_nonneg P α
    · rw [← h] at hβ ⊢; exact coeff_posPrefix_eq_zero_of_le hβ hβα
  · rintro ⟨hnn, hup⟩
    ext α
    by_cases h : α ∈ posPrefixSupport P
    · exact coeff_posPrefix_of_mem h
    · rw [coeff_posPrefix_of_notMem h]
      rw [mem_posPrefixSupport_iff] at h
      push Not at h
      obtain ⟨β, hβα, hβ⟩ := h
      have hβ0 : coeff β P = 0 := le_antisymm hβ (hnn β)
      exact (hup α β hβα hβ0).symm

/-- Positive-prefix truncation is idempotent: `[[P]_+]_+ = [P]_+`. -/
@[simp]
theorem posPrefix_posPrefix (P : MvPowerSeries ι ℤ) :
    posPrefix (posPrefix P) = posPrefix P :=
  (posPrefix_eq_self_iff (posPrefix P)).2
    ⟨coeff_posPrefix_nonneg P, fun _ _ hβα hβ ↦ coeff_posPrefix_eq_zero_of_le hβ hβα⟩

/-- Positive-prefix truncation of `0` is `0`. -/
@[simp]
theorem posPrefix_zero : posPrefix (0 : MvPowerSeries ι ℤ) = 0 := by
  ext α
  have hnot : α ∉ posPrefixSupport (0 : MvPowerSeries ι ℤ) := by
    intro h
    have hlt := h α le_rfl
    rw [map_zero] at hlt
    exact lt_irrefl 0 hlt
  rw [coeff_posPrefix_of_notMem hnot, map_zero]

private theorem monomial_zero_one_eq_one :
    (monomial (0 : ι →₀ ℕ) (1 : ℤ) : MvPowerSeries ι ℤ) = 1 := by
  ext α
  classical
  rw [coeff_monomial, coeff_one]

private theorem tsub_lt_self_of_le_of_ne_zero {β δ : ι →₀ ℕ} (hδ : δ ≠ 0) (hδβ : δ ≤ β) :
    β - δ < β := by
  refine lt_of_le_of_ne tsub_le_self fun heq ↦ hδ ?_
  have h1 : β - δ + δ = β := tsub_add_cancel_of_le hδβ
  rw [heq] at h1
  exact add_left_cancel (h1.trans (add_zero β).symm)

private theorem coeff_one_sub_monomial_mul (δ α : ι →₀ ℕ) (P : MvPowerSeries ι ℤ) :
    coeff α ((1 - monomial δ (1 : ℤ)) * P) =
      if δ ≤ α then coeff α P - coeff (α - δ) P else coeff α P := by
  classical
  rw [sub_mul, one_mul, map_sub, coeff_monomial_mul]
  split_ifs with h
  · simp [one_mul]
  · simp

private theorem coeff_pos_of_posPrefixSupport_one_sub_monomial_mul {δ : ι →₀ ℕ} (hδ : δ ≠ 0)
    {R : MvPowerSeries ι ℤ} {α : ι →₀ ℕ}
    (hα : α ∈ posPrefixSupport ((1 - monomial δ (1 : ℤ)) * R)) :
    ∀ β : ι →₀ ℕ, β ≤ α → 0 < coeff β R := by
  intro β
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    intro hβα
    have hstep := hα β hβα
    rw [coeff_one_sub_monomial_mul] at hstep
    split_ifs at hstep with hδβ
    · have hprev : 0 < coeff (β - δ) R :=
        ih (β - δ) (tsub_lt_self_of_le_of_ne_zero hδ hδβ) (tsub_le_self.trans hβα)
      omega
    · exact hstep

/-- **Positive-prefix absorption**: for any multidegree `δ` and any formal power series `Q`,
`[(1 - X^δ) [Q]_+]_+ = [(1 - X^δ) Q]_+`. -/
theorem posPrefix_one_sub_monomial_mul_posPrefix (δ : ι →₀ ℕ) (Q : MvPowerSeries ι ℤ) :
    posPrefix ((1 - monomial δ (1 : ℤ)) * posPrefix Q) =
      posPrefix ((1 - monomial δ (1 : ℤ)) * Q) := by
  by_cases hδ : δ = 0
  · subst hδ
    rw [monomial_zero_one_eq_one, sub_self, zero_mul, zero_mul]
  · ext α
    have hsupp :
        α ∈ posPrefixSupport ((1 - monomial δ (1 : ℤ)) * posPrefix Q) ↔
        α ∈ posPrefixSupport ((1 - monomial δ (1 : ℤ)) * Q) := by
      constructor
      · intro hα
        have hpos := coeff_pos_of_posPrefixSupport_one_sub_monomial_mul hδ hα
        intro β hβα
        have hstep := hα β hβα
        have hβeq : coeff β (posPrefix Q) = coeff β Q :=
          (coeff_pos_of_posPrefix_pos (hpos β hβα) le_rfl).2
        rw [coeff_one_sub_monomial_mul] at hstep ⊢
        split_ifs at hstep ⊢ with hδβ
        · have hsubeq : coeff (β - δ) (posPrefix Q) = coeff (β - δ) Q :=
            (coeff_pos_of_posPrefix_pos (hpos (β - δ) (tsub_le_self.trans hβα)) le_rfl).2
          linarith
        · linarith
      · intro hα
        have hpos := coeff_pos_of_posPrefixSupport_one_sub_monomial_mul hδ hα
        intro β hβα
        have hstep := hα β hβα
        have hβeq : coeff β (posPrefix Q) = coeff β Q :=
          coeff_posPrefix_of_mem fun γ hγ ↦ hpos γ (hγ.trans hβα)
        rw [coeff_one_sub_monomial_mul] at hstep ⊢
        split_ifs at hstep ⊢ with hδβ
        · have hsubeq : coeff (β - δ) (posPrefix Q) = coeff (β - δ) Q :=
            coeff_posPrefix_of_mem fun γ hγ ↦ hpos γ (hγ.trans (tsub_le_self.trans hβα))
          linarith
        · linarith
    by_cases hα : α ∈ posPrefixSupport ((1 - monomial δ (1 : ℤ)) * Q)
    · rw [coeff_posPrefix_of_mem (hsupp.2 hα), coeff_posPrefix_of_mem hα]
      have hpos := coeff_pos_of_posPrefixSupport_one_sub_monomial_mul hδ hα
      rw [coeff_one_sub_monomial_mul, coeff_one_sub_monomial_mul]
      have hαeq : coeff α (posPrefix Q) = coeff α Q :=
        coeff_posPrefix_of_mem fun γ hγ ↦ hpos γ hγ
      split_ifs with hδα
      · have hsubeq : coeff (α - δ) (posPrefix Q) = coeff (α - δ) Q :=
          coeff_posPrefix_of_mem fun γ hγ ↦ hpos γ (hγ.trans tsub_le_self)
        rw [hαeq, hsubeq]
      · exact hαeq
    · have hα' : α ∉ posPrefixSupport ((1 - monomial δ (1 : ℤ)) * posPrefix Q) :=
        fun h ↦ hα (hsupp.1 h)
      rw [coeff_posPrefix_of_notMem hα', coeff_posPrefix_of_notMem hα]

/-- Iterated positive-prefix absorption along a list of multidegrees. -/
theorem posPrefix_foldl_one_sub_monomial (Q : MvPowerSeries ι ℤ) (ds : List (ι →₀ ℕ)) :
    ds.foldl (fun acc δ ↦ posPrefix ((1 - monomial δ (1 : ℤ)) * acc)) (posPrefix Q) =
      posPrefix (Q * (ds.map fun δ ↦ (1 - monomial δ (1 : ℤ) : MvPowerSeries ι ℤ)).prod) := by
  induction ds using List.reverseRecOn with
  | nil => simp
  | append_singleton ds δ ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
      posPrefix_one_sub_monomial_mul_posPrefix, List.map_append, List.map_singleton,
      List.prod_append, List.prod_singleton]
    congr 1
    ring

/-! ### 2. Termwise and minimal-discrepancy orders on `MvPowerSeries ι ℤ` -/

/-- The termwise partial order on `MvPowerSeries ι ℤ`: `P ≤_term Q` iff `coeff α P ≤ coeff α Q`
for every multidegree `α`. -/
def TermwiseLE (P Q : MvPowerSeries ι ℤ) : Prop :=
  ∀ α : ι →₀ ℕ, coeff α P ≤ coeff α Q

/-- Unfolding identity for `MvPowerSeries.TermwiseLE`. -/
theorem termwiseLE_def (P Q : MvPowerSeries ι ℤ) :
    TermwiseLE P Q ↔ ∀ α : ι →₀ ℕ, coeff α P ≤ coeff α Q := (Iff.rfl)

@[simp]
theorem termwiseLE_iff (P Q : MvPowerSeries ι ℤ) :
    TermwiseLE P Q ↔ ∀ α : ι →₀ ℕ, coeff α P ≤ coeff α Q := (Iff.rfl)

/-- Reflexivity of `MvPowerSeries.TermwiseLE`. -/
theorem TermwiseLE.refl (P : MvPowerSeries ι ℤ) : TermwiseLE P P := fun _ ↦ le_rfl

/-- Transitivity of `MvPowerSeries.TermwiseLE`. -/
theorem TermwiseLE.trans {P Q R : MvPowerSeries ι ℤ}
    (h₁ : TermwiseLE P Q) (h₂ : TermwiseLE Q R) :
    TermwiseLE P R := fun α ↦ (h₁ α).trans (h₂ α)

/-- Antisymmetry of `MvPowerSeries.TermwiseLE`. -/
theorem TermwiseLE.antisymm {P Q : MvPowerSeries ι ℤ}
    (h₁ : TermwiseLE P Q) (h₂ : TermwiseLE Q P) :
    P = Q := ext fun α ↦ le_antisymm (h₁ α) (h₂ α)

/-- The minimal-discrepancy relation `P ⪯_min Q` on `MvPowerSeries ι ℤ`: at every multidegree `α`
below which `P` and `Q` agree, one has `coeff α P ≤ coeff α Q`. Equivalently, at every minimal
multidegree where `P` and `Q` differ, `coeff α P < coeff α Q`. -/
def MinDiscrepancyLE (P Q : MvPowerSeries ι ℤ) : Prop :=
  ∀ α : ι →₀ ℕ, (∀ β : ι →₀ ℕ, β < α → coeff β P = coeff β Q) → coeff α P ≤ coeff α Q

/-- Unfolding identity for `MvPowerSeries.MinDiscrepancyLE`. -/
theorem minDiscrepancyLE_def (P Q : MvPowerSeries ι ℤ) :
    MinDiscrepancyLE P Q ↔
      ∀ α : ι →₀ ℕ, (∀ β : ι →₀ ℕ, β < α → coeff β P = coeff β Q) → coeff α P ≤ coeff α Q :=
  (Iff.rfl)

@[simp]
theorem minDiscrepancyLE_iff (P Q : MvPowerSeries ι ℤ) :
    MinDiscrepancyLE P Q ↔
      ∀ α : ι →₀ ℕ, (∀ β : ι →₀ ℕ, β < α → coeff β P = coeff β Q) → coeff α P ≤ coeff α Q :=
  (Iff.rfl)

/-- Termwise inequality implies minimal-discrepancy inequality. -/
theorem TermwiseLE.minDiscrepancyLE {P Q : MvPowerSeries ι ℤ} (h : TermwiseLE P Q) :
    MinDiscrepancyLE P Q := fun α _ ↦ h α

/-- **Squeeze theorem**: if `P ⪯_min Q` and `Q ≤_term P`, then `P = Q`. -/
theorem eq_of_minDiscrepancyLE_of_termwiseLE {P Q : MvPowerSeries ι ℤ}
    (hmin : MinDiscrepancyLE P Q) (hterm : TermwiseLE Q P) : P = Q := by
  ext α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    exact le_antisymm (hmin α fun β hβ ↦ ih β hβ) (hterm α)

/-- Key induction step for the minimal-discrepancy relation: if `P ⪯_min H`, `H'` has nonnegative
coefficients, and `coeff α ((1 - X^δ) H) ≤ coeff α H'` for all `α`, then
`[(1 - X^δ) P]_+ ⪯_min H'`. -/
theorem minDiscrepancyLE_posPrefix_one_sub_monomial_mul {P H H' : MvPowerSeries ι ℤ}
    (δ : ι →₀ ℕ) (hPH : MinDiscrepancyLE P H) (hH'nn : ∀ α, 0 ≤ coeff α H')
    (hstep : ∀ α, coeff α ((1 - monomial δ (1 : ℤ)) * H) ≤ coeff α H') :
    MinDiscrepancyLE (posPrefix ((1 - monomial δ (1 : ℤ)) * P)) H' := by
  intro α hagree
  by_cases hδ : δ = 0
  · subst hδ
    rw [monomial_zero_one_eq_one, sub_self, zero_mul, posPrefix_zero, map_zero]
    exact hH'nn α
  · by_cases hpos : 0 < coeff α (posPrefix ((1 - monomial δ (1 : ℤ)) * P))
    · have hPeq_below : ∀ γ : ι →₀ ℕ, γ < α → coeff γ P = coeff γ H := by
        by_contra hne
        push Not at hne
        let S : Set (ι →₀ ℕ) := {γ | γ < α ∧ coeff γ P ≠ coeff γ H}
        have hSne : S.Nonempty := hne
        let β := wellFounded_lt.min S hSne
        have hβmem : β ∈ S := wellFounded_lt.min_mem S hSne
        have hβlt : β < α := hβmem.1
        have hβne : coeff β P ≠ coeff β H := hβmem.2
        have hbelow_β : ∀ η : ι →₀ ℕ, η < β → coeff η P = coeff η H := by
          intro η hη
          by_contra hηne
          exact wellFounded_lt.not_lt_min S ⟨hη.trans hβlt, hηne⟩ hη
        have hβstrict : coeff β P < coeff β H :=
          lt_of_le_of_ne (hPH β hbelow_β) hβne
        have hβstep :
            coeff β ((1 - monomial δ (1 : ℤ)) * P) < coeff β ((1 - monomial δ (1 : ℤ)) * H) := by
          rw [coeff_one_sub_monomial_mul, coeff_one_sub_monomial_mul]
          split_ifs with hδβ
          · rw [hbelow_β (β - δ) (tsub_lt_self_of_le_of_ne_zero hδ hδβ)]
            linarith
          · exact hβstrict
        have hβpos := coeff_pos_of_posPrefix_pos hpos (le_of_lt hβlt)
        have hβag : coeff β (posPrefix ((1 - monomial δ (1 : ℤ)) * P)) = coeff β H' :=
          hagree β hβlt
        have hβle := hstep β
        linarith
      have hαle : coeff α P ≤ coeff α H := hPH α hPeq_below
      have hαstep :
          coeff α ((1 - monomial δ (1 : ℤ)) * P) ≤ coeff α ((1 - monomial δ (1 : ℤ)) * H) := by
        rw [coeff_one_sub_monomial_mul, coeff_one_sub_monomial_mul]
        split_ifs with hδα
        · rw [hPeq_below (α - δ) (tsub_lt_self_of_le_of_ne_zero hδ hδα)]
          linarith
        · exact hαle
      have hαeq := (coeff_pos_of_posPrefix_pos hpos le_rfl).2
      exact le_trans (hαeq ▸ hαstep) (hstep α)
    · have h0 : coeff α (posPrefix ((1 - monomial δ (1 : ℤ)) * P)) = 0 :=
        le_antisymm (not_lt.1 hpos) (coeff_posPrefix_nonneg _ α)
      rw [h0]
      exact hH'nn α

/-! ### 3. Concrete univariate witnesses -/

/-- Witness: positive-prefix truncation of `1 + 2t - t^2 + 3t^3 + ...` is `1 + 2t`. -/
theorem posPrefix_witness_one :
    let P : PowerSeries ℤ := PowerSeries.mk fun n ↦
      if n = 0 then 1 else if n = 1 then 2 else if n = 2 then -1 else 3
    coeff (Finsupp.single () 0) (posPrefix P) = 1 ∧
    coeff (Finsupp.single () 1) (posPrefix P) = 2 ∧
    coeff (Finsupp.single () 2) (posPrefix P) = 0 ∧
    coeff (Finsupp.single () 3) (posPrefix P) = 0 := by
  intro P
  have hc (n : ℕ) : coeff (Finsupp.single () n) P =
      if n = 0 then 1 else if n = 1 then 2 else if n = 2 then -1 else 3 :=
    PowerSeries.coeff_mk n _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [coeff_posPrefix_of_mem, hc]; · rfl
    intro β hβ
    have h0 : β = Finsupp.single () 0 := by
      have : β = 0 := by simpa using hβ
      simp [this]
    rw [h0, hc]; decide
  · rw [coeff_posPrefix_of_mem, hc]; · rfl
    intro β hβ
    have hle : β () ≤ 1 := by simpa using hβ ()
    have hβeq : β = Finsupp.single () (β ()) := Finsupp.ext fun u ↦ by cases u; simp
    rw [hβeq, hc]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hle with h | h <;> rw [h] <;> decide
  · rw [coeff_posPrefix_of_notMem]
    intro h
    have h2 := h (Finsupp.single () 2) le_rfl
    rw [hc] at h2
    exact absurd h2 (by decide)
  · rw [coeff_posPrefix_of_notMem]
    intro h
    have hle : Finsupp.single () 2 ≤ Finsupp.single () 3 := fun u ↦ by cases u; simp
    have h2 := h (Finsupp.single () 2) hle
    rw [hc] at h2
    exact absurd h2 (by decide)

/-- Witness: positive-prefix absorption holds nontrivially on `P = 1 + 2t - t^2 + 3t^3 + ...`
with `δ = 1`. -/
theorem posPrefix_absorption_witness :
    let P : PowerSeries ℤ := PowerSeries.mk fun n ↦
      if n = 0 then 1 else if n = 1 then 2 else if n = 2 then -1 else 3
    posPrefix ((1 - monomial (Finsupp.single () 1) (1 : ℤ)) * posPrefix P) =
      posPrefix ((1 - monomial (Finsupp.single () 1) (1 : ℤ)) * P) :=
  posPrefix_one_sub_monomial_mul_posPrefix _ _

end MvPowerSeries

/-! ### 4. Univariate lexicographic order on `PowerSeries ℤ` -/

namespace PowerSeries

/-- The lexicographic order on univariate formal power series `PowerSeries ℤ`: `P ≤_lex Q` iff
`P = Q` or `coeff n P < coeff n Q` at the least index `n` where they differ. -/
def LexLE (P Q : PowerSeries ℤ) : Prop :=
  P = Q ∨ ∃ n : ℕ, (∀ j < n, coeff j P = coeff j Q) ∧ coeff n P < coeff n Q

/-- Unfolding identity for `PowerSeries.LexLE`. -/
theorem lexLE_def (P Q : PowerSeries ℤ) :
    LexLE P Q ↔ P = Q ∨ ∃ n : ℕ, (∀ j < n, coeff j P = coeff j Q) ∧ coeff n P < coeff n Q :=
  (Iff.rfl)

@[simp]
theorem lexLE_iff (P Q : PowerSeries ℤ) :
    LexLE P Q ↔ P = Q ∨ ∃ n : ℕ, (∀ j < n, coeff j P = coeff j Q) ∧ coeff n P < coeff n Q :=
  (Iff.rfl)

/-- On univariate formal power series `PowerSeries ℤ = MvPowerSeries Unit ℤ`, the
minimal-discrepancy relation coincides with the lexicographic order `PowerSeries.LexLE`. -/
theorem minDiscrepancyLE_iff_lexLE (P Q : PowerSeries ℤ) :
    MvPowerSeries.MinDiscrepancyLE P Q ↔ LexLE P Q := by
  have huniv (α : Unit →₀ ℕ) : α = Finsupp.single () (α ()) :=
    Finsupp.ext fun u ↦ by cases u; simp
  have hlt (a b : ℕ) : Finsupp.single () a < Finsupp.single () b ↔ a < b := by
    rw [lt_iff_le_and_ne]
    constructor
    · rintro ⟨hle, hne⟩
      refine lt_of_le_of_ne ?_ fun h ↦ hne (by rw [h])
      simpa using hle ()
    · intro h
      refine ⟨fun u ↦ by cases u; simpa using le_of_lt h, fun heq ↦ ?_⟩
      have := congrArg (fun f : Unit →₀ ℕ ↦ f ()) heq
      simp at this
      omega
  have hcoeff (f : PowerSeries ℤ) (n : ℕ) :
      MvPowerSeries.coeff (Finsupp.single () n) f = PowerSeries.coeff n f := rfl
  constructor
  · intro h
    by_cases heq : P = Q
    · exact Or.inl heq
    · right
      have hex : ∃ n : ℕ, coeff n P ≠ coeff n Q := by
        by_contra hall
        push Not at hall
        exact heq (PowerSeries.ext hall)
      classical
      let n := Nat.find hex
      refine ⟨n, fun j hj ↦ not_ne_iff.1 (Nat.find_min hex hj), ?_⟩
      have hne : coeff n P ≠ coeff n Q := Nat.find_spec hex
      have hle : MvPowerSeries.coeff (Finsupp.single () n) P ≤
          MvPowerSeries.coeff (Finsupp.single () n) Q := by
        refine h (Finsupp.single () n) fun β hβ ↦ ?_
        rw [huniv β] at hβ ⊢
        rw [hlt] at hβ
        rw [hcoeff, hcoeff]
        exact not_ne_iff.1 (Nat.find_min hex hβ)
      rw [hcoeff, hcoeff] at hle
      exact lt_of_le_of_ne hle hne
  · rintro (rfl | ⟨n, hbelow, hlt_n⟩) α hα
    · exact le_rfl
    · rw [huniv α] at hα ⊢
      rw [hcoeff, hcoeff]
      rcases lt_trichotomy (α ()) n with h1 | h1 | h1
      · exact le_of_eq (hbelow (α ()) h1)
      · rw [h1]; exact le_of_lt hlt_n
      · exfalso
        have hlt' : Finsupp.single () n < Finsupp.single () (α ()) := (hlt n (α ())).2 h1
        have heqn := hα (Finsupp.single () n) hlt'
        rw [hcoeff, hcoeff] at heqn
        exact ne_of_lt hlt_n heqn

end PowerSeries
