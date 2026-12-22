module

public import PaperLib.InformationTheory.QuantumEntropy.Multipartite
public import Mathlib.Analysis.RCLike.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rains Shadow Operators and the Scott Even-Valence Bound for Perfect Quantum Tensors

This module formalizes the Rains shadow positivity inequality and Scott's upper bound on the
number of subsystems of an even-valence pure absolutely maximally entangled (AME) state / perfect
quantum tensor of uniform local dimension `d ≥ 2`: `n ≤ 2 * (d ^ 2 - 1)`.

Given a finite multipartite Hilbert space `⨂_{i ∈ ι} ℂ^{α_i}` modeled by matrices
`Matrix (∀ i, α i) (∀ i, α i) 𝕜` over `[RCLike 𝕜]`, the single-site conditional-expectation
operators `Matrix.siteTraceProj i` form a commuting family of Frobenius-orthogonal projections.
Expanding the composite shadow projection `∏_{i ∈ S} (1 - P_i) ∘ ∏_{j ∉ S} P_j` over subsets
`T ⊆ S` yields `0 ≤ Matrix.rainsShadow S ρ` for every matrix `ρ`. Specializing to a pure state
`ρ = |ψ⟩⟨ψ|` whose marginals of size `≤ n / 2` are maximally mixed at `|S| = n / 2 + 2` gives
`0 ≤ (d ^ 2 - 1) * (d ^ 2 - 1 - n / 2)`, proving `n ≤ 2 * (d ^ 2 - 1)`.

## Main declarations

* `Matrix.subsetMarginal`, `Matrix.rankOneDensity`: reduced density operator `Tr_{Sᶜ}(ρ)` on a
  subsystem `S : Finset ι` and rank-one pure state matrix `|ψ⟩⟨ψ|`.
* `Matrix.siteTraceProj`: single-site conditional expectation `P_i` tracing out site `i` and
  tensoring with `(card (α i))⁻¹ • 1`, proved idempotent, commuting, and Frobenius-self-adjoint.
* `Matrix.rainsShadow`, `Matrix.rainsShadow_nonneg`: alternating Rains shadow functional `W_S(ρ)`
  and unconditional nonnegativity `0 ≤ Matrix.rainsShadow S ρ`.
* `Matrix.IsPureAMEState`, `Matrix.scottBound_even`, `Matrix.scottBound_even_of_isPerfectTensor`:
  pure AME states / perfect tensors and Scott's even-valence bound `n ≤ 2 * (d ^ 2 - 1)`.
* `Matrix.exists_isPureAMEState_qubit_two`, `Matrix.exists_isPureAMEState_qutrit_four`: explicit
  Bell (`d = 2, n = 2`) and qutrit (`d = 3, n = 4`) non-vacuity and sharpness witnesses.

## References

* Refik Mansuroglu, Hanno Sahlmann, *No invariant perfect qubit codes*, arXiv:2210.02483 (2022)
  (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Finset

namespace Matrix

/-! ### 1. Pure states, subsystem marginals, and Schmidt purity -/

section PureState

variable {ι R : Type*} {α : ι → Type*}

/-- Pure-state density matrix `|ψ⟩⟨ψ|` associated with `ψ : (∀ i, α i) → R`. -/
def rankOneDensity [Mul R] [Star R] (ψ : (∀ i, α i) → R) :
    Matrix (∀ i, α i) (∀ i, α i) R :=
  vecMulVec ψ (star ψ)

/-- Definitional expansion of `Matrix.rankOneDensity`. -/
theorem rankOneDensity_def [Mul R] [Star R] (ψ : (∀ i, α i) → R) :
    rankOneDensity ψ = vecMulVec ψ (star ψ) := by rfl

@[simp, grind =]
theorem rankOneDensity_apply [Mul R] [Star R] (ψ : (∀ i, α i) → R) (σ τ : ∀ i, α i) :
    rankOneDensity ψ σ τ = ψ σ * star (ψ τ) := by rfl

/-- Total trace of `rankOneDensity ψ` equals `∑ σ, ψ σ * star (ψ σ)`. -/
theorem trace_rankOneDensity [AddCommMonoid R] [Mul R] [Star R] [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (α i)] (ψ : (∀ i, α i) → R) :
    (rankOneDensity ψ).trace = ∑ σ : ∀ i, α i, ψ σ * star (ψ σ) := by rfl

end PureState

section SubsetMarginal

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}

/-- Reduced operator `Tr_{Sᶜ}(ρ)` obtained by tracing out all sites outside `S : Finset ι`. -/
def subsetMarginal [AddCommMonoid R] [∀ i, Fintype (α i)] (S : Finset ι)
    (ρ : Matrix (∀ i, α i) (∀ i, α i) R) :
    Matrix (∀ i : S, α i) (∀ i : S, α i) R :=
  of fun a b ↦ ∑ c : ∀ i : {i : ι // i ∉ S}, α i,
    ρ ((Equiv.piEquivPiSubtypeProd (fun i : ι ↦ i ∈ S) α).symm (a, c))
      ((Equiv.piEquivPiSubtypeProd (fun i : ι ↦ i ∈ S) α).symm (b, c))

/-- Definitional expansion of `Matrix.subsetMarginal`. -/
theorem subsetMarginal_def [AddCommMonoid R] [∀ i, Fintype (α i)] (S : Finset ι)
    (ρ : Matrix (∀ i, α i) (∀ i, α i) R) :
    subsetMarginal S ρ = of fun a b ↦ ∑ c : ∀ i : {i : ι // i ∉ S}, α i,
      ρ ((Equiv.piEquivPiSubtypeProd (fun i : ι ↦ i ∈ S) α).symm (a, c))
        ((Equiv.piEquivPiSubtypeProd (fun i : ι ↦ i ∈ S) α).symm (b, c)) := by rfl

@[simp, grind =]
theorem subsetMarginal_apply [AddCommMonoid R] [∀ i, Fintype (α i)] (S : Finset ι)
    (ρ : Matrix (∀ i, α i) (∀ i, α i) R) (a b : ∀ i : S, α i) :
    subsetMarginal S ρ a b = ∑ c : ∀ i : {i : ι // i ∉ S}, α i,
      ρ ((Equiv.piEquivPiSubtypeProd (fun i : ι ↦ i ∈ S) α).symm (a, c))
        ((Equiv.piEquivPiSubtypeProd (fun i : ι ↦ i ∈ S) α).symm (b, c)) := by rfl

@[simp]
theorem subsetMarginal_smul {S₀ : Type*} [AddCommMonoid R] [DistribSMul S₀ R]
    [∀ i, Fintype (α i)] (S : Finset ι) (r : S₀) (ρ : Matrix (∀ i, α i) (∀ i, α i) R) :
    subsetMarginal S (r • ρ) = r • subsetMarginal S ρ := by
  ext a b
  simp [Finset.smul_sum]

/-- Total trace of `subsetMarginal S ρ` equals `ρ.trace`. -/
@[simp]
theorem trace_subsetMarginal [AddCommMonoid R] [∀ i, Fintype (α i)] (S : Finset ι)
    (ρ : Matrix (∀ i, α i) (∀ i, α i) R) : (subsetMarginal S ρ).trace = ρ.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, subsetMarginal_apply, ← Fintype.sum_prod_type']
  exact Equiv.sum_comp (Equiv.piEquivPiSubtypeProd (fun i : ι ↦ i ∈ S) α).symm fun σ ↦ ρ σ σ

/-- **Schmidt purity identity**: for a pure state `ρ = |ψ⟩⟨ψ|`, the Hilbert–Schmidt norm squared
of the reduced state on `S` equals that on `Sᶜ`. -/
theorem trace_conjTranspose_mul_subsetMarginal_rankOneDensity {𝕜 : Type*} [RCLike 𝕜]
    [∀ i, Fintype (α i)] (S : Finset ι) (ψ : (∀ i, α i) → 𝕜) :
    ((subsetMarginal S (rankOneDensity ψ))ᴴ * subsetMarginal S (rankOneDensity ψ)).trace =
      ((subsetMarginal Sᶜ (rankOneDensity ψ))ᴴ *
        subsetMarginal Sᶜ (rankOneDensity ψ)).trace := by
  let φ₁ : (∀ i : (Sᶜ : Finset ι), α i) ≃ (∀ i : {i : ι // i ∉ S}, α i) :=
    { toFun x i := x ⟨i.val, Finset.mem_compl.mpr i.property⟩
      invFun y i := y ⟨i.val, Finset.mem_compl.mp i.property⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  let φ₂ : (∀ i : {i : ι // i ∉ Sᶜ}, α i) ≃ (∀ i : S, α i) :=
    { toFun x i := x ⟨i.val, Finset.notMem_compl.mpr i.property⟩
      invFun y i := y ⟨i.val, Finset.notMem_compl.mp i.property⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  have hjoin (a : ∀ i : S, α i) (c : ∀ i : {i : ι // i ∉ S}, α i) :
      (Equiv.piEquivPiSubtypeProd (fun i : ι ↦ i ∈ S) α).symm (a, c) =
        (Equiv.piEquivPiSubtypeProd (fun i : ι ↦ i ∈ Sᶜ) α).symm (φ₁.symm c, φ₂.symm a) := by
    ext i
    by_cases hi : i ∈ S <;> simp [hi, Finset.notMem_compl.mpr, Finset.mem_compl.mpr, φ₁, φ₂]
  have hsumL :
      ((subsetMarginal S (rankOneDensity ψ))ᴴ * subsetMarginal S (rankOneDensity ψ)).trace =
        ∑ a₁, ∑ a₂, ∑ c₁, ∑ c₂,
          star (ψ ((Equiv.piEquivPiSubtypeProd (fun i : ι ↦ i ∈ S) α).symm (a₂, c₁))) *
            ψ ((Equiv.piEquivPiSubtypeProd (fun i : ι ↦ i ∈ S) α).symm (a₁, c₁)) *
            (ψ ((Equiv.piEquivPiSubtypeProd (fun i : ι ↦ i ∈ S) α).symm (a₂, c₂)) *
              star (ψ ((Equiv.piEquivPiSubtypeProd (fun i : ι ↦ i ∈ S) α).symm (a₁, c₂)))) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      subsetMarginal_apply, rankOneDensity_apply, star_sum, star_mul, star_star]
    refine Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun a₂ _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c₂ _ ↦ by ring
  have hsumR :
      ((subsetMarginal Sᶜ (rankOneDensity ψ))ᴴ *
          subsetMarginal Sᶜ (rankOneDensity ψ)).trace =
        ∑ c₁, ∑ c₂, ∑ a₁, ∑ a₂,
          star (ψ ((Equiv.piEquivPiSubtypeProd (fun i : ι ↦ i ∈ Sᶜ) α).symm (c₂, a₁))) *
            ψ ((Equiv.piEquivPiSubtypeProd (fun i : ι ↦ i ∈ Sᶜ) α).symm (c₁, a₁)) *
            (ψ ((Equiv.piEquivPiSubtypeProd (fun i : ι ↦ i ∈ Sᶜ) α).symm (c₂, a₂)) *
              star (ψ ((Equiv.piEquivPiSubtypeProd (fun i : ι ↦ i ∈ Sᶜ) α).symm (c₁, a₂)))) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      subsetMarginal_apply, rankOneDensity_apply, star_sum, star_mul, star_star]
    refine Finset.sum_congr rfl fun c₁ _ ↦ Finset.sum_congr rfl fun c₂ _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a₂ _ ↦ by ring
  rw [hsumL, hsumR, ← Equiv.sum_comp φ₁.symm]
  simp_rw [← Equiv.sum_comp φ₁.symm, ← Equiv.sum_comp φ₂.symm, ← hjoin]
  trans ∑ a₁, ∑ c₁, ∑ a₂, ∑ c₂,
      star (ψ ((Equiv.piEquivPiSubtypeProd (fun i : ι ↦ i ∈ S) α).symm (a₂, c₁))) *
        ψ ((Equiv.piEquivPiSubtypeProd (fun i : ι ↦ i ∈ S) α).symm (a₁, c₁)) *
        (ψ ((Equiv.piEquivPiSubtypeProd (fun i : ι ↦ i ∈ S) α).symm (a₂, c₂)) *
          star (ψ ((Equiv.piEquivPiSubtypeProd (fun i : ι ↦ i ∈ S) α).symm (a₁, c₂))))
  · refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
    rw [Finset.sum_comm]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
    trans ∑ a₁, ∑ c₂, ∑ a₂,
        star (ψ ((Equiv.piEquivPiSubtypeProd (fun i : ι ↦ i ∈ S) α).symm (a₂, c₁))) *
          ψ ((Equiv.piEquivPiSubtypeProd (fun i : ι ↦ i ∈ S) α).symm (a₁, c₁)) *
          (ψ ((Equiv.piEquivPiSubtypeProd (fun i : ι ↦ i ∈ S) α).symm (a₂, c₂)) *
            star (ψ ((Equiv.piEquivPiSubtypeProd (fun i : ι ↦ i ∈ S) α).symm (a₁, c₂))))
    · refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
      rw [Finset.sum_comm]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c₂ _ ↦ Finset.sum_congr rfl fun a₁ _ ↦
        Finset.sum_congr rfl fun a₂ _ ↦ by ring

end SubsetMarginal

/-! ### 2. Single-site conditional expectations and shadow positivity -/

section SiteTraceProj

variable {ι 𝕜 : Type*} [DecidableEq ι]
  {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [RCLike 𝕜]

/-- Single-site conditional expectation `P_i` on `Matrix (∀ j, α j) (∀ j, α j) 𝕜`, tracing out
site `i` and replacing it with the maximally mixed operator `(card (α i))⁻¹ • 1`. -/
def siteTraceProj (i : ι) :
    Matrix (∀ j, α j) (∀ j, α j) 𝕜 →ₗ[𝕜] Matrix (∀ j, α j) (∀ j, α j) 𝕜 where
  toFun M := of fun σ τ ↦
    if σ i = τ i then
      ((Fintype.card (α i) : 𝕜)⁻¹) *
        ∑ x : α i, M (Function.update σ i x) (Function.update τ i x)
    else 0
  map_add' A B := by
    ext σ τ
    by_cases h : σ i = τ i <;> simp [h, Finset.sum_add_distrib, mul_add]
  map_smul' c A := by
    ext σ τ
    by_cases h : σ i = τ i <;> simp [h, Finset.mul_sum, mul_left_comm]

/-- Definitional expansion of `Matrix.siteTraceProj`. -/
theorem siteTraceProj_def (i : ι) (M : Matrix (∀ j, α j) (∀ j, α j) 𝕜) :
    siteTraceProj (𝕜 := 𝕜) i M = of fun σ τ ↦
      if σ i = τ i then
        ((Fintype.card (α i) : 𝕜)⁻¹) *
          ∑ x : α i, M (Function.update σ i x) (Function.update τ i x)
      else 0 := by rfl

@[simp, grind =]
theorem siteTraceProj_apply (i : ι) (M : Matrix (∀ j, α j) (∀ j, α j) 𝕜)
    (σ τ : ∀ j, α j) :
    siteTraceProj (𝕜 := 𝕜) i M σ τ =
      if σ i = τ i then
        ((Fintype.card (α i) : 𝕜)⁻¹) *
          ∑ x : α i, M (Function.update σ i x) (Function.update τ i x)
      else 0 := by rfl

/-- Distinct-site conditional expectations commute as linear operators. -/
theorem commute_siteTraceProj (i j : ι) :
    Commute (siteTraceProj (α := α) (𝕜 := 𝕜) i) (siteTraceProj (α := α) (𝕜 := 𝕜) j) := by
  rw [Commute, SemiconjBy]
  ext M σ τ
  by_cases hij : i = j
  · subst hij; rfl
  · simp only [mul_apply_eq_comp, siteTraceProj_apply]
    by_cases hi : σ i = τ i <;> by_cases hj : σ j = τ j
    · have hi' : ∀ y : α j, Function.update σ j y i = Function.update τ j y i := fun y ↦ by
        simp [Function.update_of_ne hij, hi]
      have hj' : ∀ x : α i, Function.update σ i x j = Function.update τ i x j := fun x ↦ by
        simp [Function.update_of_ne (Ne.symm hij), hj]
      simp only [hi, hj, ↓reduceIte, hi', hj', Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Function.update_comm hij, Function.update_comm hij]
      ring
    · simp only [hi, hj, ↓reduceIte]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun x _ ↦ ?_)
      simp [Function.update_of_ne (Ne.symm hij), hj]
    · simp only [hi, hj, ↓reduceIte]
      symm
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun y _ ↦ ?_)
      simp [Function.update_of_ne hij, hi]
    · simp [hi, hj]

/-- Each `siteTraceProj i` is idempotent whenever `α i` is nonempty. -/
theorem siteTraceProj_comp_self [∀ j, Nonempty (α j)] (i : ι) :
    (siteTraceProj (α := α) (𝕜 := 𝕜) i) ∘ₗ (siteTraceProj (α := α) (𝕜 := 𝕜) i) =
      siteTraceProj (α := α) (𝕜 := 𝕜) i := by
  ext M σ τ
  simp only [LinearMap.comp_apply, siteTraceProj_apply]
  by_cases hi : σ i = τ i
  · simp only [hi, ↓reduceIte, Function.update_self, Function.update_idem]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
    have hd : (Fintype.card (α i) : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [← mul_assoc, inv_mul_cancel₀ hd, one_mul]
  · simp [hi]

end SiteTraceProj

private lemma ite_pos' {β : Type*} {P : Prop} [Decidable P] (h : P) (a b : β) :
    (if P then a else b) = a := ite_eq_left_iff.mpr fun hn ↦ False.elim (hn h)

private lemma ite_neg' {β : Type*} {P : Prop} [Decidable P] (h : ¬ P) (a b : β) :
    (if P then a else b) = b := ite_eq_right_iff.mpr fun hp ↦ False.elim (h hp)

section RainsShadow

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι]
  {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [RCLike 𝕜]

/-- `siteTraceProj i` is self-adjoint for the Frobenius pairing `trace (Aᴴ * B)`. -/
theorem trace_conjTranspose_mul_siteTraceProj (i : ι)
    (A B : Matrix (∀ j, α j) (∀ j, α j) 𝕜) :
    ((siteTraceProj i A)ᴴ * B).trace = (Aᴴ * siteTraceProj i B).trace := by
  let e := (Equiv.piSplitAt i α).symm
  let dinv : 𝕜 := (Fintype.card (α i) : 𝕜)⁻¹
  have heb (b : α i) (τ' : ∀ j : {j // j ≠ i}, α j) : e (b, τ') i = b := by simp [e]
  have hup (a : α i) (τ' : ∀ j : {j // j ≠ i}, α j) (x : α i) :
      Function.update (e (a, τ')) i x = e (x, τ') := by
    ext j
    by_cases hj : j = i
    · subst hj; simp [e]
    · simp [e, hj]
  have hL : ((siteTraceProj i A)ᴴ * B).trace =
      dinv * ∑ τ' : ∀ j : {j // j ≠ i}, α j, ∑ σ' : ∀ j : {j // j ≠ i}, α j,
        (∑ x : α i, star (A (e (x, τ')) (e (x, σ')))) *
          (∑ a : α i, B (e (a, τ')) (e (a, σ'))) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      siteTraceProj_apply]
    rw [← Equiv.sum_comp e]
    simp_rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    have hterm (a : α i) (σ' : ∀ j : {j // j ≠ i}, α j) (b : α i)
        (τ' : ∀ j : {j // j ≠ i}, α j) :
        star (if e (b, τ') i = e (a, σ') i then
          dinv * ∑ x : α i, A (Function.update (e (b, τ')) i x)
            (Function.update (e (a, σ')) i x)
        else 0) * B (e (b, τ')) (e (a, σ')) =
          if b = a then
            dinv * (∑ x : α i, star (A (e (x, τ')) (e (x, σ')))) * B (e (b, τ')) (e (a, σ'))
          else 0 := by
      rw [heb, heb]
      by_cases hba : b = a
      · subst hba
        simp only [↓reduceIte, star_mul, star_sum, hup]
        have hinv : star dinv = dinv := by simp [dinv]
        rw [hinv]
        ring
      · simp only [hba, ↓reduceIte, star_zero, zero_mul]
    refine (Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun σ' _ ↦
      Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun τ' _ ↦ hterm a σ' b τ').trans ?_
    trans ∑ a : α i, ∑ σ' : ∀ j : {j // j ≠ i}, α j, ∑ τ' : ∀ j : {j // j ≠ i}, α j, ∑ b : α i,
        if b = a then dinv * (∑ x, star (A (e (x, τ')) (e (x, σ')))) * B (e (b, τ')) (e (a, σ'))
        else 0
    · refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun σ' _ ↦ ?_
      rw [Finset.sum_comm]
    · trans ∑ a : α i, ∑ τ' : ∀ j : {j // j ≠ i}, α j, ∑ σ' : ∀ j : {j // j ≠ i}, α j, ∑ b : α i,
          if b = a then dinv * (∑ x, star (A (e (x, τ')) (e (x, σ')))) * B (e (b, τ')) (e (a, σ'))
          else 0
      · refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_comm]
      · rw [Finset.sum_comm]
        refine Eq.trans ?_ (Finset.mul_sum _ _ _).symm
        refine Finset.sum_congr rfl fun τ' _ ↦ ?_
        rw [Finset.sum_comm]
        refine Eq.trans ?_ (Finset.mul_sum _ _ _).symm
        refine Finset.sum_congr rfl fun σ' _ ↦ ?_
        have hin : (∑ a : α i, ∑ b : α i,
            if b = a then dinv * (∑ x, star (A (e (x, τ')) (e (x, σ')))) * B (e (b, τ')) (e (a, σ'))
            else 0) =
            ∑ a : α i, dinv * (∑ x, star (A (e (x, τ')) (e (x, σ')))) *
              B (e (a, τ')) (e (a, σ')) :=
          Finset.sum_congr rfl fun a _ ↦ by rw [Finset.sum_ite_eq']; simp
        rw [hin, ← Finset.mul_sum, mul_assoc]
  have hR : (Aᴴ * siteTraceProj i B).trace =
      dinv * ∑ τ' : ∀ j : {j // j ≠ i}, α j, ∑ σ' : ∀ j : {j // j ≠ i}, α j,
        (∑ x : α i, star (A (e (x, τ')) (e (x, σ')))) *
          (∑ a : α i, B (e (a, τ')) (e (a, σ'))) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      siteTraceProj_apply]
    rw [← Equiv.sum_comp e]
    simp_rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    have hterm (a : α i) (σ' : ∀ j : {j // j ≠ i}, α j) (b : α i)
        (τ' : ∀ j : {j // j ≠ i}, α j) :
        star (A (e (b, τ')) (e (a, σ'))) *
          (if e (b, τ') i = e (a, σ') i then
            dinv * ∑ x : α i, B (Function.update (e (b, τ')) i x)
              (Function.update (e (a, σ')) i x)
          else 0) =
          if b = a then
            dinv * star (A (e (b, τ')) (e (a, σ'))) *
              (∑ x : α i, B (e (x, τ')) (e (x, σ')))
          else 0 := by
      rw [heb, heb]
      by_cases hba : b = a
      · subst hba
        simp only [↓reduceIte, hup]
        ring
      · simp only [hba, ↓reduceIte, mul_zero]
    refine (Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun σ' _ ↦
      Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun τ' _ ↦ hterm a σ' b τ').trans ?_
    trans ∑ a : α i, ∑ σ' : ∀ j : {j // j ≠ i}, α j, ∑ τ' : ∀ j : {j // j ≠ i}, α j, ∑ b : α i,
        if b = a then dinv * star (A (e (b, τ')) (e (a, σ'))) * (∑ x, B (e (x, τ')) (e (x, σ')))
        else 0
    · refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun σ' _ ↦ ?_
      rw [Finset.sum_comm]
    · trans ∑ a : α i, ∑ τ' : ∀ j : {j // j ≠ i}, α j, ∑ σ' : ∀ j : {j // j ≠ i}, α j, ∑ b : α i,
          if b = a then dinv * star (A (e (b, τ')) (e (a, σ'))) * (∑ x, B (e (x, τ')) (e (x, σ')))
          else 0
      · refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_comm]
      · rw [Finset.sum_comm]
        refine Eq.trans ?_ (Finset.mul_sum _ _ _).symm
        refine Finset.sum_congr rfl fun τ' _ ↦ ?_
        rw [Finset.sum_comm]
        refine Eq.trans ?_ (Finset.mul_sum _ _ _).symm
        refine Finset.sum_congr rfl fun σ' _ ↦ ?_
        have hin : (∑ a : α i, ∑ b : α i,
            if b = a then dinv * star (A (e (b, τ')) (e (a, σ'))) * (∑ x, B (e (x, τ')) (e (x, σ')))
            else 0) =
            ∑ a : α i, dinv * star (A (e (a, τ')) (e (a, σ'))) *
              (∑ x, B (e (x, τ')) (e (x, σ'))) :=
          Finset.sum_congr rfl fun a _ ↦ by rw [Finset.sum_ite_eq']; simp
        rw [hin]
        calc (∑ a : α i, dinv * star (A (e (a, τ')) (e (a, σ'))) *
                ∑ x : α i, B (e (x, τ')) (e (x, σ')))
            = (∑ a : α i, dinv * star (A (e (a, τ')) (e (a, σ')))) *
                ∑ x : α i, B (e (x, τ')) (e (x, σ')) := (Finset.sum_mul _ _ _).symm
          _ = dinv * ((∑ x : α i, star (A (e (x, τ')) (e (x, σ')))) *
                ∑ a : α i, B (e (a, τ')) (e (a, σ'))) := by rw [← Finset.mul_sum, mul_assoc]
  exact hL.trans hR.symm

/-- Nonnegative real Frobenius norm squared identity: `0 ≤ RCLike.re (Xᴴ * X).trace`. -/
private lemma re_trace_conjTranspose_mul_self_nonneg {m : Type*} [Fintype m]
    (X : Matrix m m 𝕜) : 0 ≤ RCLike.re (Xᴴ * X).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    map_sum]
  refine Finset.sum_nonneg fun b _ ↦ Finset.sum_nonneg fun a _ ↦ ?_
  generalize hz : X a b = z
  rw [RCLike.star_def, RCLike.conj_mul]
  norm_cast
  positivity

end RainsShadow

section SiteTraceProjProd

variable {ι 𝕜 : Type*} [DecidableEq ι]
  {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [RCLike 𝕜]

private def siteTraceProjProd (U : Finset ι) :
    Module.End 𝕜 (Matrix (∀ j, α j) (∀ j, α j) 𝕜) :=
  U.noncommProd (fun i ↦ siteTraceProj i) fun _ _ _ _ _ ↦ commute_siteTraceProj _ _

private lemma siteTraceProjProd_empty : siteTraceProjProd (α := α) (𝕜 := 𝕜) ∅ = 1 :=
  Finset.noncommProd_empty _ _

private lemma siteTraceProjProd_insert {i : ι} {U : Finset ι} (hi : i ∉ U) :
    siteTraceProjProd (α := α) (𝕜 := 𝕜) (insert i U) = siteTraceProj i * siteTraceProjProd U :=
  Finset.noncommProd_insert_of_notMem _ _ _ _ hi

private lemma siteTraceProj_mul_siteTraceProjProd [∀ j, Nonempty (α j)] {i : ι} {U : Finset ι}
    (hi : i ∈ U) :
    siteTraceProj (α := α) (𝕜 := 𝕜) i * siteTraceProjProd U = siteTraceProjProd U := by
  rw [← Finset.insert_erase hi, siteTraceProjProd_insert (Finset.notMem_erase i U), ← mul_assoc]
  have hid : siteTraceProj (α := α) (𝕜 := 𝕜) i * siteTraceProj i = siteTraceProj i :=
    siteTraceProj_comp_self i
  rw [hid]

private lemma siteTraceProjProd_mul [∀ j, Nonempty (α j)] (U V : Finset ι) :
    siteTraceProjProd (α := α) (𝕜 := 𝕜) U * siteTraceProjProd V = siteTraceProjProd (U ∪ V) := by
  induction U using Finset.induction_on with
  | empty => simp [siteTraceProjProd_empty]
  | @insert a s ha ih =>
    rw [siteTraceProjProd_insert ha, mul_assoc, ih, Finset.insert_union]
    by_cases hmem : a ∈ s ∪ V
    · rw [Finset.insert_eq_of_mem hmem, siteTraceProj_mul_siteTraceProjProd hmem]
    · rw [siteTraceProjProd_insert hmem]

private lemma siteTraceProjProd_apply (U : Finset ι) (ρ : Matrix (∀ j, α j) (∀ j, α j) 𝕜)
    (σ τ : ∀ j, α j) :
    siteTraceProjProd U ρ σ τ =
      if ∀ j ∈ U, σ j = τ j then
        (∏ j ∈ U, (Fintype.card (α j) : 𝕜)⁻¹) *
          ∑ x : ∀ j : U, α j,
            ρ (fun j ↦ if hj : j ∈ U then x ⟨j, hj⟩ else σ j)
              (fun j ↦ if hj : j ∈ U then x ⟨j, hj⟩ else τ j)
      else 0 := by
  induction U using Finset.induction_on generalizing σ τ with
  | empty =>
    simp only [siteTraceProjProd_empty, one_apply_eq_self, notMem_empty, IsEmpty.forall_iff,
      prod_empty, one_mul]
    rw [ite_pos' (fun _ hj ↦ False.elim (Finset.notMem_empty _ hj)), Finset.univ_unique,
      Finset.sum_singleton]
    simp
  | @insert i s hi ih =>
    rw [siteTraceProjProd_insert hi, mul_apply_eq_comp, siteTraceProj_apply]
    by_cases hst : σ i = τ i ∧ ∀ j ∈ s, σ j = τ j
    · have hall : ∀ j ∈ insert i s, σ j = τ j := fun j hj ↦ by
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hst.1
        · exact hst.2 j hj
      rw [ite_pos' hst.1, ite_pos' hall]
      have hsub (a : α i) :
          siteTraceProjProd s ρ (Function.update σ i a) (Function.update τ i a) =
            (∏ j ∈ s, (Fintype.card (α j) : 𝕜)⁻¹) *
              ∑ x : ∀ j : s, α j,
                ρ (fun j ↦ if hj : j ∈ s then x ⟨j, hj⟩ else Function.update σ i a j)
                  (fun j ↦ if hj : j ∈ s then x ⟨j, hj⟩ else Function.update τ i a j) := by
        rw [ih]
        have hs : ∀ j ∈ s, Function.update σ i a j = Function.update τ i a j := fun j hj ↦ by
          have hne : j ≠ i := fun h ↦ hi (h ▸ hj)
          simp [Function.update_of_ne hne, hst.2 j hj]
        rw [ite_pos' hs]
      simp_rw [hsub, ← Finset.mul_sum, ← mul_assoc, Finset.prod_insert hi]
      congr 1
      let e : α i × (∀ j : s, α j) ≃ ∀ j : (insert i s : Finset ι), α j :=
        { toFun p j := if hji : j.val = i then hji.symm.rec p.1 else
            p.2 ⟨j.val, (Finset.mem_insert.mp j.property).resolve_left hji⟩
          invFun q := (q ⟨i, Finset.mem_insert_self i s⟩,
            fun j ↦ q ⟨j.val, Finset.mem_insert_of_mem j.property⟩)
          left_inv p := by
            ext
            · simp
            · rename_i j
              have hne : (j : ι) ≠ i := fun h ↦ hi (h ▸ j.property)
              simp [hne]
          right_inv q := by
            ext j
            by_cases hji : (j : ι) = i
            · have heq : j = ⟨i, Finset.mem_insert_self i s⟩ := Subtype.ext hji
              rw [heq]; simp
            · simp [hji] }
      rw [← Fintype.sum_prod_type', Fintype.sum_equiv e _
        (fun q ↦ ρ (fun j ↦ if hj : j ∈ insert i s then q ⟨j, hj⟩ else σ j)
          (fun j ↦ if hj : j ∈ insert i s then q ⟨j, hj⟩ else τ j))]
      intro ⟨a, x⟩
      congr 1 <;> ext j <;> by_cases hj : j ∈ insert i s
      · rcases Finset.mem_insert.mp hj with rfl | hjs
        · simp [hj, hi, e]
        · have hne : j ≠ i := fun h ↦ hi (h ▸ hjs); simp [hj, hjs, hne, e]
      · have hne : j ≠ i := fun h ↦ hj (h ▸ Finset.mem_insert_self i s)
        have hns : j ∉ s := fun h ↦ hj (Finset.mem_insert_of_mem h)
        simp [hj, hns, Function.update_of_ne hne]
      · rcases Finset.mem_insert.mp hj with rfl | hjs
        · simp [hj, hi, e]
        · have hne : j ≠ i := fun h ↦ hi (h ▸ hjs); simp [hj, hjs, hne, e]
      · have hne : j ≠ i := fun h ↦ hj (h ▸ Finset.mem_insert_self i s)
        have hns : j ∉ s := fun h ↦ hj (Finset.mem_insert_of_mem h)
        simp [hj, hns, Function.update_of_ne hne]
    · have hnot : ¬ (∀ j ∈ insert i s, σ j = τ j) := fun h ↦ hst
        ⟨h i (Finset.mem_insert_self i s), fun j hj ↦ h j (Finset.mem_insert_of_mem hj)⟩
      rw [ite_neg' hnot]
      by_cases hi_eq : σ i = τ i
      · rw [ite_pos' hi_eq]
        have hs_not : ¬ (∀ j ∈ s, σ j = τ j) := fun hs ↦ hst ⟨hi_eq, hs⟩
        have hzero : ∀ x : α i,
            siteTraceProjProd s ρ (Function.update σ i x) (Function.update τ i x) = 0 := fun x ↦ by
          rw [ih]; exact ite_neg' (fun h ↦ hs_not fun j hj ↦ by
            simpa [Function.update_of_ne (fun hh : j = i ↦ hi (hh ▸ hj))] using h j hj) _ _
        simp [hzero]
      · rw [ite_neg' hi_eq]

private def compShadowProd (S : Finset ι) :
    Module.End 𝕜 (Matrix (∀ j, α j) (∀ j, α j) 𝕜) :=
  S.noncommProd
    (fun i ↦ (1 : Module.End 𝕜 (Matrix (∀ j, α j) (∀ j, α j) 𝕜)) -
      siteTraceProj (α := α) (𝕜 := 𝕜) i)
    fun i _ j _ _ ↦ (Commute.one_right _).sub_right
      ((Commute.one_left _).sub_left (commute_siteTraceProj i j))

private lemma compShadowProd_empty : compShadowProd (α := α) (𝕜 := 𝕜) ∅ = 1 :=
  Finset.noncommProd_empty _ _

private lemma compShadowProd_insert {i : ι} {S : Finset ι} (hi : i ∉ S) :
    compShadowProd (α := α) (𝕜 := 𝕜) (insert i S) =
      ((1 : Module.End 𝕜 (Matrix (∀ j, α j) (∀ j, α j) 𝕜)) - siteTraceProj i) *
        compShadowProd S :=
  Finset.noncommProd_insert_of_notMem _ _ _ _ hi

private lemma siteTraceProj_comm_siteTraceProjProd (i : ι) (U : Finset ι) :
    Commute (siteTraceProj (α := α) (𝕜 := 𝕜) i) (siteTraceProjProd U) := by
  induction U using Finset.induction_on with
  | empty => rw [siteTraceProjProd_empty]; exact Commute.one_right _
  | @insert a s ha ih =>
    rw [siteTraceProjProd_insert ha]
    exact (commute_siteTraceProj i a).mul_right ih

private lemma compShadowProd_comm_siteTraceProjProd (S U : Finset ι) :
    Commute (compShadowProd (α := α) (𝕜 := 𝕜) S) (siteTraceProjProd U) := by
  induction S using Finset.induction_on with
  | empty => rw [compShadowProd_empty]; exact Commute.one_left _
  | @insert a s ha ih =>
    rw [compShadowProd_insert ha]
    exact ((Commute.one_left _).sub_left (siteTraceProj_comm_siteTraceProjProd a U)).mul_left ih

end SiteTraceProjProd

section RainsShadowOps

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι]
  {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [RCLike 𝕜]

private lemma trace_conjTranspose_mul_siteTraceProjProd_compl (T : Finset ι)
    (ρ : Matrix (∀ j, α j) (∀ j, α j) 𝕜) :
    (ρᴴ * siteTraceProjProd Tᶜ ρ).trace =
      (∏ j ∈ Tᶜ, (Fintype.card (α j) : 𝕜)⁻¹) *
        ((subsetMarginal T ρ)ᴴ * subsetMarginal T ρ).trace := by
  let p := Equiv.piEquivPiSubtypeProd (fun j : ι ↦ j ∈ T) α
  let φ : (∀ j : {j : ι // j ∉ T}, α j) ≃ (∀ j : (Tᶜ : Finset ι), α j) :=
    { toFun x j := x ⟨j.val, Finset.mem_compl.mp j.property⟩
      invFun y j := y ⟨j.val, Finset.mem_compl.mpr j.property⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  have hp (a : ∀ j : T, α j) (c : ∀ j : {j : ι // j ∉ T}, α j)
      (x : ∀ j : (Tᶜ : Finset ι), α j) :
      (fun j ↦ if hj : j ∈ Tᶜ then x ⟨j, hj⟩ else p.symm (a, c) j) =
        p.symm (a, φ.symm x) := by
    ext j
    by_cases hj : j ∈ T <;> simp [p, hj, Finset.notMem_compl.mpr, Finset.mem_compl.mpr, φ]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    siteTraceProjProd_apply, subsetMarginal_apply, star_sum]
  rw [← Equiv.sum_comp p.symm]
  simp_rw [← Equiv.sum_comp p.symm, Fintype.sum_prod_type]
  have hrewrite (a₁ a₂ : ∀ j : T, α j) (c₁ c₂ : ∀ j : {j : ι // j ∉ T}, α j) :
      star (ρ (p.symm (a₂, c₂)) (p.symm (a₁, c₁))) *
        (if ∀ j ∈ Tᶜ, p.symm (a₂, c₂) j = p.symm (a₁, c₁) j then
          (∏ j ∈ Tᶜ, (Fintype.card (α j) : 𝕜)⁻¹) *
            ∑ x : ∀ j : (Tᶜ : Finset ι), α j,
              ρ (fun j ↦ if hj : j ∈ Tᶜ then x ⟨j, hj⟩ else p.symm (a₂, c₂) j)
                (fun j ↦ if hj : j ∈ Tᶜ then x ⟨j, hj⟩ else p.symm (a₁, c₁) j)
        else 0) =
      if c₁ = c₂ then
        (∏ j ∈ Tᶜ, (Fintype.card (α j) : 𝕜)⁻¹) *
          (star (ρ (p.symm (a₂, c₁)) (p.symm (a₁, c₁))) *
            ∑ x : ∀ j : {j : ι // j ∉ T}, α j, ρ (p.symm (a₂, x)) (p.symm (a₁, x)))
      else 0 := by
    by_cases hc : c₁ = c₂
    · subst hc
      have hall : ∀ j ∈ Tᶜ, p.symm (a₂, c₁) j = p.symm (a₁, c₁) j := fun j hj ↦ by
        simp [p, Finset.mem_compl.mp hj]
      rw [ite_pos' hall, ite_pos' rfl]
      simp_rw [hp]
      rw [← Equiv.sum_comp φ.symm]
      ring
    · have hnot : ¬ (∀ j ∈ Tᶜ, p.symm (a₂, c₂) j = p.symm (a₁, c₁) j) := by
        intro h; apply hc; ext ⟨j, hj⟩
        simpa [p, hj] using (h j (Finset.mem_compl.mpr hj)).symm
      rw [ite_neg' hnot, ite_neg' hc, mul_zero]
  trans ∑ a₁ : ∀ j : T, α j, ∑ c₁ : ∀ j : {j : ι // j ∉ T}, α j,
      ∑ a₂ : ∀ j : T, α j, ∑ c₂ : ∀ j : {j : ι // j ∉ T}, α j,
        if c₁ = c₂ then
          (∏ j ∈ Tᶜ, (Fintype.card (α j) : 𝕜)⁻¹) *
            (star (ρ (p.symm (a₂, c₁)) (p.symm (a₁, c₁))) *
              ∑ x : ∀ j : {j : ι // j ∉ T}, α j, ρ (p.symm (a₂, x)) (p.symm (a₁, x)))
        else 0
  · exact Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun c₁ _ ↦
      Finset.sum_congr rfl fun a₂ _ ↦ Finset.sum_congr rfl fun c₂ _ ↦ by
        convert hrewrite a₁ a₂ c₁ c₂
  · trans ∑ a₁ : ∀ j : T, α j, ∑ a₂ : ∀ j : T, α j, ∑ c₁ : ∀ j : {j : ι // j ∉ T}, α j,
        (∏ j ∈ Tᶜ, (Fintype.card (α j) : 𝕜)⁻¹) *
          (star (ρ (p.symm (a₂, c₁)) (p.symm (a₁, c₁))) *
            ∑ x : ∀ j : {j : ι // j ∉ T}, α j, ρ (p.symm (a₂, x)) (p.symm (a₁, x)))
    · refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c₁ _ ↦ by simp
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
      rw [Finset.sum_mul, Finset.mul_sum]

private def shadowOp (S : Finset ι) :
    Module.End 𝕜 (Matrix (∀ j, α j) (∀ j, α j) 𝕜) :=
  compShadowProd (α := α) (𝕜 := 𝕜) S * siteTraceProjProd Sᶜ

private lemma shadowOp_eq_sum (S : Finset ι) :
    shadowOp (α := α) (𝕜 := 𝕜) S =
      ∑ T ∈ S.powerset, ((-1 : 𝕜) ^ (S.card - T.card)) • siteTraceProjProd Tᶜ := by
  have hmain :
      compShadowProd (α := α) (𝕜 := 𝕜) S =
        ∑ A ∈ S.powerset, ((-1 : 𝕜) ^ A.card) • siteTraceProjProd A := by
    induction S using Finset.induction_on with
    | empty =>
      rw [compShadowProd_empty, Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty,
        pow_zero, one_smul, siteTraceProjProd_empty]
    | @insert i s hi ih =>
      rw [compShadowProd_insert hi, ih, sub_mul, one_mul, Finset.mul_sum, Finset.powerset_insert]
      have hdisj : Disjoint s.powerset (s.powerset.image (insert i)) := by
        rw [Finset.disjoint_left]
        intro t ht1 ht2
        rw [Finset.mem_image] at ht2
        obtain ⟨u, _, rfl⟩ := ht2
        exact hi ((Finset.mem_powerset.mp ht1) (Finset.mem_insert_self i u))
      rw [Finset.sum_union hdisj]
      have himg :
          (∑ A ∈ s.powerset.image (insert i),
              ((-1 : 𝕜) ^ A.card) • siteTraceProjProd (α := α) (𝕜 := 𝕜) A) =
            -(siteTraceProj (α := α) (𝕜 := 𝕜) i *
              ∑ A ∈ s.powerset, ((-1 : 𝕜) ^ A.card) • siteTraceProjProd (α := α) (𝕜 := 𝕜) A) := by
        rw [Finset.sum_image]
        · rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun A hA ↦ ?_
          have hAi : i ∉ A := fun hmem ↦ hi ((Finset.mem_powerset.mp hA) hmem)
          rw [Finset.card_insert_of_notMem hAi, pow_succ, mul_neg_one, siteTraceProjProd_insert hAi,
            neg_smul]
          exact congrArg Neg.neg (mul_smul_comm _ _ _).symm
        · intro A hA B hB hAB
          have hAi : i ∉ A := fun hmem ↦ hi ((Finset.mem_powerset.mp hA) hmem)
          have hBi : i ∉ B := fun hmem ↦ hi ((Finset.mem_powerset.mp hB) hmem)
          simpa [Finset.erase_insert hAi, Finset.erase_insert hBi] using
            congrArg (fun t ↦ t.erase i) hAB
      rw [himg, sub_eq_add_neg, Finset.mul_sum]
  have hprod : ∀ A ∈ S.powerset,
      siteTraceProjProd (α := α) (𝕜 := 𝕜) A * siteTraceProjProd Sᶜ =
        siteTraceProjProd (S \ A)ᶜ := by
    intro A hA
    have hAS : A ⊆ S := Finset.mem_powerset.mp hA
    have hdisj : Disjoint A Sᶜ :=
      Finset.disjoint_left.mpr fun x hx hxc ↦ (Finset.mem_compl.mp hxc) (hAS hx)
    have hunion : A ∪ Sᶜ = (S \ A)ᶜ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_compl, Finset.mem_sdiff]
      exact ⟨fun h ↦ fun ⟨hxS, hxA⟩ ↦ h.elim hxA (fun hn ↦ hn hxS),
        fun h ↦ if hxA : x ∈ A then Or.inl hxA else Or.inr fun hxS ↦ h ⟨hxS, hxA⟩⟩
    rw [siteTraceProjProd, siteTraceProjProd,
      ← Finset.noncommProd_union_of_disjoint hdisj _ _, ← hunion]
    rfl
  rw [shadowOp, hmain, Finset.sum_mul]
  have hsum :
      ∑ A ∈ S.powerset,
          (((-1 : 𝕜) ^ A.card) • siteTraceProjProd (α := α) (𝕜 := 𝕜) A) * siteTraceProjProd Sᶜ =
        ∑ A ∈ S.powerset, ((-1 : 𝕜) ^ A.card) • siteTraceProjProd (α := α) (𝕜 := 𝕜) (S \ A)ᶜ :=
    Finset.sum_congr rfl fun A hA ↦ by rw [smul_mul_assoc, hprod A hA]
  rw [hsum]
  refine Finset.sum_bij (fun A _ ↦ S \ A) (fun A _ ↦ Finset.mem_powerset.mpr Finset.sdiff_subset)
    (fun A hA B hB hAB ↦ by
      have hA' : A ⊆ S := Finset.mem_powerset.mp hA
      have hB' : B ⊆ S := Finset.mem_powerset.mp hB
      simpa [Finset.sdiff_sdiff_eq_self hA', Finset.sdiff_sdiff_eq_self hB'] using
        congrArg (fun X ↦ S \ X) hAB)
    (fun T hT ↦ ⟨S \ T, Finset.mem_powerset.mpr Finset.sdiff_subset,
      Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hT)⟩)
    (fun A hA ↦ by
      have hA' : A ⊆ S := Finset.mem_powerset.mp hA
      rw [Finset.card_sdiff_of_subset hA', Nat.sub_sub_self (Finset.card_le_card hA')])

private lemma shadowOp_idem [∀ j, Nonempty (α j)] (S : Finset ι) :
    shadowOp (α := α) (𝕜 := 𝕜) S * shadowOp (α := α) (𝕜 := 𝕜) S = shadowOp S := by
  have hL :
      compShadowProd (α := α) (𝕜 := 𝕜) S * compShadowProd (α := α) (𝕜 := 𝕜) S =
        compShadowProd S := by
    induction S using Finset.induction_on with
    | empty => rw [compShadowProd_empty, mul_one]
    | @insert a s ha ih =>
      rw [compShadowProd_insert ha]
      let P : Module.End 𝕜 (Matrix (∀ j, α j) (∀ j, α j) 𝕜) :=
        (1 : Module.End 𝕜 (Matrix (∀ j, α j) (∀ j, α j) 𝕜)) - siteTraceProj a
      have hPa : P * P = P := by
        have hp : siteTraceProj (α := α) (𝕜 := 𝕜) a * siteTraceProj a = siteTraceProj a :=
          siteTraceProj_comp_self a
        calc P * P
            = (1 - siteTraceProj a) * (1 - siteTraceProj a) := rfl
          _ = ((1 : Module.End 𝕜 _) * 1 - (1 : Module.End 𝕜 _) * siteTraceProj a) -
                (siteTraceProj a * 1 - siteTraceProj a * siteTraceProj a) := by
              rw [sub_mul, mul_sub, mul_sub]
          _ = (1 - siteTraceProj a) - (siteTraceProj a - siteTraceProj a) := by
              simp only [one_mul, mul_one, hp]
          _ = P := by dsimp [P]; abel
      have hcomm : Commute P (compShadowProd (α := α) (𝕜 := 𝕜) s) := by
        clear ha ih
        induction s using Finset.induction_on with
        | empty => rw [compShadowProd_empty]; exact Commute.one_right _
        | @insert b t hb iht =>
          rw [compShadowProd_insert hb]
          exact ((Commute.one_left _).sub_left ((Commute.one_right _).sub_right
            (commute_siteTraceProj a b))).mul_right iht
      calc (P * compShadowProd s) * (P * compShadowProd s)
          = P * ((compShadowProd s * P) * compShadowProd s) := by simp only [mul_assoc]
        _ = P * ((P * compShadowProd s) * compShadowProd s) := by rw [hcomm.symm.eq]
        _ = (P * P) * (compShadowProd s * compShadowProd s) := by simp only [mul_assoc]
        _ = P * compShadowProd s := by rw [hPa, ih]
  have hR :
      siteTraceProjProd (α := α) (𝕜 := 𝕜) Sᶜ * siteTraceProjProd (α := α) (𝕜 := 𝕜) Sᶜ =
        siteTraceProjProd Sᶜ := by
    rw [siteTraceProjProd_mul, union_self]
  have hLR : Commute (compShadowProd (α := α) (𝕜 := 𝕜) S) (siteTraceProjProd Sᶜ) :=
    compShadowProd_comm_siteTraceProjProd S Sᶜ
  change (compShadowProd S * siteTraceProjProd Sᶜ) * (compShadowProd S * siteTraceProjProd Sᶜ) =
    compShadowProd S * siteTraceProjProd Sᶜ
  calc (compShadowProd S * siteTraceProjProd Sᶜ) * (compShadowProd S * siteTraceProjProd Sᶜ)
      = compShadowProd S * ((siteTraceProjProd Sᶜ * compShadowProd S) * siteTraceProjProd Sᶜ) := by
          simp only [mul_assoc]
    _ = compShadowProd S * ((compShadowProd S * siteTraceProjProd Sᶜ) * siteTraceProjProd Sᶜ) := by
          rw [hLR.symm.eq]
    _ = (compShadowProd S * compShadowProd S) * (siteTraceProjProd Sᶜ * siteTraceProjProd Sᶜ) := by
          simp only [mul_assoc]
    _ = compShadowProd S * siteTraceProjProd Sᶜ := by rw [hL, hR]

private lemma trace_conjTranspose_mul_siteTraceProjProd (U : Finset ι)
    (A B : Matrix (∀ j, α j) (∀ j, α j) 𝕜) :
    ((siteTraceProjProd U A)ᴴ * B).trace = (Aᴴ * siteTraceProjProd U B).trace := by
  induction U using Finset.induction_on generalizing A B with
  | empty => simp [siteTraceProjProd_empty]
  | @insert a s ha ih =>
    have hcomm : siteTraceProjProd (α := α) (𝕜 := 𝕜) s * siteTraceProj a =
        siteTraceProj a * siteTraceProjProd s :=
      (siteTraceProj_comm_siteTraceProjProd a s).symm.eq
    rw [siteTraceProjProd_insert ha, mul_apply_eq_comp, mul_apply_eq_comp,
      trace_conjTranspose_mul_siteTraceProj, ih]
    congr 2
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, hcomm]

private lemma trace_conjTranspose_mul_shadowOp (S : Finset ι)
    (A B : Matrix (∀ j, α j) (∀ j, α j) 𝕜) :
    ((shadowOp S A)ᴴ * B).trace = (Aᴴ * shadowOp S B).trace := by
  rw [shadowOp_eq_sum]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Matrix.conjTranspose_sum,
    Matrix.conjTranspose_smul, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  have hstar : star ((-1 : 𝕜) ^ (S.card - T.card)) = (-1 : 𝕜) ^ (S.card - T.card) := by simp
  rw [hstar, trace_conjTranspose_mul_siteTraceProjProd]

end RainsShadowOps

section RainsShadowPublic

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι]
  {α : ι → Type*} [∀ i, Fintype (α i)] [RCLike 𝕜]

/-- **Alternating Rains shadow functional** of a multipartite operator `ρ` on subsystem `S`:
`W_S(ρ) = Re ∑_{T ⊆ S} (-1)^{|S| - |T|} (∏_{j ∈ T} dim α_j) Tr((Tr_{Tᶜ} ρ)ᴴ (Tr_{Tᶜ} ρ))`. -/
def rainsShadow (S : Finset ι) (ρ : Matrix (∀ i, α i) (∀ i, α i) 𝕜) : ℝ :=
  RCLike.re (∑ T ∈ S.powerset,
    ((-1 : 𝕜) ^ (S.card - T.card)) * (∏ j ∈ T, (Fintype.card (α j) : 𝕜)) *
      ((subsetMarginal T ρ)ᴴ * subsetMarginal T ρ).trace)

/-- Definitional expansion of `Matrix.rainsShadow`. -/
theorem rainsShadow_def (S : Finset ι) (ρ : Matrix (∀ i, α i) (∀ i, α i) 𝕜) :
    rainsShadow S ρ = RCLike.re (∑ T ∈ S.powerset,
      ((-1 : 𝕜) ^ (S.card - T.card)) * (∏ j ∈ T, (Fintype.card (α j) : 𝕜)) *
        ((subsetMarginal T ρ)ᴴ * subsetMarginal T ρ).trace) := by rfl

/-- **Rains shadow positivity**: `0 ≤ Matrix.rainsShadow S ρ` for every subsystem `S` and matrix
`ρ`. -/
theorem rainsShadow_nonneg (S : Finset ι) (ρ : Matrix (∀ i, α i) (∀ i, α i) 𝕜) :
    0 ≤ rainsShadow S ρ := by
  classical
  by_cases hne : ∀ j, Nonempty (α j)
  · let D : ℝ := ∏ j : ι, (Fintype.card (α j) : ℝ)
    have hD_pos : 0 < D := Finset.prod_pos fun j _ ↦ by
      have := hne j
      exact Nat.cast_pos.mpr Fintype.card_pos
    have hD_cast : (D : 𝕜) = ∏ j : ι, (Fintype.card (α j) : 𝕜) := by
      simp [D]
    have hinner : (ρᴴ * shadowOp S ρ).trace =
        ((shadowOp S ρ)ᴴ * shadowOp S ρ).trace := by
      have hid := congrArg (fun f : Module.End 𝕜 (Matrix (∀ j, α j) (∀ j, α j) 𝕜) ↦ f ρ)
        (shadowOp_idem (α := α) (𝕜 := 𝕜) S)
      rw [mul_apply_eq_comp] at hid
      conv_lhs => rw [← hid]
      exact (trace_conjTranspose_mul_shadowOp S ρ (shadowOp S ρ)).symm
    have hexpand : (D : 𝕜) * (ρᴴ * shadowOp S ρ).trace =
        ∑ T ∈ S.powerset,
          ((-1 : 𝕜) ^ (S.card - T.card)) * (∏ j ∈ T, (Fintype.card (α j) : 𝕜)) *
            ((subsetMarginal T ρ)ᴴ * subsetMarginal T ρ).trace := by
      rw [shadowOp_eq_sum]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, Matrix.mul_smul,
        Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      rw [trace_conjTranspose_mul_siteTraceProjProd_compl]
      rw [hD_cast, ← Finset.prod_mul_prod_compl T (fun j ↦ (Fintype.card (α j) : 𝕜))]
      have hcomp_cancel :
          (∏ j ∈ Tᶜ, (Fintype.card (α j) : 𝕜)) *
            (∏ j ∈ Tᶜ, (Fintype.card (α j) : 𝕜)⁻¹) = 1 := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_eq_one fun j _ ↦ ?_
        have := hne j
        exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      calc (∏ x ∈ T, (Fintype.card (α x) : 𝕜)) * (∏ x ∈ Tᶜ, (Fintype.card (α x) : 𝕜)) *
            ((-1 : 𝕜) ^ (S.card - T.card) *
              ((∏ j ∈ Tᶜ, (Fintype.card (α j) : 𝕜)⁻¹) *
                ((subsetMarginal T ρ)ᴴ * subsetMarginal T ρ).trace))
          = (-1 : 𝕜) ^ (S.card - T.card) * (∏ x ∈ T, (Fintype.card (α x) : 𝕜)) *
              (((∏ x ∈ Tᶜ, (Fintype.card (α x) : 𝕜)) *
                (∏ j ∈ Tᶜ, (Fintype.card (α j) : 𝕜)⁻¹)) *
                ((subsetMarginal T ρ)ᴴ * subsetMarginal T ρ).trace) := by ring
        _ = (-1 : 𝕜) ^ (S.card - T.card) * (∏ x ∈ T, (Fintype.card (α x) : 𝕜)) *
              ((subsetMarginal T ρ)ᴴ * subsetMarginal T ρ).trace := by
            rw [hcomp_cancel, one_mul]
    rw [rainsShadow_def, ← hexpand, hinner, RCLike.re_ofReal_mul]
    exact mul_nonneg hD_pos.le (re_trace_conjTranspose_mul_self_nonneg _)
  · push Not at hne
    obtain ⟨j₀, hj₀⟩ := hne
    have hzero : ∀ T ∈ S.powerset,
        ((-1 : 𝕜) ^ (S.card - T.card)) * (∏ j ∈ T, (Fintype.card (α j) : 𝕜)) *
          ((subsetMarginal T ρ)ᴴ * subsetMarginal T ρ).trace = 0 := by
      intro T _
      by_cases hmem : j₀ ∈ T
      · have hp0 : (∏ j ∈ T, (Fintype.card (α j) : 𝕜)) = 0 :=
          Finset.prod_eq_zero hmem (by simp [Fintype.card_eq_zero])
        simp [hp0]
      · have : IsEmpty (∀ i : {i : ι // i ∉ T}, α i) :=
          ⟨fun c ↦ hj₀.false (c ⟨j₀, hmem⟩)⟩
        have hm0 : subsetMarginal T ρ = 0 := by
          ext a b
          simp [subsetMarginal_apply]
        simp [hm0]
    rw [rainsShadow_def, Finset.sum_eq_zero hzero, map_zero]

end RainsShadowPublic

/-! ### 3. Pure AME states and the Scott even-valence bound -/

section ScottBound

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι]
  {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [RCLike 𝕜]

/-- A normalized pure state `ψ : (∀ i, α i) → 𝕜` is **absolutely maximally entangled** (AME)
if every subsystem `S` of cardinality `|S| ≤ |ι| / 2` has maximally mixed reduced density
operator `subsetMarginal S (rankOneDensity ψ) = (∏ i ∈ S, card (α i))⁻¹ • 1`. -/
def IsPureAMEState (ψ : (∀ i, α i) → 𝕜) : Prop :=
  (∑ σ : ∀ i, α i, ψ σ * star (ψ σ) = 1) ∧
    ∀ S : Finset ι, 2 * S.card ≤ Fintype.card ι →
      subsetMarginal S (rankOneDensity ψ) =
        ((∏ i ∈ S, (Fintype.card (α i) : 𝕜))⁻¹) • 1

/-- Definitional expansion of `Matrix.IsPureAMEState`. -/
theorem isPureAMEState_def (ψ : (∀ i, α i) → 𝕜) :
    IsPureAMEState ψ =
      ((∑ σ : ∀ i, α i, ψ σ * star (ψ σ) = 1) ∧
        ∀ S : Finset ι, 2 * S.card ≤ Fintype.card ι →
          subsetMarginal S (rankOneDensity ψ) =
            ((∏ i ∈ S, (Fintype.card (α i) : 𝕜))⁻¹) • 1) := by rfl

@[simp, grind =]
theorem isPureAMEState_iff (ψ : (∀ i, α i) → 𝕜) :
    IsPureAMEState ψ ↔
      (∑ σ : ∀ i, α i, ψ σ * star (ψ σ) = 1) ∧
        ∀ S : Finset ι, 2 * S.card ≤ Fintype.card ι →
          subsetMarginal S (rankOneDensity ψ) =
            ((∏ i ∈ S, (Fintype.card (α i) : 𝕜))⁻¹) • 1 :=
  Iff.rfl

private lemma alternating_sum_choose_eq_zero {m : ℕ} (hm : 0 < m) :
    ∑ r ∈ Finset.range (m + 1), ((-1 : ℝ) ^ (m - r)) * (Nat.choose m r : ℝ) = 0 := by
  have h := add_pow (-1 : ℝ) (1 : ℝ) m
  have hlhs : (-1 + 1 : ℝ) ^ m = 0 := by rw [neg_add_cancel, zero_pow hm.ne']
  rw [hlhs] at h
  have hrhs :
      ∑ r ∈ Finset.range (m + 1), (-1 : ℝ) ^ r * (1 : ℝ) ^ (m - r) * (Nat.choose m r : ℝ) =
        ∑ r ∈ Finset.range (m + 1), (-1 : ℝ) ^ (m - r) * (Nat.choose m r : ℝ) := by
    rw [← Finset.sum_range_reflect (fun r ↦ (-1 : ℝ) ^ (m - r) * (Nat.choose m r : ℝ)) (m + 1)]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [show m + 1 - 1 - r = m - r by omega, Nat.sub_sub_self hrm, Nat.choose_symm hrm,
      one_pow, mul_one]
  rw [hrhs] at h
  exact h.symm

/-- **Scott's even-valence bound**: an even-valence pure AME state across `n` subsystems of
uniform local dimension `d ≥ 2` satisfies `n ≤ 2 * (d ^ 2 - 1)`. -/
theorem scottBound_even {d : ℕ} (hd : 2 ≤ d) (hcard : ∀ i, Fintype.card (α i) = d)
    (heven : Even (Fintype.card ι)) {ψ : (∀ i, α i) → 𝕜} (hψ : IsPureAMEState ψ) :
    Fintype.card ι ≤ 2 * (d ^ 2 - 1) := by
  rcases le_or_gt (Fintype.card ι) 2 with hn | hn
  · have hd4 : 4 ≤ d ^ 2 := by nlinarith
    omega
  · obtain ⟨k, hk⟩ := heven
    have hnk : Fintype.card ι = 2 * k := by omega
    have hk2 : 2 ≤ k := by omega
    obtain ⟨S, -, hScard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι))
      (by simpa [Finset.card_univ] using (by omega : k + 2 ≤ Fintype.card ι))
    have hpos_d : (0 : ℝ) < d := by positivity
    have hne_dk : (d : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcard_prod (T : Finset ι) :
        ∏ i ∈ T, (Fintype.card (α i) : 𝕜) = (d : 𝕜) ^ T.card := by
      simp [hcard, Finset.prod_const]
    have hcard_small (T : Finset ι) (hT : 2 * T.card ≤ Fintype.card ι) :
        (∏ j ∈ T, (Fintype.card (α j) : 𝕜)) *
          ((subsetMarginal T (rankOneDensity ψ))ᴴ *
            subsetMarginal T (rankOneDensity ψ)).trace = 1 := by
      rw [hψ.2 T hT, hcard_prod]
      have hstar : star ((d : 𝕜) ^ T.card)⁻¹ = ((d : 𝕜) ^ T.card)⁻¹ := by simp
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hstar, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.one_mul, smul_smul, Matrix.trace_smul, Matrix.trace_one,
        Fintype.card_pi, smul_eq_mul]
      have hdim : ((∏ i : T, Fintype.card (α i.val) : ℕ) : 𝕜) = (d : 𝕜) ^ T.card := by
        simp [hcard, Finset.prod_const]
      rw [hdim]
      field_simp [pow_ne_zero T.card hne_dk]
    have hcard_large (T : Finset ι) (hT : T.card = k + 1 ∨ T.card = k + 2) :
        (∏ j ∈ T, (Fintype.card (α j) : 𝕜)) *
          ((subsetMarginal T (rankOneDensity ψ))ᴴ *
            subsetMarginal T (rankOneDensity ψ)).trace =
          (d : 𝕜) ^ (2 * (T.card - k)) := by
      have hcompl_card : Tᶜ.card = 2 * k - T.card := by rw [Finset.card_compl, hnk]
      have hcompl_le : 2 * Tᶜ.card ≤ Fintype.card ι := by omega
      rw [trace_conjTranspose_mul_subsetMarginal_rankOneDensity, hψ.2 Tᶜ hcompl_le,
        hcard_prod Tᶜ, hcard_prod T]
      have hstar : star ((d : 𝕜) ^ Tᶜ.card)⁻¹ = ((d : 𝕜) ^ Tᶜ.card)⁻¹ := by simp
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hstar, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.one_mul, smul_smul, Matrix.trace_smul, Matrix.trace_one,
        Fintype.card_pi, smul_eq_mul]
      have hdim : ((∏ i : (Tᶜ : Finset ι), Fintype.card (α i.val) : ℕ) : 𝕜) =
          (d : 𝕜) ^ Tᶜ.card := by
        simp [hcard, Finset.prod_const]
      rw [hdim]
      conv_lhs => rw [show T.card = Tᶜ.card + 2 * (T.card - k) by omega, pow_add]
      field_simp [pow_ne_zero Tᶜ.card hne_dk]
    let f : Finset ι → 𝕜 := fun T ↦
      ((-1 : 𝕜) ^ (S.card - T.card)) * (∏ j ∈ T, (Fintype.card (α j) : 𝕜)) *
        ((subsetMarginal T (rankOneDensity ψ))ᴴ * subsetMarginal T (rankOneDensity ψ)).trace
    have hshadow_nn : 0 ≤ RCLike.re (∑ T ∈ S.powerset, f T) :=
      rainsShadow_nonneg S (rankOneDensity ψ)
    have hpow_fiber : (∑ T ∈ S.powerset, f T) =
        ∑ r ∈ Finset.range (S.card + 1), ∑ T ∈ S.powersetCard r, f T := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (S.card + 1))
        (fun T hT ↦ Finset.mem_range.mpr
          (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.mp hT))))]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [Finset.powersetCard_eq_filter]
    rw [hpow_fiber] at hshadow_nn
    have hS0 : 0 < S.card := by omega
    have hr_le (r : ℕ) (hr : r ≤ k) :
        ∑ T ∈ S.powersetCard r, f T = ((-1 : 𝕜) ^ (S.card - r)) * (Nat.choose S.card r : 𝕜) := by
      have hterm : ∀ T ∈ S.powersetCard r, f T = (-1 : 𝕜) ^ (S.card - r) := fun T hT ↦ by
        have hTr : T.card = r := (Finset.mem_powersetCard.mp hT).2
        dsimp [f]; rw [mul_assoc, hcard_small T (by omega), mul_one, hTr]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
      ring
    have hr_k1 : ∑ T ∈ S.powersetCard (k + 1), f T =
        ((-1 : 𝕜) ^ (S.card - (k + 1))) * (Nat.choose S.card (k + 1) : 𝕜) * (d : 𝕜) ^ 2 := by
      have hterm : ∀ T ∈ S.powersetCard (k + 1),
          f T = (-1 : 𝕜) ^ (S.card - (k + 1)) * (d : 𝕜) ^ 2 := fun T hT ↦ by
        have hTr : T.card = k + 1 := (Finset.mem_powersetCard.mp hT).2
        dsimp [f]
        rw [mul_assoc, hcard_large T (Or.inl hTr), hTr, show 2 * (k + 1 - k) = 2 by omega]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
      ring
    have hr_k2 : ∑ T ∈ S.powersetCard (k + 2), f T =
        ((-1 : 𝕜) ^ (S.card - (k + 2))) * (Nat.choose S.card (k + 2) : 𝕜) * (d : 𝕜) ^ 4 := by
      have hterm : ∀ T ∈ S.powersetCard (k + 2),
          f T = (-1 : 𝕜) ^ (S.card - (k + 2)) * (d : 𝕜) ^ 4 := fun T hT ↦ by
        have hTr : T.card = k + 2 := (Finset.mem_powersetCard.mp hT).2
        dsimp [f]
        rw [mul_assoc, hcard_large T (Or.inr hTr), hTr, show 2 * (k + 2 - k) = 4 by omega]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
      ring
    have hsplit : S.card + 1 = (k + 1) + 1 + 1 := by omega
    rw [hsplit, Finset.sum_range_succ, Finset.sum_range_succ] at hshadow_nn
    have hprefix : ∑ r ∈ Finset.range (k + 1), ∑ T ∈ S.powersetCard r, f T =
        ∑ r ∈ Finset.range (k + 1), ((-1 : 𝕜) ^ (S.card - r)) * (Nat.choose S.card r : 𝕜) :=
      Finset.sum_congr rfl fun r hr ↦ hr_le r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
    rw [hprefix, hr_k1, hr_k2, map_add, map_add, map_sum] at hshadow_nn
    have halt := alternating_sum_choose_eq_zero hS0
    rw [hsplit, Finset.sum_range_succ, Finset.sum_range_succ] at halt
    have hre_eval (a b c : ℕ) :
        RCLike.re (((-1 : 𝕜) ^ a) * (b : 𝕜) * (d : 𝕜) ^ c) =
          (-1 : ℝ) ^ a * (b : ℝ) * (d : ℝ) ^ c := by
      have hcast : ((-1 : 𝕜) ^ a) * (b : 𝕜) * (d : 𝕜) ^ c =
          ((((-1 : ℝ) ^ a) * (b : ℝ) * (d : ℝ) ^ c : ℝ) : 𝕜) := by push_cast; rfl
      rw [hcast]
      simp only [RCLike.ofReal_re]
    have hpref_re :
        (∑ x ∈ Finset.range (k + 1),
          RCLike.re ((-1 : 𝕜) ^ (S.card - x) * (Nat.choose S.card x : 𝕜))) =
          ∑ r ∈ Finset.range (k + 1), (-1 : ℝ) ^ (S.card - r) * (Nat.choose S.card r : ℝ) :=
      Finset.sum_congr rfl fun r _ ↦ by simpa using hre_eval (S.card - r) (Nat.choose S.card r) 0
    rw [hpref_re, hre_eval _ _ 2, hre_eval _ _ 4] at hshadow_nn
    have hsub_pref :
        ∑ r ∈ Finset.range (k + 1), (-1 : ℝ) ^ (S.card - r) * (Nat.choose S.card r : ℝ) =
          -((-1 : ℝ) ^ (S.card - (k + 1)) * (Nat.choose S.card (k + 1) : ℝ)) -
            ((-1 : ℝ) ^ (S.card - (k + 2)) * (Nat.choose S.card (k + 2) : ℝ)) := by
      linarith
    rw [hsub_pref, hScard] at hshadow_nn
    have hc1 : (Nat.choose (k + 2) (k + 1) : ℝ) = (k : ℝ) + 2 := by
      rw [← Nat.choose_symm (by omega : k + 1 ≤ k + 2), show k + 2 - (k + 1) = 1 by omega,
        Nat.choose_one_right]
      push_cast; ring
    have hc2 : (Nat.choose (k + 2) (k + 2) : ℝ) = 1 := by rw [Nat.choose_self]; norm_num
    have hs1 : (-1 : ℝ) ^ (k + 2 - (k + 1)) = -1 := by
      rw [show k + 2 - (k + 1) = 1 by omega, pow_one]
    have hs2 : (-1 : ℝ) ^ (k + 2 - (k + 2)) = 1 := by rw [Nat.sub_self, pow_zero]
    rw [hc1, hc2, hs1, hs2] at hshadow_nn
    have hfact : 0 ≤ ((d : ℝ) ^ 2 - 1) * ((d : ℝ) ^ 2 - 1 - (k : ℝ)) := by linarith
    have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hd2_pos : (0 : ℝ) < (d : ℝ) ^ 2 - 1 := by nlinarith
    have hk_real : (k : ℝ) ≤ (d : ℝ) ^ 2 - 1 := by nlinarith
    have hk_nat : k ≤ d ^ 2 - 1 := by
      have hcast : (k : ℝ) + 1 ≤ (d : ℝ) ^ 2 := by linarith
      have hnat : k + 1 ≤ d ^ 2 := by exact_mod_cast hcast
      omega
    omega

/-- **Scott's even-valence bound for unnormalized perfect states/tensors**: any nonzero state
`ψ : (∀ i, α i) → 𝕜` on `n` subsystems of uniform local dimension `d ≥ 2` (`Even n`) whose
marginals of size `≤ n / 2` are scalar multiples of the identity satisfies `n ≤ 2 * (d ^ 2 - 1)`. -/
theorem scottBound_even_of_isPerfectTensor {d : ℕ} (hd : 2 ≤ d)
    (hcard : ∀ i, Fintype.card (α i) = d) (heven : Even (Fintype.card ι))
    {ψ : (∀ i, α i) → 𝕜} (hψ0 : ψ ≠ 0)
    (hperf : ∀ S : Finset ι, 2 * S.card ≤ Fintype.card ι →
      ∃ c : 𝕜, subsetMarginal S (rankOneDensity ψ) = c • 1) :
    Fintype.card ι ≤ 2 * (d ^ 2 - 1) := by
  have hterm_re (σ : ∀ i, α i) : ψ σ * star (ψ σ) = ((‖ψ σ‖ ^ 2 : ℝ) : 𝕜) := by
    rw [RCLike.star_def, RCLike.mul_conj]; norm_cast
  let t : ℝ := ∑ σ : ∀ i, α i, ‖ψ σ‖ ^ 2
  have ht_pos : 0 < t := by
    obtain ⟨σ₀, hσ₀⟩ : ∃ σ₀, ψ σ₀ ≠ 0 := by
      by_contra h; push Not at h; exact hψ0 (funext h)
    exact Finset.sum_pos' (fun σ _ ↦ sq_nonneg _)
      ⟨σ₀, Finset.mem_univ σ₀, sq_pos_of_pos (norm_pos_iff.mpr hσ₀)⟩
  let s : ℝ := Real.sqrt t
  have hs_pos : 0 < s := Real.sqrt_pos.mpr ht_pos
  have hs_sq : s ^ 2 = t := Real.sq_sqrt ht_pos.le
  let φ : (∀ i, α i) → 𝕜 := fun σ ↦ (s⁻¹ : 𝕜) * ψ σ
  have hφ_norm : ∑ σ : ∀ i, α i, φ σ * star (φ σ) = 1 := by
    have hconj : star (s⁻¹ : 𝕜) = (s⁻¹ : 𝕜) := by simp
    calc ∑ σ : ∀ i, α i, φ σ * star (φ σ)
        = ∑ σ : ∀ i, α i, ((s⁻¹ * s⁻¹ : ℝ) : 𝕜) * (ψ σ * star (ψ σ)) :=
          Finset.sum_congr rfl fun σ _ ↦ by simp only [φ, star_mul, hconj]; push_cast; ring
      _ = ((s⁻¹ * s⁻¹ : ℝ) : 𝕜) * ∑ σ : ∀ i, α i, ψ σ * star (ψ σ) := (Finset.mul_sum _ _ _).symm
      _ = ((s⁻¹ * s⁻¹ : ℝ) : 𝕜) * (t : 𝕜) := by simp_rw [hterm_re]; dsimp [t]; push_cast; rfl
      _ = 1 := by norm_cast; field_simp [hs_pos.ne']; linarith [hs_sq]
  have hφ_ame : IsPureAMEState φ := by
    refine ⟨hφ_norm, fun S hS ↦ ?_⟩
    obtain ⟨c, hc⟩ := hperf S hS
    have hdens : rankOneDensity φ = ((s ^ 2 : ℝ)⁻¹ : 𝕜) • rankOneDensity ψ := by
      ext σ τ
      have hconj : star (s⁻¹ : 𝕜) = (s⁻¹ : 𝕜) := by simp
      simp only [rankOneDensity_apply, φ, star_mul, hconj, Matrix.smul_apply, smul_eq_mul]
      push_cast; ring
    rw [hdens, subsetMarginal_smul, hc, smul_smul]
    have htr : ((subsetMarginal S (rankOneDensity φ)).trace) = 1 := by
      rw [trace_subsetMarginal, trace_rankOneDensity, hφ_norm]
    have htr' :
        ((((s ^ 2 : ℝ)⁻¹ : 𝕜) * c) •
            (1 : Matrix (∀ i : S, α i) (∀ i : S, α i) 𝕜)).trace =
          (((s ^ 2 : ℝ)⁻¹ : 𝕜) * c) * ∏ i ∈ S, (Fintype.card (α i) : 𝕜) := by
      rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_pi, smul_eq_mul]
      have hprod : (∏ i : S, Fintype.card (α i.val) : 𝕜) =
          ∏ i ∈ S, (Fintype.card (α i) : 𝕜) := by simp [hcard, Finset.prod_const]
      rw [← hprod]; push_cast; rfl
    have hceq : (((s ^ 2 : ℝ)⁻¹ : 𝕜) * c) * ∏ i ∈ S, (Fintype.card (α i) : 𝕜) = 1 := by
      rw [← htr', ← smul_smul, ← hc, ← subsetMarginal_smul, ← hdens, htr]
    rw [eq_inv_of_mul_eq_one_left hceq]
  exact scottBound_even hd hcard heven hφ_ame

private lemma subsetMarginal_empty_rankOneDensity {ψ : (∀ i, α i) → 𝕜}
    (hnorm : ∑ σ : ∀ i, α i, ψ σ * star (ψ σ) = 1) :
    subsetMarginal (∅ : Finset ι) (rankOneDensity ψ) = 1 := by
  ext p q
  have hpq : p = q := Subsingleton.elim p q
  subst hpq
  simp only [Matrix.one_apply_eq, subsetMarginal_apply]
  let φ : (∀ i : {i : ι // i ∉ (∅ : Finset ι)}, α i) ≃ (∀ i : ι, α i) :=
    { toFun c i := c ⟨i, Finset.notMem_empty i⟩
      invFun σ i := σ i.val
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [← Equiv.sum_comp φ.symm]
  have hσ (σ : ∀ i, α i) :
      (Equiv.piEquivPiSubtypeProd (fun i : ι ↦ i ∈ (∅ : Finset ι)) α).symm (p, φ.symm σ) =
        σ := by
    ext i; simp [φ]
  simp only [rankOneDensity_apply, hσ]
  exact hnorm

/-- Explicit non-vacuity witness for `d = 2, n = 2`: the qubit Bell state
`(|00⟩ + |11⟩) / √2` is an `IsPureAMEState` across `Fin 2`. -/
theorem exists_isPureAMEState_qubit_two :
    ∃ ψ : (Fin 2 → Fin 2) → 𝕜, IsPureAMEState ψ := by
  let a : 𝕜 := ((Real.sqrt 2 : ℝ)⁻¹ : 𝕜)
  let ψ : (Fin 2 → Fin 2) → 𝕜 := fun σ ↦ if σ 0 = σ 1 then a else 0
  have ha_star : star a = a := by simp [a]
  have ha_sq : a * star a = (2 : 𝕜)⁻¹ := by
    rw [ha_star]; dsimp [a]
    rw [← mul_inv, ← RCLike.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    push_cast; rfl
  have hnorm : ∑ σ : Fin 2 → Fin 2, ψ σ * star (ψ σ) = 1 := by
    let e : (Fin 2 → Fin 2) ≃ Fin 2 × Fin 2 :=
      { toFun σ := (σ 0, σ 1)
        invFun p i := if i = 0 then p.1 else p.2
        left_inv σ := by ext k; fin_cases k <;> rfl
        right_inv _ := rfl }
    have hval (i j : Fin 2) :
        ψ (e.symm (i, j)) * star (ψ (e.symm (i, j))) = if i = j then (2 : 𝕜)⁻¹ else 0 := by
      fin_cases i <;> fin_cases j <;>
        simp only [ψ, e, Equiv.coe_fn_symm_mk, Fin.zero_eta, Fin.mk_one, Fin.isValue,
          ↓reduceIte, zero_ne_one, one_ne_zero, star_zero, mul_zero, ha_sq]
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    simp_rw [hval]
    norm_num [Fin.sum_univ_two]
  refine ⟨ψ, hnorm, fun S hS ↦ ?_⟩
  have hScard : S.card = 0 ∨ S.card = 1 := by
    have : 2 * S.card ≤ 2 := by simpa [Fintype.card_fin] using hS
    omega
  rcases hScard with h0 | h1
  · rw [Finset.card_eq_zero.mp h0, subsetMarginal_empty_rankOneDensity hnorm]; simp
  · obtain ⟨i₀, rfl⟩ := Finset.card_eq_one.mp h1
    ext p q
    simp only [Finset.prod_singleton, Fintype.card_fin, Nat.cast_ofNat, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, subsetMarginal_apply]
    let j₀ : Fin 2 := if i₀ = 0 then 1 else 0
    have hij : j₀ ≠ i₀ := by fin_cases i₀ <;> simp [j₀]
    let φ : (∀ i : {i : Fin 2 // i ∉ ({i₀} : Finset (Fin 2))}, Fin 2) ≃ Fin 2 :=
      { toFun c := c ⟨j₀, Finset.mem_singleton.not.mpr hij⟩
        invFun x k := if h : k.val = j₀ then x else
          False.elim (by fin_cases i₀ <;> fin_cases k <;> simp_all [j₀])
        left_inv c := by
          ext ⟨k, hk⟩
          have hkj : k = j₀ := by fin_cases i₀ <;> fin_cases k <;> simp_all [j₀]
          subst hkj; simp
        right_inv x := by simp }
    rw [← Equiv.sum_comp φ.symm]
    simp only [Fin.sum_univ_two, rankOneDensity_apply]
    have hval (r : ∀ i : ({i₀} : Finset (Fin 2)), Fin 2) (x : Fin 2) :
        ψ ((Equiv.piEquivPiSubtypeProd (fun i : Fin 2 ↦ i ∈ ({i₀} : Finset (Fin 2)))
            (fun _ ↦ Fin 2)).symm (r, φ.symm x)) =
          if r ⟨i₀, Finset.mem_singleton_self i₀⟩ = x then a else 0 := by
      have hi_eq :
          (Equiv.piEquivPiSubtypeProd (fun i : Fin 2 ↦ i ∈ ({i₀} : Finset (Fin 2)))
            (fun _ ↦ Fin 2)).symm (r, φ.symm x) i₀ =
            r ⟨i₀, Finset.mem_singleton_self i₀⟩ := by simp
      have hj_eq :
          (Equiv.piEquivPiSubtypeProd (fun i : Fin 2 ↦ i ∈ ({i₀} : Finset (Fin 2)))
            (fun _ ↦ Fin 2)).symm (r, φ.symm x) j₀ = x := by
        simp [Finset.mem_singleton.not.mpr hij, φ]
      dsimp [ψ]
      by_cases hi0 : i₀ = 0
      · have hj1 : j₀ = 1 := ite_pos' hi0 1 0
        rw [← hi0, ← hj1, hi_eq, hj_eq]
      · have hi1 : i₀ = 1 := by omega
        have hj0 : j₀ = 0 := ite_neg' hi0 1 0
        rw [← hi1, ← hj0, hi_eq, hj_eq]
        exact if_congr eq_comm rfl rfl
    rw [hval p 0, hval p 1, hval q 0, hval q 1]
    have hpq_iff : p = q ↔
        p ⟨i₀, Finset.mem_singleton_self i₀⟩ = q ⟨i₀, Finset.mem_singleton_self i₀⟩ :=
      ⟨fun h ↦ h ▸ rfl, fun h ↦ by
        funext ⟨k, hk⟩; obtain rfl := Finset.mem_singleton.mp hk; exact h⟩
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    by_cases hpq : p = q
    · rw [ite_pos' hpq]
      by_cases hp0 : p ⟨i₀, Finset.mem_singleton_self i₀⟩ = 0
      · have hq0 : q ⟨i₀, Finset.mem_singleton_self i₀⟩ = 0 := (hpq_iff.mp hpq) ▸ hp0
        simp only [hp0, hq0, ↓reduceIte, h01, star_zero, mul_zero, add_zero]; exact ha_sq
      · have hp1 : p ⟨i₀, Finset.mem_singleton_self i₀⟩ = 1 := by omega
        have hq1 : q ⟨i₀, Finset.mem_singleton_self i₀⟩ = 1 := (hpq_iff.mp hpq) ▸ hp1
        simp only [hp1, hq1, ↓reduceIte, h10, star_zero, mul_zero, zero_add]; exact ha_sq
    · rw [ite_neg' hpq]
      by_cases hp0 : p ⟨i₀, Finset.mem_singleton_self i₀⟩ = 0
      · have hq1 : q ⟨i₀, Finset.mem_singleton_self i₀⟩ = 1 := by
          have : q ⟨i₀, Finset.mem_singleton_self i₀⟩ ≠ 0 :=
            fun h ↦ hpq (hpq_iff.mpr (hp0.trans h.symm)); omega
        simp [hp0, hq1]
      · have hp1 : p ⟨i₀, Finset.mem_singleton_self i₀⟩ = 1 := by omega
        have hq0 : q ⟨i₀, Finset.mem_singleton_self i₀⟩ = 0 := by
          have : q ⟨i₀, Finset.mem_singleton_self i₀⟩ ≠ 1 :=
            fun h ↦ hpq (hpq_iff.mpr (hp1.trans h.symm)); omega
        simp [hp1, hq0]

private def fin4Vec {β : Type*} (a b c d : β) : Fin 4 → β
  | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c | ⟨3, _⟩ => d

private lemma existsUnique_zmod3_codeword_of_pair (i j : Fin 4) (hij : i < j) (u v : ZMod 3) :
    ∃! σ : Fin 4 → ZMod 3, σ i = u ∧ σ j = v ∧ σ 2 = σ 0 + σ 1 ∧ σ 3 = σ 0 + 2 * σ 1 := by
  have h2m2 : ∀ x : ZMod 3, 2 * (2 * x) = x := fun x ↦ by
    calc 2 * (2 * x) = (4 : ZMod 3) * x := by ring
      _ = x := by rw [show (4 : ZMod 3) = 1 by decide, one_mul]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hij ⊢ <;>
    (try exact False.elim (absurd hij (by decide)))
  · refine ⟨fin4Vec u v (u + v) (u + 2 * v), ⟨rfl, rfl, rfl, rfl⟩, fun σ ⟨h0, h1, h2, h3'⟩ ↦ ?_⟩
    ext k; fin_cases k <;> simp [fin4Vec, h0, h1, h2, h3']
  · refine ⟨fin4Vec u (v - u) v (u + 2 * (v - u)),
      ⟨rfl, rfl, by change v = u + (v - u); ring, rfl⟩, fun σ ⟨h0, h2, heq2, heq3⟩ ↦ ?_⟩
    have h1 : σ 1 = v - u := by linear_combination -heq2 + h2 - h0
    ext k; fin_cases k <;> simp [fin4Vec, h0, h1, h2, heq3]
  · refine ⟨fin4Vec u (2 * (v - u)) (u + 2 * (v - u)) v,
      ⟨rfl, rfl, rfl, by change v = u + 2 * (2 * (v - u)); rw [h2m2]; ring⟩,
      fun σ ⟨h0, h3', heq2, heq3⟩ ↦ ?_⟩
    have h2s : 2 * σ 1 = v - u := by linear_combination -heq3 + h3' - h0
    have h1 : σ 1 = 2 * (v - u) := by rw [← h2m2 (σ 1), h2s]
    ext k; fin_cases k <;> simp [fin4Vec, h0, h1, heq2, h3']
  · refine ⟨fin4Vec (v - u) u v ((v - u) + 2 * u),
      ⟨rfl, rfl, by change v = (v - u) + u; ring, rfl⟩, fun σ ⟨h1, h2, heq2, heq3⟩ ↦ ?_⟩
    have h0 : σ 0 = v - u := by linear_combination -heq2 + h2 - h1
    ext k; fin_cases k <;> simp [fin4Vec, h0, h1, h2, heq3]
  · refine ⟨fin4Vec (v - 2 * u) u ((v - 2 * u) + u) v,
      ⟨rfl, rfl, rfl, by change v = (v - 2 * u) + 2 * u; ring⟩, fun σ ⟨h1, h3', heq2, heq3⟩ ↦ ?_⟩
    have h0 : σ 0 = v - 2 * u := by linear_combination -heq3 + h3' - 2 * h1
    ext k; fin_cases k <;> simp [fin4Vec, h0, h1, heq2, h3']
  · refine ⟨fin4Vec (2 * u - v) (v - u) u v,
      ⟨rfl, rfl, by change u = (2 * u - v) + (v - u); ring,
        by change v = (2 * u - v) + 2 * (v - u); ring⟩, fun σ ⟨h2, h3', heq2, heq3⟩ ↦ ?_⟩
    have h1 : σ 1 = v - u := by linear_combination -heq3 + h3' + heq2 - h2
    have h0 : σ 0 = 2 * u - v := by linear_combination -heq2 + h2 - h1
    ext k; fin_cases k <;> simp [fin4Vec, h0, h1, h2, h3']

private lemma existsUnique_zmod3_codeword_of_ne {i j : Fin 4} (hij : i ≠ j) (u v : ZMod 3) :
    ∃! σ : Fin 4 → ZMod 3, σ i = u ∧ σ j = v ∧ σ 2 = σ 0 + σ 1 ∧ σ 3 = σ 0 + 2 * σ 1 := by
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact existsUnique_zmod3_codeword_of_pair i j hlt u v
  · exact False.elim (hij heq)
  · simpa only [and_left_comm] using existsUnique_zmod3_codeword_of_pair j i hgt v u

/-- Explicit qutrit witness (`d = 3, n = 4`): the 4-qutrit `AME(4, 3)` state defined by the
`ZMod 3` MDS code `[u, v, u + v, u + 2v]` is an `IsPureAMEState` across `Fin 4`. -/
theorem exists_isPureAMEState_qutrit_four :
    ∃ ψ : (Fin 4 → ZMod 3) → 𝕜, IsPureAMEState ψ := by
  let a : 𝕜 := (3 : 𝕜)⁻¹
  let ψ : (Fin 4 → ZMod 3) → 𝕜 :=
    fun σ ↦ if σ 2 = σ 0 + σ 1 ∧ σ 3 = σ 0 + 2 * σ 1 then a else 0
  have ha_sq : a * star a = (9 : 𝕜)⁻¹ := by
    have hst : star a = a := by simp [a]
    rw [hst]; dsimp [a]; rw [← mul_inv]; norm_num
  have hnorm : ∑ σ : Fin 4 → ZMod 3, ψ σ * star (ψ σ) = 1 := by
    let e : (Fin 4 → ZMod 3) ≃ ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 :=
      { toFun σ := (σ 0, σ 1, σ 2, σ 3)
        invFun p := fin4Vec p.1 p.2.1 p.2.2.1 p.2.2.2
        left_inv σ := by ext k; fin_cases k <;> rfl
        right_inv _ := rfl }
    have he_apply (p : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3) :
        e.symm p = fin4Vec p.1 p.2.1 p.2.2.1 p.2.2.2 := rfl
    rw [← Equiv.sum_comp e.symm]
    simp_rw [Fintype.sum_prod_type]
    have hinner (x₀ x₁ : ZMod 3) :
        (∑ x₂ : ZMod 3, ∑ x₃ : ZMod 3,
          ψ (e.symm (x₀, x₁, x₂, x₃)) * star (ψ (e.symm (x₀, x₁, x₂, x₃)))) = (9 : 𝕜)⁻¹ := by
      have hsub (x₂ x₃ : ZMod 3) :
          ψ (e.symm (x₀, x₁, x₂, x₃)) * star (ψ (e.symm (x₀, x₁, x₂, x₃))) =
            if x₂ = x₀ + x₁ then (if x₃ = x₀ + 2 * x₁ then (9 : 𝕜)⁻¹ else 0) else 0 := by
        rw [he_apply]; dsimp only [ψ]
        by_cases h2 : x₂ = x₀ + x₁ <;> by_cases h3 : x₃ = x₀ + 2 * x₁ <;>
          simp only [h2, h3, fin4Vec, and_self, and_false, false_and, ↓reduceIte, star_zero,
            mul_zero, ha_sq]
      simp_rw [hsub]
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    norm_num
  refine ⟨ψ, hnorm, fun S hS ↦ ?_⟩
  have hScard : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by
    have : 2 * S.card ≤ 4 := by simpa [Fintype.card_fin] using hS
    omega
  rcases hScard with h0 | h1 | h2
  · rw [Finset.card_eq_zero.mp h0, subsetMarginal_empty_rankOneDensity hnorm]; simp
  · obtain ⟨i₀, rfl⟩ := Finset.card_eq_one.mp h1
    ext p q
    simp only [Finset.prod_singleton, ZMod.card, Nat.cast_ofNat, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, subsetMarginal_apply]
    let j₀ : Fin 4 := if i₀ = 0 then 1 else 0
    have hij_ne : j₀ ≠ i₀ := by fin_cases i₀ <;> simp [j₀]
    let u₀ : ZMod 3 := p ⟨i₀, Finset.mem_singleton_self i₀⟩
    let v₀ : ZMod 3 := q ⟨i₀, Finset.mem_singleton_self i₀⟩
    by_cases hpq : p = q
    · subst hpq
      simp only [↓reduceIte]
      let f (c : ∀ i : {i : Fin 4 // i ∉ ({i₀} : Finset (Fin 4))}, ZMod 3) :=
        (Equiv.piEquivPiSubtypeProd (fun i : Fin 4 ↦ i ∈ ({i₀} : Finset (Fin 4)))
          (fun _ ↦ ZMod 3)).symm (p, c)
      have hpair (v : ZMod 3) := existsUnique_zmod3_codeword_of_ne hij_ne.symm u₀ v
      let g : ZMod 3 → ∀ i : {i : Fin 4 // i ∉ ({i₀} : Finset (Fin 4))}, ZMod 3 :=
        fun v i ↦ (hpair v).choose i.val
      have hg_f (v : ZMod 3) : f (g v) = (hpair v).choose := by
        ext k
        by_cases hk : k = i₀
        · subst hk; simp [f, u₀, (hpair v).choose_spec.1.1]
        · simp [f, g, hk]
      have hg_inj : Function.Injective g := fun v₁ v₂ hv ↦ by
        have hjmem : j₀ ∉ ({i₀} : Finset (Fin 4)) := Finset.mem_singleton.not.mpr hij_ne
        exact (hpair v₁).choose_spec.1.2.1.symm.trans
          ((congrFun hv ⟨j₀, hjmem⟩).trans (hpair v₂).choose_spec.1.2.1)
      have hsum_eq :
          (∑ c : ∀ i : {i : Fin 4 // i ∉ ({i₀} : Finset (Fin 4))}, ZMod 3,
              rankOneDensity ψ (f c) (f c)) =
            ∑ v : ZMod 3, rankOneDensity ψ (f (g v)) (f (g v)) := by
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image g))]
        · exact Finset.sum_image fun _ _ _ _ h ↦ hg_inj h
        · intro c _ hc_not
          simp only [rankOneDensity_apply, ψ]
          split_ifs with hcw
          · exfalso; apply hc_not
            refine Finset.mem_image.mpr ⟨f c j₀, Finset.mem_univ _, ?_⟩
            have huniq := (hpair (f c j₀)).unique (hpair (f c j₀)).choose_spec.1
              ⟨by simp [f, u₀], rfl, hcw.1, hcw.2⟩
            ext ⟨k, hk⟩
            have hfk : f c k = c ⟨k, hk⟩ := by simp [f, Finset.mem_singleton.not.mp hk]
            simpa [g, hfk] using congrFun huniq k
          · simp
      change (∑ c, rankOneDensity ψ (f c) (f c)) = (3 : 𝕜)⁻¹
      rw [hsum_eq]
      have hterm (v : ZMod 3) : rankOneDensity ψ (f (g v)) (f (g v)) = (9 : 𝕜)⁻¹ := by
        have hcw := (hpair v).choose_spec.1
        rw [rankOneDensity_apply, hg_f]; dsimp only [ψ]
        simp only [hcw.2.2.1, hcw.2.2.2, and_self, ↓reduceIte, ha_sq]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]; norm_num
    · simp only [hpq, ↓reduceIte]
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      have hu_ne : u₀ ≠ v₀ := fun h ↦ hpq (by
        ext ⟨k, hk⟩; obtain rfl := Finset.mem_singleton.mp hk; exact h)
      let σp := (Equiv.piEquivPiSubtypeProd
        (fun i : Fin 4 ↦ i ∈ ({i₀} : Finset (Fin 4))) (fun _ ↦ ZMod 3)).symm (p, c)
      let σq := (Equiv.piEquivPiSubtypeProd
        (fun i : Fin 4 ↦ i ∈ ({i₀} : Finset (Fin 4))) (fun _ ↦ ZMod 3)).symm (q, c)
      change (if σp 2 = σp 0 + σp 1 ∧ σp 3 = σp 0 + 2 * σp 1 then a else 0) *
        star (if σq 2 = σq 0 + σq 1 ∧ σq 3 = σq 0 + 2 * σq 1 then a else 0) = 0
      split_ifs with hp hq
      · exfalso
        have hpq_all (k : Fin 4) (hk : k ≠ i₀) : σp k = σq k := by
          simp [σp, σq, Finset.mem_singleton.not.mpr hk]
        let k₁ : Fin 4 := if i₀ = 0 then 1 else 0
        let k₂ : Fin 4 := if i₀ = 2 then 3 else 2
        have hk1 : k₁ ≠ i₀ := by fin_cases i₀ <;> decide
        have hk2 : k₂ ≠ i₀ := by fin_cases i₀ <;> decide
        have hk12 : k₁ ≠ k₂ := by fin_cases i₀ <;> decide
        obtain ⟨_, _, huniq⟩ := existsUnique_zmod3_codeword_of_ne hk12 (σp k₁) (σp k₂)
        have hσpq : σp = σq :=
          (huniq σp ⟨rfl, rfl, hp.1, hp.2⟩).trans
            (huniq σq ⟨(hpq_all k₁ hk1).symm, (hpq_all k₂ hk2).symm, hq.1, hq.2⟩).symm
        exact hu_ne ((by simp [σp, u₀] : u₀ = σp i₀).trans
          ((congrFun hσpq i₀).trans (by simp [σq, v₀])))
      all_goals simp
  · obtain ⟨i₀, j₀, hij_ne, rfl⟩ := Finset.card_eq_two.mp h2
    ext p q
    simp only [Finset.prod_pair hij_ne, ZMod.card, Nat.cast_ofNat, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, subsetMarginal_apply]
    rw [show (3 : 𝕜) * 3 = 9 by norm_num]
    have hiS : i₀ ∈ ({i₀, j₀} : Finset (Fin 4)) := Finset.mem_insert_self i₀ _
    have hjS : j₀ ∈ ({i₀, j₀} : Finset (Fin 4)) :=
      Finset.mem_insert_of_mem (Finset.mem_singleton_self j₀)
    have hpair := existsUnique_zmod3_codeword_of_ne hij_ne
    by_cases hpq : p = q
    · subst hpq
      simp only [↓reduceIte]
      obtain ⟨σ₀, hσ₀, huniq⟩ := hpair (p ⟨i₀, hiS⟩) (p ⟨j₀, hjS⟩)
      let c₀ : ∀ k : {k : Fin 4 // k ∉ ({i₀, j₀} : Finset (Fin 4))}, ZMod 3 := fun k ↦ σ₀ k.val
      rw [Finset.sum_eq_single c₀]
      · have heqσ : (Equiv.piEquivPiSubtypeProd
            (fun i : Fin 4 ↦ i ∈ ({i₀, j₀} : Finset (Fin 4))) (fun _ ↦ ZMod 3)).symm
            (p, c₀) = σ₀ := by
          ext k
          by_cases hk : k ∈ ({i₀, j₀} : Finset (Fin 4))
          · rcases Finset.mem_insert.mp hk with rfl | hkj
            · simp [hσ₀.1]
            · obtain rfl : k = j₀ := Finset.mem_singleton.mp hkj
              simp [hσ₀.2.1]
          · simp [c₀, hk]
        rw [rankOneDensity_apply, heqσ]
        dsimp only [ψ]
        simp only [hσ₀.2.2.1, hσ₀.2.2.2, and_self, ↓reduceIte, ha_sq]
      · intro c _ hcne
        simp only [rankOneDensity_apply, ψ]
        split_ifs with hcw
        · exfalso; apply hcne
          let σ := (Equiv.piEquivPiSubtypeProd
            (fun i : Fin 4 ↦ i ∈ ({i₀, j₀} : Finset (Fin 4))) (fun _ ↦ ZMod 3)).symm (p, c)
          have hσ_eq : σ = σ₀ := huniq σ ⟨by simp [σ], by simp [σ], hcw.1, hcw.2⟩
          ext ⟨k, hk⟩
          simpa [σ, hk, c₀] using congrFun hσ_eq k
        · simp
      · intro hc0; exact False.elim (hc0 (Finset.mem_univ _))
    · simp only [hpq, ↓reduceIte]
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      simp only [rankOneDensity_apply, ψ]
      split_ifs with hcp hcq
      · exfalso
        let σp := (Equiv.piEquivPiSubtypeProd
          (fun i : Fin 4 ↦ i ∈ ({i₀, j₀} : Finset (Fin 4))) (fun _ ↦ ZMod 3)).symm (p, c)
        let σq := (Equiv.piEquivPiSubtypeProd
          (fun i : Fin 4 ↦ i ∈ ({i₀, j₀} : Finset (Fin 4))) (fun _ ↦ ZMod 3)).symm (q, c)
        apply hpq
        have hcomp : ∀ k ∉ ({i₀, j₀} : Finset (Fin 4)), σp k = σq k := fun k hk ↦ by
          simp [σp, σq, hk]
        obtain ⟨k₁, k₂, hk12, hcompl_eq⟩ := Finset.card_eq_two.mp
          (show ({i₀, j₀}ᶜ : Finset (Fin 4)).card = 2 by
            rw [Finset.card_compl, Fintype.card_fin, Finset.card_pair hij_ne])
        have hk1_mem : k₁ ∉ ({i₀, j₀} : Finset (Fin 4)) := by
          rw [← Finset.mem_compl, hcompl_eq]; exact Finset.mem_insert_self _ _
        have hk2_mem : k₂ ∉ ({i₀, j₀} : Finset (Fin 4)) := by
          rw [← Finset.mem_compl, hcompl_eq]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        have hσpq : σp = σq := by
          obtain ⟨σ₀, _, huniq⟩ := existsUnique_zmod3_codeword_of_ne hk12 (σp k₁) (σp k₂)
          have hp_eq := huniq σp ⟨rfl, rfl, hcp.1, hcp.2⟩
          have hq_eq := huniq σq ⟨(hcomp k₁ hk1_mem).symm, (hcomp k₂ hk2_mem).symm, hcq.1, hcq.2⟩
          exact hp_eq.trans hq_eq.symm
        ext ⟨i, hi⟩
        simpa [σp, σq, hi] using congrFun hσpq i
      all_goals simp

end ScottBound

end Matrix
