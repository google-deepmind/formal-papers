/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import PaperLib.Computability.QueryComplexity.ValueSpectralAdversary

import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generalized Search Functions and Spectral Adversary Composition

This module develops generalized search functions, uniform adversary optimality via the
automorphism principle, tile distinguisher reductions, and the spectral adversary composition
theorem over arbitrary finite alphabets, proved under standard Lean axioms:

1. **Generalized search functions and uniform adversary optimality**:
   - `PaperLib.Quantum.GeneralizedSearch`: functions `g : S_g → Ω` whose instances are uniquely
     labeled by `(σ, j) ∈ Ω × Var` such that coordinate equality depends only on `j₁, j₂` and
     whether `σ₁ = σ₂`.
   - `PaperLib.Quantum.uniformAdversaryMatrix` and
     `PaperLib.Quantum.GeneralizedSearch.uniformSpectralAdversary`: uniform adversary matrices
     `(J_Ω - I_Ω) ⊗ A` and the automorphism optimality theorem `SA^U(g) = SA(g)`
     (`PaperLib.Quantum.GeneralizedSearch.uniformSpectralAdversary_eq`).
   - `PaperLib.Quantum.GeneralizedSearch.tileDistinguisher` and
     `PaperLib.Quantum.GeneralizedSearch.opNorm_uniformAdversaryMatrix_div_eq_tile`: reduction of
     uniform adversary ratios to tile distinguisher matrices `D^A_i`.
2. **Composition with generalized search functions**:
   - `PaperLib.Quantum.compositionAdversaryMatrix`,
     `PaperLib.Quantum.opNorm_compositionAdversaryMatrix`,
     `PaperLib.Quantum.opNorm_compositionAdversaryMatrix_hadamard`, and
     `PaperLib.Quantum.le_indexedSpectralAdversary_comp`: exact spectral norm identities for block
     composition adversary matrices and the composition lower bound
     `SA(f) * min_p SA(g_p) ≤ SA(f ∘ (g_p)_p)`.

## Main definitions

* `PaperLib.Quantum.GeneralizedSearch`, `PaperLib.Quantum.uniformAdversaryMatrix`,
  `PaperLib.Quantum.GeneralizedSearch.uniformSpectralAdversary`,
  `PaperLib.Quantum.GeneralizedSearch.tileDistinguisher`,
  `PaperLib.Quantum.GeneralizedSearch.maxTileDistinguisherNorm`.
* `PaperLib.Quantum.compVal`, `PaperLib.Quantum.compFun`, `PaperLib.Quantum.compositionBlock`,
  `PaperLib.Quantum.compositionAdversaryMatrix`.

## Main results

* `PaperLib.Quantum.GeneralizedSearch.uniformSpectralAdversary_eq`,
  `PaperLib.Quantum.GeneralizedSearch.opNorm_uniformAdversaryMatrix_div_eq_tile`,
  `PaperLib.Quantum.GeneralizedSearch.le_spectralAdversary_of_tile`.
* `PaperLib.Quantum.opNorm_compositionAdversaryMatrix`,
  `PaperLib.Quantum.opNorm_compositionAdversaryMatrix_hadamard`,
  `PaperLib.Quantum.le_indexedSpectralAdversary_comp`.

## References

* P. Høyer, T. Lee, and R. Špalek, *Tight adversary bounds for composite functions*,
  arXiv:quant-ph/0509067 (2006).
* P. Høyer, T. Lee, and R. Špalek, *Negative weights make adversaries stronger*, in *Proc. 39th
  Annual ACM Symposium on Theory of Computing (STOC)* (2007), 526–535,
  doi:10.1145/1250790.1250867.

## Tags

quantum query complexity, spectral adversary, generalized search, function composition
-/

public section
open Finset Function Matrix PaperLib.Matrix
open scoped Matrix Kronecker RealInnerProductSpace
namespace PaperLib.Quantum
private theorem real_norm_sq_eq {κ : Type*} [Fintype κ] (u : EuclideanSpace ℝ κ) :
    ‖u‖ ^ 2 = ∑ x, u.ofLp x ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
private theorem norm_le_one_iff_sum_sq_le_one {κ : Type*} [Fintype κ] (u : EuclideanSpace ℝ κ) :
    ‖u‖ ≤ 1 ↔ ∑ x, u.ofLp x ^ 2 ≤ 1 := by
  rw [← real_norm_sq_eq u]
  exact ⟨fun h ↦ by nlinarith [norm_nonneg u], fun h ↦ by nlinarith [norm_nonneg u]⟩
private theorem inner_toEuclideanCLM {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix κ κ ℝ) (u v : EuclideanSpace ℝ κ) :
    inner ℝ u (toEuclideanCLM (𝕜 := ℝ) A v) = dotProduct u.ofLp (A.mulVec v.ofLp) := by
  rw [PiLp.inner_apply]; simp only [dotProduct, RCLike.inner_apply, conj_trivial]
  exact sum_congr rfl fun x _ ↦ mul_comm _ _
private theorem opNorm_toEuclideanCLM_le_of_inner {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix κ κ ℝ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ u v : EuclideanSpace ℝ κ, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
      inner ℝ u (toEuclideanCLM (𝕜 := ℝ) A v) ≤ C) :
    ‖toEuclideanCLM (𝕜 := ℝ) A‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun v ↦ ?_
  set T := toEuclideanCLM (𝕜 := ℝ) A
  by_cases hv : v = 0; · subst hv; simp
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  by_cases hTv : T v = 0; · rw [hTv, norm_zero]; exact mul_nonneg hC hv_pos.le
  have hTv_pos : 0 < ‖T v‖ := norm_pos_iff.mpr hTv
  have hu : ‖‖T v‖⁻¹ • T v‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hTv_pos.le),
      inv_mul_cancel₀ hTv_pos.ne']
  have hv1 : ‖‖v‖⁻¹ • v‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hv_pos.le),
      inv_mul_cancel₀ hv_pos.ne']
  have hle := h _ _ hu hv1
  have heq : inner ℝ (‖T v‖⁻¹ • T v) (T (‖v‖⁻¹ • v)) = ‖T v‖ / ‖v‖ := by
    simp only [map_smul, inner_smul_left, inner_smul_right, conj_trivial,
      real_inner_self_eq_norm_sq]; field_simp [hTv_pos.ne', hv_pos.ne']
  rwa [heq, div_le_iff₀ hv_pos] at hle
private theorem abs_inner_toEuclideanCLM_le_opNorm {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix κ κ ℝ) {u v : EuclideanSpace ℝ κ} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    |inner ℝ u (toEuclideanCLM (𝕜 := ℝ) A v)| ≤ ‖toEuclideanCLM (𝕜 := ℝ) A‖ := by
  calc |inner ℝ u (toEuclideanCLM (𝕜 := ℝ) A v)|
      ≤ ‖u‖ * ‖toEuclideanCLM (𝕜 := ℝ) A v‖ := abs_real_inner_le_norm _ _
    _ ≤ 1 * (‖toEuclideanCLM (𝕜 := ℝ) A‖ * ‖v‖) :=
        mul_le_mul hu ((toEuclideanCLM (𝕜 := ℝ) A).le_opNorm v) (norm_nonneg _) zero_le_one
    _ ≤ 1 * (‖toEuclideanCLM (𝕜 := ℝ) A‖ * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv (norm_nonneg _)) zero_le_one
    _ = ‖toEuclideanCLM (𝕜 := ℝ) A‖ := by ring
private theorem isSymm_hadamard {κ : Type*} {A B : Matrix κ κ ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) : (A.hadamard B).IsSymm := by
  ext x y
  simp only [transpose_apply, hadamard_apply, hA.apply x y, hB.apply x y]
/-! ### 1. Generalized Search Functions and Uniform Adversary Optimality -/
/-- A **generalized search function** with query indices `ι`, input alphabet `Φ`, output alphabet
`Ω`, and variant index type `Var`: an injective family of instances `inst : Ω × Var → ι → Φ`
(with answer `g (inst (σ, j)) = σ`) such that coordinate agreement
`inst (σ₁, j₁) i = inst (σ₂, j₂) i` depends only on `j₁`, `j₂`, and whether `σ₁ = σ₂`. -/
@[ext]
structure GeneralizedSearch (ι Φ Ω Var : Type*) where
  /-- Injective instance map `(σ, j) ↦ s ∈ Φ^ι` for output `σ` and variant `j`. -/
  inst : Ω × Var → ι → Φ
  /-- Distinct `(σ, j)` pairs yield distinct input strings. -/
  inst_injective : Function.Injective inst
  /-- Coordinate agreement at `i` depends only on `j₁, j₂` and whether `σ₁ = σ₂`. -/
  coord_eq_iff : ∀ (i : ι) (σ₁ σ₂ τ₁ τ₂ : Ω) (j₁ j₂ : Var),
    (σ₁ = σ₂ ↔ τ₁ = τ₂) →
      (inst (σ₁, j₁) i = inst (σ₂, j₂) i ↔ inst (τ₁, j₁) i = inst (τ₂, j₂) i)
section GeneralizedSearchTheory
/-- The input domain `Set.range g.inst ⊆ (ι → Φ)` of a generalized search function `g`. -/
@[expose] def GeneralizedSearch.domain {ι Φ Ω Var : Type*} (g : GeneralizedSearch ι Φ Ω Var) :
    Set (ι → Φ) :=
  Set.range g.inst
/-- The spectral adversary bound `SA(g)` of a generalized search function `g`. -/
@[expose] noncomputable def GeneralizedSearch.spectralAdversary {ι Φ Ω Var : Type*}
    [Fintype ι] [DecidableEq Φ] [Fintype Ω] [DecidableEq Ω] [Fintype Var] [DecidableEq Var]
    (g : GeneralizedSearch ι Φ Ω Var) : ℝ :=
  indexedSpectralAdversary g.inst Prod.fst
/-- The **uniform adversary matrix** `(J_Ω - I_Ω) ⊗ₖ A` on `Ω × Var` generated by a tile
`A : Matrix Var Var ℝ`. -/
@[expose] def uniformAdversaryMatrix {Ω Var : Type*} [DecidableEq Ω] (A : Matrix Var Var ℝ) :
    Matrix (Ω × Var) (Ω × Var) ℝ :=
  offDiagOne Ω ⊗ₖ A
/-- Entrywise evaluation of `uniformAdversaryMatrix A`. -/
theorem uniformAdversaryMatrix_apply {Ω Var : Type*} [DecidableEq Ω] (A : Matrix Var Var ℝ)
    (x y : Ω × Var) :
    uniformAdversaryMatrix A x y = if x.1 ≠ y.1 then A x.2 y.2 else 0 := by
  simp only [uniformAdversaryMatrix, kroneckerMap_apply, offDiagOne_apply]
  split_ifs <;> ring
private theorem isSymm_uniformAdversaryMatrix {Ω Var : Type*} [DecidableEq Ω]
    {A : Matrix Var Var ℝ} (hAs : A.IsSymm) :
    (uniformAdversaryMatrix (Ω := Ω) A).IsSymm := by
  ext x y
  simp only [transpose_apply, uniformAdversaryMatrix_apply, ne_comm]
  split_ifs
  · exact hAs.apply x.2 y.2
  · rfl
private theorem uniformAdversaryMatrix_nonneg {Ω Var : Type*} [DecidableEq Ω]
    {A : Matrix Var Var ℝ} (hAn : ∀ a b, 0 ≤ A a b) (x y : Ω × Var) :
    0 ≤ uniformAdversaryMatrix (Ω := Ω) A x y := by
  rw [uniformAdversaryMatrix_apply]
  split_ifs
  · exact hAn x.2 y.2
  · exact le_rfl
private theorem isIndexedAdversary_uniformAdversaryMatrix {ι Φ Ω Var : Type*} [DecidableEq Ω]
    (g : GeneralizedSearch ι Φ Ω Var) (A : Matrix Var Var ℝ) :
    IsIndexedAdversary g.inst Prod.fst (uniformAdversaryMatrix (Ω := Ω) A) := by
  intro x y hne
  rw [uniformAdversaryMatrix_apply] at hne
  by_cases hσ : x.1 ≠ y.1
  · exact ⟨fun hval ↦ hσ (congrArg Prod.fst (g.inst_injective hval)), hσ⟩
  · simp [hσ] at hne
/-- The **uniform spectral adversary bound** `SA^U(g)`: supremum of `‖Γ_g‖ / max_i ‖Γ_g ⊙ D^g_i‖`
over uniform adversary matrices `Γ_g = (J_Ω - I_Ω) ⊗ₖ A` with symmetric nonnegative tile `A`. -/
noncomputable def GeneralizedSearch.uniformSpectralAdversary {ι Φ Ω Var : Type*}
    [Fintype ι] [DecidableEq Φ] [Fintype Ω] [DecidableEq Ω] [Fintype Var] [DecidableEq Var]
    (g : GeneralizedSearch ι Φ Ω Var) : ℝ :=
  sSup {r : ℝ | ∃ A : Matrix Var Var ℝ,
    A.IsSymm ∧ (∀ a b, 0 ≤ A a b) ∧
      r = ‖toEuclideanCLM (𝕜 := ℝ) (uniformAdversaryMatrix (Ω := Ω) A)‖ /
            maxDistinguisherNorm g.inst (uniformAdversaryMatrix (Ω := Ω) A)}
private theorem exists_perm_two_of_ne {Ω : Type*}
    {σ₁ σ₂ τ₁ τ₂ : Ω} (hσ : σ₁ ≠ σ₂) (hτ : τ₁ ≠ τ₂) :
    ∃ ρ : Equiv.Perm Ω, ρ σ₁ = τ₁ ∧ ρ σ₂ = τ₂ := by
  classical
  let ρ₁ := Equiv.swap σ₁ τ₁
  have h1 : ρ₁ σ₁ = τ₁ := Equiv.swap_apply_left σ₁ τ₁
  have h2_ne : ρ₁ σ₂ ≠ τ₁ := fun h ↦ hσ (ρ₁.injective (h1.trans h.symm))
  let ρ₂ := Equiv.swap (ρ₁ σ₂) τ₂
  refine ⟨ρ₂ * ρ₁, ?_, ?_⟩
  · simp only [Equiv.Perm.mul_apply, h1]
    exact Equiv.swap_apply_of_ne_of_ne h2_ne.symm hτ
  · simp only [Equiv.Perm.mul_apply, ρ₂, Equiv.swap_apply_left]
/-- **Automorphism optimality for generalized search functions**: `SA^U(g) = SA(g)`. -/
theorem GeneralizedSearch.uniformSpectralAdversary_eq {ι Φ Ω Var : Type*}
    [Fintype ι] [DecidableEq Φ] [Fintype Ω] [DecidableEq Ω] [Fintype Var] [DecidableEq Var]
    (g : GeneralizedSearch ι Φ Ω Var) :
    g.uniformSpectralAdversary = g.spectralAdversary := by
  have hbba : BddAbove {r : ℝ | ∃ A : Matrix Var Var ℝ,
      A.IsSymm ∧ (∀ a b, 0 ≤ A a b) ∧
        r = ‖toEuclideanCLM (𝕜 := ℝ) (uniformAdversaryMatrix (Ω := Ω) A)‖ /
              maxDistinguisherNorm g.inst (uniformAdversaryMatrix (Ω := Ω) A)} := by
    refine ⟨Fintype.card (Ω × Var), fun _ ⟨A, _, _, hr⟩ ↦ hr ▸ ?_⟩
    exact norm_div_maxDistinguisherNorm_le_card (isIndexedAdversary_uniformAdversaryMatrix g A)
  have hU_nn : 0 ≤ g.uniformSpectralAdversary :=
    Real.sSup_nonneg fun _ ⟨_, _, _, hr⟩ ↦
      hr ▸ div_nonneg (norm_nonneg _) (maxDistinguisherNorm_nonneg g.inst _)
  refine le_antisymm ?_ ?_
  · refine Real.sSup_le (fun _ ⟨A, hAs, hAn, hr⟩ ↦ hr ▸ ?_)
      (indexedSpectralAdversary_nonneg g.inst Prod.fst)
    exact le_indexedSpectralAdversary (isSymm_uniformAdversaryMatrix hAs)
      (uniformAdversaryMatrix_nonneg hAn) (isIndexedAdversary_uniformAdversaryMatrix g A)
  · rw [GeneralizedSearch.spectralAdversary, indexedSpectralAdversary_le_iff hU_nn]
    intro Γ hsym hnn hΓ
    by_cases hΩ : Nontrivial Ω
    · by_cases hVar : Nonempty Var
      · have : Nontrivial Ω := hΩ
        have : Nonempty Var := hVar
        obtain ⟨δ, hδ_norm, hδ_nn, _, hδ_eq⟩ := exists_unit_nonneg_inner_eq_opNorm hsym hnn
        let act (π : Equiv.Perm Ω) (x : Ω × Var) : Ω × Var := (π x.1, x.2)
        let hact_equiv (π : Equiv.Perm Ω) : (Ω × Var) ≃ (Ω × Var) :=
          π.prodCongr (Equiv.refl Var)
        let β (x : Ω × Var) : ℝ := √(∑ π : Equiv.Perm Ω, δ.ofLp (act π x) ^ 2)
        have hβ_nn (x : Ω × Var) : 0 ≤ β x := Real.sqrt_nonneg _
        have hβ_sq (x : Ω × Var) : β x ^ 2 = ∑ π : Equiv.Perm Ω, δ.ofLp (act π x) ^ 2 :=
          Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)
        have hδ_zero_of_β {x : Ω × Var} (h0 : β x = 0) (π : Equiv.Perm Ω) :
            δ.ofLp (act π x) = 0 := by
          have hsum0 : ∑ ρ : Equiv.Perm Ω, δ.ofLp (act ρ x) ^ 2 = 0 := by
            rw [← hβ_sq x, h0, zero_pow two_ne_zero]
          have hsq0 : δ.ofLp (act π x) ^ 2 = 0 :=
            le_antisymm ((single_le_sum (f := fun ρ : Equiv.Perm Ω ↦ δ.ofLp (act ρ x) ^ 2)
              (fun _ _ ↦ sq_nonneg _) (mem_univ π)).trans_eq hsum0) (sq_nonneg _)
          exact sq_eq_zero_iff.mp hsq0
        have hβ_perm (ρ : Equiv.Perm Ω) (x : Ω × Var) : β (act ρ x) = β x := by
          dsimp only [β]
          congr 1
          exact Fintype.sum_equiv (Equiv.mulRight ρ)
            (fun π ↦ δ.ofLp (act π (act ρ x)) ^ 2)
            (fun π ↦ δ.ofLp (act π x) ^ 2) fun _ ↦ rfl
        let Γ' : Matrix (Ω × Var) (Ω × Var) ℝ := of fun x y ↦
          if β x = 0 ∨ β y = 0 then 0
          else (∑ π : Equiv.Perm Ω,
            Γ (act π x) (act π y) * δ.ofLp (act π x) * δ.ofLp (act π y)) / (β x * β y)
        have hΓ'_perm (ρ : Equiv.Perm Ω) (x y : Ω × Var) :
            Γ' (act ρ x) (act ρ y) = Γ' x y := by
          simp only [Γ', of_apply, hβ_perm ρ x, hβ_perm ρ y]
          split_ifs
          · rfl
          · congr 1
            exact Fintype.sum_equiv (Equiv.mulRight ρ)
              (fun π ↦ Γ (act π (act ρ x)) (act π (act ρ y)) *
                δ.ofLp (act π (act ρ x)) * δ.ofLp (act π (act ρ y)))
              (fun π ↦ Γ (act π x) (act π y) * δ.ofLp (act π x) * δ.ofLp (act π y)) fun _ ↦ rfl
        have hΓ'_diag (σ : Ω) (a b : Var) : Γ' (σ, a) (σ, b) = 0 := by
          dsimp only [Γ', of_apply]
          split_ifs
          · rfl
          · have hsum0 : ∑ π : Equiv.Perm Ω,
                Γ (act π (σ, a)) (act π (σ, b)) *
                  δ.ofLp (act π (σ, a)) * δ.ofLp (act π (σ, b)) = 0 := by
              refine sum_eq_zero fun π _ ↦ ?_
              have h0' : Γ (act π (σ, a)) (act π (σ, b)) = 0 :=
                Classical.byContradiction fun hne ↦ (hΓ _ _ hne).2 rfl
              rw [h0', zero_mul, zero_mul]
            rw [hsum0, zero_div]
        obtain ⟨σ₁₀, σ₂₀, hσ₀⟩ := exists_pair_ne Ω
        let A : Matrix Var Var ℝ := of fun a b ↦ Γ' (σ₁₀, a) (σ₂₀, b)
        have hΓ'_eq_unif : Γ' = uniformAdversaryMatrix (Ω := Ω) A := by
          ext ⟨σ₁, a⟩ ⟨σ₂, b⟩
          rw [uniformAdversaryMatrix_apply]
          dsimp only
          by_cases hne : σ₁ ≠ σ₂
          · rw [ite_eq_left hne]
            dsimp only [A, of_apply]
            obtain ⟨ρ, hρ₁, hρ₂⟩ := exists_perm_two_of_ne hσ₀ hne
            have hact1 : act ρ (σ₁₀, a) = (σ₁, a) := Prod.ext hρ₁ rfl
            have hact2 : act ρ (σ₂₀, b) = (σ₂, b) := Prod.ext hρ₂ rfl
            rw [← hact1, ← hact2, hΓ'_perm ρ]
          · rw [ite_eq_right hne]
            push Not at hne
            subst hne
            exact hΓ'_diag σ₁ a b
        have hΓ'_sym : Γ'.IsSymm := by
          ext x y
          simp only [Γ', transpose_apply, of_apply]
          by_cases h0 : β x = 0 ∨ β y = 0
          · have h0' : β y = 0 ∨ β x = 0 := h0.symm
            simp [h0, h0']
          · have h0' : ¬(β y = 0 ∨ β x = 0) := fun h ↦ h0 h.symm
            simp only [h0, h0', ↓reduceIte, mul_comm (β y) (β x)]
            congr 1
            refine sum_congr rfl fun π _ ↦ ?_
            rw [hsym.apply (act π y) (act π x)]
            ring
        have hA_sym : A.IsSymm := by
          ext a b
          obtain ⟨ρ, hρ₁, hρ₂⟩ := exists_perm_two_of_ne hσ₀ hσ₀.symm
          have h1 : act ρ (σ₁₀, b) = (σ₂₀, b) := Prod.ext hρ₁ rfl
          have h2 : act ρ (σ₂₀, a) = (σ₁₀, a) := Prod.ext hρ₂ rfl
          calc
            Aᵀ a b = Γ' (σ₁₀, b) (σ₂₀, a) := rfl
            _ = Γ' (act ρ (σ₁₀, b)) (act ρ (σ₂₀, a)) := (hΓ'_perm ρ _ _).symm
            _ = Γ' (σ₂₀, b) (σ₁₀, a) := by rw [h1, h2]
            _ = Γ' (σ₁₀, a) (σ₂₀, b) := hΓ'_sym.apply (σ₁₀, a) (σ₂₀, b)
            _ = A a b := rfl
        have hA_nn : ∀ a b, 0 ≤ A a b := fun a b ↦ by
          dsimp only [A, of_apply, Γ']
          split_ifs
          · exact le_rfl
          · refine div_nonneg (sum_nonneg fun π _ ↦ ?_)
              (mul_nonneg (hβ_nn _) (hβ_nn _))
            exact mul_nonneg (mul_nonneg (hnn _ _) (hδ_nn _)) (hδ_nn _)
        -- Numerator bound: `‖Γ‖ ≤ ‖Γ'‖`
        let Gcard : ℝ := (Fintype.card (Equiv.Perm Ω) : ℝ)
        have hGcard_pos : 0 < Gcard := by dsimp only [Gcard]; positivity
        let uβ : EuclideanSpace ℝ (Ω × Var) := WithLp.toLp 2 fun x ↦ β x / √Gcard
        have huβ_norm : ‖uβ‖ ≤ 1 := by
          rw [norm_le_one_iff_sum_sq_le_one]
          have hsumβ : ∑ x : Ω × Var, β x ^ 2 = Gcard := by
            simp_rw [hβ_sq]
            rw [sum_comm]
            have hperm_norm : ∀ π : Equiv.Perm Ω,
                ∑ x : Ω × Var, δ.ofLp (act π x) ^ 2 = 1 := fun π ↦ by
              rw [Fintype.sum_equiv (hact_equiv π) (fun x ↦ δ.ofLp (act π x) ^ 2)
                (fun y ↦ δ.ofLp y ^ 2) (fun _ ↦ rfl),
                ← real_norm_sq_eq, hδ_norm, one_pow]
            simp only [hperm_norm, sum_const, card_univ, nsmul_eq_mul, mul_one, Gcard]
          calc
            ∑ x : Ω × Var, (β x / √Gcard) ^ 2
                = (∑ x : Ω × Var, β x ^ 2) / Gcard := by
                  rw [sum_div]
                  refine sum_congr rfl fun x _ ↦ ?_
                  rw [div_pow, Real.sq_sqrt hGcard_pos.le]
            _ = 1 := by rw [hsumβ, div_self hGcard_pos.ne']
            _ ≤ 1 := le_rfl
        have hnum_le : ‖toEuclideanCLM (𝕜 := ℝ) Γ‖ ≤ ‖toEuclideanCLM (𝕜 := ℝ) Γ'‖ := by
          have hterm_β (x y : Ω × Var) :
              β x * Γ' x y * β y =
                ∑ π : Equiv.Perm Ω,
                  Γ (act π x) (act π y) * δ.ofLp (act π x) * δ.ofLp (act π y) := by
            simp only [Γ', of_apply]
            split_ifs with h0
            · rcases h0 with hx0 | hy0
              · rw [hx0, zero_mul, zero_mul]
                symm
                exact sum_eq_zero fun π _ ↦ by rw [hδ_zero_of_β hx0 π, mul_zero, zero_mul]
              · rw [hy0, mul_zero]
                symm
                exact sum_eq_zero fun π _ ↦ by rw [hδ_zero_of_β hy0 π, mul_zero]
            · push Not at h0
              field_simp [h0.1, h0.2]
          have hval : inner ℝ uβ (toEuclideanCLM (𝕜 := ℝ) Γ' uβ) =
              ‖toEuclideanCLM (𝕜 := ℝ) Γ‖ := by
            rw [inner_toEuclideanCLM]
            simp only [uβ, dotProduct, mulVec, mul_sum]
            have h1 : ∑ x : Ω × Var, ∑ y : Ω × Var,
                  (β x / √Gcard) * (Γ' x y * (β y / √Gcard)) =
                (1 / Gcard) * ∑ x : Ω × Var, ∑ y : Ω × Var, β x * Γ' x y * β y := by
              rw [mul_sum]
              refine sum_congr rfl fun x _ ↦ ?_
              rw [mul_sum]
              refine sum_congr rfl fun y _ ↦ ?_
              calc
                (β x / √Gcard) * (Γ' x y * (β y / √Gcard))
                    = (β x * Γ' x y * β y) / (√Gcard * √Gcard) := by ring
                _ = (1 / Gcard) * (β x * Γ' x y * β y) := by
                      rw [Real.mul_self_sqrt hGcard_pos.le]; ring
            rw [h1]
            simp_rw [hterm_β]
            conv_lhs => enter [2, 2, x]; rw [sum_comm]
            rw [sum_comm (s := univ) (t := univ)]
            have hπ : ∀ π : Equiv.Perm Ω,
                ∑ x : Ω × Var, ∑ y : Ω × Var,
                  Γ (act π x) (act π y) * δ.ofLp (act π x) * δ.ofLp (act π y) =
                ‖toEuclideanCLM (𝕜 := ℝ) Γ‖ := fun π ↦ by
              rw [← hδ_eq, inner_toEuclideanCLM]
              simp only [dotProduct, mulVec, mul_sum]
              refine Fintype.sum_equiv (hact_equiv π) _ _ fun x ↦ ?_
              refine Fintype.sum_equiv (hact_equiv π) _ _ fun y ↦ ?_
              change Γ (act π x) (act π y) * δ.ofLp (act π x) * δ.ofLp (act π y) =
                δ.ofLp (act π x) * (Γ (act π x) (act π y) * δ.ofLp (act π y))
              ring
            simp only [hπ, sum_const, card_univ, nsmul_eq_mul, Gcard]
            field_simp [hGcard_pos.ne']
          exact hval ▸ (le_abs_self _).trans
            (abs_inner_toEuclideanCLM_le_opNorm Γ' huβ_norm huβ_norm)
        -- Denominator bound: `maxDistinguisherNorm g.inst Γ' ≤ maxDistinguisherNorm g.inst Γ`
        have hden_le : maxDistinguisherNorm g.inst Γ' ≤ maxDistinguisherNorm g.inst Γ := by
          rw [maxDistinguisherNorm_le_iff (maxDistinguisherNorm_nonneg g.inst Γ)]
          intro i
          have hD_perm (π : Equiv.Perm Ω) (x y : Ω × Var) :
              distinguisherMatrix g.inst i (act π x) (act π y) =
                distinguisherMatrix g.inst i x y := by
            simp only [distinguisherMatrix_apply, act]
            have hiff := g.coord_eq_iff i (π x.1) (π y.1) x.1 y.1 x.2 y.2 π.injective.eq_iff
            by_cases hxy : g.inst x i = g.inst y i
            · simp [hxy, hiff.mpr hxy]
            · have hxy' : g.inst (π x.1, x.2) i ≠ g.inst (π y.1, y.2) i :=
                fun h ↦ hxy (hiff.mp h)
              simp [hxy, hxy']
          refine opNorm_toEuclideanCLM_le_of_inner _ (maxDistinguisherNorm_nonneg g.inst Γ)
            fun u v hu hv ↦ ?_
          let uπ (π : Equiv.Perm Ω) : EuclideanSpace ℝ (Ω × Var) :=
            WithLp.toLp 2 fun z ↦
              let x := (hact_equiv π).symm z
              if β x = 0 then 0 else u.ofLp x * δ.ofLp z / β x
          let vπ (π : Equiv.Perm Ω) : EuclideanSpace ℝ (Ω × Var) :=
            WithLp.toLp 2 fun z ↦
              let y := (hact_equiv π).symm z
              if β y = 0 then 0 else v.ofLp y * δ.ofLp z / β y
          have hsum_norm_sq (w : EuclideanSpace ℝ (Ω × Var)) (hw : ‖w‖ ≤ 1) :
              ∑ π : Equiv.Perm Ω, ‖(WithLp.toLp 2 fun z ↦
                let x := (hact_equiv π).symm z
                if β x = 0 then 0 else w.ofLp x * δ.ofLp z / β x :
                EuclideanSpace ℝ (Ω × Var))‖ ^ 2 ≤ 1 := by
            have hπ_sq (π : Equiv.Perm Ω) :
                ‖(WithLp.toLp 2 fun z ↦
                  let x := (hact_equiv π).symm z
                  if β x = 0 then 0 else w.ofLp x * δ.ofLp z / β x :
                  EuclideanSpace ℝ (Ω × Var))‖ ^ 2 =
                ∑ x : Ω × Var,
                  (if β x = 0 then 0 else (w.ofLp x * δ.ofLp (act π x) / β x) ^ 2) := by
              rw [real_norm_sq_eq]
              refine Fintype.sum_equiv (hact_equiv π).symm _ _ fun z ↦ ?_
              dsimp only
              have hz : act π ((hact_equiv π).symm z) = z := (hact_equiv π).apply_symm_apply z
              rw [hz]
              split_ifs
              · simp
              · rfl
            simp_rw [hπ_sq]
            rw [sum_comm]
            refine (sum_le_sum fun x _ ↦ ?_).trans
              ((norm_le_one_iff_sum_sq_le_one w).1 hw)
            by_cases hx0 : β x = 0
            · simp [hx0, sq_nonneg]
            · simp only [hx0, ↓reduceIte]
              have hfactor :
                  ∑ π : Equiv.Perm Ω, (w.ofLp x * δ.ofLp (act π x) / β x) ^ 2 =
                    w.ofLp x ^ 2 *
                      ((∑ π : Equiv.Perm Ω, δ.ofLp (act π x) ^ 2) / β x ^ 2) := by
                rw [sum_div, mul_sum]
                refine sum_congr rfl fun _ _ ↦ ?_
                rw [div_pow, mul_pow, mul_div_assoc]
              rw [hfactor, ← hβ_sq x, div_self (pow_ne_zero 2 hx0), mul_one]
          have hexpand : inner ℝ u (toEuclideanCLM (𝕜 := ℝ)
                (Γ'.hadamard (distinguisherMatrix g.inst i)) v) =
              ∑ π : Equiv.Perm Ω,
                inner ℝ (uπ π) (toEuclideanCLM (𝕜 := ℝ)
                  (Γ.hadamard (distinguisherMatrix g.inst i)) (vπ π)) := by
            simp only [inner_toEuclideanCLM, dotProduct, mulVec, mul_sum, hadamard_apply]
            have hlhs_entry (x y : Ω × Var) :
                u.ofLp x * (Γ' x y * distinguisherMatrix g.inst i x y * v.ofLp y) =
                ∑ π : Equiv.Perm Ω,
                  (if β x = 0 then 0 else u.ofLp x * δ.ofLp (act π x) / β x) *
                    ((Γ (act π x) (act π y) *
                      distinguisherMatrix g.inst i (act π x) (act π y)) *
                      (if β y = 0 then 0 else v.ofLp y * δ.ofLp (act π y) / β y)) := by
              simp_rw [hD_perm]
              dsimp only [Γ', of_apply]
              by_cases hx0 : β x = 0
              · simp [hx0]
              · by_cases hy0 : β y = 0
                · simp [hy0]
                · have h0 : ¬(β x = 0 ∨ β y = 0) := by tauto
                  rw [ite_eq_right h0]
                  simp only [hx0, hy0, ↓reduceIte]
                  rw [sum_div, sum_mul, sum_mul, mul_sum]
                  refine sum_congr rfl fun _ _ ↦ ?_
                  simp only [div_eq_mul_inv, mul_inv]
                  ring
            simp_rw [hlhs_entry]
            conv_lhs => enter [2, x]; rw [sum_comm]
            rw [sum_comm]
            refine sum_congr rfl fun π _ ↦ ?_
            refine Fintype.sum_equiv (hact_equiv π) _ _ fun x ↦ ?_
            refine Fintype.sum_equiv (hact_equiv π) _ _ fun y ↦ ?_
            dsimp only [uπ, vπ]
            have hx_sym : (hact_equiv π).symm ((hact_equiv π) x) = x :=
              (hact_equiv π).symm_apply_apply x
            have hy_sym : (hact_equiv π).symm ((hact_equiv π) y) = y :=
              (hact_equiv π).symm_apply_apply y
            rw [hx_sym, hy_sym]
            rfl
          rw [hexpand]
          calc
            ∑ π : Equiv.Perm Ω,
                inner ℝ (uπ π) (toEuclideanCLM (𝕜 := ℝ)
                  (Γ.hadamard (distinguisherMatrix g.inst i)) (vπ π))
                ≤ ∑ π : Equiv.Perm Ω,
                    maxDistinguisherNorm g.inst Γ * (‖uπ π‖ * ‖vπ π‖) := by
                  refine sum_le_sum fun π _ ↦ ?_
                  let M_CLM := toEuclideanCLM (𝕜 := ℝ)
                    (Γ.hadamard (distinguisherMatrix g.inst i))
                  have hcs := (le_abs_self _).trans (abs_real_inner_le_norm (uπ π) (M_CLM (vπ π)))
                  have hop := M_CLM.le_opNorm (vπ π)
                  have hle_max := opNorm_hadamard_distinguisher_le g.inst Γ i
                  calc
                    inner ℝ (uπ π) (M_CLM (vπ π))
                        ≤ ‖uπ π‖ * (‖M_CLM‖ * ‖vπ π‖) :=
                          hcs.trans (mul_le_mul_of_nonneg_left hop (norm_nonneg _))
                    _ ≤ ‖uπ π‖ * (maxDistinguisherNorm g.inst Γ * ‖vπ π‖) :=
                          mul_le_mul_of_nonneg_left
                            (mul_le_mul_of_nonneg_right hle_max (norm_nonneg _)) (norm_nonneg _)
                    _ = maxDistinguisherNorm g.inst Γ * (‖uπ π‖ * ‖vπ π‖) := by ring
            _ = maxDistinguisherNorm g.inst Γ * ∑ π : Equiv.Perm Ω, ‖uπ π‖ * ‖vπ π‖ :=
                  (mul_sum _ _ _).symm
            _ ≤ maxDistinguisherNorm g.inst Γ *
                  (√(∑ π : Equiv.Perm Ω, ‖uπ π‖ ^ 2) *
                    √(∑ π : Equiv.Perm Ω, ‖vπ π‖ ^ 2)) :=
                  mul_le_mul_of_nonneg_left
                    (Real.sum_mul_le_sqrt_mul_sqrt univ (fun π ↦ ‖uπ π‖) (fun π ↦ ‖vπ π‖))
                    (maxDistinguisherNorm_nonneg g.inst Γ)
            _ ≤ maxDistinguisherNorm g.inst Γ * (1 * 1) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul (Real.sqrt_le_one.2 (hsum_norm_sq u hu))
                      (Real.sqrt_le_one.2 (hsum_norm_sq v hv)) (Real.sqrt_nonneg _) zero_le_one)
                    (maxDistinguisherNorm_nonneg g.inst Γ)
            _ = maxDistinguisherNorm g.inst Γ := by ring
        -- Combine numerator and denominator bounds via `A`
        have hA_mem : ‖toEuclideanCLM (𝕜 := ℝ) Γ'‖ / maxDistinguisherNorm g.inst Γ' ≤
            g.uniformSpectralAdversary := by
          rw [hΓ'_eq_unif]
          exact le_csSup hbba ⟨A, hA_sym, hA_nn, rfl⟩
        rcases (maxDistinguisherNorm_nonneg g.inst Γ').eq_or_lt with h0' | hpos'
        · have hΓ'0 : Γ' = 0 :=
            eq_zero_of_maxDistinguisherNorm_eq_zero
              (hΓ'_eq_unif ▸ isIndexedAdversary_uniformAdversaryMatrix g A) h0'.symm
          have hΓ0 : ‖toEuclideanCLM (𝕜 := ℝ) Γ‖ = 0 :=
            le_antisymm (hnum_le.trans (by simp [hΓ'0])) (norm_nonneg _)
          rw [hΓ0]
          exact mul_nonneg hU_nn (maxDistinguisherNorm_nonneg g.inst Γ)
        · have hmul' : ‖toEuclideanCLM (𝕜 := ℝ) Γ'‖ ≤
              g.uniformSpectralAdversary * maxDistinguisherNorm g.inst Γ' :=
            (div_le_iff₀ hpos').1 hA_mem
          exact hnum_le.trans (hmul'.trans
            (mul_le_mul_of_nonneg_left hden_le hU_nn))
      · have : IsEmpty Var := not_nonempty_iff.mp hVar
        have h0 : ‖toEuclideanCLM (𝕜 := ℝ) Γ‖ = 0 := by
          refine le_antisymm ?_ (norm_nonneg _)
          refine opNorm_toEuclideanCLM_le_of_inner Γ le_rfl fun _ _ _ _ ↦ ?_
          simp [inner_toEuclideanCLM, dotProduct]
        rw [h0]
        exact mul_nonneg hU_nn (maxDistinguisherNorm_nonneg g.inst Γ)
    · rw [not_nontrivial_iff_subsingleton] at hΩ
      have hΓ0 : Γ = 0 := ext fun x y ↦ Classical.byContradiction fun hne ↦
        (hΓ x y hne).2 (Subsingleton.elim x.1 y.1)
      rw [hΓ0, map_zero, norm_zero]
      exact mul_nonneg hU_nn (maxDistinguisherNorm_nonneg g.inst 0)
/-- **Tile distinguisher matrix** `D^A_i` of a generalized search function `g` at coordinate `i`:
entry `(a, b)` equals `1` if `g.inst (σ₁, a) i ≠ g.inst (σ₂, b) i` for all `σ₁ ≠ σ₂`, and `0`
otherwise. -/
@[expose] noncomputable def GeneralizedSearch.tileDistinguisher {ι Φ Ω Var : Type*}
    (g : GeneralizedSearch ι Φ Ω Var) (i : ι) : Matrix Var Var ℝ := by
  classical
  exact of fun a b ↦
    if ∀ σ₁ σ₂ : Ω, σ₁ ≠ σ₂ → g.inst (σ₁, a) i ≠ g.inst (σ₂, b) i then 1 else 0
/-- Entrywise evaluation of `g.tileDistinguisher i`. -/
theorem GeneralizedSearch.tileDistinguisher_apply {ι Φ Ω Var : Type*}
    (g : GeneralizedSearch ι Φ Ω Var) (i : ι) (a b : Var) :
    g.tileDistinguisher i a b =
      by classical exact
        if ∀ σ₁ σ₂ : Ω, σ₁ ≠ σ₂ → g.inst (σ₁, a) i ≠ g.inst (σ₂, b) i then 1 else 0 := by
  simp only [GeneralizedSearch.tileDistinguisher, of_apply]
private theorem isSymm_tileDistinguisher {ι Φ Ω Var : Type*}
    (g : GeneralizedSearch ι Φ Ω Var) (i : ι) :
    (g.tileDistinguisher i).IsSymm := by
  classical
  ext a b
  simp only [transpose_apply, GeneralizedSearch.tileDistinguisher, of_apply]
  have hiff : (∀ σ₁ σ₂ : Ω, σ₁ ≠ σ₂ → g.inst (σ₁, b) i ≠ g.inst (σ₂, a) i) ↔
      (∀ σ₁ σ₂ : Ω, σ₁ ≠ σ₂ → g.inst (σ₁, a) i ≠ g.inst (σ₂, b) i) :=
    ⟨fun h σ₁ σ₂ hne heq ↦ h σ₂ σ₁ hne.symm heq.symm,
      fun h σ₁ σ₂ hne heq ↦ h σ₂ σ₁ hne.symm heq.symm⟩
  simp [hiff]
/-- Maximum tile-distinguisher operator norm `max_{i ∈ ι} ‖A ⊙ D^A_i‖`. -/
noncomputable def GeneralizedSearch.maxTileDistinguisherNorm {ι Φ Ω Var : Type*}
    [Fintype ι] [Fintype Var] [DecidableEq Var] (g : GeneralizedSearch ι Φ Ω Var)
    (A : Matrix Var Var ℝ) : ℝ :=
  (((univ : Finset ι).sup fun i ↦
    ‖toEuclideanCLM (𝕜 := ℝ) (A.hadamard (g.tileDistinguisher i))‖₊ : NNReal) : ℝ)
/-- Spectral norm of a uniform adversary matrix `(J_Ω - I_Ω) ⊗ₖ A` for symmetric
nonnegative `A`. -/
theorem GeneralizedSearch.opNorm_uniformAdversaryMatrix {Ω Var : Type*}
    [Nonempty Ω] [Fintype Ω] [DecidableEq Ω] [Fintype Var] [DecidableEq Var]
    {A : Matrix Var Var ℝ} (hAs : A.IsSymm) (hAn : ∀ a b, 0 ≤ A a b) :
    ‖toEuclideanCLM (𝕜 := ℝ) (uniformAdversaryMatrix (Ω := Ω) A)‖ =
      ((Fintype.card Ω : ℝ) - 1) * ‖toEuclideanCLM (𝕜 := ℝ) A‖ := by
  rw [uniformAdversaryMatrix,
    opNorm_kronecker_of_symm_nonneg (isSymm_offDiagOne Ω) offDiagOne_nonneg hAs hAn,
    opNorm_offDiagOne Ω]
/-- Spectral norm of `(uniformAdversaryMatrix A) ⊙ D^g_i` in terms of the tile `A ⊙ D^A_i`. -/
theorem GeneralizedSearch.opNorm_uniformAdversaryMatrix_hadamard {ι Φ Ω Var : Type*}
    [DecidableEq Φ] [Nonempty Ω] [Fintype Ω] [DecidableEq Ω]
    [Fintype Var] [DecidableEq Var] (g : GeneralizedSearch ι Φ Ω Var)
    {A : Matrix Var Var ℝ} (hAs : A.IsSymm) (hAn : ∀ a b, 0 ≤ A a b) (i : ι) :
    ‖toEuclideanCLM (𝕜 := ℝ)
        ((uniformAdversaryMatrix (Ω := Ω) A).hadamard (distinguisherMatrix g.inst i))‖ =
      ((Fintype.card Ω : ℝ) - 1) *
        ‖toEuclideanCLM (𝕜 := ℝ) (A.hadamard (g.tileDistinguisher i))‖ := by
  classical
  have hmat_eq : (uniformAdversaryMatrix (Ω := Ω) A).hadamard (distinguisherMatrix g.inst i) =
      offDiagOne Ω ⊗ₖ (A.hadamard (g.tileDistinguisher i)) := by
    ext ⟨σ₁, a⟩ ⟨σ₂, b⟩
    simp only [hadamard_apply, uniformAdversaryMatrix_apply, distinguisherMatrix_apply,
      kroneckerMap_apply, offDiagOne_apply, GeneralizedSearch.tileDistinguisher, of_apply]
    by_cases hne : σ₁ ≠ σ₂
    · rw [ite_eq_left hne, ite_eq_left hne, one_mul]
      have hiff : g.inst (σ₁, a) i ≠ g.inst (σ₂, b) i ↔
          ∀ τ₁ τ₂ : Ω, τ₁ ≠ τ₂ → g.inst (τ₁, a) i ≠ g.inst (τ₂, b) i := by
        refine ⟨fun h τ₁ τ₂ hτ heq ↦ h ?_, fun h ↦ h σ₁ σ₂ hne⟩
        exact (g.coord_eq_iff i σ₁ σ₂ τ₁ τ₂ a b ⟨fun h1 ↦ (hne h1).elim,
          fun h2 ↦ (hτ h2).elim⟩).mpr heq
      by_cases hcoord : g.inst (σ₁, a) i ≠ g.inst (σ₂, b) i
      · rw [ite_eq_left hcoord, ite_eq_left (hiff.mp hcoord)]
      · have hnot : ¬∀ τ₁ τ₂ : Ω, τ₁ ≠ τ₂ → g.inst (τ₁, a) i ≠ g.inst (τ₂, b) i :=
          fun h ↦ hcoord (hiff.mpr h)
        rw [ite_eq_right hcoord, ite_eq_right hnot]
    · rw [ite_eq_right hne, ite_eq_right hne, zero_mul, zero_mul]
  have hAs' : (A.hadamard (g.tileDistinguisher i)).IsSymm :=
    isSymm_hadamard hAs (isSymm_tileDistinguisher g i)
  have hAn' : ∀ a b, 0 ≤ (A.hadamard (g.tileDistinguisher i)) a b := fun a b ↦ by
    simp only [hadamard_apply, GeneralizedSearch.tileDistinguisher, of_apply]
    split_ifs <;> simp [hAn a b]
  rw [hmat_eq,
    opNorm_kronecker_of_symm_nonneg (isSymm_offDiagOne Ω) offDiagOne_nonneg hAs' hAn',
    opNorm_offDiagOne Ω]
/-- **Tile ratio identity** (`‖Γ_g‖ / ‖Γ_g ⊙ D^g_i‖ = ‖A‖ / ‖A ⊙ D^A_i‖`) when `[Nontrivial Ω]`. -/
theorem GeneralizedSearch.opNorm_uniformAdversaryMatrix_div_eq_tile {ι Φ Ω Var : Type*}
    [DecidableEq Φ] [Nontrivial Ω] [Fintype Ω] [DecidableEq Ω]
    [Fintype Var] [DecidableEq Var] (g : GeneralizedSearch ι Φ Ω Var)
    {A : Matrix Var Var ℝ} (hAs : A.IsSymm) (hAn : ∀ a b, 0 ≤ A a b) (i : ι) :
    ‖toEuclideanCLM (𝕜 := ℝ) (uniformAdversaryMatrix (Ω := Ω) A)‖ /
        ‖toEuclideanCLM (𝕜 := ℝ)
          ((uniformAdversaryMatrix (Ω := Ω) A).hadamard (distinguisherMatrix g.inst i))‖ =
      ‖toEuclideanCLM (𝕜 := ℝ) A‖ /
        ‖toEuclideanCLM (𝕜 := ℝ) (A.hadamard (g.tileDistinguisher i))‖ := by
  have hcard : 1 < Fintype.card Ω := Fintype.one_lt_card
  have hc_ne : ((Fintype.card Ω : ℝ) - 1) ≠ 0 := by
    have hgt : (1 : ℝ) < Fintype.card Ω := by exact_mod_cast hcard
    linarith
  rw [g.opNorm_uniformAdversaryMatrix_hadamard hAs hAn i,
    GeneralizedSearch.opNorm_uniformAdversaryMatrix hAs hAn,
    mul_div_mul_left _ _ hc_ne]
/-- Direct lower bound on `g.spectralAdversary` from any symmetric nonnegative tile `A` when
`[Nontrivial Ω]`. -/
theorem GeneralizedSearch.le_spectralAdversary_of_tile {ι Φ Ω Var : Type*}
    [Fintype ι] [DecidableEq Φ] [Nontrivial Ω] [Fintype Ω] [DecidableEq Ω]
    [Fintype Var] [DecidableEq Var] (g : GeneralizedSearch ι Φ Ω Var)
    {A : Matrix Var Var ℝ} (hAs : A.IsSymm) (hAn : ∀ a b, 0 ≤ A a b) {K : ℝ} (hK : 0 < K)
    (hD : ∀ i : ι, ‖toEuclideanCLM (𝕜 := ℝ) (A.hadamard (g.tileDistinguisher i))‖ ≤ K) :
    ‖toEuclideanCLM (𝕜 := ℝ) A‖ / K ≤ g.spectralAdversary := by
  have hcard : 1 < Fintype.card Ω := Fintype.one_lt_card
  have hc_pos : 0 < (Fintype.card Ω : ℝ) - 1 := by
    have hgt : (1 : ℝ) < Fintype.card Ω := by exact_mod_cast hcard
    linarith
  have hmax : maxDistinguisherNorm g.inst (uniformAdversaryMatrix (Ω := Ω) A) ≤
      ((Fintype.card Ω : ℝ) - 1) * K := by
    rw [maxDistinguisherNorm_le_iff (by positivity)]
    intro i
    rw [g.opNorm_uniformAdversaryMatrix_hadamard hAs hAn i]
    exact mul_le_mul_of_nonneg_left (hD i) hc_pos.le
  have hle_sa := le_indexedSpectralAdversary (isSymm_uniformAdversaryMatrix hAs)
    (uniformAdversaryMatrix_nonneg hAn) (isIndexedAdversary_uniformAdversaryMatrix g A)
  rcases (maxDistinguisherNorm_nonneg g.inst (uniformAdversaryMatrix (Ω := Ω) A)).eq_or_lt with
    h0 | hpos
  · have hunif0 := eq_zero_of_maxDistinguisherNorm_eq_zero
      (isIndexedAdversary_uniformAdversaryMatrix g A) h0.symm
    have hnorm0 : ‖toEuclideanCLM (𝕜 := ℝ) (uniformAdversaryMatrix (Ω := Ω) A)‖ = 0 := by
      simp [hunif0]
    rw [GeneralizedSearch.opNorm_uniformAdversaryMatrix hAs hAn] at hnorm0
    have hA0 : ‖toEuclideanCLM (𝕜 := ℝ) A‖ = 0 :=
      (mul_eq_zero.mp hnorm0).resolve_left hc_pos.ne'
    rw [hA0, zero_div]
    exact indexedSpectralAdversary_nonneg g.inst Prod.fst
  · calc
      ‖toEuclideanCLM (𝕜 := ℝ) A‖ / K
          = (((Fintype.card Ω : ℝ) - 1) * ‖toEuclideanCLM (𝕜 := ℝ) A‖) /
              (((Fintype.card Ω : ℝ) - 1) * K) :=
            (mul_div_mul_left _ _ hc_pos.ne').symm
      _ = ‖toEuclideanCLM (𝕜 := ℝ) (uniformAdversaryMatrix (Ω := Ω) A)‖ /
            (((Fintype.card Ω : ℝ) - 1) * K) := by
            rw [GeneralizedSearch.opNorm_uniformAdversaryMatrix hAs hAn]
      _ ≤ ‖toEuclideanCLM (𝕜 := ℝ) (uniformAdversaryMatrix (Ω := Ω) A)‖ /
            maxDistinguisherNorm g.inst (uniformAdversaryMatrix (Ω := Ω) A) :=
            div_le_div_of_nonneg_left (norm_nonneg _) hpos hmax
      _ ≤ g.spectralAdversary := hle_sa
end GeneralizedSearchTheory
/-! ### 2. Function Composition with Generalized Search Functions -/
section Composition
/-- Composite input valuation `compVal val_f g` for `h = f ∘ (g_p)_{p ∈ κ}` on parameter space
`X_f × (∀ p : κ, Var p)` and concatenated query coordinates `(p : κ) × ι p`. -/
@[expose] def compVal {κ Φ Ω X_f : Type*} {ι Var : κ → Type*}
    (val_f : X_f → κ → Ω) (g : ∀ p : κ, GeneralizedSearch (ι p) Φ Ω (Var p)) :
    (X_f × (∀ p : κ, Var p)) → (Sigma ι) → Φ :=
  fun x pq ↦ (g pq.1).inst (val_f x.1 pq.1, x.2 pq.1) pq.2
/-- Composite output map `compFun f : (a, w) ↦ f a` for `h = f ∘ (g_p)_{p ∈ κ}`. -/
@[expose] def compFun {κ X_f Ψ : Type*} {Var : κ → Type*} (f : X_f → Ψ) :
    (X_f × (∀ p : κ, Var p)) → Ψ :=
  fun x ↦ f x.1
/-- Inner block matrix `Γ_{g_p}^{(σ₁, σ₂)}`: equals `‖A‖ • I` when `σ₁ = σ₂` and `A` when
`σ₁ ≠ σ₂`. -/
@[expose] noncomputable def compositionBlock {Ω V : Type*} [DecidableEq Ω] [Fintype V]
    [DecidableEq V] (A : Matrix V V ℝ) (σ₁ σ₂ : Ω) : Matrix V V ℝ :=
  if σ₁ = σ₂ then of (fun u v ↦ if u = v then ‖toEuclideanCLM (𝕜 := ℝ) A‖ else 0) else A
/-- **Composition adversary matrix** `Γ_h` generated by outer matrix `Γ_f` and inner tiles `A p`. -/
@[expose] noncomputable def compositionAdversaryMatrix {κ Ω X_f : Type*} [Fintype κ]
    [DecidableEq Ω] {Var : κ → Type*} [∀ p, Fintype (Var p)] [∀ p, DecidableEq (Var p)]
    (val_f : X_f → κ → Ω) (Γ_f : Matrix X_f X_f ℝ) (A : ∀ p : κ, Matrix (Var p) (Var p) ℝ) :
    Matrix (X_f × (∀ p : κ, Var p)) (X_f × (∀ p : κ, Var p)) ℝ :=
  of fun x y ↦ Γ_f x.1 y.1 *
    ∏ p : κ, compositionBlock (A p) (val_f x.1 p) (val_f y.1 p) (x.2 p) (y.2 p)
/-- Entrywise evaluation of `compositionAdversaryMatrix val_f Γ_f A`. -/
theorem compositionAdversaryMatrix_apply {κ Ω X_f : Type*} [Fintype κ] [DecidableEq Ω]
    {Var : κ → Type*} [∀ p, Fintype (Var p)] [∀ p, DecidableEq (Var p)]
    (val_f : X_f → κ → Ω) (Γ_f : Matrix X_f X_f ℝ) (A : ∀ p : κ, Matrix (Var p) (Var p) ℝ)
    (x y : X_f × (∀ p : κ, Var p)) :
    compositionAdversaryMatrix val_f Γ_f A x y =
      Γ_f x.1 y.1 *
        ∏ p : κ, compositionBlock (A p) (val_f x.1 p) (val_f y.1 p) (x.2 p) (y.2 p) :=
  rfl
private def piInsertEquiv {κ : Type*} [DecidableEq κ] {α : κ → Type*} {S : Finset κ} {p₀ : κ}
    (hp₀ : p₀ ∉ S) :
    (∀ p : ↥(insert p₀ S), α p.val) ≃ α p₀ × (∀ p : ↥S, α p.val) where
  toFun f := (f ⟨p₀, mem_insert_self p₀ S⟩, fun q ↦ f ⟨q.val, mem_insert_of_mem q.property⟩)
  invFun pair q :=
    if h : q.val = p₀ then h.symm.rec pair.1
    else pair.2 ⟨q.val, (mem_insert.mp q.property).resolve_left h⟩
  left_inv f := by
    ext ⟨p, hp⟩
    dsimp only
    split_ifs with h
    · subst h; rfl
    · rfl
  right_inv := fun ⟨a, g⟩ ↦ by
    refine Prod.ext ?_ ?_
    · dsimp only
      split_ifs with h
      · cases h; rfl
      · exact (h rfl).elim
    · ext ⟨p, hp⟩
      dsimp only
      have hne : p ≠ p₀ := fun h ↦ hp₀ (h ▸ hp)
      split_ifs with h
      · exact (hne h).elim
      · rfl
private theorem prod_subtype_insert {κ β : Type*} [DecidableEq κ] [CommMonoid β]
    {S : Finset κ} {p₀ : κ} (hp₀ : p₀ ∉ S) (f : ↥(insert p₀ S) → β) :
    (∏ p : ↥(insert p₀ S), f p) =
      f ⟨p₀, mem_insert_self p₀ S⟩ *
        ∏ q : ↥S, f ⟨q.val, mem_insert_of_mem q.property⟩ := by
  rw [← mul_prod_erase univ f (mem_univ ⟨p₀, mem_insert_self p₀ S⟩)]
  congr 1
  refine prod_bij
    (fun p hp ↦ ⟨p.val, (mem_insert.mp p.property).resolve_left fun h ↦
      (ne_of_mem_erase hp) (Subtype.ext h)⟩)
    (fun _ _ ↦ mem_univ _)
    (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
    (fun q _ ↦ ⟨⟨q.val, mem_insert_of_mem q.property⟩,
      mem_erase.mpr ⟨fun h ↦ by
        have hq : q.val = p₀ := Subtype.mk.inj h
        exact hp₀ (hq ▸ q.property), mem_univ _⟩,
      Subtype.ext rfl⟩)
    (fun _ _ ↦ rfl)
private theorem piProdMatrix_opNorm {κ : Type*} [DecidableEq κ] {Var : κ → Type*}
    [∀ p, Fintype (Var p)] [∀ p, DecidableEq (Var p)] (S : Finset κ)
    (M : ∀ p : κ, Matrix (Var p) (Var p) ℝ)
    (hSymm : ∀ p ∈ S, (M p).IsSymm) (hNonneg : ∀ p ∈ S, ∀ u v, 0 ≤ M p u v) :
    ‖toEuclideanCLM (𝕜 := ℝ)
        (of fun (w₁ w₂ : ∀ p : ↥S, Var p.val) ↦ ∏ p : ↥S, M p.val (w₁ p) (w₂ p))‖ =
      ∏ p ∈ S, ‖toEuclideanCLM (𝕜 := ℝ) (M p)‖ := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [prod_empty]
    let w₀ : ∀ p : ↥(∅ : Finset κ), Var p.val := fun p ↦ (notMem_empty p.val p.property).elim
    have huniq : ∀ w : ∀ p : ↥(∅ : Finset κ), Var p.val, w = w₀ := fun w ↦ by
      ext p; exact (notMem_empty p.val p.property).elim
    let N : Matrix (∀ p : ↥(∅ : Finset κ), Var p.val) (∀ p : ↥(∅ : Finset κ), Var p.val) ℝ :=
      of fun w₁ w₂ ↦ ∏ p : ↥(∅ : Finset κ), M p.val (w₁ p) (w₂ p)
    refine le_antisymm ?_ ?_
    · refine opNorm_toEuclideanCLM_le_of_inner N zero_le_one fun u v hu hv ↦ ?_
      have hu1 : |u.ofLp w₀| ≤ 1 := by
        have h := (norm_le_one_iff_sum_sq_le_one u).1 hu
        have hsum : ∑ w, u.ofLp w ^ 2 = u.ofLp w₀ ^ 2 := by
          rw [sum_eq_single w₀ (fun w _ hne ↦ (hne (huniq w)).elim)
            (fun h ↦ (h (mem_univ _)).elim)]
        nlinarith [sq_abs (u.ofLp w₀)]
      have hv1 : |v.ofLp w₀| ≤ 1 := by
        have h := (norm_le_one_iff_sum_sq_le_one v).1 hv
        have hsum : ∑ w, v.ofLp w ^ 2 = v.ofLp w₀ ^ 2 := by
          rw [sum_eq_single w₀ (fun w _ hne ↦ (hne (huniq w)).elim)
            (fun h ↦ (h (mem_univ _)).elim)]
        nlinarith [sq_abs (v.ofLp w₀)]
      rw [inner_toEuclideanCLM]
      simp only [dotProduct, mulVec, N, of_apply, univ_eq_empty, prod_empty]
      rw [sum_eq_single w₀ (fun w _ hne ↦ (hne (huniq w)).elim) (fun h ↦ (h (mem_univ _)).elim),
        sum_eq_single w₀ (fun w _ hne ↦ (hne (huniq w)).elim) (fun h ↦ (h (mem_univ _)).elim),
        one_mul]
      have hmul : |u.ofLp w₀| * |v.ofLp w₀| ≤ 1 := by
        nlinarith [abs_nonneg (u.ofLp w₀), abs_nonneg (v.ofLp w₀)]
      exact (le_abs_self _).trans ((abs_mul _ _).trans_le hmul)
    · let u : EuclideanSpace ℝ (∀ p : ↥(∅ : Finset κ), Var p.val) := WithLp.toLp 2 fun _ ↦ 1
      have hu : ‖u‖ ≤ 1 := by
        rw [norm_le_one_iff_sum_sq_le_one,
          sum_eq_single w₀ (fun w _ hne ↦ (hne (huniq w)).elim)
            (fun h ↦ (h (mem_univ _)).elim)]
        simp [u]
      have hval : inner ℝ u (toEuclideanCLM (𝕜 := ℝ) N u) = 1 := by
        rw [inner_toEuclideanCLM]
        simp only [u, dotProduct, mulVec, N, of_apply, univ_eq_empty, prod_empty]
        rw [sum_eq_single w₀ (fun w _ hne ↦ (hne (huniq w)).elim) (fun h ↦ (h (mem_univ _)).elim),
          sum_eq_single w₀ (fun w _ hne ↦ (hne (huniq w)).elim) (fun h ↦ (h (mem_univ _)).elim)]
        ring
      exact hval ▸ (le_abs_self _).trans (abs_inner_toEuclideanCLM_le_opNorm N hu hu)
  | insert p₀ S hp₀ ih =>
    rw [prod_insert hp₀]
    let NS : Matrix (∀ p : ↥S, Var p.val) (∀ p : ↥S, Var p.val) ℝ :=
      of fun w₁ w₂ ↦ ∏ p : ↥S, M p.val (w₁ p) (w₂ p)
    have hNS_sym : NS.IsSymm := by
      ext w₁ w₂
      simp only [NS, transpose_apply, of_apply]
      exact prod_congr rfl fun p _ ↦
        (hSymm p.val (mem_insert_of_mem p.property)).apply (w₁ p) (w₂ p)
    have hNS_nn : ∀ w₁ w₂, 0 ≤ NS w₁ w₂ := fun w₁ w₂ ↦
      prod_nonneg fun p _ ↦ hNonneg p.val (mem_insert_of_mem p.property) (w₁ p) (w₂ p)
    have hcongr := opNorm_toEuclideanCLM_congr_equiv (piInsertEquiv (α := Var) hp₀)
      (A := of fun (w₁ w₂ : ∀ p : ↥(insert p₀ S), Var p.val) ↦
        ∏ p : ↥(insert p₀ S), M p.val (w₁ p) (w₂ p))
      (B := M p₀ ⊗ₖ NS) fun w₁ w₂ ↦ by
        simp only [of_apply, kroneckerMap_apply, NS, piInsertEquiv, Equiv.coe_fn_mk]
        exact prod_subtype_insert hp₀ fun p ↦ M p.val (w₁ p) (w₂ p)
    rw [hcongr,
      opNorm_kronecker_of_symm_nonneg (hSymm p₀ (mem_insert_self p₀ S))
        (hNonneg p₀ (mem_insert_self p₀ S)) hNS_sym hNS_nn,
      ih (fun p hp ↦ hSymm p (mem_insert_of_mem hp))
        (fun p hp ↦ hNonneg p (mem_insert_of_mem hp))]
private theorem sum_pi_double_prod {κ : Type*} [DecidableEq κ] {Var : κ → Type*}
    [∀ p, Fintype (Var p)] (S : Finset κ) (F : ∀ p : κ, Var p → Var p → ℝ) :
    ∑ w₁ : (∀ p : ↥S, Var p.val), ∑ w₂ : (∀ p : ↥S, Var p.val),
        ∏ p : ↥S, F p.val (w₁ p) (w₂ p) =
      ∏ p ∈ S, ∑ u : Var p, ∑ v : Var p, F p u v := by
  induction S using Finset.induction_on with
  | empty =>
    let w₀ : ∀ p : ↥(∅ : Finset κ), Var p.val := fun p ↦ (notMem_empty p.val p.property).elim
    have huniq : ∀ w : ∀ p : ↥(∅ : Finset κ), Var p.val, w = w₀ := fun w ↦ by
      ext p; exact (notMem_empty p.val p.property).elim
    rw [prod_empty,
      sum_eq_single w₀ (fun w _ hne ↦ (hne (huniq w)).elim) (fun h ↦ (h (mem_univ _)).elim),
      sum_eq_single w₀ (fun w _ hne ↦ (hne (huniq w)).elim) (fun h ↦ (h (mem_univ _)).elim)]
    simp
  | insert p₀ S hp₀ ih =>
    rw [prod_insert hp₀, ← ih, sum_mul_sum]
    have hattach : ∀ (w₁ w₂ : ∀ p : ↥(insert p₀ S), Var p.val),
        (∏ p : ↥(insert p₀ S), F p.val (w₁ p) (w₂ p)) =
          F p₀ (w₁ ⟨p₀, mem_insert_self p₀ S⟩) (w₂ ⟨p₀, mem_insert_self p₀ S⟩) *
            ∏ q : ↥S, F q.val (w₁ ⟨q.val, mem_insert_of_mem q.property⟩)
              (w₂ ⟨q.val, mem_insert_of_mem q.property⟩) := fun w₁ w₂ ↦
      prod_subtype_insert hp₀ fun p ↦ F p.val (w₁ p) (w₂ p)
    simp_rw [hattach]
    refine (Fintype.sum_equiv (piInsertEquiv (α := Var) hp₀) _
      (fun p₁ ↦ ∑ p₂ : Var p₀ × (∀ p : ↥S, Var p.val),
        F p₀ p₁.1 p₂.1 * ∏ q : ↥S, F q.val (p₁.2 q) (p₂.2 q)) fun _ ↦ ?_).trans ?_
    · exact Fintype.sum_equiv (piInsertEquiv (α := Var) hp₀) _ _ fun _ ↦ rfl
    · simp only [Fintype.sum_prod_type]
      exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ (sum_mul_sum _ _ _ _).symm
private theorem opNorm_diagConst {V : Type*} [Nonempty V] [Fintype V] [DecidableEq V]
    {c : ℝ} (hc : 0 ≤ c) :
    ‖toEuclideanCLM (𝕜 := ℝ) (of fun u v : V ↦ if u = v then c else 0)‖ = c := by
  let D : Matrix V V ℝ := of fun u v ↦ if u = v then c else 0
  have hDs : D.IsSymm := by
    ext x y
    dsimp only [D, transpose_apply, of_apply]
    by_cases h : x = y
    · subst h; rfl
    · have h' : y ≠ x := Ne.symm h
      rw [ite_eq_right h', ite_eq_right h]
  refine le_antisymm ?_ ?_
  · refine opNorm_toEuclideanCLM_le_of_symm_pos_weights hDs
      (p := fun _ ↦ 1) (fun _ ↦ zero_lt_one) hc fun x ↦ ?_
    rw [sum_eq_single x
      (fun y _ hy ↦ by simp [D, Ne.symm hy])
      (fun h ↦ (h (mem_univ x)).elim)]
    simp [D, abs_of_nonneg hc]
  · let v₀ : V := Classical.arbitrary V
    let u : EuclideanSpace ℝ V := WithLp.toLp 2 fun v ↦ if v = v₀ then 1 else 0
    have hu : ‖u‖ ≤ 1 := by
      rw [norm_le_one_iff_sum_sq_le_one,
        sum_eq_single v₀ (fun v _ hv ↦ by simp [u, hv]) (fun h ↦ (h (mem_univ v₀)).elim)]
      simp [u]
    have hval : inner ℝ u (toEuclideanCLM (𝕜 := ℝ) D u) = c := by
      rw [inner_toEuclideanCLM]
      simp only [u, D, dotProduct, mulVec, of_apply]
      rw [sum_eq_single v₀ (fun v _ hv ↦ by simp [hv]) (fun h ↦ (h (mem_univ v₀)).elim)]
      simp only [↓reduceIte, one_mul]
      rw [sum_eq_single v₀ (fun v _ hv ↦ by simp [hv]) (fun h ↦ (h (mem_univ v₀)).elim)]
      simp
    have hle := (le_abs_self _).trans (abs_inner_toEuclideanCLM_le_opNorm D hu hu)
    rwa [hval] at hle
private theorem isSymm_compositionBlock {Ω V : Type*} [DecidableEq Ω] [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hAs : A.IsSymm) (σ₁ σ₂ : Ω) : (compositionBlock A σ₁ σ₂).IsSymm := by
  dsimp only [compositionBlock]
  split_ifs
  · ext u v
    dsimp only [transpose_apply, of_apply]
    by_cases h : u = v
    · subst h; rfl
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h]
  · exact hAs
private theorem compositionBlock_nonneg {Ω V : Type*} [DecidableEq Ω] [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hAn : ∀ u v, 0 ≤ A u v) (σ₁ σ₂ : Ω) (u v : V) :
    0 ≤ compositionBlock A σ₁ σ₂ u v := by
  dsimp only [compositionBlock]
  split_ifs
  · dsimp only [of_apply]; split_ifs <;> positivity
  · exact hAn u v
/-- **Numerator norm identity for composition adversary matrices**: for symmetric nonnegative
`Γ_f` and `A p`, `‖Γ_h‖ = ‖Γ_f‖ * ∏ p : κ, ‖A p‖`. -/
theorem opNorm_compositionAdversaryMatrix {κ Ω X_f : Type*} [Fintype κ] [DecidableEq κ]
    [DecidableEq Ω] [Fintype X_f] [DecidableEq X_f] {Var : κ → Type*} [∀ p, Fintype (Var p)]
    [∀ p, DecidableEq (Var p)] (val_f : X_f → κ → Ω) {Γ_f : Matrix X_f X_f ℝ}
    (hΓs : Γ_f.IsSymm) (hΓn : ∀ a b, 0 ≤ Γ_f a b)
    {A : ∀ p : κ, Matrix (Var p) (Var p) ℝ}
    (hAs : ∀ p, (A p).IsSymm) (hAn : ∀ p u v, 0 ≤ A p u v) :
    ‖toEuclideanCLM (𝕜 := ℝ) (compositionAdversaryMatrix val_f Γ_f A)‖ =
      ‖toEuclideanCLM (𝕜 := ℝ) Γ_f‖ * ∏ p : κ, ‖toEuclideanCLM (𝕜 := ℝ) (A p)‖ := by
  let Γ_h := compositionAdversaryMatrix val_f Γ_f A
  by_cases hXf : Nonempty X_f
  · by_cases hVar : ∀ p : κ, Nonempty (Var p)
    · have : Nonempty X_f := hXf
      have hblock_norm (p : κ) (σ₁ σ₂ : Ω) :
          ‖toEuclideanCLM (𝕜 := ℝ) (compositionBlock (A p) σ₁ σ₂)‖ =
            ‖toEuclideanCLM (𝕜 := ℝ) (A p)‖ := by
        have : Nonempty (Var p) := hVar p
        dsimp only [compositionBlock]
        split_ifs
        · exact opNorm_diagConst (norm_nonneg _)
        · rfl
      let eSub : ↥(univ : Finset κ) ≃ κ :=
        { toFun := Subtype.val
          invFun := fun p ↦ ⟨p, mem_univ p⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun _ ↦ rfl }
      have hfiber_norm (a b : X_f) :
          ‖toEuclideanCLM (𝕜 := ℝ)
              (of fun (w₁ w₂ : ∀ p : κ, Var p) ↦
                ∏ p : κ, compositionBlock (A p) (val_f a p) (val_f b p) (w₁ p) (w₂ p))‖ =
            ∏ p : κ, ‖toEuclideanCLM (𝕜 := ℝ) (A p)‖ := by
        let eUniv : (∀ p : ↥(univ : Finset κ), Var p.val) ≃ (∀ p : κ, Var p) :=
          { toFun := fun f p ↦ f ⟨p, mem_univ p⟩
            invFun := fun f p ↦ f p.val
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        rw [← opNorm_toEuclideanCLM_congr_equiv eUniv
          (A := of fun (w₁ w₂ : ∀ p : ↥(univ : Finset κ), Var p.val) ↦
            ∏ p : ↥(univ : Finset κ),
              compositionBlock (A p.val) (val_f a p.val) (val_f b p.val) (w₁ p) (w₂ p))
          (B := of fun (w₁ w₂ : ∀ p : κ, Var p) ↦
            ∏ p : κ, compositionBlock (A p) (val_f a p) (val_f b p) (w₁ p) (w₂ p))
          (fun w₁ w₂ ↦ by
            simp only [of_apply, eUniv, Equiv.coe_fn_mk]
            exact Fintype.prod_equiv eSub _ _ fun _ ↦ rfl),
          piProdMatrix_opNorm univ (fun p ↦ compositionBlock (A p) (val_f a p) (val_f b p))
            (fun p _ ↦ isSymm_compositionBlock (hAs p) _ _)
            (fun p _ ↦ compositionBlock_nonneg (hAn p) _ _)]
        exact prod_congr rfl fun p _ ↦ hblock_norm p _ _
      refine le_antisymm ?_ ?_
      · -- Upper bound by slicing `u, v` over `a : X_f`
        refine opNorm_toEuclideanCLM_le_of_inner Γ_h
          (mul_nonneg (norm_nonneg _) (prod_nonneg fun _ _ ↦ norm_nonneg _)) fun u v hu hv ↦ ?_
        let uSlice (a : X_f) : EuclideanSpace ℝ (∀ p : κ, Var p) :=
          WithLp.toLp 2 fun w ↦ u.ofLp (a, w)
        let vSlice (a : X_f) : EuclideanSpace ℝ (∀ p : κ, Var p) :=
          WithLp.toLp 2 fun w ↦ v.ofLp (a, w)
        let uNorm : EuclideanSpace ℝ X_f := WithLp.toLp 2 fun a ↦ ‖uSlice a‖
        let vNorm : EuclideanSpace ℝ X_f := WithLp.toLp 2 fun a ↦ ‖vSlice a‖
        have huNorm : ‖uNorm‖ ≤ 1 := by
          rw [norm_le_one_iff_sum_sq_le_one] at hu ⊢
          simpa only [uNorm, uSlice, real_norm_sq_eq, Fintype.sum_prod_type] using hu
        have hvNorm : ‖vNorm‖ ≤ 1 := by
          rw [norm_le_one_iff_sum_sq_le_one] at hv ⊢
          simpa only [vNorm, vSlice, real_norm_sq_eq, Fintype.sum_prod_type] using hv
        let Pprod := ∏ p : κ, ‖toEuclideanCLM (𝕜 := ℝ) (A p)‖
        have hexpand : inner ℝ u (toEuclideanCLM (𝕜 := ℝ) Γ_h v) =
            ∑ a : X_f, ∑ b : X_f, Γ_f a b *
              inner ℝ (uSlice a) (toEuclideanCLM (𝕜 := ℝ)
                (of fun w₁ w₂ ↦
                  ∏ p : κ, compositionBlock (A p) (val_f a p) (val_f b p) (w₁ p) (w₂ p))
                (vSlice b)) := by
          simp only [inner_toEuclideanCLM, dotProduct, mulVec, Γ_h,
            compositionAdversaryMatrix_apply, Fintype.sum_prod_type, mul_sum, uSlice, vSlice,
            of_apply]
          refine sum_congr rfl fun a _ ↦ ?_
          rw [sum_comm]
          refine sum_congr rfl fun b _ ↦ ?_
          exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
        rw [hexpand]
        calc
          ∑ a : X_f, ∑ b : X_f, Γ_f a b *
              inner ℝ (uSlice a) (toEuclideanCLM (𝕜 := ℝ)
                (of fun w₁ w₂ ↦
                  ∏ p : κ, compositionBlock (A p) (val_f a p) (val_f b p) (w₁ p) (w₂ p))
                (vSlice b))
              ≤ ∑ a : X_f, ∑ b : X_f, Γ_f a b * (Pprod * (‖uSlice a‖ * ‖vSlice b‖)) := by
                refine sum_le_sum fun a _ ↦ sum_le_sum fun b _ ↦
                  mul_le_mul_of_nonneg_left ?_ (hΓn a b)
                let Fmat : Matrix (∀ p : κ, Var p) (∀ p : κ, Var p) ℝ :=
                  of fun w₁ w₂ ↦
                    ∏ p : κ, compositionBlock (A p) (val_f a p) (val_f b p) (w₁ p) (w₂ p)
                let F_CLM := toEuclideanCLM (𝕜 := ℝ) Fmat
                have hcs := (le_abs_self _).trans
                  (abs_real_inner_le_norm (uSlice a) (F_CLM (vSlice b)))
                have hop := F_CLM.le_opNorm (vSlice b)
                rw [hfiber_norm a b] at hop
                calc
                  inner ℝ (uSlice a) (F_CLM (vSlice b))
                      ≤ ‖uSlice a‖ * (Pprod * ‖vSlice b‖) :=
                        hcs.trans (mul_le_mul_of_nonneg_left hop (norm_nonneg _))
                  _ = Pprod * (‖uSlice a‖ * ‖vSlice b‖) := by ring
          _ = Pprod * inner ℝ uNorm (toEuclideanCLM (𝕜 := ℝ) Γ_f vNorm) := by
                rw [inner_toEuclideanCLM]
                simp only [dotProduct, mulVec, mul_sum, uNorm, vNorm]
                exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
          _ ≤ ‖toEuclideanCLM (𝕜 := ℝ) Γ_f‖ * Pprod := by
                rw [mul_comm]
                exact mul_le_mul_of_nonneg_right
                  ((le_abs_self _).trans (abs_inner_toEuclideanCLM_le_opNorm Γ_f huNorm hvNorm))
                  (prod_nonneg fun _ _ ↦ norm_nonneg _)
      · -- Lower bound via tensor product of principal nonnegative unit eigenvectors
        obtain ⟨δf, hδf_norm, _, _, hδf_eq⟩ := exists_unit_nonneg_inner_eq_opNorm hΓs hΓn
        have hδA_ex : ∀ p : κ, ∃ δp : EuclideanSpace ℝ (Var p),
            ‖δp‖ = 1 ∧ inner ℝ δp (toEuclideanCLM (𝕜 := ℝ) (A p) δp) =
              ‖toEuclideanCLM (𝕜 := ℝ) (A p)‖ := fun p ↦ by
          have : Nonempty (Var p) := hVar p
          obtain ⟨δp, h1, _, _, h4⟩ := exists_unit_nonneg_inner_eq_opNorm (hAs p) (hAn p)
          exact ⟨δp, h1, h4⟩
        choose δA hδA_norm hδA_eq using hδA_ex
        let δh : EuclideanSpace ℝ (X_f × (∀ p : κ, Var p)) :=
          WithLp.toLp 2 fun x ↦ δf.ofLp x.1 * ∏ p : κ, (δA p).ofLp (x.2 p)
        have hprod_sq_one :
            ∑ w : (∀ p : κ, Var p), (∏ p : κ, (δA p).ofLp (w p)) ^ 2 = 1 := by
          have h1 : ∀ p : κ, ∑ u : Var p, (δA p).ofLp u ^ 2 = 1 := fun p ↦ by
            rw [← real_norm_sq_eq, hδA_norm p, one_pow]
          simp only [← prod_pow]
          rw [(Fintype.prod_sum fun p u ↦ (δA p).ofLp u ^ 2).symm]
          simp [h1]
        have hδh_norm : ‖δh‖ ≤ 1 := by
          rw [norm_le_one_iff_sum_sq_le_one]
          have hf1 : ∑ a : X_f, δf.ofLp a ^ 2 = 1 := by
            rw [← real_norm_sq_eq, hδf_norm, one_pow]
          simp only [δh, Fintype.sum_prod_type, mul_pow, ← mul_sum, hprod_sq_one, mul_one, hf1,
            le_refl]
        have hblock_quad (p : κ) (σ₁ σ₂ : Ω) :
            ∑ u : Var p, ∑ v : Var p,
              (δA p).ofLp u * compositionBlock (A p) σ₁ σ₂ u v * (δA p).ofLp v =
            ‖toEuclideanCLM (𝕜 := ℝ) (A p)‖ := by
          dsimp only [compositionBlock]
          split_ifs
          · have hp1 : ∑ u : Var p, (δA p).ofLp u ^ 2 = 1 := by
              rw [← real_norm_sq_eq, hδA_norm p, one_pow]
            let cA := ‖toEuclideanCLM (𝕜 := ℝ) (A p)‖
            calc
              ∑ u : Var p, ∑ v : Var p,
                  (δA p).ofLp u *
                    (of (fun u' v' : Var p ↦ if u' = v' then cA else 0)) u v * (δA p).ofLp v
                  = cA * ∑ u : Var p, (δA p).ofLp u ^ 2 := by
                    rw [mul_sum]
                    refine sum_congr rfl fun u _ ↦ ?_
                    rw [sum_eq_single u (fun v _ hne ↦ by simp [Ne.symm hne])
                      (fun h ↦ (h (mem_univ u)).elim)]
                    simp only [of_apply, ↓reduceIte]
                    ring
              _ = cA := by rw [hp1, mul_one]
          · rw [← hδA_eq p, inner_toEuclideanCLM]
            simp only [dotProduct, mulVec, mul_sum]
            exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
        have hinner_prod (a b : X_f) :
            ∑ w₁ : (∀ p : κ, Var p), ∑ w₂ : (∀ p : κ, Var p),
              (∏ p : κ, (δA p).ofLp (w₁ p)) *
                (∏ p : κ, compositionBlock (A p) (val_f a p) (val_f b p) (w₁ p) (w₂ p)) *
                (∏ p : κ, (δA p).ofLp (w₂ p)) =
            ∏ p : κ, ‖toEuclideanCLM (𝕜 := ℝ) (A p)‖ := by
          have hmerge : ∀ (w₁ w₂ : ∀ p : κ, Var p),
              (∏ p : κ, (δA p).ofLp (w₁ p)) *
                (∏ p : κ, compositionBlock (A p) (val_f a p) (val_f b p) (w₁ p) (w₂ p)) *
                (∏ p : κ, (δA p).ofLp (w₂ p)) =
              ∏ p : κ, ((δA p).ofLp (w₁ p) *
                compositionBlock (A p) (val_f a p) (val_f b p) (w₁ p) (w₂ p) *
                (δA p).ofLp (w₂ p)) := fun _ _ ↦ by
            rw [← prod_mul_distrib, ← prod_mul_distrib]
          simp_rw [hmerge]
          let eUniv : (∀ p : ↥(univ : Finset κ), Var p.val) ≃ (∀ p : κ, Var p) :=
            { toFun := fun f p ↦ f ⟨p, mem_univ p⟩
              invFun := fun f p ↦ f p.val
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
          have heq_sum :
              ∑ w₁ : (∀ p : κ, Var p), ∑ w₂ : (∀ p : κ, Var p),
                (∏ p : κ, ((δA p).ofLp (w₁ p) *
                  compositionBlock (A p) (val_f a p) (val_f b p) (w₁ p) (w₂ p) *
                  (δA p).ofLp (w₂ p))) =
              ∑ w₁ : (∀ p : ↥(univ : Finset κ), Var p.val),
                ∑ w₂ : (∀ p : ↥(univ : Finset κ), Var p.val),
                  ∏ p : ↥(univ : Finset κ),
                    ((δA p.val).ofLp (w₁ p) *
                      compositionBlock (A p.val) (val_f a p.val) (val_f b p.val) (w₁ p) (w₂ p) *
                      (δA p.val).ofLp (w₂ p)) := by
            symm
            refine Fintype.sum_equiv eUniv _ _ fun w₁ ↦ ?_
            refine Fintype.sum_equiv eUniv _ _ fun w₂ ↦ ?_
            exact Fintype.prod_equiv eSub _ _ fun _ ↦ rfl
          rw [heq_sum, sum_pi_double_prod univ (fun p u v ↦ (δA p).ofLp u *
            compositionBlock (A p) (val_f a p) (val_f b p) u v * (δA p).ofLp v)]
          exact prod_congr rfl fun p _ ↦ hblock_quad p _ _
        have hval : inner ℝ δh (toEuclideanCLM (𝕜 := ℝ) Γ_h δh) =
            ‖toEuclideanCLM (𝕜 := ℝ) Γ_f‖ *
              ∏ p : κ, ‖toEuclideanCLM (𝕜 := ℝ) (A p)‖ := by
          rw [inner_toEuclideanCLM]
          simp only [δh, dotProduct, mulVec, Γ_h, compositionAdversaryMatrix_apply,
            Fintype.sum_prod_type, mul_sum]
          have hswap :
              ∑ a : X_f, ∑ w₁ : (∀ p : κ, Var p),
                ∑ b : X_f, ∑ w₂ : (∀ p : κ, Var p),
                  (δf.ofLp a * ∏ p : κ, (δA p).ofLp (w₁ p)) *
                    (Γ_f a b *
                      (∏ p : κ,
                        compositionBlock (A p) (val_f a p) (val_f b p) (w₁ p) (w₂ p)) *
                      (δf.ofLp b * ∏ p : κ, (δA p).ofLp (w₂ p))) =
              ∑ a : X_f, ∑ b : X_f, (δf.ofLp a * (Γ_f a b * δf.ofLp b)) *
                (∑ w₁ : (∀ p : κ, Var p), ∑ w₂ : (∀ p : κ, Var p),
                  (∏ p : κ, (δA p).ofLp (w₁ p)) *
                    (∏ p : κ,
                      compositionBlock (A p) (val_f a p) (val_f b p) (w₁ p) (w₂ p)) *
                    (∏ p : κ, (δA p).ofLp (w₂ p))) := by
            refine sum_congr rfl fun a _ ↦ ?_
            rw [sum_comm]
            refine sum_congr rfl fun b _ ↦ ?_
            simp only [mul_sum]
            exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
          rw [hswap]
          simp_rw [hinner_prod]
          conv_lhs => enter [2, a]; rw [← sum_mul]
          rw [← sum_mul, ← hδf_eq, inner_toEuclideanCLM]
          simp only [dotProduct, mulVec, mul_sum]
        have hle := (le_abs_self _).trans
          (abs_inner_toEuclideanCLM_le_opNorm Γ_h hδh_norm hδh_norm)
        rwa [hval] at hle
    · push Not at hVar
      obtain ⟨p₀, hp₀⟩ := hVar
      have : IsEmpty (Var p₀) := hp₀
      have : IsEmpty (X_f × (∀ p : κ, Var p)) :=
        ⟨fun x ↦ IsEmpty.false (x.2 p₀)⟩
      have hAp₀ : ‖toEuclideanCLM (𝕜 := ℝ) (A p₀)‖ = 0 := by
        refine le_antisymm ?_ (norm_nonneg _)
        refine opNorm_toEuclideanCLM_le_of_inner (A p₀) le_rfl fun _ _ _ _ ↦ ?_
        simp [inner_toEuclideanCLM, dotProduct]
      have hΓh0 : ‖toEuclideanCLM (𝕜 := ℝ) Γ_h‖ = 0 := by
        refine le_antisymm ?_ (norm_nonneg _)
        refine opNorm_toEuclideanCLM_le_of_inner Γ_h le_rfl fun _ _ _ _ ↦ ?_
        simp [inner_toEuclideanCLM, dotProduct]
      rw [hΓh0, prod_eq_zero (mem_univ p₀) hAp₀, mul_zero]
  · have : IsEmpty X_f := not_nonempty_iff.mp hXf
    have hΓf0 : ‖toEuclideanCLM (𝕜 := ℝ) Γ_f‖ = 0 := by
      refine le_antisymm ?_ (norm_nonneg _)
      refine opNorm_toEuclideanCLM_le_of_inner Γ_f le_rfl fun _ _ _ _ ↦ ?_
      simp [inner_toEuclideanCLM, dotProduct]
    have hΓh0 : ‖toEuclideanCLM (𝕜 := ℝ) Γ_h‖ = 0 := by
      refine le_antisymm ?_ (norm_nonneg _)
      refine opNorm_toEuclideanCLM_le_of_inner Γ_h le_rfl fun _ _ _ _ ↦ ?_
      simp [inner_toEuclideanCLM, dotProduct]
    rw [hΓf0, hΓh0, zero_mul]
/-- **Denominator Hadamard-distinguisher norm identity for composition adversary matrices**:
for every composite query coordinate `⟨p₀, q₀⟩ : Sigma ι`, `‖Γ_h ⊙ D^h_{⟨p₀, q₀⟩}‖` equals
`‖Γ_f ⊙ D^f_{p₀}‖ * ‖A p₀ ⊙ D^{A p₀}_{q₀}‖ * ∏ p ∈ univ.erase p₀, ‖A p‖`. -/
theorem opNorm_compositionAdversaryMatrix_hadamard {κ Φ Ω X_f : Type*} [Fintype κ]
    [DecidableEq κ] [DecidableEq Φ] [DecidableEq Ω] [Fintype X_f] [DecidableEq X_f]
    {ι Var : κ → Type*} [∀ p, Fintype (Var p)] [∀ p, DecidableEq (Var p)]
    (val_f : X_f → κ → Ω) (g : ∀ p : κ, GeneralizedSearch (ι p) Φ Ω (Var p))
    {Γ_f : Matrix X_f X_f ℝ} (hΓs : Γ_f.IsSymm) (hΓn : ∀ a b, 0 ≤ Γ_f a b)
    {A : ∀ p : κ, Matrix (Var p) (Var p) ℝ}
    (hAs : ∀ p, (A p).IsSymm) (hAn : ∀ p u v, 0 ≤ A p u v)
    (p₀ : κ) (q₀ : ι p₀) :
    ‖toEuclideanCLM (𝕜 := ℝ)
        ((compositionAdversaryMatrix val_f Γ_f A).hadamard
          (distinguisherMatrix (compVal val_f g) ⟨p₀, q₀⟩))‖ =
      ‖toEuclideanCLM (𝕜 := ℝ) (Γ_f.hadamard (distinguisherMatrix val_f p₀))‖ *
        ‖toEuclideanCLM (𝕜 := ℝ) ((A p₀).hadamard ((g p₀).tileDistinguisher q₀))‖ *
        ∏ p ∈ univ.erase p₀, ‖toEuclideanCLM (𝕜 := ℝ) (A p)‖ := by
  classical
  let A' : ∀ p : κ, Matrix (Var p) (Var p) ℝ := fun p ↦
    if h : p = p₀ then h ▸ ((A p₀).hadamard ((g p₀).tileDistinguisher q₀)) else A p
  have hmat_eq : (compositionAdversaryMatrix val_f Γ_f A).hadamard
        (distinguisherMatrix (compVal val_f g) ⟨p₀, q₀⟩) =
      compositionAdversaryMatrix val_f (Γ_f.hadamard (distinguisherMatrix val_f p₀)) A' := by
    ext ⟨a, w₁⟩ ⟨b, w₂⟩
    simp only [hadamard_apply, compositionAdversaryMatrix_apply, distinguisherMatrix_apply,
      compVal]
    by_cases hσ : val_f a p₀ = val_f b p₀
    · -- Cases 1 & 3: `val_f a p₀ = val_f b p₀`
      simp only [hσ, ne_eq, not_true_eq_false, ↓reduceIte, mul_zero, zero_mul]
      by_cases hcoord :
          (g p₀).inst (val_f b p₀, w₁ p₀) q₀ ≠ (g p₀).inst (val_f b p₀, w₂ p₀) q₀
      · have hw_ne : w₁ p₀ ≠ w₂ p₀ := fun hw ↦ hcoord (by rw [hw])
        have hfactor0 :
            compositionBlock (A p₀) (val_f a p₀) (val_f b p₀) (w₁ p₀) (w₂ p₀) = 0 := by
          simp [compositionBlock, hσ, hw_ne]
        rw [prod_eq_zero (mem_univ p₀) hfactor0, mul_zero, zero_mul]
      · simp [hcoord]
    · -- Cases 2 & 4: `val_f a p₀ ≠ val_f b p₀`
      rw [ite_eq_left hσ, mul_one]
      have htile_iff : (g p₀).inst (val_f a p₀, w₁ p₀) q₀ ≠
            (g p₀).inst (val_f b p₀, w₂ p₀) q₀ ↔
          ∀ τ₁ τ₂ : Ω, τ₁ ≠ τ₂ →
            (g p₀).inst (τ₁, w₁ p₀) q₀ ≠ (g p₀).inst (τ₂, w₂ p₀) q₀ := by
        refine ⟨fun h τ₁ τ₂ hτ heq ↦ h ?_, fun h ↦ h _ _ hσ⟩
        exact ((g p₀).coord_eq_iff q₀ (val_f a p₀) (val_f b p₀) τ₁ τ₂ (w₁ p₀) (w₂ p₀)
          ⟨fun h1 ↦ (hσ h1).elim, fun h2 ↦ (hτ h2).elim⟩).mpr heq
      rw [← prod_erase_mul _ _ (mem_univ p₀),
        ← prod_erase_mul (s := univ)
          (f := fun p ↦ compositionBlock (A' p) (val_f a p) (val_f b p) (w₁ p) (w₂ p)) (a := p₀)
          (mem_univ p₀)]
      have herase : ∏ p ∈ univ.erase p₀,
            compositionBlock (A' p) (val_f a p) (val_f b p) (w₁ p) (w₂ p) =
          ∏ p ∈ univ.erase p₀,
            compositionBlock (A p) (val_f a p) (val_f b p) (w₁ p) (w₂ p) :=
        prod_congr rfl fun p hp ↦ by simp [A', ne_of_mem_erase hp]
      have hblkA : compositionBlock (A p₀) (val_f a p₀) (val_f b p₀) = A p₀ := ite_eq_right hσ
      have hblkA' : compositionBlock (A' p₀) (val_f a p₀) (val_f b p₀) =
          (A p₀).hadamard ((g p₀).tileDistinguisher q₀) := by
        have hAp₀' : A' p₀ = (A p₀).hadamard ((g p₀).tileDistinguisher q₀) := by simp [A']
        rw [hAp₀']; exact ite_eq_right hσ
      rw [herase, hblkA, hblkA']
      simp only [hadamard_apply, GeneralizedSearch.tileDistinguisher, of_apply]
      have hif_eq :
          (if (g p₀).inst (val_f a p₀, w₁ p₀) q₀ ≠
              (g p₀).inst (val_f b p₀, w₂ p₀) q₀ then (1 : ℝ) else 0) =
          (if ∀ τ₁ τ₂ : Ω, τ₁ ≠ τ₂ →
              (g p₀).inst (τ₁, w₁ p₀) q₀ ≠ (g p₀).inst (τ₂, w₂ p₀) q₀ then 1 else 0) :=
        ite_congr (propext htile_iff) (fun _ ↦ rfl) (fun _ ↦ rfl)
      exact (congrArg (fun t : ℝ ↦
        (Γ_f a b * ((∏ p ∈ univ.erase p₀,
          compositionBlock (A p) (val_f a p) (val_f b p) (w₁ p) (w₂ p)) *
          A p₀ (w₁ p₀) (w₂ p₀))) * t) hif_eq).trans (by ring)
  have hΓ's : (Γ_f.hadamard (distinguisherMatrix val_f p₀)).IsSymm :=
    isSymm_hadamard hΓs (isSymm_distinguisherMatrix val_f p₀)
  have hΓ'n : ∀ a b, 0 ≤ (Γ_f.hadamard (distinguisherMatrix val_f p₀)) a b := fun a b ↦ by
    rw [hadamard_apply, distinguisherMatrix_apply]; split_ifs <;> simp [hΓn a b]
  have hA's : ∀ p, (A' p).IsSymm := fun p ↦ by
    dsimp only [A']
    split_ifs with h
    · subst h; exact isSymm_hadamard (hAs p) (isSymm_tileDistinguisher (g p) q₀)
    · exact hAs p
  have hA'n : ∀ p u v, 0 ≤ A' p u v := fun p u v ↦ by
    dsimp only [A']
    split_ifs with h
    · subst h
      simp only [hadamard_apply, GeneralizedSearch.tileDistinguisher, of_apply]
      split_ifs <;> simp [hAn p u v]
    · exact hAn p u v
  rw [hmat_eq, opNorm_compositionAdversaryMatrix val_f hΓ's hΓ'n hA's hA'n,
    ← prod_erase_mul _ _ (mem_univ p₀)]
  have hprod_erase : ∏ p ∈ univ.erase p₀, ‖toEuclideanCLM (𝕜 := ℝ) (A' p)‖ =
      ∏ p ∈ univ.erase p₀, ‖toEuclideanCLM (𝕜 := ℝ) (A p)‖ :=
    prod_congr rfl fun p hp ↦ by simp [A', ne_of_mem_erase hp]
  have hAp₀' : A' p₀ = (A p₀).hadamard ((g p₀).tileDistinguisher q₀) := by simp [A']
  rw [hprod_erase, hAp₀']; ring
/-- **Generalized search composition theorem**: for any outer function `(val_f, f)` on nonempty
query coordinates `κ` (`hκ : (univ : Finset κ).Nonempty`) and inner generalized search functions
`g p`, `SA(f) * min_{p ∈ κ} SA(g_p) ≤ SA(f ∘ (g_p)_p)`. -/
theorem le_indexedSpectralAdversary_comp {κ Φ Ω X_f Ψ : Type*} [Fintype κ] [DecidableEq κ]
    [DecidableEq Φ] [Fintype Ω] [DecidableEq Ω] [Fintype X_f] [DecidableEq X_f]
    {ι Var : κ → Type*} [∀ p, Fintype (ι p)] [∀ p, Fintype (Var p)]
    [∀ p, DecidableEq (Var p)]
    (hκ : (univ : Finset κ).Nonempty) (val_f : X_f → κ → Ω) (f : X_f → Ψ)
    (g : ∀ p : κ, GeneralizedSearch (ι p) Φ Ω (Var p)) :
    indexedSpectralAdversary val_f f *
        (univ.inf' hκ fun p ↦ (g p).spectralAdversary) ≤
      indexedSpectralAdversary (compVal val_f g) (compFun f) := by
  set M := univ.inf' hκ fun p ↦ (g p).spectralAdversary
  have hM_nn : 0 ≤ M := by
    rw [le_inf'_iff]
    exact fun p _ ↦ indexedSpectralAdversary_nonneg (g p).inst Prod.fst
  rcases hM_nn.eq_or_lt with hM0 | hM_pos
  · rw [← hM0, mul_zero]
    exact indexedSpectralAdversary_nonneg _ _
  · by_cases hΩ : Nontrivial Ω
    · have : Nontrivial Ω := hΩ
      have hcardΩ : 1 < Fintype.card Ω := Fintype.one_lt_card
      have hcΩ_pos : 0 < (Fintype.card Ω : ℝ) - 1 := by
        have hgt : (1 : ℝ) < Fintype.card Ω := by exact_mod_cast hcardΩ
        linarith
      suffices h_eps : ∀ ε : ℝ, 0 < ε → ε < M →
          indexedSpectralAdversary val_f f * (M - ε) ≤
            indexedSpectralAdversary (compVal val_f g) (compFun f) by
        by_contra hlt
        push Not at hlt
        rcases (indexedSpectralAdversary_nonneg val_f f).eq_or_lt with hSA0 | hSA_pos
        · rw [← hSA0, zero_mul] at hlt
          linarith [indexedSpectralAdversary_nonneg (compVal val_f g) (compFun f)]
        · let δ := (indexedSpectralAdversary val_f f * M -
            indexedSpectralAdversary (compVal val_f g) (compFun f)) /
            (2 * indexedSpectralAdversary val_f f)
          let ε := min δ (M / 2)
          have hδ_pos : 0 < δ := div_pos (by linarith) (by positivity)
          have hε_pos : 0 < ε := lt_min hδ_pos (by linarith)
          have hε_lt : ε < M := (min_le_right _ _).trans_lt (by linarith)
          have h1 := h_eps ε hε_pos hε_lt
          have h2 : ε * indexedSpectralAdversary val_f f ≤
              δ * indexedSpectralAdversary val_f f :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) hSA_pos.le
          have h3 : δ * indexedSpectralAdversary val_f f =
              (indexedSpectralAdversary val_f f * M -
                indexedSpectralAdversary (compVal val_f g) (compFun f)) / 2 := by
            dsimp only [δ]
            field_simp [hSA_pos.ne']
          nlinarith
      intro ε hε_pos hε_lt
      have hMe_pos : 0 < M - ε := by linarith
      have hex_tile : ∀ p : κ, ∃ A : Matrix (Var p) (Var p) ℝ,
          A.IsSymm ∧ (∀ u v, 0 ≤ A u v) ∧ 0 < ‖toEuclideanCLM (𝕜 := ℝ) A‖ ∧
            ∀ q : ι p, (M - ε) *
              ‖toEuclideanCLM (𝕜 := ℝ) (A.hadamard ((g p).tileDistinguisher q))‖ ≤
              ‖toEuclideanCLM (𝕜 := ℝ) A‖ := fun p ↦ by
        have hlt_U : M - ε < (g p).uniformSpectralAdversary := by
          rw [(g p).uniformSpectralAdversary_eq]
          exact (by linarith : M - ε < M).trans_le (inf'_le _ (mem_univ p))
        have hne_U : {r : ℝ | ∃ A : Matrix (Var p) (Var p) ℝ,
            A.IsSymm ∧ (∀ a b, 0 ≤ A a b) ∧
              r = ‖toEuclideanCLM (𝕜 := ℝ) (uniformAdversaryMatrix (Ω := Ω) A)‖ /
                    maxDistinguisherNorm (g p).inst (uniformAdversaryMatrix (Ω := Ω) A)}.Nonempty :=
          ⟨0, 0, isSymm_zero, fun _ _ ↦ le_rfl, by simp [uniformAdversaryMatrix]⟩
        obtain ⟨r, ⟨A, hAs, hAn, hr⟩, hMr⟩ := exists_lt_of_lt_csSup hne_U hlt_U
        rw [hr] at hMr
        have hpos_den : 0 < maxDistinguisherNorm (g p).inst
            (uniformAdversaryMatrix (Ω := Ω) A) := by
          by_contra hle0
          have h0 : maxDistinguisherNorm (g p).inst (uniformAdversaryMatrix (Ω := Ω) A) = 0 :=
            le_antisymm (not_lt.mp hle0) (maxDistinguisherNorm_nonneg _ _)
          rw [h0, div_zero] at hMr
          linarith
        have hmul_lt := (lt_div_iff₀ hpos_den).1 hMr
        rw [GeneralizedSearch.opNorm_uniformAdversaryMatrix hAs hAn] at hmul_lt
        have hA_pos : 0 < ‖toEuclideanCLM (𝕜 := ℝ) A‖ := by
          by_contra hA0
          have hAeq0 : ‖toEuclideanCLM (𝕜 := ℝ) A‖ = 0 :=
            le_antisymm (not_lt.mp hA0) (norm_nonneg _)
          rw [hAeq0, mul_zero] at hmul_lt
          nlinarith
        refine ⟨A, hAs, hAn, hA_pos, fun q ↦ ?_⟩
        have hq_le := (mul_le_mul_of_nonneg_left
          (opNorm_hadamard_distinguisher_le (g p).inst (uniformAdversaryMatrix (Ω := Ω) A) q)
          hMe_pos.le).trans hmul_lt.le
        rw [(g p).opNorm_uniformAdversaryMatrix_hadamard hAs hAn q] at hq_le
        nlinarith
      choose A hAs hAn hA_pos hAq using hex_tile
      rw [← le_div_iff₀ hMe_pos]
      refine (indexedSpectralAdversary_le_iff
        (div_nonneg (indexedSpectralAdversary_nonneg _ _) hMe_pos.le)).2
        fun Γ_f hΓs hΓn hΓf ↦ ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ hMe_pos]
      let Γ_h := compositionAdversaryMatrix val_f Γ_f A
      have hΓh_sym : Γ_h.IsSymm := by
        ext x y
        simp only [Γ_h, transpose_apply, compositionAdversaryMatrix_apply]
        rw [hΓs.apply x.1 y.1]
        congr 1
        refine prod_congr rfl fun p _ ↦ ?_
        by_cases h : val_f x.1 p = val_f y.1 p
        · rw [h]; exact (isSymm_compositionBlock (hAs p) _ _).apply (x.2 p) (y.2 p)
        · have h' : val_f y.1 p ≠ val_f x.1 p := fun he ↦ h he.symm
          dsimp only [compositionBlock]
          rw [ite_eq_right h', ite_eq_right h]
          exact (hAs p).apply (x.2 p) (y.2 p)
      have hΓh_nn : ∀ x y, 0 ≤ Γ_h x y := fun x y ↦
        mul_nonneg (hΓn x.1 y.1)
          (prod_nonneg fun p _ ↦ compositionBlock_nonneg (hAn p) _ _ _ _)
      have hΓh_adv : IsIndexedAdversary (compVal val_f g) (compFun f) Γ_h := fun x y hne ↦ by
        have hΓf_ne : Γ_f x.1 y.1 ≠ 0 := fun h0 ↦
          hne (by simp [Γ_h, compositionAdversaryMatrix, h0])
        obtain ⟨hvf_ne, hf_ne⟩ := hΓf x.1 y.1 hΓf_ne
        obtain ⟨p, hp_ne⟩ := Function.ne_iff.1 hvf_ne
        refine ⟨fun hcomp_eq ↦ hp_ne ?_, hf_ne⟩
        have hfn_eq : (fun q ↦ (g p).inst (val_f x.1 p, x.2 p) q) =
            (fun q ↦ (g p).inst (val_f y.1 p, y.2 p) q) :=
          funext fun q ↦ congrFun hcomp_eq ⟨p, q⟩
        exact congrArg Prod.fst ((g p).inst_injective hfn_eq)
      have hP_pos : 0 < ∏ p : κ, ‖toEuclideanCLM (𝕜 := ℝ) (A p)‖ :=
        prod_pos fun p _ ↦ hA_pos p
      have hmax_h : (M - ε) * maxDistinguisherNorm (compVal val_f g) Γ_h ≤
          maxDistinguisherNorm val_f Γ_f *
            ∏ p : κ, ‖toEuclideanCLM (𝕜 := ℝ) (A p)‖ := by
        rw [← le_div_iff₀' hMe_pos, maxDistinguisherNorm_le_iff
          (div_nonneg (mul_nonneg (maxDistinguisherNorm_nonneg _ _) hP_pos.le) hMe_pos.le)]
        intro ⟨p₀, q₀⟩
        rw [le_div_iff₀' hMe_pos,
          opNorm_compositionAdversaryMatrix_hadamard val_f g hΓs hΓn hAs hAn p₀ q₀]
        have hp₀_split : ∏ p : κ, ‖toEuclideanCLM (𝕜 := ℝ) (A p)‖ =
            (∏ p ∈ univ.erase p₀, ‖toEuclideanCLM (𝕜 := ℝ) (A p)‖) *
              ‖toEuclideanCLM (𝕜 := ℝ) (A p₀)‖ :=
          (prod_erase_mul _ _ (mem_univ p₀)).symm
        rw [hp₀_split]
        let nGf := ‖toEuclideanCLM (𝕜 := ℝ) (Γ_f.hadamard (distinguisherMatrix val_f p₀))‖
        let nAp := ‖toEuclideanCLM (𝕜 := ℝ)
          ((A p₀).hadamard ((g p₀).tileDistinguisher q₀))‖
        let nRest := ∏ p ∈ univ.erase p₀, ‖toEuclideanCLM (𝕜 := ℝ) (A p)‖
        have h1 : nGf ≤ maxDistinguisherNorm val_f Γ_f :=
          opNorm_hadamard_distinguisher_le val_f Γ_f p₀
        have h2 : (M - ε) * nAp ≤ ‖toEuclideanCLM (𝕜 := ℝ) (A p₀)‖ := hAq p₀ q₀
        have hprod_erase_nn : 0 ≤ nRest := prod_nonneg fun _ _ ↦ norm_nonneg _
        calc
          (M - ε) * (nGf * nAp * nRest)
              = nGf * ((M - ε) * nAp) * nRest := by ring
          _ ≤ maxDistinguisherNorm val_f Γ_f * ‖toEuclideanCLM (𝕜 := ℝ) (A p₀)‖ * nRest :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul h1 h2 (mul_nonneg hMe_pos.le (norm_nonneg _))
                    (maxDistinguisherNorm_nonneg val_f Γ_f))
                  hprod_erase_nn
          _ = maxDistinguisherNorm val_f Γ_f *
                (nRest * ‖toEuclideanCLM (𝕜 := ℝ) (A p₀)‖) := by ring
      have hle_SAh := ((indexedSpectralAdversary_le_iff
        (indexedSpectralAdversary_nonneg (compVal val_f g) (compFun f))).1 le_rfl)
        Γ_h hΓh_sym hΓh_nn hΓh_adv
      rw [opNorm_compositionAdversaryMatrix val_f hΓs hΓn hAs hAn] at hle_SAh
      have hscaled : ‖toEuclideanCLM (𝕜 := ℝ) Γ_f‖ * (M - ε) *
            ∏ p : κ, ‖toEuclideanCLM (𝕜 := ℝ) (A p)‖ ≤
          indexedSpectralAdversary (compVal val_f g) (compFun f) *
            maxDistinguisherNorm val_f Γ_f *
            ∏ p : κ, ‖toEuclideanCLM (𝕜 := ℝ) (A p)‖ := by
        calc
          ‖toEuclideanCLM (𝕜 := ℝ) Γ_f‖ * (M - ε) *
              ∏ p : κ, ‖toEuclideanCLM (𝕜 := ℝ) (A p)‖
              = (M - ε) * (‖toEuclideanCLM (𝕜 := ℝ) Γ_f‖ *
                  ∏ p : κ, ‖toEuclideanCLM (𝕜 := ℝ) (A p)‖) := by ring
          _ ≤ (M - ε) * (indexedSpectralAdversary (compVal val_f g) (compFun f) *
                maxDistinguisherNorm (compVal val_f g) Γ_h) :=
                mul_le_mul_of_nonneg_left hle_SAh hMe_pos.le
          _ = indexedSpectralAdversary (compVal val_f g) (compFun f) *
                ((M - ε) * maxDistinguisherNorm (compVal val_f g) Γ_h) := by ring
          _ ≤ indexedSpectralAdversary (compVal val_f g) (compFun f) *
                (maxDistinguisherNorm val_f Γ_f *
                  ∏ p : κ, ‖toEuclideanCLM (𝕜 := ℝ) (A p)‖) :=
                mul_le_mul_of_nonneg_left hmax_h
                  (indexedSpectralAdversary_nonneg (compVal val_f g) (compFun f))
          _ = indexedSpectralAdversary (compVal val_f g) (compFun f) *
                maxDistinguisherNorm val_f Γ_f *
                ∏ p : κ, ‖toEuclideanCLM (𝕜 := ℝ) (A p)‖ := by ring
      exact le_of_mul_le_mul_right hscaled hP_pos
    · rw [not_nontrivial_iff_subsingleton] at hΩ
      have hSAf0 : indexedSpectralAdversary val_f f = 0 := by
        refine le_antisymm ?_ (indexedSpectralAdversary_nonneg val_f f)
        rw [indexedSpectralAdversary_le_iff le_rfl]
        intro Γ _ _ hΓ
        have hΓ0 : Γ = 0 := ext fun a b ↦ Classical.byContradiction fun hne ↦
          (hΓ a b hne).1 (funext fun p ↦ Subsingleton.elim (val_f a p) (val_f b p))
        simp [hΓ0]
      rw [hSAf0, zero_mul]
      exact indexedSpectralAdversary_nonneg _ _
end Composition
-- Private non-vacuity check on 1-bit identity generalized search
private def idGenSearch : GeneralizedSearch Unit Bool Bool Unit where
  inst p _ := p.1
  inst_injective _ _ h := Prod.ext (congrFun h ()) (Subsingleton.elim _ _)
  coord_eq_iff _ _ _ _ _ _ _ h := h
private example : 1 ≤ idGenSearch.spectralAdversary := by
  let A₀ : Matrix Unit Unit ℝ := of fun u v ↦ if u = v then 1 else 0
  have h := idGenSearch.le_spectralAdversary_of_tile (A := A₀)
    (by ext x y; rfl)
    (fun _ _ ↦ by dsimp only [A₀, of_apply]; split_ifs <;> positivity) zero_lt_one fun _ ↦ by
      refine opNorm_toEuclideanCLM_le_of_inner _ zero_le_one fun u v hu hv ↦ ?_
      have hu1 := (norm_le_one_iff_sum_sq_le_one u).1 hu
      have hv1 := (norm_le_one_iff_sum_sq_le_one v).1 hv
      rw [inner_toEuclideanCLM]
      simp only [A₀, dotProduct, mulVec, Fintype.univ_punit, sum_singleton, hadamard_apply,
        ↓reduceIte, one_mul, GeneralizedSearch.tileDistinguisher, of_apply] at hu1 hv1 ⊢
      split_ifs
      · rw [one_mul]; nlinarith
      · rw [zero_mul]; linarith
  have hA1 : ‖toEuclideanCLM (𝕜 := ℝ) A₀‖ = 1 := opNorm_diagConst zero_le_one
  rwa [hA1, div_one] at h
end PaperLib.Quantum
