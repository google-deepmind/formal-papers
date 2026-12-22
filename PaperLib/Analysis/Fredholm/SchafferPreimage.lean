/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Fredholm.Schwartz
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
import TauCeti.Analysis.Normed.Operator.Compact.Basic

/-!
# Schäffer's Compact-Preimage Theorem

This module derives Schäffer's compact-preimage complementedness theorem (Schäffer, Math. Ann. 187,
1970, Lemma 3.4) over an arbitrary complete nontrivially normed field `𝕜` from `TauCeti`'s
general-field Schwartz lemma (`TauCeti.Analysis.Fredholm.Schwartz`), together with
infinite-dimensional `ℓ²(ℕ, ℝ)` witnesses demonstrating non-vacuity and sharpness of every
hypothesis:

1. **Schäffer's compact-preimage theorems**
   (`ContinuousLinearMap.finiteDimensional_coker_comap_of_sup_isCompactOperator`,
   `ContinuousLinearMap.isClosed_comap_of_sup_isCompactOperator`,
   `ContinuousLinearMap.closedComplemented_comap_of_sup_isCompactOperator`,
   `ContinuousLinearMap.exists_isTopCompl_comap_of_sup_isCompactOperator`,
   `ContinuousLinearMap.exists_isCompl_isClosed_comap_of_sup_isCompactOperator`,
   `ContinuousLinearMap.exists_finiteDimensional_isTopCompl_comap_of_sup_isCompactOperator`): for a
   normed space `X₁` and Banach spaces `X`, `Y` over a complete nontrivially normed field `𝕜`, if
   `K : X₁ →L[𝕜] X` is compact and `Φ : Y →L[𝕜] X` satisfies `K.range ⊔ Φ.range = ⊤`, then the
   preimage `Φ.range.comap K` is closed of finite codimension in `X₁`, hence topologically
   complemented with a finite-dimensional closed complement.
2. **Infinite-dimensional `ℓ²(ℕ, ℝ)` witnesses and sharpness counterexamples**
   (`ContinuousLinearMap.schaffer_l2Real_witness`,
   `ContinuousLinearMap.schaffer_l2Real_noncompact_sharp_witness`,
   `ContinuousLinearMap.schaffer_l2Real_nonsup_sharp_witness`): a rank-1 projection and its
   complementary hyperplane projection on `lp (fun _ : ℕ ↦ ℝ) 2` verify joint non-vacuity, while
   two injective diagonal operators show that neither compactness of `K` nor `K.range ⊔ Φ.range = ⊤`
   can be omitted.

## Main declarations

* `ContinuousLinearMap.finiteDimensional_coker_comap_of_sup_isCompactOperator`,
  `ContinuousLinearMap.isClosed_comap_of_sup_isCompactOperator`,
  `ContinuousLinearMap.closedComplemented_comap_of_sup_isCompactOperator`,
  `ContinuousLinearMap.exists_isTopCompl_comap_of_sup_isCompactOperator`,
  `ContinuousLinearMap.exists_isCompl_isClosed_comap_of_sup_isCompactOperator`,
  `ContinuousLinearMap.exists_finiteDimensional_isTopCompl_comap_of_sup_isCompactOperator`
* `ContinuousLinearMap.schaffer_l2Real_witness`,
  `ContinuousLinearMap.schaffer_l2Real_noncompact_sharp_witness`,
  `ContinuousLinearMap.schaffer_l2Real_nonsup_sharp_witness`

## References

* Lucas Backes, Davor Dragicevic, *A characterization of $(μ,ν)$-dichotomies via admissibility*,
  arXiv:2406.04126 (2024) (source licensed under CC BY 4.0).
-/

open Filter Set Topology
open scoped ENNReal NNReal lp

@[expose] public noncomputable section

namespace ContinuousLinearMap

/-! ### 1. Schäffer's Compact-Preimage Complementedness Theorems -/

section SchafferPreimage

variable {𝕜 X₁ X Y : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

private lemma surjective_coprod_of_sup_range_eq_top
    (K : X₁ →L[𝕜] X) (Φ : Y →L[𝕜] X)
    (hsup : LinearMap.range (K : X₁ →ₗ[𝕜] X) ⊔ LinearMap.range (Φ : Y →ₗ[𝕜] X) = ⊤) :
    Function.Surjective (K.coprod Φ) :=
  LinearMap.range_eq_top.mp (by simpa only [coe_coe, range_coprod] using hsup)

variable [CompleteSpace 𝕜] [CompleteSpace X] [CompleteSpace Y]

/-- **Schäffer's compact-preimage finite codimension.** Under `IsCompactOperator K` and
`range K ⊔ range Φ = ⊤`, the preimage `(range Φ).comap K` has finite-dimensional quotient in
`X₁`. -/
theorem finiteDimensional_coker_comap_of_sup_isCompactOperator
    (K : X₁ →L[𝕜] X) (Φ : Y →L[𝕜] X) (hK : IsCompactOperator K)
    (hsup : LinearMap.range (K : X₁ →ₗ[𝕜] X) ⊔ LinearMap.range (Φ : Y →ₗ[𝕜] X) = ⊤) :
    FiniteDimensional 𝕜
      (X₁ ⧸ (LinearMap.range (Φ : Y →ₗ[𝕜] X)).comap (K : X₁ →ₗ[𝕜] X)) := by
  have : FiniteDimensional 𝕜 (X ⧸ LinearMap.range (Φ : Y →ₗ[𝕜] X)) :=
    cofg_range_right_of_surjective_coprod_of_isCompactOperator_left K Φ
      (surjective_coprod_of_sup_range_eq_top K Φ hsup) hK
  let R := LinearMap.range (Φ : Y →ₗ[𝕜] X)
  let f : X₁ →ₗ[𝕜] (X ⧸ R) := R.mkQ.comp (K : X₁ →ₗ[𝕜] X)
  have hker : LinearMap.ker f = R.comap (K : X₁ →ₗ[𝕜] X) := by
    ext x
    simp [f, LinearMap.mem_ker, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
  let qMap : (X₁ ⧸ R.comap (K : X₁ →ₗ[𝕜] X)) →ₗ[𝕜] (X ⧸ R) :=
    (R.comap (K : X₁ →ₗ[𝕜] X)).liftQ f (le_of_eq hker.symm)
  have hqMap : Function.Injective qMap := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro q hq
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have hx : f x = 0 := by simpa [qMap] using hq
    rw [Submodule.Quotient.mk_eq_zero]
    exact hker ▸ LinearMap.mem_ker.mpr hx
  exact Module.Finite.of_injective qMap hqMap

/-- **Schäffer's compact-preimage closedness.** Under `IsCompactOperator K` and
`range K ⊔ range Φ = ⊤`, the preimage `(range Φ).comap K` is closed in `X₁`. -/
theorem isClosed_comap_of_sup_isCompactOperator
    (K : X₁ →L[𝕜] X) (Φ : Y →L[𝕜] X) (hK : IsCompactOperator K)
    (hsup : LinearMap.range (K : X₁ →ₗ[𝕜] X) ⊔ LinearMap.range (Φ : Y →ₗ[𝕜] X) = ⊤) :
    IsClosed (((LinearMap.range (Φ : Y →ₗ[𝕜] X)).comap (K : X₁ →ₗ[𝕜] X) :
      Submodule 𝕜 X₁) : Set X₁) :=
  (isClosed_range_right_of_surjective_coprod_of_isCompactOperator_left K Φ
    (surjective_coprod_of_sup_range_eq_top K Φ hsup) hK).preimage K.continuous

/-- **Schäffer's compact-preimage complementedness (Schäffer 1970, Lemma 3.4).** If
`K : X₁ →L[𝕜] X` is compact and `Φ : Y →L[𝕜] X` satisfies `range K ⊔ range Φ = ⊤` for a normed
space `X₁` and Banach spaces `X`, `Y` over a complete nontrivially normed field `𝕜`, then
`(range Φ).comap K` is topologically complemented in `X₁`. -/
theorem closedComplemented_comap_of_sup_isCompactOperator
    (K : X₁ →L[𝕜] X) (Φ : Y →L[𝕜] X) (hK : IsCompactOperator K)
    (hsup : LinearMap.range (K : X₁ →ₗ[𝕜] X) ⊔ LinearMap.range (Φ : Y →ₗ[𝕜] X) = ⊤) :
    ((LinearMap.range (Φ : Y →ₗ[𝕜] X)).comap (K : X₁ →ₗ[𝕜] X)).ClosedComplemented := by
  have := finiteDimensional_coker_comap_of_sup_isCompactOperator K Φ hK hsup
  exact Submodule.ClosedComplemented.of_finiteDimensional_quotient
    (isClosed_comap_of_sup_isCompactOperator K Φ hK hsup)

/-- Existence of a left topological complement `Z` to `(range Φ).comap K` in `X₁`. -/
theorem exists_isTopCompl_comap_of_sup_isCompactOperator
    (K : X₁ →L[𝕜] X) (Φ : Y →L[𝕜] X) (hK : IsCompactOperator K)
    (hsup : LinearMap.range (K : X₁ →ₗ[𝕜] X) ⊔ LinearMap.range (Φ : Y →ₗ[𝕜] X) = ⊤) :
    ∃ Z : Submodule 𝕜 X₁,
      Z.IsTopCompl ((LinearMap.range (Φ : Y →ₗ[𝕜] X)).comap (K : X₁ →ₗ[𝕜] X)) := by
  obtain ⟨Z, hZ⟩ :=
    (closedComplemented_comap_of_sup_isCompactOperator K Φ hK hsup).exists_isTopCompl
  exact ⟨Z, hZ.symm⟩

/-- Existence of a closed algebraic complement `Z` of `(range Φ).comap K` in `X₁`. -/
theorem exists_isCompl_isClosed_comap_of_sup_isCompactOperator
    (K : X₁ →L[𝕜] X) (Φ : Y →L[𝕜] X) (hK : IsCompactOperator K)
    (hsup : LinearMap.range (K : X₁ →ₗ[𝕜] X) ⊔ LinearMap.range (Φ : Y →ₗ[𝕜] X) = ⊤) :
    ∃ Z : Submodule 𝕜 X₁,
      IsCompl ((LinearMap.range (Φ : Y →ₗ[𝕜] X)).comap (K : X₁ →ₗ[𝕜] X)) Z ∧
        IsClosed (Z : Set X₁) := by
  obtain ⟨Z, hZ_closed, hZ_compl⟩ :=
    (closedComplemented_comap_of_sup_isCompactOperator K Φ hK hsup).exists_isClosed_isCompl
  exact ⟨Z, hZ_compl, hZ_closed⟩

/-- Existence of a finite-dimensional left topological complement `Z` to `(range Φ).comap K` in
`X₁`. -/
theorem exists_finiteDimensional_isTopCompl_comap_of_sup_isCompactOperator
    (K : X₁ →L[𝕜] X) (Φ : Y →L[𝕜] X) (hK : IsCompactOperator K)
    (hsup : LinearMap.range (K : X₁ →ₗ[𝕜] X) ⊔ LinearMap.range (Φ : Y →ₗ[𝕜] X) = ⊤) :
    ∃ Z : Submodule 𝕜 X₁,
      FiniteDimensional 𝕜 Z ∧
        Z.IsTopCompl ((LinearMap.range (Φ : Y →ₗ[𝕜] X)).comap (K : X₁ →ₗ[𝕜] X)) := by
  obtain ⟨Z, hZ⟩ := exists_isTopCompl_comap_of_sup_isCompactOperator K Φ hK hsup
  have := finiteDimensional_coker_comap_of_sup_isCompactOperator K Φ hK hsup
  exact ⟨Z, (Submodule.quotientEquivOfIsCompl _ Z hZ.isCompl.symm).finiteDimensional, hZ⟩

end SchafferPreimage

/-! ### 2. Infinite-Dimensional `ℓ²(ℕ, ℝ)` Witnesses and Sharpness Counterexamples -/

section Witnesses

private lemma not_finiteDimensional_l2Real :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := fun _ ↦
  Infinite.not_finite (lp.linearIndependent_single_one (ι := ℕ) (p := 2) (𝕜 := ℝ)).finite

private def invSeq : ℓ^∞(ℕ, ℝ) :=
  ⟨fun n : ℕ ↦ (n + 1 : ℝ)⁻¹, memℓp_infty ⟨1, by
    rintro _ ⟨n, rfl⟩
    have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    dsimp only
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (by linarith))]
    exact inv_le_one_of_one_le₀ hn⟩⟩

private lemma invSeq_apply (n : ℕ) : invSeq n = (n + 1 : ℝ)⁻¹ := rfl

private def invDiag : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  lp.diagonalCLM (p := 2) invSeq

private lemma invDiag_apply (x : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) :
    invDiag x n = (n + 1 : ℝ)⁻¹ * x n := by
  simp [invDiag, lp.diagonalCLM_apply, invSeq_apply]

private lemma invDiag_injective : Function.Injective invDiag := by
  intro x y hxy
  ext n
  have h := congrArg (fun z : lp (fun _ : ℕ ↦ ℝ) 2 ↦ z n) hxy
  simp only [invDiag_apply] at h
  have hne : (n + 1 : ℝ)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
  exact mul_left_cancel₀ hne h

private lemma isCompactOperator_invDiag : IsCompactOperator invDiag := by
  refine lp.isCompactOperator_diagonalCLM invSeq ?_
  rw [Nat.cofinite_eq_atTop]
  have hnorm : (fun n : ℕ ↦ ‖invSeq n‖) = fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ := by
    ext n
    rw [invSeq_apply, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
  rw [hnorm]
  exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private lemma single_mem_range_invDiag (n : ℕ) :
    lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ) ∈
      LinearMap.range (invDiag : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) := by
  refine ⟨lp.single 2 n (n + 1 : ℝ), ?_⟩
  change invDiag (lp.single 2 n (n + 1 : ℝ)) = lp.single 2 n (1 : ℝ)
  rw [invDiag, lp.diagonalCLM_single, invSeq_apply, inv_mul_cancel₀ (by positivity)]

private lemma dense_range_invDiag :
    Dense (LinearMap.range (invDiag : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) :
      Set (lp (fun _ : ℕ ↦ ℝ) 2)) := by
  intro x
  refine mem_closure_of_tendsto (lp.hasSum_single (by norm_num) x) ?_
  refine Filter.Eventually.of_forall fun s ↦ ?_
  refine Submodule.sum_mem _ fun n _ ↦ ?_
  have hsmul : lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (x n) =
      x n • lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ) := by
    rw [← lp.single_smul, smul_eq_mul, mul_one]
  rw [hsmul]
  exact Submodule.smul_mem _ _ (single_mem_range_invDiag n)

private def harmonicVec : lp (fun _ : ℕ ↦ ℝ) 2 :=
  ⟨fun n : ℕ ↦ (n + 1 : ℝ)⁻¹, memℓp_gen <| by
    have hsum : Summable (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ ^ 2) := by
      simpa only [inv_pow, Nat.cast_add, Nat.cast_one] using
        (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 (by norm_num : 1 < (2 : ℕ)))
    refine hsum.congr fun n ↦ ?_
    simp only [ENNReal.toReal_ofNat, Real.rpow_two,
      Real.norm_of_nonneg (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ n + 1))]⟩

private lemma harmonicVec_apply (n : ℕ) : harmonicVec n = (n + 1 : ℝ)⁻¹ := rfl

private lemma harmonicVec_notMem_range_invDiag :
    harmonicVec ∉ LinearMap.range
      (invDiag : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) := by
  rintro ⟨x, hx⟩
  have hconst : ∀ n : ℕ, x n = 1 := fun n ↦ by
    have hn := congrArg (fun z : lp (fun _ : ℕ ↦ ℝ) 2 ↦ z n) hx
    change invDiag x n = harmonicVec n at hn
    rw [invDiag_apply, harmonicVec_apply] at hn
    have hne : (n + 1 : ℝ)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
    exact mul_left_cancel₀ hne (by simpa only [mul_one] using hn)
  have h0 : Tendsto (fun n : ℕ ↦ ‖x n‖ ^ (2 : ℝ≥0∞).toReal) atTop (𝓝 0) :=
    (lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) x).summable.tendsto_atTop_zero
  have h1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) := by
    refine h0.congr fun n ↦ ?_
    simp [hconst n]
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1)

private lemma not_isClosed_range_invDiag :
    ¬ IsClosed (LinearMap.range (invDiag : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) :
      Set (lp (fun _ : ℕ ↦ ℝ) 2)) :=
  fun hclosed ↦ harmonicVec_notMem_range_invDiag <| by
    have hmem : harmonicVec ∈ closure (LinearMap.range
        (invDiag : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) :
        Set (lp (fun _ : ℕ ↦ ℝ) 2)) := by
      rw [dense_range_invDiag.closure_eq]
      exact Set.mem_univ _
    exact SetLike.mem_coe.mp (hclosed.closure_eq ▸ hmem)

/-- **Positive infinite-dimensional witness on `ℓ²(ℕ, ℝ)`**: the rank-1 coordinate projection `K`
onto `ℝ ∙ lp.single 2 0 1` and its complementary hyperplane projection `Φ = id - K` satisfy
`IsCompactOperator K` and `K.range ⊔ Φ.range = ⊤`, with `Φ.range` closed and proper and
`Φ.range.comap K` closed, proper, and complemented. -/
theorem schaffer_l2Real_witness :
    let E := lp (fun _ : ℕ ↦ ℝ) 2
    ∃ (K Φ : E →L[ℝ] E),
      ¬ FiniteDimensional ℝ E ∧
      IsCompactOperator K ∧
      IsIdempotentElem K ∧
      Module.finrank ℝ (LinearMap.range (K : E →ₗ[ℝ] E)) = 1 ∧
      K ≠ 0 ∧
      LinearMap.range (K : E →ₗ[ℝ] E) ⊔ LinearMap.range (Φ : E →ₗ[ℝ] E) = ⊤ ∧
      IsCompl (LinearMap.range (K : E →ₗ[ℝ] E)) (LinearMap.range (Φ : E →ₗ[ℝ] E)) ∧
      IsClosed (LinearMap.range (Φ : E →ₗ[ℝ] E) : Set E) ∧
      LinearMap.range (Φ : E →ₗ[ℝ] E) ≠ ⊤ ∧
      IsClosed (((LinearMap.range (Φ : E →ₗ[ℝ] E)).comap (K : E →ₗ[ℝ] E) :
        Submodule ℝ E) : Set E) ∧
      ((LinearMap.range (Φ : E →ₗ[ℝ] E)).comap (K : E →ₗ[ℝ] E)).ClosedComplemented ∧
      ((LinearMap.range (Φ : E →ₗ[ℝ] E)).comap (K : E →ₗ[ℝ] E)) ≠ ⊤ := by
  intro E
  let e₀ : E := lp.single 2 0 (1 : ℝ)
  let K : E →L[ℝ] E :=
    (lp.singleContinuousLinearMap ℝ (fun _ : ℕ ↦ ℝ) 2 0).comp
      (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 0)
  let Φ : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - K
  have hKx : ∀ x : E, K x = x 0 • e₀ := fun x ↦ by
    change lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (x 0) = x 0 • e₀
    rw [← lp.single_smul, smul_eq_mul, mul_one]
  have he₀0 : e₀ 0 = 1 :=
    lp.single_apply_self (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)
  have hKe₀ : K e₀ = e₀ := by
    rw [hKx e₀, he₀0, one_smul]
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun z : E ↦ z 0) h0
    simp [he₀0] at h1
  have hK_ne : K ≠ 0 := fun h0 ↦ he₀_ne (by simpa [h0] using hKe₀.symm)
  have hK_idem : IsIdempotentElem K := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    change K (K x) = K x
    rw [hKx (K x), hKx x, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, he₀0, mul_one]
  have hK_range : LinearMap.range (K : E →ₗ[ℝ] E) = Submodule.span ℝ {e₀} := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      change K x ∈ Submodule.span ℝ {e₀}
      rw [hKx x]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · rw [Submodule.span_singleton_le_iff_mem]
      exact ⟨e₀, hKe₀⟩
  have hK_finrank : Module.finrank ℝ (LinearMap.range (K : E →ₗ[ℝ] E)) = 1 := by
    rw [hK_range]
    exact finrank_span_singleton he₀_ne
  have hK_cpt : IsCompactOperator K := by
    have hfin : FiniteDimensional ℝ (LinearMap.range (K : E →ₗ[ℝ] E)) := by
      rw [hK_range]
      infer_instance
    exact LinearMap.HasFiniteRange.isCompactOperator (Module.Finite.iff_fg.mp hfin)
  have hΦ_range : LinearMap.range (Φ : E →ₗ[ℝ] E) = LinearMap.ker (K : E →ₗ[ℝ] E) := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      change K (Φ x) = 0
      simp only [Φ, sub_apply, id_apply, map_sub]
      have hKK : K (K x) = K x := DFunLike.congr_fun hK_idem.eq x
      rw [hKK, sub_self]
    · intro x hx
      refine ⟨x, ?_⟩
      have hKx0 : K x = 0 := LinearMap.mem_ker.mp hx
      change x - K x = x
      rw [hKx0, sub_zero]
  have hcompl : IsCompl (LinearMap.range (K : E →ₗ[ℝ] E)) (LinearMap.range (Φ : E →ₗ[ℝ] E)) := by
    rw [hΦ_range]
    exact (ContinuousLinearMap.IsIdempotentElem.isTopCompl hK_idem).isCompl
  have hsup : LinearMap.range (K : E →ₗ[ℝ] E) ⊔ LinearMap.range (Φ : E →ₗ[ℝ] E) = ⊤ :=
    hcompl.sup_eq_top
  have he₀_not_Φ : e₀ ∉ LinearMap.range (Φ : E →ₗ[ℝ] E) := by
    rw [hΦ_range, LinearMap.mem_ker]
    change K e₀ ≠ 0
    rwa [hKe₀]
  have hΦ_ne_top : LinearMap.range (Φ : E →ₗ[ℝ] E) ≠ ⊤ := fun htop ↦
    he₀_not_Φ (htop.symm ▸ Submodule.mem_top)
  have hcomap_ne_top : (LinearMap.range (Φ : E →ₗ[ℝ] E)).comap (K : E →ₗ[ℝ] E) ≠ ⊤ := fun htop ↦ by
    have hmem : e₀ ∈ (LinearMap.range (Φ : E →ₗ[ℝ] E)).comap (K : E →ₗ[ℝ] E) :=
      htop.symm ▸ Submodule.mem_top
    rw [Submodule.mem_comap] at hmem
    change K e₀ ∈ LinearMap.range (Φ : E →ₗ[ℝ] E) at hmem
    rw [hKe₀] at hmem
    exact he₀_not_Φ hmem
  exact ⟨K, Φ, not_finiteDimensional_l2Real, hK_cpt, hK_idem, hK_finrank, hK_ne, hsup, hcompl,
    isClosed_range_right_of_surjective_coprod_of_isCompactOperator_left K Φ
      (surjective_coprod_of_sup_range_eq_top K Φ hsup) hK_cpt, hΦ_ne_top,
    isClosed_comap_of_sup_isCompactOperator K Φ hK_cpt hsup,
    closedComplemented_comap_of_sup_isCompactOperator K Φ hK_cpt hsup, hcomap_ne_top⟩

/-- **Sharpness counterexample 1 (omitting `IsCompactOperator K`)**: on `ℓ²(ℕ, ℝ)`, taking
`K = id` and the injective diagonal operator `(Φ x) n = (n + 1)⁻¹ * x n` satisfies
`K.range ⊔ Φ.range = ⊤`, yet `Φ.range.comap K = Φ.range` contains every `lp.single 2 n 1` (hence
is dense) while missing `(n ↦ (n + 1)⁻¹) ∈ ℓ²(ℕ, ℝ)`, so it is neither closed nor complemented. -/
theorem schaffer_l2Real_noncompact_sharp_witness :
    let E := lp (fun _ : ℕ ↦ ℝ) 2
    ∃ (K Φ : E →L[ℝ] E),
      ¬ IsCompactOperator K ∧
      Function.Injective Φ ∧
      (∀ x : E, ∀ n : ℕ, Φ x n = (n + 1 : ℝ)⁻¹ * x n) ∧
      LinearMap.range (K : E →ₗ[ℝ] E) ⊔ LinearMap.range (Φ : E →ₗ[ℝ] E) = ⊤ ∧
      (∀ n : ℕ, lp.single 2 n (1 : ℝ) ∈
        (LinearMap.range (Φ : E →ₗ[ℝ] E)).comap (K : E →ₗ[ℝ] E)) ∧
      Dense (((LinearMap.range (Φ : E →ₗ[ℝ] E)).comap (K : E →ₗ[ℝ] E) :
        Submodule ℝ E) : Set E) ∧
      (∃ w : E, (∀ n : ℕ, w n = (n + 1 : ℝ)⁻¹) ∧
        w ∉ (LinearMap.range (Φ : E →ₗ[ℝ] E)).comap (K : E →ₗ[ℝ] E)) ∧
      ¬ IsClosed (((LinearMap.range (Φ : E →ₗ[ℝ] E)).comap (K : E →ₗ[ℝ] E) :
        Submodule ℝ E) : Set E) ∧
      ¬ ((LinearMap.range (Φ : E →ₗ[ℝ] E)).comap (K : E →ₗ[ℝ] E)).ClosedComplemented := by
  intro E
  let K : E →L[ℝ] E := ContinuousLinearMap.id ℝ E
  let Φ : E →L[ℝ] E := invDiag
  have hK_not_cpt : ¬ IsCompactOperator K := fun hK ↦
    not_finiteDimensional_l2Real (FiniteDimensional.of_isCompactOperator_id (𝕜 := ℝ) (E := E) hK)
  have hcomap_eq :
      (LinearMap.range (Φ : E →ₗ[ℝ] E)).comap (K : E →ₗ[ℝ] E) =
        LinearMap.range (invDiag : E →ₗ[ℝ] E) := by
    ext x
    rw [Submodule.mem_comap]
    rfl
  have hsup : LinearMap.range (K : E →ₗ[ℝ] E) ⊔ LinearMap.range (Φ : E →ₗ[ℝ] E) = ⊤ := by
    have hK_top : LinearMap.range (K : E →ₗ[ℝ] E) = ⊤ := LinearMap.range_eq_top.mpr fun x ↦ ⟨x, rfl⟩
    rw [hK_top, top_sup_eq]
  have hnot_closed :
      ¬ IsClosed (((LinearMap.range (Φ : E →ₗ[ℝ] E)).comap (K : E →ₗ[ℝ] E) :
        Submodule ℝ E) : Set E) := by
    rw [hcomap_eq]
    exact not_isClosed_range_invDiag
  refine ⟨K, Φ, hK_not_cpt, invDiag_injective, invDiag_apply, hsup, ?_, ?_, ?_, hnot_closed, ?_⟩
  · intro n
    rw [hcomap_eq]
    exact single_mem_range_invDiag n
  · rw [hcomap_eq]
    exact dense_range_invDiag
  · refine ⟨harmonicVec, harmonicVec_apply, ?_⟩
    rw [hcomap_eq]
    exact harmonicVec_notMem_range_invDiag
  · exact fun hc ↦ hnot_closed hc.isClosed

/-- **Sharpness counterexample 2 (omitting `K.range ⊔ Φ.range = ⊤`)**: on `ℓ²(ℕ, ℝ)`, taking the
compact injective diagonal operator `(K x) n = (n + 1)⁻¹ * x n` and
`(Φ x) n = ((n + 1)⁻¹) ^ 2 * x n` (`Φ = K ∘ K`) gives `IsCompactOperator K` while
`K.range ⊔ Φ.range = K.range ≠ ⊤`; then `Φ.range.comap K = K.range` contains every
`lp.single 2 n 1` (hence is dense) while missing `(n ↦ (n + 1)⁻¹) ∈ ℓ²(ℕ, ℝ)`, so it is neither
closed nor complemented. -/
theorem schaffer_l2Real_nonsup_sharp_witness :
    let E := lp (fun _ : ℕ ↦ ℝ) 2
    ∃ (K Φ : E →L[ℝ] E),
      IsCompactOperator K ∧
      Function.Injective Φ ∧
      (∀ x : E, ∀ n : ℕ, K x n = (n + 1 : ℝ)⁻¹ * x n) ∧
      (∀ x : E, ∀ n : ℕ, Φ x n = ((n + 1 : ℝ)⁻¹) ^ 2 * x n) ∧
      LinearMap.range (K : E →ₗ[ℝ] E) ⊔ LinearMap.range (Φ : E →ₗ[ℝ] E) ≠ ⊤ ∧
      (∀ n : ℕ, lp.single 2 n (1 : ℝ) ∈
        (LinearMap.range (Φ : E →ₗ[ℝ] E)).comap (K : E →ₗ[ℝ] E)) ∧
      Dense (((LinearMap.range (Φ : E →ₗ[ℝ] E)).comap (K : E →ₗ[ℝ] E) :
        Submodule ℝ E) : Set E) ∧
      (∃ w : E, (∀ n : ℕ, w n = (n + 1 : ℝ)⁻¹) ∧
        w ∉ (LinearMap.range (Φ : E →ₗ[ℝ] E)).comap (K : E →ₗ[ℝ] E)) ∧
      ¬ IsClosed (((LinearMap.range (Φ : E →ₗ[ℝ] E)).comap (K : E →ₗ[ℝ] E) :
        Submodule ℝ E) : Set E) ∧
      ¬ ((LinearMap.range (Φ : E →ₗ[ℝ] E)).comap (K : E →ₗ[ℝ] E)).ClosedComplemented := by
  intro E
  let K : E →L[ℝ] E := invDiag
  let Φ : E →L[ℝ] E := invDiag.comp invDiag
  have hΦ_apply : ∀ x : E, ∀ n : ℕ, Φ x n = ((n + 1 : ℝ)⁻¹) ^ 2 * x n := fun x n ↦ by
    change invDiag (invDiag x) n = _
    rw [invDiag_apply, invDiag_apply]
    ring
  have hΦ_le : LinearMap.range (Φ : E →ₗ[ℝ] E) ≤ LinearMap.range (K : E →ₗ[ℝ] E) := by
    rintro _ ⟨y, rfl⟩
    exact ⟨invDiag y, rfl⟩
  have hsup_ne : LinearMap.range (K : E →ₗ[ℝ] E) ⊔ LinearMap.range (Φ : E →ₗ[ℝ] E) ≠ ⊤ := by
    rw [sup_of_le_left hΦ_le]
    intro htop
    exact harmonicVec_notMem_range_invDiag (htop.symm ▸ Submodule.mem_top)
  have hcomap_eq :
      (LinearMap.range (Φ : E →ₗ[ℝ] E)).comap (K : E →ₗ[ℝ] E) =
        LinearMap.range (invDiag : E →ₗ[ℝ] E) := by
    ext x
    simp only [Submodule.mem_comap, LinearMap.mem_range, coe_coe]
    constructor
    · rintro ⟨y, hy⟩
      change invDiag (invDiag y) = invDiag x at hy
      exact ⟨y, invDiag_injective hy⟩
    · rintro ⟨y, hy⟩
      refine ⟨y, ?_⟩
      change invDiag (invDiag y) = invDiag x
      rw [hy]
  have hnot_closed :
      ¬ IsClosed (((LinearMap.range (Φ : E →ₗ[ℝ] E)).comap (K : E →ₗ[ℝ] E) :
        Submodule ℝ E) : Set E) := by
    rw [hcomap_eq]
    exact not_isClosed_range_invDiag
  refine ⟨K, Φ, isCompactOperator_invDiag, invDiag_injective.comp invDiag_injective,
    invDiag_apply, hΦ_apply, hsup_ne, ?_, ?_, ?_, hnot_closed, ?_⟩
  · intro n
    rw [hcomap_eq]
    exact single_mem_range_invDiag n
  · rw [hcomap_eq]
    exact dense_range_invDiag
  · refine ⟨harmonicVec, harmonicVec_apply, ?_⟩
    rw [hcomap_eq]
    exact harmonicVec_notMem_range_invDiag
  · exact fun hc ↦ hnot_closed hc.isClosed

end Witnesses

end ContinuousLinearMap

end
