/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.RiccatiDecoupling.MatrixPencil

import Mathlib.Analysis.Calculus.Deriv.Pow
import PaperLib.Analysis.Spectral.RiccatiDecoupling.NilpotentSylvester
import TauCeti.Analysis.Complex.ImplicitFunction

/-!
# Analytic Riccati Decoupling, Invariant-Basis Continuation, and Three-Block Deflation

Holomorphic implicit-function decoupling theorems and concrete witnesses built on top of
`PaperLib.Analysis.Spectral.RiccatiDecoupling.MatrixPencil` and
`PaperLib.Analysis.Spectral.RiccatiDecoupling.NilpotentSylvester`:

1. **Holomorphic Stewart--Sun Riccati block-triangular decoupling**: analytic continuation of
   block upper-triangularizing Riccati shears `P` near `z₀` under coprimality of diagonal block
   characteristic polynomials, with exact first-order Sylvester derivatives.
2. **Analytic invariant-basis continuation**: both with pre-supplied complementary basis and
   standalone under full column rank and coprimality.
3. **Analytic three-block nilpotent--unit--nilpotent pencil deflating decoupling**: simultaneous
   block-elimination shears `(X₁, X₂)` and deflated middle block `Θ̂` with exact first-order
   standard and generalized nilpotent Sylvester equations.
4. **Concrete `Fin 2` witnesses**: positive coprime analytic Riccati witness and non-coprime
   branch-point sharpness counterexample.

## Main declarations

* `Matrix.exists_analyticAt_riccati_decoupling`: holomorphic Riccati block-triangular decoupling
  and first-order Sylvester derivative equation.
* `Matrix.exists_analyticAt_invariantBasis_of_isCoprime`: analytic invariant-basis continuation
  from a pre-supplied complementary invariant splitting.
* `Matrix.exists_analyticAt_invariantBasis_of_rank_isCoprime`: standalone analytic invariant-basis
  continuation from full column rank and coprime factor characteristic polynomials.
* `Matrix.exists_analyticAt_threeBlock_deflating_decoupling`: holomorphic three-block
  nilpotent--unit--nilpotent pencil deflating decoupling and first-order Sylvester equations.
* `Matrix.analyticRiccati_positive_witness_finTwo`: concrete positive `Fin 2` witness.
* `Matrix.analyticRiccati_nonCoprime_sharpness_witness`: concrete non-coprime sharpness witness.

## References

* Hongguo Xu, *Invariant subspace perturbation of a matrix with Jordan blocks*, arXiv:2311.12219
  (2023) (source licensed under CC0 1.0).
-/

public section

open Filter Metric Set Topology
open scoped Polynomial

namespace Matrix

/-! ### 5. Analytic Riccati decoupling, invariant-basis continuation, and 3-block deflation -/

section AnalyticRiccatiDecoupling

open scoped Matrix.Norms.Elementwise

private noncomputable def matrixProdCLE (l m : Type*) : Matrix l m ℂ ≃L[ℂ] (l × m → ℂ) where
  toLinearEquiv :=
    { toFun := fun M p ↦ M p.1 p.2, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      invFun := fun f ↦ Matrix.of fun i j ↦ f (i, j), left_inv := fun _ ↦ rfl,
      right_inv := fun _ ↦ rfl }
  continuous_toFun := continuous_pi fun p ↦ continuous_id.matrix_elem p.1 p.2
  continuous_invFun := continuous_matrix fun i j ↦ continuous_apply (i, j)

private lemma hasDerivAt_matrix_of_entrywise {l m : Type*}
    {A : ℂ → Matrix l m ℂ} {A' : Matrix l m ℂ} {z : ℂ}
    (h : ∀ i j, HasDerivAt (fun t ↦ A t i j) (A' i j) z) : HasDerivAt A A' z := by
  let e := matrixProdCLE l m
  simp only [HasDerivAt, HasDerivAtFilter, hasFDerivAtFilter_iff_isLittleOTVS,
    ContinuousLinearMap.toSpanSingleton_apply] at h ⊢
  have hpi : (fun p : ℂ × ℂ ↦ (e (A p.1 - A p.2 - (p.1 - p.2) • A') : l × m → ℂ))
      =o[ℂ; 𝓝 z ×ˢ pure z] fun p ↦ p.1 - p.2 := by
    rw [show (fun p : ℂ × ℂ ↦ (e (A p.1 - A p.2 - (p.1 - p.2) • A') : l × m → ℂ)) =
      fun p q ↦ A p.1 q.1 q.2 - A p.2 q.1 q.2 - (p.1 - p.2) * A' q.1 q.2 from by ext p q; rfl]
    exact Asymptotics.IsLittleOTVS.pi fun q ↦ h q.1 q.2
  have h2 := e.symm.toContinuousLinearMap.isBigOTVS_fun_comp.trans_isLittleOTVS hpi
  rw [show (fun p : ℂ × ℂ ↦ e.symm.toContinuousLinearMap
      (e (A p.1 - A p.2 - (p.1 - p.2) • A'))) =
      fun p : ℂ × ℂ ↦ A p.1 - A p.2 - (p.1 - p.2) • A' from
    funext fun p ↦ e.symm_apply_apply _] at h2; exact h2

private lemma hasDerivAt_matrix_entry {l m : Type*}
    {A : ℂ → Matrix l m ℂ} {A' : Matrix l m ℂ} {z : ℂ}
    (hA : HasDerivAt A A' z) (i : l) (j : m) : HasDerivAt (fun t ↦ A t i j) (A' i j) z := by
  let e := matrixProdCLE l m
  simp only [HasDerivAt, HasDerivAtFilter, hasFDerivAtFilter_iff_isLittleOTVS,
    ContinuousLinearMap.toSpanSingleton_apply] at hA ⊢
  have h1 := e.toContinuousLinearMap.isBigOTVS_fun_comp.trans_isLittleOTVS hA
  rw [show (fun p : ℂ × ℂ ↦ (e.toContinuousLinearMap (A p.1 - A p.2 - (p.1 - p.2) • A') :
      l × m → ℂ)) = fun p q ↦ A p.1 q.1 q.2 - A p.2 q.1 q.2 - (p.1 - p.2) * A' q.1 q.2 from by
    ext p q; rfl] at h1
  exact Asymptotics.isLittleOTVS_pi.mp h1 (i, j)

private lemma matrix_deriv_of_hasDerivAt {l m : Type*} {A : ℂ → Matrix l m ℂ}
    {A' : Matrix l m ℂ} {z : ℂ} (h : HasDerivAt A A' z) : deriv A z = A' := by
  rw [deriv, h.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, one_smul]

private lemma matrix_deriv_eq_zero_of_eventuallyEq {l m : Type*} {A : ℂ → Matrix l m ℂ}
    {z : ℂ} (h : A =ᶠ[𝓝 z] 0) : deriv A z = 0 := by rw [deriv, h.fderiv_eq, fderiv_zero]; rfl

private lemma hasDerivAt_matrix_const {l m : Type*} (z : ℂ) (A : Matrix l m ℂ) :
    HasDerivAt (fun _ : ℂ ↦ A) 0 z :=
  hasDerivAt_matrix_of_entrywise fun i j ↦ hasDerivAt_const z (A i j)

private lemma hasDerivAt_matrix_of_analyticAt {l m : Type*} [Fintype l] [Fintype m]
    {A : ℂ → Matrix l m ℂ} {z : ℂ} (hA : AnalyticAt ℂ A z) : HasDerivAt A (deriv A z) z := by
  have hmat := hasDerivAt_matrix_of_entrywise fun i j ↦
    (analyticAt_iff.mp hA i j).differentiableAt.hasDerivAt
  rwa [matrix_deriv_of_hasDerivAt hmat]

private lemma hasDerivAt_matrix_add' {l m : Type*} {A B : ℂ → Matrix l m ℂ} {A' B' : Matrix l m ℂ}
    {z : ℂ} (hA : HasDerivAt A A' z) (hB : HasDerivAt B B' z) :
    HasDerivAt (fun t ↦ A t + B t) (A' + B') z :=
  hasDerivAt_matrix_of_entrywise fun i j ↦
    (hasDerivAt_matrix_entry hA i j).fun_add (hasDerivAt_matrix_entry hB i j)

private lemma hasDerivAt_matrix_sub {l m : Type*} {A B : ℂ → Matrix l m ℂ} {A' B' : Matrix l m ℂ}
    {z : ℂ} (hA : HasDerivAt A A' z) (hB : HasDerivAt B B' z) :
    HasDerivAt (fun t ↦ A t - B t) (A' - B') z :=
  hasDerivAt_matrix_of_entrywise fun i j ↦
    (hasDerivAt_matrix_entry hA i j).fun_sub (hasDerivAt_matrix_entry hB i j)

private lemma hasDerivAt_matrix_mul {l m n : Type*} [Fintype m] {A : ℂ → Matrix l m ℂ}
    {B : ℂ → Matrix m n ℂ} {A' : Matrix l m ℂ} {B' : Matrix m n ℂ} {z : ℂ}
    (hA : HasDerivAt A A' z) (hB : HasDerivAt B B' z) :
    HasDerivAt (fun t ↦ A t * B t) (A' * B z + A z * B') z := by
  refine hasDerivAt_matrix_of_entrywise fun i j ↦ ?_
  simp only [Matrix.mul_apply, Matrix.add_apply]; rw [← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ ↦
    (hasDerivAt_matrix_entry hA i k).mul (hasDerivAt_matrix_entry hB k j)

private lemma hasDerivAt_matrix_const_mul {l m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix l m ℂ) {B : ℂ → Matrix m n ℂ} {z : ℂ} (hB : AnalyticAt ℂ B z) :
    HasDerivAt (fun t ↦ A * B t) (A * deriv B z) z := by
  simpa using
    hasDerivAt_matrix_mul (hasDerivAt_matrix_const z A) (hasDerivAt_matrix_of_analyticAt hB)

private lemma hasDerivAt_matrix_mul_of_eq_zero_right {l m n : Type*} [Fintype l] [Fintype m]
    [Fintype n] {A : ℂ → Matrix l m ℂ} {B : ℂ → Matrix m n ℂ} {z : ℂ}
    (hA : AnalyticAt ℂ A z) (hB : AnalyticAt ℂ B z) (hBz : B z = 0) :
    HasDerivAt (fun t ↦ A t * B t) (A z * deriv B z) z := by
  simpa [hBz] using
    hasDerivAt_matrix_mul (hasDerivAt_matrix_of_analyticAt hA) (hasDerivAt_matrix_of_analyticAt hB)

private lemma hasDerivAt_matrix_mul_of_eq_zero_both {l m n : Type*} [Fintype l] [Fintype m]
    [Fintype n] {A : ℂ → Matrix l m ℂ} {B : ℂ → Matrix m n ℂ} {z : ℂ}
    (hA : AnalyticAt ℂ A z) (hB : AnalyticAt ℂ B z) (hAz : A z = 0) (hBz : B z = 0) :
    HasDerivAt (fun t ↦ A t * B t) 0 z := by
  simpa [hAz, hBz] using
    hasDerivAt_matrix_mul (hasDerivAt_matrix_of_analyticAt hA) (hasDerivAt_matrix_of_analyticAt hB)

private lemma hasDerivAt_matrix_pert_mul {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    (A : Matrix l m ℂ) {E : ℂ → Matrix l m ℂ} {X : ℂ → Matrix m n ℂ}
    (hE : AnalyticAt ℂ E 0) (hX : AnalyticAt ℂ X 0) (hE0 : E 0 = 0) (hX0 : X 0 = 0) :
    HasDerivAt (fun z ↦ (A + E z) * X z) (A * deriv X 0) 0 := by
  simpa [hE0] using hasDerivAt_matrix_mul_of_eq_zero_right (analyticAt_const.add hE) hX hX0

private lemma isBoundedBilinearMap_matrix_mul {l m n : Type*} [Fintype l] [Fintype m] [Fintype n] :
    IsBoundedBilinearMap ℂ (fun p : Matrix l m ℂ × Matrix m n ℂ ↦ p.1 * p.2) where
  add_left := Matrix.add_mul
  smul_left _ _ _ := by rw [Matrix.smul_mul]
  add_right := Matrix.mul_add
  smul_right _ _ _ := by rw [Matrix.mul_smul]
  bound := by
    refine ⟨max (Fintype.card m : ℝ) 1, by positivity, fun A B ↦ ?_⟩
    dsimp only; rw [Matrix.norm_le_iff (by positivity)]; intro i j; rw [Matrix.mul_apply]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ k ∈ (Finset.univ : Finset m), ‖A i k * B k j‖ ≤ ‖A‖ * ‖B‖ := fun k _ ↦ by
      rw [norm_mul]; exact mul_le_mul (Matrix.norm_apply_le_norm A) (Matrix.norm_apply_le_norm B)
        (norm_nonneg _) (norm_nonneg _)
    refine (Finset.sum_le_sum hterm).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg A)) (norm_nonneg B)

private noncomputable def matrixMulLeftCLM {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    (A : Matrix l m ℂ) : Matrix m n ℂ →L[ℂ] Matrix l n ℂ :=
  isBoundedBilinearMap_matrix_mul.toContinuousLinearMap A

private noncomputable def matrixMulRightCLM {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    (B : Matrix m n ℂ) : Matrix l m ℂ →L[ℂ] Matrix l n ℂ :=
  isBoundedBilinearMap_matrix_mul.toContinuousLinearMap.flip B

@[simp]
private lemma matrixMulLeftCLM_apply {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    (A : Matrix l m ℂ) (X : Matrix m n ℂ) : matrixMulLeftCLM A X = A * X := rfl

@[simp]
private lemma matrixMulRightCLM_apply {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    (B : Matrix m n ℂ) (X : Matrix l m ℂ) : matrixMulRightCLM B X = X * B := rfl

private lemma hasFDerivAt_matrix_mul {E l m n : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Finite l] [Fintype m] [Finite n] {A : E → Matrix l m ℂ} {B : E → Matrix m n ℂ}
    {A' : E →L[ℂ] Matrix l m ℂ} {B' : E →L[ℂ] Matrix m n ℂ} {x : E}
    (hA : HasFDerivAt A A' x) (hB : HasFDerivAt B B' x)
    (L : E →L[ℂ] Matrix l n ℂ) (hL : ∀ H, L H = A x * B' H + A' H * B x) :
    HasFDerivAt (fun t ↦ A t * B t) L x := by
  have := Fintype.ofFinite l; have := Fintype.ofFinite n
  change HasFDerivAt ((fun p : Matrix l m ℂ × Matrix m n ℂ ↦ p.1 * p.2) ∘ fun t ↦ (A t, B t)) _ x
  refine ((isBoundedBilinearMap_matrix_mul.hasFDerivAt (A x, B x)).comp x
    (hA.prodMk hB)).congr_fderiv ?_
  ext1 H; exact (hL H).symm

private lemma hasFDerivAt_matrix_mul_const_left {E l m n : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [Fintype l] [Fintype m] [Fintype n] (A : Matrix l m ℂ)
    {B : E → Matrix m n ℂ} {B' : E →L[ℂ] Matrix m n ℂ} {x : E} (hB : HasFDerivAt B B' x) :
    HasFDerivAt (fun t ↦ A * B t) (matrixMulLeftCLM A ∘L B') x :=
  hasFDerivAt_matrix_mul (hasFDerivAt_const A x) hB _ fun H ↦ by simp

private lemma hasFDerivAt_matrix_mul_const_right {E l m n : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [Fintype l] [Fintype m] [Fintype n] {A : E → Matrix l m ℂ}
    {A' : E →L[ℂ] Matrix l m ℂ} {x : E} (hA : HasFDerivAt A A' x) (B : Matrix m n ℂ) :
    HasFDerivAt (fun t ↦ A t * B) (matrixMulRightCLM B ∘L A') x :=
  hasFDerivAt_matrix_mul hA (hasFDerivAt_const B x) _ fun H ↦ by simp

private lemma hasFDerivAt_matrix_mul_zero_left {E l m n : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [Fintype l] [Fintype m] [Fintype n] {A : E → Matrix l m ℂ}
    {B : E → Matrix m n ℂ} {A' : E →L[ℂ] Matrix l m ℂ} {B' : E →L[ℂ] Matrix m n ℂ} {x : E}
    (hA : HasFDerivAt A A' x) (hB : HasFDerivAt B B' x) (hAx : A x = 0) :
    HasFDerivAt (fun t ↦ A t * B t) (matrixMulRightCLM (B x) ∘L A') x :=
  hasFDerivAt_matrix_mul hA hB _ fun H ↦ by simp [hAx]

private lemma hasFDerivAt_quadratic_zero {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂]
    (A : Matrix m₁ m₂ ℂ) : HasFDerivAt (fun X : Matrix m₂ m₁ ℂ ↦ X * A * X) (0 : _ →L[ℂ] _) 0 :=
  hasFDerivAt_matrix_mul (hasFDerivAt_matrix_mul_const_right (hasFDerivAt_id _) A)
    (hasFDerivAt_id _) 0 fun H ↦ by simp

/-- **Analytic Riccati decoupling**: given matrix families `M₁₁, M₁₂, M₂₁, M₂₂` analytic at `z₀`
with `M₂₁ z₀ = 0` and `IsCoprime (M₁₁ z₀).charpoly (M₂₂ z₀).charpoly`, yields `P` analytic at
`z₀` with `P z₀ = 0` block-triangularizing the block matrix near `z₀` and solving the first-order
Sylvester equation. -/
theorem exists_analyticAt_riccati_decoupling {m₁ m₂ : Type*}
    [Fintype m₁] [Fintype m₂] [DecidableEq m₁] [DecidableEq m₂]
    {M₁₁ : ℂ → Matrix m₁ m₁ ℂ} {M₁₂ : ℂ → Matrix m₁ m₂ ℂ}
    {M₂₁ : ℂ → Matrix m₂ m₁ ℂ} {M₂₂ : ℂ → Matrix m₂ m₂ ℂ} {z₀ : ℂ}
    (h₁₁ : AnalyticAt ℂ M₁₁ z₀) (h₁₂ : AnalyticAt ℂ M₁₂ z₀)
    (h₂₁ : AnalyticAt ℂ M₂₁ z₀) (h₂₂ : AnalyticAt ℂ M₂₂ z₀) (hM₂₁ : M₂₁ z₀ = 0)
    (hcop : IsCoprime (M₁₁ z₀).charpoly (M₂₂ z₀).charpoly) :
    ∃ P : ℂ → Matrix m₂ m₁ ℂ, AnalyticAt ℂ P z₀ ∧ P z₀ = 0 ∧
      (∀ᶠ z in 𝓝 z₀,
        M₂₂ z * P z - P z * M₁₁ z - P z * M₁₂ z * P z + M₂₁ z = 0 ∧
        fromBlocks (M₁₁ z) (M₁₂ z) (M₂₁ z) (M₂₂ z) * fromBlocks 1 0 (P z) 1 =
          fromBlocks 1 0 (P z) 1 *
            fromBlocks (M₁₁ z + M₁₂ z * P z) (M₁₂ z) 0 (M₂₂ z - P z * M₁₂ z)) ∧
      M₂₂ z₀ * deriv P z₀ - deriv P z₀ * M₁₁ z₀ + deriv M₂₁ z₀ = 0 := by
  let G : ℂ × Matrix m₂ m₁ ℂ → Matrix m₂ m₁ ℂ :=
    fun p ↦ M₂₂ p.1 * p.2 - p.2 * M₁₁ p.1 - p.2 * M₁₂ p.1 * p.2 + M₂₁ p.1
  have hG0 : G (z₀, 0) = 0 := by simp [G, hM₂₁]
  have hG_diff : ∀ᶠ p in 𝓝 (z₀, (0 : Matrix m₂ m₁ ℂ)), DifferentiableAt ℂ G p := by
    have afst : AnalyticAt ℂ (Prod.fst : ℂ × Matrix m₂ m₁ ℂ → ℂ) (z₀, 0) := analyticAt_fst
    exact ((((analyticAt_fun_mul (h₂₂.comp_of_eq afst rfl) analyticAt_snd).sub
      (analyticAt_fun_mul analyticAt_snd (h₁₁.comp_of_eq afst rfl))).sub
      (analyticAt_fun_mul (analyticAt_fun_mul analyticAt_snd (h₁₂.comp_of_eq afst rfl))
        analyticAt_snd)).add (h₂₁.comp_of_eq afst rfl)).eventually_analyticAt.mono fun _ h ↦
      h.differentiableAt
  let eSylv := sylvesterEquivOfIsCoprimeCharpoly (M₂₂ z₀) (M₁₁ z₀) hcop.symm
  let eCLM : Matrix m₂ m₁ ℂ ≃L[ℂ] Matrix m₂ m₁ ℂ := eSylv.toContinuousLinearEquiv
  have hpart : fderiv ℂ G (z₀, 0) ∘L ContinuousLinearMap.inr ℂ ℂ (Matrix m₂ m₁ ℂ) =
      (eCLM : Matrix m₂ m₁ ℂ →L[ℂ] Matrix m₂ m₁ ℂ) := by
    have hG_slice : HasFDerivAt (fun X : Matrix m₂ m₁ ℂ ↦ G (z₀, X))
        (eCLM : Matrix m₂ m₁ ℂ →L[ℂ] Matrix m₂ m₁ ℂ) 0 := by
      let L : Matrix m₂ m₁ ℂ →L[ℂ] Matrix m₂ m₁ ℂ := eCLM
      have hlin : HasFDerivAt (fun X : Matrix m₂ m₁ ℂ ↦ M₂₂ z₀ * X - X * M₁₁ z₀) L 0 := by
        convert L.hasFDerivAt using 1; ext X; simp [L, eCLM, eSylv]
      exact ((hlin.sub (hasFDerivAt_quadratic_zero (M₁₂ z₀))).add
        (hasFDerivAt_const (M₂₁ z₀) 0)).congr_fderiv
        (ContinuousLinearMap.ext fun H ↦ by change eCLM H - 0 + 0 = eCLM H; simp)
    exact (hG_diff.self_of_nhds.hasFDerivAt.comp 0
      (hasFDerivAt_prodMk_right z₀ (0 : Matrix m₂ m₁ ℂ))).unique hG_slice
  obtain ⟨ψ, hψ_an, hψ0, hψ_eq, _⟩ :=
    TauCeti.exists_jointImplicitFunction_of_eventually_differentiableAt hG_diff ⟨eCLM, hpart.symm⟩
  let P : ℂ → Matrix m₂ m₁ ℂ := fun z ↦ ψ (z, 0)
  have hP_an : AnalyticAt ℂ P z₀ := by
    have hψ_at : AnalyticAt ℂ ψ (z₀, 0) := by simpa [hG0] using hψ_an.self_of_nhds
    exact hψ_at.fun_comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
  have hP0 : P z₀ = 0 := by simpa [P, hG0] using hψ0
  have hP_ric : ∀ᶠ z in 𝓝 z₀, G (z, P z) = 0 := by
    have htend : Tendsto (fun z : ℂ ↦ (z, (0 : Matrix m₂ m₁ ℂ))) (𝓝 z₀)
        (𝓝 (z₀, G (z₀, 0))) := by rw [hG0]; exact tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [htend.eventually hψ_eq] with z hz; exact hz
  refine ⟨P, hP_an, hP0, ?_, ?_⟩
  · filter_upwards [hP_ric] with z hz; refine ⟨hz, ?_⟩
    rw [fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    congr 1
    · rw [Matrix.mul_add, ← Matrix.mul_assoc, ← sub_eq_zero]; dsimp only [G] at hz
      rw [← hz]; abel
    · abel
  · have hd_zero : deriv (fun z ↦ G (z, P z)) z₀ = 0 :=
      matrix_deriv_eq_zero_of_eventuallyEq hP_ric
    have hd1 := hasDerivAt_matrix_mul_of_eq_zero_right h₂₂ hP_an hP0
    have hd2 : HasDerivAt (fun z ↦ P z * M₁₁ z) (deriv P z₀ * M₁₁ z₀) z₀ := by
      simpa [hP0] using hasDerivAt_matrix_mul (hasDerivAt_matrix_of_analyticAt hP_an)
        (hasDerivAt_matrix_of_analyticAt h₁₁)
    have hd3 := hasDerivAt_matrix_mul_of_eq_zero_both (analyticAt_fun_mul hP_an h₁₂) hP_an
      (by simp [hP0]) hP0
    have hdG := hasDerivAt_matrix_add' (hasDerivAt_matrix_sub (hasDerivAt_matrix_sub hd1 hd2) hd3)
      (hasDerivAt_matrix_of_analyticAt h₂₁)
    dsimp only [G] at hd_zero; rw [matrix_deriv_of_hasDerivAt hdG, sub_zero] at hd_zero
    exact hd_zero

/-- **Analytic invariant basis continuation with pre-supplied complementary basis**. -/
theorem exists_analyticAt_invariantBasis_of_isCoprime {n r rc : Type*}
    [Fintype n] [Fintype r] [Fintype rc] [DecidableEq n] [DecidableEq r] [DecidableEq rc]
    {M : ℂ → Matrix n n ℂ} {z₀ : ℂ} (hM : AnalyticAt ℂ M z₀)
    {Φ₀ : Matrix n r ℂ} {Ω₀ : Matrix r r ℂ} {Φc : Matrix n rc ℂ} {Ωc : Matrix rc rc ℂ}
    {Ψ₀ : Matrix r n ℂ} {Ψc : Matrix rc n ℂ}
    (hΨ₀Φ₀ : Ψ₀ * Φ₀ = 1) (hΨcΦc : Ψc * Φc = 1) (hΨ₀Φc : Ψ₀ * Φc = 0) (hΨcΦ₀ : Ψc * Φ₀ = 0)
    (hsum : Φ₀ * Ψ₀ + Φc * Ψc = 1) (hMΦ₀ : M z₀ * Φ₀ = Φ₀ * Ω₀) (hMΦc : M z₀ * Φc = Φc * Ωc)
    (hcop : IsCoprime Ω₀.charpoly Ωc.charpoly) :
    ∃ (Φ : ℂ → Matrix n r ℂ) (Ω : ℂ → Matrix r r ℂ),
      AnalyticAt ℂ Φ z₀ ∧ AnalyticAt ℂ Ω z₀ ∧ Φ z₀ = Φ₀ ∧ Ω z₀ = Ω₀ ∧
        (∀ᶠ z in 𝓝 z₀, M z * Φ z = Φ z * Ω z ∧ Ψ₀ * Φ z = 1 ∧ Φ z = Φ₀ + Φc * (Ψc * Φ z)) ∧
        deriv Ω z₀ = Ψ₀ * deriv M z₀ * Φ₀ ∧
        Ωc * (Ψc * deriv Φ z₀) - (Ψc * deriv Φ z₀) * Ω₀ + Ψc * deriv M z₀ * Φ₀ = 0 := by
  let M₁₁ : ℂ → Matrix r r ℂ := fun z ↦ Ψ₀ * M z * Φ₀
  let M₁₂ : ℂ → Matrix r rc ℂ := fun z ↦ Ψ₀ * M z * Φc
  let M₂₁ : ℂ → Matrix rc r ℂ := fun z ↦ Ψc * M z * Φ₀
  let M₂₂ : ℂ → Matrix rc rc ℂ := fun z ↦ Ψc * M z * Φc
  have h₁₁ : AnalyticAt ℂ M₁₁ z₀ :=
    analyticAt_fun_mul (analyticAt_fun_mul analyticAt_const hM) analyticAt_const
  have h₁₂ : AnalyticAt ℂ M₁₂ z₀ :=
    analyticAt_fun_mul (analyticAt_fun_mul analyticAt_const hM) analyticAt_const
  have h₂₁ : AnalyticAt ℂ M₂₁ z₀ :=
    analyticAt_fun_mul (analyticAt_fun_mul analyticAt_const hM) analyticAt_const
  have h₂₂ : AnalyticAt ℂ M₂₂ z₀ :=
    analyticAt_fun_mul (analyticAt_fun_mul analyticAt_const hM) analyticAt_const
  have hM₁₁_0 : M₁₁ z₀ = Ω₀ := by
    simp only [M₁₁]; rw [Matrix.mul_assoc, hMΦ₀, ← Matrix.mul_assoc, hΨ₀Φ₀, Matrix.one_mul]
  have hM₁₂_0 : M₁₂ z₀ = 0 := by
    simp only [M₁₂]; rw [Matrix.mul_assoc, hMΦc, ← Matrix.mul_assoc, hΨ₀Φc, Matrix.zero_mul]
  have hM₂₁_0 : M₂₁ z₀ = 0 := by
    simp only [M₂₁]; rw [Matrix.mul_assoc, hMΦ₀, ← Matrix.mul_assoc, hΨcΦ₀, Matrix.zero_mul]
  have hM₂₂_0 : M₂₂ z₀ = Ωc := by
    simp only [M₂₂]; rw [Matrix.mul_assoc, hMΦc, ← Matrix.mul_assoc, hΨcΦc, Matrix.one_mul]
  obtain ⟨P, hP_an, hP0, hP_ric, hP_deriv⟩ :=
    exists_analyticAt_riccati_decoupling h₁₁ h₁₂ h₂₁ h₂₂ hM₂₁_0 (by rwa [hM₁₁_0, hM₂₂_0])
  let Φ : ℂ → Matrix n r ℂ := fun z ↦ Φ₀ + Φc * P z
  let Ω : ℂ → Matrix r r ℂ := fun z ↦ M₁₁ z + M₁₂ z * P z
  refine ⟨Φ, Ω, analyticAt_const.add (analyticAt_fun_mul analyticAt_const hP_an),
    h₁₁.add (analyticAt_fun_mul h₁₂ hP_an), by simp [Φ, hP0], by simp [Ω, hM₁₁_0, hP0], ?_, ?_, ?_⟩
  · filter_upwards [hP_ric] with z ⟨hz, _⟩
    have hΨ₀Φz : Ψ₀ * Φ z = 1 := by
      simp only [Φ, Matrix.mul_add, hΨ₀Φ₀, ← Matrix.mul_assoc, hΨ₀Φc, Matrix.zero_mul, add_zero]
    have hΨcΦz : Ψc * Φ z = P z := by
      simp only [Φ, Matrix.mul_add, hΨcΦ₀, ← Matrix.mul_assoc, hΨcΦc, Matrix.one_mul, zero_add]
    have hMΦz : M z * Φ z = Φ z * Ω z := by
      calc M z * Φ z = (Φ₀ * Ψ₀ + Φc * Ψc) * (M z * (Φ₀ + Φc * P z)) := by rw [hsum, Matrix.one_mul]
        _ = Φ₀ * (M₁₁ z + M₁₂ z * P z) + Φc * (M₂₁ z + M₂₂ z * P z) := by
            simp only [M₁₁, M₁₂, M₂₁, M₂₂, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]; abel
        _ = Φ₀ * Ω z + Φc * (P z * Ω z) := by
            congr 2; have h2 : M₂₁ z + M₂₂ z * P z = P z * M₁₁ z + P z * M₁₂ z * P z := by
              rw [← sub_eq_zero, ← hz]; abel
            rw [h2, Matrix.mul_add, Matrix.mul_assoc]
        _ = Φ z * Ω z := by simp only [Φ, Matrix.add_mul, Matrix.mul_assoc]
    exact ⟨hMΦz, hΨ₀Φz, by rw [hΨcΦz]⟩
  · have hM₁₁_d : HasDerivAt M₁₁ (Ψ₀ * deriv M z₀ * Φ₀) z₀ := by
      simpa [M₁₁] using hasDerivAt_matrix_mul (hasDerivAt_matrix_const_mul Ψ₀ hM)
        (hasDerivAt_matrix_const z₀ Φ₀)
    exact (matrix_deriv_of_hasDerivAt (hasDerivAt_matrix_add' hM₁₁_d
      (hasDerivAt_matrix_mul_of_eq_zero_both h₁₂ hP_an hM₁₂_0 hP0))).trans (add_zero _)
  · have hΦ_d : HasDerivAt Φ (Φc * deriv P z₀) z₀ := by
      simpa [Φ] using hasDerivAt_matrix_add' (hasDerivAt_matrix_const z₀ Φ₀)
        (hasDerivAt_matrix_const_mul Φc hP_an)
    have hΨc_d : Ψc * deriv Φ z₀ = deriv P z₀ := by
      rw [matrix_deriv_of_hasDerivAt hΦ_d, ← Matrix.mul_assoc, hΨcΦc, Matrix.one_mul]
    have hM₂₁_d : deriv M₂₁ z₀ = Ψc * deriv M z₀ * Φ₀ := matrix_deriv_of_hasDerivAt (by
      simpa [M₂₁] using hasDerivAt_matrix_mul (hasDerivAt_matrix_const_mul Ψc hM)
        (hasDerivAt_matrix_const z₀ Φ₀))
    rw [hΨc_d, ← hM₂₁_d, ← hM₂₂_0, ← hM₁₁_0]; exact hP_deriv

/-- **Standalone analytic invariant basis continuation**: constructs both the complementary
splitting and the analytic continuation `(Φ, Ω)` under `IsCoprime`. -/
theorem exists_analyticAt_invariantBasis_of_rank_isCoprime {n r : Type*}
    [Fintype n] [Fintype r] [DecidableEq n] [DecidableEq r]
    {M : ℂ → Matrix n n ℂ} {z₀ : ℂ} (hM : AnalyticAt ℂ M z₀)
    (Φ₀ : Matrix n r ℂ) (Ω₀ : Matrix r r ℂ)
    (hΦ₀ : Φ₀.rank = Fintype.card r) (hMΦ₀ : M z₀ * Φ₀ = Φ₀ * Ω₀)
    (hcop : IsCoprime Ω₀.charpoly ((M z₀).charpoly /ₘ Ω₀.charpoly)) :
    ∃ (Φc : Matrix n (Fin (Fintype.card n - Fintype.card r)) ℂ)
      (Ωc : Matrix (Fin (Fintype.card n - Fintype.card r))
        (Fin (Fintype.card n - Fintype.card r)) ℂ)
      (Ψ₀ : Matrix r n ℂ)
      (Ψc : Matrix (Fin (Fintype.card n - Fintype.card r)) n ℂ)
      (Φ : ℂ → Matrix n r ℂ) (Ω : ℂ → Matrix r r ℂ),
      Ψ₀ * Φ₀ = 1 ∧ Ψc * Φc = 1 ∧ Ψ₀ * Φc = 0 ∧ Ψc * Φ₀ = 0 ∧
        Φ₀ * Ψ₀ + Φc * Ψc = 1 ∧ M z₀ * Φc = Φc * Ωc ∧ IsCoprime Ω₀.charpoly Ωc.charpoly ∧
        AnalyticAt ℂ Φ z₀ ∧ AnalyticAt ℂ Ω z₀ ∧ Φ z₀ = Φ₀ ∧ Ω z₀ = Ω₀ ∧
        (∀ᶠ z in 𝓝 z₀, M z * Φ z = Φ z * Ω z ∧ Ψ₀ * Φ z = 1 ∧ Φ z = Φ₀ + Φc * (Ψc * Φ z)) ∧
        deriv Ω z₀ = Ψ₀ * deriv M z₀ * Φ₀ ∧
        Ωc * (Ψc * deriv Φ z₀) - (Ψc * deriv Φ z₀) * Ω₀ + Ψc * deriv M z₀ * Φ₀ = 0 := by
  obtain ⟨_, Φc, Ωc, Ψ₀, Ψc, h1, h2, h3, h4, h5, h6, h7⟩ :=
    exists_complementary_invariantBasis_of_isCoprime (M z₀) Φ₀ Ω₀ hΦ₀ hMΦ₀ hcop
  obtain ⟨Φ, Ω, ha, hb, hc, hd, he, hf, hg⟩ :=
    exists_analyticAt_invariantBasis_of_isCoprime hM h1 h2 h3 h4 h5 hMΦ₀ h6 h7
  exact ⟨Φc, Ωc, Ψ₀, Ψc, Φ, Ω, h1, h2, h3, h4, h5, h6, h7, ha, hb, hc, hd, he, hf, hg⟩

private lemma hasFDerivAt_threeBlock_F {m₁ m₂ m₃ : Type*} [Fintype m₁] [Fintype m₂] [Fintype m₃]
    (V₁₁ : Matrix m₁ m₁ ℂ) (V₂₁ : Matrix m₂ m₁ ℂ) (Θ : Matrix m₂ m₂ ℂ)
    (V₂₃ : Matrix m₂ m₃ ℂ) (U₃₃ : Matrix m₃ m₃ ℂ) (V₃₃ : Matrix m₃ m₃ ℂ)
    (L : Matrix m₁ m₂ ℂ × Matrix m₃ m₂ ℂ →L[ℂ] Matrix m₁ m₂ ℂ × Matrix m₃ m₂ ℂ)
    (hL : ∀ X, L X = (V₁₁ * X.1 - X.1 * Θ, V₃₃ * X.2 - U₃₃ * X.2 * Θ)) :
    HasFDerivAt (fun X : Matrix m₁ m₂ ℂ × Matrix m₃ m₂ ℂ ↦
      let Θh := Θ + V₂₁ * X.1 + V₂₃ * X.2
      (V₁₁ * X.1 - X.1 * Θh, V₃₃ * X.2 - (U₃₃ * X.2) * Θh)) L 0 := by
  let p₁ : Matrix m₁ m₂ ℂ × Matrix m₃ m₂ ℂ →L[ℂ] Matrix m₁ m₂ ℂ := .fst ℂ _ _
  let p₂ : Matrix m₁ m₂ ℂ × Matrix m₃ m₂ ℂ →L[ℂ] Matrix m₃ m₂ ℂ := .snd ℂ _ _
  let hf₁ : HasFDerivAt (fun X : Matrix m₁ m₂ ℂ × Matrix m₃ m₂ ℂ ↦ X.1) p₁ 0 := hasFDerivAt_fst
  let hf₂ : HasFDerivAt (fun X : Matrix m₁ m₂ ℂ × Matrix m₃ m₂ ℂ ↦ X.2) p₂ 0 := hasFDerivAt_snd
  have hΘh : HasFDerivAt (fun X : Matrix m₁ m₂ ℂ × Matrix m₃ m₂ ℂ ↦ Θ + V₂₁ * X.1 + V₂₃ * X.2)
      (matrixMulLeftCLM V₂₁ ∘L p₁ + matrixMulLeftCLM V₂₃ ∘L p₂) 0 :=
    (((hasFDerivAt_const Θ 0).add (hasFDerivAt_matrix_mul_const_left V₂₁ hf₁)).add
      (hasFDerivAt_matrix_mul_const_left V₂₃ hf₂)).congr_fderiv
      (ContinuousLinearMap.ext fun H ↦ by
        change 0 + V₂₁ * H.1 + V₂₃ * H.2 = V₂₁ * H.1 + V₂₃ * H.2; simp)
  have ht1 := hasFDerivAt_matrix_mul_const_left V₁₁ hf₁
  have ht2 := hasFDerivAt_matrix_mul_zero_left hf₁ hΘh rfl
  have hs1 := hasFDerivAt_matrix_mul_const_left V₃₃ hf₂
  have hs2 := hasFDerivAt_matrix_mul_zero_left
    (hasFDerivAt_matrix_mul_const_left U₃₃ hf₂) hΘh (Matrix.mul_zero U₃₃)
  refine ((ht1.sub ht2).prodMk (hs1.sub hs2)).congr_fderiv (ContinuousLinearMap.ext fun H ↦ ?_)
  let z₀p : Matrix m₁ m₂ ℂ × Matrix m₃ m₂ ℂ := 0
  change (V₁₁ * H.1 - H.1 * (Θ + V₂₁ * z₀p.1 + V₂₃ * z₀p.2),
    V₃₃ * H.2 - (U₃₃ * H.2) * (Θ + V₂₁ * z₀p.1 + V₂₃ * z₀p.2)) = L H
  simp [z₀p, hL H]

/-- **Analytic three-block nilpotent-pencil deflating decoupling**: given `IsNilpotent V₁₁`,
`IsUnit Θ`, `IsUnit V₃₃`, `IsNilpotent (V₃₃⁻¹ * U₃₃)` and analytic perturbations `EU₃₁..EV₃₃`
all vanishing at `0`, yields `(X₁, X₂, Θ̂)` analytic at `0` solving the three-block deflating
equations near `0` and the first-order Sylvester equations at `0`. -/
theorem exists_analyticAt_threeBlock_deflating_decoupling {m₁ m₂ m₃ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype m₃] [DecidableEq m₁] [DecidableEq m₂] [DecidableEq m₃]
    (V₁₁ : Matrix m₁ m₁ ℂ) (V₂₁ : Matrix m₂ m₁ ℂ) (Θ : Matrix m₂ m₂ ℂ)
    (V₂₃ : Matrix m₂ m₃ ℂ) (U₃₃ V₃₃ : Matrix m₃ m₃ ℂ)
    (hV₁₁ : IsNilpotent V₁₁) (hΘ : IsUnit Θ) (hV₃₃ : IsUnit V₃₃) (hU₃₃ : IsNilpotent (V₃₃⁻¹ * U₃₃))
    {EU₃₁ : ℂ → Matrix m₃ m₁ ℂ} {EU₃₂ : ℂ → Matrix m₃ m₂ ℂ} {EU₃₃ : ℂ → Matrix m₃ m₃ ℂ}
    {EV₁₁ : ℂ → Matrix m₁ m₁ ℂ} {EV₁₂ : ℂ → Matrix m₁ m₂ ℂ} {EV₁₃ : ℂ → Matrix m₁ m₃ ℂ}
    {EV₂₁ : ℂ → Matrix m₂ m₁ ℂ} {EV₂₂ : ℂ → Matrix m₂ m₂ ℂ} {EV₂₃ : ℂ → Matrix m₂ m₃ ℂ}
    {EV₃₁ : ℂ → Matrix m₃ m₁ ℂ} {EV₃₂ : ℂ → Matrix m₃ m₂ ℂ} {EV₃₃ : ℂ → Matrix m₃ m₃ ℂ}
    (haU₃₁ : AnalyticAt ℂ EU₃₁ 0) (haU₃₂ : AnalyticAt ℂ EU₃₂ 0) (haU₃₃ : AnalyticAt ℂ EU₃₃ 0)
    (haV₁₁ : AnalyticAt ℂ EV₁₁ 0) (haV₁₂ : AnalyticAt ℂ EV₁₂ 0) (haV₁₃ : AnalyticAt ℂ EV₁₃ 0)
    (haV₂₁ : AnalyticAt ℂ EV₂₁ 0) (haV₂₂ : AnalyticAt ℂ EV₂₂ 0) (haV₂₃ : AnalyticAt ℂ EV₂₃ 0)
    (haV₃₁ : AnalyticAt ℂ EV₃₁ 0) (haV₃₂ : AnalyticAt ℂ EV₃₂ 0) (haV₃₃ : AnalyticAt ℂ EV₃₃ 0)
    (hzU₃₁ : EU₃₁ 0 = 0) (hzU₃₂ : EU₃₂ 0 = 0) (hzU₃₃ : EU₃₃ 0 = 0)
    (hzV₁₁ : EV₁₁ 0 = 0) (hzV₁₂ : EV₁₂ 0 = 0) (hzV₁₃ : EV₁₃ 0 = 0)
    (hzV₂₁ : EV₂₁ 0 = 0) (hzV₂₂ : EV₂₂ 0 = 0) (hzV₂₃ : EV₂₃ 0 = 0)
    (hzV₃₁ : EV₃₁ 0 = 0) (hzV₃₂ : EV₃₂ 0 = 0) (hzV₃₃ : EV₃₃ 0 = 0) :
    ∃ (X₁ : ℂ → Matrix m₁ m₂ ℂ) (X₂ : ℂ → Matrix m₃ m₂ ℂ) (Θhat : ℂ → Matrix m₂ m₂ ℂ),
      AnalyticAt ℂ X₁ 0 ∧ AnalyticAt ℂ X₂ 0 ∧ AnalyticAt ℂ Θhat 0 ∧
        X₁ 0 = 0 ∧ X₂ 0 = 0 ∧ Θhat 0 = Θ ∧
        (∀ᶠ z in 𝓝 0,
          Θhat z = (Θ + EV₂₂ z) + (V₂₁ + EV₂₁ z) * X₁ z + (V₂₃ + EV₂₃ z) * X₂ z ∧
          X₁ z * Θhat z = (V₁₁ + EV₁₁ z) * X₁ z + EV₁₂ z + EV₁₃ z * X₂ z ∧
          (EU₃₁ z * X₁ z + EU₃₂ z + (U₃₃ + EU₃₃ z) * X₂ z) * Θhat z =
            EV₃₁ z * X₁ z + EV₃₂ z + (V₃₃ + EV₃₃ z) * X₂ z) ∧
        V₁₁ * deriv X₁ 0 - deriv X₁ 0 * Θ + deriv EV₁₂ 0 = 0 ∧
        V₃₃ * deriv X₂ 0 - U₃₃ * deriv X₂ 0 * Θ + (deriv EV₃₂ 0 - deriv EU₃₂ 0 * Θ) = 0 ∧
        deriv Θhat 0 = deriv EV₂₂ 0 + V₂₁ * deriv X₁ 0 + V₂₃ * deriv X₂ 0 := by
  let Θf : ℂ × (Matrix m₁ m₂ ℂ × Matrix m₃ m₂ ℂ) → Matrix m₂ m₂ ℂ :=
    fun p ↦ (Θ + EV₂₂ p.1) + (V₂₁ + EV₂₁ p.1) * p.2.1 + (V₂₃ + EV₂₃ p.1) * p.2.2
  let F : ℂ × (Matrix m₁ m₂ ℂ × Matrix m₃ m₂ ℂ) → Matrix m₁ m₂ ℂ × Matrix m₃ m₂ ℂ :=
    fun p ↦
      ((V₁₁ + EV₁₁ p.1) * p.2.1 + EV₁₂ p.1 + EV₁₃ p.1 * p.2.2 - p.2.1 * Θf p,
        (EV₃₁ p.1 * p.2.1 + EV₃₂ p.1 + (V₃₃ + EV₃₃ p.1) * p.2.2) -
          (EU₃₁ p.1 * p.2.1 + EU₃₂ p.1 + (U₃₃ + EU₃₃ p.1) * p.2.2) * Θf p)
  have hF0 : F (0, (0, 0)) = (0, 0) := by ext <;> simp [F, Θf, hzV₁₂, hzV₃₂, hzU₃₂]
  have hF_diff : ∀ᶠ p in 𝓝 (0, ((0 : Matrix m₁ m₂ ℂ), (0 : Matrix m₃ m₂ ℂ))),
      DifferentiableAt ℂ F p := by
    have afst : AnalyticAt ℂ
        (Prod.fst : ℂ × (Matrix m₁ m₂ ℂ × Matrix m₃ m₂ ℂ) → ℂ) (0, (0, 0)) := analyticAt_fst
    have aX₁ : AnalyticAt ℂ (fun q : ℂ × (Matrix m₁ m₂ ℂ × Matrix m₃ m₂ ℂ) ↦ q.2.1)
        (0, (0, 0)) := analyticAt_fst.comp analyticAt_snd
    have aX₂ : AnalyticAt ℂ (fun q : ℂ × (Matrix m₁ m₂ ℂ × Matrix m₃ m₂ ℂ) ↦ q.2.2)
        (0, (0, 0)) := analyticAt_snd.comp analyticAt_snd
    have aΘf : AnalyticAt ℂ Θf (0, (0, 0)) :=
      ((analyticAt_const.add (haV₂₂.comp_of_eq afst rfl)).add
        (analyticAt_fun_mul (analyticAt_const.add (haV₂₁.comp_of_eq afst rfl)) aX₁)).add
        (analyticAt_fun_mul (analyticAt_const.add (haV₂₃.comp_of_eq afst rfl)) aX₂)
    have aF1 : AnalyticAt ℂ (fun q ↦ (F q).1) (0, (0, 0)) :=
      (((analyticAt_fun_mul (analyticAt_const.add (haV₁₁.comp_of_eq afst rfl)) aX₁).add
        (haV₁₂.comp_of_eq afst rfl)).add
        (analyticAt_fun_mul (haV₁₃.comp_of_eq afst rfl) aX₂)).sub (analyticAt_fun_mul aX₁ aΘf)
    have aF2 : AnalyticAt ℂ (fun q ↦ (F q).2) (0, (0, 0)) :=
      (((analyticAt_fun_mul (haV₃₁.comp_of_eq afst rfl) aX₁).add (haV₃₂.comp_of_eq afst rfl)).add
        (analyticAt_fun_mul (analyticAt_const.add (haV₃₃.comp_of_eq afst rfl)) aX₂)).sub
        (analyticAt_fun_mul (((analyticAt_fun_mul (haU₃₁.comp_of_eq afst rfl) aX₁).add
          (haU₃₂.comp_of_eq afst rfl)).add
          (analyticAt_fun_mul (analyticAt_const.add (haU₃₃.comp_of_eq afst rfl)) aX₂)) aΘf)
    exact (aF1.prod aF2).eventually_analyticAt.mono fun _ h ↦ h.differentiableAt
  let e₁ := LinearEquiv.ofBijective _ (bijective_sylvesterMap_of_isNilpotent_left hV₁₁ hΘ)
  let e₂ := LinearEquiv.ofBijective _
    (bijective_genSylvesterLinearMap_of_isUnit_isNilpotent (B := Θ) hV₃₃ hU₃₃)
  let eCLM := (LinearEquiv.prodCongr e₁ e₂).toContinuousLinearEquiv
  have hpart : fderiv ℂ F (0, (0, 0)) ∘L
      ContinuousLinearMap.inr ℂ ℂ (Matrix m₁ m₂ ℂ × Matrix m₃ m₂ ℂ) = (eCLM : _ →L[ℂ] _) := by
    have hL_eq : ∀ X : Matrix m₁ m₂ ℂ × Matrix m₃ m₂ ℂ,
        eCLM X = (V₁₁ * X.1 - X.1 * Θ, V₃₃ * X.2 - U₃₃ * X.2 * Θ) := fun X ↦ by
      ext <;> simp [eCLM, e₁, e₂, sylvesterMap_apply, genSylvesterLinearMap_apply]
    have hF_slice := hasFDerivAt_threeBlock_F V₁₁ V₂₁ Θ V₂₃ U₃₃ V₃₃ (eCLM : _ →L[ℂ] _) hL_eq
    have hF_eq : (fun X : Matrix m₁ m₂ ℂ × Matrix m₃ m₂ ℂ ↦ F (0, X)) =
        (fun X ↦ let Θh := Θ + V₂₁ * X.1 + V₂₃ * X.2
          (V₁₁ * X.1 - X.1 * Θh, V₃₃ * X.2 - (U₃₃ * X.2) * Θh)) := by
      ext X <;> simp [F, Θf, hzU₃₁, hzU₃₂, hzU₃₃, hzV₁₁, hzV₁₂, hzV₁₃, hzV₂₁, hzV₂₂, hzV₂₃,
        hzV₃₁, hzV₃₂, hzV₃₃]
    rw [← hF_eq] at hF_slice
    exact (hF_diff.self_of_nhds.hasFDerivAt.comp 0
      (hasFDerivAt_prodMk_right (0 : ℂ) ((0 : Matrix m₁ m₂ ℂ), (0 : Matrix m₃ m₂ ℂ)))).unique
      hF_slice
  have hinv : (fderiv ℂ F (0, (0, 0)) ∘L
      ContinuousLinearMap.inr ℂ ℂ (Matrix m₁ m₂ ℂ × Matrix m₃ m₂ ℂ)).IsInvertible :=
    ⟨eCLM, hpart.symm⟩
  obtain ⟨ψ, hψ_an, hψ0, hψ_eq, _⟩ :=
    TauCeti.exists_jointImplicitFunction_of_eventually_differentiableAt hF_diff hinv
  let X₁ : ℂ → Matrix m₁ m₂ ℂ := fun z ↦ (ψ (z, (0, 0))).1
  let X₂ : ℂ → Matrix m₃ m₂ ℂ := fun z ↦ (ψ (z, (0, 0))).2
  let Θhat : ℂ → Matrix m₂ m₂ ℂ := fun z ↦ Θf (z, (X₁ z, X₂ z))
  have hψ0_an : AnalyticAt ℂ (fun z : ℂ ↦ ψ (z, (0, 0))) 0 := by
    have hψ_at : AnalyticAt ℂ ψ (0, (0, 0)) := by simpa [hF0] using hψ_an.self_of_nhds
    exact hψ_at.fun_comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
  have hX₁_an : AnalyticAt ℂ X₁ 0 := analyticAt_fst.comp hψ0_an
  have hX₂_an : AnalyticAt ℂ X₂ 0 := analyticAt_snd.comp hψ0_an
  have hΘhat_an : AnalyticAt ℂ Θhat 0 := ((analyticAt_const.add haV₂₂).add
    (analyticAt_fun_mul (analyticAt_const.add haV₂₁) hX₁_an)).add
    (analyticAt_fun_mul (analyticAt_const.add haV₂₃) hX₂_an)
  have hX₁0 : X₁ 0 = 0 := by simpa [X₁, hF0] using congrArg Prod.fst hψ0
  have hX₂0 : X₂ 0 = 0 := by simpa [X₂, hF0] using congrArg Prod.snd hψ0
  have hΘ0 : Θhat 0 = Θ := by simp [Θhat, Θf, hX₁0, hX₂0, hzV₂₂]
  have hev_F : ∀ᶠ z in 𝓝 (0 : ℂ), F (z, (X₁ z, X₂ z)) = (0, 0) := by
    have htend : Tendsto (fun z : ℂ ↦ (z, ((0 : Matrix m₁ m₂ ℂ), (0 : Matrix m₃ m₂ ℂ))))
        (𝓝 0) (𝓝 (0, F (0, (0, 0)))) := by
      rw [hF0]; exact tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [htend.eventually hψ_eq] with z hz; exact hz
  refine ⟨X₁, X₂, Θhat, hX₁_an, hX₂_an, hΘhat_an, hX₁0, hX₂0, hΘ0, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hev_F] with z hz
    exact ⟨rfl, (sub_eq_zero.mp (congrArg Prod.fst hz)).symm,
      (sub_eq_zero.mp (congrArg Prod.snd hz)).symm⟩
  · have h0_1 : deriv (fun z ↦ (F (z, (X₁ z, X₂ z))).1) 0 = 0 :=
      matrix_deriv_eq_zero_of_eventuallyEq (hev_F.mono fun _ hz ↦ congrArg Prod.fst hz)
    have hd_c : HasDerivAt (fun z ↦ X₁ z * Θhat z) (deriv X₁ 0 * Θ) 0 := by
      simpa [hX₁0, hΘ0] using hasDerivAt_matrix_mul (hasDerivAt_matrix_of_analyticAt hX₁_an)
        (hasDerivAt_matrix_of_analyticAt hΘhat_an)
    have hd_all := hasDerivAt_matrix_sub (hasDerivAt_matrix_add' (hasDerivAt_matrix_add'
      (hasDerivAt_matrix_pert_mul V₁₁ haV₁₁ hX₁_an hzV₁₁ hX₁0)
      (hasDerivAt_matrix_of_analyticAt haV₁₂))
      (hasDerivAt_matrix_mul_of_eq_zero_both haV₁₃ hX₂_an hzV₁₃ hX₂0)) hd_c
    dsimp only [F] at h0_1; rw [matrix_deriv_of_hasDerivAt hd_all, add_zero] at h0_1
    rw [← h0_1]; abel
  · have h0_2 : deriv (fun z ↦ (F (z, (X₁ z, X₂ z))).2) 0 = 0 :=
      matrix_deriv_eq_zero_of_eventuallyEq (hev_F.mono fun _ hz ↦ congrArg Prod.snd hz)
    have hd_lhs : HasDerivAt (fun z ↦ EU₃₁ z * X₁ z + EU₃₂ z + (U₃₃ + EU₃₃ z) * X₂ z)
        (deriv EU₃₂ 0 + U₃₃ * deriv X₂ 0) 0 := by
      simpa using hasDerivAt_matrix_add' (hasDerivAt_matrix_add'
        (hasDerivAt_matrix_mul_of_eq_zero_both haU₃₁ hX₁_an hzU₃₁ hX₁0)
        (hasDerivAt_matrix_of_analyticAt haU₃₂))
        (hasDerivAt_matrix_pert_mul U₃₃ haU₃₃ hX₂_an hzU₃₃ hX₂0)
    have h0_lhs : EU₃₁ 0 * X₁ 0 + EU₃₂ 0 + (U₃₃ + EU₃₃ 0) * X₂ 0 = 0 := by
      simp [hzU₃₁, hzU₃₂, hX₁0, hX₂0]
    have hd_lΘ : HasDerivAt (fun z ↦ (EU₃₁ z * X₁ z + EU₃₂ z + (U₃₃ + EU₃₃ z) * X₂ z) * Θhat z)
        ((deriv EU₃₂ 0 + U₃₃ * deriv X₂ 0) * Θ) 0 := by
      simpa [h0_lhs, hΘ0] using
        hasDerivAt_matrix_mul hd_lhs (hasDerivAt_matrix_of_analyticAt hΘhat_an)
    have hd_all := hasDerivAt_matrix_sub (hasDerivAt_matrix_add' (hasDerivAt_matrix_add'
      (hasDerivAt_matrix_mul_of_eq_zero_both haV₃₁ hX₁_an hzV₃₁ hX₁0)
      (hasDerivAt_matrix_of_analyticAt haV₃₂))
      (hasDerivAt_matrix_pert_mul V₃₃ haV₃₃ hX₂_an hzV₃₃ hX₂0)) hd_lΘ
    dsimp only [F] at h0_2; rw [matrix_deriv_of_hasDerivAt hd_all, zero_add] at h0_2
    rw [← h0_2, Matrix.add_mul]; abel
  · have hd1 : HasDerivAt (fun z ↦ Θ + EV₂₂ z) (deriv EV₂₂ 0) 0 := by
      simpa using hasDerivAt_matrix_add' (hasDerivAt_matrix_const (0 : ℂ) Θ)
        (hasDerivAt_matrix_of_analyticAt haV₂₂)
    exact matrix_deriv_of_hasDerivAt (hasDerivAt_matrix_add' (hasDerivAt_matrix_add' hd1
      (hasDerivAt_matrix_pert_mul V₂₁ haV₂₁ hX₁_an hzV₂₁ hX₁0))
      (hasDerivAt_matrix_pert_mul V₂₃ haV₂₃ hX₂_an hzV₂₃ hX₂0))

end AnalyticRiccatiDecoupling

/-! ### 6. Concrete positive and sharpness witnesses -/

section Witnesses

open scoped Matrix.Norms.Elementwise

/-- **Positive analytic Riccati and invariant-basis witness on `Fin 2`**. -/
theorem analyticRiccati_positive_witness_finTwo :
    let M : ℂ → Matrix (Fin 2) (Fin 2) ℂ :=
      fun z ↦ Matrix.of fun i j ↦ if i = 0 then 1 else if j = 0 then z else 2
    let Φ₀ : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let Ω₀ : Matrix (Fin 1) (Fin 1) ℂ := 1
    AnalyticAt ℂ M 0 ∧ Φ₀.rank = Fintype.card (Fin 1) ∧ M 0 * Φ₀ = Φ₀ * Ω₀ ∧
      IsCoprime Ω₀.charpoly ((M 0).charpoly /ₘ Ω₀.charpoly) ∧
      (∃ P : ℂ → Matrix (Fin 1) (Fin 1) ℂ, AnalyticAt ℂ P 0 ∧ P 0 = 0 ∧
        (∀ᶠ z in 𝓝 0, (2 : Matrix (Fin 1) (Fin 1) ℂ) * P z - P z * 1 - P z * 1 * P z +
          Matrix.of (fun _ _ ↦ z) = 0) ∧
        (2 : Matrix (Fin 1) (Fin 1) ℂ) * deriv P 0 - deriv P 0 * 1 + 1 = 0) := by
  intro M Φ₀ Ω₀
  have hM : AnalyticAt ℂ M 0 := by
    rw [analyticAt_iff]; intro i j; fin_cases i <;> fin_cases j <;> simp only [M, Matrix.of_apply]
    exacts [analyticAt_const, analyticAt_const, analyticAt_id, analyticAt_const]
  have hΦ₀ : Φ₀.rank = Fintype.card (Fin 1) := by
    rw [← Matrix.finrank_range_mulVecLin, LinearMap.finrank_range_of_inj (fun u v huv ↦ by
      ext i; rw [Fin.eq_zero i]; simpa [Φ₀, Matrix.mulVec, dotProduct] using congrFun huv 0),
      Module.finrank_fintype_fun_eq_card]
  have hMΦ₀ : M 0 * Φ₀ = Φ₀ * Ω₀ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Φ₀, Ω₀, Matrix.mul_apply]
  have hchar0 : (M 0).charpoly =
      (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C 2) := by
    rw [Matrix.charpoly, Matrix.det_fin_two]; simp [M, Matrix.charmatrix]
  have hΩ₀_char : Ω₀.charpoly = Polynomial.X - Polynomial.C 1 := by simp [Ω₀, Matrix.charpoly_one]
  have hcop_12 : IsCoprime (Polynomial.X - Polynomial.C (1 : ℂ)) (Polynomial.X - Polynomial.C 2) :=
    ⟨Polynomial.C 1, Polynomial.C (-1), by
      simp only [map_one, map_neg, one_mul, neg_mul]
      rw [show (2 : ℂ) = 1 + 1 by norm_num, Polynomial.C_add, Polynomial.C_1]; ring⟩
  have hcop : IsCoprime Ω₀.charpoly ((M 0).charpoly /ₘ Ω₀.charpoly) := by
    rw [show (M 0).charpoly /ₘ Ω₀.charpoly = Polynomial.X - Polynomial.C 2 from by
      rw [hchar0, hΩ₀_char]; exact Polynomial.mul_divByMonic_cancel_left _
        (Polynomial.monic_X_sub_C 1), hΩ₀_char]; exact hcop_12
  have hcop12 : IsCoprime (1 : Matrix (Fin 1) (Fin 1) ℂ).charpoly
      (2 : Matrix (Fin 1) (Fin 1) ℂ).charpoly := by
    rw [show (1 : Matrix (Fin 1) (Fin 1) ℂ).charpoly = Polynomial.X - Polynomial.C 1 from by
        simp [Matrix.charpoly_one],
      show (2 : Matrix (Fin 1) (Fin 1) ℂ).charpoly = Polynomial.X - Polynomial.C 2 from by
        rw [Matrix.charpoly, Matrix.det_unique]; simp [Matrix.charmatrix]; rfl]
    exact hcop_12
  have h₁₁ : AnalyticAt ℂ (fun _ : ℂ ↦ (1 : Matrix (Fin 1) (Fin 1) ℂ)) 0 := analyticAt_const
  have h₁₂ : AnalyticAt ℂ (fun _ : ℂ ↦ (1 : Matrix (Fin 1) (Fin 1) ℂ)) 0 := analyticAt_const
  have h₂₁ : AnalyticAt ℂ (fun z : ℂ ↦ Matrix.of (fun _ _ : Fin 1 ↦ z)) 0 :=
    analyticAt_iff.mpr fun _ _ ↦ analyticAt_id
  have h₂₂ : AnalyticAt ℂ (fun _ : ℂ ↦ (2 : Matrix (Fin 1) (Fin 1) ℂ)) 0 := analyticAt_const
  obtain ⟨P, hP_an, hP0, hP_ric, hP_deriv⟩ :=
    exists_analyticAt_riccati_decoupling h₁₁ h₁₂ h₂₁ h₂₂ (by ext; simp) hcop12
  have hd21 : deriv (fun z : ℂ ↦ Matrix.of (fun _ _ : Fin 1 ↦ z)) 0 = 1 :=
    matrix_deriv_of_hasDerivAt (hasDerivAt_matrix_of_entrywise fun i j ↦ by
      rw [show (1 : Matrix (Fin 1) (Fin 1) ℂ) i j = 1 from by
        rw [Fin.eq_zero i, Fin.eq_zero j]; rfl]
      exact hasDerivAt_id' (0 : ℂ))
  rw [hd21] at hP_deriv
  exact ⟨hM, hΦ₀, hMΦ₀, hcop, P, hP_an, hP0, hP_ric.mono fun _ hz ↦ hz.1, hP_deriv⟩

/-- **Non-coprime sharpness witness**: for `M z = [[1, 1], [z, 1]]`, `p z ^ 2 = z` has no
analytic solution at `0` with `P 0 = 0`. -/
theorem analyticRiccati_nonCoprime_sharpness_witness :
    ¬ IsCoprime (1 : Matrix (Fin 1) (Fin 1) ℂ).charpoly (1 : Matrix (Fin 1) (Fin 1) ℂ).charpoly ∧
      ¬ ∃ P : ℂ → Matrix (Fin 1) (Fin 1) ℂ, AnalyticAt ℂ P 0 ∧ P 0 = 0 ∧
        ∀ᶠ z in 𝓝 0,
          (1 : Matrix (Fin 1) (Fin 1) ℂ) * P z - P z * 1 - P z * 1 * P z +
            Matrix.of (fun _ _ ↦ z) = 0 := by
  refine ⟨fun hcop ↦ ?_, ?_⟩
  · obtain ⟨a, b, hab⟩ := hcop; have hev := congrArg (Polynomial.eval 1) hab
    rw [show (1 : Matrix (Fin 1) (Fin 1) ℂ).charpoly = Polynomial.X - Polynomial.C 1 by
      simp [Matrix.charpoly_one]] at hev; simp at hev
  · rintro ⟨P, hP_an, hP0, hP_ric⟩; let p : ℂ → ℂ := fun z ↦ P z 0 0
    have hp_sq : (fun z ↦ p z ^ 2) =ᶠ[𝓝 0] id := by
      filter_upwards [hP_ric] with z hz
      have h00 := congrFun (congrFun hz 0) 0
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply, Fintype.sum_unique,
        Fin.default_eq_zero, one_mul, mul_one, sub_self, zero_sub, Matrix.of_apply,
        Matrix.zero_apply] at h00
      simpa [p, sq] using eq_of_neg_add_eq_zero h00
    have hd1 := ((analyticAt_iff.mp hP_an 0 0).differentiableAt.hasDerivAt).pow 2
    have h01 := (hd1.congr_of_eventuallyEq hp_sq.symm).unique (hasDerivAt_id (0 : ℂ))
    simp [show P 0 0 0 = 0 from congrFun (congrFun hP0 0) 0] at h01

end Witnesses

end Matrix
