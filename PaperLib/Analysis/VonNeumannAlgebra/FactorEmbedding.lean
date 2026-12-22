/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.VonNeumannAlgebra.TypeII1

import PaperLib.Analysis.OperatorAlgebraClassification.FactorTrace
import PaperLib.Analysis.VonNeumannAlgebra.DyadicLimsup

/-!
# Strong-Operator Embedding of Separable Injective Type $\mathrm{II}_1$ Factors

This module constructs unital $*$-homomorphism embeddings `T →⋆ₐ[ℂ] M` from any separable
injective concrete Type $\mathrm{II}_1$ factor `(T, D)` into any concrete Type $\mathrm{II}_1$
von Neumann algebra `M : VonNeumannAlgebra H₂` via strong-operator limits of bounded
$\|\cdot\|_2$-Cauchy dyadic conditional-expectation approximants:
1. Operator-norm comparison along matched dyadic matrix-unit towers in `T` and `M`.
2. Uniqueness of strong-operator limits under fast $\|\cdot\|_2$ agreement.
3. Existence of strong-operator limits for dyadic conditional-expectation approximants.
4. Existence of the unital $*$-algebra homomorphism
   `VonNeumannAlgebra.exists_starAlgHom_of_isTypeII1Factor_of_isTypeII1`.

## Main declarations

* `VonNeumannAlgebra.exists_starAlgHom_of_isTypeII1Factor_of_isTypeII1`: unital $*$-homomorphism
  embedding of any separable injective Type $\mathrm{II}_1$ factor `(T, D)` into any concrete
  Type $\mathrm{II}_1$ von Neumann algebra `M`.

## References

* Michiya Mori, *On the shape of correlation matrices for unitaries*, arXiv:2308.03345 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped ComplexOrder ENNReal InnerProductSpace Matrix Topology
open Filter TauCeti TopologicalSpace

namespace VonNeumannAlgebra

section SOTLimitEmbedding

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma norm_toEuclideanCLM_le_matrixUnitsMap {M : VonNeumannAlgebra H}
    (h1 : (1 : M) ≠ 0) {k : ℕ} {E : Fin (2 ^ k) → Fin (2 ^ k) → M}
    (hE_star : ∀ i j, star (E i j) = E j i)
    (hE_mul : ∀ i j p q, E i j * E p q = if j = p then E i q else 0)
    (hE_sum : ∑ i : Fin (2 ^ k), E i i = 1)
    (X : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) :
    ‖Matrix.toEuclideanCLM (n := Fin (2 ^ k)) (𝕜 := ℂ) X‖ ≤ ‖matrixUnitsMap E X‖ := by
  classical
  let z0 : Fin (2 ^ k) := ⟨0, by positivity⟩
  have he0_ne : E z0 z0 ≠ 0 := fun h0 ↦ h1 <| by
    rw [← hE_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by
      have hi : E i i = E i z0 * E z0 z0 * E z0 i := by
        rw [hE_mul i z0 z0 z0]
        simp [hE_mul i z0 z0 i]
      rw [hi, h0, mul_zero, zero_mul]
  obtain ⟨ξ, hξ⟩ : ∃ ξ : H, (E z0 z0).val ξ ≠ 0 := by
    by_contra hall; push Not at hall
    exact he0_ne (Subtype.ext (ContinuousLinearMap.ext hall))
  let v0 : H := (E z0 z0).val ξ
  let η0 : H := (‖v0‖⁻¹ : ℂ) • v0
  have hη0_norm : ‖η0‖ = 1 := by
    rw [show η0 = (‖v0‖⁻¹ : ℂ) • v0 from rfl, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg v0), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hξ)]
  have hη0_proj : (E z0 z0).val η0 = η0 := by
    have hv0_proj : (E z0 z0).val v0 = v0 := by
      change ((E z0 z0 * E z0 z0 : M) : H →L[ℂ] H) ξ = v0
      rw [hE_mul z0 z0 z0 z0]; simp [v0]
    rw [map_smul, hv0_proj]
  let w : EuclideanSpace ℂ (Fin (2 ^ k)) → H := fun c ↦ ∑ i, c.ofLp i • (E i z0).val η0
  have hw_inner (i j : Fin (2 ^ k)) :
      ⟪(E i z0).val η0, (E j z0).val η0⟫_ℂ = if i = j then 1 else 0 := by
    have hmul : star (E i z0) * E j z0 = if i = j then E z0 z0 else 0 := by
      rw [hE_star, hE_mul]
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      ← mul_apply_eq_comp, ← StarMemClass.coe_star, ← MulMemClass.coe_mul, hmul]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, hη0_proj, inner_self_eq_norm_sq_to_K, hη0_norm]
      simp
    · simp [hij]
  have hw_norm (c : EuclideanSpace ℂ (Fin (2 ^ k))) : ‖w c‖ = ‖c‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have hC : ((‖w c‖ ^ 2 : ℝ) : ℂ) = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_pow, ← Complex.coe_algebraMap, ← inner_self_eq_norm_sq_to_K,
        EuclideanSpace.norm_sq_eq]
      push_cast
      simp only [w, sum_inner, inner_sum, inner_smul_left, inner_smul_right, hw_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by
        split_ifs with h
        · exact absurd h hji
        · simp) (by simp)]
      simp only [↓reduceIte, mul_one]
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      norm_cast
    exact_mod_cast hC
  have hw_act (c : EuclideanSpace ℂ (Fin (2 ^ k))) :
      ((matrixUnitsMap E X : M) : H →L[ℂ] H) (w c) =
        w (Matrix.toEuclideanCLM (n := Fin (2 ^ k)) (𝕜 := ℂ) X c) := by
    rw [matrixUnitsMap_eq]
    simp only [w, map_sum, map_smul]
    have hsum_apply : ∀ (f : Fin (2 ^ k) → M) (y : H),
        ((∑ i : Fin (2 ^ k), f i : M) : H →L[ℂ] H) y =
          ∑ i : Fin (2 ^ k), (f i : H →L[ℂ] H) y := fun f y ↦ by
      rw [show ((∑ i : Fin (2 ^ k), f i : M) : H →L[ℂ] H) =
        ∑ i : Fin (2 ^ k), (f i : H →L[ℂ] H) from
        map_sum M.toStarSubalgebra.subtype f Finset.univ, FunLike.coe_sum, Finset.sum_apply]
    simp_rw [hsum_apply]
    calc ∑ r : Fin (2 ^ k), c.ofLp r • ∑ i, ∑ j,
            ((X i j • E i j : M) : H →L[ℂ] H) ((E r z0).val η0)
        = ∑ r : Fin (2 ^ k), c.ofLp r • ∑ i, X i r • (E i z0).val η0 := by
          refine Finset.sum_congr rfl fun r _ ↦ congrArg (c.ofLp r • ·) ?_
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_eq_single r]
          · rw [SetLike.val_smul, smul_apply, ← mul_apply_eq_comp, ← MulMemClass.coe_mul,
              hE_mul i r r z0]
            simp
          · intro j _ hjr
            rw [SetLike.val_smul, smul_apply, ← mul_apply_eq_comp, ← MulMemClass.coe_mul,
              hE_mul i j r z0]
            simp [hjr]
          · intro hr; exact absurd (Finset.mem_univ r) hr
      _ = ∑ r : Fin (2 ^ k), ∑ i, (X i r * c.ofLp r) • (E i z0).val η0 := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [smul_smul, mul_comm]
      _ = ∑ i, (∑ r : Fin (2 ^ k), X i r * c.ofLp r) • (E i z0).val η0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_smul.symm
      _ = w (Matrix.toEuclideanCLM (n := Fin (2 ^ k)) (𝕜 := ℂ) X c) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun c ↦ ?_
  calc ‖Matrix.toEuclideanCLM (n := Fin (2 ^ k)) (𝕜 := ℂ) X c‖
      = ‖w (Matrix.toEuclideanCLM (n := Fin (2 ^ k)) (𝕜 := ℂ) X c)‖ := (hw_norm _).symm
    _ = ‖((matrixUnitsMap E X : M) : H →L[ℂ] H) (w c)‖ := by rw [hw_act]
    _ ≤ ‖((matrixUnitsMap E X : M) : H →L[ℂ] H)‖ * ‖w c‖ :=
        ((matrixUnitsMap E X : M) : H →L[ℂ] H).le_opNorm _
    _ = ‖matrixUnitsMap E X‖ * ‖c‖ := by rw [hw_norm]; rfl

private lemma norm_matrixUnitsMap_le_of_tower_pair
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {N : VonNeumannAlgebra H₁} (h1N : (1 : N) ≠ 0) {M : VonNeumannAlgebra H₂}
    {k : ℕ}
    {E_N : Fin (2 ^ k) → Fin (2 ^ k) → N}
    (hE_N_star : ∀ i j, star (E_N i j) = E_N j i)
    (hE_N_mul : ∀ i j p q, E_N i j * E_N p q = if j = p then E_N i q else 0)
    (hE_N_sum : ∑ i : Fin (2 ^ k), E_N i i = 1)
    {E_M : Fin (2 ^ k) → Fin (2 ^ k) → M}
    (hE_M_star : ∀ i j, star (E_M i j) = E_M j i)
    (hE_M_mul : ∀ i j p q, E_M i j * E_M p q = if j = p then E_M i q else 0)
    (X : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) :
    ‖matrixUnitsMap E_M X‖ ≤ ‖matrixUnitsMap E_N X‖ :=
  (norm_matrixUnitsMap_le_of_tower hE_M_star hE_M_mul X).trans
    (norm_toEuclideanCLM_le_matrixUnitsMap h1N hE_N_star hE_N_mul hE_N_sum X)

private def embedDyadicCoeff {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    (X : Matrix (Fin (2 ^ d₁)) (Fin (2 ^ d₁)) ℂ) : Matrix (Fin (2 ^ d₂)) (Fin (2 ^ d₂)) ℂ :=
  (matrixDoublingIter d₁ (d₂ - d₁) X).reindex
    (finCongr (congrArg (2 ^ ·) (Nat.add_sub_of_le hd)))
    (finCongr (congrArg (2 ^ ·) (Nat.add_sub_of_le hd)))

private lemma matrixUnitsMap_embedDyadicCoeff {M : VonNeumannAlgebra H}
    {E : (k : ℕ) → Fin (2 ^ k) → Fin (2 ^ k) → M}
    (hE_compat : ∀ k X, matrixUnitsMap (E (k + 1)) (matrixDoubling k X) = matrixUnitsMap (E k) X)
    {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) (X : Matrix (Fin (2 ^ d₁)) (Fin (2 ^ d₁)) ℂ) :
    matrixUnitsMap (E d₂) (embedDyadicCoeff hd X) = matrixUnitsMap (E d₁) X := by
  have hsum : d₁ + (d₂ - d₁) = d₂ := Nat.add_sub_of_le hd
  have hpow : 2 ^ (d₁ + (d₂ - d₁)) = 2 ^ d₂ := congrArg (2 ^ ·) hsum
  rw [← matrixUnitsMap_finCongr hpow (E d₂)]
  have hE' : ∀ (d : ℕ) (_ : d = d₂) (hp : 2 ^ d = 2 ^ d₂),
      (fun i j : Fin (2 ^ d) ↦ E d₂ (finCongr hp i) (finCongr hp j)) = E d := by
    rintro d rfl hp; rfl
  rw [hE' (d₁ + (d₂ - d₁)) hsum hpow]
  have hX' : (embedDyadicCoeff hd X).reindex (finCongr hpow).symm (finCongr hpow).symm =
      matrixDoublingIter d₁ (d₂ - d₁) X := by
    ext i j; simp [embedDyadicCoeff]
  rw [hX']
  exact matrixDoublingIter_compat (fun d Y ↦ matrixUnitsMap (E d) Y) hE_compat d₁ (d₂ - d₁) X

private lemma eq_of_sot_diff_l2_fast
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {T : VonNeumannAlgebra H₁} {τ : T →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState)
    {E_N : (k : ℕ) → Fin (2 ^ k) → Fin (2 ^ k) → T}
    (hEN_star : ∀ k i j, star (E_N k i j) = E_N k j i)
    (hEN_mul : ∀ k i j p q, E_N k i j * E_N k p q = if j = p then E_N k i q else 0)
    (hEN_sum : ∀ k, ∑ i : Fin (2 ^ k), E_N k i i = 1)
    {M : VonNeumannAlgebra H₂} (hfin : StarProjection.IsProjectionFinite M)
    {E_M : (k : ℕ) → Fin (2 ^ k) → Fin (2 ^ k) → M}
    (hEM_star : ∀ k i j, star (E_M k i j) = E_M k j i)
    (hEM_mul : ∀ k i j p q, E_M k i j * E_M k p q = if j = p then E_M k i q else 0)
    (hEM_sum : ∀ k, ∑ i : Fin (2 ^ k), E_M k i i = 1)
    (hEM_compat : ∀ k X,
      matrixUnitsMap (E_M (k + 1)) (matrixDoubling k X) = matrixUnitsMap (E_M k) X)
    {m : ℕ → ℕ}
    (A B : (j : ℕ) → Matrix (Fin (2 ^ (m j))) (Fin (2 ^ (m j))) ℂ)
    (hL2 : ∀ j : ℕ, ‖τ.toGNS (matrixUnitsMap (E_N (m j)) (A j - B j))‖ < (2 : ℝ)⁻¹ ^ (2 * j + 2))
    {L₁ L₂ : M}
    (hlim1 : ∀ ξ : H₂,
      Tendsto (fun j ↦ (matrixUnitsMap (E_M (m j)) (A j)).val ξ) atTop (𝓝 (L₁.val ξ)))
    (hlim2 : ∀ ξ : H₂,
      Tendsto (fun j ↦ (matrixUnitsMap (E_M (m j)) (B j)).val ξ) atTop (𝓝 (L₂.val ξ))) :
    L₁ = L₂ := by
  choose P hP_proj hP_sub hP_norm using fun j : ℕ ↦
    exists_trunc_proj_of_norm_toGNS_lt hτ hEN_star hEN_mul hEN_sum hEM_star hEM_mul hEM_sum
      hEM_compat (A j - B j) (hL2 j)
  let Q : ℕ → M := fun N ↦ projSupFamily (fun j : {j : ℕ // N ≤ j} ↦ P j.val)
  have hQ_proj : ∀ N, IsStarProjection (Q N) := fun N ↦ isStarProjection_projSupFamily _
  have hQ_inf : projInfFamily Q = 0 :=
    inf_sup_vanish_of_dyadic_subequiv hfin hEM_star hEM_mul hEM_compat P hP_proj hP_sub
  have hsup_one : projSupFamily (fun N ↦ 1 - Q N) = 1 := by
    rw [← one_sub_projInfFamily Q hQ_proj, hQ_inf, sub_zero]
  have hker_range : ∀ N : ℕ,
      ((1 - Q N).val.range : Set H₂) ⊆ (LinearMap.ker ((L₁ - L₂).val : H₂ →ₗ[ℂ] H₂) : Set H₂) := by
    rintro N _ ⟨η, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    change (L₁.val - L₂.val) ((1 - Q N).val η) = 0
    let v : H₂ := (1 - Q N).val η
    have hv_fix : ∀ j : ℕ, N ≤ j → (1 - P j).val v = v := fun j hj ↦ by
      have hPj_le : StarProjection.ProjLe (P j) (Q N) :=
        projLe_projSupFamily (fun i : {i : ℕ // N ≤ i} ↦ P i.val) (fun i ↦ hP_proj i.val) ⟨j, hj⟩
      have hmul : (1 - P j) * (1 - Q N) = 1 - Q N := by
        rw [sub_mul, one_mul, mul_sub, mul_one, hPj_le.mul_eq, sub_self, sub_zero]
      exact DFunLike.congr_fun (congrArg Subtype.val hmul) η
    have hdiff_lim : Tendsto (fun j ↦ (matrixUnitsMap (E_M (m j)) (A j - B j)).val v)
        atTop (𝓝 ((L₁.val - L₂.val) v)) := by
      have hsub : (fun j ↦ (matrixUnitsMap (E_M (m j)) (A j - B j)).val v) =
          (fun j ↦ (matrixUnitsMap (E_M (m j)) (A j)).val v -
            (matrixUnitsMap (E_M (m j)) (B j)).val v) := by
        ext j; rw [matrixUnitsMap_sub]; rfl
      rw [hsub, sub_apply]
      exact (hlim1 v).sub (hlim2 v)
    have hdiff_zero : Tendsto (fun j ↦ (matrixUnitsMap (E_M (m j)) (A j - B j)).val v)
        atTop (𝓝 0) := by
      refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
      obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ε / (‖v‖ + 1))
        (by norm_num : (2 : ℝ)⁻¹ < 1)
      refine ⟨max N J, fun j hj ↦ ?_⟩
      rw [dist_zero_right]
      have hjN : N ≤ j := (le_max_left N J).trans hj
      have hjJ : J ≤ j := (le_max_right N J).trans hj
      have hact : (matrixUnitsMap (E_M (m j)) (A j - B j)).val v =
          ((matrixUnitsMap (E_M (m j)) (A j - B j) * (1 - P j)).val) v := by
        conv_lhs => rw [← hv_fix j hjN]
        rfl
      rw [hact]
      have h1 : ‖((matrixUnitsMap (E_M (m j)) (A j - B j) * (1 - P j)).val) v‖ ≤
          (2 : ℝ)⁻¹ ^ (j + 1) * ‖v‖ := by
        calc ‖((matrixUnitsMap (E_M (m j)) (A j - B j) * (1 - P j)).val) v‖
            ≤ ‖matrixUnitsMap (E_M (m j)) (A j - B j) * (1 - P j)‖ * ‖v‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ (2 : ℝ)⁻¹ ^ (j + 1) * ‖v‖ := mul_le_mul_of_nonneg_right (hP_norm j) (norm_nonneg v)
      have h2 : (2 : ℝ)⁻¹ ^ (j + 1) ≤ (2 : ℝ)⁻¹ ^ J :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ_of_le hjJ)
      have h3 : (2 : ℝ)⁻¹ ^ J * ‖v‖ < ε := by
        have hv1 : 0 < ‖v‖ + 1 := by positivity
        have hlt1 : (2 : ℝ)⁻¹ ^ J * (‖v‖ + 1) < ε := by rwa [lt_div_iff₀ hv1] at hJ
        nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹) J]
      calc ‖((matrixUnitsMap (E_M (m j)) (A j - B j) * (1 - P j)).val) v‖
          ≤ (2 : ℝ)⁻¹ ^ (j + 1) * ‖v‖ := h1
        _ ≤ (2 : ℝ)⁻¹ ^ J * ‖v‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg v)
        _ < ε := h3
    exact tendsto_nhds_unique hdiff_lim hdiff_zero
  have hker_eq_top : LinearMap.ker ((L₁ - L₂).val : H₂ →ₗ[ℂ] H₂) = ⊤ := by
    rw [eq_top_iff]
    let U := (⨆ N : ℕ, ((1 - Q N).val.range : Submodule ℂ H₂).topologicalClosure).topologicalClosure
    have hU_eq_top : U = ⊤ := by
      have h1 : U.starProjection = (1 : H₂ →L[ℂ] H₂) := by
        change ((projSupFamily (fun N ↦ 1 - Q N) : M) : H₂ →L[ℂ] H₂) = 1
        rw [hsup_one, OneMemClass.coe_one]
      have h2 : U = U.starProjection.range := U.range_starProjection.symm
      rw [h2, h1]
      exact LinearMap.range_eq_top.mpr Function.surjective_id
    have hU_le : U ≤ LinearMap.ker ((L₁ - L₂).val : H₂ →ₗ[ℂ] H₂) :=
      Submodule.topologicalClosure_minimal _ (iSup_le fun N ↦
        Submodule.topologicalClosure_minimal _ (fun x hx ↦ hker_range N hx)
          ((L₁ - L₂).val.isClosed_ker)) ((L₁ - L₂).val.isClosed_ker)
    rwa [hU_eq_top] at hU_le
  apply Subtype.ext; rw [← sub_eq_zero]; ext ξ
  have h0 : ((L₁ - L₂).val : H₂ →ₗ[ℂ] H₂) ξ = 0 := by
    rw [← LinearMap.mem_ker, hker_eq_top]; trivial
  exact h0

private lemma tendsto_norm_toGNS_sub_condExpMatrix
    {T : VonNeumannAlgebra H} {τ : T →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState)
    {E_N : (k : ℕ) → Fin (2 ^ k) → Fin (2 ^ k) → T}
    (hEN_star : ∀ k i j, star (E_N k i j) = E_N k j i)
    (hEN_mul : ∀ k i j p q, E_N k i j * E_N k p q = if j = p then E_N k i q else 0)
    (hEN_sum : ∀ k, ∑ i : Fin (2 ^ k), E_N k i i = 1)
    (hEN_compat : ∀ k X,
      matrixUnitsMap (E_N (k + 1)) (matrixDoubling k X) = matrixUnitsMap (E_N k) X)
    (hEN_dense : Dense (⋃ k : ℕ, Set.range (fun X : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ ↦
      τ.toGNS (matrixUnitsMap (E_N k) X)))) (x : T) :
    Tendsto (fun k ↦ ‖τ.toGNS (x - condExpMatrix (E_N k) τ x)‖) atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨_, hdist, hmem⟩ := Metric.dense_iff.mp hEN_dense (τ.toGNS x) ε hε
  obtain ⟨k₀, X₀, rfl⟩ := Set.mem_iUnion.mp hmem
  refine ⟨k₀, fun k hk ↦ ?_⟩
  rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)]
  have hbest := norm_toGNS_sub_condExp_le (by positivity : 0 < 2 ^ k) hτ.map_mul_comm hτ.map_one
    (hEN_star k) (hEN_mul k) (hEN_sum k) x (embedDyadicCoeff hk X₀)
  rw [matrixUnitsMap_embedDyadicCoeff hEN_compat hk X₀] at hbest
  have hdist' : ‖τ.toGNS (x - matrixUnitsMap (E_N k₀) X₀)‖ < ε := by
    rwa [Metric.mem_ball, dist_eq_norm, norm_sub_rev, ← map_sub] at hdist
  exact hbest.trans_lt hdist'

private lemma exists_sotLimit_condExp
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {T : VonNeumannAlgebra H₁} (h1T : (1 : T) ≠ 0)
    {τ : T →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState)
    {E_N : (k : ℕ) → Fin (2 ^ k) → Fin (2 ^ k) → T}
    (hEN_star : ∀ k i j, star (E_N k i j) = E_N k j i)
    (hEN_mul : ∀ k i j p q, E_N k i j * E_N k p q = if j = p then E_N k i q else 0)
    (hEN_sum : ∀ k, ∑ i : Fin (2 ^ k), E_N k i i = 1)
    (hEN_compat : ∀ k X,
      matrixUnitsMap (E_N (k + 1)) (matrixDoubling k X) = matrixUnitsMap (E_N k) X)
    {M : VonNeumannAlgebra H₂} (hfin : StarProjection.IsProjectionFinite M)
    {E_M : (k : ℕ) → Fin (2 ^ k) → Fin (2 ^ k) → M}
    (hEM_star : ∀ k i j, star (E_M k i j) = E_M k j i)
    (hEM_mul : ∀ k i j p q, E_M k i j * E_M k p q = if j = p then E_M k i q else 0)
    (hEM_sum : ∀ k, ∑ i : Fin (2 ^ k), E_M k i i = 1)
    (hEM_compat : ∀ k X,
      matrixUnitsMap (E_M (k + 1)) (matrixDoubling k X) = matrixUnitsMap (E_M k) X)
    (x : T) (k : ℕ → ℕ)
    (hk : ∀ j : ℕ, ‖τ.toGNS (x - condExpMatrix (E_N (k j)) τ x)‖ < (2 : ℝ)⁻¹ ^ (2 * j + 3)) :
    ∃ L : M, ∀ ξ : H₂,
      Tendsto (fun j ↦ (matrixUnitsMap (E_M (k j)) (condExpMatrixCoeff (E_N (k j)) τ x)).val ξ)
        atTop (𝓝 (L.val ξ)) := by
  let a : ℕ → M := fun m ↦ matrixUnitsMap (E_M m) (condExpMatrixCoeff (E_N m) τ x)
  have ha_norm : ∀ m : ℕ, ‖a m‖ ≤ ‖x‖ := fun m ↦
    (norm_matrixUnitsMap_le_of_tower_pair h1T (hEN_star m) (hEN_mul m) (hEN_sum m)
      (hEM_star m) (hEM_mul m) _).trans
      (norm_condExpMatrix_le (by positivity) hτ (hEN_star m) (hEN_mul m) (hEN_sum m) x)
  let m_lvl : ℕ → ℕ := fun j ↦ max (k j) (k (j + 1))
  let D : ∀ j : ℕ, Matrix (Fin (2 ^ (m_lvl j))) (Fin (2 ^ (m_lvl j))) ℂ := fun j ↦
    embedDyadicCoeff (le_max_left (k j) (k (j + 1))) (condExpMatrixCoeff (E_N (k j)) τ x) -
    embedDyadicCoeff (le_max_right (k j) (k (j + 1))) (condExpMatrixCoeff (E_N (k (j + 1))) τ x)
  have hD_M : ∀ j : ℕ, matrixUnitsMap (E_M (m_lvl j)) (D j) = a (k j) - a (k (j + 1)) := fun j ↦ by
    dsimp only [D, a]
    rw [matrixUnitsMap_sub, matrixUnitsMap_embedDyadicCoeff hEM_compat,
      matrixUnitsMap_embedDyadicCoeff hEM_compat]
  have hD_L2 : ∀ j : ℕ, ‖τ.toGNS (matrixUnitsMap (E_N (m_lvl j)) (D j))‖ <
      (2 : ℝ)⁻¹ ^ (2 * j + 2) := fun j ↦ by
    dsimp only [D]
    rw [matrixUnitsMap_sub, matrixUnitsMap_embedDyadicCoeff hEN_compat,
      matrixUnitsMap_embedDyadicCoeff hEN_compat]
    change ‖τ.toGNS (condExpMatrix (E_N (k j)) τ x - condExpMatrix (E_N (k (j + 1))) τ x)‖ < _
    have hsplit : condExpMatrix (E_N (k j)) τ x - condExpMatrix (E_N (k (j + 1))) τ x =
        -(x - condExpMatrix (E_N (k j)) τ x) + (x - condExpMatrix (E_N (k (j + 1))) τ x) := by abel
    rw [hsplit, map_add, map_neg]
    have htri : ‖-τ.toGNS (x - condExpMatrix (E_N (k j)) τ x) +
        τ.toGNS (x - condExpMatrix (E_N (k (j + 1))) τ x)‖ ≤
        ‖τ.toGNS (x - condExpMatrix (E_N (k j)) τ x)‖ +
        ‖τ.toGNS (x - condExpMatrix (E_N (k (j + 1))) τ x)‖ :=
      (norm_add_le _ _).trans_eq (by rw [norm_neg])
    have h1 := hk j
    have h2 : ‖τ.toGNS (x - condExpMatrix (E_N (k (j + 1))) τ x)‖ < (2 : ℝ)⁻¹ ^ (2 * j + 3) :=
      (hk (j + 1)).trans (pow_lt_pow_right_of_lt_one₀ (by positivity) (by norm_num) (by omega))
    have hpow : (2 : ℝ)⁻¹ ^ (2 * j + 3) + (2 : ℝ)⁻¹ ^ (2 * j + 3) = (2 : ℝ)⁻¹ ^ (2 * j + 2) := by
      have : (2 * j + 3 : ℕ) = (2 * j + 2) + 1 := by omega
      rw [this, pow_succ]; ring
    linarith
  choose P hP_proj hP_sub hP_norm using fun j : ℕ ↦
    exists_trunc_proj_of_norm_toGNS_lt hτ hEN_star hEN_mul hEN_sum hEM_star hEM_mul hEM_sum
      hEM_compat (D j) (hD_L2 j)
  let Q : ℕ → M := fun N ↦ projSupFamily (fun j : {j : ℕ // N ≤ j} ↦ P j.val)
  have hQ_proj : ∀ N, IsStarProjection (Q N) := fun N ↦ isStarProjection_projSupFamily _
  have hQ_inf : projInfFamily Q = 0 :=
    inf_sup_vanish_of_dyadic_subequiv hfin hEM_star hEM_mul hEM_compat P hP_proj hP_sub
  have hsup_one : projSupFamily (fun N ↦ 1 - Q N) = 1 := by
    rw [← one_sub_projInfFamily Q hQ_proj, hQ_inf, sub_zero]
  have hcauchy_range : ∀ N : ℕ, ∀ v ∈ ((1 - Q N).val.range : Set H₂),
      CauchySeq (fun j ↦ (a (k j)).val v) := by
    rintro N _ ⟨η, rfl⟩
    let v : H₂ := (1 - Q N).val η
    have hstep_bound : ∀ j : ℕ, N ≤ j →
        ‖(a (k j)).val v - (a (k (j + 1))).val v‖ ≤ (2 : ℝ)⁻¹ ^ (j + 1) * ‖v‖ := by
      intro j hj
      have hPj_le : StarProjection.ProjLe (P j) (Q N) :=
        projLe_projSupFamily (fun i : {i : ℕ // N ≤ i} ↦ P i.val) (fun i ↦ hP_proj i.val) ⟨j, hj⟩
      have hmul : (1 - P j) * (1 - Q N) = 1 - Q N := by
        rw [sub_mul, one_mul, mul_sub, mul_one, hPj_le.mul_eq, sub_self, sub_zero]
      have hv_fix : (1 - P j).val v = v :=
        DFunLike.congr_fun (congrArg Subtype.val hmul) η
      have hact : (a (k j)).val v - (a (k (j + 1))).val v =
          ((matrixUnitsMap (E_M (m_lvl j)) (D j) * (1 - P j)).val) v := by
        conv_lhs => rw [← hv_fix]
        rw [← sub_apply, ← AddSubgroupClass.coe_sub, ← hD_M j]
        rfl
      rw [hact]
      calc ‖((matrixUnitsMap (E_M (m_lvl j)) (D j) * (1 - P j)).val) v‖
          ≤ ‖matrixUnitsMap (E_M (m_lvl j)) (D j) * (1 - P j)‖ * ‖v‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (2 : ℝ)⁻¹ ^ (j + 1) * ‖v‖ := mul_le_mul_of_nonneg_right (hP_norm j) (norm_nonneg v)
    refine cauchySeq_of_summable_dist ((summable_nat_add_iff N).mp ?_)
    have hsum : Summable (fun j : ℕ ↦ (2 : ℝ)⁻¹ ^ (j + 1) * ‖v‖) := by
      simpa only [pow_succ'] using
        ((summable_geometric_of_lt_one (by positivity) (by norm_num : (2 : ℝ)⁻¹ < 1)).mul_left
          ((2 : ℝ)⁻¹)).mul_right ‖v‖
    refine Summable.of_nonneg_of_le (fun _ ↦ dist_nonneg) (fun j ↦ ?_)
      (hsum.comp_injective (add_right_injective N))
    dsimp only [Function.comp_def]
    rw [dist_eq_norm]
    exact (hstep_bound (j + N) (Nat.le_add_left N j)).trans_eq (by rw [add_comm j N])
  have hspan_dense :
      Dense (Submodule.span ℂ (⋃ N : ℕ, ((1 - Q N).val.range : Set H₂)) : Set H₂) := by
    rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
    intro ξ
    let U : Submodule ℂ H₂ :=
      (⨆ N : ℕ, ((1 - Q N).val.range : Submodule ℂ H₂).topologicalClosure).topologicalClosure
    have hU_eq : U = ⊤ := by
      have hproj : U.starProjection = (1 : H₂ →L[ℂ] H₂) := by
        change ((projSupFamily (fun N ↦ 1 - Q N) : M) : H₂ →L[ℂ] H₂) = 1
        rw [hsup_one, OneMemClass.coe_one]
      rw [← Submodule.range_starProjection U, hproj]
      exact LinearMap.range_eq_top.mpr Function.surjective_id
    have hU_le : U ≤
        (Submodule.span ℂ (⋃ N : ℕ, ((1 - Q N).val.range : Set H₂))).topologicalClosure :=
      Submodule.topologicalClosure_minimal _ (iSup_le fun N ↦
        Submodule.topologicalClosure_minimal _ (fun y hy ↦
          Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_iUnion.mpr ⟨N, hy⟩)))
          (Submodule.isClosed_topologicalClosure _)) (Submodule.isClosed_topologicalClosure _)
    have hcl :
        (Submodule.span ℂ (⋃ N : ℕ, ((1 - Q N).val.range : Set H₂))).topologicalClosure = ⊤ :=
      eq_top_iff.mpr (hU_eq ▸ hU_le)
    have hmem : ξ ∈ ((Submodule.span ℂ
        (⋃ N : ℕ, ((1 - Q N).val.range : Set H₂))).topologicalClosure : Set H₂) := by
      rw [hcl]; trivial
    rwa [Submodule.topologicalClosure_coe] at hmem
  have hcauchy_span : ∀ v ∈ Submodule.span ℂ (⋃ N : ℕ, ((1 - Q N).val.range : Set H₂)),
      CauchySeq (fun j ↦ (a (k j)).val v) := by
    intro v hv
    refine Submodule.span_induction ?_ ?_ (fun u₁ u₂ _ _ hu₁ hu₂ ↦ ?_)
      (fun c u _ hu ↦ ?_) hv
    · intro y hy
      obtain ⟨N, hyN⟩ := Set.mem_iUnion.mp hy
      exact hcauchy_range N y hyN
    · simp only [map_zero]; exact cauchySeq_const 0
    · simp only [map_add]; exact hu₁.add hu₂
    · simp only [map_smul]
      exact Metric.cauchySeq_iff.mpr fun ε hε ↦ by
        by_cases hc : c = 0
        · subst hc; exact ⟨0, fun _ _ _ _ ↦ by simpa using hε⟩
        · obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / ‖c‖) (div_pos hε (norm_pos_iff.mpr hc))
          refine ⟨N, fun m hm n hn ↦ ?_⟩
          rw [dist_eq_norm]
          calc ‖c • (a (k m)).val u - c • (a (k n)).val u‖
              = ‖c‖ * dist ((a (k m)).val u) ((a (k n)).val u) := by
                rw [← smul_sub, norm_smul, dist_eq_norm]
            _ < ‖c‖ * (ε / ‖c‖) := mul_lt_mul_of_pos_left (hN m hm n hn) (norm_pos_iff.mpr hc)
            _ = ε := mul_div_cancel₀ ε (norm_ne_zero_iff.mpr hc)
  have hcauchy_all : ∀ ξ : H₂, CauchySeq (fun j ↦ (a (k j)).val ξ) := fun ξ ↦ by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let δ : ℝ := ε / (3 * (‖x‖ + 1))
    have hδ : 0 < δ := div_pos hε (by positivity)
    obtain ⟨v, hv_dist, hv_mem⟩ := Metric.dense_iff.mp hspan_dense ξ δ hδ
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hcauchy_span v hv_mem) (ε / 3) (by positivity)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hnorm_vξ : ‖v - ξ‖ < δ := by rwa [Metric.mem_ball, dist_eq_norm] at hv_dist
    have h1 : ‖(a (k m)).val ξ - (a (k m)).val v‖ ≤ ‖x‖ * ‖ξ - v‖ := by
      rw [← map_sub]
      exact ((a (k m)).val.le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (ha_norm (k m)) (norm_nonneg _))
    have h2 : ‖(a (k n)).val v - (a (k n)).val ξ‖ ≤ ‖x‖ * ‖v - ξ‖ := by
      rw [← map_sub]
      exact ((a (k n)).val.le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (ha_norm (k n)) (norm_nonneg _))
    have hprod : ‖x‖ * ‖v - ξ‖ < ε / 3 := by
      have hx1 : 0 < ‖x‖ + 1 := by positivity
      calc ‖x‖ * ‖v - ξ‖ ≤ ‖x‖ * δ := mul_le_mul_of_nonneg_left hnorm_vξ.le (norm_nonneg x)
        _ < (‖x‖ + 1) * δ := mul_lt_mul_of_pos_right (by linarith) hδ
        _ = ε / 3 := by dsimp only [δ]; field_simp
    have hmid : dist ((a (k m)).val v) ((a (k n)).val v) < ε / 3 := hN m hm n hn
    rw [dist_eq_norm] at hmid ⊢
    have h1' : ‖(a (k m)).val ξ - (a (k m)).val v‖ < ε / 3 := by
      rw [norm_sub_rev] at hprod
      exact h1.trans_lt hprod
    have h2' : ‖(a (k n)).val v - (a (k n)).val ξ‖ < ε / 3 := h2.trans_lt hprod
    have htri1 := norm_add_le
      (((a (k m)).val ξ - (a (k m)).val v) + ((a (k m)).val v - (a (k n)).val v))
      ((a (k n)).val v - (a (k n)).val ξ)
    have htri2 := norm_add_le ((a (k m)).val ξ - (a (k m)).val v) ((a (k m)).val v -
        (a (k n)).val v)
    have hsum_eq : (a (k m)).val ξ - (a (k n)).val ξ =
        ((a (k m)).val ξ - (a (k m)).val v) + ((a (k m)).val v - (a (k n)).val v) +
          ((a (k n)).val v - (a (k n)).val ξ) := by abel
    rw [hsum_eq]
    linarith
  choose Lfun hLfun using fun ξ : H₂ ↦ cauchySeq_tendsto_of_complete (hcauchy_all ξ)
  let Lclm : H₂ →L[ℂ] H₂ := LinearMap.mkContinuous
    { toFun := Lfun
      map_add' := fun ξ η ↦ tendsto_nhds_unique (hLfun (ξ + η)) (by
        simp_rw [map_add]; exact (hLfun ξ).add (hLfun η))
      map_smul' := fun c ξ ↦ tendsto_nhds_unique (hLfun (c • ξ)) (by
        simp_rw [map_smul, RingHom.id_apply]; exact (hLfun ξ).const_smul c) }
    ‖x‖ fun ξ ↦ le_of_tendsto (hLfun ξ).norm (Eventually.of_forall fun j ↦
      ((a (k j)).val.le_opNorm ξ).trans (mul_le_mul_of_nonneg_right (ha_norm (k j))
          (norm_nonneg ξ)))
  have hL_mem : Lclm ∈ M := by
    rw [← M.commutant_commutant, mem_commutant_iff]
    intro b' hb'
    ext ξ
    change b' (Lfun ξ) = Lfun (b' ξ)
    refine tendsto_nhds_unique (b'.continuous.continuousAt.tendsto.comp (hLfun ξ)) ?_
    have hcomm : (fun j ↦ b' ((a (k j)).val ξ)) = (fun j ↦ (a (k j)).val (b' ξ)) := by
      ext j
      exact (DFunLike.congr_fun (mem_commutant_iff.mp hb' (a (k j)).val (a (k j)).property) ξ).symm
    change Tendsto (fun j ↦ b' ((a (k j)).val ξ)) atTop (𝓝 (Lfun (b' ξ)))
    rw [hcomm]
    exact hLfun (b' ξ)
  exact ⟨⟨Lclm, hL_mem⟩, hLfun⟩

private lemma condExpMatrixCoeff_add {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    {N : ℕ} (E : Fin N → Fin N → A) (τ : A →ₚ[ℂ] ℂ) (x y : A) :
    condExpMatrixCoeff E τ (x + y) = condExpMatrixCoeff E τ x + condExpMatrixCoeff E τ y := by
  ext i j
  change (N : ℂ) * τ (E j i * (x + y)) = (N : ℂ) * τ (E j i * x) + (N : ℂ) * τ (E j i * y)
  rw [mul_add, map_add, mul_add]

private lemma condExpMatrixCoeff_smul {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    {N : ℕ} (E : Fin N → Fin N → A) (τ : A →ₚ[ℂ] ℂ) (c : ℂ) (x : A) :
    condExpMatrixCoeff E τ (c • x) = c • condExpMatrixCoeff E τ x := by
  ext i j
  change (N : ℂ) * τ (E j i * (c • x)) = c * ((N : ℂ) * τ (E j i * x))
  rw [mul_smul_comm, map_smul, smul_eq_mul]
  ring

private lemma condExpMatrixCoeff_star {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {N : ℕ} {E : Fin N → Fin N → A} (hE_star : ∀ i j, star (E i j) = E j i)
    {τ : A →ₚ[ℂ] ℂ} (hτ_comm : ∀ a b : A, τ (a * b) = τ (b * a)) (x : A) :
    condExpMatrixCoeff E τ (star x) = (condExpMatrixCoeff E τ x)ᴴ := by
  ext i j
  change (N : ℂ) * τ (E j i * star x) = star ((N : ℂ) * τ (E i j * x))
  have hτ_star : ∀ z : A, τ (star z) = star (τ z) := fun z ↦ by
    calc τ (star z) = ⟪τ.toGNS z, τ.toGNS 1⟫_ℂ := by rw [inner_toGNS, mul_one]
      _ = star ⟪τ.toGNS 1, τ.toGNS z⟫_ℂ := (inner_conj_symm _ _).symm
      _ = star (τ z) := by rw [inner_toGNS, star_one, one_mul]
  rw [← hE_star i j, ← star_mul, hτ_star (x * E i j), hτ_comm x (E i j), star_mul]
  change (N : ℂ) * star (τ (E i j * x)) = star (τ (E i j * x)) * star (N : ℂ)
  simp only [Complex.star_def, map_natCast, mul_comm]

private lemma norm_toGNS_condExp_mul_sub_lt {T : VonNeumannAlgebra H}
    {τ : T →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState)
    {k : ℕ} (hk : 0 < k) {E : Fin k → Fin k → T}
    (hE_star : ∀ i j, star (E i j) = E j i)
    (hE_mul : ∀ i j p q, E i j * E p q = if j = p then E i q else 0)
    (hE_sum : ∑ i : Fin k, E i i = 1)
    {x y : T} {j : ℕ}
    (hx : ‖τ.toGNS (x - condExpMatrix E τ x)‖ < (2 : ℝ)⁻¹ ^ (2 * j + 4) / (‖y‖ + 1))
    (hy : ‖τ.toGNS (y - condExpMatrix E τ y)‖ < (2 : ℝ)⁻¹ ^ (2 * j + 4) / (‖x‖ + 1))
    (hxy : ‖τ.toGNS (x * y - condExpMatrix E τ (x * y))‖ < (2 : ℝ)⁻¹ ^ (2 * j + 3)) :
    ‖τ.toGNS (condExpMatrix E τ (x * y) -
      condExpMatrix E τ x * condExpMatrix E τ y)‖ < (2 : ℝ)⁻¹ ^ (2 * j + 2) := by
  have hsplit : condExpMatrix E τ (x * y) - condExpMatrix E τ x * condExpMatrix E τ y =
      -(x * y - condExpMatrix E τ (x * y)) +
        (x - condExpMatrix E τ x) * y +
        condExpMatrix E τ x * (y - condExpMatrix E τ y) := by
    rw [sub_mul, mul_sub]; abel
  rw [hsplit, map_add, map_add]
  have hnorm_ce : ‖condExpMatrix E τ x‖ ≤ ‖x‖ :=
    norm_condExpMatrix_le hk hτ hE_star hE_mul hE_sum x
  have hb1 : ‖τ.toGNS (-(x * y - condExpMatrix E τ (x * y)))‖ < (2 : ℝ)⁻¹ ^ (2 * j + 3) := by
    rw [map_neg, norm_neg]; exact hxy
  have hb2 : ‖τ.toGNS ((x - condExpMatrix E τ x) * y)‖ < (2 : ℝ)⁻¹ ^ (2 * j + 4) := by
    have h1 := norm_toGNS_mul_right_vn hτ (x - condExpMatrix E τ x) y
    have hy1 : 0 < ‖y‖ + 1 := by positivity
    have hlt1 : ‖τ.toGNS (x - condExpMatrix E τ x)‖ * (‖y‖ + 1) < (2 : ℝ)⁻¹ ^ (2 * j + 4) :=
      (lt_div_iff₀ hy1).mp hx
    have h2 : ‖τ.toGNS (x - condExpMatrix E τ x)‖ * ‖y‖ < (2 : ℝ)⁻¹ ^ (2 * j + 4) :=
      (mul_le_mul_of_nonneg_left (by linarith : ‖y‖ ≤ ‖y‖ + 1) (norm_nonneg _)).trans_lt hlt1
    exact h1.trans_lt h2
  have hb3 : ‖τ.toGNS (condExpMatrix E τ x * (y - condExpMatrix E τ y))‖ <
      (2 : ℝ)⁻¹ ^ (2 * j + 4) := by
    have h1 := norm_toGNS_mul_left_vn τ (condExpMatrix E τ x) (y - condExpMatrix E τ y)
    have hx1 : 0 < ‖x‖ + 1 := by positivity
    have hlt1 : (‖x‖ + 1) * ‖τ.toGNS (y - condExpMatrix E τ y)‖ < (2 : ℝ)⁻¹ ^ (2 * j + 4) := by
      rw [mul_comm]; exact (lt_div_iff₀ hx1).mp hy
    have hnn := norm_nonneg (τ.toGNS (y - condExpMatrix E τ y))
    have h2 : ‖condExpMatrix E τ x‖ * ‖τ.toGNS (y - condExpMatrix E τ y)‖ <
        (2 : ℝ)⁻¹ ^ (2 * j + 4) := by
      by_cases h0 : ‖τ.toGNS (y - condExpMatrix E τ y)‖ = 0
      · rw [h0, mul_zero]; positivity
      · have hpos : 0 < ‖τ.toGNS (y - condExpMatrix E τ y)‖ := lt_of_le_of_ne hnn (Ne.symm h0)
        calc ‖condExpMatrix E τ x‖ * ‖τ.toGNS (y - condExpMatrix E τ y)‖
            ≤ ‖x‖ * ‖τ.toGNS (y - condExpMatrix E τ y)‖ := mul_le_mul_of_nonneg_right hnorm_ce hnn
          _ < (‖x‖ + 1) * ‖τ.toGNS (y - condExpMatrix E τ y)‖ :=
              mul_lt_mul_of_pos_right (by linarith) hpos
          _ < (2 : ℝ)⁻¹ ^ (2 * j + 4) := hlt1
    exact h1.trans_lt h2
  have hpow : (2 : ℝ)⁻¹ ^ (2 * j + 3) + ((2 : ℝ)⁻¹ ^ (2 * j + 4) + (2 : ℝ)⁻¹ ^ (2 * j + 4)) =
      (2 : ℝ)⁻¹ ^ (2 * j + 2) := by
    have h3 : (2 * j + 3 : ℕ) = (2 * j + 2) + 1 := by omega
    have h4 : (2 * j + 4 : ℕ) = (2 * j + 2) + 2 := by omega
    rw [h3, h4, pow_succ, pow_succ, pow_succ]; ring
  have htri1 := norm_add_le
    (τ.toGNS (-(x * y - condExpMatrix E τ (x * y))) + τ.toGNS ((x - condExpMatrix E τ x) * y))
    (τ.toGNS (condExpMatrix E τ x * (y - condExpMatrix E τ y)))
  have htri2 := norm_add_le
    (τ.toGNS (-(x * y - condExpMatrix E τ (x * y))))
    (τ.toGNS ((x - condExpMatrix E τ x) * y))
  linarith [hb1, hb2, hb3, hpow, htri1, htri2]

private lemma exists_condExp_sotLimit_fun
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {T : VonNeumannAlgebra H₁} (h1T : (1 : T) ≠ 0)
    {τ : T →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState)
    {E_N : (k : ℕ) → Fin (2 ^ k) → Fin (2 ^ k) → T}
    (hEN_star : ∀ k i j, star (E_N k i j) = E_N k j i)
    (hEN_mul : ∀ k i j p q, E_N k i j * E_N k p q = if j = p then E_N k i q else 0)
    (hEN_sum : ∀ k, ∑ i : Fin (2 ^ k), E_N k i i = 1)
    (hEN_compat : ∀ k X,
      matrixUnitsMap (E_N (k + 1)) (matrixDoubling k X) = matrixUnitsMap (E_N k) X)
    (hEN_dense : Dense (⋃ k : ℕ, Set.range (fun X : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ ↦
      τ.toGNS (matrixUnitsMap (E_N k) X))))
    {M : VonNeumannAlgebra H₂} (hfin : StarProjection.IsProjectionFinite M)
    {E_M : (k : ℕ) → Fin (2 ^ k) → Fin (2 ^ k) → M}
    (hEM_star : ∀ k i j, star (E_M k i j) = E_M k j i)
    (hEM_mul : ∀ k i j p q, E_M k i j * E_M k p q = if j = p then E_M k i q else 0)
    (hEM_sum : ∀ k, ∑ i : Fin (2 ^ k), E_M k i i = 1)
    (hEM_compat : ∀ k X,
      matrixUnitsMap (E_M (k + 1)) (matrixDoubling k X) = matrixUnitsMap (E_M k) X) :
    ∃ Φ : T → M, ∀ (x : T) (k : ℕ → ℕ),
      (∀ j, ‖τ.toGNS (x - condExpMatrix (E_N (k j)) τ x)‖ < (2 : ℝ)⁻¹ ^ (2 * j + 3)) →
      ∀ ξ : H₂, Tendsto (fun j ↦
        (matrixUnitsMap (E_M (k j)) (condExpMatrixCoeff (E_N (k j)) τ x)).val ξ)
        atTop (𝓝 ((Φ x).val ξ)) := by
  have hlim_ex : ∀ x : T, ∃ L : M,
      ∀ (k : ℕ → ℕ),
        (∀ j, ‖τ.toGNS (x - condExpMatrix (E_N (k j)) τ x)‖ < (2 : ℝ)⁻¹ ^ (2 * j + 3)) →
        ∀ ξ : H₂, Tendsto (fun j ↦
          (matrixUnitsMap (E_M (k j)) (condExpMatrixCoeff (E_N (k j)) τ x)).val ξ)
          atTop (𝓝 (L.val ξ)) := by
    intro x
    have htend := tendsto_norm_toGNS_sub_condExpMatrix hτ hEN_star hEN_mul hEN_sum hEN_compat
      hEN_dense x
    have hex0 : ∀ j : ℕ, ∃ k0 : ℕ,
        ‖τ.toGNS (x - condExpMatrix (E_N k0) τ x)‖ < (2 : ℝ)⁻¹ ^ (2 * j + 3) := fun j ↦ by
      obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.mp htend ((2 : ℝ)⁻¹ ^ (2 * j + 3)) (by positivity)
      exact ⟨N0, by simpa [Real.norm_of_nonneg (norm_nonneg _)] using hN0 N0 le_rfl⟩
    choose k0 hk0 using hex0
    obtain ⟨L, hL_lim⟩ := exists_sotLimit_condExp h1T hτ hEN_star hEN_mul hEN_sum
      hEN_compat hfin hEM_star hEM_mul hEM_sum hEM_compat x k0 hk0
    refine ⟨L, fun k hk ↦ ?_⟩
    obtain ⟨L', hL'_lim⟩ := exists_sotLimit_condExp h1T hτ hEN_star hEN_mul hEN_sum
      hEN_compat hfin hEM_star hEM_mul hEM_sum hEM_compat x k hk
    have hLL' : L = L' := by
      let m_lvl : ℕ → ℕ := fun j ↦ max (k0 j) (k j)
      let A : (j : ℕ) → Matrix (Fin (2 ^ (m_lvl j))) (Fin (2 ^ (m_lvl j))) ℂ := fun j ↦
        embedDyadicCoeff (le_max_left (k0 j) (k j)) (condExpMatrixCoeff (E_N (k0 j)) τ x)
      let B : (j : ℕ) → Matrix (Fin (2 ^ (m_lvl j))) (Fin (2 ^ (m_lvl j))) ℂ := fun j ↦
        embedDyadicCoeff (le_max_right (k0 j) (k j)) (condExpMatrixCoeff (E_N (k j)) τ x)
      refine eq_of_sot_diff_l2_fast hτ hEN_star hEN_mul hEN_sum hfin hEM_star hEM_mul hEM_sum
        hEM_compat A B (fun j ↦ ?_) (fun ξ ↦ ?_) (fun ξ ↦ ?_)
      · dsimp only [A, B]
        rw [matrixUnitsMap_sub, matrixUnitsMap_embedDyadicCoeff hEN_compat,
          matrixUnitsMap_embedDyadicCoeff hEN_compat]
        change ‖τ.toGNS (condExpMatrix (E_N (k0 j)) τ x - condExpMatrix (E_N (k j)) τ x)‖ < _
        have hsplit : condExpMatrix (E_N (k0 j)) τ x - condExpMatrix (E_N (k j)) τ x =
            -(x - condExpMatrix (E_N (k0 j)) τ x) + (x - condExpMatrix (E_N (k j)) τ x) := by abel
        rw [hsplit, map_add, map_neg]
        have htri : ‖-τ.toGNS (x - condExpMatrix (E_N (k0 j)) τ x) +
            τ.toGNS (x - condExpMatrix (E_N (k j)) τ x)‖ ≤
            ‖τ.toGNS (x - condExpMatrix (E_N (k0 j)) τ x)‖ +
            ‖τ.toGNS (x - condExpMatrix (E_N (k j)) τ x)‖ :=
          (norm_add_le _ _).trans_eq (by rw [norm_neg])
        have h1 := hk0 j
        have h2 := hk j
        have hpow : (2 : ℝ)⁻¹ ^ (2 * j + 3) + (2 : ℝ)⁻¹ ^ (2 * j + 3) =
            (2 : ℝ)⁻¹ ^ (2 * j + 2) := by
          have : (2 * j + 3 : ℕ) = (2 * j + 2) + 1 := by omega
          rw [this, pow_succ]; ring
        linarith
      · simpa only [A, matrixUnitsMap_embedDyadicCoeff hEM_compat] using hL_lim ξ
      · simpa only [B, matrixUnitsMap_embedDyadicCoeff hEM_compat] using hL'_lim ξ
    exact hLL' ▸ hL'_lim
  exact ⟨fun x ↦ Classical.choose (hlim_ex x), fun x ↦ Classical.choose_spec (hlim_ex x)⟩

private lemma condExp_sotLimit_mul
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {T : VonNeumannAlgebra H₁} (h1T : (1 : T) ≠ 0)
    {τ : T →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState)
    {E_N : (k : ℕ) → Fin (2 ^ k) → Fin (2 ^ k) → T}
    (hEN_star : ∀ k i j, star (E_N k i j) = E_N k j i)
    (hEN_mul : ∀ k i j p q, E_N k i j * E_N k p q = if j = p then E_N k i q else 0)
    (hEN_sum : ∀ k, ∑ i : Fin (2 ^ k), E_N k i i = 1)
    (hEN_compat : ∀ k X,
      matrixUnitsMap (E_N (k + 1)) (matrixDoubling k X) = matrixUnitsMap (E_N k) X)
    (hEN_dense : Dense (⋃ k : ℕ, Set.range (fun X : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ ↦
      τ.toGNS (matrixUnitsMap (E_N k) X))))
    {M : VonNeumannAlgebra H₂} (hfin : StarProjection.IsProjectionFinite M)
    {E_M : (k : ℕ) → Fin (2 ^ k) → Fin (2 ^ k) → M}
    (hEM_star : ∀ k i j, star (E_M k i j) = E_M k j i)
    (hEM_mul : ∀ k i j p q, E_M k i j * E_M k p q = if j = p then E_M k i q else 0)
    (hEM_sum : ∀ k, ∑ i : Fin (2 ^ k), E_M k i i = 1)
    (hEM_compat : ∀ k X,
      matrixUnitsMap (E_M (k + 1)) (matrixDoubling k X) = matrixUnitsMap (E_M k) X)
    {Φ : T → M}
    (hΦ_lim : ∀ (x : T) (k : ℕ → ℕ),
      (∀ j, ‖τ.toGNS (x - condExpMatrix (E_N (k j)) τ x)‖ < (2 : ℝ)⁻¹ ^ (2 * j + 3)) →
      ∀ ξ : H₂, Tendsto (fun j ↦
        (matrixUnitsMap (E_M (k j)) (condExpMatrixCoeff (E_N (k j)) τ x)).val ξ)
        atTop (𝓝 ((Φ x).val ξ))) (x y : T) :
    Φ (x * y) = Φ x * Φ y := by
  have htx := tendsto_norm_toGNS_sub_condExpMatrix hτ hEN_star hEN_mul hEN_sum hEN_compat
    hEN_dense x
  have hty := tendsto_norm_toGNS_sub_condExpMatrix hτ hEN_star hEN_mul hEN_sum hEN_compat
    hEN_dense y
  have htxy := tendsto_norm_toGNS_sub_condExpMatrix hτ hEN_star hEN_mul hEN_sum hEN_compat
    hEN_dense (x * y)
  have hex : ∀ j : ℕ, ∃ k0 : ℕ,
      ‖τ.toGNS (x - condExpMatrix (E_N k0) τ x)‖ < (2 : ℝ)⁻¹ ^ (2 * j + 4) / (‖y‖ + 1) ∧
      ‖τ.toGNS (y - condExpMatrix (E_N k0) τ y)‖ < (2 : ℝ)⁻¹ ^ (2 * j + 4) / (‖x‖ + 1) ∧
      ‖τ.toGNS ((x * y) - condExpMatrix (E_N k0) τ (x * y))‖ < (2 : ℝ)⁻¹ ^ (2 * j + 3) :=
    fun j ↦ by
      obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp htx
        ((2 : ℝ)⁻¹ ^ (2 * j + 4) / (‖y‖ + 1)) (by positivity)
      obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.mp hty
        ((2 : ℝ)⁻¹ ^ (2 * j + 4) / (‖x‖ + 1)) (by positivity)
      obtain ⟨N3, hN3⟩ := Metric.tendsto_atTop.mp htxy ((2 : ℝ)⁻¹ ^ (2 * j + 3)) (by positivity)
      let N := max N1 (max N2 N3)
      exact ⟨N,
        by simpa [Real.norm_of_nonneg (norm_nonneg _)] using hN1 N (le_max_left _ _),
        by simpa [Real.norm_of_nonneg (norm_nonneg _)] using
          hN2 N ((le_max_left _ _).trans (le_max_right _ _)),
        by simpa [Real.norm_of_nonneg (norm_nonneg _)] using
          hN3 N ((le_max_right _ _).trans (le_max_right _ _))⟩
  choose k hk using hex
  have hkx : ∀ j, ‖τ.toGNS (x - condExpMatrix (E_N (k j)) τ x)‖ < (2 : ℝ)⁻¹ ^ (2 * j + 3) :=
    fun j ↦ (hk j).1.trans_le (by
      calc (2 : ℝ)⁻¹ ^ (2 * j + 4) / (‖y‖ + 1)
          ≤ (2 : ℝ)⁻¹ ^ (2 * j + 4) := div_le_self (by positivity) (by linarith [norm_nonneg y])
        _ ≤ (2 : ℝ)⁻¹ ^ (2 * j + 3) :=
            pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega))
  have hky : ∀ j, ‖τ.toGNS (y - condExpMatrix (E_N (k j)) τ y)‖ < (2 : ℝ)⁻¹ ^ (2 * j + 3) :=
    fun j ↦ (hk j).2.1.trans_le (by
      calc (2 : ℝ)⁻¹ ^ (2 * j + 4) / (‖x‖ + 1)
          ≤ (2 : ℝ)⁻¹ ^ (2 * j + 4) := div_le_self (by positivity) (by linarith [norm_nonneg x])
        _ ≤ (2 : ℝ)⁻¹ ^ (2 * j + 3) :=
            pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega))
  have lx := hΦ_lim x k hkx
  have ly := hΦ_lim y k hky
  have lxy := hΦ_lim (x * y) k (fun j ↦ (hk j).2.2)
  let A : (j : ℕ) → Matrix (Fin (2 ^ (k j))) (Fin (2 ^ (k j))) ℂ := fun j ↦
    condExpMatrixCoeff (E_N (k j)) τ (x * y)
  let B : (j : ℕ) → Matrix (Fin (2 ^ (k j))) (Fin (2 ^ (k j))) ℂ := fun j ↦
    condExpMatrixCoeff (E_N (k j)) τ x * condExpMatrixCoeff (E_N (k j)) τ y
  refine eq_of_sot_diff_l2_fast hτ hEN_star hEN_mul hEN_sum hfin hEM_star hEM_mul hEM_sum
    hEM_compat A B (fun j ↦ ?_) (fun ξ ↦ lxy ξ) (fun ξ ↦ ?_)
  · dsimp only [A, B]
    rw [matrixUnitsMap_sub, matrixUnitsMap_mul (hEN_mul (k j))]
    exact norm_toGNS_condExp_mul_sub_lt hτ (by positivity) (hEN_star (k j)) (hEN_mul (k j))
      (hEN_sum (k j)) (hk j).1 (hk j).2.1 (hk j).2.2
  · refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    have hax_norm : ∀ j, ‖matrixUnitsMap (E_M (k j)) (condExpMatrixCoeff (E_N (k j)) τ x)‖ ≤
        ‖x‖ := fun j ↦
      (norm_matrixUnitsMap_le_of_tower_pair h1T (hEN_star (k j)) (hEN_mul (k j)) (hEN_sum (k j))
        (hEM_star (k j)) (hEM_mul (k j)) _).trans
        (norm_condExpMatrix_le (by positivity) hτ (hEN_star (k j)) (hEN_mul (k j))
          (hEN_sum (k j)) x)
    obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp (ly ξ) (ε / (2 * (‖x‖ + 1))) (by positivity)
    obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.mp (lx ((Φ y).val ξ)) (ε / 2) (by positivity)
    refine ⟨max N1 N2, fun j hj ↦ ?_⟩
    have hj1 : N1 ≤ j := (le_max_left N1 N2).trans hj
    have hj2 : N2 ≤ j := (le_max_right N1 N2).trans hj
    dsimp only [B]
    rw [matrixUnitsMap_mul (hEM_mul (k j)), dist_eq_norm]
    let axj := matrixUnitsMap (E_M (k j)) (condExpMatrixCoeff (E_N (k j)) τ x)
    let ayj := matrixUnitsMap (E_M (k j)) (condExpMatrixCoeff (E_N (k j)) τ y)
    change ‖axj.val (ayj.val ξ) - (Φ x).val ((Φ y).val ξ)‖ < ε
    have hsplit : axj.val (ayj.val ξ) - (Φ x).val ((Φ y).val ξ) =
        axj.val (ayj.val ξ - (Φ y).val ξ) + (axj.val ((Φ y).val ξ) - (Φ x).val ((Φ y).val ξ)) := by
      rw [map_sub]; abel
    rw [hsplit]
    have h1 : ‖axj.val (ayj.val ξ - (Φ y).val ξ)‖ < ε / 2 := by
      have hle : ‖axj.val (ayj.val ξ - (Φ y).val ξ)‖ ≤ ‖x‖ * ‖ayj.val ξ - (Φ y).val ξ‖ :=
        (axj.val.le_opNorm (ayj.val ξ - (Φ y).val ξ)).trans
          (mul_le_mul_of_nonneg_right (hax_norm j) (norm_nonneg (ayj.val ξ - (Φ y).val ξ)))
      have hd : ‖ayj.val ξ - (Φ y).val ξ‖ < ε / (2 * (‖x‖ + 1)) := by
        simpa [dist_eq_norm, ayj] using hN1 j hj1
      have hx1 : 0 < ‖x‖ + 1 := by positivity
      have hlt1 : (‖x‖ + 1) * ‖ayj.val ξ - (Φ y).val ξ‖ < ε / 2 := by
        rw [mul_comm]
        exact (lt_div_iff₀ hx1).mp (by rwa [← div_div] at hd)
      calc ‖axj.val (ayj.val ξ - (Φ y).val ξ)‖
          ≤ ‖x‖ * ‖ayj.val ξ - (Φ y).val ξ‖ := hle
        _ ≤ (‖x‖ + 1) * ‖ayj.val ξ - (Φ y).val ξ‖ :=
            mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ < ε / 2 := hlt1
    have h2 : ‖axj.val ((Φ y).val ξ) - (Φ x).val ((Φ y).val ξ)‖ < ε / 2 := by
      simpa [dist_eq_norm, axj] using hN2 j hj2
    exact (norm_add_le _ _).trans_lt (by linarith)

private lemma condExp_sotLimit_star
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {T : VonNeumannAlgebra H₁} {τ : T →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState)
    {E_N : (k : ℕ) → Fin (2 ^ k) → Fin (2 ^ k) → T}
    (hEN_star : ∀ k i j, star (E_N k i j) = E_N k j i)
    (hEN_mul : ∀ k i j p q, E_N k i j * E_N k p q = if j = p then E_N k i q else 0)
    (hEN_sum : ∀ k, ∑ i : Fin (2 ^ k), E_N k i i = 1)
    (hEN_compat : ∀ k X,
      matrixUnitsMap (E_N (k + 1)) (matrixDoubling k X) = matrixUnitsMap (E_N k) X)
    (hEN_dense : Dense (⋃ k : ℕ, Set.range (fun X : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ ↦
      τ.toGNS (matrixUnitsMap (E_N k) X))))
    {M : VonNeumannAlgebra H₂}
    {E_M : (k : ℕ) → Fin (2 ^ k) → Fin (2 ^ k) → M}
    (hEM_star : ∀ k i j, star (E_M k i j) = E_M k j i)
    {Φ : T → M}
    (hΦ_lim : ∀ (x : T) (k : ℕ → ℕ),
      (∀ j, ‖τ.toGNS (x - condExpMatrix (E_N (k j)) τ x)‖ < (2 : ℝ)⁻¹ ^ (2 * j + 3)) →
      ∀ ξ : H₂, Tendsto (fun j ↦
        (matrixUnitsMap (E_M (k j)) (condExpMatrixCoeff (E_N (k j)) τ x)).val ξ)
        atTop (𝓝 ((Φ x).val ξ))) (x : T) :
    Φ (star x) = star (Φ x) := by
  have htx := tendsto_norm_toGNS_sub_condExpMatrix hτ hEN_star hEN_mul hEN_sum hEN_compat
    hEN_dense x
  have htsx := tendsto_norm_toGNS_sub_condExpMatrix hτ hEN_star hEN_mul hEN_sum hEN_compat
    hEN_dense (star x)
  have hex : ∀ j : ℕ, ∃ k0 : ℕ,
      ‖τ.toGNS (x - condExpMatrix (E_N k0) τ x)‖ < (2 : ℝ)⁻¹ ^ (2 * j + 3) ∧
      ‖τ.toGNS (star x - condExpMatrix (E_N k0) τ (star x))‖ < (2 : ℝ)⁻¹ ^ (2 * j + 3) :=
    fun j ↦ by
      obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp htx ((2 : ℝ)⁻¹ ^ (2 * j + 3)) (by positivity)
      obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.mp htsx ((2 : ℝ)⁻¹ ^ (2 * j + 3)) (by positivity)
      let N := max N1 N2
      exact ⟨N,
        by simpa [Real.norm_of_nonneg (norm_nonneg _)] using hN1 N (le_max_left _ _),
        by simpa [Real.norm_of_nonneg (norm_nonneg _)] using hN2 N (le_max_right _ _)⟩
  choose k hk using hex
  have lx := hΦ_lim x k (fun j ↦ (hk j).1)
  have lsx := hΦ_lim (star x) k (fun j ↦ (hk j).2)
  apply Subtype.ext; ext ξ
  refine ext_inner_left ℂ fun η ↦ ?_
  have h1 : Tendsto (fun j ↦ ⟪η, (matrixUnitsMap (E_M (k j))
      (condExpMatrixCoeff (E_N (k j)) τ (star x))).val ξ⟫_ℂ)
      atTop (𝓝 ⟪η, (Φ (star x)).val ξ⟫_ℂ) :=
    tendsto_const_nhds.inner (lsx ξ)
  have h2 : Tendsto (fun j ↦ ⟪η, (matrixUnitsMap (E_M (k j))
      (condExpMatrixCoeff (E_N (k j)) τ (star x))).val ξ⟫_ℂ)
      atTop (𝓝 ⟪η, (star (Φ x)).val ξ⟫_ℂ) := by
    have heq : (fun j ↦ ⟪η, (matrixUnitsMap (E_M (k j))
        (condExpMatrixCoeff (E_N (k j)) τ (star x))).val ξ⟫_ℂ) =
        fun j ↦ ⟪(matrixUnitsMap (E_M (k j)) (condExpMatrixCoeff (E_N (k j)) τ x)).val η,
          ξ⟫_ℂ := by
      ext j
      rw [condExpMatrixCoeff_star (hEN_star (k j)) hτ.map_mul_comm,
        matrixUnitsMap_star (hEM_star (k j)), StarMemClass.coe_star,
        ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    rw [heq]
    have hlim2 := Tendsto.inner (𝕜 := ℂ) (lx η) (tendsto_const_nhds (x := ξ))
    have hrhs : ⟪(Φ x).val η, ξ⟫_ℂ = ⟪η, (star (Φ x)).val ξ⟫_ℂ := by
      rw [StarMemClass.coe_star, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right]
    rwa [hrhs] at hlim2
  exact tendsto_nhds_unique h1 h2

private lemma condExp_sotLimit_add
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {T : VonNeumannAlgebra H₁} {τ : T →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState)
    {E_N : (k : ℕ) → Fin (2 ^ k) → Fin (2 ^ k) → T}
    (hEN_star : ∀ k i j, star (E_N k i j) = E_N k j i)
    (hEN_mul : ∀ k i j p q, E_N k i j * E_N k p q = if j = p then E_N k i q else 0)
    (hEN_sum : ∀ k, ∑ i : Fin (2 ^ k), E_N k i i = 1)
    (hEN_compat : ∀ k X,
      matrixUnitsMap (E_N (k + 1)) (matrixDoubling k X) = matrixUnitsMap (E_N k) X)
    (hEN_dense : Dense (⋃ k : ℕ, Set.range (fun X : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ ↦
      τ.toGNS (matrixUnitsMap (E_N k) X))))
    {M : VonNeumannAlgebra H₂}
    {E_M : (k : ℕ) → Fin (2 ^ k) → Fin (2 ^ k) → M}
    {Φ : T → M}
    (hΦ_lim : ∀ (x : T) (k : ℕ → ℕ),
      (∀ j, ‖τ.toGNS (x - condExpMatrix (E_N (k j)) τ x)‖ < (2 : ℝ)⁻¹ ^ (2 * j + 3)) →
      ∀ ξ : H₂, Tendsto (fun j ↦
        (matrixUnitsMap (E_M (k j)) (condExpMatrixCoeff (E_N (k j)) τ x)).val ξ)
        atTop (𝓝 ((Φ x).val ξ))) (x y : T) :
    Φ (x + y) = Φ x + Φ y := by
  have htx := tendsto_norm_toGNS_sub_condExpMatrix hτ hEN_star hEN_mul hEN_sum hEN_compat
    hEN_dense x
  have hty := tendsto_norm_toGNS_sub_condExpMatrix hτ hEN_star hEN_mul hEN_sum hEN_compat
    hEN_dense y
  have htxy := tendsto_norm_toGNS_sub_condExpMatrix hτ hEN_star hEN_mul hEN_sum hEN_compat
    hEN_dense (x + y)
  have hex : ∀ j : ℕ, ∃ k0 : ℕ,
      ‖τ.toGNS (x - condExpMatrix (E_N k0) τ x)‖ < (2 : ℝ)⁻¹ ^ (2 * j + 3) ∧
      ‖τ.toGNS (y - condExpMatrix (E_N k0) τ y)‖ < (2 : ℝ)⁻¹ ^ (2 * j + 3) ∧
      ‖τ.toGNS ((x + y) - condExpMatrix (E_N k0) τ (x + y))‖ < (2 : ℝ)⁻¹ ^ (2 * j + 3) :=
    fun j ↦ by
      obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp htx ((2 : ℝ)⁻¹ ^ (2 * j + 3)) (by positivity)
      obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.mp hty ((2 : ℝ)⁻¹ ^ (2 * j + 3)) (by positivity)
      obtain ⟨N3, hN3⟩ := Metric.tendsto_atTop.mp htxy ((2 : ℝ)⁻¹ ^ (2 * j + 3)) (by positivity)
      let N := max N1 (max N2 N3)
      have hb1 := hN1 N (le_max_left _ _)
      have hb2 := hN2 N ((le_max_left _ _).trans (le_max_right _ _))
      have hb3 := hN3 N ((le_max_right _ _).trans (le_max_right _ _))
      rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)] at hb1 hb2 hb3
      exact ⟨N, hb1, hb2, hb3⟩
  choose k hk using hex
  have lx := hΦ_lim x k (fun j ↦ (hk j).1)
  have ly := hΦ_lim y k (fun j ↦ (hk j).2.1)
  have lxy := hΦ_lim (x + y) k (fun j ↦ (hk j).2.2)
  apply Subtype.ext; ext ξ
  have heq : (fun j ↦ (matrixUnitsMap (E_M (k j))
      (condExpMatrixCoeff (E_N (k j)) τ (x + y))).val ξ) =
      fun j ↦ (matrixUnitsMap (E_M (k j)) (condExpMatrixCoeff (E_N (k j)) τ x)).val ξ +
        (matrixUnitsMap (E_M (k j)) (condExpMatrixCoeff (E_N (k j)) τ y)).val ξ := by
    ext j; rw [condExpMatrixCoeff_add, matrixUnitsMap_add]; rfl
  have lsum := (lx ξ).add (ly ξ)
  rw [← heq] at lsum
  exact tendsto_nhds_unique (lxy ξ) lsum

private lemma condExp_sotLimit_smul
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {T : VonNeumannAlgebra H₁} {τ : T →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState)
    {E_N : (k : ℕ) → Fin (2 ^ k) → Fin (2 ^ k) → T}
    (hEN_star : ∀ k i j, star (E_N k i j) = E_N k j i)
    (hEN_mul : ∀ k i j p q, E_N k i j * E_N k p q = if j = p then E_N k i q else 0)
    (hEN_sum : ∀ k, ∑ i : Fin (2 ^ k), E_N k i i = 1)
    (hEN_compat : ∀ k X,
      matrixUnitsMap (E_N (k + 1)) (matrixDoubling k X) = matrixUnitsMap (E_N k) X)
    (hEN_dense : Dense (⋃ k : ℕ, Set.range (fun X : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ ↦
      τ.toGNS (matrixUnitsMap (E_N k) X))))
    {M : VonNeumannAlgebra H₂}
    {E_M : (k : ℕ) → Fin (2 ^ k) → Fin (2 ^ k) → M}
    {Φ : T → M}
    (hΦ_lim : ∀ (x : T) (k : ℕ → ℕ),
      (∀ j, ‖τ.toGNS (x - condExpMatrix (E_N (k j)) τ x)‖ < (2 : ℝ)⁻¹ ^ (2 * j + 3)) →
      ∀ ξ : H₂, Tendsto (fun j ↦
        (matrixUnitsMap (E_M (k j)) (condExpMatrixCoeff (E_N (k j)) τ x)).val ξ)
        atTop (𝓝 ((Φ x).val ξ))) (c : ℂ) (x : T) :
    Φ (c • x) = c • Φ x := by
  have htx := tendsto_norm_toGNS_sub_condExpMatrix hτ hEN_star hEN_mul hEN_sum hEN_compat
    hEN_dense x
  have htcx := tendsto_norm_toGNS_sub_condExpMatrix hτ hEN_star hEN_mul hEN_sum hEN_compat
    hEN_dense (c • x)
  have hex : ∀ j : ℕ, ∃ k0 : ℕ,
      ‖τ.toGNS (x - condExpMatrix (E_N k0) τ x)‖ < (2 : ℝ)⁻¹ ^ (2 * j + 3) ∧
      ‖τ.toGNS ((c • x) - condExpMatrix (E_N k0) τ (c • x))‖ < (2 : ℝ)⁻¹ ^ (2 * j + 3) :=
    fun j ↦ by
      obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp htx ((2 : ℝ)⁻¹ ^ (2 * j + 3)) (by positivity)
      obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.mp htcx ((2 : ℝ)⁻¹ ^ (2 * j + 3)) (by positivity)
      let N := max N1 N2
      have hb1 := hN1 N (le_max_left _ _)
      have hb2 := hN2 N (le_max_right _ _)
      rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)] at hb1 hb2
      exact ⟨N, hb1, hb2⟩
  choose k hk using hex
  have lx := hΦ_lim x k (fun j ↦ (hk j).1)
  have lcx := hΦ_lim (c • x) k (fun j ↦ (hk j).2)
  apply Subtype.ext; ext ξ
  have heq : (fun j ↦ (matrixUnitsMap (E_M (k j))
      (condExpMatrixCoeff (E_N (k j)) τ (c • x))).val ξ) =
      fun j ↦ c • (matrixUnitsMap (E_M (k j)) (condExpMatrixCoeff (E_N (k j)) τ x)).val ξ := by
    ext j; rw [condExpMatrixCoeff_smul, matrixUnitsMap_smul]; rfl
  have lsmul := (lx ξ).const_smul c
  rw [← heq] at lsmul
  exact tendsto_nhds_unique (lcx ξ) lsmul

/-- **Injective Type $\mathrm{II}_1$ factor embedding:** every separable injective Type
$\mathrm{II}_1$ factor `(T, D)` embeds via a unital `*`-algebra homomorphism `T →⋆ₐ[ℂ] M` into
every concrete Type $\mathrm{II}_1$ von Neumann algebra `M`. -/
theorem exists_starAlgHom_of_isTypeII1Factor_of_isTypeII1
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [SeparableSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {T : VonNeumannAlgebra H₁} {D : T → ℝ≥0∞}
    (hT_inj : T.IsInjective) (hT_fac : StarProjection.IsTypeII1Factor T D)
    {M : VonNeumannAlgebra H₂} (hM : M.IsTypeII1) :
    Nonempty (T →⋆ₐ[ℂ] M) := by
  obtain ⟨τ, hτ_tr, _, hτ_proj, happrox⟩ :=
    exists_normal_faithful_tracialState_of_isTypeII1Factor hT_fac
  obtain ⟨E_N, hEN_star, hEN_mul, hEN_sum, hEN_compat, hEN_dense⟩ :=
    exists_canonical_dyadic_tower hT_inj hT_fac hτ_tr hτ_proj happrox
  obtain ⟨E_M, hEM_star, hEM_mul, hEM_sum, hEM_compat⟩ :=
    exists_dyadic_matrixUnits_of_isTypeII1 hM
  have h1T : (1 : T) ≠ 0 := hT_fac.1.one_ne_zero
  have hfin : StarProjection.IsProjectionFinite M := hM.isProjectionFinite
  obtain ⟨Φ, hΦ_lim⟩ := exists_condExp_sotLimit_fun h1T hτ_tr hEN_star hEN_mul hEN_sum hEN_compat
    hEN_dense hfin hEM_star hEM_mul hEM_sum hEM_compat
  have hΦ_one : Φ 1 = 1 := by
    have hce1 : condExpMatrixCoeff (E_N 0) τ 1 = 1 := by
      rw [← matrixUnitsMap_one (E_N 0) (hEN_sum 0), condExpMatrixCoeff_self (by positivity)
        hτ_tr.map_mul_comm hτ_tr.map_one (hEN_mul 0) (hEN_sum 0)]
    have hk_triv : ∀ j : ℕ, ‖τ.toGNS (1 - condExpMatrix (E_N 0) τ 1)‖ <
        (2 : ℝ)⁻¹ ^ (2 * j + 3) := fun j ↦ by
      have h1 : condExpMatrix (E_N 0) τ 1 = 1 := by
        change matrixUnitsMap (E_N 0) (condExpMatrixCoeff (E_N 0) τ 1) = 1
        rw [hce1, matrixUnitsMap_one (E_N 0) (hEN_sum 0)]
      rw [h1, sub_self, map_zero, norm_zero]
      positivity
    have hlim := hΦ_lim 1 (fun _ ↦ 0) hk_triv
    have hconst : ∀ ξ : H₂, (fun _ : ℕ ↦ (matrixUnitsMap (E_M 0)
        (condExpMatrixCoeff (E_N 0) τ 1)).val ξ) = fun _ ↦ ξ := fun ξ ↦ by
      ext j
      rw [hce1, matrixUnitsMap_one (E_M 0) (hEM_sum 0)]
      rfl
    apply Subtype.ext; ext ξ
    have h1 := hlim ξ
    rw [hconst ξ] at h1
    rw [OneMemClass.coe_one, one_apply_eq_self]
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hΦ_add : ∀ x y : T, Φ (x + y) = Φ x + Φ y :=
    condExp_sotLimit_add hτ_tr hEN_star hEN_mul hEN_sum hEN_compat hEN_dense hΦ_lim
  have hΦ_zero : Φ 0 = 0 := by
    have h0 : Φ 0 + 0 = Φ 0 + Φ 0 := by simpa using hΦ_add 0 0
    exact (add_left_cancel h0).symm
  have hΦ_smul : ∀ (c : ℂ) (x : T), Φ (c • x) = c • Φ x :=
    condExp_sotLimit_smul hτ_tr hEN_star hEN_mul hEN_sum hEN_compat hEN_dense hΦ_lim
  have hΦ_mul : ∀ x y : T, Φ (x * y) = Φ x * Φ y :=
    condExp_sotLimit_mul h1T hτ_tr hEN_star hEN_mul hEN_sum hEN_compat hEN_dense hfin
      hEM_star hEM_mul hEM_sum hEM_compat hΦ_lim
  have hΦ_star : ∀ x : T, Φ (star x) = star (Φ x) :=
    condExp_sotLimit_star hτ_tr hEN_star hEN_mul hEN_sum hEN_compat hEN_dense hEM_star hΦ_lim
  exact ⟨{
    toFun := Φ
    map_one' := hΦ_one
    map_mul' := hΦ_mul
    map_zero' := hΦ_zero
    map_add' := hΦ_add
    commutes' := fun c ↦ by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, hΦ_smul, hΦ_one]
    map_star' := hΦ_star }⟩

end SOTLimitEmbedding

end VonNeumannAlgebra
