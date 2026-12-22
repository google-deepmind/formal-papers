/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Approximation.L2SamplingWidth.Basic

import PaperLib.Analysis.Approximation.L2SamplingWidth.DyadicTelescoping
import PaperLib.Analysis.Approximation.L2SamplingWidth.WeightedLeastSquares
import PaperLib.Analysis.Matrix.SpectralPartition.Subsampling

/-!
# The Dolbeault–Krieg–Ullrich $L_2$ Sampling Theorem, Corollaries, and Sharpness

This module proves the sharp $L_2(\mu)$ linear sampling theorem of Dolbeault, Krieg, and Ullrich
(2023) from Srivastava's Kadison–Singer spectral partition theorem
(`Matrix.srivastava_spectral_partition`), derives its summable real-valued corollaries for linear
and nonlinear sampling widths, and establishes unconditional positive and negative sharpness results
under standard Lean axioms on Euclidean spaces and $\ell_2(\mathbb{N})$.

Given $0 < r < 2$, the proof combines:
1. the truncated dyadic orthogonal multiscale decomposition and simultaneous pointwise residual
   envelope (`MeasureTheory.exists_dyadic_truncated_decomposition`),
2. three-component importance sampling and continuous-to-finite two-block Matrix Chernoff
   discretization without $\sigma$-finiteness
   (`MeasureTheory.exists_twoBlock_matrixChernoff_discretization`),
3. iterated two-block spectral subsampling over `[RCLike 𝕜]`
   (`Matrix.exists_subset_two_block_quadForm_rclike`), and
4. weighted least-squares $L_2(\mu)$ reconstruction
   (`MeasureTheory.linearSamplingWidth_le_of_weightedLeastSquares`), absorbing the $r$-dependent
   constant into the oversampling factor $b \ge 1$ via rank rescaling $m = q n$.

## Main declarations

* `MeasureTheory.dolbeault_krieg_ullrich_samplingWidth_le`: Dolbeault–Krieg–Ullrich (2023)
  bound for `ENNReal.ofReal (linearSamplingWidth 𝕜 F D μ (b * n))` in terms of
  `((n : ℝ≥0∞)⁻¹ * ∑' k, ENNReal.ofReal (linearWidth 𝕜 F D μ (n + k)) ^ r) ^ (1 / r)` for
  `0 < r < 2` and `2 ≤ n` on separable Banach spaces `F` with `FunctionSpaceL2 𝕜 F D μ`.
* `MeasureTheory.exists_nat_linearSamplingWidth_le_of_summable`,
  `MeasureTheory.exists_nat_linearSamplingWidth_le_tsum_div`,
  `MeasureTheory.exists_nat_samplingWidth_le_of_summable`,
  `MeasureTheory.exists_nat_samplingWidth_le_tsum_div`: real-valued $\ell_r$ ($0 < r < 2$) and
  $\ell_1$ ($r = 1$) recovery bounds under summability.
* `MeasureTheory.linearSamplingWidth_euclideanSpace_le_dku`: unconditional proof under standard Lean
  axioms of the Dolbeault–Krieg–Ullrich inequality on `EuclideanSpace ℝ (Fin d)` for all `d : ℕ`,
  `2 ≤ b`, `2 ≤ n`, and `0 < r`.
* `MeasureTheory.not_linearSamplingWidth_le_dku_of_le_one`,
  `MeasureTheory.two_le_of_linearSamplingWidth_euclideanSpace_three_le_dku`: unconditional proofs
  under standard Lean axioms on `EuclideanSpace ℝ (Fin 3)` at `n = 2` showing strict failure for
  `b ≤ 1`, hence proving that oversampling `2 ≤ b` is strictly necessary.
* `MeasureTheory.not_summable_linearWidth_rpow_lpTwoNat`: unconditional proof under standard Lean
  axioms on `lp (fun _ : ℕ ↦ ℝ) 2` over `(ℕ, Measure.count)` that `linearSamplingWidth = 1` for all
  `m` while `linearWidth k ^ r` fails to be summable.

## References

* David Krieg, Paweł Siedlecki, Mario Ullrich, Henryk Woźniakowski, *Exponential tractability of
  $L_2$-approximation with function values*, arXiv:2205.04141 (2022) (source licensed under CC
  BY 4.0).
-/

public section

open TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace

namespace MeasureTheory

/-! ### 1. Dolbeault–Krieg–Ullrich Theorem via Spectral Subsampling and Weighted Least Squares -/

section DKUProofHelpers

private lemma sum_finset_reindexed {α β : Type*} [AddCommMonoid β] (J : Finset α)
    (eJ : Fin J.card ≃ {i : α // i ∈ J}) (g : α → β) :
    (∑ s : Fin J.card, g (eJ s).val) = ∑ i ∈ J, g i := by
  rw [eJ.sum_comp (fun x : {i : α // i ∈ J} ↦ g x.val), Finset.sum_coe_sort J g]

private lemma sum_norm_sq_cons_zero {𝕜 : Type*} [RCLike 𝕜] {d₂ : ℕ} (c : Fin d₂ → 𝕜) :
    (∑ b : Fin (d₂ + 1), ‖(Fin.cons (0 : 𝕜) c : Fin (d₂ + 1) → 𝕜) b‖ ^ 2) =
      ∑ j : Fin d₂, ‖c j‖ ^ 2 := by
  rw [Fin.sum_univ_succ]
  simp

private lemma sum_norm_sq_single_zero_one {𝕜 : Type*} [RCLike 𝕜] (d₂ : ℕ) :
    (∑ b : Fin (d₂ + 1),
      ‖(Pi.single (0 : Fin (d₂ + 1)) (1 : 𝕜) : Fin (d₂ + 1) → 𝕜) b‖ ^ 2) = 1 := by
  rw [Finset.sum_eq_single (0 : Fin (d₂ + 1))]
  · simp
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · intro h0
    exact False.elim (h0 (Finset.mem_univ _))

private lemma linearSamplingWidth_le_of_subsampled_quadForm
    {𝕜 : Type*} {F : Type*} {D : Type*} [RCLike 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [MeasurableSpace D] [Nonempty D] (μ : Measure D) [FunctionSpaceL2 𝕜 F D μ]
    {C_decomp B_err : ℝ} (hC_pos : 0 < C_decomp) (hB_pos : 0 < B_err)
    {k_bud r₁ d₂ K N : ℕ} (hN_pos : 0 < N)
    {φ : Fin r₁ → Lp 𝕜 2 μ} {φ_fn : Fin r₁ → D → 𝕜} (hφ_orth : Orthonormal 𝕜 φ)
    {ψ_fn : Fin d₂ → D → 𝕜} {γ : Fin d₂ → ℝ} {η ρ : D → ℝ} {E_bad : Set D}
    {coeff : F → Fin d₂ → 𝕜}
    (hf_props : ∀ f : F, ‖f‖ ≤ 1 →
      ‖FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (D := D) (μ := μ) f -
          ∑ a : Fin r₁,
            ⟪φ a, FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (D := D) (μ := μ) f⟫_𝕜 • φ a‖ ≤ B_err ∧
      (∑ j : Fin d₂, ‖coeff f j‖ ^ 2 ≤ C_decomp * B_err ^ 2) ∧
      (∀ x : D, x ∉ E_bad →
        ‖FunctionSpaceL2.coeCLM (𝕜 := 𝕜) (F := F) (D := D) (μ := μ) f x -
            ∑ a : Fin r₁,
              ⟪φ a, FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (D := D) (μ := μ) f⟫_𝕜 *
                φ_fn a x‖ ^ 2 ≤
          2 * ‖∑ j : Fin d₂, coeff f j * (γ j • ψ_fn j x)‖ ^ 2 + 2 * η x))
    {y : Fin N → D} {u : Fin N → Fin r₁ → 𝕜} {w : Fin N → Fin (d₂ + 1) → 𝕜}
    (hy_reg : ∀ i : Fin N, y i ∉ E_bad ∧ 0 < ρ (y i))
    (hu_quad : ∀ (i : Fin N) (z₁ : Fin r₁ → 𝕜),
      ‖star (u i) ⬝ᵥ z₁‖ ^ 2 =
        ((N : ℝ) * ρ (y i))⁻¹ * ‖∑ a : Fin r₁, z₁ a * φ_fn a (y i)‖ ^ 2)
    (hw_zero : ∀ i : Fin N,
      ‖star (w i) ⬝ᵥ (Pi.single (0 : Fin (d₂ + 1)) (1 : 𝕜) : Fin (d₂ + 1) → 𝕜)‖ ^ 2 =
        ((N : ℝ) * ρ (y i))⁻¹ * (η (y i) / (2 * (C_decomp * B_err ^ 2))))
    (hw_tail : ∀ (i : Fin N) (c : Fin d₂ → 𝕜),
      ‖star (w i) ⬝ᵥ (Fin.cons (0 : 𝕜) c : Fin (d₂ + 1) → 𝕜)‖ ^ 2 =
        ((N : ℝ) * ρ (y i))⁻¹ * ((1 / 2 : ℝ) * ‖∑ j : Fin d₂, c j * (γ j • ψ_fn j (y i))‖ ^ 2))
    {J : Finset (Fin N)} (hJ_card : J.card ≤ k_bud)
    (hJ_lo : ∀ z₁ : Fin r₁ → 𝕜,
      (1 / 2 : ℝ) * ∑ a : Fin r₁, ‖z₁ a‖ ^ 2 ≤ (2 ^ K : ℝ) * ∑ i ∈ J, ‖star (u i) ⬝ᵥ z₁‖ ^ 2)
    (hJ_hi : ∀ z₂ : Fin (d₂ + 1) → 𝕜,
      (2 ^ K : ℝ) * ∑ i ∈ J, ‖star (w i) ⬝ᵥ z₂‖ ^ 2 ≤ 5 * ∑ b : Fin (d₂ + 1), ‖z₂ b‖ ^ 2) :
    linearSamplingWidth 𝕜 F D μ k_bud ≤ Real.sqrt (1 + 80 * C_decomp) * B_err := by
  set C_r : ℝ := Real.sqrt (1 + 80 * C_decomp)
  have hCr_pos : 0 < C_r := Real.sqrt_pos.mpr (by positivity)
  set E_bound : ℝ := C_decomp * B_err ^ 2
  have hE_pos : 0 < E_bound := by positivity
  let eJ : Fin J.card ≃ {i : Fin N // i ∈ J} := J.equivFin.symm
  let x_sub : Fin J.card → D := fun s ↦ y (eJ s).val
  let lam_sub : Fin J.card → ℝ := fun s ↦ (2 ^ K : ℝ) * ((N : ℝ) * ρ (y (eJ s).val))⁻¹
  have hlam_nn : ∀ s : Fin J.card, 0 ≤ lam_sub s := fun s ↦ by
    have hρ_pos : 0 < ρ (y (eJ s).val) := (hy_reg (eJ s).val).2
    have hN_r : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
    exact mul_nonneg (by positivity) (inv_nonneg.mpr (mul_pos hN_r hρ_pos).le)
  have hframe_sub : ∀ z : Fin r₁ → 𝕜,
      (1 / 2 : ℝ) * ∑ a : Fin r₁, ‖z a‖ ^ 2 ≤
        ∑ s : Fin J.card, lam_sub s * ‖∑ a : Fin r₁, z a * φ_fn a (x_sub s)‖ ^ 2 := by
    intro z
    have hterm : ∀ s : Fin J.card,
        lam_sub s * ‖∑ a : Fin r₁, z a * φ_fn a (x_sub s)‖ ^ 2 =
          (2 ^ K : ℝ) * ‖star (u (eJ s).val) ⬝ᵥ z‖ ^ 2 := fun s ↦ by
      dsimp [lam_sub, x_sub]
      rw [hu_quad (eJ s).val z, mul_assoc]
    simp_rw [hterm, ← Finset.mul_sum]
    rw [sum_finset_reindexed J eJ (fun i ↦ ‖star (u i) ⬝ᵥ z‖ ^ 2)]
    exact hJ_lo z
  refine (antitone_linearSamplingWidth hJ_card).trans ?_
  refine linearSamplingWidth_le_of_weightedLeastSquares hφ_orth φ_fn x_sub hlam_nn
    (by norm_num : (0 : ℝ) < 1 / 2) hframe_sub (mul_nonneg hCr_pos.le hB_pos.le) fun f hf ↦ ?_
  obtain ⟨hf_coarse, hf_coeff, hf_pt⟩ := hf_props f hf
  have hcoarse_sq :
      ‖FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (D := D) (μ := μ) f -
          ∑ a : Fin r₁,
            ⟪φ a, FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (D := D) (μ := μ) f⟫_𝕜 • φ a‖ ^ 2 ≤
        B_err ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hf_coarse 2
  set v_tail : Fin (d₂ + 1) → 𝕜 := Fin.cons (0 : 𝕜) (coeff f)
  set v_zero : Fin (d₂ + 1) → 𝕜 := Pi.single (0 : Fin (d₂ + 1)) (1 : 𝕜)
  have hpt_sub : ∀ s : Fin J.card,
      lam_sub s *
        ‖FunctionSpaceL2.coeCLM (𝕜 := 𝕜) (F := F) (D := D) (μ := μ) f (x_sub s) -
          ∑ a : Fin r₁,
            ⟪φ a, FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (D := D) (μ := μ) f⟫_𝕜 *
              φ_fn a (x_sub s)‖ ^ 2 ≤
        4 * ((2 ^ K : ℝ) * ‖star (w (eJ s).val) ⬝ᵥ v_tail‖ ^ 2) +
          (4 * E_bound) * ((2 ^ K : ℝ) * ‖star (w (eJ s).val) ⬝ᵥ v_zero‖ ^ 2) := by
    intro s
    have hx_not_bad : x_sub s ∉ E_bad := (hy_reg (eJ s).val).1
    have h1 := mul_le_mul_of_nonneg_left (hf_pt (x_sub s) hx_not_bad) (hlam_nn s)
    have heq1 : lam_sub s * (2 * ‖∑ j : Fin d₂, coeff f j * (γ j • ψ_fn j (x_sub s))‖ ^ 2) =
        4 * ((2 ^ K : ℝ) * ‖star (w (eJ s).val) ⬝ᵥ v_tail‖ ^ 2) := by
      dsimp [lam_sub, x_sub, v_tail]
      rw [hw_tail (eJ s).val (coeff f)]
      ring
    have heq2 : lam_sub s * (2 * η (x_sub s)) =
        (4 * E_bound) * ((2 ^ K : ℝ) * ‖star (w (eJ s).val) ⬝ᵥ v_zero‖ ^ 2) := by
      dsimp [lam_sub, x_sub, v_zero]
      rw [hw_zero (eJ s).val]
      field_simp [hE_pos.ne']
      ring
    linarith
  have hsum_alias :
      ∑ s : Fin J.card, lam_sub s *
        ‖FunctionSpaceL2.coeCLM (𝕜 := 𝕜) (F := F) (D := D) (μ := μ) f (x_sub s) -
          ∑ a : Fin r₁,
            ⟪φ a, FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (D := D) (μ := μ) f⟫_𝕜 *
              φ_fn a (x_sub s)‖ ^ 2 ≤
        40 * C_decomp * B_err ^ 2 := by
    have hsum_le := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) ↦ hpt_sub s
    rw [Finset.sum_add_distrib] at hsum_le
    simp_rw [← Finset.mul_sum] at hsum_le
    rw [sum_finset_reindexed J eJ (fun i ↦ ‖star (w i) ⬝ᵥ v_tail‖ ^ 2),
      sum_finset_reindexed J eJ (fun i ↦ ‖star (w i) ⬝ᵥ v_zero‖ ^ 2)] at hsum_le
    have hhi_tail :
        (2 ^ K : ℝ) * ∑ i ∈ J, ‖star (w i) ⬝ᵥ v_tail‖ ^ 2 ≤ 5 * (C_decomp * B_err ^ 2) := by
      calc (2 ^ K : ℝ) * ∑ i ∈ J, ‖star (w i) ⬝ᵥ v_tail‖ ^ 2
          ≤ 5 * ∑ b : Fin (d₂ + 1), ‖v_tail b‖ ^ 2 := hJ_hi v_tail
        _ = 5 * ∑ j : Fin d₂, ‖coeff f j‖ ^ 2 := by rw [sum_norm_sq_cons_zero]
        _ ≤ 5 * (C_decomp * B_err ^ 2) := mul_le_mul_of_nonneg_left hf_coeff (by positivity)
    have hhi_zero : (2 ^ K : ℝ) * ∑ i ∈ J, ‖star (w i) ⬝ᵥ v_zero‖ ^ 2 ≤ 5 := by
      calc (2 ^ K : ℝ) * ∑ i ∈ J, ‖star (w i) ⬝ᵥ v_zero‖ ^ 2
          ≤ 5 * ∑ b : Fin (d₂ + 1), ‖v_zero b‖ ^ 2 := hJ_hi v_zero
        _ = 5 := by rw [sum_norm_sq_single_zero_one, mul_one]
    have hE_mul : (4 * E_bound) * ((2 ^ K : ℝ) * ∑ i ∈ J, ‖star (w i) ⬝ᵥ v_zero‖ ^ 2) ≤
        20 * C_decomp * B_err ^ 2 := by
      have hm1 := mul_le_mul_of_nonneg_left hhi_zero (by positivity : 0 ≤ 4 * E_bound)
      dsimp [E_bound] at hm1
      linarith
    linarith
  have hCr_sq : (C_r * B_err) ^ 2 = (1 + 80 * C_decomp) * B_err ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 1 + 80 * C_decomp)]
  have hinv2 : ((1 / 2 : ℝ)⁻¹ : ℝ) = 2 := by norm_num
  rw [hCr_sq, hinv2]
  linarith

private lemma linearSamplingWidth_le_const_mul_add_eps
    {𝕜 : Type*} {F : Type*} {D : Type*} [RCLike 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [MeasurableSpace D] [Nonempty D] (μ : Measure D) [FunctionSpaceL2 𝕜 F D μ]
    {C_decomp B_err : ℝ} (hC_pos : 0 < C_decomp) (hB_pos : 0 < B_err)
    {m r₁ d₂ : ℕ} (hm : 1 ≤ m) (hr₁_le : r₁ ≤ 2 * m)
    {φ : Fin r₁ → Lp 𝕜 2 μ} {φ_fn : Fin r₁ → D → 𝕜}
    (hφ_orth : Orthonormal 𝕜 φ) (hφ_meas : ∀ a : Fin r₁, Measurable (φ_fn a))
    (hφ_ae : ∀ a : Fin r₁, (φ a : D → 𝕜) =ᵐ[μ] φ_fn a)
    {ψ : Fin d₂ → Lp 𝕜 2 μ} {ψ_fn : Fin d₂ → D → 𝕜}
    (hψ_orth : Orthonormal 𝕜 ψ) (hψ_meas : ∀ j : Fin d₂, Measurable (ψ_fn j))
    (hψ_ae : ∀ j : Fin d₂, (ψ j : D → 𝕜) =ᵐ[μ] ψ_fn j)
    {γ : Fin d₂ → ℝ} (hγ0 : ∀ j : Fin d₂, 0 ≤ γ j) (hγ1 : ∀ j : Fin d₂, γ j ≤ 1)
    (hγ_sum : ∑ j : Fin d₂, γ j ^ 2 ≤ (2 * m : ℝ))
    {η : D → ℝ} (hη_meas : Measurable η) (hη_nn : ∀ x : D, 0 ≤ η x)
    (hη_int : Integrable η μ) (hη_le : ∫ x : D, η x ∂μ ≤ C_decomp * B_err ^ 2)
    {E_bad : Set D} (hE_meas : MeasurableSet E_bad) (hE_null : μ E_bad = 0)
    {coeff : F → Fin d₂ → 𝕜}
    (hf_props : ∀ f : F, ‖f‖ ≤ 1 →
      ‖FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (D := D) (μ := μ) f -
          ∑ a : Fin r₁,
            ⟪φ a, FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (D := D) (μ := μ) f⟫_𝕜 • φ a‖ ≤ B_err ∧
      (∑ j : Fin d₂, ‖coeff f j‖ ^ 2 ≤ C_decomp * B_err ^ 2) ∧
      (∀ x : D, x ∉ E_bad →
        ‖FunctionSpaceL2.coeCLM (𝕜 := 𝕜) (F := F) (D := D) (μ := μ) f x -
            ∑ a : Fin r₁,
              ⟪φ a, FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (D := D) (μ := μ) f⟫_𝕜 *
                φ_fn a x‖ ^ 2 ≤
          2 * ‖∑ j : Fin d₂, coeff f j * (γ j • ψ_fn j x)‖ ^ 2 + 2 * η x)) :
    linearSamplingWidth 𝕜 F D μ ((6 * Matrix.twoBlockSubsamplingConst) * m) ≤
      Real.sqrt (1 + 80 * C_decomp) * B_err := by
  set C_r : ℝ := Real.sqrt (1 + 80 * C_decomp)
  have h1_le_Cr : 1 ≤ C_r := by
    rw [Real.le_sqrt zero_le_one (by positivity)]
    linarith
  have hCr_pos : 0 < C_r := zero_lt_one.trans_le h1_le_Cr
  rcases Nat.eq_zero_or_pos r₁ with rfl | hr₁_pos
  · refine linearSamplingWidth_le_of_forall (fun _ ↦ Classical.arbitrary D) 0
      (mul_nonneg hCr_pos.le hB_pos.le) fun f hf ↦ ?_
    have hcoarse := (hf_props f hf).1
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Pi.zero_apply, smul_zero,
      Finset.sum_const_zero] at hcoarse ⊢
    exact hcoarse.trans (le_mul_of_one_le_left hB_pos.le h1_le_Cr)
  · let M_bud : ℕ := 2 * m
    let B : ℕ := 6 * m
    have hB_one : 1 ≤ B := by omega
    have hM_cast : (2 * m : ℝ) = (M_bud : ℝ) := by dsimp [M_bud]; push_cast; ring
    have hE_pos : 0 < C_decomp * B_err ^ 2 := by positivity
    obtain ⟨N₀, ρ, hDisc⟩ := exists_twoBlock_matrixChernoff_discretization
      (μ := μ) (M_bud := M_bud) hr₁_pos hr₁_le hφ_orth hφ_meas hφ_ae hψ_orth hψ_meas hψ_ae
      hγ0 hγ1 (hM_cast ▸ hγ_sum) hη_meas hη_nn hη_int hE_pos hη_le hE_meas hE_null
    let K : ℕ := N₀
    have hmul_pos : 0 < 128 * 320 ^ 2 * B := Nat.mul_pos (by positivity) hB_one
    have hN₀_le : N₀ ≤ 2 ^ K * (128 * 320 ^ 2 * B) :=
      Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right (2 ^ K) hmul_pos)
    have hN_pos : 0 < 2 ^ K * (128 * 320 ^ 2 * B) := Nat.mul_pos (Nat.two_pow_pos K) hmul_pos
    obtain ⟨y, u, w, hy_reg, hu_quad, hw_zero, hw_tail, hu_lo, hw_hi, hu_bud, hw_bud⟩ :=
      hDisc hN₀_le hN_pos
    have hbud_eq :
        (3 * M_bud : ℝ) / (2 ^ K * (128 * 320 ^ 2 * B) : ℕ) =
          (B : ℝ) / (2 ^ K * (128 * 320 ^ 2 * B) : ℕ) := by
      congr 1
      dsimp [B, M_bud]
      push_cast
      ring
    obtain ⟨J, hJ_card, hJ_lo, hJ_hi⟩ :=
      Matrix.exists_subset_two_block_quadForm_rclike hB_one u w hu_lo hw_hi
        (fun i ↦ (hu_bud i).trans_eq hbud_eq) (fun i ↦ (hw_bud i).trans_eq hbud_eq)
    have hk_le : J.card ≤ (6 * Matrix.twoBlockSubsamplingConst) * m := by
      calc J.card ≤ Matrix.twoBlockSubsamplingConst * B := hJ_card
        _ = (6 * Matrix.twoBlockSubsamplingConst) * m := by dsimp [B]; ring
    exact linearSamplingWidth_le_of_subsampled_quadForm μ hC_pos hB_pos hN_pos hφ_orth hf_props
      hy_reg hu_quad hw_zero hw_tail hk_le hJ_lo hJ_hi

private lemma summable_and_ofReal_tsum_of_ennreal_ne_top {g : ℕ → ℝ} (hg : ∀ k, 0 ≤ g k)
    {r : ℝ} (hr0 : 0 < r) (hne : (∑' k : ℕ, ENNReal.ofReal (g k) ^ r) ≠ ⊤) :
    Summable (fun k : ℕ ↦ g k ^ r) ∧
      (∑' k : ℕ, ENNReal.ofReal (g k) ^ r) = ENNReal.ofReal (∑' k : ℕ, g k ^ r) := by
  let g_nn : ℕ → ℝ≥0 := fun k ↦ ⟨g k ^ r, Real.rpow_nonneg (hg k) r⟩
  have hterm_eq : ∀ k : ℕ, ENNReal.ofReal (g k) ^ r = (g_nn k : ℝ≥0∞) := fun k ↦ by
    rw [ENNReal.ofReal_rpow_of_nonneg (hg k) hr0.le, ← ENNReal.ofReal_coe_nnreal]
    rfl
  have hsum_nn : Summable g_nn := by
    rw [← ENNReal.tsum_coe_ne_top_iff_summable]
    simpa only [hterm_eq] using hne
  have hsum_real : Summable (fun k : ℕ ↦ g k ^ r) := NNReal.summable_coe.mpr hsum_nn
  refine ⟨hsum_real, ?_⟩
  rw [ENNReal.ofReal_tsum_of_nonneg (fun k ↦ Real.rpow_nonneg (hg k) r) hsum_real]
  exact tsum_congr fun k ↦ ENNReal.ofReal_rpow_of_nonneg (hg k) hr0.le

private lemma tsum_shift_le_of_nonneg {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) (hsum : Summable f)
    (s : ℕ) : Summable (fun k : ℕ ↦ f (s + k)) ∧ (∑' k : ℕ, f (s + k)) ≤ ∑' k : ℕ, f k := by
  have h1 : (fun k : ℕ ↦ f (k + s)) = fun k : ℕ ↦ f (s + k) := by
    ext k
    rw [add_comm]
  have hsum_s : Summable (fun k : ℕ ↦ f (s + k)) := h1 ▸ (_root_.summable_nat_add_iff s).mpr hsum
  refine ⟨hsum_s, ?_⟩
  have hsplit := hsum.sum_add_tsum_nat_add s
  have hfin_nn : 0 ≤ ∑ i ∈ Finset.range s, f i := Finset.sum_nonneg fun i _ ↦ hf i
  have htsum_eq : (∑' k : ℕ, f (k + s)) = ∑' k : ℕ, f (s + k) := tsum_congr fun k ↦ by rw [add_comm]
  linarith

end DKUProofHelpers

/-- **Dolbeault–Krieg–Ullrich sharp $L_2$ sampling bound** (M. Dolbeault, D. Krieg, and M. Ullrich,
*Appl. Comput. Harmon. Anal.* **63** (2023), 113–134; derived from
`Matrix.srivastava_spectral_partition`, A. W. Marcus, D. A. Spielman, and N. Srivastava, *Ann. of
Math.* (2) **182** (2015), 327–350): for every `0 < r < 2`, there exists an integer `b ≥ 1` such
that for every separable `𝕜`-Banach space `F` (`RCLike 𝕜`) of functions on a nonempty measurable
space `(D, μ)` satisfying `FunctionSpaceL2 𝕜 F D μ` and every integer `n ≥ 2`, the `(b * n)`-point
linear sampling width in `Lp 𝕜 2 μ` is bounded in `ℝ≥0∞` by the normalized $\ell_r$ tail of the
linear widths. -/
theorem dolbeault_krieg_ullrich_samplingWidth_le.{u, v, w}
    {r : ℝ} (hr0 : 0 < r) (hr2 : r < 2) :
    ∃ b : ℕ, 1 ≤ b ∧
      ∀ (𝕜 : Type u) (F : Type v) (D : Type w) [RCLike 𝕜]
        [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] [SeparableSpace F]
        [MeasurableSpace D] [Nonempty D] (μ : Measure D) [FunctionSpaceL2 𝕜 F D μ]
        (n : ℕ), 2 ≤ n →
        ENNReal.ofReal (linearSamplingWidth 𝕜 F D μ (b * n)) ≤
          ((n : ℝ≥0∞)⁻¹ *
            ∑' k : ℕ, ENNReal.ofReal (linearWidth 𝕜 F D μ (n + k)) ^ r) ^ (1 / r) := by
  obtain ⟨C_decomp, hC_pos, hDecomp⟩ := exists_dyadic_truncated_decomposition.{u, v, w} hr0 hr2
  set C_r : ℝ := Real.sqrt (1 + 80 * C_decomp)
  have hCr_pos : 0 < C_r := Real.sqrt_pos.mpr (by positivity)
  let b₀ : ℕ := 6 * Matrix.twoBlockSubsamplingConst
  have hb₀_pos : 0 < b₀ := Nat.mul_pos (by decide) Matrix.twoBlockSubsamplingConst_pos
  let q : ℕ := max 1 ⌈C_r ^ r⌉₊
  have hq_one : 1 ≤ q := le_max_left 1 _
  have hq_pos_r : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_one
  have hCr_le_q : C_r ≤ (q : ℝ) ^ (1 / r) := by
    have hceil : C_r ^ r ≤ (q : ℝ) :=
      (Nat.le_ceil (C_r ^ r)).trans (by exact_mod_cast le_max_right 1 ⌈C_r ^ r⌉₊)
    calc C_r = (C_r ^ r) ^ (1 / r) := by
          rw [← Real.rpow_mul hCr_pos.le, mul_one_div_cancel hr0.ne', Real.rpow_one]
      _ ≤ (q : ℝ) ^ (1 / r) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hCr_pos.le r) hceil (one_div_nonneg.mpr hr0.le)
  refine ⟨b₀ * q, Nat.mul_pos hb₀_pos hq_one,
    fun 𝕜 F D _ _ _ _ _ _ _ μ _ n hn ↦ ?_⟩
  set T_enn : ℝ≥0∞ := ∑' k : ℕ, ENNReal.ofReal (linearWidth 𝕜 F D μ (n + k)) ^ r
  rcases eq_or_ne T_enn ⊤ with htop | hfin
  · have hn_inv_ne : ((n : ℝ≥0∞)⁻¹) ≠ 0 := ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top n)
    rw [htop, ENNReal.mul_top hn_inv_ne, ENNReal.top_rpow_of_pos (one_div_pos.mpr hr0)]
    exact le_top
  · obtain ⟨hsum_n, hT_eq⟩ := summable_and_ofReal_tsum_of_ennreal_ne_top
      (fun k ↦ linearWidth_nonneg (𝕜 := 𝕜) (F := F) (D := D) (μ := μ) (n + k)) hr0 hfin
    let m : ℕ := q * n
    have hm_one : 1 ≤ m := by
      have hn1 : 1 ≤ n := by omega
      exact Nat.mul_pos hq_one hn1
    have hbn_eq : (b₀ * q) * n = b₀ * m := by dsimp [m]; ring
    let s : ℕ := (q - 1) * n
    have hshift_idx : ∀ k : ℕ, m + k = n + (s + k) := fun k ↦ by
      have hqn : q * n = n + (q - 1) * n := by
        rcases q with _ | q'
        · omega
        · simp [Nat.succ_mul, Nat.add_comm]
      dsimp [m, s]
      omega
    obtain ⟨hsum_s, htsum_le⟩ := tsum_shift_le_of_nonneg
      (f := fun j : ℕ ↦ linearWidth 𝕜 F D μ (n + j) ^ r)
      (fun j ↦ Real.rpow_nonneg (linearWidth_nonneg _) r) hsum_n s
    have hfn_eq : (fun k : ℕ ↦ linearWidth 𝕜 F D μ (m + k) ^ r) =
        fun k : ℕ ↦ linearWidth 𝕜 F D μ (n + (s + k)) ^ r := by
      ext k; rw [hshift_idx k]
    have hsum_m : Summable (fun k : ℕ ↦ linearWidth 𝕜 F D μ (m + k) ^ r) := hfn_eq ▸ hsum_s
    have htsum_m_le :
        (∑' k : ℕ, linearWidth 𝕜 F D μ (m + k) ^ r) ≤
          ∑' k : ℕ, linearWidth 𝕜 F D μ (n + k) ^ r := by
      simpa only [hfn_eq] using htsum_le
    set S_m : ℝ := ((m : ℝ)⁻¹ * ∑' k : ℕ, linearWidth 𝕜 F D μ (m + k) ^ r) ^ (1 / r)
    have hSm_nn : 0 ≤ S_m := Real.rpow_nonneg
      (mul_nonneg (by positivity)
        (tsum_nonneg fun k ↦ Real.rpow_nonneg (linearWidth_nonneg _) r)) _
    have hfixed_m : linearSamplingWidth 𝕜 F D μ (b₀ * m) ≤ C_r * S_m := by
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      let ε : ℝ := δ / C_r
      have hε : 0 < ε := div_pos hδ hCr_pos
      have hB_pos : 0 < S_m + ε := add_pos_of_nonneg_of_pos hSm_nn hε
      obtain ⟨r₁, d₂, φ, φ_fn, ψ, ψ_fn, γ, η, E_bad, coeff, hr₁_le, hφ_orth, hφ_meas, hφ_ae,
        hψ_orth, hψ_meas, hψ_ae, hγ0, hγ1, hγ_sum, hη_meas, hη_nn, hη_int, hη_le, hE_meas,
        hE_null, hf_props⟩ := hDecomp 𝕜 F D μ hm_one hsum_m hε
      have hle := linearSamplingWidth_le_const_mul_add_eps μ hC_pos hB_pos hm_one hr₁_le
        hφ_orth hφ_meas hφ_ae hψ_orth hψ_meas hψ_ae hγ0 hγ1 hγ_sum hη_meas hη_nn hη_int hη_le
        hE_meas hE_null hf_props
      have hrhs : C_r * (S_m + ε) = C_r * S_m + δ := by
        dsimp [ε]
        rw [mul_add, mul_div_cancel₀ δ hCr_pos.ne']
      exact hle.trans_eq hrhs
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have htsum_n_nn : 0 ≤ ∑' k : ℕ, linearWidth 𝕜 F D μ (n + k) ^ r :=
      tsum_nonneg fun k ↦ Real.rpow_nonneg (linearWidth_nonneg _) r
    have hprod_n_nn : 0 ≤ (n : ℝ)⁻¹ * ∑' k : ℕ, linearWidth 𝕜 F D μ (n + k) ^ r :=
      mul_nonneg (inv_nonneg.mpr hn_pos.le) htsum_n_nn
    have hm_cast : (m : ℝ) = (q : ℝ) * (n : ℝ) := by dsimp [m]; push_cast; ring
    have hSm_le : S_m ≤ ((q : ℝ) ^ (1 / r))⁻¹ *
        ((n : ℝ)⁻¹ * ∑' k : ℕ, linearWidth 𝕜 F D μ (n + k) ^ r) ^ (1 / r) := by
      have hbase_le :
          (m : ℝ)⁻¹ * ∑' k : ℕ, linearWidth 𝕜 F D μ (m + k) ^ r ≤
            (q : ℝ)⁻¹ * ((n : ℝ)⁻¹ * ∑' k : ℕ, linearWidth 𝕜 F D μ (n + k) ^ r) := by
        rw [hm_cast, mul_inv, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left htsum_m_le (inv_nonneg.mpr hn_pos.le))
          (inv_nonneg.mpr hq_pos_r.le)
      calc S_m ≤ ((q : ℝ)⁻¹ * ((n : ℝ)⁻¹ * ∑' k : ℕ, linearWidth 𝕜 F D μ (n + k) ^ r)) ^
              (1 / r) :=
            Real.rpow_le_rpow
              (mul_nonneg (by positivity)
                (tsum_nonneg fun k ↦ Real.rpow_nonneg (linearWidth_nonneg _) r))
              hbase_le (one_div_nonneg.mpr hr0.le)
        _ = ((q : ℝ) ^ (1 / r))⁻¹ *
              ((n : ℝ)⁻¹ * ∑' k : ℕ, linearWidth 𝕜 F D μ (n + k) ^ r) ^ (1 / r) := by
            rw [Real.mul_rpow (inv_nonneg.mpr hq_pos_r.le) hprod_n_nn,
              Real.inv_rpow hq_pos_r.le]
    have hreal_bound : linearSamplingWidth 𝕜 F D μ ((b₀ * q) * n) ≤
        ((n : ℝ)⁻¹ * ∑' k : ℕ, linearWidth 𝕜 F D μ (n + k) ^ r) ^ (1 / r) := by
      have hq_rpow_pos : 0 < (q : ℝ) ^ (1 / r) := Real.rpow_pos_of_pos hq_pos_r _
      have hcoef_le_one : C_r * ((q : ℝ) ^ (1 / r))⁻¹ ≤ 1 :=
        (mul_inv_le_iff₀ hq_rpow_pos).mpr (by simpa using hCr_le_q)
      rw [hbn_eq]
      calc linearSamplingWidth 𝕜 F D μ (b₀ * m)
          ≤ C_r * S_m := hfixed_m
        _ ≤ C_r * (((q : ℝ) ^ (1 / r))⁻¹ *
              ((n : ℝ)⁻¹ * ∑' k : ℕ, linearWidth 𝕜 F D μ (n + k) ^ r) ^ (1 / r)) :=
            mul_le_mul_of_nonneg_left hSm_le hCr_pos.le
        _ = (C_r * ((q : ℝ) ^ (1 / r))⁻¹) *
              ((n : ℝ)⁻¹ * ∑' k : ℕ, linearWidth 𝕜 F D μ (n + k) ^ r) ^ (1 / r) := by ring
        _ ≤ 1 * ((n : ℝ)⁻¹ * ∑' k : ℕ, linearWidth 𝕜 F D μ (n + k) ^ r) ^ (1 / r) :=
            mul_le_mul_of_nonneg_right hcoef_le_one (Real.rpow_nonneg hprod_n_nn _)
        _ = ((n : ℝ)⁻¹ * ∑' k : ℕ, linearWidth 𝕜 F D μ (n + k) ^ r) ^ (1 / r) := one_mul _
    have hinv_eq : ((n : ℝ≥0∞)⁻¹) = ENNReal.ofReal ((n : ℝ)⁻¹) := by
      rw [ENNReal.ofReal_inv_of_pos hn_pos, ENNReal.ofReal_natCast]
    have hrhs_eq :
        ((n : ℝ≥0∞)⁻¹ * T_enn) ^ (1 / r) =
          ENNReal.ofReal (((n : ℝ)⁻¹ * ∑' k : ℕ, linearWidth 𝕜 F D μ (n + k) ^ r) ^ (1 / r)) := by
      dsimp only [T_enn]
      rw [hT_eq, hinv_eq, ← ENNReal.ofReal_mul (inv_nonneg.mpr hn_pos.le),
        ENNReal.ofReal_rpow_of_nonneg hprod_n_nn (one_div_nonneg.mpr hr0.le)]
    rw [hrhs_eq]
    exact ENNReal.ofReal_le_ofReal hreal_bound

/-! ### 2. Real-Valued Summable Corollaries -/

/-- Real-valued Dolbeault–Krieg–Ullrich bound under $\ell_r$-summability of the linear widths
(`0 < r < 2`): there exists `b ≥ 1` such that for every separable Banach function space `F` in
`FunctionSpaceL2 𝕜 F D μ` on a nonempty domain `D` and every `n ≥ 2`, summability of
`k ↦ linearWidth 𝕜 F D μ k ^ r` bounds `linearSamplingWidth 𝕜 F D μ (b * n)` by
`((n : ℝ)⁻¹ * ∑' k, linearWidth 𝕜 F D μ (n + k) ^ r) ^ (1 / r)`. -/
theorem exists_nat_linearSamplingWidth_le_of_summable.{u, v, w}
    {r : ℝ} (hr0 : 0 < r) (hr2 : r < 2) :
    ∃ b : ℕ, 1 ≤ b ∧
      ∀ (𝕜 : Type u) (F : Type v) (D : Type w) [RCLike 𝕜]
        [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] [SeparableSpace F]
        [MeasurableSpace D] [Nonempty D] (μ : Measure D) [FunctionSpaceL2 𝕜 F D μ]
        (n : ℕ), 2 ≤ n →
        Summable (fun k : ℕ ↦ linearWidth 𝕜 F D μ k ^ r) →
        linearSamplingWidth 𝕜 F D μ (b * n) ≤
          ((n : ℝ)⁻¹ * ∑' k : ℕ, linearWidth 𝕜 F D μ (n + k) ^ r) ^ (1 / r) := by
  obtain ⟨b, hb1, hDKU⟩ := dolbeault_krieg_ullrich_samplingWidth_le.{u, v, w} hr0 hr2
  refine ⟨b, hb1, fun 𝕜 F D _ _ _ _ _ _ _ μ _ n hn hsum ↦ ?_⟩
  have hshift : Summable (fun k : ℕ ↦ linearWidth 𝕜 F D μ (n + k) ^ r) := by
    have h1 : (fun k : ℕ ↦ linearWidth 𝕜 F D μ (k + n) ^ r) =
        fun k : ℕ ↦ linearWidth 𝕜 F D μ (n + k) ^ r := by ext k; rw [add_comm]
    exact h1 ▸ (_root_.summable_nat_add_iff n).mpr hsum
  have hterm_nn : ∀ k : ℕ, 0 ≤ linearWidth 𝕜 F D μ (n + k) ^ r := fun k ↦
    Real.rpow_nonneg (linearWidth_nonneg (n + k)) r
  have htsum_eq :
      (∑' k : ℕ, ENNReal.ofReal (linearWidth 𝕜 F D μ (n + k)) ^ r) =
        ENNReal.ofReal (∑' k : ℕ, linearWidth 𝕜 F D μ (n + k) ^ r) := by
    rw [ENNReal.ofReal_tsum_of_nonneg hterm_nn hshift]
    congr 1 with k
    exact ENNReal.ofReal_rpow_of_nonneg
      (linearWidth_nonneg (𝕜 := 𝕜) (F := F) (D := D) (μ := μ) (n + k)) hr0.le
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le (by decide : 0 < 2) hn
  have hinv_eq : ((n : ℝ≥0∞)⁻¹) = ENNReal.ofReal ((n : ℝ)⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos hn_pos, ENNReal.ofReal_natCast]
  have hprod_nn : 0 ≤ (n : ℝ)⁻¹ * ∑' k : ℕ, linearWidth 𝕜 F D μ (n + k) ^ r :=
    mul_nonneg (inv_nonneg.mpr hn_pos.le) (tsum_nonneg hterm_nn)
  have hrhs_eq :
      ((n : ℝ≥0∞)⁻¹ * ∑' k : ℕ, ENNReal.ofReal (linearWidth 𝕜 F D μ (n + k)) ^ r) ^ (1 / r) =
        ENNReal.ofReal (((n : ℝ)⁻¹ * ∑' k : ℕ, linearWidth 𝕜 F D μ (n + k) ^ r) ^ (1 / r)) := by
    rw [htsum_eq, hinv_eq, ← ENNReal.ofReal_mul (inv_nonneg.mpr hn_pos.le),
      ENNReal.ofReal_rpow_of_nonneg hprod_nn (one_div_nonneg.mpr hr0.le)]
  have hle := hDKU 𝕜 F D μ n hn
  rw [hrhs_eq] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hprod_nn (1 / r))).mp hle

/-- Specialization of the Dolbeault–Krieg–Ullrich bound to `r = 1`: there exists `b ≥ 1` such that
whenever `linearWidth 𝕜 F D μ` is summable and `n ≥ 2`,
`linearSamplingWidth 𝕜 F D μ (b * n) ≤ (n : ℝ)⁻¹ * ∑' k, linearWidth 𝕜 F D μ (n + k)`. -/
theorem exists_nat_linearSamplingWidth_le_tsum_div.{u, v, w} :
    ∃ b : ℕ, 1 ≤ b ∧
      ∀ (𝕜 : Type u) (F : Type v) (D : Type w) [RCLike 𝕜]
        [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] [SeparableSpace F]
        [MeasurableSpace D] [Nonempty D] (μ : Measure D) [FunctionSpaceL2 𝕜 F D μ]
        (n : ℕ), 2 ≤ n →
        Summable (linearWidth 𝕜 F D μ) →
        linearSamplingWidth 𝕜 F D μ (b * n) ≤
          (n : ℝ)⁻¹ * ∑' k : ℕ, linearWidth 𝕜 F D μ (n + k) := by
  obtain ⟨b, hb1, h⟩ :=
    exists_nat_linearSamplingWidth_le_of_summable.{u, v, w} (r := 1) zero_lt_one one_lt_two
  refine ⟨b, hb1, fun 𝕜 F D _ _ _ _ _ _ _ μ _ n hn hsum ↦ ?_⟩
  simpa using h 𝕜 F D μ n hn (by simpa using hsum)

/-- Nonlinear sampling width corollary of Dolbeault–Krieg–Ullrich (`0 < r < 2`): under summability
of `k ↦ linearWidth 𝕜 F D μ k ^ r`, `samplingWidth 𝕜 F D μ (b * n)` satisfies the same normalized
$\ell_r$-tail bound. -/
theorem exists_nat_samplingWidth_le_of_summable.{u, v, w}
    {r : ℝ} (hr0 : 0 < r) (hr2 : r < 2) :
    ∃ b : ℕ, 1 ≤ b ∧
      ∀ (𝕜 : Type u) (F : Type v) (D : Type w) [RCLike 𝕜]
        [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] [SeparableSpace F]
        [MeasurableSpace D] [Nonempty D] (μ : Measure D) [FunctionSpaceL2 𝕜 F D μ]
        (n : ℕ), 2 ≤ n →
        Summable (fun k : ℕ ↦ linearWidth 𝕜 F D μ k ^ r) →
        samplingWidth 𝕜 F D μ (b * n) ≤
          ((n : ℝ)⁻¹ * ∑' k : ℕ, linearWidth 𝕜 F D μ (n + k) ^ r) ^ (1 / r) := by
  obtain ⟨b, hb1, h⟩ := exists_nat_linearSamplingWidth_le_of_summable.{u, v, w} hr0 hr2
  exact ⟨b, hb1, fun 𝕜 F D _ _ _ _ _ _ _ μ _ n hn hsum ↦
    (samplingWidth_le_linearSamplingWidth (b * n)).trans (h 𝕜 F D μ n hn hsum)⟩

/-- Nonlinear sampling width specialization at `r = 1`. -/
theorem exists_nat_samplingWidth_le_tsum_div.{u, v, w} :
    ∃ b : ℕ, 1 ≤ b ∧
      ∀ (𝕜 : Type u) (F : Type v) (D : Type w) [RCLike 𝕜]
        [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] [SeparableSpace F]
        [MeasurableSpace D] [Nonempty D] (μ : Measure D) [FunctionSpaceL2 𝕜 F D μ]
        (n : ℕ), 2 ≤ n →
        Summable (linearWidth 𝕜 F D μ) →
        samplingWidth 𝕜 F D μ (b * n) ≤
          (n : ℝ)⁻¹ * ∑' k : ℕ, linearWidth 𝕜 F D μ (n + k) := by
  obtain ⟨b, hb1, h⟩ := exists_nat_linearSamplingWidth_le_tsum_div.{u, v, w}
  exact ⟨b, hb1, fun 𝕜 F D _ _ _ _ _ _ _ μ _ n hn hsum ↦
    (samplingWidth_le_linearSamplingWidth (b * n)).trans (h 𝕜 F D μ n hn hsum)⟩

/-! ### 3. Unconditional Base Cases and Sharpness Witnesses under standard Lean axioms -/

private lemma summable_linearWidth_euclideanSpace_rpow (d n : ℕ) {r : ℝ} (hr0 : 0 < r) :
    Summable (fun k : ℕ ↦
      linearWidth ℝ (EuclideanSpace ℝ (Fin d)) (Fin d) Measure.count (n + k) ^ r) := by
  refine summable_of_ne_finset_zero (s := Finset.range d) fun k hk ↦ ?_
  have hkd : d ≤ k := not_lt.mp (Finset.mem_range.not.mp hk)
  have hge : ¬ n + k < d := not_lt.mpr (hkd.trans (Nat.le_add_left k n))
  simp [linearWidth_euclideanSpace, hge, Real.zero_rpow hr0.ne']

/-- **Unconditional Euclidean validity** (proved under standard Lean axioms): for all `d : ℕ`,
`b ≥ 2`, `n ≥ 2`, and `r > 0`, the Dolbeault–Krieg–Ullrich inequality holds unconditionally on
`EuclideanSpace ℝ (Fin d)` over `(Fin d, Measure.count)`. -/
theorem linearSamplingWidth_euclideanSpace_le_dku {d b n : ℕ} {r : ℝ}
    (hb : 2 ≤ b) (hn : 2 ≤ n) (hr0 : 0 < r) :
    linearSamplingWidth ℝ (EuclideanSpace ℝ (Fin d)) (Fin d) Measure.count (b * n) ≤
      ((n : ℝ)⁻¹ *
        ∑' k : ℕ,
          linearWidth ℝ (EuclideanSpace ℝ (Fin d)) (Fin d) Measure.count (n + k) ^ r) ^
        (1 / r) := by
  rw [linearSamplingWidth_euclideanSpace]
  have hnn : 0 ≤ (n : ℝ)⁻¹ * ∑' k : ℕ,
      linearWidth ℝ (EuclideanSpace ℝ (Fin d)) (Fin d) Measure.count (n + k) ^ r :=
    mul_nonneg (by positivity)
      (tsum_nonneg fun k ↦ Real.rpow_nonneg (linearWidth_nonneg (n + k)) r)
  split_ifs with hbn
  · have hsum_ge : (n : ℝ) ≤ ∑' k : ℕ,
        linearWidth ℝ (EuclideanSpace ℝ (Fin d)) (Fin d) Measure.count (n + k) ^ r := by
      have hsub := Summable.sum_le_tsum (Finset.range n)
        (fun k _ ↦ Real.rpow_nonneg (linearWidth_nonneg (n + k)) r)
        (summable_linearWidth_euclideanSpace_rpow d n hr0)
      have heval : (∑ k ∈ Finset.range n,
          linearWidth ℝ (EuclideanSpace ℝ (Fin d)) (Fin d) Measure.count (n + k) ^ r) = n := by
        have h1 : ∀ k ∈ Finset.range n,
            linearWidth ℝ (EuclideanSpace ℝ (Fin d)) (Fin d) Measure.count (n + k) ^ r = 1 := by
          intro k hk
          have hlt : n + k < d := by
            have hk_lt : k < n := Finset.mem_range.mp hk
            have h2n : 2 * n ≤ b * n := Nat.mul_le_mul_right n hb
            omega
          simp [linearWidth_euclideanSpace, hlt]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      exact heval ▸ hsub
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      exact_mod_cast Nat.lt_of_lt_of_le (by decide : 0 < 2) hn
    have hone_le : 1 ≤ (n : ℝ)⁻¹ * ∑' k : ℕ,
        linearWidth ℝ (EuclideanSpace ℝ (Fin d)) (Fin d) Measure.count (n + k) ^ r := by
      calc (1 : ℝ) = (n : ℝ)⁻¹ * (n : ℝ) := (inv_mul_cancel₀ hn_pos.ne').symm
        _ ≤ (n : ℝ)⁻¹ * ∑' k : ℕ,
            linearWidth ℝ (EuclideanSpace ℝ (Fin d)) (Fin d) Measure.count (n + k) ^ r :=
          mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr hn_pos.le)
    calc (1 : ℝ) = (1 : ℝ) ^ (1 / r) := (Real.one_rpow (1 / r)).symm
      _ ≤ ((n : ℝ)⁻¹ * ∑' k : ℕ,
          linearWidth ℝ (EuclideanSpace ℝ (Fin d)) (Fin d) Measure.count (n + k) ^ r) ^
            (1 / r) := Real.rpow_le_rpow zero_le_one hone_le (one_div_nonneg.mpr hr0.le)
  · exact Real.rpow_nonneg hnn (1 / r)

/-- **Strict necessity of oversampling (`2 ≤ b`)** (proved under standard Lean axioms): for every
`r > 0` and `b ≤ 1`, on `EuclideanSpace ℝ (Fin 3)` over `(Fin 3, Measure.count)` at `n = 2`, the
Dolbeault–Krieg–Ullrich right-hand side equals `(1 / 2) ^ (1 / r) < 1`, strictly smaller than
`linearSamplingWidth ... (b * 2) = 1`. -/
theorem not_linearSamplingWidth_le_dku_of_le_one {r : ℝ} (hr0 : 0 < r) {b : ℕ} (hb : b ≤ 1) :
    ((2 : ℝ)⁻¹ *
      ∑' k : ℕ,
        linearWidth ℝ (EuclideanSpace ℝ (Fin 3)) (Fin 3) Measure.count (2 + k) ^ r) ^ (1 / r) <
      linearSamplingWidth ℝ (EuclideanSpace ℝ (Fin 3)) (Fin 3) Measure.count (b * 2) := by
  have hb2 : b * 2 < 3 := by omega
  simp only [linearSamplingWidth_euclideanSpace, hb2, ↓reduceIte]
  have htsum : (∑' k : ℕ,
      linearWidth ℝ (EuclideanSpace ℝ (Fin 3)) (Fin 3) Measure.count (2 + k) ^ r) = 1 := by
    rw [tsum_eq_single 0]
    · simp [linearWidth_euclideanSpace]
    · intro k hk0
      have hge : ¬ 2 + k < 3 := by omega
      simp [linearWidth_euclideanSpace, hge, Real.zero_rpow hr0.ne']
  rw [htsum, mul_one]
  exact Real.rpow_lt_one (by positivity) (by norm_num) (one_div_pos.mpr hr0)

/-- Any integer `b` satisfying the Dolbeault–Krieg–Ullrich bound on `EuclideanSpace ℝ (Fin 3)` at
`n = 2` for some `r > 0` must satisfy `2 ≤ b` (proved under standard Lean axioms). -/
theorem two_le_of_linearSamplingWidth_euclideanSpace_three_le_dku {r : ℝ} (hr0 : 0 < r) {b : ℕ}
    (h : linearSamplingWidth ℝ (EuclideanSpace ℝ (Fin 3)) (Fin 3) Measure.count (b * 2) ≤
      ((2 : ℝ)⁻¹ *
        ∑' k : ℕ,
          linearWidth ℝ (EuclideanSpace ℝ (Fin 3)) (Fin 3) Measure.count (2 + k) ^ r) ^ (1 / r)) :
    2 ≤ b := by
  by_contra! hlt
  exact (not_linearSamplingWidth_le_dku_of_le_one hr0 (Nat.lt_succ_iff.mp hlt)).not_ge h

/-- **Divergence witness on $\ell_2(\mathbb{N})$** (proved under standard Lean axioms): on
`lp (fun _ : ℕ ↦ ℝ) 2` over `(ℕ, Measure.count)`, every linear sampling width equals `1`, while
`k ↦ linearWidth ... k ^ r` fails to be summable for every `r : ℝ`. -/
theorem not_summable_linearWidth_rpow_lpTwoNat (r : ℝ) :
    (∀ m : ℕ, linearSamplingWidth ℝ (lp (fun _ ↦ ℝ : ℕ → Type) 2) ℕ Measure.count m = 1) ∧
      ¬ Summable (fun k : ℕ ↦
        linearWidth ℝ (lp (fun _ ↦ ℝ : ℕ → Type) 2) ℕ Measure.count k ^ r) := by
  refine ⟨linearSamplingWidth_lpTwoNat ℝ, ?_⟩
  simp only [linearWidth_lpTwoNat, Real.one_rpow]
  exact fun h ↦ zero_ne_one (tendsto_nhds_unique h.tendsto_atTop_zero tendsto_const_nhds)

end MeasureTheory
