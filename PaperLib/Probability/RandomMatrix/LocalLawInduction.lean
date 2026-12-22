/-
Copyright (c) 2026 PaperLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.BGG.LocalLawStep

/-!
# Optimal Local Semicircle Law via `K`-Step Fluctuation-Averaging Bootstrap

Under standard Lean axioms, this module executes the finite-step backward-exponent bootstrap
combining the uniform weak local semicircle law (`LocalLawBootstrap`), the high-order
fluctuation-averaging tail (`FluctuationMoment`), and the deterministic one-step improvement
(`LocalLawStep`) to establish the optimal entrywise and averaged local semicircle law
(`optimal_local_semicircle_law_pi` and `optimal_local_semicircle_law`) on
`[-5, 5] × [N^{-1 + ε}, η_max]` with failure probability at most `N^{-D}`.

## Main declarations

* `hasSubgaussianMGF_of_le`, `exists_nat_le_rpow`, `exists_nat_exp_neg_rpow_le`:
  sub-Gaussian variance-proxy monotonicity and polynomial/exponential asymptotic thresholds.
* `fluctBadConst`, `fluctMomentBadBound_le`: polynomial moment-tail control on spectral regions
  with `1 + ‖z‖ ≤ Z_max` and `N⁻¹ ≤ z.im`.
* `optBootstrapExp`, `optBootstrapEnv`, `optBootstrapEnv_props`: bootstrap exponent sequence
  `1 - (3 / 4) * 2^{-k}` and parameterized averaged error envelope `(N^θ / (N η))^{α_k}`.
* `fluctuation_grid_step`, `optimal_bootstrap_step`, `optimal_bootstrap_induction`:
  grid-generic and lattice-specialized fluctuation-averaging steps and backward bootstrap induction.
* `optimal_local_semicircle_law_pi`, `optimal_local_semicircle_law`: uniform optimal averaged
  local law, entrywise diagonal/off-diagonal bounds, sharp quadratic residual bound, and vertical
  branch selection both on product coordinate spaces and over general real symmetric asymptotic
  Wigner ensembles (`IsAsymptoticWignerMatrix`, `IsRealSymmetricEnsemble`).
-/

open scoped Matrix BigOperators NNReal
open Matrix MeasureTheory ProbabilityTheory Set Complex

namespace PaperLib.Probability

public section

/-! ### 1. Asymptotic helpers, sub-Gaussian monotonicity, and bootstrap envelopes -/

section BootstrapHelpers

/-- Monotonicity of `HasSubgaussianMGF` in the variance proxy parameter. -/
theorem hasSubgaussianMGF_of_le {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} {μ : Measure Ω}
    {K K' : ℝ≥0} (h : HasSubgaussianMGF X K μ) (hle : K ≤ K') :
    HasSubgaussianMGF X K' μ where
  integrable_exp_mul := h.integrable_exp_mul
  mgf_le t := (h.mgf_le t).trans <| Real.exp_le_exp.mpr <|
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr hle) (sq_nonneg t)) zero_le_two

/-- For any `σ > 0` and `C : ℝ`, eventually `C ≤ (N : ℝ) ^ σ`. -/
theorem exists_nat_le_rpow {σ : ℝ} (hσ : 0 < σ) (C : ℝ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → C ≤ (N : ℝ) ^ σ := by
  let M : ℝ := max C 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  refine ⟨⌈M ^ (1 / σ)⌉₊ + 1, fun N hN ↦ ?_⟩
  have h1 : M ^ (1 / σ) ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈M ^ (1 / σ)⌉₊ ≤ N))
  have h2 : (M ^ (1 / σ)) ^ σ ≤ (N : ℝ) ^ σ :=
    Real.rpow_le_rpow (Real.rpow_nonneg hM_pos.le _) h1 hσ.le
  rw [← Real.rpow_mul hM_pos.le, one_div_mul_cancel hσ.ne', Real.rpow_one] at h2
  exact (le_max_left C 1).trans h2

/-- For any `σ > 0`, `c > 0`, `C ≥ 0`, and `M : ℝ`, eventually
`C * N ^ M * exp(-(N ^ σ / c)) ≤ 1`. -/
theorem exists_nat_exp_neg_rpow_le {σ c C : ℝ} (hσ : 0 < σ) (hc : 0 < c)
    (hC : 0 ≤ C) (M : ℝ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      C * (N : ℝ) ^ M * Real.exp (-((N : ℝ) ^ σ / c)) ≤ 1 := by
  let k : ℕ := ⌈(max M 0 + 1) / σ⌉₊ + 1
  have hk_gt : max M 0 + 1 ≤ (k : ℝ) * σ := (div_le_iff₀ hσ).mp
    ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _))
  let B : ℝ := C * (k.factorial : ℝ) * c ^ k
  have hB_nn : 0 ≤ B := by positivity
  refine ⟨max 1 (⌈B⌉₊ + 1), fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hN_geB : B ≤ (N : ℝ) :=
    (Nat.le_ceil B).trans (by exact_mod_cast (by omega : ⌈B⌉₊ ≤ N))
  set x : ℝ := (N : ℝ) ^ σ / c
  have hx_pos : 0 < x := div_pos (Real.rpow_pos_of_pos hN_pos σ) hc
  have hexp_le : Real.exp (-x) ≤ (k.factorial : ℝ) / x ^ k := by
    have hpow := Real.pow_div_factorial_le_exp x hx_pos.le k
    rw [Real.exp_neg, le_div_iff₀ (pow_pos hx_pos k), inv_mul_eq_div, div_le_iff₀ (Real.exp_pos x)]
    have hfac_pos : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hmul := mul_le_mul_of_nonneg_right hpow hfac_pos.le
    rw [div_mul_cancel₀ _ hfac_pos.ne'] at hmul; linarith
  have hx_pow : x ^ k = (N : ℝ) ^ ((k : ℝ) * σ) / c ^ k := by
    dsimp only [x]
    rw [div_pow, ← Real.rpow_natCast ((N : ℝ) ^ σ) k, ← Real.rpow_mul hN_pos.le, mul_comm]
  have hN_exp : (N : ℝ) ^ M / (N : ℝ) ^ ((k : ℝ) * σ) ≤ (N : ℝ)⁻¹ := by
    rw [← Real.rpow_sub hN_pos, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith [le_max_left M 0, hk_gt])
  calc C * (N : ℝ) ^ M * Real.exp (-x)
      ≤ C * (N : ℝ) ^ M * ((k.factorial : ℝ) / x ^ k) :=
        mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ = B * ((N : ℝ) ^ M / (N : ℝ) ^ ((k : ℝ) * σ)) := by
        rw [hx_pow]; dsimp only [B]
        field_simp [(pow_pos hc k).ne', (Real.rpow_pos_of_pos hN_pos ((k : ℝ) * σ)).ne']
    _ ≤ B * (N : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hN_exp hB_nn
    _ ≤ (N : ℝ) * (N : ℝ)⁻¹ := mul_le_mul_of_nonneg_right hN_geB (inv_nonneg.mpr hN_pos.le)
    _ = 1 := mul_inv_cancel₀ hN_pos.ne'

/-- Dimension-independent constant controlling `fluctMomentBadBound N p K z / N^{24p + 4}` on
any spectral region with `1 + ‖z‖ ≤ Z_max` and `N⁻¹ ≤ z.im` when `K ≤ 1`. -/
@[expose] noncomputable def fluctBadConst (p : ℕ) (Z_max : ℝ) : ℝ :=
  (16 * (p : ℝ) + 4) ^ (2 * p + 1) * (Z_max + 1) ^ (8 * p + 1) *
    (64 * (p : ℝ) * (4 * (p : ℝ) + 1) * Real.exp 1) ^ (4 * p + 1)

/-- Definitional expansion of `PaperLib.Probability.fluctBadConst`. -/
theorem fluctBadConst_def (p : ℕ) (Z_max : ℝ) :
    fluctBadConst p Z_max =
      (16 * (p : ℝ) + 4) ^ (2 * p + 1) * (Z_max + 1) ^ (8 * p + 1) *
        (64 * (p : ℝ) * (4 * (p : ℝ) + 1) * Real.exp 1) ^ (4 * p + 1) := rfl

/-- Polynomial upper bound
`fluctMomentBadBound N p K z ≤ fluctBadConst p Z_max * N^{24p + 4}`
when `1 ≤ N`, `K ≤ 1`, `0 < Z_max`, `1 + ‖z‖ ≤ Z_max`, and `N⁻¹ ≤ z.im`. -/
theorem fluctMomentBadBound_le {N p : ℕ} (hN : 1 ≤ N) {K : ℝ≥0} {Z_max : ℝ}
    (hK : (K : ℝ) ≤ 1) (hZ_pos : 0 < Z_max) {z : ℂ}
    (hz_le : 1 + ‖z‖ ≤ Z_max) (him_lo : (N : ℝ)⁻¹ ≤ z.im) :
    fluctMomentBadBound N p K z ≤ fluctBadConst p Z_max * (N : ℝ) ^ (24 * p + 4) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN2_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ hN_ge1
  have hz_pos : 0 < z.im := lt_of_lt_of_le (inv_pos.mpr hN_pos) him_lo
  have hinv_le : z.im⁻¹ ≤ (N : ℝ) := by
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hN_pos) him_lo
  have hNinv_le : (N : ℝ) * z.im⁻¹ ≤ (N : ℝ) ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_left hinv_le hN_pos.le
  have hmax_le : max z.im⁻¹ (1 + ‖z‖ + (N : ℝ) * z.im⁻¹) ≤
      (Z_max + 1) * (N : ℝ) ^ 2 := by
    refine max_le ?_ ?_
    · have hN_le : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith only [hN_ge1]
      nlinarith only [hinv_le, hN_le, hZ_pos]
    · nlinarith only [hz_le, hNinv_le, hN2_ge1, hZ_pos]
  have hfac2 : (max z.im⁻¹ (1 + ‖z‖ + (N : ℝ) * z.im⁻¹)) ^ (8 * p + 1) ≤
      (Z_max + 1) ^ (8 * p + 1) * (N : ℝ) ^ (16 * p + 2) := by
    calc (max z.im⁻¹ (1 + ‖z‖ + (N : ℝ) * z.im⁻¹)) ^ (8 * p + 1)
        ≤ ((Z_max + 1) * (N : ℝ) ^ 2) ^ (8 * p + 1) :=
          pow_le_pow_left₀ (le_trans (by positivity) (le_max_left _ _)) hmax_le _
      _ = (Z_max + 1) ^ (8 * p + 1) * ((N : ℝ) ^ 2) ^ (8 * p + 1) := mul_pow _ _ _
      _ = (Z_max + 1) ^ (8 * p + 1) * (N : ℝ) ^ (16 * p + 2) := by
          rw [← pow_mul, show 2 * (8 * p + 1) = 16 * p + 2 by ring]
  set c_p : ℝ := 8 * (p : ℝ) * (4 * (p : ℝ) + 1) * Real.exp 1
  have hbase3 :
      2 * ((N : ℝ) ^ 2 + 1) * (c_p * ((K : ℝ) + 1)) ≤ (8 * c_p) * (N : ℝ) ^ 2 := by
    have h1 : 2 * ((N : ℝ) ^ 2 + 1) ≤ 4 * (N : ℝ) ^ 2 := by linarith only [hN2_ge1]
    have h2 : c_p * ((K : ℝ) + 1) ≤ 2 * c_p := by
      have hnn : 0 ≤ c_p := by dsimp only [c_p]; positivity
      nlinarith only [hK, hnn]
    calc 2 * ((N : ℝ) ^ 2 + 1) * (c_p * ((K : ℝ) + 1))
        ≤ (4 * (N : ℝ) ^ 2) * (2 * c_p) := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = (8 * c_p) * (N : ℝ) ^ 2 := by ring
  have hfac3 : (2 * ((N : ℝ) ^ 2 + 1) * (c_p * ((K : ℝ) + 1))) ^ (4 * p + 1) ≤
      (8 * c_p) ^ (4 * p + 1) * (N : ℝ) ^ (8 * p + 2) := by
    calc _ ≤ ((8 * c_p) * (N : ℝ) ^ 2) ^ (4 * p + 1) :=
          pow_le_pow_left₀ (by positivity) hbase3 _
      _ = (8 * c_p) ^ (4 * p + 1) * ((N : ℝ) ^ 2) ^ (4 * p + 1) := mul_pow _ _ _
      _ = (8 * c_p) ^ (4 * p + 1) * (N : ℝ) ^ (8 * p + 2) := by
          rw [← pow_mul, show 2 * (4 * p + 1) = 8 * p + 2 by ring]
  rw [fluctMomentBadBound_def, fluctBadConst_def]
  have h8cp : 8 * c_p = 64 * (p : ℝ) * (4 * (p : ℝ) + 1) * Real.exp 1 := by
    dsimp only [c_p]; ring
  rw [h8cp] at hfac3
  calc (16 * (p : ℝ) + 4) ^ (2 * p + 1) *
        (max z.im⁻¹ (1 + ‖z‖ + (N : ℝ) * z.im⁻¹)) ^ (8 * p + 1) *
        (2 * ((N : ℝ) ^ 2 + 1) * (c_p * ((K : ℝ) + 1))) ^ (4 * p + 1)
      ≤ (16 * (p : ℝ) + 4) ^ (2 * p + 1) *
        ((Z_max + 1) ^ (8 * p + 1) * (N : ℝ) ^ (16 * p + 2)) *
        ((64 * (p : ℝ) * (4 * (p : ℝ) + 1) * Real.exp 1) ^ (4 * p + 1) *
          (N : ℝ) ^ (8 * p + 2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hfac2 (by positivity)) hfac3
          (by positivity) (by positivity)
    _ = ((16 * (p : ℝ) + 4) ^ (2 * p + 1) * (Z_max + 1) ^ (8 * p + 1) *
          (64 * (p : ℝ) * (4 * (p : ℝ) + 1) * Real.exp 1) ^ (4 * p + 1)) *
          ((N : ℝ) ^ (16 * p + 2) * (N : ℝ) ^ (8 * p + 2)) := by ring
    _ = _ := by rw [← pow_add, show 16 * p + 2 + (8 * p + 2) = 24 * p + 4 by ring]

/-- Bootstrap exponent sequence `α_k = 1 - (3 / 4) * (1 / 2) ^ k`, advancing from `1 / 4` to `1`
via `α_{k+1} = (α_k + 1) / 2`. -/
@[expose] noncomputable def optBootstrapExp (k : ℕ) : ℝ := 1 - (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ k

/-- Definitional expansion of `PaperLib.Probability.optBootstrapExp`. -/
theorem optBootstrapExp_def (k : ℕ) :
    optBootstrapExp k = 1 - (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ k := rfl

/-- At `k = 0`, `optBootstrapExp 0 = 1 / 4`. -/
@[simp] theorem optBootstrapExp_zero : optBootstrapExp 0 = 1 / 4 := by
  rw [optBootstrapExp_def]; norm_num

/-- Recurrence `optBootstrapExp (k + 1) = (optBootstrapExp k + 1) / 2`. -/
theorem optBootstrapExp_succ (k : ℕ) :
    optBootstrapExp (k + 1) = (optBootstrapExp k + 1) / 2 := by
  rw [optBootstrapExp_def, optBootstrapExp_def, pow_succ]; ring

/-- Every bootstrap exponent satisfies `1 / 4 ≤ optBootstrapExp k < 1`. -/
theorem optBootstrapExp_bounds (k : ℕ) :
    1 / 4 ≤ optBootstrapExp k ∧ optBootstrapExp k < 1 := by
  rw [optBootstrapExp_def]
  have h1 : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
  have h2 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  constructor <;> linarith

/-- Averaged local-law error envelope `Λ_k(η) = (N^θ / (N η))^{α_k}` at stage `k` with
numerator exponent `θ`. -/
@[expose] noncomputable def optBootstrapEnv (N : ℕ) (θ : ℝ) (k : ℕ) (η : ℝ) : ℝ :=
  ((N : ℝ) ^ θ / ((N : ℝ) * η)) ^ optBootstrapExp k

/-- Definitional expansion of `PaperLib.Probability.optBootstrapEnv`. -/
theorem optBootstrapEnv_def (N : ℕ) (θ : ℝ) (k : ℕ) (η : ℝ) :
    optBootstrapEnv N θ k η =
      ((N : ℝ) ^ θ / ((N : ℝ) * η)) ^ optBootstrapExp k := rfl

/-- Basic monotonicity and `[0, 1]` bounds for `optBootstrapEnv N θ k` on
`[N^{-1 + ε}, η_max]` when `θ ≤ ε`. -/
theorem optBootstrapEnv_props {N : ℕ} (hN : 1 ≤ N) {ε θ η_max : ℝ}
    (hθ : θ ≤ ε) (k : ℕ) :
    let η_min : ℝ := (N : ℝ) ^ (-(1 : ℝ) + ε)
    (∀ η ∈ Icc η_min η_max, 0 ≤ optBootstrapEnv N θ k η) ∧
    (∀ η ∈ Icc η_min η_max, optBootstrapEnv N θ k η ≤ 1) ∧
    AntitoneOn (optBootstrapEnv N θ k) (Icc η_min η_max) := by
  intro η_min
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hη_pos : 0 < η_min := Real.rpow_pos_of_pos hN_pos _
  have hα := optBootstrapExp_bounds k
  have hbase_le1 :
      ∀ η ∈ Icc η_min η_max, (N : ℝ) ^ θ / ((N : ℝ) * η) ≤ 1 := by
    intro η hη
    have hηp : 0 < η := lt_of_lt_of_le hη_pos hη.1
    refine (div_le_one (mul_pos hN_pos hηp)).mpr ?_
    calc (N : ℝ) ^ θ ≤ (N : ℝ) ^ ε := Real.rpow_le_rpow_of_exponent_le hN_ge1 hθ
      _ = (N : ℝ) * η_min := by
          dsimp only [η_min]
          rw [mul_comm, ← Real.rpow_add_one hN_pos.ne']; congr 1; ring
      _ ≤ (N : ℝ) * η := mul_le_mul_of_nonneg_left hη.1 hN_pos.le
  refine ⟨fun η hη ↦ ?_, fun η hη ↦ ?_, fun η₁ hη₁ η₂ hη₂ hle ↦ ?_⟩
  · rw [optBootstrapEnv_def]
    exact Real.rpow_nonneg (div_nonneg (Real.rpow_nonneg hN_pos.le _)
      (mul_nonneg hN_pos.le (lt_of_lt_of_le hη_pos hη.1).le)) _
  · rw [optBootstrapEnv_def]
    exact Real.rpow_le_one (div_nonneg (Real.rpow_nonneg hN_pos.le _)
      (mul_nonneg hN_pos.le (lt_of_lt_of_le hη_pos hη.1).le)) (hbase_le1 η hη) (by linarith)
  · rw [optBootstrapEnv_def, optBootstrapEnv_def]
    have hη₁p : 0 < η₁ := lt_of_lt_of_le hη_pos hη₁.1
    exact Real.rpow_le_rpow
      (div_nonneg (Real.rpow_nonneg hN_pos.le _) (mul_nonneg hN_pos.le (hη₁p.trans_le hle).le))
      (div_le_div_of_nonneg_left (Real.rpow_nonneg hN_pos.le _) (mul_pos hN_pos hη₁p)
        (mul_le_mul_of_nonneg_left hle hN_pos.le)) (by linarith)

/-- Continuity of the averaged quadratic fluctuation map `x ↦ N⁻¹ ∑_i wignerQuadFluct i`. -/
private lemma continuous_avg_wignerQuadFluct {N : ℕ}
    (ν : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ e, IsProbabilityMeasure (ν e)]
    {K : ℝ≥0} (hν : ∀ e, HasSubgaussianMGF id K (ν e))
    (hmean : ∀ e, ∫ r, r ∂(ν e) = 0)
    (S : Fin N → Fin N → ℝ)
    (hvar : ∀ i j, i ≠ j → ∫ r, r ^ 2 ∂(ν (upperIdx i j)) = S i j)
    {z : ℂ} (hz : 0 < z.im) :
    Continuous fun x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ ↦
      (N : ℂ)⁻¹ * ∑ i : Fin N, wignerQuadFluct (symMatrixOfUpper x) S z i := by
  have hpg : BggPolyGrowth fun x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ ↦
      (N : ℂ)⁻¹ * ∑ i : Fin N, wignerQuadFluct (symMatrixOfUpper x) S z i := by
    refine (hasPolyGrowth_sum Finset.univ
      (fun i x ↦ wignerQuadFluct (symMatrixOfUpper x) S z i) fun i _ ↦ ?_).const_mul _
    have heq : (fun x ↦ wignerQuadFluct (symMatrixOfUpper x) S z i) =
        fluctProjSet ν {i} (fun y ↦ (bggMinRes (symMatrixOfUpper y) z ∅ i i)⁻¹) :=
      funext fun x ↦ wignerQuadFluct_eq_fluctProjSet_invDiag ν hν hmean S hvar hz i x
    rw [heq]
    exact (hasPolyGrowth_inv_minorRes hz ∅ (Finset.notMem_empty i)).fluctProjSet ν hν {i}
  exact hpg.1

end BootstrapHelpers

/-! ### 2. Single probabilistic step and `k`-step backward bootstrap induction -/

section BootstrapInduction

/-- Deterministic advancement of the averaged local-law bound from
`optBootstrapEnv N (7 * τ₁) k` to `optBootstrapEnv N (7 * τ₁) (k + 1)` once
`40 * optResAConst ≤ N^{τ₁}` and `20 * √optResEConst ≤ N^{τ₁ / 2}`. -/
private lemma opt_env_advance {N : ℕ} (hN : 1 ≤ N) {c₁ c₂ c₃ ε τ₁ η : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hτ_le : 7 * τ₁ ≤ ε) (hη_lo : (N : ℝ) ^ (-(1 : ℝ) + ε) ≤ η)
    (hCA : 40 * optResAConst c₁ c₂ c₃ ≤ (N : ℝ) ^ τ₁)
    (hCE : 20 * Real.sqrt (optResEConst c₁ c₂ c₃) ≤ (N : ℝ) ^ (τ₁ / 2)) (k : ℕ) :
    let γ : ℝ := (N : ℝ) ^ (2 * τ₁)
    let A_st : ℝ := optResAConst c₁ c₂ c₃ * γ ^ 3
    let E_st : ℝ := optResEConst c₁ c₂ c₃ * γ ^ 3
    let Λk : ℝ := optBootstrapEnv N (7 * τ₁) k η
    20 * A_st / ((N : ℝ) * η) + 10 * Real.sqrt E_st * Real.sqrt (Λk / ((N : ℝ) * η)) ≤
      optBootstrapEnv N (7 * τ₁) (k + 1) η := by
  intro γ A_st E_st Λk
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hη_pos : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos hN_pos _) hη_lo
  have hNη_pos : 0 < (N : ℝ) * η := mul_pos hN_pos hη_pos
  have hc₂_pos : 0 < c₂ := lt_of_lt_of_le hc₁ hc₂
  set r : ℝ := (N : ℝ) ^ (7 * τ₁) / ((N : ℝ) * η)
  have hr_pos : 0 < r := div_pos (Real.rpow_pos_of_pos hN_pos _) hNη_pos
  have hr_le1 : r ≤ 1 := by
    refine (div_le_one hNη_pos).mpr ?_
    calc (N : ℝ) ^ (7 * τ₁) ≤ (N : ℝ) ^ ε :=
          Real.rpow_le_rpow_of_exponent_le hN_ge1 hτ_le
      _ = (N : ℝ) * (N : ℝ) ^ (-(1 : ℝ) + ε) := by
          rw [mul_comm, ← Real.rpow_add_one hN_pos.ne']; congr 1; ring
      _ ≤ (N : ℝ) * η := mul_le_mul_of_nonneg_left hη_lo hN_pos.le
  have hγ3 : γ ^ 3 = (N : ℝ) ^ (6 * τ₁) := by
    dsimp only [γ]
    rw [← Real.rpow_natCast ((N : ℝ) ^ (2 * τ₁)) 3, ← Real.rpow_mul hN_pos.le]
    congr 1; norm_num; ring
  have hterm1 : 20 * A_st / ((N : ℝ) * η) ≤ (1 / 2) * r ^ optBootstrapExp (k + 1) := by
    have hA_le : 20 * A_st ≤ (1 / 2) * (N : ℝ) ^ (7 * τ₁) := by
      dsimp only [A_st]; rw [hγ3]
      calc 20 * (optResAConst c₁ c₂ c₃ * (N : ℝ) ^ (6 * τ₁))
          = (1 / 2) * (40 * optResAConst c₁ c₂ c₃) * (N : ℝ) ^ (6 * τ₁) := by ring
        _ ≤ (1 / 2) * (N : ℝ) ^ τ₁ * (N : ℝ) ^ (6 * τ₁) := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hCA (by norm_num)) (Real.rpow_nonneg hN_pos.le _)
        _ = (1 / 2) * (N : ℝ) ^ (7 * τ₁) := by rw [mul_assoc, ← Real.rpow_add hN_pos]; congr 2; ring
    have hr_le : r ≤ r ^ optBootstrapExp (k + 1) := by
      calc r = r ^ (1 : ℝ) := (Real.rpow_one r).symm
        _ ≤ r ^ optBootstrapExp (k + 1) :=
            Real.rpow_le_rpow_of_exponent_ge hr_pos hr_le1 (optBootstrapExp_bounds (k + 1)).2.le
    calc 20 * A_st / ((N : ℝ) * η)
        ≤ ((1 / 2) * (N : ℝ) ^ (7 * τ₁)) / ((N : ℝ) * η) :=
          div_le_div_of_nonneg_right hA_le hNη_pos.le
      _ = (1 / 2) * r := by dsimp only [r]; ring
      _ ≤ (1 / 2) * r ^ optBootstrapExp (k + 1) := mul_le_mul_of_nonneg_left hr_le (by norm_num)
  have hterm2 :
      10 * Real.sqrt E_st * Real.sqrt (Λk / ((N : ℝ) * η)) ≤
        (1 / 2) * r ^ optBootstrapExp (k + 1) := by
    have hE_nn : 0 ≤ optResEConst c₁ c₂ c₃ := by
      rw [optResEConst_def, optPhiConst_def, optUConst_def, optRhoConst_def]
      have : 0 ≤ optZMax c₁ c₂ := (optZMax_pos c₁ c₂).le; positivity
    have hsqrtγ3 : Real.sqrt (γ ^ 3) = (N : ℝ) ^ (3 * τ₁) := by
      rw [hγ3, Real.sqrt_eq_rpow, ← Real.rpow_mul hN_pos.le]; congr 1; ring
    have hsqrtE : Real.sqrt E_st = Real.sqrt (optResEConst c₁ c₂ c₃) * (N : ℝ) ^ (3 * τ₁) := by
      dsimp only [E_st]; rw [Real.sqrt_mul hE_nn, hsqrtγ3]
    have hprod_sqrt :
        (N : ℝ) ^ (7 * τ₁ / 2) * Real.sqrt (Λk / ((N : ℝ) * η)) =
          r ^ optBootstrapExp (k + 1) := by
      have h1 : (N : ℝ) ^ (7 * τ₁ / 2) = Real.sqrt ((N : ℝ) ^ (7 * τ₁)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN_pos.le]; congr 1; ring
      have hΛk_eq : Λk = r ^ optBootstrapExp k := by dsimp only [Λk]; rw [optBootstrapEnv_def]
      rw [h1, ← Real.sqrt_mul (Real.rpow_nonneg hN_pos.le _),
        show (N : ℝ) ^ (7 * τ₁) * (Λk / ((N : ℝ) * η)) = Λk * r by dsimp only [r]; ring,
        hΛk_eq, ← Real.rpow_add_one hr_pos.ne', Real.sqrt_eq_rpow, ← Real.rpow_mul hr_pos.le,
        optBootstrapExp_succ]
      congr 1; ring
    have hcoeff : 10 * Real.sqrt (optResEConst c₁ c₂ c₃) * (N : ℝ) ^ (3 * τ₁) ≤
        (1 / 2) * (N : ℝ) ^ (7 * τ₁ / 2) := by
      calc 10 * Real.sqrt (optResEConst c₁ c₂ c₃) * (N : ℝ) ^ (3 * τ₁)
          = (1 / 2) * (20 * Real.sqrt (optResEConst c₁ c₂ c₃)) * (N : ℝ) ^ (3 * τ₁) := by ring
        _ ≤ (1 / 2) * (N : ℝ) ^ (τ₁ / 2) * (N : ℝ) ^ (3 * τ₁) := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hCE (by norm_num)) (Real.rpow_nonneg hN_pos.le _)
        _ = (1 / 2) * (N : ℝ) ^ (7 * τ₁ / 2) := by
            rw [mul_assoc, ← Real.rpow_add hN_pos]; congr 2; ring
    calc 10 * Real.sqrt E_st * Real.sqrt (Λk / ((N : ℝ) * η))
        = (10 * Real.sqrt (optResEConst c₁ c₂ c₃) * (N : ℝ) ^ (3 * τ₁)) *
            Real.sqrt (Λk / ((N : ℝ) * η)) := by rw [hsqrtE]; ring
      _ ≤ ((1 / 2) * (N : ℝ) ^ (7 * τ₁ / 2)) * Real.sqrt (Λk / ((N : ℝ) * η)) :=
          mul_le_mul_of_nonneg_right hcoeff (Real.sqrt_nonneg _)
      _ = (1 / 2) * r ^ optBootstrapExp (k + 1) := by rw [mul_assoc, hprod_sqrt]
  rw [optBootstrapEnv_def]; linarith only [hterm1, hterm2]

/-- Dimension-independent algebraic threshold `N_alg(c₁, c₂, c₃)` ensuring `3 ≤ N`,
`2 c₃ / c₁ + 4 ≤ N`, `c₃ ≤ N`, and `localLawEtaMax c₁ c₂ ≤ N`. -/
private noncomputable def optAlgThreshold (c₁ c₂ c₃ : ℝ) : ℕ :=
  max 3 (max (⌈2 * c₃ / c₁ + 4⌉₊ + 1)
    (max (⌈c₃⌉₊ + 1) (⌈localLawEtaMax c₁ c₂⌉₊ + 1)))

private lemma opt_alg_bounds {c₁ c₂ c₃ : ℝ} {N : ℕ}
    (hN : optAlgThreshold c₁ c₂ c₃ ≤ N) :
    3 ≤ N ∧ 2 * c₃ / c₁ + 4 ≤ (N : ℝ) ∧ c₃ ≤ (N : ℝ) ∧
      localLawEtaMax c₁ c₂ ≤ (N : ℝ) := by
  dsimp only [optAlgThreshold] at hN
  refine ⟨by omega,
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈2 * c₃ / c₁ + 4⌉₊ ≤ N)),
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈c₃⌉₊ ≤ N)),
    (Nat.le_ceil _).trans
      (by exact_mod_cast (by omega : ⌈localLawEtaMax c₁ c₂⌉₊ ≤ N))⟩

private lemma opt_scale_bounds {c₁ c₂ ε τ₁ : ℝ} {N : ℕ} {K : ℝ≥0}
    (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) (hN1 : 1 ≤ N)
    (hε_le1 : ε ≤ 1) (hτ_pos : 0 < τ₁) (hτ_le : 2 * τ₁ < ε)
    (hNK : (N : ℝ) * (K : ℝ) ≤ (N : ℝ) ^ (τ₁ / 2))
    (hBη_N : 4 ≤ (N : ℝ) ^ (ε - τ₁)) :
    let K' : ℝ≥0 := max K ⟨(N : ℝ)⁻¹, inv_nonneg.mpr (Nat.cast_nonneg N)⟩
    let η_min : ℝ := (N : ℝ) ^ (-(1 : ℝ) + ε)
    let η_max : ℝ := localLawEtaMax c₁ c₂
    let L : ℝ := (N : ℝ) ^ (τ₁ / 2)
    (N : ℝ)⁻¹ ≤ η_min ∧ η_min ≤ η_max ∧ 0 < η_min ∧ 1 ≤ L ∧
    0 < (K' : ℝ) ∧ (K' : ℝ) ≤ 1 ∧
    1 ≤ (N : ℝ) * (L * (K' : ℝ)) ∧ (N : ℝ) * (L * (K' : ℝ)) ≤ (N : ℝ) ^ τ₁ ∧
    4 * (L * (K' : ℝ)) ≤ η_min := by
  intro K' η_min η_max L
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hc₂_pos : 0 < c₂ := lt_of_lt_of_le hc₁ hc₂
  have hηmax_ge4 : (4 : ℝ) ≤ η_max := by
    dsimp only [η_max]; rw [localLawEtaMax_def]
    linarith [le_max_left (4000 : ℝ) (120 * (1 + 4 * c₂ / c₁))]
  have hη_lo : (N : ℝ)⁻¹ ≤ η_min := by
    dsimp only [η_min]; rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
  have hη_le : η_min ≤ η_max :=
    (Real.rpow_le_one_of_one_le_of_nonpos hN_ge1 (by linarith)).trans (by linarith)
  have hη_pos : 0 < η_min := Real.rpow_pos_of_pos hN_pos _
  have hL_ge1 : 1 ≤ L := Real.one_le_rpow hN_ge1 (by positivity)
  have hL_nn : 0 ≤ L := by linarith only [hL_ge1]
  have hK'_pos : 0 < (K' : ℝ) := lt_of_lt_of_le (inv_pos.mpr hN_pos) (le_max_right _ _)
  have hNK'_ge : 1 ≤ (N : ℝ) * (K' : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left (le_max_right (K : ℝ) (N : ℝ)⁻¹) hN_pos.le
    rwa [mul_inv_cancel₀ hN_pos.ne'] at h1
  have hNK'_le : (N : ℝ) * (K' : ℝ) ≤ (N : ℝ) ^ (τ₁ / 2) := by
    have h1 : (K' : ℝ) = max (K : ℝ) (N : ℝ)⁻¹ := rfl
    rw [h1, mul_max_of_nonneg _ _ hN_pos.le, mul_inv_cancel₀ hN_pos.ne']; exact max_le hNK hL_ge1
  have hK'_le1 : (K' : ℝ) ≤ 1 := by
    have h1 : (N : ℝ) ^ (τ₁ / 2) ≤ (N : ℝ) := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith : τ₁ / 2 ≤ 1)
    exact ((le_div_iff₀' hN_pos).mpr (hNK'_le.trans (by linarith))).trans_eq (div_self hN_pos.ne')
  have hNB_ge : 1 ≤ (N : ℝ) * (L * (K' : ℝ)) := by
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ L * ((N : ℝ) * (K' : ℝ)) := mul_le_mul hL_ge1 hNK'_ge zero_le_one hL_nn
      _ = (N : ℝ) * (L * (K' : ℝ)) := by ring
  have hNB_le : (N : ℝ) * (L * (K' : ℝ)) ≤ (N : ℝ) ^ τ₁ := by
    calc (N : ℝ) * (L * (K' : ℝ)) = L * ((N : ℝ) * (K' : ℝ)) := by ring
      _ ≤ (N : ℝ) ^ (τ₁ / 2) * (N : ℝ) ^ (τ₁ / 2) := mul_le_mul_of_nonneg_left hNK'_le hL_nn
      _ = (N : ℝ) ^ τ₁ := by rw [← Real.rpow_add hN_pos]; congr 1; ring
  have hBη : 4 * (L * (K' : ℝ)) ≤ η_min := by
    have h1 : 4 * ((N : ℝ) * (L * (K' : ℝ))) ≤ (N : ℝ) ^ ε := by
      calc 4 * ((N : ℝ) * (L * (K' : ℝ))) ≤ (N : ℝ) ^ (ε - τ₁) * (N : ℝ) ^ τ₁ :=
            mul_le_mul hBη_N hNB_le (by positivity) (by positivity)
        _ = (N : ℝ) ^ ε := by rw [← Real.rpow_add hN_pos]; congr 1; ring
    have h2 : (N : ℝ) * η_min = (N : ℝ) ^ ε := by
      dsimp only [η_min]; rw [mul_comm, ← Real.rpow_add_one hN_pos.ne']; congr 1; ring
    nlinarith only [h1, h2, hN_pos]
  exact ⟨hη_lo, hη_le, hη_pos, hL_ge1, hK'_pos, hK'_le1, hNB_ge, hNB_le, hBη⟩

/-- General probabilistic fluctuation-averaging step over an arbitrary finite spectral grid
`zg : ι → ℂ` with cardinality `≤ C_grid * N ^ M_grid` in the region `1 + ‖z‖ ≤ Z_max`,
`N⁻¹ ≤ z.im`: given a measurable good event `Ω_in` of complement probability `≤ N^{-D_in}` on
which diagonal lower bounds, quadratic fluctuation bounds `Φg q`, and off-diagonal bounds `Φg q`
hold at every grid point `zg q`, extracts a measurable subevent `Ω_out ⊆ Ω_in` with complement
probability `≤ N^{-D_out}` on which the averaged quadratic fluctuation obeys
`‖N⁻¹ ∑_i wignerQuadFluct i‖ ≤ N^{2 τ₁} (Φg q)^2` at all `q : ι`. -/
theorem fluctuation_grid_step {Z_max c_m τ₁ D_out C_grid M_grid : ℝ}
    (hZ_ge1 : 1 ≤ Z_max) (hcm_pos : 0 < c_m) (hcm_le2 : c_m ≤ 2)
    (hτ_pos : 0 < τ₁) :
    let p : ℕ := ⌈(D_out + M_grid + 1) / (4 * τ₁)⌉₊ + 1
    let D_in : ℝ := max (D_out + 1) (104 * (p : ℝ) ^ 2 + 20 * (p : ℝ) + 1)
    ∃ N₀ : ℕ, ∀ (N : ℕ), N₀ ≤ N →
      ∀ {ι : Type*} [Fintype ι] (zg : ι → ℂ)
        (ν : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
        [∀ e, IsProbabilityMeasure (ν e)] {K : ℝ≥0},
        (∀ e, HasSubgaussianMGF id K (ν e)) →
        (∀ e, ∫ r, r ∂(ν e) = 0) →
        (K : ℝ) ≤ 1 →
        (Fintype.card ι : ℝ) ≤ C_grid * (N : ℝ) ^ M_grid →
        (∀ q : ι, 1 + ‖zg q‖ ≤ Z_max ∧ (N : ℝ)⁻¹ ≤ (zg q).im) →
        ∀ (Φg : ι → ℝ) (Ω_in : Set ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ)),
        let γ : ℝ := (N : ℝ) ^ (2 * τ₁)
        let S : Fin N → Fin N → ℝ := fun i j ↦ ∫ r, r ^ 2 ∂(ν (upperIdx i j))
        MeasurableSet Ω_in →
        (Measure.pi ν).real Ω_inᶜ ≤ (N : ℝ) ^ (-D_in) →
        (∀ q : ι, 0 < Φg q ∧ 8 * ((2 * (p : ℝ)) + 1) * Φg q ≤ c_m ∧
          (N : ℝ)⁻¹ ≤ Z_max ^ 2 * Φg q ^ 2) →
        (∀ x ∈ Ω_in, ∀ q : ι,
          (∀ u : Fin N, c_m ≤ ‖(symMatrixOfUpper x - zg q • 1)⁻¹ u u‖) ∧
          (∀ u : Fin N, ‖wignerQuadFluct (symMatrixOfUpper x) S (zg q) u‖ ≤ Φg q) ∧
          (∀ u v : Fin N, u ≠ v → ‖(symMatrixOfUpper x - zg q • 1)⁻¹ u v‖ ≤ Φg q)) →
        ∃ Ω_out : Set ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ),
          MeasurableSet Ω_out ∧
          Ω_out ⊆ Ω_in ∧
          (Measure.pi ν).real Ω_outᶜ ≤ (N : ℝ) ^ (-D_out) ∧
          ∀ x ∈ Ω_out, ∀ q : ι,
            ‖(N : ℂ)⁻¹ * ∑ i : Fin N, wignerQuadFluct (symMatrixOfUpper x) S (zg q) i‖ ≤
              γ * Φg q ^ 2 := by
  intro p D_in
  have hp1 : 1 ≤ p := Nat.succ_le_succ (Nat.zero_le _)
  have hp_bound : D_out + M_grid + 1 ≤ 4 * (p : ℝ) * τ₁ := by
    have h1 : (D_out + M_grid + 1) / (4 * τ₁) ≤ (p : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    have h3 := (div_le_iff₀ (by positivity : 0 < 4 * τ₁)).mp h1
    linarith only [h3]
  have hZ_pos : 0 < Z_max := by linarith only [hZ_ge1]
  obtain ⟨N_bad, hN_bad⟩ := exists_nat_le_rpow (σ := (1 / 2 : ℝ)) (by norm_num)
    ((fluctBadConst p Z_max) ^ (2 * p) * Z_max ^ (2 * p * (2 * p + 1)))
  obtain ⟨N_grid, hN_grid⟩ := exists_nat_le_rpow (σ := (1 : ℝ)) one_pos
    (2 * C_grid * bggFluctMom p c_m Z_max)
  refine ⟨max 2 (max N_bad N_grid), fun N hN ↦ ?_⟩
  have hN2 : 2 ≤ N := (le_max_left _ _).trans hN
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hN_ge2 : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hbad_N := hN_bad N (by omega)
  have hgrid_N := hN_grid N (by omega)
  intro ι _ zg ν _ K hν hmean hK_le1 hcard hzg_bd Φg Ω_in γ S
    hΩ_meas hΩ_prob hΦ_props hgood_all
  let badGrid (q : ι) : Set ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) :=
    {x | γ * Φg q ^ 2 <
      ‖(N : ℂ)⁻¹ * ∑ i : Fin N, wignerQuadFluct (symMatrixOfUpper x) S (zg q) i‖}
  let goodGrid (q : ι) : Set ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) :=
    {x | ‖(N : ℂ)⁻¹ * ∑ i : Fin N, wignerQuadFluct (symMatrixOfUpper x) S (zg q) i‖ ≤
      γ * Φg q ^ 2}
  let Ω_out : Set ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) :=
    Ω_in ∩ ⋂ q : ι, goodGrid q
  have hΩ_out_meas : MeasurableSet Ω_out := by
    refine hΩ_meas.inter (MeasurableSet.iInter fun q ↦ ?_)
    have hzg_pos : 0 < (zg q).im := lt_of_lt_of_le (inv_pos.mpr hN_pos) (hzg_bd q).2
    exact (isClosed_le
      (continuous_avg_wignerQuadFluct ν hν hmean S (fun _ _ _ ↦ rfl) hzg_pos).norm
      continuous_const).measurableSet
  have hbad_prob (q : ι) :
      (Measure.pi ν).real (badGrid q) ≤
        bggFluctMom p c_m Z_max * (N : ℝ) ^ (-(4 * (p : ℝ) * τ₁)) := by
    have hzg_pos : 0 < (zg q).im := lt_of_lt_of_le (inv_pos.mpr hN_pos) (hzg_bd q).2
    obtain ⟨hΦg_pos, hsmall, hΦ_lower⟩ := hΦ_props q
    have hγ_pos : 0 < γ := Real.rpow_pos_of_pos hN_pos _
    have ht_pos : 0 < γ * Φg q ^ 2 := mul_pos hγ_pos (sq_pos_of_pos hΦg_pos)
    have hbad : Real.sqrt ((Measure.pi ν).real Ω_inᶜ) *
        (fluctMomentBadBound N p K (zg q)) ^ (2 * p) ≤ Φg q ^ (2 * p * (2 * p + 1)) := by
      have hΦ_ge_inv : (Z_max * (N : ℝ))⁻¹ ≤ Φg q := by
        have hsq : ((Z_max * (N : ℝ))⁻¹) ^ 2 ≤ Φg q ^ 2 := by
          have h1 : ((N : ℝ) ^ 2)⁻¹ ≤ (N : ℝ)⁻¹ := inv_anti₀ hN_pos (by nlinarith only [hN_ge1])
          calc ((Z_max * (N : ℝ))⁻¹) ^ 2 = (Z_max ^ 2)⁻¹ * ((N : ℝ) ^ 2)⁻¹ := by
                rw [inv_pow, mul_pow, mul_inv]
            _ ≤ (Z_max ^ 2)⁻¹ * (N : ℝ)⁻¹ := mul_le_mul_of_nonneg_left h1 (by positivity)
            _ ≤ (Z_max ^ 2)⁻¹ * (Z_max ^ 2 * Φg q ^ 2) :=
                mul_le_mul_of_nonneg_left hΦ_lower (by positivity)
            _ = Φg q ^ 2 := by field_simp [hZ_pos.ne']
        exact (sq_le_sq₀ (by positivity) hΦg_pos.le).mp hsq
      have hbad_pow : (fluctMomentBadBound N p K (zg q)) ^ (2 * p) ≤
          (fluctBadConst p Z_max) ^ (2 * p) * (N : ℝ) ^ (48 * p ^ 2 + 8 * p) := by
        refine (pow_le_pow_left₀ (by rw [fluctMomentBadBound_def]; positivity)
          (fluctMomentBadBound_le hN1 hK_le1 hZ_pos (hzg_bd q).1 (hzg_bd q).2) _).trans ?_
        rw [mul_pow, ← pow_mul, show (24 * p + 4) * (2 * p) = 48 * p ^ 2 + 8 * p by ring]
      have hsqrt_prob : Real.sqrt ((Measure.pi ν).real Ω_inᶜ) ≤ (N : ℝ) ^ (-D_in / 2) := by
        refine (Real.sqrt_le_sqrt hΩ_prob).trans_eq ?_
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN_pos.le]; congr 1; ring
      have hexp_le : -D_in / 2 + ((48 * p ^ 2 + 8 * p : ℕ) : ℝ) +
          ((2 * p * (2 * p + 1) : ℕ) : ℝ) ≤ -(1 / 2 : ℝ) := by
        have hD_ge : 104 * (p : ℝ) ^ 2 + 20 * (p : ℝ) + 1 ≤ D_in := le_max_right _ _
        push_cast; linarith only [hD_ge]
      have hprod_le1 : (N : ℝ) ^ (-D_in / 2) * ((fluctBadConst p Z_max) ^ (2 * p) *
            (N : ℝ) ^ (48 * p ^ 2 + 8 * p)) * (Z_max * (N : ℝ)) ^ (2 * p * (2 * p + 1)) ≤ 1 := by
        rw [mul_pow, ← Real.rpow_natCast (N : ℝ) (48 * p ^ 2 + 8 * p),
          ← Real.rpow_natCast (N : ℝ) (2 * p * (2 * p + 1))]
        set Ctot : ℝ := (fluctBadConst p Z_max) ^ (2 * p) * Z_max ^ (2 * p * (2 * p + 1))
        have hCtot_nn : 0 ≤ Ctot := by dsimp only [Ctot]; rw [fluctBadConst_def]; positivity
        calc (N : ℝ) ^ (-D_in / 2) * ((fluctBadConst p Z_max) ^ (2 * p) *
              (N : ℝ) ^ ((48 * p ^ 2 + 8 * p : ℕ) : ℝ)) * (Z_max ^ (2 * p * (2 * p + 1)) *
              (N : ℝ) ^ ((2 * p * (2 * p + 1) : ℕ) : ℝ))
            = Ctot * (N : ℝ) ^ (-D_in / 2 + ((48 * p ^ 2 + 8 * p : ℕ) : ℝ) +
              ((2 * p * (2 * p + 1) : ℕ) : ℝ)) := by
              dsimp only [Ctot]; rw [Real.rpow_add hN_pos, Real.rpow_add hN_pos]; ring
          _ ≤ Ctot * (N : ℝ) ^ (-(1 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN_ge1 hexp_le) hCtot_nn
          _ ≤ (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_right hbad_N (Real.rpow_nonneg hN_pos.le _)
          _ = 1 := by rw [← Real.rpow_add hN_pos, add_neg_cancel, Real.rpow_zero]
      have hZ_pow_pos : 0 < (Z_max * (N : ℝ)) ^ (2 * p * (2 * p + 1)) := by positivity
      have h1 : Real.sqrt ((Measure.pi ν).real Ω_inᶜ) *
          (fluctMomentBadBound N p K (zg q)) ^ (2 * p) ≤
          ((Z_max * (N : ℝ))⁻¹) ^ (2 * p * (2 * p + 1)) := by
        rw [inv_pow, inv_eq_one_div, le_div_iff₀ hZ_pow_pos]
        exact (mul_le_mul_of_nonneg_right (mul_le_mul hsqrt_prob hbad_pow
          (pow_nonneg (by rw [fluctMomentBadBound_def]; positivity) _)
          (by positivity)) hZ_pow_pos.le).trans hprod_le1
      exact h1.trans (pow_le_pow_left₀ (by positivity) hΦ_ge_inv _)
    have hmarkov := measureReal_norm_avg_wignerQuadFluct_ge_le hN1 hp1 ν hν hmean S
      (fun _ _ _ ↦ rfl) hzg_pos hΦg_pos hcm_pos hcm_le2 hZ_ge1
      ht_pos hsmall hΦ_lower hΩ_meas (fun x hx ↦ (hgood_all x hx q).2.2)
      (fun x hx ↦ (hgood_all x hx q).1) (fun x hx ↦ (hgood_all x hx q).2.1) hbad
    refine (measureReal_mono (show badGrid q ⊆ {x | γ * Φg q ^ 2 ≤ ‖(N : ℂ)⁻¹ *
        ∑ i : Fin N, wignerQuadFluct (symMatrixOfUpper x) S (zg q) i‖} from
      fun _ hx ↦ Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp hx)))).trans
      (hmarkov.trans_eq ?_)
    have hdiv : Φg q ^ 2 / (γ * Φg q ^ 2) = γ⁻¹ := by
      field_simp [hγ_pos.ne', (sq_pos_of_pos hΦg_pos).ne']
    rw [hdiv, inv_pow, ← Real.rpow_natCast γ (2 * p)]
    dsimp only [γ]
    rw [← Real.rpow_mul hN_pos.le, ← Real.rpow_neg hN_pos.le]; congr 2; push_cast; ring
  refine ⟨Ω_out, hΩ_out_meas, Set.inter_subset_left, ?_, fun x hx q ↦ Set.mem_iInter.mp hx.2 q⟩
  · have hcompl : Ω_outᶜ ⊆ Ω_inᶜ ∪ ⋃ q : ι, badGrid q := by
      intro x hx; rw [Set.mem_compl_iff] at hx
      by_cases h1 : x ∈ Ω_in
      · right; have hnot : ¬ ∀ q : ι, x ∈ goodGrid q :=
          fun hall ↦ hx ⟨h1, by simpa only [Set.mem_iInter] using hall⟩
        push Not at hnot; obtain ⟨q, hq⟩ := hnot
        exact Set.mem_iUnion.mpr ⟨q, show _ < _ from lt_of_not_ge hq⟩
      · exact Or.inl h1
    have hprob1 : (Measure.pi ν).real Ω_inᶜ ≤ (1 / 2) * (N : ℝ) ^ (-D_out) := by
      have hD_le : -D_in ≤ -D_out - 1 := by
        linarith only [le_max_left (D_out + 1) (104 * (p : ℝ) ^ 2 + 20 * (p : ℝ) + 1)]
      calc (Measure.pi ν).real Ω_inᶜ ≤ (N : ℝ) ^ (-D_in) := hΩ_prob
        _ ≤ (N : ℝ) ^ (-D_out - 1) := Real.rpow_le_rpow_of_exponent_le hN_ge1 hD_le
        _ = (N : ℝ)⁻¹ * (N : ℝ) ^ (-D_out) := by
            rw [sub_eq_add_neg, Real.rpow_add hN_pos, Real.rpow_neg_one, mul_comm]
        _ ≤ (1 / 2) * (N : ℝ) ^ (-D_out) := mul_le_mul_of_nonneg_right
            (by rw [one_div]; exact inv_anti₀ zero_lt_two hN_ge2) (Real.rpow_nonneg hN_pos.le _)
    have hprob2 : (Measure.pi ν).real (⋃ q : ι, badGrid q) ≤ (1 / 2) * (N : ℝ) ^ (-D_out) := by
      have hFC_nn : 0 ≤ bggFluctMom p c_m Z_max := by rw [bggFluctMom_def]; positivity
      have hN_exp : (N : ℝ) ^ M_grid * (N : ℝ) ^ (-(4 * (p : ℝ) * τ₁)) ≤
          (N : ℝ)⁻¹ * (N : ℝ) ^ (-D_out) := by
        rw [← Real.rpow_add hN_pos, ← Real.rpow_neg_one, ← Real.rpow_add hN_pos]
        exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith only [hp_bound])
      have hcoef : C_grid * bggFluctMom p c_m Z_max ≤ (1 / 2) * (N : ℝ) := by
        rw [Real.rpow_one] at hgrid_N; linarith only [hgrid_N]
      calc (Measure.pi ν).real (⋃ q : ι, badGrid q)
          ≤ ∑ q : ι, (Measure.pi ν).real (badGrid q) := measureReal_iUnion_fintype_le _
        _ ≤ ∑ _q : ι, (bggFluctMom p c_m Z_max * (N : ℝ) ^ (-(4 * (p : ℝ) * τ₁))) :=
            Finset.sum_le_sum fun q _ ↦ hbad_prob q
        _ = (Fintype.card ι : ℝ) * (bggFluctMom p c_m Z_max * (N : ℝ) ^ (-(4 * (p : ℝ) * τ₁))) := by
            simp
        _ ≤ (C_grid * (N : ℝ) ^ M_grid) *
              (bggFluctMom p c_m Z_max * (N : ℝ) ^ (-(4 * (p : ℝ) * τ₁))) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = (C_grid * bggFluctMom p c_m Z_max) *
              ((N : ℝ) ^ M_grid * (N : ℝ) ^ (-(4 * (p : ℝ) * τ₁))) := by ring
        _ ≤ ((1 / 2) * (N : ℝ)) * ((N : ℝ)⁻¹ * (N : ℝ) ^ (-D_out)) :=
            mul_le_mul hcoef hN_exp (by positivity) (by positivity)
        _ = (1 / 2) * (N : ℝ) ^ (-D_out) := by
            rw [mul_assoc, ← mul_assoc (N : ℝ), mul_inv_cancel₀ hN_pos.ne', one_mul]
    exact ((measureReal_mono hcompl).trans (measureReal_union_le _ _)).trans
      (by linarith only [hprob1, hprob2])

/-- Single probabilistic fluctuation-averaging step on the `optGridPt` net: given an input
measurable good event `Ω_in ⊆ weakLocalLawEvent` with complement probability `≤ N^{-D_in}` and
averaged bound `Λ`, intersects `Ω_in` with the grid fluctuation-averaging event to produce
`Ω_out ⊆ Ω_in` with complement probability `≤ N^{-D_out}` on which `hfluct` holds at all grid
points. -/
theorem optimal_bootstrap_step {c₁ c₂ c₃ ε τ₁ D_out : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hε_pos : 0 < ε) (hε_le1 : ε ≤ 1) (hτ_pos : 0 < τ₁) (hτ_le : 2 * τ₁ < ε) :
    let p : ℕ := ⌈(D_out + 9) / (4 * τ₁)⌉₊ + 1
    let D_in : ℝ := max (D_out + 1) (104 * (p : ℝ) ^ 2 + 20 * (p : ℝ) + 1)
    ∃ N₀ : ℕ, ∀ (N : ℕ), N₀ ≤ N →
      ∀ (ν : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
        [∀ e, IsProbabilityMeasure (ν e)] {K : ℝ≥0},
        (∀ e, HasSubgaussianMGF id K (ν e)) →
        (∀ e, ∫ r, r ∂(ν e) = 0) →
        (∀ i j : Fin N, i ≠ j → c₁ / (N : ℝ) ≤ ∫ r, r ^ 2 ∂(ν (upperIdx i j))) →
        (∀ i j : Fin N, ∫ r, r ^ 2 ∂(ν (upperIdx i j)) ≤ c₂ / (N : ℝ)) →
        (∀ i : Fin N,
          |∑ j : Fin N, (∫ r, r ^ 2 ∂(ν (upperIdx i j))) - 1| ≤ c₃ / (N : ℝ)) →
        (N : ℝ) * (K : ℝ) ≤ (N : ℝ) ^ (τ₁ / 2) →
        ∀ (Λ : ℝ → ℝ),
          (∀ η ∈ Icc ((N : ℝ) ^ (-(1 : ℝ) + ε)) (localLawEtaMax c₁ c₂),
            0 ≤ Λ η ∧ Λ η ≤ 1) →
          ∀ (Ω_in : Set ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ)),
        let K' : ℝ≥0 := max K ⟨(N : ℝ)⁻¹, inv_nonneg.mpr (Nat.cast_nonneg N)⟩
        let η_min : ℝ := (N : ℝ) ^ (-(1 : ℝ) + ε)
        let η_max : ℝ := localLawEtaMax c₁ c₂
        let L : ℝ := (N : ℝ) ^ (τ₁ / 2)
        let γ : ℝ := (N : ℝ) ^ (2 * τ₁)
        MeasurableSet Ω_in →
        Ω_in ⊆ weakLocalLawEvent N ν K' η_max η_min L →
        (Measure.pi ν).real Ω_inᶜ ≤ (N : ℝ) ^ (-D_in) →
        (∀ x ∈ Ω_in, ∀ z : ℂ, |z.re| ≤ 5 → η_min ≤ z.im → z.im ≤ η_max →
          (∀ i : Fin N, ‖(symMatrixOfUpper x - z • 1)⁻¹ i i -
              resolventTransform (TauCeti.Probability.semicircleReal 0 1) z‖ ≤
            min (optDiagMin c₁ c₂) (28 * (1 + 4 * c₂ / c₁))⁻¹) ∧
          ‖(N : ℂ)⁻¹ * ∑ i : Fin N, (symMatrixOfUpper x - z • 1)⁻¹ i i -
              resolventTransform (TauCeti.Probability.semicircleReal 0 1) z‖ ≤ Λ z.im) →
        ∃ Ω_out : Set ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ),
          MeasurableSet Ω_out ∧
          Ω_out ⊆ Ω_in ∧
          (Measure.pi ν).real Ω_outᶜ ≤ (N : ℝ) ^ (-D_out) ∧
          ∀ x ∈ Ω_out, ∀ (a : Fin (10 * N ^ 4 + 1))
            (b : Fin (⌈η_max * (N : ℝ) ^ 4⌉₊ + 1)),
            let zg := optGridPt N η_max η_min a b
            let S : Fin N → Fin N → ℝ := fun i j ↦ ∫ r, r ^ 2 ∂(ν (upperIdx i j))
            let Φg := optPhiConst c₁ c₂ c₃ * ((N : ℝ) * (L * (K' : ℝ))) *
              (localLawControl N zg + Real.sqrt (Λ zg.im / ((N : ℝ) * zg.im)))
            ‖(N : ℂ)⁻¹ * ∑ i : Fin N, wignerQuadFluct (symMatrixOfUpper x) S zg i‖ ≤
              γ * Φg ^ 2 := by
  intro p D_in
  have hc₂_pos : 0 < c₂ := lt_of_lt_of_le hc₁ hc₂
  set η_max : ℝ := localLawEtaMax c₁ c₂
  have hηmax_pos : 0 < η_max := by
    dsimp only [η_max]; rw [localLawEtaMax_def]
    linarith [le_max_left (4000 : ℝ) (120 * (1 + 4 * c₂ / c₁))]
  have hcm_pos : 0 < optDiagMin c₁ c₂ := optDiagMin_pos c₁ c₂
  have hcm_le2 : optDiagMin c₁ c₂ ≤ 2 := (optDiagMin_le_one c₁ c₂).trans one_le_two
  have hZ_ge6 : 6 ≤ optZMax c₁ c₂ := optZMax_ge_six c₁ c₂
  obtain ⟨N_grid_step, hN_grid_step⟩ := fluctuation_grid_step (by linarith only [hZ_ge6])
    hcm_pos hcm_le2 hτ_pos (D_out := D_out) (C_grid := 11 * (η_max + 2)) (M_grid := (8 : ℝ))
  have hp_eq : ⌈(D_out + (8 : ℝ) + 1) / (4 * τ₁)⌉₊ + 1 = p := by
    dsimp only [p]; congr 2; ring
  obtain ⟨N_small, hN_small⟩ := exists_nat_le_rpow (σ := ε / 2 - τ₁) (by linarith)
    (24 * ((2 * (p : ℝ)) + 1) * optPhiConst c₁ c₂ c₃ / optDiagMin c₁ c₂)
  obtain ⟨N_Bη, hN_Bη⟩ := exists_nat_le_rpow (σ := ε - τ₁) (by linarith) 4
  refine ⟨max (optAlgThreshold c₁ c₂ c₃) (max N_grid_step (max N_small N_Bη)), fun N hN ↦ ?_⟩
  obtain ⟨hN3, hN_ge, hc₃_le, _⟩ := opt_alg_bounds ((le_max_left _ _).trans hN)
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hsmall_N := hN_small N (by omega); have hBη_N := hN_Bη N (by omega)
  intro ν _ K hν hmean hS_lo hS_le hrow hNK Λ hΛ Ω_in
    K' η_min η_max' L γ hΩ_meas hΩ_sub hΩ_prob hΩ_bd
  obtain ⟨hη_lo, hη_le, hη_pos, hL_ge1, _, hK'_le1, hNB_ge, hNB_le, hBη⟩ :=
    opt_scale_bounds hc₁ hc₂ hN1 hε_le1 hτ_pos hτ_le hNK hBη_N
  have hL_nn : 0 ≤ L := by linarith only [hL_ge1]
  have hν' : ∀ e, HasSubgaussianMGF id K' (ν e) :=
    fun e ↦ hasSubgaussianMGF_of_le (hν e) (le_max_left _ _)
  let ι := Fin (10 * N ^ 4 + 1) × Fin (⌈η_max * (N : ℝ) ^ 4⌉₊ + 1)
  let zg : ι → ℂ := fun q ↦ optGridPt N η_max η_min q.1 q.2
  let Φgrid : ι → ℝ := fun q ↦
    optPhiConst c₁ c₂ c₃ * ((N : ℝ) * (L * (K' : ℝ))) *
      (localLawControl N (zg q) + Real.sqrt (Λ (zg q).im / ((N : ℝ) * (zg q).im)))
  have hcard : (Fintype.card ι : ℝ) ≤ 11 * (η_max + 2) * (N : ℝ) ^ (8 : ℝ) := by
    dsimp only [ι]; rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    have hN4_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ 4 := one_le_pow₀ hN_ge1
    have h1 : 10 * (N : ℝ) ^ 4 + 1 ≤ 11 * (N : ℝ) ^ 4 := by linarith
    have h2 : (⌈η_max * (N : ℝ) ^ 4⌉₊ : ℝ) + 1 ≤ (η_max + 2) * (N : ℝ) ^ 4 := by
      nlinarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ η_max * (N : ℝ) ^ 4), hN4_ge1]
    push_cast; rw [show (N : ℝ) ^ (8 : ℝ) = (N : ℝ) ^ (8 : ℕ) from Real.rpow_natCast _ 8]
    calc ((10 * (N : ℝ) ^ 4 + 1) * ((⌈η_max * (N : ℝ) ^ 4⌉₊ : ℝ) + 1))
        ≤ (11 * (N : ℝ) ^ 4) * ((η_max + 2) * (N : ℝ) ^ 4) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 11 * (η_max + 2) * (N : ℝ) ^ (8 : ℕ) := by ring
  have hzg_bd : ∀ q : ι, 1 + ‖zg q‖ ≤ optZMax c₁ c₂ ∧ (N : ℝ)⁻¹ ≤ (zg q).im := fun q ↦ by
    have hq_b := optGridPt_bounds hN1 hη_le q.1 q.2
    exact ⟨(add_comm (‖zg q‖) 1).symm ▸
        norm_add_one_le_optZMax hq_b.1 (lt_of_lt_of_le hη_pos hq_b.2.1).le hq_b.2.2,
      hη_lo.trans hq_b.2.1⟩
  have hΦ_props : ∀ q : ι,
      0 < Φgrid q ∧ 8 * ((2 * (p : ℝ)) + 1) * Φgrid q ≤ optDiagMin c₁ c₂ ∧
        (N : ℝ)⁻¹ ≤ optZMax c₁ c₂ ^ 2 * Φgrid q ^ 2 := by
    intro q
    have hzg_b := optGridPt_bounds hN1 hη_le q.1 q.2
    have hzg_pos : 0 < (zg q).im := lt_of_lt_of_le hη_pos hzg_b.2.1
    have hΦC_ge1 : 1 ≤ optPhiConst c₁ c₂ c₃ := by
      rw [optPhiConst_def]
      linarith [le_max_left (optZMax c₁ c₂ + 2) (5 + 2 * optUConst c₁ c₂ c₃), hZ_ge6]
    have hΨg_pos : 0 < localLawControl N (zg q) := localLawControl_pos hN1 hzg_pos
    have hΦg_pos : 0 < Φgrid q := by
      dsimp only [Φgrid]; exact mul_pos (mul_pos (by linarith) (by linarith)) (by positivity)
    have hNηg_ge : (N : ℝ) ^ ε ≤ (N : ℝ) * (zg q).im := by
      have hηm : (N : ℝ) ^ ε = (N : ℝ) * η_min := by
        dsimp only [η_min]; rw [mul_comm, ← Real.rpow_add_one hN_pos.ne']; congr 1; ring
      exact hηm.symm ▸ mul_le_mul_of_nonneg_left hzg_b.2.1 hN_pos.le
    have hsqrt_Nηg : (N : ℝ) ^ (ε / 2) ≤ Real.sqrt ((N : ℝ) * (zg q).im) := by
      rw [show (N : ℝ) ^ (ε / 2) = Real.sqrt ((N : ℝ) ^ ε) by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN_pos.le]; congr 1; ring]
      exact Real.sqrt_le_sqrt hNηg_ge
    have hinv_sqrt : 1 / Real.sqrt ((N : ℝ) * (zg q).im) ≤ 1 / (N : ℝ) ^ (ε / 2) :=
      div_le_div_of_nonneg_left zero_le_one (Real.rpow_pos_of_pos hN_pos _) hsqrt_Nηg
    have hΨg_le : localLawControl N (zg q) ≤ 2 / (N : ℝ) ^ (ε / 2) := by
      rw [localLawControl_def]
      have hm_im : (resolventTransform (TauCeti.Probability.semicircleReal 0 1) (zg q)).im ≤ 1 :=
        (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans
          (norm_resolventTransform_semicircleReal_zero_one_le_one hzg_pos))
      have h1 : Real.sqrt ((resolventTransform
          (TauCeti.Probability.semicircleReal 0 1) (zg q)).im / ((N : ℝ) * (zg q).im)) ≤
          1 / Real.sqrt ((N : ℝ) * (zg q).im) := by
        refine (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hm_im (by positivity))).trans_eq ?_
        rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
      have h2 : ((N : ℝ) * (zg q).im)⁻¹ ≤ 1 / Real.sqrt ((N : ℝ) * (zg q).im) := by
        rw [one_div]; refine inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) ?_
        have hNηg_ge1 : 1 ≤ (N : ℝ) * (zg q).im :=
          (Real.one_le_rpow hN_ge1 hε_pos.le).trans hNηg_ge
        calc Real.sqrt ((N : ℝ) * (zg q).im) ≤ Real.sqrt (((N : ℝ) * (zg q).im) ^ 2) :=
              Real.sqrt_le_sqrt (by nlinarith [hNηg_ge1])
          _ = (N : ℝ) * (zg q).im := Real.sqrt_sq (by positivity)
      linarith only [h1, h2, hinv_sqrt,
        show 1 / (N : ℝ) ^ (ε / 2) + 1 / (N : ℝ) ^ (ε / 2) = 2 / (N : ℝ) ^ (ε / 2) by ring]
    have hEg_le : Real.sqrt (Λ (zg q).im / ((N : ℝ) * (zg q).im)) ≤ 1 / (N : ℝ) ^ (ε / 2) := by
      refine (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
        (hΛ (zg q).im ⟨hzg_b.2.1, hzg_b.2.2⟩).2 (by positivity))).trans ?_
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one]; exact hinv_sqrt
    have hΦg_le : Φgrid q ≤ 3 * optPhiConst c₁ c₂ c₃ * (N : ℝ) ^ (τ₁ - ε / 2) := by
      dsimp only [Φgrid]
      calc optPhiConst c₁ c₂ c₃ * ((N : ℝ) * (L * (K' : ℝ))) *
            (localLawControl N (zg q) + Real.sqrt (Λ (zg q).im / ((N : ℝ) * (zg q).im)))
          ≤ optPhiConst c₁ c₂ c₃ * (N : ℝ) ^ τ₁ * (3 / (N : ℝ) ^ (ε / 2)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hNB_le (by linarith))
              (by linarith only [hΨg_le, hEg_le,
                show 2 / (N : ℝ) ^ (ε / 2) + 1 / (N : ℝ) ^ (ε / 2) = 3 / (N : ℝ) ^ (ε / 2) by ring])
              (by positivity) (by positivity)
        _ = 3 * optPhiConst c₁ c₂ c₃ * (N : ℝ) ^ (τ₁ - ε / 2) := by
            rw [Real.rpow_sub hN_pos]; ring
    have hsmall : 8 * ((2 * (p : ℝ)) + 1) * Φgrid q ≤ optDiagMin c₁ c₂ := by
      have h1 : 24 * ((2 * (p : ℝ)) + 1) * optPhiConst c₁ c₂ c₃ ≤
          optDiagMin c₁ c₂ * (N : ℝ) ^ (ε / 2 - τ₁) := by
        have := (div_le_iff₀ hcm_pos).mp hsmall_N; linarith only [this]
      have h2 : (N : ℝ) ^ (τ₁ - ε / 2) * (N : ℝ) ^ (ε / 2 - τ₁) = 1 := by
        rw [← Real.rpow_add hN_pos, show τ₁ - ε / 2 + (ε / 2 - τ₁) = 0 by ring, Real.rpow_zero]
      calc 8 * ((2 * (p : ℝ)) + 1) * Φgrid q
          ≤ (24 * ((2 * (p : ℝ)) + 1) * optPhiConst c₁ c₂ c₃) * (N : ℝ) ^ (τ₁ - ε / 2) := by
            have := mul_le_mul_of_nonneg_left hΦg_le (by positivity : 0 ≤ 8 * ((2 * (p : ℝ)) + 1))
            linarith only [this]
        _ ≤ (optDiagMin c₁ c₂ * (N : ℝ) ^ (ε / 2 - τ₁)) * (N : ℝ) ^ (τ₁ - ε / 2) :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hN_pos.le _)
        _ = optDiagMin c₁ c₂ := by rw [mul_assoc, mul_comm ((N : ℝ) ^ (ε / 2 - τ₁)), h2, mul_one]
    have hΦ_lower : (N : ℝ)⁻¹ ≤ optZMax c₁ c₂ ^ 2 * Φgrid q ^ 2 := by
      have hΨ_le_Φ : localLawControl N (zg q) ≤ Φgrid q := by
        dsimp only [Φgrid]
        calc localLawControl N (zg q) = 1 * 1 * localLawControl N (zg q) := by ring
          _ ≤ optPhiConst c₁ c₂ c₃ * ((N : ℝ) * (L * (K' : ℝ))) *
                (localLawControl N (zg q) + Real.sqrt (Λ (zg q).im / ((N : ℝ) * (zg q).im))) :=
              mul_le_mul (mul_le_mul hΦC_ge1 hNB_ge zero_le_one (by linarith))
                (le_add_of_nonneg_right (Real.sqrt_nonneg _)) hΨg_pos.le (by positivity)
      exact (inv_le_sq_mul_localLawControl_sq hN1 hzg_pos).trans ((mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) ((add_comm (‖zg q‖) 1).symm ▸ (hzg_bd q).1) 2)
        (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hΨg_pos.le hΨ_le_Φ 2) (sq_nonneg _)))
    exact ⟨hΦg_pos, hsmall, hΦ_lower⟩
  have hgood_all : ∀ x ∈ Ω_in, ∀ q : ι,
      (∀ u : Fin N, optDiagMin c₁ c₂ ≤ ‖(symMatrixOfUpper x - zg q • 1)⁻¹ u u‖) ∧
      (∀ u : Fin N, ‖wignerQuadFluct (symMatrixOfUpper x)
        (fun i j ↦ ∫ r, r ^ 2 ∂(ν (upperIdx i j))) (zg q) u‖ ≤ Φgrid q) ∧
      (∀ u v : Fin N, u ≠ v → ‖(symMatrixOfUpper x - zg q • 1)⁻¹ u v‖ ≤ Φgrid q) := by
    intro x hx q
    have hzg_b := optGridPt_bounds hN1 hη_le q.1 q.2
    have hpt := hΩ_bd x hx (zg q) hzg_b.1 hzg_b.2.1 hzg_b.2.2
    have hest := opt_grid_point_estimates hN3 ν hc₁ hc₂ hc₃ hN_ge hc₃_le hS_lo hS_le hrow
      hη_lo hη_le hL_nn hNB_ge hBη (hΩ_sub hx) q.1 q.2
      (hΛ (zg q).im ⟨hzg_b.2.1, hzg_b.2.2⟩).1 (hΛ (zg q).im ⟨hzg_b.2.1, hzg_b.2.2⟩).2
      hpt.1 hpt.2
    exact ⟨hest.1, hest.2.1, hest.2.2.2.2.1⟩
  obtain ⟨Ω_out, hΩ_out_meas, hΩ_out_sub, hΩ_out_prob, hΩ_out_fluct⟩ :=
    hN_grid_step N (by omega) zg ν hν' hmean hK'_le1 hcard hzg_bd Φgrid Ω_in
      hΩ_meas (by simpa only [hp_eq] using hΩ_prob) (by simpa only [hp_eq] using hΦ_props)
      hgood_all
  exact ⟨Ω_out, hΩ_out_meas, hΩ_out_sub, hΩ_out_prob, fun x hx a b ↦ hΩ_out_fluct x hx (a, b)⟩

/-- `k`-step backward bootstrap induction on the averaged local-law exponent
`optBootstrapExp k = 1 - (3 / 4) * (1 / 2) ^ k`. -/
theorem optimal_bootstrap_induction {c₁ c₂ c₃ ε τ₁ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃) (hε_pos : 0 < ε)
    (hε_le1 : ε ≤ 1) (hτ_pos : 0 < τ₁) (hτ_le : 7 * τ₁ < ε) (k : ℕ) :
    ∀ D : ℝ, 0 < D →
      ∃ N₀ : ℕ, ∀ (N : ℕ), N₀ ≤ N →
        ∀ (ν : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
          [∀ e, IsProbabilityMeasure (ν e)] {K : ℝ≥0},
          (∀ e, HasSubgaussianMGF id K (ν e)) →
          (∀ e, ∫ r, r ∂(ν e) = 0) →
          (∀ i j : Fin N, i ≠ j →
            c₁ / (N : ℝ) ≤ ∫ r, r ^ 2 ∂(ν (upperIdx i j))) →
          (∀ i j : Fin N, ∫ r, r ^ 2 ∂(ν (upperIdx i j)) ≤ c₂ / (N : ℝ)) →
          (∀ i : Fin N,
            |∑ j : Fin N, (∫ r, r ^ 2 ∂(ν (upperIdx i j))) - 1| ≤ c₃ / (N : ℝ)) →
          (N : ℝ) * (K : ℝ) ≤ (N : ℝ) ^ (τ₁ / 2) →
          let K' : ℝ≥0 := max K ⟨(N : ℝ)⁻¹, inv_nonneg.mpr (Nat.cast_nonneg N)⟩
          let η_min : ℝ := (N : ℝ) ^ (-(1 : ℝ) + ε)
          let η_max : ℝ := localLawEtaMax c₁ c₂
          let L : ℝ := (N : ℝ) ^ (τ₁ / 2)
          ∃ Ω_k : Set ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ),
            MeasurableSet Ω_k ∧
            Ω_k ⊆ weakLocalLawEvent N ν K' η_max η_min L ∧
            (Measure.pi ν).real Ω_kᶜ ≤ (N : ℝ) ^ (-D) ∧
            ∀ x ∈ Ω_k, ∀ z : ℂ, |z.re| ≤ 5 → η_min ≤ z.im → z.im ≤ η_max →
              (∀ i : Fin N, ‖(symMatrixOfUpper x - z • 1)⁻¹ i i -
                  resolventTransform (TauCeti.Probability.semicircleReal 0 1) z‖ ≤
                min (optDiagMin c₁ c₂) (28 * (1 + 4 * c₂ / c₁))⁻¹) ∧
              ‖(N : ℂ)⁻¹ * ∑ i : Fin N, (symMatrixOfUpper x - z • 1)⁻¹ i i -
                  resolventTransform (TauCeti.Probability.semicircleReal 0 1) z‖ ≤
                optBootstrapEnv N (7 * τ₁) k z.im := by
  have hc₂_pos : 0 < c₂ := lt_of_lt_of_le hc₁ hc₂
  set η_max : ℝ := localLawEtaMax c₁ c₂
  have hηmax_ge4 : (4 : ℝ) ≤ η_max := by
    dsimp only [η_max]; rw [localLawEtaMax_def]
    linarith [le_max_left (4000 : ℝ) (120 * (1 + 4 * c₂ / c₁))]
  have hηmax_pos : 0 < η_max := by linarith
  have hτ_le2 : 2 * τ₁ < ε := by linarith only [hτ_pos, hτ_le]
  induction k with
  | zero =>
    intro D hD_pos
    set C_res : ℝ := localLawResConst c₁ c₂ c₃
    set C_diag : ℝ := localLawDiagConst c₁ c₂ c₃
    set Λ₀ : ℝ := localLawLambdaCap c₁ c₂
    set c_cap : ℝ := min (optDiagMin c₁ c₂) (28 * (1 + 4 * c₂ / c₁))⁻¹
    have hCres_ge1 : 1 ≤ C_res := by
      dsimp only [C_res]; rw [localLawResConst_def, localLawDiagConst_def, localLawErrorConst_def]
      have h1 : 0 ≤ Real.sqrt (localLawEtaMax c₁ c₂) := Real.sqrt_nonneg _
      have h2 : 0 ≤ c₂ * localLawEtaMax c₁ c₂ := mul_nonneg hc₂_pos.le hηmax_pos.le
      have h3 : 0 ≤ (1 + 4 * c₂ / c₁) * (c₃ * localLawEtaMax c₁ c₂) := by positivity
      have h4 : 0 ≤ (1 + 4 * c₂ / c₁) *
          (Real.sqrt (localLawEtaMax c₁ c₂) + 2 + 8 * c₂ + 2 * c₂ * localLawEtaMax c₁ c₂) := by
        change 0 ≤ (1 + 4 * c₂ / c₁) *
          (Real.sqrt η_max + 2 + 8 * c₂ + 2 * c₂ * η_max)
        positivity
      linarith [mul_nonneg hc₃ hηmax_pos.le]
    have hCdiag_nn : 0 ≤ C_diag := by
      dsimp only [C_diag]; rw [localLawDiagConst_def, localLawErrorConst_def]; positivity
    have hΛ₀_pos : 0 < Λ₀ := by
      dsimp only [Λ₀]; rw [localLawLambdaCap_def]; exact lt_min (by norm_num) (by positivity)
    have hcap_pos : 0 < c_cap := lt_min (optDiagMin_pos c₁ c₂) (by positivity)
    set δ_cap : ℝ := min (Λ₀ / 4) (c_cap / 2)
    have hδ_pos : 0 < δ_cap := lt_min (by linarith) (by linarith)
    obtain ⟨N_exp, hN_exp⟩ := exists_nat_exp_neg_rpow_le (σ := τ₁ / 2) (c := 64)
      (by positivity) (by norm_num) (by positivity : 0 ≤ 48 * (η_max + 2)) (13 + D)
    obtain ⟨N_L, hN_L⟩ := exists_nat_le_rpow (σ := τ₁ / 2) (by positivity) 64
    obtain ⟨N_Bη, hN_Bη⟩ := exists_nat_le_rpow (σ := ε - τ₁) (by linarith) 4
    obtain ⟨N_rad, hN_rad⟩ := exists_nat_le_rpow (σ := 5 * τ₁ / 4) (by positivity)
      (6 * Real.sqrt C_res)
    obtain ⟨N_U, hN_U⟩ := exists_nat_le_rpow (σ := ε / 2 - τ₁) (by linarith) (C_diag / δ_cap)
    obtain ⟨N_R, hN_R⟩ := exists_nat_le_rpow (σ := (ε - 7 * τ₁) / 4) (by linarith) δ_cap⁻¹
    obtain ⟨N_Δc, hN_Δc⟩ := exists_nat_le_rpow (σ := (3 : ℝ)) (by norm_num) (8 / Λ₀)
    obtain ⟨N_Δr, hN_Δr⟩ := exists_nat_le_rpow (σ := (11 / 4 : ℝ)) (by norm_num)
      (4 * η_max ^ (1 / 4 : ℝ))
    refine ⟨max (optAlgThreshold c₁ c₂ c₃) (max N_exp (max N_L (max N_Bη
      (max N_rad (max N_U (max N_R (max N_Δc N_Δr))))))), fun N hN ↦ ?_⟩
    obtain ⟨hN3, hN_ge, hc₃_le, _⟩ := opt_alg_bounds ((le_max_left _ _).trans hN)
    have hN2 : 2 ≤ N := by omega
    have hN1 : 1 ≤ N := by omega
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have hexp_N := hN_exp N (by omega)
    have hL_64 := hN_L N (by omega)
    have hBη_N := hN_Bη N (by omega)
    have hrad_N := hN_rad N (by omega)
    have hU_N := hN_U N (by omega)
    have hR_N := hN_R N (by omega)
    have hΔc_N := hN_Δc N (by omega)
    have hΔr_N := hN_Δr N (by omega)
    intro ν _ K hν hmean hS_lo hS_le hrow hNK K' η_min η_max' L
    obtain ⟨_, hη_le, hη_pos, hL_ge1, hK'_pos, _, hNB_ge, hNB_le, hBη⟩ :=
      opt_scale_bounds hc₁ hc₂ hN1 hε_le1 hτ_pos hτ_le2 hNK hBη_N
    have hL_nn : 0 ≤ L := by linarith only [hL_ge1]
    have hν' : ∀ e, HasSubgaussianMGF id K' (ν e) := fun e ↦
      hasSubgaussianMGF_of_le (hν e) (le_max_left _ _)
    have hNη_min : (N : ℝ) * η_min = (N : ℝ) ^ ε := by
      dsimp only [η_min]; rw [mul_comm, ← Real.rpow_add_one hN_pos.ne']; congr 1; ring
    have h6R_le : ∀ η : ℝ, η_min ≤ η →
        6 * weakLocalLawRadius c₁ c₂ c₃ N (L * (K' : ℝ)) η ≤
          optBootstrapEnv N (7 * τ₁) 0 η := by
      intro η hη
      have hNη_pos : 0 < (N : ℝ) * η := mul_pos hN_pos (lt_of_lt_of_le hη_pos hη)
      rw [weakLocalLawRadius_def, optBootstrapEnv_def, optBootstrapExp_zero]
      have hnum : 6 * Real.sqrt (C_res * ((N : ℝ) * (L * (K' : ℝ)))) ≤ (N : ℝ) ^ (7 * τ₁ / 4) := by
        rw [Real.sqrt_mul (by linarith)]
        have hsqrtNB : Real.sqrt ((N : ℝ) * (L * (K' : ℝ))) ≤ (N : ℝ) ^ (τ₁ / 2) := by
          refine (Real.sqrt_le_sqrt hNB_le).trans_eq ?_
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN_pos.le]; congr 1; ring
        calc 6 * (Real.sqrt C_res * Real.sqrt ((N : ℝ) * (L * (K' : ℝ))))
            = (6 * Real.sqrt C_res) * Real.sqrt ((N : ℝ) * (L * (K' : ℝ))) := by ring
          _ ≤ (N : ℝ) ^ (5 * τ₁ / 4) * (N : ℝ) ^ (τ₁ / 2) :=
              mul_le_mul hrad_N hsqrtNB (Real.sqrt_nonneg _) (by positivity)
          _ = (N : ℝ) ^ (7 * τ₁ / 4) := by rw [← Real.rpow_add hN_pos]; congr 1; ring
      have hden : Real.sqrt (Real.sqrt ((N : ℝ) * η)) = ((N : ℝ) * η) ^ (1 / 4 : ℝ) := by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hNη_pos.le]; congr 1; norm_num
      have hrhs : ((N : ℝ) ^ (7 * τ₁) / ((N : ℝ) * η)) ^ (1 / 4 : ℝ) =
          (N : ℝ) ^ (7 * τ₁ / 4) / ((N : ℝ) * η) ^ (1 / 4 : ℝ) := by
        rw [Real.div_rpow (Real.rpow_nonneg hN_pos.le _) hNη_pos.le,
          ← Real.rpow_mul hN_pos.le]; congr 2; ring
      rw [Real.sqrt_div (by positivity), hden, hrhs, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hnum (Real.rpow_nonneg hNη_pos.le _)
    have hU_le_δ : C_diag * ((N : ℝ) * (L * (K' : ℝ))) / Real.sqrt ((N : ℝ) * η_min) ≤ δ_cap := by
      have hsq : Real.sqrt ((N : ℝ) * η_min) = (N : ℝ) ^ (ε / 2) := by
        rw [hNη_min, Real.sqrt_eq_rpow, ← Real.rpow_mul hN_pos.le]; congr 1; ring
      rw [hsq, div_le_iff₀ (Real.rpow_pos_of_pos hN_pos _)]
      have h1 : C_diag ≤ δ_cap * (N : ℝ) ^ (ε / 2 - τ₁) := by
        have := (div_le_iff₀ hδ_pos).mp hU_N; linarith only [this]
      calc C_diag * ((N : ℝ) * (L * (K' : ℝ)))
          ≤ (δ_cap * (N : ℝ) ^ (ε / 2 - τ₁)) * (N : ℝ) ^ τ₁ :=
            mul_le_mul h1 hNB_le (by positivity) (by positivity)
        _ = δ_cap * (N : ℝ) ^ (ε / 2) := by
            rw [mul_assoc, ← Real.rpow_add hN_pos]; congr 2; ring
    have hEnv_le_δ : optBootstrapEnv N (7 * τ₁) 0 η_min ≤ δ_cap := by
      rw [optBootstrapEnv_def, optBootstrapExp_zero, hNη_min, ← Real.rpow_sub hN_pos,
        ← Real.rpow_mul hN_pos.le]
      have hinv : (N : ℝ) ^ ((7 * τ₁ - ε) * (1 / 4)) = ((N : ℝ) ^ ((ε - 7 * τ₁) / 4))⁻¹ := by
        rw [← Real.rpow_neg hN_pos.le]; congr 1; ring
      rw [hinv]; simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hδ_pos) hR_N
    have hΔ_le_N3 : 4 / ((N : ℝ) ^ 5 * η_min ^ 2) ≤ 4 / (N : ℝ) ^ 3 := by
      refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
      have h2 : (N : ℝ) ^ 5 * η_min ^ 2 = (N : ℝ) ^ (3 + 2 * ε) := by
        dsimp only [η_min]
        rw [← Real.rpow_natCast (N : ℝ) 5, ← Real.rpow_natCast ((N : ℝ) ^ (-(1 : ℝ) + ε)) 2,
          ← Real.rpow_mul hN_pos.le, ← Real.rpow_add hN_pos]
        congr 1; push_cast; ring
      rw [h2, ← Real.rpow_natCast (N : ℝ) 3]
      exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by push_cast; linarith)
    have hΔ_cap : 4 / ((N : ℝ) ^ 5 * η_min ^ 2) ≤ Λ₀ / 2 := by
      refine hΔ_le_N3.trans ?_
      rw [div_le_div_iff₀ (by positivity) two_pos]
      have h1 : 8 ≤ Λ₀ * (N : ℝ) ^ (3 : ℝ) := by
        have := (div_le_iff₀ hΛ₀_pos).mp hΔc_N; linarith only [this]
      rw [show (N : ℝ) ^ (3 : ℝ) = (N : ℝ) ^ (3 : ℕ) from Real.rpow_natCast _ 3] at h1
      linarith only [h1]
    have hΔ_rad : 4 / ((N : ℝ) ^ 5 * η_min ^ 2) ≤
        weakLocalLawRadius c₁ c₂ c₃ N (L * (K' : ℝ)) η_max := by
      refine hΔ_le_N3.trans ?_
      rw [weakLocalLawRadius_def]
      have hlb : ((N : ℝ) * η_max) ^ (-(1 / 4 : ℝ)) ≤
          Real.sqrt (C_res * ((N : ℝ) * (L * (K' : ℝ))) / Real.sqrt ((N : ℝ) * η_max)) := by
        have hnum_ge1 : 1 ≤ C_res * ((N : ℝ) * (L * (K' : ℝ))) :=
          one_le_mul_of_one_le_of_one_le hCres_ge1 hNB_ge
        calc ((N : ℝ) * η_max) ^ (-(1 / 4 : ℝ))
            = Real.sqrt (1 / Real.sqrt ((N : ℝ) * η_max)) := by
              rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_eq_rpow,
                Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
                Real.rpow_neg (by positivity), one_div]; norm_num
          _ ≤ Real.sqrt (C_res * ((N : ℝ) * (L * (K' : ℝ))) / Real.sqrt ((N : ℝ) * η_max)) :=
              Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hnum_ge1 (Real.sqrt_nonneg _))
      refine le_trans ?_ hlb
      rw [Real.mul_rpow hN_pos.le hηmax_pos.le, ← Real.rpow_natCast (N : ℝ) 3,
        div_le_iff₀ (Real.rpow_pos_of_pos hN_pos _)]
      have hmul : (N : ℝ) ^ (-(1 / 4 : ℝ)) * (N : ℝ) ^ ((3 : ℕ) : ℝ) = (N : ℝ) ^ (11 / 4 : ℝ) := by
        rw [← Real.rpow_add hN_pos]; congr 1; push_cast; ring
      have hη_inv : η_max ^ (-(1 / 4 : ℝ)) * η_max ^ (1 / 4 : ℝ) = 1 := by
        rw [← Real.rpow_add hηmax_pos, neg_add_cancel, Real.rpow_zero]
      have hle := mul_le_mul_of_nonneg_left hΔr_N (Real.rpow_nonneg hηmax_pos.le (-(1 / 4 : ℝ)))
      calc (4 : ℝ) = η_max ^ (-(1 / 4 : ℝ)) * (4 * η_max ^ (1 / 4 : ℝ)) := by
            rw [mul_left_comm, hη_inv, mul_one]
        _ ≤ η_max ^ (-(1 / 4 : ℝ)) * (N : ℝ) ^ (11 / 4 : ℝ) := hle
        _ = (N : ℝ) ^ (-(1 / 4 : ℝ)) * η_max ^ (-(1 / 4 : ℝ)) *
              (N : ℝ) ^ ((3 : ℕ) : ℝ) := by rw [← hmul]; ring
    refine ⟨weakLocalLawEvent N ν K' η_max η_min L,
      measurableSet_weakLocalLawEvent ν K' hη_pos, Subset.rfl, ?_,
      fun x hx z hre him_lo him_hi ↦ ?_⟩
    · have hprob := measureReal_weakLocalLawEvent_compl_le hN2 ν hK'_pos hν' hη_pos
        (by linarith : 1 ≤ η_max) hL_64
      have hrew : 48 * (η_max + 2) * (N : ℝ) ^ 13 * Real.exp (-(L / 64)) =
          (48 * (η_max + 2) * (N : ℝ) ^ (13 + D) * Real.exp (-((N : ℝ) ^ (τ₁ / 2) / 64))) *
            (N : ℝ) ^ (-D) := by
        dsimp only [L]
        have hc : (N : ℝ) ^ D * (N : ℝ) ^ (-D) = 1 := by
          rw [← Real.rpow_add hN_pos, add_neg_cancel, Real.rpow_zero]
        rw [show (N : ℝ) ^ (13 : ℕ) = (N : ℝ) ^ (13 : ℝ) from (Real.rpow_natCast _ 13).symm,
          Real.rpow_add hN_pos]
        calc 48 * (η_max + 2) * (N : ℝ) ^ (13 : ℝ) * Real.exp (-((N : ℝ) ^ (τ₁ / 2) / 64))
            = 48 * (η_max + 2) * (N : ℝ) ^ (13 : ℝ) *
                Real.exp (-((N : ℝ) ^ (τ₁ / 2) / 64)) * ((N : ℝ) ^ D * (N : ℝ) ^ (-D)) := by
              rw [hc, mul_one]
          _ = 48 * (η_max + 2) * ((N : ℝ) ^ (13 : ℝ) * (N : ℝ) ^ D) *
                Real.exp (-((N : ℝ) ^ (τ₁ / 2) / 64)) * (N : ℝ) ^ (-D) := by ring
      exact hprob.trans <| hrew ▸ (mul_le_mul_of_nonneg_right hexp_N
        (Real.rpow_nonneg hN_pos.le _)).trans (by rw [one_mul])
    · have hR_small : 5 * weakLocalLawRadius c₁ c₂ c₃ N (L * (K' : ℝ)) η_min ≤ Λ₀ / 4 := by
        have hR_nn : 0 ≤ weakLocalLawRadius c₁ c₂ c₃ N (L * (K' : ℝ)) η_min := by
          rw [weakLocalLawRadius_def]; exact Real.sqrt_nonneg _
        linarith only [h6R_le η_min le_rfl, hEnv_le_δ, min_le_left (Λ₀ / 4) (c_cap / 2), hR_nn]
      have hre2N : |z.re| ≤ 2 * (N : ℝ) :=
        hre.trans (by linarith [show (3 : ℝ) ≤ N by exact_mod_cast hN3])
      have hweak := weak_local_semicircle_law_on_event hN2 ν hc₁ hc₂ hc₃ hN_ge hc₃_le hS_lo
        hS_le hrow hη_pos hη_le hL_nn hNB_ge hBη (hU_le_δ.trans (min_le_left _ _)) hR_small
        hΔ_cap hΔ_rad hx hre2N him_lo him_hi
      have h6Rz := h6R_le z.im him_lo
      refine ⟨fun i ↦ ?_, hweak.2.1.trans h6Rz⟩
      have hU_mono : C_diag * ((N : ℝ) * (L * (K' : ℝ))) / Real.sqrt ((N : ℝ) * z.im) ≤ δ_cap :=
        (div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (by positivity))
          (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left him_lo hN_pos.le))).trans hU_le_δ
      have hEnv_mono : optBootstrapEnv N (7 * τ₁) 0 z.im ≤ δ_cap :=
        ((optBootstrapEnv_props hN1 (by linarith : 7 * τ₁ ≤ ε) 0).2.2
          ⟨le_rfl, hη_le⟩ ⟨him_lo, him_hi⟩ him_lo).trans hEnv_le_δ
      linarith only [hweak.1 i, hU_mono, h6Rz, hEnv_mono, min_le_right (Λ₀ / 4) (c_cap / 2)]
  | succ k ih =>
    intro D hD_pos
    let p : ℕ := ⌈(D + 9) / (4 * τ₁)⌉₊ + 1
    let D_in : ℝ := max (D + 1) (104 * (p : ℝ) ^ 2 + 20 * (p : ℝ) + 1)
    have hD_in_pos : 0 < D_in := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    obtain ⟨N_ih, hN_ih⟩ := ih D_in hD_in_pos
    obtain ⟨N_step, hN_step⟩ :=
      optimal_bootstrap_step hc₁ hc₂ hc₃ hε_pos hε_le1 hτ_pos hτ_le2 (D_out := D)
    obtain ⟨N_CA, hN_CA⟩ := exists_nat_le_rpow hτ_pos (40 * optResAConst c₁ c₂ c₃)
    obtain ⟨N_CE, hN_CE⟩ := exists_nat_le_rpow (by positivity : 0 < τ₁ / 2)
      (20 * Real.sqrt (optResEConst c₁ c₂ c₃))
    obtain ⟨N_Bη, hN_Bη⟩ := exists_nat_le_rpow (by linarith : 0 < ε - τ₁) 4
    refine ⟨max (optAlgThreshold c₁ c₂ c₃)
      (max N_ih (max N_step (max N_CA (max N_CE N_Bη)))), fun N hN ↦ ?_⟩
    obtain ⟨hN3, hN_ge, hc₃_le, hηmax_leN⟩ := opt_alg_bounds ((le_max_left _ _).trans hN)
    have hN1 : 1 ≤ N := by omega
    have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have hih_N := hN_ih N (by omega); have hstep_N := hN_step N (by omega)
    have hCA_N := hN_CA N (by omega); have hCE_N := hN_CE N (by omega)
    have hBη_N := hN_Bη N (by omega)
    intro ν _ K hν hmean hS_lo hS_le hrow hNK K' η_min η_max' L
    obtain ⟨Ω_in, hΩ_meas, hΩ_sub, hΩ_prob, hΩ_bd⟩ :=
      hih_N ν hν hmean hS_lo hS_le hrow hNK
    have hprops :=
      optBootstrapEnv_props (η_max := η_max) hN1 (by linarith : 7 * τ₁ ≤ ε) k
    obtain ⟨Ω_out, hΩ_out_meas, hΩ_out_sub, hΩ_out_prob, hΩ_out_fluct⟩ :=
      hstep_N ν hν hmean hS_lo hS_le hrow hNK (optBootstrapEnv N (7 * τ₁) k)
        (fun η hη ↦ ⟨hprops.1 η hη, hprops.2.1 η hη⟩)
        Ω_in hΩ_meas hΩ_sub hΩ_prob hΩ_bd
    obtain ⟨hη_lo, hη_le, _, hL_ge1, _, _, hNB_ge, hNB_le, hBη⟩ :=
      opt_scale_bounds hc₁ hc₂ hN1 hε_le1 hτ_pos hτ_le2 hNK hBη_N
    have hL_nn : 0 ≤ L := by linarith only [hL_ge1]
    have hNB_le_γ : (N : ℝ) * (L * (K' : ℝ)) ≤ (N : ℝ) ^ (2 * τ₁) :=
      hNB_le.trans (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith))
    refine ⟨Ω_out, hΩ_out_meas, hΩ_out_sub.trans hΩ_sub, hΩ_out_prob,
      fun x hx z hre him_lo him_hi ↦ ?_⟩
    have hx_in : x ∈ Ω_in := hΩ_out_sub hx
    have hstep := opt_step_of_grid_fluct hN3 ν hc₁ hc₂ hc₃ hN_ge hc₃_le hS_lo hS_le hrow
      hη_lo hη_le hηmax_leN hL_nn hNB_ge hNB_le_γ hBη (optBootstrapEnv N (7 * τ₁) k)
      hprops.1 hprops.2.1 hprops.2.2 (hΩ_sub hx_in)
      (fun w hw1 hw2 hw3 ↦ (hΩ_bd x hx_in w hw1 hw2 hw3).1)
      (fun w hw1 hw2 hw3 ↦ (hΩ_bd x hx_in w hw1 hw2 hw3).2)
      (hΩ_out_fluct x hx) z hre him_lo him_hi
    have hadv := opt_env_advance hN1 hc₁ hc₂ hc₃
      (by linarith : 7 * τ₁ ≤ ε) him_lo hCA_N hCE_N k
    exact ⟨(hΩ_bd x hx_in z hre him_lo him_hi).1, hstep.2.1.trans hadv⟩

end BootstrapInduction

/-! ### 3. Optimal local semicircle law on `Measure.pi ν` and general Wigner ensembles -/

section OptimalLawMain

/-- **Optimal Entrywise and Averaged Local Semicircle Law (`Measure.pi ν`)**:
for any independent real symmetric ensemble with sub-Gaussian variance proxy
`N * K ≤ C_K * N ^ σ` (`σ < min (min τ ε) 1 / 40`) and generalized Wigner variance profile
`(c₁, c₂, c₃)`, there exists a measurable good event `Ω_opt` with
`(Measure.pi ν).real Ω_optᶜ ≤ N^{-D}` on which the optimal averaged bound `N^τ / (N Im z)`,
entrywise diagonal and off-diagonal bounds `N^τ Ψ`, sharp quadratic residual `((N^τ / 20) Ψ^2)`,
and vertical IVT branch selection hold uniformly over `[-5, 5] × [N^{-1 + ε}, η_max]`. -/
theorem optimal_local_semicircle_law_pi {c₁ c₂ c₃ ε τ D C_K σ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hε_pos : 0 < ε) (hε_le1 : ε ≤ 1) (hτ_pos : 0 < τ) (hD_pos : 0 < D)
    (hσ : σ < min (min τ ε) 1 / 40) :
    ∃ N₀ : ℕ, ∀ (N : ℕ), N₀ ≤ N →
      ∀ (ν : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
        [∀ e, IsProbabilityMeasure (ν e)] {K : ℝ≥0},
        (∀ e, HasSubgaussianMGF id K (ν e)) →
        (∀ e, ∫ r, r ∂(ν e) = 0) →
        (∀ i j : Fin N, i ≠ j → c₁ / (N : ℝ) ≤ ∫ r, r ^ 2 ∂(ν (upperIdx i j))) →
        (∀ i j : Fin N, ∫ r, r ^ 2 ∂(ν (upperIdx i j)) ≤ c₂ / (N : ℝ)) →
        (∀ i : Fin N,
          |∑ j : Fin N, (∫ r, r ^ 2 ∂(ν (upperIdx i j))) - 1| ≤ c₃ / (N : ℝ)) →
        (N : ℝ) * (K : ℝ) ≤ C_K * (N : ℝ) ^ σ →
        let η_min : ℝ := (N : ℝ) ^ (-(1 : ℝ) + ε)
        let η_max : ℝ := localLawEtaMax c₁ c₂
        ∃ Ω_opt : Set ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ),
          MeasurableSet Ω_opt ∧
          (Measure.pi ν).real Ω_optᶜ ≤ (N : ℝ) ^ (-D) ∧
          ∀ x ∈ Ω_opt, ∀ z : ℂ, |z.re| ≤ 5 → η_min ≤ z.im → z.im ≤ η_max →
            let A := symMatrixOfUpper x
            let mN : ℂ := (N : ℂ)⁻¹ * ∑ i : Fin N, (A - z • 1)⁻¹ i i
            let Ψ : ℝ := localLawControl N z
            ‖mN - resolventTransform (TauCeti.Probability.semicircleReal 0 1) z‖ ≤
              (N : ℝ) ^ τ / ((N : ℝ) * z.im) ∧
            (∀ i : Fin N, ‖(A - z • 1)⁻¹ i i -
              resolventTransform (TauCeti.Probability.semicircleReal 0 1) z‖ ≤
                (N : ℝ) ^ τ * Ψ) ∧
            (∀ i j : Fin N, i ≠ j → ‖(A - z • 1)⁻¹ i j‖ ≤ (N : ℝ) ^ τ * Ψ) ∧
            ‖semicircleResidual 0 1 z mN‖ ≤ ((N : ℝ) ^ τ / 20) * Ψ ^ 2 ∧
            (4 * Real.sqrt ((N : ℝ) ^ τ) * Ψ ≤ ‖semicircleStabilityDenom 0 1 z‖ →
              ‖mN - resolventTransform (TauCeti.Probability.semicircleReal 0 1) z‖ ≤
                ‖semicircleStabilityDenom 0 1 z‖ / 2) := by
  set τ₁ : ℝ := min (min τ ε) 1 / 20
  have hτ₁_pos : 0 < τ₁ := by dsimp only [τ₁]; positivity
  have hτ₁_le_τ : 20 * τ₁ ≤ τ := by
    dsimp only [τ₁]; linarith [min_le_left (min τ ε) 1, min_le_left τ ε]
  have hτ₁_le_ε : 16 * τ₁ ≤ ε := by
    dsimp only [τ₁]; linarith [min_le_left (min τ ε) 1, min_le_right τ ε]
  have hτ₁_lt7 : 7 * τ₁ < ε := by linarith only [hτ₁_pos, hτ₁_le_ε]
  have hτ₁_lt2 : 2 * τ₁ < ε := by linarith only [hτ₁_pos, hτ₁_le_ε]
  have hσ_lt : σ < τ₁ / 2 := by dsimp only [τ₁]; linarith only [hσ]
  let K_steps : ℕ := ⌈(1 : ℝ) / τ₁⌉₊ + 1
  have hα_gap : 1 - optBootstrapExp K_steps ≤ τ₁ := by
    rw [optBootstrapExp_def, sub_sub_cancel]
    have h1 : (1 : ℝ) / τ₁ ≤ (K_steps : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    have h2 : (K_steps : ℝ) ≤ (2 : ℝ) ^ K_steps := by
      exact_mod_cast (Nat.lt_two_pow_self (n := K_steps)).le
    have h3 : ((2 : ℝ) ^ K_steps)⁻¹ ≤ τ₁ := by
      have := (div_le_iff₀ hτ₁_pos).mp (h1.trans h2)
      rw [inv_eq_one_div, div_le_iff₀ (by positivity)]; linarith only [this]
    rw [one_div, inv_pow]; linarith only [h3, show (0 : ℝ) ≤ ((2 : ℝ) ^ K_steps)⁻¹ by positivity]
  let p : ℕ := ⌈(D + 9) / (4 * τ₁)⌉₊ + 1
  let D_in : ℝ := max (D + 1) (104 * (p : ℝ) ^ 2 + 20 * (p : ℝ) + 1)
  have hD_in_pos : 0 < D_in := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  obtain ⟨N_ind, hN_ind⟩ := optimal_bootstrap_induction hc₁ hc₂ hc₃ hε_pos hε_le1
    hτ₁_pos hτ₁_lt7 K_steps D_in hD_in_pos
  obtain ⟨N_step, hN_step⟩ :=
    optimal_bootstrap_step hc₁ hc₂ hc₃ hε_pos hε_le1 hτ₁_pos hτ₁_lt2 (D_out := D)
  obtain ⟨N_K, hN_K⟩ := exists_nat_le_rpow (σ := τ₁ / 2 - σ) (by linarith) C_K
  obtain ⟨N_res, hN_res⟩ := exists_nat_le_rpow (σ := τ - 15 * τ₁) (by linarith)
    (20 * (optResAConst c₁ c₂ c₃ + optResEConst c₁ c₂ c₃))
  obtain ⟨N_avg, hN_avg⟩ := exists_nat_le_rpow (σ := τ - 15 / 2 * τ₁) (by linarith)
    (20 * optResAConst c₁ c₂ c₃ + 10 * Real.sqrt (optResEConst c₁ c₂ c₃))
  obtain ⟨N_ent, hN_ent⟩ := exists_nat_le_rpow (σ := τ - 9 * τ₁) (by linarith)
    (2 * optEntryConst c₁ c₂ c₃ + 1)
  obtain ⟨N_ivt, hN_ivt⟩ :=
    exists_nat_le_rpow (σ := τ / 2 - 15 / 2 * τ₁) (by linarith)
      (Real.sqrt (optResAConst c₁ c₂ c₃) + Real.sqrt (optResEConst c₁ c₂ c₃))
  obtain ⟨N_Bη, hN_Bη⟩ := exists_nat_le_rpow (σ := ε - τ₁) (by linarith) 4
  set η_max : ℝ := localLawEtaMax c₁ c₂
  refine ⟨max (optAlgThreshold c₁ c₂ c₃) (max N_ind (max N_step (max N_K
    (max N_res (max N_avg (max N_ent (max N_ivt N_Bη))))))), fun N hN ↦ ?_⟩
  obtain ⟨hN3, hN_ge, hc₃_le, hηmax_leN⟩ := opt_alg_bounds ((le_max_left _ _).trans hN)
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hc₂_pos : 0 < c₂ := lt_of_lt_of_le hc₁ hc₂
  have hind_N := hN_ind N (by omega); have hstep_N := hN_step N (by omega)
  have hK_N := hN_K N (by omega); have hres_N := hN_res N (by omega)
  have havg_N := hN_avg N (by omega); have hent_N := hN_ent N (by omega)
  have hivt_N := hN_ivt N (by omega); have hBη_N := hN_Bη N (by omega)
  intro ν _ K hν hmean hS_lo hS_le hrow hNK η_min η_max'
  have hNK_tau : (N : ℝ) * (K : ℝ) ≤ (N : ℝ) ^ (τ₁ / 2) := by
    calc (N : ℝ) * (K : ℝ) ≤ C_K * (N : ℝ) ^ σ := hNK
      _ ≤ (N : ℝ) ^ (τ₁ / 2 - σ) * (N : ℝ) ^ σ :=
          mul_le_mul_of_nonneg_right hK_N (Real.rpow_nonneg hN_pos.le _)
      _ = (N : ℝ) ^ (τ₁ / 2) := by rw [← Real.rpow_add hN_pos]; congr 1; ring
  let K' : ℝ≥0 := max K ⟨(N : ℝ)⁻¹, inv_nonneg.mpr (Nat.cast_nonneg N)⟩
  let L : ℝ := (N : ℝ) ^ (τ₁ / 2); let γ : ℝ := (N : ℝ) ^ (2 * τ₁)
  obtain ⟨Ω_in, hΩ_meas, hΩ_sub, hΩ_prob, hΩ_bd⟩ := hind_N ν hν hmean hS_lo hS_le hrow hNK_tau
  have hprops := optBootstrapEnv_props (η_max := η_max) hN1 (by linarith : 7 * τ₁ ≤ ε) K_steps
  obtain ⟨Ω_opt, hΩ_opt_meas, hΩ_opt_sub, hΩ_opt_prob, hΩ_opt_fluct⟩ :=
    hstep_N ν hν hmean hS_lo hS_le hrow hNK_tau (optBootstrapEnv N (7 * τ₁) K_steps)
      (fun η hη ↦ ⟨hprops.1 η hη, hprops.2.1 η hη⟩) Ω_in hΩ_meas hΩ_sub hΩ_prob hΩ_bd
  obtain ⟨hη_lo, hη_le, _, hL_ge1, _, _, hNB_ge, hNB_le, hBη⟩ :=
    opt_scale_bounds hc₁ hc₂ hN1 hε_le1 hτ₁_pos hτ₁_lt2 hNK_tau hBη_N
  have hL_nn : 0 ≤ L := by linarith only [hL_ge1]
  have hNB_le_γ : (N : ℝ) * (L * (K' : ℝ)) ≤ γ :=
    hNB_le.trans (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith))
  have hγ3 : γ ^ 3 = (N : ℝ) ^ (6 * τ₁) := by
    dsimp only [γ]; rw [← Real.rpow_natCast ((N : ℝ) ^ (2 * τ₁)) 3, ← Real.rpow_mul hN_pos.le]
    congr 1; push_cast; ring
  have hsqrtγ3 : Real.sqrt (γ ^ 3) = (N : ℝ) ^ (3 * τ₁) := by
    rw [hγ3, Real.sqrt_eq_rpow, ← Real.rpow_mul hN_pos.le]; congr 1; ring
  have hZ_nn := (optZMax_pos c₁ c₂).le
  have hCA_nn : 0 ≤ optResAConst c₁ c₂ c₃ := by
    rw [optResAConst_def, optPhiConst_def, optUConst_def, optRhoConst_def]; positivity
  have hCE_nn : 0 ≤ optResEConst c₁ c₂ c₃ := by
    rw [optResEConst_def, optPhiConst_def, optUConst_def, optRhoConst_def]; positivity
  have hEnt_nn : 0 ≤ optEntryConst c₁ c₂ c₃ := by
    rw [optEntryConst_def, optPhiConst_def, optUConst_def, optRhoConst_def]; positivity
  refine ⟨Ω_opt, hΩ_opt_meas, hΩ_opt_prob, fun x hx z hre him_lo him_hi ↦ ?_⟩
  have hx_in : x ∈ Ω_in := hΩ_opt_sub hx
  have hz_pos : 0 < z.im := lt_of_lt_of_le (Real.rpow_pos_of_pos hN_pos _) him_lo
  have hNη_pos : 0 < (N : ℝ) * z.im := mul_pos hN_pos hz_pos
  have hNη_leN2 : (N : ℝ) * z.im ≤ (N : ℝ) ^ (2 : ℝ) := by
    rw [show (N : ℝ) ^ (2 : ℝ) = (N : ℝ) * (N : ℝ) by
      rw [show (N : ℝ) ^ (2 : ℝ) = (N : ℝ) ^ (2 : ℕ) from Real.rpow_natCast _ 2, sq]]
    exact mul_le_mul_of_nonneg_left (him_hi.trans hηmax_leN) hN_pos.le
  set Ψ : ℝ := localLawControl N z; have hΨ_nn : 0 ≤ Ψ := (localLawControl_pos hN1 hz_pos).le
  have hinv_le_Ψ : ((N : ℝ) * z.im)⁻¹ ≤ Ψ := by
    dsimp only [Ψ]; rw [localLawControl_def]; linarith [Real.sqrt_nonneg
      ((resolventTransform (TauCeti.Probability.semicircleReal 0 1) z).im / ((N : ℝ) * z.im))]
  set α : ℝ := optBootstrapExp K_steps; have hα_b := optBootstrapExp_bounds K_steps
  have hΛ_le :
      optBootstrapEnv N (7 * τ₁) K_steps z.im ≤ (N : ℝ) ^ (9 * τ₁) / ((N : ℝ) * z.im) := by
    rw [optBootstrapEnv_def, Real.div_rpow (Real.rpow_nonneg hN_pos.le _) hNη_pos.le,
      ← Real.rpow_mul hN_pos.le]
    have hnum : (N : ℝ) ^ (7 * τ₁ * α) ≤ (N : ℝ) ^ (7 * τ₁) :=
      Real.rpow_le_rpow_of_exponent_le hN_ge1 (by nlinarith only [hα_b.2, hτ₁_pos])
    have hden_fac : ((N : ℝ) * z.im) ^ (1 - α) ≤ (N : ℝ) ^ (2 * τ₁) := by
      calc ((N : ℝ) * z.im) ^ (1 - α) ≤ ((N : ℝ) ^ (2 : ℝ)) ^ (1 - α) :=
            Real.rpow_le_rpow hNη_pos.le hNη_leN2 (by linarith only [hα_b.2])
        _ = (N : ℝ) ^ (2 * (1 - α)) := by rw [← Real.rpow_mul hN_pos.le]
        _ ≤ (N : ℝ) ^ (2 * τ₁) :=
            Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith only [hα_gap])
    have hsplit : ((N : ℝ) * z.im) ^ α * ((N : ℝ) * z.im) ^ (1 - α) = (N : ℝ) * z.im := by
      rw [← Real.rpow_add hNη_pos, add_sub_cancel, Real.rpow_one]
    calc (N : ℝ) ^ (7 * τ₁ * α) / ((N : ℝ) * z.im) ^ α
        = (N : ℝ) ^ (7 * τ₁ * α) * ((N : ℝ) * z.im) ^ (1 - α) / ((N : ℝ) * z.im) := by
          rw [div_eq_div_iff (Real.rpow_pos_of_pos hNη_pos _).ne' hNη_pos.ne']
          calc (N : ℝ) ^ (7 * τ₁ * α) * ((N : ℝ) * z.im)
              = (N : ℝ) ^ (7 * τ₁ * α) * (((N : ℝ) * z.im) ^ α * ((N : ℝ) * z.im) ^ (1 - α)) := by
                rw [hsplit]
            _ = (N : ℝ) ^ (7 * τ₁ * α) * ((N : ℝ) * z.im) ^ (1 - α) * ((N : ℝ) * z.im) ^ α := by
                ring
      _ ≤ (N : ℝ) ^ (7 * τ₁) * (N : ℝ) ^ (2 * τ₁) / ((N : ℝ) * z.im) :=
          div_le_div_of_nonneg_right (mul_le_mul hnum hden_fac (Real.rpow_nonneg hNη_pos.le _)
            (Real.rpow_nonneg hN_pos.le _)) hNη_pos.le
      _ = (N : ℝ) ^ (9 * τ₁) / ((N : ℝ) * z.im) := by rw [← Real.rpow_add hN_pos]; congr 2; ring
  have hΛ_le_Ψ : optBootstrapEnv N (7 * τ₁) K_steps z.im ≤ (N : ℝ) ^ (9 * τ₁) * Ψ :=
    hΛ_le.trans <| by
      rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hinv_le_Ψ (Real.rpow_nonneg hN_pos.le _)
  set Ez : ℝ := Real.sqrt (optBootstrapEnv N (7 * τ₁) K_steps z.im / ((N : ℝ) * z.im))
  have hEz_le_inv : Ez ≤ (N : ℝ) ^ (9 / 2 * τ₁) / ((N : ℝ) * z.im) := by
    dsimp only [Ez]
    calc Real.sqrt (optBootstrapEnv N (7 * τ₁) K_steps z.im / ((N : ℝ) * z.im))
        ≤ Real.sqrt ((N : ℝ) ^ (9 * τ₁) / ((N : ℝ) * z.im) ^ 2) := by
          rw [sq, ← div_div _ ((N : ℝ) * z.im) ((N : ℝ) * z.im)]
          exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hΛ_le hNη_pos.le)
      _ = (N : ℝ) ^ (9 / 2 * τ₁) / ((N : ℝ) * z.im) := by
          rw [Real.sqrt_div (Real.rpow_nonneg hN_pos.le _), Real.sqrt_sq hNη_pos.le,
            Real.sqrt_eq_rpow, ← Real.rpow_mul hN_pos.le]; congr 2; ring
  have hEz_le_Ψ : Ez ≤ (N : ℝ) ^ (9 / 2 * τ₁) * Ψ :=
    hEz_le_inv.trans <| by
      rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hinv_le_Ψ (Real.rpow_nonneg hN_pos.le _)
  obtain ⟨hres_s, havg_s, hdiag_s, hoff_s, hivt_s⟩ :=
    opt_step_of_grid_fluct hN3 ν hc₁ hc₂ hc₃ hN_ge hc₃_le hS_lo hS_le hrow
      hη_lo hη_le hηmax_leN hL_nn hNB_ge hNB_le_γ hBη (optBootstrapEnv N (7 * τ₁) K_steps)
      hprops.1 hprops.2.1 hprops.2.2 (hΩ_sub hx_in)
      (fun w hw1 hw2 hw3 ↦ (hΩ_bd x hx_in w hw1 hw2 hw3).1)
      (fun w hw1 hw2 hw3 ↦ (hΩ_bd x hx_in w hw1 hw2 hw3).2)
      (hΩ_opt_fluct x hx) z hre him_lo him_hi
  have hN6_le15 : (N : ℝ) ^ (6 * τ₁) ≤ (N : ℝ) ^ (15 * τ₁) :=
    Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
  have hN6_le75 : (N : ℝ) ^ (6 * τ₁) ≤ (N : ℝ) ^ (15 / 2 * τ₁) :=
    Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
  have hN3_le75 : (N : ℝ) ^ (3 * τ₁) ≤ (N : ℝ) ^ (15 / 2 * τ₁) :=
    Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
  have hent_main : optEntryConst c₁ c₂ c₃ * γ * (Ψ + Ez) ≤
      2 * optEntryConst c₁ c₂ c₃ * (N : ℝ) ^ (9 * τ₁) * Ψ := by
    have hpow : (N : ℝ) ^ (2 * τ₁) * (1 + (N : ℝ) ^ (9 / 2 * τ₁)) ≤ 2 * (N : ℝ) ^ (9 * τ₁) := by
      have h1 : (1 : ℝ) ≤ (N : ℝ) ^ (9 / 2 * τ₁) := Real.one_le_rpow hN_ge1 (by positivity)
      calc (N : ℝ) ^ (2 * τ₁) * (1 + (N : ℝ) ^ (9 / 2 * τ₁))
          ≤ (N : ℝ) ^ (2 * τ₁) * (2 * (N : ℝ) ^ (9 / 2 * τ₁)) :=
            mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hN_pos.le _)
        _ = 2 * (N : ℝ) ^ (13 / 2 * τ₁) := by
            rw [mul_left_comm, ← Real.rpow_add hN_pos]; congr 2; ring
        _ ≤ 2 * (N : ℝ) ^ (9 * τ₁) := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)) zero_le_two
    dsimp only [γ]
    calc optEntryConst c₁ c₂ c₃ * (N : ℝ) ^ (2 * τ₁) * (Ψ + Ez)
        ≤ optEntryConst c₁ c₂ c₃ * (N : ℝ) ^ (2 * τ₁) * (Ψ + (N : ℝ) ^ (9 / 2 * τ₁) * Ψ) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl hEz_le_Ψ) (by positivity)
      _ = optEntryConst c₁ c₂ c₃ * ((N : ℝ) ^ (2 * τ₁) * (1 + (N : ℝ) ^ (9 / 2 * τ₁))) * Ψ := by
          ring
      _ ≤ optEntryConst c₁ c₂ c₃ * (2 * (N : ℝ) ^ (9 * τ₁)) * Ψ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hEnt_nn) hΨ_nn
      _ = 2 * optEntryConst c₁ c₂ c₃ * (N : ℝ) ^ (9 * τ₁) * Ψ := by ring
  have hent_coef : (2 * optEntryConst c₁ c₂ c₃ + 1) * (N : ℝ) ^ (9 * τ₁) ≤ (N : ℝ) ^ τ :=
    (mul_le_mul_of_nonneg_right hent_N (Real.rpow_nonneg hN_pos.le _)).trans_eq <| by
      rw [← Real.rpow_add hN_pos]; congr 1; ring
  have hpow3_9 : (N : ℝ) ^ (3 * τ₁) * (N : ℝ) ^ (9 / 2 * τ₁) = (N : ℝ) ^ (15 / 2 * τ₁) := by
    rw [← Real.rpow_add hN_pos]; congr 1; ring
  set cA := optResAConst c₁ c₂ c₃; set cE := optResEConst c₁ c₂ c₃
  refine ⟨?_, fun i ↦ ?_, fun i j hij ↦ ?_, ?_, fun hbranch ↦ ?_⟩
  · refine havg_s.trans ?_
    set Nη := (N : ℝ) * z.im
    have ht1 : 20 * (cA * γ ^ 3) / Nη ≤ 20 * cA * (N : ℝ) ^ (15 / 2 * τ₁) / Nη := by
      rw [hγ3, ← mul_assoc]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hN6_le75 (by positivity)) hNη_pos.le
    have ht2 : 10 * Real.sqrt (cE * γ ^ 3) * Ez ≤
        10 * Real.sqrt cE * (N : ℝ) ^ (15 / 2 * τ₁) / Nη := by
      rw [Real.sqrt_mul hCE_nn, hsqrtγ3]
      calc 10 * (Real.sqrt cE * (N : ℝ) ^ (3 * τ₁)) * Ez
          ≤ 10 * (Real.sqrt cE * (N : ℝ) ^ (3 * τ₁)) * ((N : ℝ) ^ (9 / 2 * τ₁) / Nη) :=
            mul_le_mul_of_nonneg_left hEz_le_inv (by positivity)
        _ = 10 * Real.sqrt cE * ((N : ℝ) ^ (3 * τ₁) * (N : ℝ) ^ (9 / 2 * τ₁)) / Nη := by ring
        _ = 10 * Real.sqrt cE * (N : ℝ) ^ (15 / 2 * τ₁) / Nη := by rw [hpow3_9]
    have hsum : (20 * cA + 10 * Real.sqrt cE) * (N : ℝ) ^ (15 / 2 * τ₁) ≤ (N : ℝ) ^ τ :=
      (mul_le_mul_of_nonneg_right havg_N (Real.rpow_nonneg hN_pos.le _)).trans_eq <| by
        rw [← Real.rpow_add hN_pos]; congr 1; ring
    have hadd : 20 * cA * (N : ℝ) ^ (15 / 2 * τ₁) / Nη +
        10 * Real.sqrt cE * (N : ℝ) ^ (15 / 2 * τ₁) / Nη =
        (20 * cA + 10 * Real.sqrt cE) * (N : ℝ) ^ (15 / 2 * τ₁) / Nη := by ring
    linarith only [ht1, ht2, div_le_div_of_nonneg_right hsum hNη_pos.le, hadd]
  · linarith only [hdiag_s i, hent_main, hΛ_le_Ψ, mul_le_mul_of_nonneg_right hent_coef hΨ_nn]
  · have h4 : 0 ≤ (N : ℝ) ^ (9 * τ₁) * Ψ := mul_nonneg (Real.rpow_nonneg hN_pos.le _) hΨ_nn
    linarith only [hoff_s i j hij, hent_main, mul_le_mul_of_nonneg_right hent_coef hΨ_nn, h4]
  · refine hres_s.trans ?_
    have ht1 : cA * γ ^ 3 * Ψ ^ 2 ≤ cA * (N : ℝ) ^ (15 * τ₁) * Ψ ^ 2 := by
      rw [hγ3]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN6_le15 hCA_nn) (sq_nonneg _)
    have ht2 : (Real.sqrt (cE * γ ^ 3) * Ez) ^ 2 ≤ cE * (N : ℝ) ^ (15 * τ₁) * Ψ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), hγ3]
      have hEz2 : Ez ^ 2 ≤ (N : ℝ) ^ (9 * τ₁) * Ψ ^ 2 := by
        refine (pow_le_pow_left₀ (Real.sqrt_nonneg _) hEz_le_Ψ 2).trans_eq ?_
        rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (9 / 2 * τ₁)) 2, ← Real.rpow_mul hN_pos.le]
        congr 2; push_cast; ring
      have hpow6_9 : (N : ℝ) ^ (6 * τ₁) * (N : ℝ) ^ (9 * τ₁) = (N : ℝ) ^ (15 * τ₁) := by
        rw [← Real.rpow_add hN_pos]; congr 1; ring
      calc cE * (N : ℝ) ^ (6 * τ₁) * Ez ^ 2
          ≤ cE * (N : ℝ) ^ (6 * τ₁) * ((N : ℝ) ^ (9 * τ₁) * Ψ ^ 2) :=
            mul_le_mul_of_nonneg_left hEz2 (by positivity)
        _ = cE * ((N : ℝ) ^ (6 * τ₁) * (N : ℝ) ^ (9 * τ₁)) * Ψ ^ 2 := by ring
        _ = cE * (N : ℝ) ^ (15 * τ₁) * Ψ ^ 2 := by rw [hpow6_9]
    have hsum : (cA + cE) * (N : ℝ) ^ (15 * τ₁) ≤ (N : ℝ) ^ τ / 20 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 20)]
      calc (cA + cE) * (N : ℝ) ^ (15 * τ₁) * 20 = (20 * (cA + cE)) * (N : ℝ) ^ (15 * τ₁) := by ring
        _ ≤ (N : ℝ) ^ (τ - 15 * τ₁) * (N : ℝ) ^ (15 * τ₁) :=
            mul_le_mul_of_nonneg_right hres_N (Real.rpow_nonneg hN_pos.le _)
        _ = (N : ℝ) ^ τ := by rw [← Real.rpow_add hN_pos]; congr 1; ring
    linarith only [ht1, ht2, mul_le_mul_of_nonneg_right hsum (sq_nonneg Ψ)]
  · refine hivt_s (le_trans ?_ hbranch)
    have ht1 :
        4 * Real.sqrt (cA * γ ^ 3) * Ψ ≤ 4 * Real.sqrt cA * (N : ℝ) ^ (15 / 2 * τ₁) * Ψ := by
      rw [Real.sqrt_mul hCA_nn, hsqrtγ3]
      have h1 := mul_le_mul_of_nonneg_left hN3_le75
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (Real.sqrt_nonneg cA))
      linarith only [mul_le_mul_of_nonneg_right h1 hΨ_nn]
    have ht2 : 4 * (Real.sqrt (cE * γ ^ 3) * Ez) ≤
        4 * Real.sqrt cE * (N : ℝ) ^ (15 / 2 * τ₁) * Ψ := by
      rw [Real.sqrt_mul hCE_nn, hsqrtγ3]
      calc 4 * (Real.sqrt cE * (N : ℝ) ^ (3 * τ₁) * Ez)
          ≤ 4 * (Real.sqrt cE * (N : ℝ) ^ (3 * τ₁) * ((N : ℝ) ^ (9 / 2 * τ₁) * Ψ)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hEz_le_Ψ (by positivity)) (by norm_num)
        _ = 4 * Real.sqrt cE * ((N : ℝ) ^ (3 * τ₁) * (N : ℝ) ^ (9 / 2 * τ₁)) * Ψ := by ring
        _ = 4 * Real.sqrt cE * (N : ℝ) ^ (15 / 2 * τ₁) * Ψ := by rw [hpow3_9]
    have hsum : (Real.sqrt cA + Real.sqrt cE) * (N : ℝ) ^ (15 / 2 * τ₁) ≤
        Real.sqrt ((N : ℝ) ^ τ) := by
      rw [Real.sqrt_eq_rpow ((N : ℝ) ^ τ), ← Real.rpow_mul hN_pos.le]
      exact (mul_le_mul_of_nonneg_right hivt_N (Real.rpow_nonneg hN_pos.le _)).trans_eq <| by
        rw [← Real.rpow_add hN_pos]; congr 1; ring
    have h4 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 4)) hΨ_nn
    linarith only [ht1, ht2, h4]

/-- **Optimal Entrywise and Averaged Local Semicircle Law (General Real Symmetric Ensemble)**:
for any real symmetric asymptotic generalized Wigner ensemble `H : Ω → Matrix (Fin N) (Fin N) ℂ`
on a probability space `(Ω, P)` with entrywise sub-Gaussian variance proxy `K` satisfying
`N * K ≤ C_K * N ^ σ` (`σ < min (min τ ε) 1 / 40`), there exists a measurable good event
`Ω_opt ⊆ Ω` with `P.real Ω_optᶜ ≤ N^{-D}` on which the optimal averaged bound `N^τ / (N Im z)`,
entrywise diagonal and off-diagonal bounds `N^τ Ψ`, sharp quadratic residual `((N^τ / 20) Ψ^2)`,
and vertical IVT branch selection hold uniformly over `[-5, 5] × [N^{-1 + ε}, η_max]`. -/
theorem optimal_local_semicircle_law {c₁ c₂ c₃ ε τ D C_K σ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hε_pos : 0 < ε) (hε_le1 : ε ≤ 1) (hτ_pos : 0 < τ) (hD_pos : 0 < D)
    (hσ : σ < min (min τ ε) 1 / 40) :
    ∃ N₀ : ℕ, ∀ (N : ℕ), N₀ ≤ N →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        (H : Ω → Matrix (Fin N) (Fin N) ℂ) {K : ℝ≥0},
        IsAsymptoticWignerMatrix H P c₁ c₂ c₃ →
        IsRealSymmetricEnsemble H →
        (∀ p : {ij : Fin N × Fin N // ij.1 ≤ ij.2},
          HasSubgaussianMGF (fun ω ↦ (H ω p.val.1 p.val.2).re) K P) →
        (N : ℝ) * (K : ℝ) ≤ C_K * (N : ℝ) ^ σ →
        let η_min : ℝ := (N : ℝ) ^ (-(1 : ℝ) + ε)
        let η_max : ℝ := localLawEtaMax c₁ c₂
        ∃ Ω_opt : Set Ω,
          MeasurableSet Ω_opt ∧
          P.real Ω_optᶜ ≤ (N : ℝ) ^ (-D) ∧
          ∀ ω ∈ Ω_opt, ∀ z : ℂ, |z.re| ≤ 5 → η_min ≤ z.im → z.im ≤ η_max →
            let A := H ω
            let mN : ℂ := (N : ℂ)⁻¹ * ∑ i : Fin N, (A - z • 1)⁻¹ i i
            let Ψ : ℝ := localLawControl N z
            ‖mN - resolventTransform (TauCeti.Probability.semicircleReal 0 1) z‖ ≤
              (N : ℝ) ^ τ / ((N : ℝ) * z.im) ∧
            (∀ i : Fin N, ‖(A - z • 1)⁻¹ i i -
              resolventTransform (TauCeti.Probability.semicircleReal 0 1) z‖ ≤
                (N : ℝ) ^ τ * Ψ) ∧
            (∀ i j : Fin N, i ≠ j → ‖(A - z • 1)⁻¹ i j‖ ≤ (N : ℝ) ^ τ * Ψ) ∧
            ‖semicircleResidual 0 1 z mN‖ ≤ ((N : ℝ) ^ τ / 20) * Ψ ^ 2 ∧
            (4 * Real.sqrt ((N : ℝ) ^ τ) * Ψ ≤ ‖semicircleStabilityDenom 0 1 z‖ →
              ‖mN - resolventTransform (TauCeti.Probability.semicircleReal 0 1) z‖ ≤
                ‖semicircleStabilityDenom 0 1 z‖ / 2) := by
  obtain ⟨N₀, hN₀⟩ := optimal_local_semicircle_law_pi hc₁ hc₂ hc₃ hε_pos hε_le1 hτ_pos hD_pos hσ
  refine ⟨N₀, fun N hN {Ω} _ {P} _ H {K} hW hR hsub hNK ↦ ?_⟩
  intro η_min η_max
  let ν : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ :=
    fun p ↦ P.map fun ω ↦ (H ω p.val.1 p.val.2).re
  rcases (isAsymptoticWignerMatrix_def H P c₁ c₂ c₃).mp hW with
    ⟨_, _, _, hherm, hmeas, _, _, _, hrow_H, hlo_H, hhi_H⟩
  have hm (p : {ij : Fin N × Fin N // ij.1 ≤ ij.2}) : Measurable fun ω ↦ (H ω p.val.1 p.val.2).re :=
    Complex.continuous_re.measurable.comp (hmeas p.val.1 p.val.2)
  have hν_prob (p : {ij : Fin N × Fin N // ij.1 ≤ ij.2}) : IsProbabilityMeasure (ν p) :=
    (marginal_moments_of_wigner hW hR p).1
  have hmean (p : {ij : Fin N × Fin N // ij.1 ≤ ij.2}) : ∫ r, r ∂(ν p) = 0 :=
    (marginal_moments_of_wigner hW hR p).2.1
  have hvar (i j : Fin N) : ∫ r, r ^ 2 ∂(ν (upperIdx i j)) = ∫ ω, ‖H ω i j‖ ^ 2 ∂P := by
    by_cases hij : i ≤ j
    · simp only [upperIdx_def, hij, ↓reduceDIte]
      exact (marginal_moments_of_wigner hW hR ⟨(i, j), hij⟩).2.2.1
    · have hji : j ≤ i := le_of_not_ge hij
      simp only [upperIdx_def, hij, ↓reduceDIte]
      rw [(marginal_moments_of_wigner hW hR ⟨(j, i), hji⟩).2.2.1]
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      dsimp only
      have hsym : H ω j i = star (H ω i j) := ((hherm ω).apply j i).symm
      rw [hsym, norm_star]
  have hcont (t : ℝ) : Continuous fun r : ℝ ↦ Real.exp (t * r) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hsub_pi (p : {ij : Fin N × Fin N // ij.1 ≤ ij.2}) : HasSubgaussianMGF id K (ν p) :=
    { integrable_exp_mul := fun t ↦ by
        change Integrable (fun r : ℝ ↦ Real.exp (t * r))
          (P.map fun ω ↦ (H ω p.val.1 p.val.2).re)
        rw [integrable_map_measure (hcont t).aestronglyMeasurable (hm p).aemeasurable]
        exact (hsub p).integrable_exp_mul t
      mgf_le := fun t ↦ by
        change ∫ r : ℝ, Real.exp (t * r) ∂(P.map fun ω ↦ (H ω p.val.1 p.val.2).re) ≤ _
        rw [integral_map (hm p).aemeasurable (hcont t).aestronglyMeasurable]
        exact (hsub p).mgf_le t }
  obtain ⟨Ω_pi, hΩ_meas, hΩ_prob, hΩ_law⟩ := @hN₀ N hN ν hν_prob K hsub_pi hmean
    (fun i j hij ↦ by rw [hvar i j]; exact hlo_H i j hij)
    (fun i j ↦ by rw [hvar i j]; exact hhi_H i j)
    (fun i ↦ by simp_rw [hvar i _]; exact hrow_H i) hNK
  have hcoord_meas : Measurable fun ω ↦ realUpperCoord (H ω) :=
    Measurable.of_eval fun p ↦ by simp_rw [realUpperCoord_def]; exact hm p
  refine ⟨(fun ω ↦ realUpperCoord (H ω)) ⁻¹' Ω_pi, hΩ_meas.preimage hcoord_meas, ?_,
    fun ω hω z hre him_lo him_hi ↦ ?_⟩
  · rw [← Set.preimage_compl, Measure.real_def, ← Measure.map_apply hcoord_meas hΩ_meas.compl,
      ← Measure.real_def, map_realUpperCoord_eq_pi hW]
    exact hΩ_prob
  · have hrec : symMatrixOfUpper (realUpperCoord (H ω)) = H ω :=
      symMatrixOfUpper_realUpperCoord (hherm ω) fun i j ↦
        (isRealSymmetricEnsemble_def _).mp hR ω i j
    simpa only [hrec] using hΩ_law (realUpperCoord (H ω)) hω z hre him_lo him_hi

end OptimalLawMain

end

end PaperLib.Probability
