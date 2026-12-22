module

public import PaperLib.NumberTheory.LSeries.DirichletZeroDensity
public import PaperLib.NumberTheory.EulerProduct.MeisselMertens

import PaperLib.NumberTheory.ClassFieldHecke.DirichletHeckeBridge
import PaperLib.NumberTheory.ClassFieldHecke.DirichletZeroDetection
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub
import TauCeti.NumberTheory.ArithmeticFunction.VonMangoldt
import TauCeti.NumberTheory.LSeries.DirichletEulerLog

/-!
# Variable-Width Zero-Density Bounds and Euler-Product Bridges Near `s = 1`

This module establishes (under standard Lean axioms) variable-width zero-density bounds across
primitive and
fixed-modulus nonprincipal Dirichlet characters, plus unconditional Euler-product prime bridges and
uniform bounds at `s = 1 + 1 / log q`.

## Main declarations

- `DirichletCharacter.exceptionalCharsMod`, `DirichletCharacter.exceptionalCharsMod_def`,
  `DirichletCharacter.mem_exceptionalCharsMod`, `DirichletCharacter.exceptionalCharsMod_modOne`,
  `DirichletCharacter.exceptionalCharsMod_re_one`,
  `DirichletCharacter.exists_mem_and_notMem_exceptionalCharsMod_three`,
  `DirichletCharacter.exceptionalCharsMod_subset_of_le`,
  `DirichletCharacter.hasNoZeroInBox_changeLevel_iff`,
  `DirichletCharacter.hasNoZeroInBox_primitiveCharacter_iff`,
  `DirichletCharacter.card_exceptionalCharsMod_le_exceptionalPrimChars`.
- `DirichletCharacter.exists_card_exceptionalPrimChars_rpow_le`,
  `DirichletCharacter.exists_card_exceptionalPrimChars_variable_polylog_le`,
  `DirichletCharacter.exists_card_exceptionalPrimChars_variable_exp_le`,
  `DirichletCharacter.exists_card_exceptionalCharsMod_variable_exp_le`.
- `DirichletCharacter.LFunction_ne_zero_of_one_lt_re`,
  `DirichletCharacter.exists_exp_sum_primesLE_eq_LFunction_one_add_inv_log`,
  `DirichletCharacter.exists_abs_log_norm_LFunction_one_add_inv_log_sub_le`,
  `DirichletCharacter.exists_norm_LFunction_one_add_inv_log_le`,
  `DirichletCharacter.exists_inv_log_le_norm_LFunction_one_add_inv_log`,
  `DirichletCharacter.exists_le_norm_LFunction_one_add_inv_log_mul_prod`,
  `DirichletCharacter.exists_div_sqrt_log_le_norm_LFunction_mul_prod`.
-/

public noncomputable section

open Complex Real Filter MeasureTheory Finset LargeSieve RiemannZeta
open scoped Topology ArithmeticFunction DirichletCharacter

namespace DirichletCharacter

open PaperLib.DirichletCharacter

/-! ### 1. Primitive-Conductor Zero-Free Transfer and Fixed-Modulus Exceptional Characters -/

/-- Local Euler factors `1 - χ₀ p * p^{-ρ}` (`p ∣ N`) are nonzero on `0 < Re ρ`. -/
private lemma prod_primeFactors_one_sub_ne_zero {M N : ℕ} (χ₀ : DirichletCharacter ℂ M)
    {ρ : ℂ} (hρ : 0 < ρ.re) :
    ∏ p ∈ N.primeFactors, (1 - χ₀ p * (p : ℂ) ^ (-ρ)) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun p hp ↦ sub_ne_zero.mpr fun heq ↦ ?_
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.one_lt
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hnorm_lt : ‖χ₀ p * (p : ℂ) ^ (-ρ)‖ < 1 := by
    rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos, neg_re]
    exact ((mul_le_mul_of_nonneg_right (χ₀.norm_le_one p)
      (Real.rpow_nonneg hp_pos.le _)).trans_eq (one_mul _)).trans_lt
      (Real.rpow_lt_one_of_one_lt_of_neg hp_gt1 (by linarith))
  have hnorm_eq : ‖χ₀ p * (p : ℂ) ^ (-ρ)‖ = 1 := by rw [← heq, norm_one]
  linarith

/-- Zero-free box equivalence under `DirichletCharacter.changeLevel` on `σ > 0` for any
nonprincipal character `χ₀` of level `M ∣ N`. -/
theorem hasNoZeroInBox_changeLevel_iff {M N : ℕ} [NeZero M] [NeZero N] (hMN : M ∣ N)
    {χ₀ : DirichletCharacter ℂ M} (hχ₀ : χ₀ ≠ 1) {σ : ℝ} (hσ : 0 < σ) (H : ℝ) :
    HasNoZeroInBox (changeLevel hMN χ₀) σ H ↔ HasNoZeroInBox χ₀ σ H := by
  simp only [hasNoZeroInBox_iff]
  refine ⟨fun h ρ hlo hhi him hzero ↦ h ρ hlo hhi him ?_,
    fun h ρ hlo hhi him hzero ↦ h ρ hlo hhi him ?_⟩
  · rw [LFunction_changeLevel hMN χ₀ (Or.inl hχ₀), hzero, zero_mul]
  · rw [LFunction_changeLevel hMN χ₀ (Or.inl hχ₀)] at hzero
    exact (mul_eq_zero.mp hzero).resolve_right
      (prod_primeFactors_one_sub_ne_zero χ₀ (hσ.trans_le hlo))

/-- Zero-free box equivalence between a nonprincipal Dirichlet character `χ` modulo `q` and its
associated primitive character `χ.primitiveCharacter` on `σ > 0`. -/
theorem hasNoZeroInBox_primitiveCharacter_iff {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {σ : ℝ} (hσ : 0 < σ) (H : ℝ) :
    let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    HasNoZeroInBox χ.primitiveCharacter σ H ↔ HasNoZeroInBox χ σ H := by
  let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hprim_ne1 : χ.primitiveCharacter ≠ 1 := fun h1 ↦ hχ (by
    rw [← χ.changeLevel_primitiveCharacter, h1, changeLevel_one])
  have hiff := (hasNoZeroInBox_changeLevel_iff χ.conductor_dvd_level hprim_ne1 hσ H).symm
  rwa [χ.changeLevel_primitiveCharacter] at hiff

/-- The finite set of nonprincipal Dirichlet characters modulo `q` whose `L`-function admits at
least one zero in the closed rectangle `[σ, 1] × [-H, H]`. -/
@[expose] def exceptionalCharsMod (q : ℕ) [NeZero q] (σ H : ℝ) :
    Finset (DirichletCharacter ℂ q) :=
  @Finset.filter (DirichletCharacter ℂ q) (fun χ ↦ χ ≠ 1 ∧ ¬ HasNoZeroInBox χ σ H)
    (Classical.decPred _) Finset.univ

/-- Definitional expansion of `DirichletCharacter.exceptionalCharsMod`. -/
theorem exceptionalCharsMod_def (q : ℕ) [NeZero q] (σ H : ℝ) :
    exceptionalCharsMod q σ H =
      @Finset.filter (DirichletCharacter ℂ q) (fun χ ↦ χ ≠ 1 ∧ ¬ HasNoZeroInBox χ σ H)
        (Classical.decPred _) Finset.univ := rfl

/-- Membership characterization of `DirichletCharacter.exceptionalCharsMod`. -/
@[simp, grind =]
theorem mem_exceptionalCharsMod {q : ℕ} [NeZero q] {σ H : ℝ} {χ : DirichletCharacter ℂ q} :
    χ ∈ exceptionalCharsMod q σ H ↔ χ ≠ 1 ∧ ¬ HasNoZeroInBox χ σ H := by
  rw [exceptionalCharsMod_def, @Finset.mem_filter]; simp

/-- Base-case witness modulo `1`: every character modulo `1` is principal, so
`exceptionalCharsMod 1 σ H` is empty for all `σ, H : ℝ`. -/
@[simp]
theorem exceptionalCharsMod_modOne (σ H : ℝ) : exceptionalCharsMod 1 σ H = ∅ := by
  ext χ; simp [Subsingleton.elim χ 1]

/-- Boundary nonvanishing witness on `σ = 1`: no nonprincipal character modulo `q` has a zero on
`Re s = 1`, so `exceptionalCharsMod q 1 H = ∅`. -/
theorem exceptionalCharsMod_re_one (q : ℕ) [NeZero q] (H : ℝ) :
    exceptionalCharsMod q 1 H = ∅ := by
  ext χ
  simp only [mem_exceptionalCharsMod, Finset.notMem_empty, iff_false, not_and, not_not]
  exact fun hχ ↦ hasNoZeroInBox_one hχ H

/-- Active positive and negative witnesses on the nontrivial carrier `DirichletCharacter ℂ 3`:
there exists a nonprincipal character `χ` modulo `3` satisfying `χ ∉ exceptionalCharsMod 3 1 H` for
every `H : ℝ` and `χ ∈ exceptionalCharsMod 3 (-2) 0`. -/
theorem exists_mem_and_notMem_exceptionalCharsMod_three (H : ℝ) :
    ∃ χ : DirichletCharacter ℂ 3, χ ≠ 1 ∧
      χ ∉ exceptionalCharsMod 3 1 H ∧ χ ∈ exceptionalCharsMod 3 (-2) 0 := by
  have hcard : Nat.card (DirichletCharacter ℂ 3) = 2 := by
    rw [_root_.DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]; decide
  have : Nontrivial (DirichletCharacter ℂ 3) :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [hcard]; omega)
  obtain ⟨χ, hχ⟩ := exists_ne (1 : DirichletCharacter ℂ 3)
  have hbox1 : HasNoZeroInBox χ 1 H := hasNoZeroInBox_one hχ H
  have hnot_mem : χ ∉ exceptionalCharsMod 3 1 H := by
    rw [mem_exceptionalCharsMod, not_and, not_not]; exact fun _ ↦ hbox1
  refine ⟨χ, hχ, hnot_mem, mem_exceptionalCharsMod.mpr ⟨hχ, ?_⟩⟩
  rw [hasNoZeroInBox_iff]; push Not
  rcases χ.even_or_odd with hev | hodd
  · exact ⟨(-2 : ℂ), by norm_num, by norm_num, by simp,
      by simpa using hev.LFunction_neg_two_mul_nat_add_one 0⟩
  · exact ⟨(-1 : ℂ), by norm_num, by norm_num, by simp,
      by simpa using hodd.LFunction_neg_two_mul_nat_sub_one 0⟩

/-- Monotonicity of `exceptionalCharsMod` under enlarging the zero-detection rectangle. -/
theorem exceptionalCharsMod_subset_of_le {q : ℕ} [NeZero q] {σ₁ σ₂ H₁ H₂ : ℝ}
    (hσ : σ₂ ≤ σ₁) (hH : H₁ ≤ H₂) :
    exceptionalCharsMod q σ₁ H₁ ⊆ exceptionalCharsMod q σ₂ H₂ := fun _ hmem ↦ by
  obtain ⟨hχ, hnot⟩ := mem_exceptionalCharsMod.mp hmem
  exact mem_exceptionalCharsMod.mpr ⟨hχ, fun h2 ↦ hnot (h2.mono hσ hH)⟩

/-- Primitive-conductor injection bound: for any modulus `q ≥ 1`, any `σ > 0`, and any `H : ℝ`,
mapping `χ ↦ ⟨χ.conductor, χ.primitiveCharacter⟩` injects `exceptionalCharsMod q σ H` into
`exceptionalPrimChars q σ H`, giving
`(exceptionalCharsMod q σ H).card ≤ (exceptionalPrimChars q σ H).card`. -/
theorem card_exceptionalCharsMod_le_exceptionalPrimChars (q : ℕ) [NeZero q] {σ : ℝ} (hσ : 0 < σ)
    (H : ℝ) :
    (exceptionalCharsMod q σ H).card ≤ (exceptionalPrimChars q σ H).card := by
  let toPrim : DirichletCharacter ℂ q → Σ m : ℕ, DirichletCharacter ℂ m :=
    fun χ ↦ ⟨χ.conductor, χ.primitiveCharacter⟩
  refine Finset.card_le_card_of_injOn toPrim (fun χ hmem ↦ ?_) (fun χ₁ _ χ₂ _ heq ↦ ?_)
  · rw [Finset.mem_coe] at hmem ⊢
    obtain ⟨hχ, hnot⟩ := mem_exceptionalCharsMod.mp hmem
    have hc_ne0 : χ.conductor ≠ 0 := χ.conductor_ne_zero
    have hc_ne1 : χ.conductor ≠ 1 := fun h1 ↦ hχ (eq_one_iff_conductor_eq_one.mpr h1)
    have hc_le : χ.conductor ≤ q := Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level
    have : NeZero χ.conductor := ⟨hc_ne0⟩
    have hnot_prim : ¬ HasNoZeroInBox χ.primitiveCharacter σ H :=
      fun hp ↦ hnot ((hasNoZeroInBox_primitiveCharacter_iff hχ hσ H).mp hp)
    dsimp only [toPrim]; rw [mk_mem_exceptionalPrimChars]
    exact ⟨by omega, hc_le, χ.primitiveCharacter_isPrimitive, hnot_prim⟩
  · rw [← χ₁.changeLevel_primitiveCharacter, ← χ₂.changeLevel_primitiveCharacter]
    have hinj : ∀ {d₁ d₂ : ℕ} (hd₁ : d₁ ∣ q) (hd₂ : d₂ ∣ q)
        (ψ₁ : DirichletCharacter ℂ d₁) (ψ₂ : DirichletCharacter ℂ d₂),
        (⟨d₁, ψ₁⟩ : Σ m : ℕ, DirichletCharacter ℂ m) = ⟨d₂, ψ₂⟩ →
        changeLevel hd₁ ψ₁ = changeLevel hd₂ ψ₂ := by
      intro d₁ d₂ hd₁ hd₂ ψ₁ ψ₂ h
      obtain ⟨rfl, hψ⟩ := Sigma.mk.inj_iff.mp h; cases eq_of_heq hψ; rfl
    exact hinj _ _ _ _ heq

/-! ### 2. Uniform Variable-Width Zero-Density Estimates -/

/-- Dyadic `L²` energy bound for the smoothed mollifier coefficients on `(M, 2M]`. -/
private lemma sum_mollifier_dyadic_l2_le_var {M : ℕ} (hM : 1 ≤ M) {η : ℝ} (hη : η ≤ 1 / 8)
    {c : ℕ → ℂ} (hc : ∀ n ∈ Finset.Ioc M (2 * M), ‖c n‖ ≤ (iterDivCount 2 n : ℝ)) :
    ∑ n ∈ Finset.Ioc M (2 * M), ‖c n‖ ^ 2 * (n : ℝ) ^ (-2 * (1 - η)) ≤
      2 * (M : ℝ) ^ (2 * η - 1) * (1 + Real.log ((2 * M : ℕ) : ℝ)) ^ 3 := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hstep : ∀ n ∈ Finset.Ioc M (2 * M),
      ‖c n‖ ^ 2 * (n : ℝ) ^ (-2 * (1 - η)) ≤
        (M : ℝ) ^ (2 * η - 2) * (iterDivCount 4 n : ℝ) := fun n hn ↦ by
    have hsq : (iterDivCount 2 n : ℝ) ^ 2 ≤ (iterDivCount 4 n : ℝ) := by
      rw [sq]; exact_mod_cast iterDivCount_mul_iterDivCount_le 2 2 n
    have hrpow : (n : ℝ) ^ (-2 * (1 - η)) ≤ (M : ℝ) ^ (2 * η - 2) := by
      rw [show -2 * (1 - η) = 2 * η - 2 by ring]
      exact Real.rpow_le_rpow_of_nonpos hM_pos
        (by exact_mod_cast (Finset.mem_Ioc.mp hn).1.le) (by linarith)
    exact ((mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hc n hn) 2) hrpow
      (Real.rpow_nonneg (Nat.cast_nonneg n) _) (by positivity)).trans
      (mul_le_mul_of_nonneg_right hsq (Real.rpow_nonneg hM_pos.le _))).trans_eq (mul_comm _ _)
  calc ∑ n ∈ Finset.Ioc M (2 * M), ‖c n‖ ^ 2 * (n : ℝ) ^ (-2 * (1 - η))
      ≤ (M : ℝ) ^ (2 * η - 2) * ∑ n ∈ Finset.Ioc M (2 * M), (iterDivCount 4 n : ℝ) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hstep
    _ ≤ (M : ℝ) ^ (2 * η - 2) * ∑ n ∈ Finset.Icc 1 (2 * M), (iterDivCount 4 n : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
          (fun n hn ↦ by rw [Finset.mem_Ioc] at hn; rw [Finset.mem_Icc]; omega)
          fun _ _ _ ↦ by positivity) (by positivity)
    _ ≤ (M : ℝ) ^ (2 * η - 2) * (((2 * M : ℕ) : ℝ) * (1 + Real.log ((2 * M : ℕ) : ℝ)) ^ 3) :=
        mul_le_mul_of_nonneg_left (sum_iterDivCount_le 4 (by omega) (2 * M) (by omega))
          (by positivity)
    _ = 2 * (M : ℝ) ^ (2 * η - 1) * (1 + Real.log ((2 * M : ℕ) : ℝ)) ^ 3 := by
        have hM1 : (M : ℝ) ^ (2 * η - 2) * (M : ℝ) = (M : ℝ) ^ (2 * η - 1) := by
          conv_lhs => rhs; rw [← Real.rpow_one (M : ℝ)]
          rw [← Real.rpow_add hM_pos]; congr 1; ring
        push_cast; linear_combination 2 * (1 + Real.log (2 * (M : ℝ))) ^ 3 * hM1

/-- Per-shell cardinality bound for `(M, 2M]` with `Q^2 ≤ M ≤ Q^64` and `0 ≤ H ≤ (log Q)^3 + 10`. -/
private lemma card_dyadic_shell_exceptional_var_le {Q M K : ℕ} (hQ : 400 ≤ Q) (hM_lo : Q ^ 2 ≤ M)
    (hM_hi : M ≤ Q ^ 64) (hK_pos : 1 ≤ K) (hK_le : (K : ℝ) ≤ 128 * (1 + Real.log (Q : ℝ)))
    {η H : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ 1 / 8) (hH_nn : 0 ≤ H)
    (hH_hi : H ≤ (Real.log (Q : ℝ)) ^ 3 + 10) {c : ℕ → ℂ}
    (hc : ∀ n ∈ Finset.Ioc M (2 * M), ‖c n‖ ≤ (iterDivCount 2 n : ℝ))
    (S : Finset (Σ q : ℕ, DirichletCharacter ℂ q))
    (hS_sub : ∀ p ∈ S, 1 ≤ p.1 ∧ p.1 ≤ Q ∧ p.2.IsPrimitive)
    (hS_val : ∀ p ∈ S, ∃ ρ : ℂ, 1 - η ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ H ∧
      (1 / (4 * (K : ℝ))) ≤ ‖∑ n ∈ Finset.Ioc M (2 * M), c n * p.2 n * (n : ℂ) ^ (-ρ)‖) :
    (S.card : ℝ) ≤ (2 ^ 65 : ℝ) * (1 + Real.log (Q : ℝ)) ^ 10 * (Q : ℝ) ^ (128 * η) := by
  have hM_ge1 : 1 ≤ M := le_trans (by nlinarith) hM_lo
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_ge1
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLS := card_primChars_dyadic_large_values_le (Q := Q) (M := M) (by omega) hM_ge1
    (σ := 1 - η) (H := H) (V := 1 / (4 * (K : ℝ))) hH_nn (by positivity) c S hS_sub
    (fun p hp ↦ by obtain ⟨ρ, h1, h2, h3, h4⟩ := hS_val p hp; exact ⟨ρ, h1, by linarith, h3, h4⟩)
  have hG0 := sum_mollifier_dyadic_l2_le_var hM_ge1 hη_le hc
  have hlogQ_nn : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ Q by omega))
  have hlog2M_nn : 0 ≤ Real.log ((2 * M : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * M by omega))
  have hH1 : H + 1 ≤ 11 * (1 + Real.log (Q : ℝ)) ^ 3 := by
    nlinarith [sq_nonneg (Real.log (Q : ℝ))]
  have hQM : (Q : ℝ) ^ 2 + π * ((2 * M : ℕ) : ℝ) ≤ 9 * (M : ℝ) := by
    have hQ2M : (Q : ℝ) ^ 2 ≤ (M : ℝ) := by exact_mod_cast hM_lo
    push_cast; nlinarith [Real.pi_le_four]
  have hlog2M : 1 + Real.log ((2 * M : ℕ) : ℝ) ≤ 65 * (1 + Real.log (Q : ℝ)) := by
    have h1 := Real.log_le_log (Nat.cast_pos.mpr (by omega))
      (show ((2 * M : ℕ) : ℝ) ≤ 2 * (Q : ℝ) ^ 64 by exact_mod_cast Nat.mul_le_mul_left 2 hM_hi)
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1
    norm_num at h1; push_cast; linarith [Real.log_two_lt_d9]
  have hlog2M_sq : 1 + (Real.log ((2 * M : ℕ) : ℝ)) ^ 2 ≤
      (1 + Real.log ((2 * M : ℕ) : ℝ)) ^ 2 := by nlinarith
  have hM_2eta : (M : ℝ) * (M : ℝ) ^ (2 * η - 1) ≤ (Q : ℝ) ^ (128 * η) := by
    have hmul : (M : ℝ) * (M : ℝ) ^ (2 * η - 1) = (M : ℝ) ^ (2 * η) := by
      conv_lhs => lhs; rw [← Real.rpow_one (M : ℝ)]
      rw [← Real.rpow_add hM_pos]; congr 1; ring
    rw [hmul]
    exact (Real.rpow_le_rpow hM_pos.le (show (M : ℝ) ≤ (Q : ℝ) ^ 64 by exact_mod_cast hM_hi)
      (by positivity)).trans_eq (by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hQ_pos.le]; congr 1; push_cast; ring)
  have hV2 : 1 / (1 / (4 * (K : ℝ))) ^ 2 = 16 * (K : ℝ) ^ 2 := by
    have hK_ne : (K : ℝ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
    field_simp [hK_ne]; ring
  have hK2 : 16 * (K : ℝ) ^ 2 ≤ 2 ^ 18 * (1 + Real.log (Q : ℝ)) ^ 2 := by
    nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg K) hK_le 2, sq_nonneg (1 + Real.log (Q : ℝ))]
  have hG0_nn : 0 ≤ ∑ n ∈ Finset.Ioc M (2 * M), ‖c n‖ ^ 2 * (n : ℝ) ^ (-2 * (1 - η)) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have hnum : (256 * 11 * 9 * 2 ^ 18 * 2 * 65 ^ 5 : ℝ) ≤ 2 ^ 65 := by norm_num
  calc (S.card : ℝ)
      ≤ 256 * (H + 1) * ((Q : ℝ) ^ 2 + π * (2 * M : ℕ)) * (1 + (Real.log (2 * M : ℕ)) ^ 2) *
          (16 * (K : ℝ) ^ 2) *
            ∑ n ∈ Finset.Ioc M (2 * M), ‖c n‖ ^ 2 * (n : ℝ) ^ (-2 * (1 - η)) := by
        rw [← hV2]; simpa [div_eq_mul_inv, mul_assoc] using hLS
    _ ≤ 256 * (11 * (1 + Real.log (Q : ℝ)) ^ 3) * (9 * (M : ℝ)) *
          (1 + Real.log ((2 * M : ℕ) : ℝ)) ^ 2 * (2 ^ 18 * (1 + Real.log (Q : ℝ)) ^ 2) *
          (2 * (M : ℝ) ^ (2 * η - 1) *
            (1 + Real.log ((2 * M : ℕ) : ℝ)) ^ 3) := by gcongr
    _ = (256 * 11 * 9 * 2 ^ 18 * 2) * (1 + Real.log (Q : ℝ)) ^ 5 *
          (1 + Real.log ((2 * M : ℕ) : ℝ)) ^ 5 * ((M : ℝ) * (M : ℝ) ^ (2 * η - 1)) := by ring
    _ ≤ (256 * 11 * 9 * 2 ^ 18 * 2) * (1 + Real.log (Q : ℝ)) ^ 5 *
          (65 * (1 + Real.log (Q : ℝ))) ^ 5 * (Q : ℝ) ^ (128 * η) := by
        have hpow5 := pow_le_pow_left₀ (by linarith) hlog2M 5; gcongr
    _ = (256 * 11 * 9 * 2 ^ 18 * 2 * 65 ^ 5) * (1 + Real.log (Q : ℝ)) ^ 10 *
          (Q : ℝ) ^ (128 * η) := by ring
    _ ≤ (2 ^ 65 : ℝ) * (1 + Real.log (Q : ℝ)) ^ 10 * (Q : ℝ) ^ (128 * η) := by gcongr

/-- Trivial upper bound `#(exceptionalPrimChars Q σ H) ≤ Q^2` for any `Q : ℕ` and `σ, H : ℝ`. -/
private lemma card_exceptionalPrimChars_le_sq (Q : ℕ) (σ H : ℝ) :
    ((exceptionalPrimChars Q σ H).card : ℝ) ≤ (Q : ℝ) ^ 2 := by
  have hsub : exceptionalPrimChars Q σ H ⊆
      (Finset.Icc 2 Q).sigma fun q ↦ (Finset.univ : Finset (DirichletCharacter ℂ q)) :=
    fun p hp ↦ by
      rw [mem_exceptionalPrimChars] at hp
      exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hp.1, hp.2.1⟩, Finset.mem_univ _⟩
  have hc1 := (Finset.card_le_card hsub).trans_eq (Finset.card_sigma _ _)
  have hc2 : ∑ q ∈ Finset.Icc 2 Q, Fintype.card (DirichletCharacter ℂ q) ≤ Q * Q := by
    calc ∑ q ∈ Finset.Icc 2 Q, Fintype.card (DirichletCharacter ℂ q)
        ≤ ∑ _q ∈ Finset.Icc 2 Q, Q := Finset.sum_le_sum fun q hq ↦ by
          rw [Finset.mem_Icc] at hq; have : NeZero q := ⟨by omega⟩
          rw [← Nat.card_eq_fintype_card,
            DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
          exact (Nat.totient_le q).trans hq.2
      _ ≤ Q * Q := by rw [Finset.sum_const, smul_eq_mul]; gcongr; rw [Nat.card_Icc]; omega
  exact_mod_cast (hc1.trans hc2).trans_eq (sq Q).symm

/-- Pairwise-disjoint dyadic covering of `(X₀, X₀ * N]` by `K = Nat.clog 2 N` shells. -/
private lemma dyadic_cover_Ioc_var {X₀ N : ℕ} (hX₀ : 1 ≤ X₀) (hN : 2 ≤ N) :
    let K := Nat.clog 2 N
    1 ≤ K ∧ Finset.Ioc X₀ (X₀ * N) ⊆
      ((Finset.range K).biUnion fun k ↦ Finset.Ioc (X₀ * 2 ^ k) (2 * (X₀ * 2 ^ k))) ∧
    Set.PairwiseDisjoint (↑(Finset.range K) : Set ℕ)
      (fun k ↦ Finset.Ioc (X₀ * 2 ^ k) (2 * (X₀ * 2 ^ k))) := by
  set K : ℕ := Nat.clog 2 N
  refine ⟨Nat.clog_pos (by omega) (by omega), fun n hn ↦ ?_, fun k₁ _ k₂ _ hne ↦ ?_⟩
  · rw [Finset.mem_Ioc] at hn
    have hn_le : n ≤ X₀ * 2 ^ K :=
      hn.2.trans (Nat.mul_le_mul_left X₀ (Nat.le_pow_clog (by omega) _))
    set r : ℕ := (n - 1) / X₀
    have hr_pos : 1 ≤ r := (Nat.le_div_iff_mul_le hX₀).mpr (by omega)
    set k : ℕ := Nat.log 2 r
    have hk_lo : 2 ^ k ≤ r := Nat.pow_log_le_self 2 (by omega)
    have hk_hi : r < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by omega) r
    have hk_lt_K : k < K := by
      by_contra hge; push Not at hge
      have h2 := (Nat.le_div_iff_mul_le hX₀).mp ((Nat.pow_le_pow_right (by omega) hge).trans hk_lo)
      rw [mul_comm] at h2; omega
    refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk_lt_K, Finset.mem_Ioc.mpr ⟨?_, ?_⟩⟩
    · have h1 := (Nat.le_div_iff_mul_le hX₀).mp hk_lo; rw [mul_comm] at h1; omega
    · have h1 := (Nat.div_lt_iff_lt_mul hX₀).mp hk_hi
      have h2 : 2 ^ (k + 1) * X₀ = 2 * (X₀ * 2 ^ k) := by rw [pow_succ']; ring
      omega
  · change Disjoint _ _; rw [Finset.disjoint_left]; intro n hn1 hn2
    rw [Finset.mem_Ioc] at hn1 hn2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := Nat.mul_le_mul_left X₀
        (show 2 * 2 ^ k₁ ≤ 2 ^ k₂ by rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega) hlt)
      have : X₀ * (2 * 2 ^ k₁) = 2 * (X₀ * 2 ^ k₁) := by ring
      omega
    · have h1 := Nat.mul_le_mul_left X₀
        (show 2 * 2 ^ k₂ ≤ 2 ^ k₁ by rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega) hgt)
      have : X₀ * (2 * 2 ^ k₂) = 2 * (X₀ * 2 ^ k₂) := by ring
      omega

/-- Large-`Q` (`Q ≥ 400`, `C_det ≤ Q`) dyadic zero-density bound `#(exceptionalPrimChars) ≤ 2^72
* (1 + log Q)^11 * Q^(128 * η)`. -/
private lemma card_exceptionalPrimChars_large_Q_le {Q : ℕ} {C_det η H' : ℝ}
    (hdet : ∀ {Q' q X₀ : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q},
      χ ≠ 1 → q ≤ Q' → 1 ≤ X₀ → ∀ {H Y : ℝ}, 1 ≤ H → 6144 ≤ Y →
      C_det * (Q' : ℝ) * Real.sqrt (X₀ : ℝ) * H ≤ Y ^ (1 / 4 : ℝ) →
      ∀ {ρ : ℂ}, 3 / 4 ≤ ρ.re → |ρ.im| ≤ H → χ.LFunction ρ = 0 →
      (1 / 4 : ℝ) ≤ ‖∑ n ∈ Finset.Ioc X₀ ⌊Y ^ 2⌋₊,
        mollifierConv X₀ n * χ n * (n : ℂ) ^ (-ρ) * (Real.exp (-(n : ℝ) / Y) : ℂ)‖)
    (hQ400 : 400 ≤ Q) (hQC : C_det ≤ (Q : ℝ)) (hη_pos : 0 < η) (hη_le : η ≤ 1 / 8)
    (hH'1 : 1 ≤ H') (hH'_hi : H' ≤ (Real.log (Q : ℝ)) ^ 3 + 10) :
    ((exceptionalPrimChars Q (1 - η) H').card : ℝ) ≤
      (2 ^ 72 : ℝ) * (1 + Real.log (Q : ℝ)) ^ 11 * (Q : ℝ) ^ (128 * η) := by
  classical
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hQ_ge1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (show 1 ≤ Q by omega)
  have hlogQ_nn : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg hQ_ge1
  set X₀ : ℕ := Q ^ 2
  set Y : ℝ := (Q : ℝ) ^ 32
  have hX₀_ge1 : 1 ≤ X₀ := by dsimp [X₀]; nlinarith
  have hY_ge : 6144 ≤ Y := by
    have hQ4 : (400 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ400
    have h2 : (Q : ℝ) ^ 2 ≤ (Q : ℝ) ^ 32 := pow_le_pow_right₀ hQ_ge1 (by omega)
    dsimp [Y]; nlinarith
  have hY_cond : C_det * (Q : ℝ) * Real.sqrt (X₀ : ℝ) * H' ≤ Y ^ (1 / 4 : ℝ) := by
    have hsqrt : Real.sqrt (X₀ : ℝ) = (Q : ℝ) := by
      dsimp [X₀]; rw [Nat.cast_pow, Real.sqrt_sq hQ_pos.le]
    have hY14 : Y ^ (1 / 4 : ℝ) = (Q : ℝ) ^ 8 := by
      dsimp [Y]; rw [← Real.rpow_natCast, ← Real.rpow_mul hQ_pos.le]; norm_num
    have hH'_le : H' ≤ (Q : ℝ) ^ 4 := by
      have hcub := pow_le_pow_left₀ hlogQ_nn
        (show Real.log (Q : ℝ) ≤ (Q : ℝ) by linarith [Real.log_le_sub_one_of_pos hQ_pos]) 3
      have hQ4 : (400 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ400
      have hQ3 : (1 : ℝ) ≤ (Q : ℝ) ^ 3 := one_le_pow₀ hQ_ge1
      have h4 : (Q : ℝ) ^ 4 = (Q : ℝ) * (Q : ℝ) ^ 3 := by ring
      nlinarith
    rw [hsqrt, hY14]
    exact (by gcongr : C_det * (Q : ℝ) * (Q : ℝ) * H' ≤
      (Q : ℝ) * (Q : ℝ) * (Q : ℝ) * (Q : ℝ) ^ 4).trans
      ((by ring : (Q : ℝ) * (Q : ℝ) * (Q : ℝ) * (Q : ℝ) ^ 4 = (Q : ℝ) ^ 7).le.trans
        (pow_le_pow_right₀ hQ_ge1 (by omega)))
  have hY2_eq : ⌊Y ^ 2⌋₊ = Q ^ 64 := by
    rw [show Y ^ 2 = ((Q ^ 64 : ℕ) : ℝ) by dsimp [Y]; push_cast; ring, Nat.floor_natCast]
  obtain ⟨hK_pos, hcover0, hdisj⟩ := dyadic_cover_Ioc_var hX₀_ge1
    (le_trans (by omega : 2 ≤ Q) (by
      simpa using Nat.pow_le_pow_right (show 0 < Q by omega) (show 1 ≤ 62 by omega)))
  set K : ℕ := Nat.clog 2 (Q ^ 62)
  have hcover : Finset.Ioc X₀ (Q ^ 64) ⊆
      (Finset.range K).biUnion fun k ↦ Finset.Ioc (X₀ * 2 ^ k) (2 * (X₀ * 2 ^ k)) := by
    rwa [show X₀ * Q ^ 62 = Q ^ 64 by dsimp [X₀]; ring] at hcover0
  have hK_le : (K : ℝ) ≤ 128 * (1 + Real.log (Q : ℝ)) := by
    have hlt : 2 ^ (K - 1) < Q ^ 62 := (Nat.lt_clog_iff_pow_lt (by omega)).mp (by omega)
    have h := Real.log_le_log (by positivity) (show ((2 : ℝ) ^ (K - 1)) ≤ (Q : ℝ) ^ 62 by
      exact_mod_cast hlt.le)
    rw [Real.log_pow, Real.log_pow, Nat.cast_sub hK_pos, Nat.cast_one] at h; push_cast at h
    nlinarith [Real.log_two_gt_d9]
  set c_mol : ℕ → ℂ := fun n ↦
    if n ≤ Q ^ 64 then mollifierConv X₀ n * (Real.exp (-(n : ℝ) / Y) : ℂ) else 0
  have hc_mol_bd : ∀ n : ℕ, ‖c_mol n‖ ≤ (iterDivCount 2 n : ℝ) := fun n ↦ by
    dsimp only [c_mol]; split_ifs
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact (mul_le_mul (norm_mollifierConv_le_iterDivCount X₀ n)
        (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith)
          (by dsimp [Y]; positivity))) (Real.exp_pos _).le (by positivity)).trans_eq (mul_one _)
    · simp
  set E : ℕ → Finset (Σ q : ℕ, DirichletCharacter ℂ q) := fun k ↦
    (exceptionalPrimChars Q (1 - η) H').filter fun p ↦
      ∃ ρ : ℂ, 1 - η ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ H' ∧
        (1 / (4 * (K : ℝ))) ≤ ‖∑ n ∈ Finset.Ioc (X₀ * 2 ^ k) (2 * (X₀ * 2 ^ k)),
          c_mol n * p.2 n * (n : ℂ) ^ (-ρ)‖
  have hE_cover : exceptionalPrimChars Q (1 - η) H' ⊆ (Finset.range K).biUnion E := by
    intro p hp; have hp_mem := hp; rw [mem_exceptionalPrimChars] at hp
    obtain ⟨hp2, hpQ, hp_prim, hnot⟩ := hp
    have : NeZero p.1 := ⟨by omega⟩
    have hp_ne1 : p.2 ≠ 1 := fun h1 ↦ by
      have hc := (isPrimitive_def p.2).mp hp_prim; rw [h1, conductor_one] at hc; omega
    specialize hnot
    rw [hasNoZeroInBox_iff] at hnot; push Not at hnot
    obtain ⟨ρ, hρ_lo, hρ_hi, hρ_im, hLρ⟩ := hnot
    have hdet_p := hdet hp_ne1 hpQ hX₀_ge1 hH'1 hY_ge hY_cond (by linarith) hρ_im hLρ
    have hsum_split : ∑ n ∈ Finset.Ioc X₀ (Q ^ 64),
        mollifierConv X₀ n * p.2 n * (n : ℂ) ^ (-ρ) * (Real.exp (-(n : ℝ) / Y) : ℂ) =
      ∑ k ∈ Finset.range K, ∑ n ∈ Finset.Ioc (X₀ * 2 ^ k) (2 * (X₀ * 2 ^ k)),
        c_mol n * p.2 n * (n : ℂ) ^ (-ρ) := by
      calc ∑ n ∈ Finset.Ioc X₀ (Q ^ 64),
              mollifierConv X₀ n * p.2 n * (n : ℂ) ^ (-ρ) * (Real.exp (-(n : ℝ) / Y) : ℂ)
          = ∑ n ∈ Finset.Ioc X₀ (Q ^ 64), c_mol n * p.2 n * (n : ℂ) ^ (-ρ) :=
            Finset.sum_congr rfl fun n hn ↦ by
              have hc : c_mol n = mollifierConv X₀ n * (Real.exp (-(n : ℝ) / Y) : ℂ) :=
                ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_Ioc.mp hn).2 h
              rw [hc]; ring
        _ = ∑ n ∈ (Finset.range K).biUnion (fun k ↦ Finset.Ioc (X₀ * 2 ^ k) (2 * (X₀ * 2 ^ k))),
              c_mol n * p.2 n * (n : ℂ) ^ (-ρ) := by
            refine Finset.sum_subset hcover fun n hn hn_not ↦ ?_
            obtain ⟨k, _, hnk⟩ := Finset.mem_biUnion.mp hn
            rw [Finset.mem_Ioc] at hnk hn_not
            have hgt : ¬ n ≤ Q ^ 64 := by
              have := lt_of_le_of_lt
                (Nat.le_mul_of_pos_right X₀ (Nat.one_le_pow _ _ (by omega))) hnk.1
              omega
            simp [c_mol, hgt]
        _ = ∑ k ∈ Finset.range K, ∑ n ∈ Finset.Ioc (X₀ * 2 ^ k) (2 * (X₀ * 2 ^ k)),
              c_mol n * p.2 n * (n : ℂ) ^ (-ρ) := Finset.sum_biUnion hdisj
    rw [hY2_eq, hsum_split] at hdet_p
    by_contra hnone; rw [Finset.mem_biUnion] at hnone; push Not at hnone
    have hsum_lt : ‖∑ k ∈ Finset.range K, ∑ n ∈ Finset.Ioc (X₀ * 2 ^ k) (2 * (X₀ * 2 ^ k)),
          c_mol n * p.2 n * (n : ℂ) ^ (-ρ)‖ < 1 / 4 := by
      have hterm : ∀ k ∈ Finset.range K, ‖∑ n ∈ Finset.Ioc (X₀ * 2 ^ k) (2 * (X₀ * 2 ^ k)),
          c_mol n * p.2 n * (n : ℂ) ^ (-ρ)‖ < 1 / (4 * (K : ℝ)) := fun k hk ↦ by
        have hnotE := hnone k hk; simp only [E, Finset.mem_filter, hp_mem, true_and] at hnotE
        push Not at hnotE; exact hnotE ρ hρ_lo hρ_hi hρ_im
      have hlt := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) hterm
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlt
      have hK_ne : (K : ℝ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
      exact (norm_sum_le _ _).trans_lt (hlt.trans_eq (by field_simp [hK_ne]))
    linarith
  have hEk_bd : ∀ k ∈ Finset.range K, ((E k).card : ℝ) ≤
      (2 ^ 65 : ℝ) * (1 + Real.log (Q : ℝ)) ^ 10 * (Q : ℝ) ^ (128 * η) := fun k hk ↦ by
    have hlt : 2 ^ k < Q ^ 62 := (Nat.lt_clog_iff_pow_lt (by omega)).mp (Finset.mem_range.mp hk)
    exact card_dyadic_shell_exceptional_var_le hQ400
      (Nat.le_mul_of_pos_right X₀ (Nat.one_le_pow _ _ (by omega)))
      ((Nat.mul_le_mul_left X₀ hlt.le).trans_eq (by dsimp [X₀]; ring))
      hK_pos hK_le hη_pos hη_le (by linarith) hH'_hi (fun n _ ↦ hc_mol_bd n) (E k)
      (fun p hp ↦ by
        have hp' := (Finset.mem_filter.mp hp).1
        rw [mem_exceptionalPrimChars] at hp'; exact ⟨by omega, hp'.2.1, hp'.2.2.1⟩)
      (fun p hp ↦ (Finset.mem_filter.mp hp).2)
  have hcard_sum : ((exceptionalPrimChars Q (1 - η) H').card : ℝ) ≤
      ∑ k ∈ Finset.range K, ((E k).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hE_cover).trans Finset.card_biUnion_le
  calc ((exceptionalPrimChars Q (1 - η) H').card : ℝ)
      ≤ ∑ _k ∈ Finset.range K,
          (2 ^ 65 : ℝ) * (1 + Real.log (Q : ℝ)) ^ 10 * (Q : ℝ) ^ (128 * η) :=
        hcard_sum.trans (Finset.sum_le_sum hEk_bd)
    _ = (K : ℝ) * ((2 ^ 65 : ℝ) * (1 + Real.log (Q : ℝ)) ^ 10 * (Q : ℝ) ^ (128 * η)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (128 * (1 + Real.log (Q : ℝ))) *
          ((2 ^ 65 : ℝ) * (1 + Real.log (Q : ℝ)) ^ 10 * (Q : ℝ) ^ (128 * η)) := by gcongr
    _ = (2 ^ 72 : ℝ) * (1 + Real.log (Q : ℝ)) ^ 11 * (Q : ℝ) ^ (128 * η) := by ring

/-- **Uniform variable-width zero-density estimate for primitive Dirichlet characters**:
there exists an absolute constant `C₀ > 0` (independent of `Q`, `η`, and `H`) such that for all
`Q ≥ 2`, `0 < η ≤ 1 / 8`, and `0 ≤ H ≤ (Real.log Q) ^ 3 + 10`,
`#(exceptionalPrimChars Q (1 - η) H) ≤ C₀ * (1 + Real.log Q) ^ 11 * Q ^ (128 * η)`. -/
theorem exists_card_exceptionalPrimChars_rpow_le :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {Q : ℕ} {η H : ℝ},
      2 ≤ Q → 0 < η → η ≤ 1 / 8 → 0 ≤ H → H ≤ (Real.log (Q : ℝ)) ^ 3 + 10 →
      ((exceptionalPrimChars Q (1 - η) H).card : ℝ) ≤
        C₀ * (1 + Real.log (Q : ℝ)) ^ 11 * (Q : ℝ) ^ (128 * η) := by
  obtain ⟨C_det, _, hdet⟩ := exists_typeI_mollifier_detector
  set Q₀ : ℕ := max 400 (Nat.ceil C_det)
  set C₀ : ℝ := max (2 ^ 72 : ℝ) ((Q₀ : ℝ) ^ 2 + 1)
  refine ⟨C₀, lt_of_lt_of_le (by positivity) (le_max_right _ _),
    fun {Q η H} hQ hη_pos hη_le hH_nn hH_hi ↦ ?_⟩
  have hQ_ge1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (show 1 ≤ Q by omega)
  have hlogQ_nn : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg hQ_ge1
  by_cases hQ_small : Q < Q₀
  · have hprod1 : (1 : ℝ) ≤ (1 + Real.log (Q : ℝ)) ^ 11 * (Q : ℝ) ^ (128 * η) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith))
        (Real.one_le_rpow hQ_ge1 (by positivity))
    have hC₀_ge : (Q : ℝ) ^ 2 ≤ C₀ :=
      (show (Q : ℝ) ^ 2 ≤ (Q₀ : ℝ) ^ 2 + 1 by
        nlinarith [show (Q : ℝ) ≤ (Q₀ : ℝ) by exact_mod_cast hQ_small.le]).trans (le_max_right _ _)
    calc ((exceptionalPrimChars Q (1 - η) H).card : ℝ)
        ≤ C₀ * 1 := by
          rw [mul_one]; exact (card_exceptionalPrimChars_le_sq Q (1 - η) H).trans hC₀_ge
      _ ≤ C₀ * ((1 + Real.log (Q : ℝ)) ^ 11 * (Q : ℝ) ^ (128 * η)) :=
          mul_le_mul_of_nonneg_left hprod1 (le_trans (by positivity) (le_max_right _ _))
      _ = C₀ * (1 + Real.log (Q : ℝ)) ^ 11 * (Q : ℝ) ^ (128 * η) := by ring
  · push Not at hQ_small
    set H' : ℝ := max 1 H
    have hsub_H' : exceptionalPrimChars Q (1 - η) H ⊆ exceptionalPrimChars Q (1 - η) H' :=
      exceptionalPrimChars_mono le_rfl le_rfl (le_max_right 1 H)
    have h1 : ((exceptionalPrimChars Q (1 - η) H).card : ℝ) ≤
        ((exceptionalPrimChars Q (1 - η) H').card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub_H')
    have h2 := card_exceptionalPrimChars_large_Q_le hdet (le_trans (le_max_left _ _) hQ_small)
      ((Nat.le_ceil C_det).trans (by exact_mod_cast le_trans (le_max_right _ _) hQ_small))
      hη_pos hη_le (le_max_left 1 H) (max_le (by nlinarith [pow_nonneg hlogQ_nn 3]) hH_hi)
    exact (h1.trans h2).trans (by gcongr; exact le_max_left _ _)

/-- **Uniform sub-exponential zero-density bound for shrinking rectangles**:
there exists an absolute constant `C₀ > 0` (independent of both `q` and `θ`) such that for every
modulus `q ≥ 3` and every `θ ∈ (0, 1)`, setting `σ₀ := 1 - (Real.log q) ^ (-(1 - θ))` and
`T := (Real.log q) ^ 3`, both `exceptionalCharsMod q σ₀ T` and `exceptionalPrimChars q σ₀ T` have
cardinality at most `C₀ * (1 + Real.log q) ^ 11 * Real.exp (128 * (Real.log q) ^ θ)`. -/
theorem exists_card_exceptionalPrimChars_variable_polylog_le :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {q : ℕ} [NeZero q] {θ : ℝ},
      3 ≤ q → 0 < θ → θ < 1 →
      let σ₀ : ℝ := 1 - (Real.log (q : ℝ)) ^ (-(1 - θ))
      let T : ℝ := (Real.log (q : ℝ)) ^ 3
      ((exceptionalCharsMod q σ₀ T).card : ℝ) ≤ ((exceptionalPrimChars q σ₀ T).card : ℝ) ∧
        ((exceptionalPrimChars q σ₀ T).card : ℝ) ≤
          C₀ * (1 + Real.log (q : ℝ)) ^ 11 * Real.exp (128 * (Real.log (q : ℝ)) ^ θ) := by
  obtain ⟨C₀, _, hrpow⟩ := exists_card_exceptionalPrimChars_rpow_le
  refine ⟨max 1 C₀, lt_of_lt_of_le zero_lt_one (le_max_left 1 C₀),
    fun {q} _ {θ} hq hθ0 hθ1 ↦ ?_⟩
  set L : ℝ := Real.log (q : ℝ)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hL_gt1 : 1 < L := by
    have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    dsimp [L]; rw [Real.lt_log_iff_exp_lt hq_pos]; linarith [Real.exp_one_lt_d9]
  have hL_pos : 0 < L := by linarith
  set η : ℝ := L ^ (-(1 - θ))
  have hη_pos : 0 < η := Real.rpow_pos_of_pos hL_pos _
  have hη_lt1 : η < 1 := Real.rpow_lt_one_of_one_lt_of_neg hL_gt1 (show -(1 - θ) < 0 by linarith)
  refine ⟨Nat.cast_le.mpr (card_exceptionalCharsMod_le_exceptionalPrimChars q (by linarith) _), ?_⟩
  by_cases hη8 : η ≤ 1 / 8
  · have hbd := hrpow (Q := q) (η := η) (H := L ^ 3) (by omega) hη_pos hη8
      (by positivity) (by dsimp [L]; linarith)
    have hq_rpow : (q : ℝ) ^ (128 * η) = Real.exp (128 * L ^ θ) := by
      rw [Real.rpow_def_of_pos hq_pos]; congr 1
      have hmul : L ^ (1 : ℝ) * η = L ^ θ := by
        dsimp [η]; rw [← Real.rpow_add hL_pos]; congr 1; ring
      rw [Real.rpow_one] at hmul; dsimp [L] at hmul ⊢; linarith
    rw [hq_rpow] at hbd; exact hbd.trans (by gcongr; exact le_max_right 1 C₀)
  · push Not at hη8
    have hL_pow_lt8 : L ^ (1 - θ) < 8 := by
      have hprod1 : L ^ (1 - θ) * η = 1 := by
        dsimp [η]; rw [← Real.rpow_add hL_pos, add_neg_cancel, Real.rpow_zero]
      linarith [mul_lt_mul_of_pos_left hη8 (Real.rpow_pos_of_pos hL_pos (1 - θ))]
    have hL_le_pow : L ≤ 8 * L ^ θ := by
      calc L = L ^ (1 - θ) * L ^ θ := by
            conv_lhs => rw [← Real.rpow_one L]
            rw [← Real.rpow_add hL_pos]; congr 1; ring
        _ ≤ 8 * L ^ θ := mul_le_mul_of_nonneg_right hL_pow_lt8.le (Real.rpow_nonneg hL_pos.le _)
    have hexp_le : (q : ℝ) ^ 2 ≤ Real.exp (128 * L ^ θ) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hq_pos]
      have hLθ_pos : 0 < L ^ θ := Real.rpow_pos_of_pos hL_pos _
      exact Real.exp_le_exp.mpr (by dsimp [L] at hL_le_pow ⊢; linarith)
    calc ((exceptionalPrimChars q (1 - η) (L ^ 3)).card : ℝ)
        ≤ 1 * 1 * Real.exp (128 * L ^ θ) := by
          simpa using (card_exceptionalPrimChars_le_sq q (1 - η) (L ^ 3)).trans hexp_le
      _ ≤ max 1 C₀ * (1 + L) ^ 11 * Real.exp (128 * L ^ θ) := by
          gcongr; exacts [le_max_left 1 C₀, one_le_pow₀ (by linarith)]

/-- **Pure-exponential variable-width zero-density bound for primitive Dirichlet characters**:
for every `θ ∈ (0, 1)`, there exists `C > 0` depending only on `θ` such that for all `q ≥ 3`,
`#(exceptionalPrimChars q (1 - (log q)^(-(1 - θ))) ((log q)^3)) ≤ C * exp (129 * (log q)^θ)`. -/
theorem exists_card_exceptionalPrimChars_variable_exp_le {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ}, 3 ≤ q →
      ((exceptionalPrimChars q (1 - (Real.log (q : ℝ)) ^ (-(1 - θ)))
          ((Real.log (q : ℝ)) ^ 3)).card : ℝ) ≤
        C * Real.exp (129 * (Real.log (q : ℝ)) ^ θ) := by
  obtain ⟨C₀, hC₀_pos, hpoly⟩ := exists_card_exceptionalPrimChars_variable_polylog_le
  set m : ℕ := ⌈11 / θ⌉₊ + 1
  have hm_ge : 11 / θ ≤ (m : ℝ) := by dsimp [m]; push_cast; linarith [Nat.le_ceil (11 / θ)]
  refine ⟨C₀ * (2 ^ 11 * (m.factorial : ℝ)), by positivity, fun {q} hq ↦ ?_⟩
  have : NeZero q := ⟨by omega⟩
  have hbd := (hpoly hq hθ0 hθ1).2
  set L : ℝ := Real.log (q : ℝ)
  have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hL_gt1 : 1 < L := by
    dsimp [L]; rw [Real.lt_log_iff_exp_lt (by linarith)]; linarith [Real.exp_one_lt_d9]
  have hL_pos : 0 < L := by linarith
  set u : ℝ := L ^ θ
  have hu_gt1 : 1 < u := Real.one_lt_rpow hL_gt1 hθ0
  have hL_eq : L = u ^ (1 / θ) := by
    dsimp [u]; rw [← Real.rpow_mul hL_pos.le, mul_one_div_cancel hθ0.ne', Real.rpow_one]
  have hL11 : L ^ 11 ≤ u ^ m := by
    calc L ^ 11 = L ^ (11 : ℝ) := (Real.rpow_natCast L 11).symm
      _ = (u ^ (1 / θ)) ^ (11 : ℝ) := by rw [hL_eq]
      _ = u ^ (11 / θ) := by rw [← Real.rpow_mul (by positivity), one_div_mul_eq_div]
      _ ≤ u ^ m := (Real.rpow_le_rpow_of_exponent_le hu_gt1.le hm_ge).trans_eq
          (Real.rpow_natCast u m)
  have hfact : u ^ m ≤ (m.factorial : ℝ) * Real.exp u := by
    linarith [(div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))).mp
      (Real.pow_div_factorial_le_exp u (by positivity) m)]
  have hpoly_abs : (1 + L) ^ 11 ≤ (2 ^ 11 * (m.factorial : ℝ)) * Real.exp u :=
    ((pow_le_pow_left₀ (by linarith) (show 1 + L ≤ 2 * L by linarith) 11).trans_eq
      (mul_pow 2 L 11)).trans
      ((mul_le_mul_of_nonneg_left (hL11.trans hfact) (by positivity)).trans_eq (by ring))
  calc ((exceptionalPrimChars q (1 - L ^ (-(1 - θ))) (L ^ 3)).card : ℝ)
      ≤ C₀ * ((2 ^ 11 * (m.factorial : ℝ)) * Real.exp u) * Real.exp (128 * u) :=
        hbd.trans (by gcongr)
    _ = C₀ * (2 ^ 11 * (m.factorial : ℝ)) * Real.exp (129 * u) := by
        rw [show C₀ * ((2 ^ 11 * (m.factorial : ℝ)) * Real.exp u) * Real.exp (128 * u) =
          C₀ * (2 ^ 11 * (m.factorial : ℝ)) * (Real.exp u * Real.exp (128 * u)) by ring,
          ← Real.exp_add]; congr 2; ring

/-- **Pure-exponential variable-width zero-density bound for fixed-modulus nonprincipal Dirichlet
characters**: for every `θ ∈ (0, 1)`, there exists `C > 0` depending only on `θ` such that for all
`q ≥ 3`,
`#(exceptionalCharsMod q (1 - (log q)^(-(1 - θ))) ((log q)^3)) ≤ C * exp (129 * (log q)^θ)`. -/
theorem exists_card_exceptionalCharsMod_variable_exp_le {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q], 3 ≤ q →
      ((exceptionalCharsMod q (1 - (Real.log (q : ℝ)) ^ (-(1 - θ)))
          ((Real.log (q : ℝ)) ^ 3)).card : ℝ) ≤
        C * Real.exp (129 * (Real.log (q : ℝ)) ^ θ) := by
  obtain ⟨C, hC_pos, hprim⟩ := exists_card_exceptionalPrimChars_variable_exp_le hθ0 hθ1
  refine ⟨C, hC_pos, fun {q} _ hq ↦ ?_⟩
  have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hL_gt1 : 1 < Real.log (q : ℝ) := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]; linarith [Real.exp_one_lt_d9]
  have hσ_pos : 0 < 1 - (Real.log (q : ℝ)) ^ (-(1 - θ)) := by
    linarith [Real.rpow_lt_one_of_one_lt_of_neg hL_gt1 (show -(1 - θ) < 0 by linarith)]
  exact (Nat.cast_le.mpr (card_exceptionalCharsMod_le_exceptionalPrimChars q hσ_pos _)).trans
    (hprim hq)

/-! ### 3. Unconditional Euler-Product Prime Bridge and Uniform Bounds at `1 + 1 / log q` -/

/-- Explicit Mertens second bound `|∑_{p ≤ ⌊x⌋₊} 1 / p - log (log x)| ≤ 46` for `x ≥ 2`. -/
private lemma abs_sum_primesLE_one_div_sub_log_log_le_var {x : ℝ} (hx : 2 ≤ x) :
    |(∑ p ∈ Nat.primesLE ⌊x⌋₊, 1 / (p : ℝ)) - Real.log (Real.log x)| ≤ 46 := by
  have h2 := EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le
    (le_rfl : (2 : ℝ) ≤ 2)
  rw [EulerProduct.mertensSecondSum_two] at h2
  have hlog2_pos : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hll2_le0 : Real.log (Real.log 2) ≤ 0 :=
    Real.log_nonpos hlog2_pos.le (by linarith [Real.log_two_lt_d9])
  have hll2_gt : -1 < Real.log (Real.log 2) := by
    rw [Real.lt_log_iff_exp_lt hlog2_pos, Real.exp_neg]
    linarith [inv_strictAnti₀ two_pos (by linarith [Real.exp_one_gt_d9] : (2 : ℝ) < Real.exp 1),
      Real.log_two_gt_d9]
  have hdiv2 : 15 / Real.log 2 ≤ 22 := by
    rw [div_le_iff₀ hlog2_pos]; linarith [Real.log_two_gt_d9]
  have hdivx : 15 / Real.log x ≤ 22 :=
    (div_le_div_of_nonneg_left (by norm_num) hlog2_pos (Real.log_le_log two_pos hx)).trans hdiv2
  have hx_bd := EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hx
  rw [EulerProduct.mertensSecondSum_eq] at hx_bd
  rw [abs_le] at h2 hx_bd ⊢; exact ⟨by linarith, by linarith⟩

/-- Telescoping bound `∑_{n ∈ S} 1 / (n * (n - 1)) ≤ 1` for any finite subset `S ⊆ [2, ∞)`. -/
private lemma sum_inv_mul_sub_one_le_one {S : Finset ℕ} (hS : ∀ n ∈ S, 2 ≤ n) :
    ∑ n ∈ S, (1 : ℝ) / ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) ≤ 1 := by
  set N : ℕ := max 2 (S.sup id)
  have hsub : S ⊆ Finset.Icc 2 N := fun n hn ↦
    Finset.mem_Icc.mpr ⟨hS n hn, (Finset.le_sup (f := id) hn).trans (le_max_right 2 _)⟩
  have htel : ∀ M : ℕ, 2 ≤ M →
      ∑ n ∈ Finset.Icc 2 M, (1 : ℝ) / ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) = 1 - 1 / (M : ℝ) := by
    intro M hM; induction M, hM using Nat.le_induction with
    | base => norm_num
    | succ m hm ihm =>
      rw [Finset.sum_Icc_succ_top (by omega), ihm, Nat.add_sub_cancel]
      have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
      have hm1 : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
      have hcast : ((m + 1 : ℕ) : ℝ) - (m : ℝ) = 1 := by push_cast; ring
      field_simp [hm0.ne', hm1.ne']; linarith
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
    ((htel N (le_max_left 2 _)).le.trans (by linarith [show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity]))

/-- Uniform bound on non-prime `LSeries` terms of `n ↦ c n * χ.eulerLogCoeff n` for `1 ≤ Re s`
when `‖c n‖ ≤ 1`, via `ArithmeticFunction.vonMangoldt.summable_nonprime_div`. -/
private lemma sum_nonprime_term_eulerLogCoeff_le {q : ℕ} (χ : DirichletCharacter ℂ q)
    {c : ℕ → ℂ} (hc : ∀ n, ‖c n‖ ≤ 1) {s : ℂ} (hs : 1 ≤ s.re) (S : Finset ℕ) :
    ∑ n ∈ S.filter (fun n ↦ ¬ n.Prime),
      ‖LSeries.term (fun n ↦ c n * χ.eulerLogCoeff n) s n‖ ≤
        2 * ∑' n : ℕ, (if n.Prime then 0 else Λ n) / (n : ℝ) := by
  have hsum := ArithmeticFunction.vonMangoldt.summable_nonprime_div.mul_left 2
  refine ((Finset.sum_le_sum fun n hn ↦ ?_).trans
    (hsum.sum_le_tsum _ fun _ _ ↦ by split_ifs <;> positivity)).trans_eq tsum_mul_left
  have hnp : ¬ n.Prime := (Finset.mem_filter.mp hn).2
  rcases lt_or_ge n 2 with hlt | hn2
  · interval_cases n <;> simp [LSeries.term]
  · have hn0 : n ≠ 0 := by omega
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hlog_ge : 1 / 2 ≤ Real.log (n : ℝ) :=
      (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) ≤ Real.log 2).trans
        (Real.log_le_log two_pos (by exact_mod_cast hn2))
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
    have hcoeff : ‖c n * χ.eulerLogCoeff n‖ ≤ 2 * Λ n := by
      rw [norm_mul, eulerLogCoeff_apply, norm_div, norm_mul, Complex.norm_real,
        Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        Real.norm_of_nonneg hlog_pos.le, ← mul_div_assoc, div_le_iff₀ hlog_pos]
      have h1 : ‖c n‖ * (‖χ n‖ * Λ n) ≤ Λ n :=
        (mul_le_mul (hc n)
          (mul_le_mul_of_nonneg_right (χ.norm_le_one n) ArithmeticFunction.vonMangoldt_nonneg)
          (by positivity) zero_le_one).trans_eq (by ring)
      nlinarith [ArithmeticFunction.vonMangoldt_nonneg (n := n)]
    simp only [hnp, ↓reduceIte, LSeries.norm_term_eq, hn0]
    calc ‖c n * χ.eulerLogCoeff n‖ / (n : ℝ) ^ s.re
        ≤ (2 * Λ n) / (n : ℝ) ^ (1 : ℝ) :=
          div_le_div₀ (by positivity) hcoeff (Real.rpow_pos_of_pos hn_pos 1)
            (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) hs)
      _ = 2 * (Λ n / (n : ℝ)) := by rw [Real.rpow_one, mul_div_assoc]

/-- Pointwise bound `‖χ p * p^{-(1 + 1 / L)} - χ p / p‖ ≤ (log p / p) / L` for prime `p` and
`L > 0`. -/
private lemma norm_prime_cpow_one_add_inv_sub_div_le {q : ℕ} (χ : DirichletCharacter ℂ q)
    {p : ℕ} (hpr : p.Prime) {L : ℝ} (hL : 0 < L) :
    ‖χ p * (p : ℂ) ^ (-((1 + 1 / L : ℝ) : ℂ)) - χ p / (p : ℂ)‖ ≤
      (Real.log (p : ℝ) / (p : ℝ)) / L := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hpr.pos
  set u : ℝ := Real.log (p : ℝ) / L
  have hu_nn : 0 ≤ u := div_nonneg (Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)) hL.le
  have hterm : χ p * (p : ℂ) ^ (-((1 + 1 / L : ℝ) : ℂ)) - χ p / (p : ℂ) =
      χ p * ((((p : ℝ)⁻¹ * (Real.exp (-u) - 1) : ℝ) : ℂ)) := by
    have hcpow : (p : ℂ) ^ (-((1 + 1 / L : ℝ) : ℂ)) = (((p : ℝ) ^ (-(1 + 1 / L)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, ← Complex.ofReal_cpow hp_pos.le]
    have hrpow : (p : ℝ) ^ (-(1 + 1 / L)) = (p : ℝ)⁻¹ * Real.exp (-u) := by
      rw [show -(1 + 1 / L) = (-1 : ℝ) + -(1 / L) by ring, Real.rpow_add hp_pos,
        Real.rpow_neg_one, Real.rpow_def_of_pos hp_pos]
      congr 2; dsimp [u]; ring
    rw [hcpow, hrpow, div_eq_mul_inv (χ p), ← Complex.ofReal_natCast, ← Complex.ofReal_inv]
    push_cast; ring
  rw [hterm, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos (inv_pos.mpr hp_pos)]
  have hexp_sub : |Real.exp (-u) - 1| ≤ u := by
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (by linarith))), neg_sub]
    linarith [Real.add_one_le_exp (-u)]
  exact (mul_le_mul (χ.norm_le_one p) (mul_le_mul_of_nonneg_left hexp_sub (by positivity))
    (by positivity) zero_le_one).trans_eq (by dsimp [u]; ring)

/-- Finite prime-tail bound `∑_{p ∈ P} p^{-(1 + 1 / log x)} ≤ 93` for primes `p > ⌊x⌋₊` (`x ≥ 3`),
via pairwise-disjoint power shells `(x^{k+1}, x^{k+2}]`. -/
private lemma sum_primes_gt_rpow_one_add_inv_log_le {x : ℝ} (hx : 3 ≤ x) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ ⌊x⌋₊ < p) :
    ∑ p ∈ P, (p : ℝ) ^ (-(1 + 1 / Real.log x)) ≤ 93 := by
  classical
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  set K : ℕ := P.sup id + 1
  let Shell : ℕ → Finset ℕ := fun k ↦
    Nat.primesLE ⌊x ^ (k + 2)⌋₊ \ Nat.primesLE ⌊x ^ (k + 1)⌋₊
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (K + 1)) : Set ℕ) Shell :=
    fun k₁ _ k₂ _ hne ↦ by
      change Disjoint _ _; rw [Finset.disjoint_left]; intro p hp1 hp2
      rw [Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE] at hp1 hp2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hp2.2 ⟨hp1.1.1.trans (Nat.floor_mono (pow_le_pow_right₀ (by linarith) (by omega))),
          hp1.1.2⟩
      · exact hp1.2 ⟨hp2.1.1.trans (Nat.floor_mono (pow_le_pow_right₀ (by linarith) (by omega))),
          hp2.1.2⟩
  have hcover : P ⊆ (Finset.range (K + 1)).biUnion Shell := fun p hp ↦ by
    obtain ⟨hpr, hgt⟩ := hP p hp
    have hpK : p ≤ ⌊x ^ (K + 2)⌋₊ := Nat.le_floor <| by
      have hp_le : p ≤ K + 2 := (Finset.le_sup (f := id) hp).trans (by omega)
      have h3pow : K + 2 ≤ 3 ^ (K + 2) := (Nat.lt_pow_self (by omega)).le
      exact (Nat.cast_le.mpr (hp_le.trans h3pow)).trans
        (by simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) hx (K + 2))
    have hex : ∃ k : ℕ, p ≤ ⌊x ^ (k + 2)⌋₊ := ⟨K, hpK⟩
    set k : ℕ := Nat.find hex
    have hk_le : k ≤ K := Nat.find_min' hex hpK
    have hk_not : ¬ p ≤ ⌊x ^ (k + 1)⌋₊ := by
      rcases eq_or_ne k 0 with hk0 | hk0
      · rw [hk0, zero_add, pow_one]; omega
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk0
        simpa [hm] using Nat.find_min hex (show m < k by omega)
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (by omega),
      Finset.mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.find_spec hex, hpr⟩,
        fun hm ↦ hk_not (Nat.mem_primesLE.mp hm).1⟩⟩
  have hshell_bd : ∀ k : ℕ, ∑ p ∈ Shell k, (p : ℝ) ^ (-(1 + 1 / Real.log x)) ≤
      93 * (1 / 2 : ℝ) ^ (k + 1) := fun k ↦ by
    have hpt : ∀ p ∈ Shell k,
        (p : ℝ) ^ (-(1 + 1 / Real.log x)) ≤ (1 / (p : ℝ)) * (1 / 2 : ℝ) ^ (k + 1) := by
      intro p hp
      obtain ⟨hp_in, hp_out⟩ := Finset.mem_sdiff.mp hp
      have hpr : p.Prime := (Nat.mem_primesLE.mp hp_in).2
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hpr.pos
      have hgt_fl : ⌊x ^ (k + 1)⌋₊ < p :=
        not_le.mp fun hle ↦ hp_out (Nat.mem_primesLE.mpr ⟨hle, hpr⟩)
      have hx_lt_p : x ^ (k + 1) < (p : ℝ) :=
        (Nat.lt_floor_add_one (x ^ (k + 1))).trans_le (by exact_mod_cast hgt_fl)
      have h1 : (p : ℝ) ^ (-(1 / Real.log x)) ≤ (x ^ (k + 1)) ^ (-(1 / Real.log x)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hx_lt_p.le
          (neg_nonpos.mpr (div_nonneg zero_le_one hlogx_pos.le))
      have h2 : (x ^ (k + 1)) ^ (-(1 / Real.log x)) = (Real.exp (-1)) ^ (k + 1) := by
        rw [Real.rpow_def_of_pos (by positivity), Real.log_pow, ← Real.exp_natCast_mul]
        congr 1; field_simp [hlogx_pos.ne']
      have h3 : Real.exp (-1) ≤ 1 / 2 := by
        rw [Real.exp_neg, one_div]; exact inv_anti₀ two_pos (by linarith [Real.exp_one_gt_d9])
      rw [show -(1 + 1 / Real.log x) = (-1 : ℝ) + -(1 / Real.log x) by ring,
        Real.rpow_add hp_pos, Real.rpow_neg_one, ← one_div (p : ℝ)]
      exact mul_le_mul_of_nonneg_left
        ((h1.trans_eq h2).trans (pow_le_pow_left₀ (Real.exp_pos _).le h3 (k + 1))) (by positivity)
    have hrec_shell : ∑ p ∈ Shell k, (1 / (p : ℝ)) ≤ 93 := by
      have hsub_pr : Nat.primesLE ⌊x ^ (k + 1)⌋₊ ⊆ Nat.primesLE ⌊x ^ (k + 2)⌋₊ := fun p hp ↦
        Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans (Nat.floor_mono
          (pow_le_pow_right₀ (by linarith) (by omega))), (Nat.mem_primesLE.mp hp).2⟩
      have hsdiff : ∑ p ∈ Shell k, (1 / (p : ℝ)) +
          ∑ p ∈ Nat.primesLE ⌊x ^ (k + 1)⌋₊, (1 / (p : ℝ)) =
          ∑ p ∈ Nat.primesLE ⌊x ^ (k + 2)⌋₊, (1 / (p : ℝ)) := Finset.sum_sdiff hsub_pr
      have hx1 : 2 ≤ x ^ (k + 1) := (by norm_num : (2 : ℝ) ≤ 3).trans
        ((le_self_pow₀ (by linarith) (by omega)).trans (pow_le_pow_left₀ (by norm_num) hx _))
      have hx2 : 2 ≤ x ^ (k + 2) :=
        hx1.trans (pow_le_pow_right₀ (by linarith) (show k + 1 ≤ k + 2 by omega))
      have hm1 := (abs_le.mp (abs_sum_primesLE_one_div_sub_log_log_le_var hx1)).1
      have hm2 := (abs_le.mp (abs_sum_primesLE_one_div_sub_log_log_le_var hx2)).2
      have hll_diff : Real.log (Real.log (x ^ (k + 2))) -
          Real.log (Real.log (x ^ (k + 1))) ≤ 1 := by
        rw [Real.log_pow, Real.log_pow, Real.log_mul (by positivity) hlogx_pos.ne',
          Real.log_mul (by positivity) hlogx_pos.ne']
        have hlog_le := Real.log_le_log (by positivity)
          (show ((k + 2 : ℕ) : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ) by push_cast; linarith)
        rw [Real.log_mul two_ne_zero (by positivity)] at hlog_le
        linarith [Real.log_two_lt_d9]
      linarith
    exact (Finset.sum_le_sum hpt).trans ((Finset.sum_mul _ _ _).symm.le.trans (by gcongr))
  have hg : ∑ k ∈ Finset.range (K + 1), (1 / 2 : ℝ) ^ k ≤ 2 :=
    ((summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).sum_le_tsum
      (Finset.range (K + 1)) (fun _ _ ↦ by positivity)).trans_eq (by
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num)
  calc ∑ p ∈ P, (p : ℝ) ^ (-(1 + 1 / Real.log x))
      ≤ ∑ k ∈ Finset.range (K + 1), ∑ p ∈ Shell k, (p : ℝ) ^ (-(1 + 1 / Real.log x)) :=
        (Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ ↦ by positivity).trans_eq
          (Finset.sum_biUnion hdisj)
    _ ≤ (93 / 2 : ℝ) * ∑ k ∈ Finset.range (K + 1), (1 / 2 : ℝ) ^ k :=
        (Finset.sum_le_sum fun k _ ↦ hshell_bd k).trans_eq (by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ]; ring)
    _ ≤ 93 := by linarith

/-- Exponential representation of any finite prime Euler product on `Re s ≥ 1`. -/
private lemma prod_primes_one_sub_cpow_eq_exp {q : ℕ} (χ : DirichletCharacter ℂ q)
    {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {s : ℂ} (hs : 1 ≤ s.re) :
    ∃ w : ℂ, ‖w‖ ≤ 2 ∧
      ∏ p ∈ S, (1 - χ p * (p : ℂ) ^ (-s)) =
        Complex.exp (-(∑ p ∈ S, χ p * (p : ℂ) ^ (-s)) + w) := by
  let z : ℕ → ℂ := fun p ↦ χ p * (p : ℂ) ^ (-s)
  have hz_half : ∀ p ∈ S, ‖z p‖ ≤ 1 / (p : ℝ) ∧ 1 / (p : ℝ) ≤ 1 / 2 := fun p hp ↦ by
    have hpr : p.Prime := hS p hp
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hpr.pos
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
    refine ⟨?_, one_div_le_one_div_of_le two_pos hp2⟩
    dsimp only [z]
    rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos, neg_re]
    exact (mul_le_mul (χ.norm_le_one p)
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (show -s.re ≤ -1 by linarith))
      (by positivity) zero_le_one).trans_eq (by rw [one_mul, Real.rpow_neg_one, one_div])
  have hne0 : ∀ p ∈ S, 1 - z p ≠ 0 := fun p hp h0 ↦ by
    have h1 : ‖z p‖ = 1 := by rw [← sub_eq_zero.mp h0, norm_one]
    linarith [(hz_half p hp).1, (hz_half p hp).2]
  set w : ℂ := ∑ p ∈ S, (Complex.log (1 - z p) + z p)
  refine ⟨w, ?_, ?_⟩
  · have hpt : ∀ p ∈ S, ‖Complex.log (1 - z p) + z p‖ ≤
        1 / ((p : ℝ) * ((p - 1 : ℕ) : ℝ)) := fun p hp ↦ by
      have hpr := hS p hp
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hpr.pos
      have hp1_pos : (0 : ℝ) < (p - 1 : ℕ) := Nat.cast_pos.mpr (by have := hpr.two_le; omega)
      have hp1_le : ((p - 1 : ℕ) : ℝ) ≤ p := by exact_mod_cast Nat.sub_le p 1
      obtain ⟨h1, h2⟩ := hz_half p hp
      rw [show ‖Complex.log (1 - z p) + z p‖ = ‖-Complex.log (1 - z p) - z p‖ by
        rw [← norm_neg]; congr 1; ring]
      exact (Complex.norm_neg_log_one_sub_sub_le (h1.trans h2)).trans
        ((pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
          ((one_div_pow (p : ℝ) 2).le.trans
            (one_div_le_one_div_of_le (mul_pos hp_pos hp1_pos) (by nlinarith))))
    exact ((norm_sum_le _ _).trans (Finset.sum_le_sum hpt)).trans
      ((sum_inv_mul_sub_one_le_one fun p hp ↦ (hS p hp).two_le).trans (by norm_num))
  · rw [show ∏ p ∈ S, (1 - z p) = Complex.exp (∑ p ∈ S, Complex.log (1 - z p)) by
      rw [Complex.exp_sum]
      exact Finset.prod_congr rfl fun p hp ↦ (Complex.exp_log (hne0 p hp)).symm]
    congr 1; dsimp only [w]
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Nonvanishing of `DirichletCharacter.LFunction` on the open half-plane `1 < Re s` for every
modulus `q ≥ 1` and every character `χ` (principal or nonprincipal). -/
theorem LFunction_ne_zero_of_one_lt_re {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) : χ.LFunction s ≠ 0 := by
  rw [← χ.exp_LSeries_eulerLogCoeff hs]
  exact Complex.exp_ne_zero _

/-- **Unconditional Euler-product prime-sum bridge at `s = 1 + 1 / log x`**:
there exists an absolute constant `C₀ > 0` such that for every modulus `q ≥ 1`, every Dirichlet
character `χ` modulo `q` (principal or nonprincipal), and every `x ≥ 3`,
`χ.LFunction (1 + 1 / (Real.log x : ℂ))` equals
`Complex.exp ((∑ p ∈ Nat.primesLE ⌊x⌋₊, χ p / (p : ℂ)) + z)` for some `z : ℂ` with `‖z‖ ≤ C₀`. -/
theorem exists_exp_sum_primesLE_eq_LFunction_one_add_inv_log :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {x : ℝ},
      3 ≤ x → ∃ z : ℂ, ‖z‖ ≤ C₀ ∧
        χ.LFunction (1 + 1 / (Real.log x : ℂ)) =
          Complex.exp ((∑ p ∈ Nat.primesLE ⌊x⌋₊, χ p / (p : ℂ)) + z) := by
  set C_np : ℝ := 2 * ∑' n : ℕ, (if n.Prime then 0 else Λ n) / (n : ℝ)
  have hC_np_nn : 0 ≤ C_np :=
    mul_nonneg zero_le_two (tsum_nonneg fun _ ↦ by split_ifs <;> positivity)
  refine ⟨C_np + 110, by linarith, fun {q} _ χ {x} hx ↦ ?_⟩
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  set σ₁ : ℝ := 1 + 1 / Real.log x
  set s₁ : ℂ := 1 + 1 / (Real.log x : ℂ)
  have hs₁_eq : s₁ = (σ₁ : ℂ) := by dsimp [s₁, σ₁]; push_cast; rfl
  have hs₁_re : s₁.re = σ₁ := by rw [hs₁_eq, ofReal_re]
  have hσ₁_gt1 : 1 < σ₁ := lt_add_of_pos_right 1 (div_pos one_pos hlogx_pos)
  have hs₁_gt1 : 1 < s₁.re := by rwa [hs₁_re]
  set z : ℂ := LSeries χ.eulerLogCoeff s₁ - ∑ p ∈ Nat.primesLE ⌊x⌋₊, χ p / (p : ℂ)
  refine ⟨z, ?_, by rw [← χ.exp_LSeries_eulerLogCoeff hs₁_gt1]; congr 1; dsimp [z]; ring⟩
  have hsum_L : Summable fun n : ℕ ↦ LSeries.term χ.eulerLogCoeff s₁ n :=
    χ.LSeriesSummable_eulerLogCoeff hs₁_gt1
  have hz_split : z =
      (∑ p ∈ Nat.primesLE ⌊x⌋₊, (LSeries.term χ.eulerLogCoeff s₁ p - χ p / (p : ℂ))) +
        ∑' n : ↑((Nat.primesLE ⌊x⌋₊ : Set ℕ)ᶜ), LSeries.term χ.eulerLogCoeff s₁ n.val := by
    dsimp only [z, LSeries]
    rw [← hsum_L.sum_add_tsum_compl (s := Nat.primesLE ⌊x⌋₊), Finset.sum_sub_distrib]; ring
  have hhead : ‖∑ p ∈ Nat.primesLE ⌊x⌋₊,
      (LSeries.term χ.eulerLogCoeff s₁ p - χ p / (p : ℂ))‖ ≤ 8 := by
    have hpt : ∀ p ∈ Nat.primesLE ⌊x⌋₊,
        ‖LSeries.term χ.eulerLogCoeff s₁ p - χ p / (p : ℂ)‖ ≤
          (Real.log (p : ℝ) / (p : ℝ)) / Real.log x := fun p hp ↦ by
      have hpr := (Nat.mem_primesLE.mp hp).2
      rw [LSeries.term_of_ne_zero hpr.ne_zero, χ.eulerLogCoeff_prime hpr, hs₁_eq,
        div_eq_mul_inv (χ p), ← Complex.cpow_neg]
      exact norm_prime_cpow_one_add_inv_sub_div_le χ hpr hlogx_pos
    set S_h : ℝ := ∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log (p : ℝ) / (p : ℝ)
    have hmert : S_h ≤ Real.log x + 7 := by
      linarith [(abs_le.mp (EulerProduct.abs_sum_primesLE_log_div_sub_log_le
        (by linarith : 2 ≤ x))).2]
    have hlogx_gt1 : 1 < Real.log x := by
      rw [Real.lt_log_iff_exp_lt (by linarith)]; linarith [Real.exp_one_lt_d9]
    exact ((norm_sum_le _ _).trans (Finset.sum_le_sum hpt)).trans
      ((Finset.sum_div _ _ _).symm.le.trans ((div_le_iff₀ hlogx_pos).mpr (by linarith)))
  have htail : ‖∑' n : ↑((Nat.primesLE ⌊x⌋₊ : Set ℕ)ᶜ),
      LSeries.term χ.eulerLogCoeff s₁ n.val‖ ≤ C_np + 93 := by
    have hsum_compl : Summable fun n : ↑((Nat.primesLE ⌊x⌋₊ : Set ℕ)ᶜ) ↦
        ‖LSeries.term χ.eulerLogCoeff s₁ n.val‖ :=
      hsum_L.norm.comp_injective Subtype.val_injective
    refine (norm_tsum_le_tsum_norm hsum_compl).trans (hsum_compl.tsum_le_of_sum_le fun F ↦ ?_)
    classical
    let S : Finset ℕ := F.image Subtype.val
    have hF_eq : ∑ u ∈ F, ‖LSeries.term χ.eulerLogCoeff s₁ u.val‖ =
        ∑ n ∈ S, ‖LSeries.term χ.eulerLogCoeff s₁ n‖ :=
      (Finset.sum_image (f := fun n : ℕ ↦ ‖LSeries.term χ.eulerLogCoeff s₁ n‖)
        fun _ _ _ _ h ↦ Subtype.ext h).symm
    have hS_not : ∀ n ∈ S, n ∉ Nat.primesLE ⌊x⌋₊ := fun n hn ↦ by
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hn; exact u.property
    rw [hF_eq, ← Finset.sum_filter_add_sum_filter_not S Nat.Prime]
    have hP_bd : ∑ p ∈ S.filter Nat.Prime, ‖LSeries.term χ.eulerLogCoeff s₁ p‖ ≤ 93 := by
      refine (Finset.sum_le_sum fun p hp ↦ ?_).trans
        (sum_primes_gt_rpow_one_add_inv_log_le hx fun p hp ↦ ?_)
      · have hpr : p.Prime := (Finset.mem_filter.mp hp).2
        have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hpr.pos
        rw [LSeries.norm_term_eq, ite_eq_right_iff.mpr fun h ↦ absurd h hpr.ne_zero, hs₁_re,
          Real.rpow_neg hp_pos.le, div_eq_mul_inv]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (χ.norm_eulerLogCoeff_le_one p)
          (inv_nonneg.mpr (Real.rpow_nonneg hp_pos.le σ₁))
      · obtain ⟨hpS, hpr⟩ := Finset.mem_filter.mp hp
        exact ⟨hpr, not_le.mp fun hle ↦ hS_not p hpS (Nat.mem_primesLE.mpr ⟨hle, hpr⟩)⟩
    have hNP_bd : ∑ n ∈ S.filter (fun n ↦ ¬ n.Prime),
        ‖LSeries.term χ.eulerLogCoeff s₁ n‖ ≤ C_np := by
      simpa [one_mul, C_np] using
        sum_nonprime_term_eulerLogCoeff_le χ (c := fun _ ↦ 1) (by simp) hs₁_gt1.le S
    linarith
  rw [hz_split]; exact (norm_add_le _ _).trans (by linarith)

/-- **Unconditional real-part logarithm bridge at `s = 1 + 1 / log x`**:
there exists an absolute constant `C₀ > 0` such that for every modulus `q ≥ 1`, every Dirichlet
character `χ` modulo `q`, and every `x ≥ 3`,
`|Real.log ‖χ.LFunction (1 + 1 / (Real.log x : ℂ))‖ - ∑_{p ≤ ⌊x⌋₊} (χ p).re / p| ≤ C₀`. -/
theorem exists_abs_log_norm_LFunction_one_add_inv_log_sub_le :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {x : ℝ},
      3 ≤ x →
      |Real.log ‖χ.LFunction (1 + 1 / (Real.log x : ℂ))‖ -
          ∑ p ∈ Nat.primesLE ⌊x⌋₊, (χ p).re / (p : ℝ)| ≤ C₀ := by
  obtain ⟨C₀, hC₀, hexp⟩ := exists_exp_sum_primesLE_eq_LFunction_one_add_inv_log
  refine ⟨C₀, hC₀, fun {q} _ χ {x} hx ↦ ?_⟩
  obtain ⟨z, hz, hL⟩ := hexp χ hx
  rw [hL, Complex.norm_exp, Real.log_exp, add_re]
  have hre : (∑ p ∈ Nat.primesLE ⌊x⌋₊, χ p / (p : ℂ)).re =
      ∑ p ∈ Nat.primesLE ⌊x⌋₊, (χ p).re / (p : ℝ) := by
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [← Complex.ofReal_natCast, div_ofReal_re]
  rw [hre, add_sub_cancel_left]
  exact (Complex.abs_re_le_norm z).trans hz

/-- Two-sided bound `|Real.log ‖L(1 + 1 / log q, χ)‖| ≤ C₀ + 46 + log (log q)` for `q ≥ 3`. -/
private lemma abs_log_norm_LFunction_one_add_inv_log_le {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 3 ≤ q) {C₀ : ℝ}
    (hbd : |Real.log ‖χ.LFunction (1 + 1 / (Real.log (q : ℝ) : ℂ))‖ -
        ∑ p ∈ Nat.primesLE ⌊(q : ℝ)⌋₊, (χ p).re / (p : ℝ)| ≤ C₀) :
    |Real.log ‖χ.LFunction (1 + 1 / (Real.log (q : ℝ) : ℂ))‖| ≤
      (C₀ + 46) + Real.log (Real.log (q : ℝ)) := by
  have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  rw [Nat.floor_natCast] at hbd
  have hsum_abs : |∑ p ∈ Nat.primesLE q, (χ p).re / (p : ℝ)| ≤
      ∑ p ∈ Nat.primesLE q, 1 / (p : ℝ) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ by
      rw [abs_div, Nat.abs_cast]
      exact div_le_div_of_nonneg_right ((Complex.abs_re_le_norm _).trans (χ.norm_le_one p))
        (Nat.cast_nonneg p))
  have hm := (abs_le.mp (abs_sum_primesLE_one_div_sub_log_log_le_var
    (x := (q : ℝ)) (by linarith))).2
  rw [Nat.floor_natCast] at hm
  rw [abs_le] at hbd hsum_abs ⊢
  exact ⟨by linarith, by linarith⟩

/-- **Uniform upper bound `‖L(1 + 1 / log q, χ)‖ ≤ C * log q`** across all moduli `q ≥ 3` and all
Dirichlet characters `χ` modulo `q` (both principal and nonprincipal). -/
theorem exists_norm_LFunction_one_add_inv_log_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
      3 ≤ q → ‖χ.LFunction (1 + 1 / (Real.log (q : ℝ) : ℂ))‖ ≤ C * Real.log (q : ℝ) := by
  obtain ⟨C₀, _, hlog⟩ := exists_abs_log_norm_LFunction_one_add_inv_log_sub_le
  refine ⟨Real.exp (C₀ + 46), Real.exp_pos _, fun {q} _ χ hq ↦ ?_⟩
  have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hL_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by linarith)
  have hs₁_gt1 : 1 < (1 + 1 / (Real.log (q : ℝ) : ℂ)).re := by
    rw [show (1 + 1 / (Real.log (q : ℝ) : ℂ)) = ((1 + 1 / Real.log (q : ℝ) : ℝ) : ℂ) by
      push_cast; rfl, ofReal_re]
    exact lt_add_of_pos_right 1 (div_pos one_pos hL_pos)
  have hpos : 0 < ‖χ.LFunction (1 + 1 / (Real.log (q : ℝ) : ℂ))‖ :=
    norm_pos_iff.mpr (LFunction_ne_zero_of_one_lt_re χ hs₁_gt1)
  have habs := (abs_le.mp (abs_log_norm_LFunction_one_add_inv_log_le χ hq (hlog χ hq3))).2
  calc ‖χ.LFunction (1 + 1 / (Real.log (q : ℝ) : ℂ))‖
      = Real.exp (Real.log ‖χ.LFunction (1 + 1 / (Real.log (q : ℝ) : ℂ))‖) :=
        (Real.exp_log hpos).symm
    _ ≤ Real.exp ((C₀ + 46) + Real.log (Real.log (q : ℝ))) := Real.exp_le_exp.mpr habs
    _ = Real.exp (C₀ + 46) * Real.log (q : ℝ) := by rw [Real.exp_add, Real.exp_log hL_pos]

/-- **Uniform lower bound `c / log q ≤ ‖L(1 + 1 / log q, χ)‖`** across all moduli `q ≥ 3` and all
Dirichlet characters `χ` modulo `q` (including real and principal characters). -/
theorem exists_inv_log_le_norm_LFunction_one_add_inv_log :
    ∃ c : ℝ, 0 < c ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
      3 ≤ q → c / Real.log (q : ℝ) ≤ ‖χ.LFunction (1 + 1 / (Real.log (q : ℝ) : ℂ))‖ := by
  obtain ⟨C₀, _, hlog⟩ := exists_abs_log_norm_LFunction_one_add_inv_log_sub_le
  refine ⟨Real.exp (-(C₀ + 46)), Real.exp_pos _, fun {q} _ χ hq ↦ ?_⟩
  have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hL_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by linarith)
  have hs₁_gt1 : 1 < (1 + 1 / (Real.log (q : ℝ) : ℂ)).re := by
    rw [show (1 + 1 / (Real.log (q : ℝ) : ℂ)) = ((1 + 1 / Real.log (q : ℝ) : ℝ) : ℂ) by
      push_cast; rfl, ofReal_re]
    exact lt_add_of_pos_right 1 (div_pos one_pos hL_pos)
  have hpos : 0 < ‖χ.LFunction (1 + 1 / (Real.log (q : ℝ) : ℂ))‖ :=
    norm_pos_iff.mpr (LFunction_ne_zero_of_one_lt_re χ hs₁_gt1)
  have habs := (abs_le.mp (abs_log_norm_LFunction_one_add_inv_log_le χ hq (hlog χ hq3))).1
  calc Real.exp (-(C₀ + 46)) / Real.log (q : ℝ)
      = Real.exp (-(C₀ + 46) - Real.log (Real.log (q : ℝ))) := by
        rw [Real.exp_sub, Real.exp_log hL_pos]
    _ ≤ Real.exp (Real.log ‖χ.LFunction (1 + 1 / (Real.log (q : ℝ) : ℂ))‖) :=
        Real.exp_le_exp.mpr (by linarith)
    _ = ‖χ.LFunction (1 + 1 / (Real.log (q : ℝ) : ℂ))‖ := Real.exp_log hpos

/-- **Uniform lower bound for `L(1 + 1 / log q, χ) * ∏_{p ≤ q} (1 - χ p / p)`**:
there exists an absolute constant `c > 0` such that for every modulus `q ≥ 3` and every Dirichlet
character `χ` modulo `q`, `c ≤ ‖χ.LFunction (1 + 1 / log q) * ∏_{p ≤ q} (1 - χ p / p)‖`. -/
theorem exists_le_norm_LFunction_one_add_inv_log_mul_prod :
    ∃ c : ℝ, 0 < c ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
      3 ≤ q →
      c ≤ ‖χ.LFunction (1 + 1 / (Real.log (q : ℝ) : ℂ)) *
            ∏ p ∈ Nat.primesLE q, (1 - χ p / (p : ℂ))‖ := by
  obtain ⟨C₀, _, hexp⟩ := exists_exp_sum_primesLE_eq_LFunction_one_add_inv_log
  refine ⟨Real.exp (-(C₀ + 2)), Real.exp_pos _, fun {q} _ χ hq ↦ ?_⟩
  have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  obtain ⟨z, hz, hL⟩ := hexp χ hq3
  rw [Nat.floor_natCast] at hL
  obtain ⟨w, hw, hprod⟩ := prod_primes_one_sub_cpow_eq_exp χ
    (S := Nat.primesLE q) (fun _ hp ↦ (Nat.mem_primesLE.mp hp).2) (s := 1) (by simp)
  have hprod' : ∏ p ∈ Nat.primesLE q, (1 - χ p / (p : ℂ)) =
      Complex.exp (-(∑ p ∈ Nat.primesLE q, χ p / (p : ℂ)) + w) := by
    have hcongr : ∀ p : ℕ, χ p * (p : ℂ) ^ (-(1 : ℂ)) = χ p / (p : ℂ) := fun p ↦ by
      rw [cpow_neg_one, div_eq_mul_inv]
    simpa only [hcongr] using hprod
  rw [hL, hprod', ← Complex.exp_add,
    show ((∑ p ∈ Nat.primesLE q, χ p / (p : ℂ)) + z) +
      (-(∑ p ∈ Nat.primesLE q, χ p / (p : ℂ)) + w) = z + w by ring,
    Complex.norm_exp]
  have hre : -‖z + w‖ ≤ (z + w).re :=
    neg_le.mp ((le_abs_self _).trans ((abs_neg _).trans_le (Complex.abs_re_le_norm _)))
  have hzw : ‖z + w‖ ≤ C₀ + 2 := (norm_add_le z w).trans (add_le_add hz hw)
  exact Real.exp_le_exp.mpr (by linarith)

/-- **Single-character lower bound at `s = 1 + 1 / log q`**: there exists an absolute constant
`c > 0` such that for all `q ≥ 3` and all `χ` modulo `q`,
`c / (√q * log q) ≤ ‖χ.LFunction (1 + 1 / log q)‖ * ‖∏_{p ≤ q} (1 - χ p / p)‖`. -/
theorem exists_div_sqrt_log_le_norm_LFunction_mul_prod :
    ∃ c : ℝ, 0 < c ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
      3 ≤ q →
      c / (Real.sqrt (q : ℝ) * Real.log (q : ℝ)) ≤
        ‖χ.LFunction (1 + 1 / (Real.log (q : ℝ) : ℂ))‖ *
          ‖∏ p ∈ Nat.primesLE q, (1 - χ p / (p : ℂ))‖ := by
  obtain ⟨c, hc, hbd⟩ := exists_le_norm_LFunction_one_add_inv_log_mul_prod
  refine ⟨c, hc, fun {q} _ χ hq ↦ ?_⟩
  have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hprod_ge1 : 1 ≤ Real.sqrt (q : ℝ) * Real.log (q : ℝ) :=
    one_le_mul_of_one_le_of_one_le
      ((Real.le_sqrt zero_le_one (by linarith)).mpr (by linarith))
      ((Real.le_log_iff_exp_le (by linarith)).mpr (by linarith [Real.exp_one_lt_d9]))
  rw [← norm_mul]
  exact (div_le_self hc.le hprod_ge1).trans (hbd χ hq)

end DirichletCharacter
