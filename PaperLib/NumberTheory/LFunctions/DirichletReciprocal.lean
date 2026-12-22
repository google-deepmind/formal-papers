module

public import PaperLib.NumberTheory.RiemannHypothesis.DirichletQuasi

import PaperLib.Analysis.Complex.ThreeCircles
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import PaperLib.NumberTheory.LFunctions.DirichletBounds
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.NumberTheory.LSeries.Nonvanishing
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.NumberTheory.DirichletCharacter.LFunction.ChangeLevel

/-!
# Uniform Sub-Polynomial Reciprocal Bounds for Dirichlet $L$-Functions

This module defines the repaired reciprocal `DirichletCharacter.invLFunction χ s` of the continued
Dirichlet $L$-function `χ.LFunction` (taking the value `0` at the simple pole `s = 1` when `χ = 1`,
where `1 / L(s, χ)` has a removable singularity), proves its holomorphy on zero-free regions, and
establishes uniform `(q * (|t| + 4)) ^ ε` upper bounds on local zero-free rectangles via the
Borel–Carathéodory theorem (`Mathlib.Analysis.Complex.BorelCaratheodory`) and Hadamard's
three-circles theorem (`PaperLib.Analysis.Complex.ThreeCircles`), together with the global
half-plane corollary under `GeneralizedQuasiRiemannHypothesis a`.

## Main declarations

* `DirichletCharacter.invLFunction`, `DirichletCharacter.invLFunction_def`,
  `DirichletCharacter.invLFunction_eq_inv_of_ne_one`,
  `DirichletCharacter.invLFunction_eq_inv_of_s_ne_one`, `DirichletCharacter.invLFunction_one_one`,
  `DirichletCharacter.invLFunction_eq_inv_of_one_lt_re`,
  `DirichletCharacter.differentiableAt_invLFunction`,
  `DirichletCharacter.differentiableOn_invLFunction_of_zeroFree`: repaired reciprocal `1 / L(s, χ)`
  and its holomorphy away from zeros of `χ.LFunction` (including at `s = 1` for principal `χ`).
* `DirichletCharacter.exists_prod_primeFactors_inv_sub_rpow_le`,
  `DirichletCharacter.invLFunction_eq_primitiveCharacter_mul`,
  `DirichletCharacter.exists_norm_invLFunction_le_primitiveCharacter`: Euler-factor reciprocal
  sub-polynomial growth bound and reduction from an arbitrary character to its associated primitive
  character on `Re s ≥ 1 / 2`.
* `DirichletCharacter.norm_invLFunction_le_four_of_two_le_re`: uniform bound
  `‖invLFunction χ s‖ ≤ 4` on `Re s ≥ 2`.
* `DirichletCharacter.exists_norm_invLFunction_le_of_zeroFree_box`: uniform sub-polynomial bound
  `‖invLFunction χ (σ + t₀ * I)‖ ≤ C * (q * (|t₀| + 4)) ^ ε` on any local zero-free rectangle
  `(σ₀, 1) × [t₀ - 4, t₀ + 4]` (`1 / 2 ≤ σ₀ ≤ 1`) at abscissae `σ₀ + η ≤ σ ≤ 2`.
* `DirichletCharacter.exists_norm_invLFunction_le_of_generalizedQuasiRiemannHypothesis`: global
  corollary giving `‖invLFunction χ s‖ ≤ C * (q * (|s.im| + 4)) ^ ε` uniformly for all moduli `q`,
  characters `χ`, and `s` with `a + η ≤ s.re` under `GeneralizedQuasiRiemannHypothesis a`
  (`1 / 2 ≤ a`).

## References

* Wei Zhang, *On an exponential sum related to the Möbius function*, arXiv:2204.04613 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Complex Real Filter Set Finset Metric
open scoped Topology

namespace DirichletCharacter

/-! ### Section 1: Repaired reciprocal `invLFunction` and holomorphy -/

/-- The repaired reciprocal `1 / L(s, χ)` of a continued Dirichlet $L$-function, taking the value
`0` at the simple pole `s = 1` when `χ = 1` (removing the apparent singularity) and
`(χ.LFunction s)⁻¹` everywhere else. -/
noncomputable def invLFunction {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  let _ : Decidable (χ = 1 ∧ s = 1) := Classical.propDecidable _
  if χ = 1 ∧ s = 1 then 0 else (χ.LFunction s)⁻¹

/-- Definitional expansion of `DirichletCharacter.invLFunction`. -/
theorem invLFunction_def {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) :
    invLFunction χ s =
      let _ : Decidable (χ = 1 ∧ s = 1) := Classical.propDecidable _
      if χ = 1 ∧ s = 1 then 0 else (χ.LFunction s)⁻¹ :=
  rfl

/-- For a nonprincipal character `χ ≠ 1`, `invLFunction χ s = (χ.LFunction s)⁻¹` for every `s`. -/
@[simp, grind =]
theorem invLFunction_eq_inv_of_ne_one {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (s : ℂ) : invLFunction χ s = (χ.LFunction s)⁻¹ := by
  classical
  simp [invLFunction, hχ]

/-- Away from `s = 1`, `invLFunction χ s = (χ.LFunction s)⁻¹` for every character `χ`. -/
@[simp, grind =]
theorem invLFunction_eq_inv_of_s_ne_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : s ≠ 1) : invLFunction χ s = (χ.LFunction s)⁻¹ := by
  classical
  simp [invLFunction, hs]

/-- At the simple pole `s = 1` of the principal character `1`, `invLFunction 1 1 = 0`. -/
@[simp, grind =]
theorem invLFunction_one_one (q : ℕ) [NeZero q] :
    invLFunction (1 : DirichletCharacter ℂ q) 1 = 0 := by
  classical
  simp [invLFunction]

/-- On the open half-plane `1 < s.re`, `invLFunction χ s = (χ.LFunction s)⁻¹`. -/
theorem invLFunction_eq_inv_of_one_lt_re {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) : invLFunction χ s = (χ.LFunction s)⁻¹ :=
  invLFunction_eq_inv_of_s_ne_one χ fun h ↦ by simp [h] at hs

/-- For the principal character `1` modulo `q`,
`invLFunction 1 s = (s - 1) * (LFunctionTrivChar₁ q s)⁻¹` for every `s : ℂ`. -/
private lemma invLFunction_one_eq_mul_inv_LFunctionTrivChar₁ (q : ℕ) [NeZero q] (s : ℂ) :
    invLFunction (1 : DirichletCharacter ℂ q) s = (s - 1) * (LFunctionTrivChar₁ q s)⁻¹ := by
  rcases eq_or_ne s 1 with rfl | hs
  · simp
  · rw [invLFunction_eq_inv_of_s_ne_one _ hs, LFunctionTrivChar₁, Function.update_of_ne hs,
      mul_inv, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hs), one_mul]

/-- `invLFunction χ` is complex-differentiable at every `s` where `χ.LFunction s ≠ 0` and also at
the removable singularity `s = 1` when `χ = 1`. -/
theorem differentiableAt_invLFunction {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}
    (h : (χ = 1 ∧ s = 1) ∨ χ.LFunction s ≠ 0) :
    DifferentiableAt ℂ (invLFunction χ) s := by
  rcases eq_or_ne χ 1 with rfl | hχ
  · have heq : invLFunction (1 : DirichletCharacter ℂ q) =
        fun z ↦ (z - 1) * (LFunctionTrivChar₁ q z)⁻¹ :=
      funext (invLFunction_one_eq_mul_inv_LFunctionTrivChar₁ q)
    rw [heq]
    refine (differentiableAt_id.sub_const 1).mul
      ((differentiable_LFunctionTrivChar₁ q s).inv ?_)
    rcases eq_or_ne s 1 with rfl | hs
    · exact LFunctionTrivChar₁_apply_one_ne_zero q
    · rw [LFunctionTrivChar₁, Function.update_of_ne hs]
      have hne : (1 : DirichletCharacter ℂ q).LFunction s ≠ 0 :=
        h.resolve_left fun h1 ↦ hs h1.2
      exact mul_ne_zero (sub_ne_zero.mpr hs) hne
  · have hne : χ.LFunction s ≠ 0 := h.resolve_left fun h1 ↦ hχ h1.1
    have heq : invLFunction χ = fun z ↦ (χ.LFunction z)⁻¹ :=
      funext (invLFunction_eq_inv_of_ne_one hχ)
    rw [heq]
    exact (differentiable_LFunction hχ s).inv hne

/-- `invLFunction χ` is holomorphic on any set `U` on which `χ.LFunction` does not vanish (away
from the pole `s = 1` when `χ = 1`). -/
theorem differentiableOn_invLFunction_of_zeroFree {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {U : Set ℂ} (hU : ∀ s ∈ U, (χ = 1 ∧ s = 1) ∨ χ.LFunction s ≠ 0) :
    DifferentiableOn ℂ (invLFunction χ) U :=
  fun s hs ↦ (differentiableAt_invLFunction χ (hU s hs)).differentiableWithinAt

/-! ### Section 2: Euler-factor reciprocal bound and primitive-character reduction -/

/-- Sub-polynomial bound for the real prime-factor reciprocal product: for every `ε > 0`, there
exists `C > 0` such that `∏ p ∈ q.primeFactors, (1 - p ^ (-1 / 2))⁻¹ ≤ C * q ^ ε` for all `q ≥ 1`.
-/
theorem exists_prod_primeFactors_inv_sub_rpow_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 1 ≤ q →
      ∏ p ∈ q.primeFactors, (1 - (p : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ≤ C * (q : ℝ) ^ ε := by
  have hr_lt : (2 : ℝ) ^ (-(1 / 2 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  set K : ℝ := (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹
  have hK1 : 1 ≤ K := (one_le_inv₀ (sub_pos.mpr hr_lt)).mpr
    (by linarith [Real.rpow_pos_of_pos zero_lt_two (-(1 / 2 : ℝ))])
  obtain ⟨C, hC, hbound⟩ := TauCeti.exists_pow_card_primeFactors_le_mul_rpow hK1 hε
  refine ⟨C, hC, fun q hq ↦ ?_⟩
  have hq0 : q ≠ 0 := by omega
  calc ∏ p ∈ q.primeFactors, (1 - (p : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹
      ≤ ∏ _p ∈ q.primeFactors, K := by
        refine Finset.prod_le_prod₀ (fun p hp ↦ ?_) (fun p hp ↦ ?_)
        · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
          have hple : (p : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos zero_lt_two hp2 (by norm_num)
          exact inv_nonneg.mpr (by linarith)
        · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
          have hple : (p : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos zero_lt_two hp2 (by norm_num)
          exact inv_anti₀ (sub_pos.mpr hr_lt) (by linarith)
    _ = K ^ q.primeFactors.card := by rw [Finset.prod_const]
    _ ≤ C * (q : ℝ) ^ ε := hbound q hq0

/-- Level-reduction identity for `invLFunction` on `0 < s.re`: `invLFunction χ s` equals
`invLFunction χ.primitiveCharacter s` times the reciprocal of the deleted Euler factors over primes
dividing `q`. -/
theorem invLFunction_eq_primitiveCharacter_mul {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 0 < s.re) :
    invLFunction χ s =
      @invLFunction _ ⟨χ.conductor_ne_zero⟩ χ.primitiveCharacter s *
        (∏ p ∈ q.primeFactors, (1 - χ.primitiveCharacter p * (p : ℂ) ^ (-s)))⁻¹ := by
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  rcases eq_or_ne χ 1 with rfl | hχ
  · have hprim1 : (1 : DirichletCharacter ℂ q).primitiveCharacter = 1 :=
      (changeLevel_eq_one_iff (1 : DirichletCharacter ℂ q).conductor_dvd_level).mp
        (1 : DirichletCharacter ℂ q).changeLevel_primitiveCharacter
    rcases eq_or_ne s 1 with rfl | hs1
    · rw [invLFunction_one_one, hprim1, invLFunction_one_one, zero_mul]
    · rw [invLFunction_eq_inv_of_s_ne_one _ hs1, invLFunction_eq_inv_of_s_ne_one _ hs1]
      have hcl := LFunction_changeLevel (1 : DirichletCharacter ℂ q).conductor_dvd_level
        (1 : DirichletCharacter ℂ q).primitiveCharacter (Or.inr hs1)
      rw [(1 : DirichletCharacter ℂ q).changeLevel_primitiveCharacter] at hcl
      rw [hcl, mul_inv]
  · have hprim_ne : χ.primitiveCharacter ≠ 1 := fun h1 ↦ hχ <| by
      rw [← χ.changeLevel_primitiveCharacter, h1, map_one]
    rw [invLFunction_eq_inv_of_ne_one hχ, invLFunction_eq_inv_of_ne_one hprim_ne]
    have hcl := LFunction_changeLevel (s := s) χ.conductor_dvd_level χ.primitiveCharacter
      (Or.inl hprim_ne)
    rw [χ.changeLevel_primitiveCharacter] at hcl
    rw [hcl, mul_inv]

/-- Uniform reduction of `‖invLFunction χ s‖` to the associated primitive character on
`Re s ≥ 1 / 2`: for every `ε > 0`, there exists `C > 0` such that
`‖invLFunction χ s‖ ≤ C * q ^ ε * ‖invLFunction χ.primitiveCharacter s‖`. -/
theorem exists_norm_invLFunction_le_primitiveCharacter {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ},
      (1 / 2 : ℝ) ≤ s.re →
      ‖invLFunction χ s‖ ≤
        C * (q : ℝ) ^ ε * ‖@invLFunction _ ⟨χ.conductor_ne_zero⟩ χ.primitiveCharacter s‖ := by
  obtain ⟨C, hC, hbd⟩ := exists_norm_prod_one_sub_mul_prime_cpow_le_rpow (δ := 1 / 2)
    (by norm_num) hε
  refine ⟨C, hC, fun {q} _ χ {s} hs ↦ ?_⟩
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  rw [invLFunction_eq_primitiveCharacter_mul χ (by linarith), norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hbd χ.conductor q (NeZero.ne q) χ.primitiveCharacter s hs).2
    (norm_nonneg _)

/-! ### Section 3: Half-plane `Re s ≥ 2` bound -/

/-- On `Re s ≥ 2`, every Dirichlet character satisfies `‖invLFunction χ s‖ ≤ 4`. -/
theorem norm_invLFunction_le_four_of_two_le_re {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 2 ≤ s.re) : ‖invLFunction χ s‖ ≤ 4 := by
  rw [invLFunction_eq_inv_of_one_lt_re χ (by linarith), norm_inv,
    show (4 : ℝ) = (1 / 4 : ℝ)⁻¹ by norm_num]
  exact inv_anti₀ (by norm_num) (one_fourth_le_norm_LFunction_of_two_le_re χ hs)

/-! ### Section 4: Borel–Carathéodory + Hadamard Three-Circles reciprocal engine -/

/-- On `Re s ≥ 2`, `‖χ.LFunction s‖ ≤ 2` for every Dirichlet character `χ`. -/
private lemma norm_LFunction_le_two_of_two_le_re {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 2 ≤ s.re) : ‖χ.LFunction s‖ ≤ 2 := by
  have hs1 : 1 < s.re := by linarith
  have hsum : Summable (fun n : ℕ ↦ LSeries.term (fun k : ℕ ↦ χ k) s n) :=
    χ.LSeriesSummable_of_one_lt_re hs1
  have hshift : Summable (fun n : ℕ ↦ LSeries.term (fun k : ℕ ↦ χ k) s (n + 1)) :=
    (summable_nat_add_iff 1).mpr hsum
  have hle_zeta : ‖χ.LFunction s‖ ≤ ∑' n : ℕ, ((n : ℝ) + 1) ^ (-s.re) := by
    rw [χ.LFunction_eq_LSeries hs1, LSeries, hsum.tsum_eq_zero_add, LSeries.term_zero, zero_add]
    refine (norm_tsum_le_tsum_norm hshift.norm).trans ?_
    refine hshift.norm.tsum_le_tsum (fun n ↦ ?_)
      (TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re hs1).summable
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n), norm_div,
      Complex.norm_natCast_cpow_of_pos (Nat.succ_pos n)]
    have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    rw [hcast, Real.rpow_neg hn.le, ← one_div]
    exact div_le_div_of_nonneg_right (χ.norm_le_one _) (by positivity)
  have hzeta_eq : ∑' n : ℕ, ((n : ℝ) + 1) ^ (-s.re) = (riemannZeta (s.re : ℂ)).re :=
    (TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re hs1).tsum_eq
  have hzeta_le : (riemannZeta (s.re : ℂ)).re ≤ 2 := by
    have h1 := (Complex.re_le_norm (riemannZeta (s.re : ℂ))).trans
      (RiemannZeta.norm_riemannZeta_le_one_add_inv (by simpa using hs1))
    have hinv : 1 / (s.re - 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    simp only [ofReal_re] at h1
    linarith
  linarith

/-- For `0 ≤ α < 1`, `ε > 0`, and `K ≥ 0`, `exp (K * (log X) ^ α) ≤ C * X ^ ε` for all `X ≥ 2`. -/
private lemma exp_mul_log_rpow_le_mul_rpow {α ε : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hε : 0 < ε)
    {K : ℝ} (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X → Real.exp (K * (Real.log X) ^ α) ≤ C * X ^ ε := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  set M : ℝ := (K / ε) ^ (1 / (1 - α))
  set C : ℝ := Real.exp (K * M ^ α)
  refine ⟨C, Real.exp_pos _, fun X hX ↦ ?_⟩
  have hXpos : 0 < X := by linarith
  have hlog_pos : 0 < Real.log X := Real.log_pos (by linarith)
  rw [Real.rpow_def_of_pos hXpos, mul_comm (Real.log X) ε, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  by_cases hle : Real.log X ≤ M
  · have hpow : (Real.log X) ^ α ≤ M ^ α := Real.rpow_le_rpow hlog_pos.le hle hα0
    have hmul : K * (Real.log X) ^ α ≤ K * M ^ α := mul_le_mul_of_nonneg_left hpow hK
    have heps : 0 ≤ ε * Real.log X := mul_nonneg hε.le hlog_pos.le
    linarith
  · push Not at hle
    have hM_nn : 0 ≤ M := Real.rpow_nonneg (div_nonneg hK hε.le) _
    have hpow : K / ε ≤ (Real.log X) ^ (1 - α) := by
      have h1 : M ^ (1 - α) ≤ (Real.log X) ^ (1 - α) :=
        Real.rpow_le_rpow hM_nn hle.le h1α.le
      have hMpow : M ^ (1 - α) = K / ε := by
        dsimp only [M]
        rw [← Real.rpow_mul (div_nonneg hK hε.le), one_div_mul_cancel h1α.ne', Real.rpow_one]
      rwa [hMpow] at h1
    have hmul : K ≤ ε * (Real.log X) ^ (1 - α) := by
      rw [mul_comm]; exact (div_le_iff₀ hε).mp hpow
    have hstep : K * (Real.log X) ^ α ≤ ε * Real.log X := by
      calc K * (Real.log X) ^ α
          ≤ (ε * (Real.log X) ^ (1 - α)) * (Real.log X) ^ α :=
            mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg hlog_pos.le α)
        _ = ε * ((Real.log X) ^ (1 - α) * (Real.log X) ^ α) := by ring
        _ = ε * (Real.log X) ^ ((1 - α) + α) := by rw [← Real.rpow_add hlog_pos]
        _ = ε * Real.log X := by rw [sub_add_cancel, Real.rpow_one]
    have hKM_nn : 0 ≤ K * M ^ α := mul_nonneg hK (Real.rpow_nonneg hM_nn α)
    linarith

/-- Uniform monotonicity of the Hadamard three-circles exponent
`annulusExponent (1 / 2) (3 - σ₀ - η / 2) (3 - σ₀ - η)` for `1 / 2 ≤ σ₀ ≤ 1` and
`0 < η ≤ 1 / 2`: it is bounded above by the `σ₀`-independent value
`annulusExponent (1 / 2) (5 / 2 - η / 2) (5 / 2 - η) < 1`. -/
private lemma annulusExponent_le_fixed {σ₀ η : ℝ} (hσ₀_lo : (1 / 2 : ℝ) ≤ σ₀) (hσ₀_hi : σ₀ ≤ 1)
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 2) :
    Complex.annulusExponent (1 / 2) (3 - σ₀ - η / 2) (3 - σ₀ - η) ≤
      Complex.annulusExponent (1 / 2) (5 / 2 - η / 2) (5 / 2 - η) := by
  have hrewrite : ∀ x : ℝ, 1 < 2 * (x - η) → 2 * (x - η) < 2 * (x - η / 2) →
      Complex.annulusExponent (1 / 2) (x - η / 2) (x - η) =
        1 - Real.log ((x - η / 2) / (x - η)) / Real.log (2 * (x - η / 2)) := by
    intro x h1 h2
    have hx1 : 0 < x - η := by linarith
    have hx2 : 0 < x - η / 2 := by linarith
    have hlog2 : 0 < Real.log (2 * (x - η / 2)) := Real.log_pos (by linarith)
    have hdiff : Real.log (x - η / 2) - Real.log (x - η) =
        Real.log (2 * (x - η / 2)) - Real.log (2 * (x - η)) := by
      rw [Real.log_mul two_ne_zero hx2.ne', Real.log_mul two_ne_zero hx1.ne']; ring
    rw [Complex.annulusExponent_def,
      show (x - η) / (1 / 2) = 2 * (x - η) by ring,
      show (x - η / 2) / (1 / 2) = 2 * (x - η / 2) by ring,
      Real.log_div hx2.ne' hx1.ne', hdiff, sub_div, div_self hlog2.ne']
    ring
  rw [hrewrite (3 - σ₀) (by linarith) (by linarith),
    hrewrite (5 / 2) (by linarith) (by linarith)]
  have hrat_le : (5 / 2 - η / 2) / (5 / 2 - η) ≤ (3 - σ₀ - η / 2) / (3 - σ₀ - η) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hlog_num : Real.log ((5 / 2 - η / 2) / (5 / 2 - η)) ≤
      Real.log ((3 - σ₀ - η / 2) / (3 - σ₀ - η)) :=
    Real.log_le_log (div_pos (by linarith) (by linarith)) hrat_le
  have hlog_den : Real.log (2 * (3 - σ₀ - η / 2)) ≤ Real.log (2 * (5 / 2 - η / 2)) :=
    Real.log_le_log (by linarith) (by linarith)
  have hnum_nn : 0 ≤ Real.log ((5 / 2 - η / 2) / (5 / 2 - η)) :=
    Real.log_nonneg ((one_le_div (by linarith)).mpr (by linarith))
  have hdiv_le : Real.log ((5 / 2 - η / 2) / (5 / 2 - η)) / Real.log (2 * (5 / 2 - η / 2)) ≤
      Real.log ((3 - σ₀ - η / 2) / (3 - σ₀ - η)) / Real.log (2 * (3 - σ₀ - η / 2)) :=
    div_le_div₀ (by linarith) hlog_num (Real.log_pos (by linarith)) hlog_den
  linarith

/-- Core Borel–Carathéodory + Hadamard three-circles reciprocal bound on a zero-free disc:
if `f` is holomorphic and nonvanishing on `ball c (3 - σ₀ - η / 4)` (`1 / 2 ≤ σ₀ ≤ 1`,
`0 < η ≤ 1 / 2`), satisfies `|Real.log ‖f w‖| ≤ B₀` on `ball c 1` (`1 ≤ B₀`) and
`Real.log ‖f w‖ ≤ B` on `ball c (3 - σ₀ - η / 4)` (`1 ≤ B`), then for every
`z ∈ closedBall c (3 - σ₀ - η)`,
`‖(f z)⁻¹‖ ≤ Real.exp ((2 * B₀ + 3 * (B₀ + π) + 24 / η * (1 + B₀ + π)) * B ^ α)` with
`α = annulusExponent (1 / 2) (5 / 2 - η / 2) (5 / 2 - η) < 1`. -/
private lemma norm_inv_le_exp_rpow_of_zeroFree_ball {f : ℂ → ℂ} {c : ℂ}
    {σ₀ η B₀ B : ℝ} (hσ₀_lo : (1 / 2 : ℝ) ≤ σ₀) (hσ₀_hi : σ₀ ≤ 1)
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 2) (hB₀ : 1 ≤ B₀) (hB : 1 ≤ B)
    (hf_diff : DifferentiableOn ℂ f (ball c (3 - σ₀ - η / 4)))
    (hf_ne : ∀ w ∈ ball c (3 - σ₀ - η / 4), f w ≠ 0)
    (hinner : ∀ w ∈ ball c 1, |Real.log ‖f w‖| ≤ B₀)
    (houter : ∀ w ∈ ball c (3 - σ₀ - η / 4), Real.log ‖f w‖ ≤ B)
    {z : ℂ} (hz : z ∈ closedBall c (3 - σ₀ - η)) :
    ‖(f z)⁻¹‖ ≤ Real.exp (
      (2 * B₀ + 3 * (B₀ + π) + 24 / η * (1 + B₀ + π)) *
        B ^ Complex.annulusExponent (1 / 2) (5 / 2 - η / 2) (5 / 2 - η)) := by
  set r₁ : ℝ := 3 - σ₀ - η
  set r₂ : ℝ := 3 - σ₀ - η / 2
  set R : ℝ := 3 - σ₀ - η / 4
  set α : ℝ := Complex.annulusExponent (1 / 2) (5 / 2 - η / 2) (5 / 2 - η)
  have hr₁_gt : (1 / 2 : ℝ) < r₁ := by dsimp [r₁]; linarith
  have hr₁₂ : r₁ < r₂ := by dsimp [r₁, r₂]; linarith
  have hr₂R : r₂ < R := by dsimp [r₂, R]; linarith
  have h1_le_R : (1 : ℝ) ≤ R := by dsimp [R]; linarith
  have hR_pos : 0 < R := by linarith
  have hα_mem : α ∈ Ioo (0 : ℝ) 1 :=
    Complex.annulusExponent_mem_Ioo (by norm_num) ⟨by linarith, by linarith⟩
  -- Construct a holomorphic logarithm `L` of `f` on `ball c R` with `L c = Complex.log (f c)`.
  have hsc : IsSimplyConnected (ball c R) := by
    have : ContractibleSpace (ball c R) := Metric.contractibleSpace_ball hR_pos
    exact SimplyConnectedSpace.ofContractible _
  obtain ⟨L_raw, hL_raw_diff, hL_raw_eq⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp
    hsc isOpen_ball hf_diff (by rintro ⟨w, hw, hw0⟩; exact hf_ne w hw hw0)
  have hfc_ne : f c ≠ 0 := hf_ne c (mem_ball_self hR_pos)
  set shift : ℂ := Complex.log (f c) - L_raw c
  have hexp_shift : Complex.exp shift = 1 := by
    rw [Complex.exp_sub, Complex.exp_log hfc_ne,
      show Complex.exp (L_raw c) = f c from hL_raw_eq (mem_ball_self hR_pos), div_self hfc_ne]
  set L : ℂ → ℂ := fun w ↦ L_raw w + shift
  have hL_diff : DifferentiableOn ℂ L (ball c R) := hL_raw_diff.add_const shift
  have hL_exp : ∀ w ∈ ball c R, Complex.exp (L w) = f w := fun w hw ↦ by
    simp only [L, Complex.exp_add, hexp_shift, mul_one]
    exact hL_raw_eq hw
  have hL_re : ∀ w ∈ ball c R, (L w).re = Real.log ‖f w‖ := fun w hw ↦ by
    rw [← hL_exp w hw, Complex.norm_exp, Real.log_exp]
  have hLc_norm : ‖L c‖ ≤ B₀ + π := by
    have hLc_eq : L c = Complex.log (f c) := by simp [L, shift]
    rw [hLc_eq]
    have htri := Complex.norm_le_abs_re_add_abs_im (Complex.log (f c))
    rw [Complex.log_re, Complex.log_im] at htri
    have hre : |Real.log ‖f c‖| ≤ B₀ := hinner c (mem_ball_self zero_lt_one)
    have him : |(f c).arg| ≤ π := Complex.abs_arg_le_pi (f c)
    linarith
  set g : ℂ → ℂ := fun u ↦ L (c + u)
  have hg_diff : DifferentiableOn ℂ g (ball 0 R) := by
    intro u hu
    have hcu : c + u ∈ ball c R := by simpa [mem_ball, dist_eq_norm] using hu
    exact (((hL_diff (c + u) hcu).differentiableAt (isOpen_ball.mem_nhds hcu)).comp u
      (differentiableAt_id.const_add c)).differentiableWithinAt
  have hg_zero : ‖g 0‖ ≤ B₀ + π := by simpa [g] using hLc_norm
  -- Bound 1: Borel–Carathéodory on `ball 0 1` gives `‖L w‖ ≤ A₁` on `closedBall c (1 / 2)`.
  set A₁ : ℝ := 2 * B₀ + 3 * (B₀ + π)
  have hA₁_pos : 0 < A₁ := by positivity
  have hbound_inner : ∀ w ∈ closedBall c (1 / 2), ‖L w‖ ≤ A₁ := by
    intro w hw
    have hwn : ‖w - c‖ ≤ 1 / 2 := by simpa [mem_closedBall, dist_eq_norm] using hw
    have hu_mem : w - c ∈ ball (0 : ℂ) 1 := by rw [mem_ball, dist_zero_right]; linarith
    have hg_maps₀ : Set.MapsTo g (ball 0 1) {v | v.re ≤ B₀} := by
      intro u hu
      have hcu1 : c + u ∈ ball c 1 := by simpa [mem_ball, dist_eq_norm] using hu
      have hcuR : c + u ∈ ball c R := ball_subset_ball h1_le_R hcu1
      rw [Set.mem_ofPred_eq]
      dsimp only [g]
      rw [hL_re (c + u) hcuR]
      exact (abs_le.mp (hinner (c + u) hcu1)).2
    have hbc := Complex.borelCaratheodory (by linarith : 0 < B₀)
      (hg_diff.mono (ball_subset_ball h1_le_R)) hg_maps₀ zero_lt_one hu_mem
    rw [show g (w - c) = L w by simp [g]] at hbc
    have h1 : 2 * B₀ * ‖w - c‖ / (1 - ‖w - c‖) ≤ 2 * B₀ := by
      calc 2 * B₀ * ‖w - c‖ / (1 - ‖w - c‖)
          ≤ 2 * B₀ * (1 / 2) / (1 / 2) :=
            div_le_div₀ (by positivity) (by gcongr) (by norm_num) (by linarith)
        _ = 2 * B₀ := by ring
    have h2 : ‖g 0‖ * (1 + ‖w - c‖) / (1 - ‖w - c‖) ≤ 3 * (B₀ + π) := by
      calc ‖g 0‖ * (1 + ‖w - c‖) / (1 - ‖w - c‖)
          ≤ (B₀ + π) * (3 / 2) / (1 / 2) :=
            div_le_div₀ (by positivity) (by gcongr; linarith) (by norm_num) (by linarith)
        _ = 3 * (B₀ + π) := by ring
    linarith
  -- Bound 2: Borel–Carathéodory on `ball 0 R` gives `‖L w‖ ≤ K₂ * B` on `sphere c r₂`.
  set K₂ : ℝ := 24 / η * (1 + B₀ + π)
  have hK₂_pos : 0 < K₂ := by positivity
  have hbound_outer : ∀ w ∈ sphere c r₂, ‖L w‖ ≤ K₂ * B := by
    intro w hw
    have hwn : ‖w - c‖ = r₂ := by simpa [mem_sphere, dist_eq_norm] using hw
    have hu_mem : w - c ∈ ball (0 : ℂ) R := by rw [mem_ball, dist_zero_right, hwn]; exact hr₂R
    have hg_mapsR : Set.MapsTo g (ball 0 R) {v | v.re ≤ B} := by
      intro u hu
      have hcuR : c + u ∈ ball c R := by simpa [mem_ball, dist_eq_norm] using hu
      rw [Set.mem_ofPred_eq]
      dsimp only [g]
      rw [hL_re (c + u) hcuR]
      exact houter (c + u) hcuR
    have hbc := Complex.borelCaratheodory (by linarith : 0 < B) hg_diff hg_mapsR hR_pos hu_mem
    rw [show g (w - c) = L w by simp [g], hwn] at hbc
    have hdiff : R - r₂ = η / 4 := by dsimp [R, r₂]; ring
    have hr₂_le3 : r₂ ≤ 3 := by dsimp [r₂]; linarith
    have hR_le3 : R ≤ 3 := by dsimp [R]; linarith
    rw [hdiff] at hbc
    have h1 : 2 * B * r₂ / (η / 4) ≤ 24 / η * B := by
      calc 2 * B * r₂ / (η / 4) ≤ 2 * B * 3 / (η / 4) := by gcongr
        _ = 24 / η * B := by ring
    have h2 : ‖g 0‖ * (R + r₂) / (η / 4) ≤ 24 / η * (B₀ + π) * B := by
      have hsum : R + r₂ ≤ 6 := by linarith
      have hsum_nn : 0 ≤ R + r₂ := by linarith
      calc ‖g 0‖ * (R + r₂) / (η / 4)
          ≤ (B₀ + π) * 6 / (η / 4) := by gcongr
        _ = 24 / η * (B₀ + π) * 1 := by ring
        _ ≤ 24 / η * (B₀ + π) * B := by gcongr
    have hsum_eq : 24 / η * B + 24 / η * (B₀ + π) * B = K₂ * B := by dsimp [K₂]; ring
    linarith
  -- Step 3: Bound `‖L z‖ ≤ (A₁ + K₂) * B ^ α` via Three-Circles on `closedAnnulusAt c (1/2) r₂`.
  have hLz_le : ‖L z‖ ≤ (A₁ + K₂) * B ^ α := by
    have hBα_ge1 : 1 ≤ B ^ α := Real.one_le_rpow hB hα_mem.1.le
    rcases le_or_gt ‖z - c‖ (1 / 2 : ℝ) with hin | hout
    · have hz_in : z ∈ closedBall c (1 / 2) := by rwa [mem_closedBall, dist_eq_norm]
      calc ‖L z‖ ≤ A₁ := hbound_inner z hz_in
        _ ≤ A₁ + K₂ := by linarith
        _ = (A₁ + K₂) * 1 := (mul_one _).symm
        _ ≤ (A₁ + K₂) * B ^ α := by gcongr
    · have hz_r1 : ‖z - c‖ ≤ r₁ := by simpa [mem_closedBall, dist_eq_norm] using hz
      have hz_ann : z ∈ Complex.closedAnnulusAt c (1 / 2) r₂ :=
        Complex.mem_closedAnnulusAt.mpr ⟨hout.le, hz_r1.trans hr₁₂.le⟩
      have hann_sub : Complex.closedAnnulusAt c (1 / 2) r₂ ⊆ ball c R := fun w hw ↦ by
        rw [mem_ball, dist_eq_norm]
        exact (Complex.mem_closedAnnulusAt.mp hw).2.trans_lt hr₂R
      have hL_cont : ContinuousOn L (Complex.closedAnnulusAt c (1 / 2) r₂) :=
        (hL_diff.mono hann_sub).continuousOn
      have hL_diff_ann : DifferentiableOn ℂ L (Complex.openAnnulusAt c (1 / 2) r₂) :=
        hL_diff.mono ((Complex.openAnnulusAt_subset_closedAnnulusAt _ _ _).trans hann_sub)
      have h3c := Complex.norm_le_rpow_annulusExponent (by norm_num : (0 : ℝ) < 1 / 2)
        (hr₁_gt.trans hr₁₂) hL_cont hL_diff_ann
        (fun w hw ↦ hbound_inner w (sphere_subset_closedBall hw)) hbound_outer hz_ann
      set θ : ℝ := Complex.annulusExponent (1 / 2) r₂ ‖z - c‖
      have hθ_mem : θ ∈ Icc (0 : ℝ) 1 :=
        Complex.annulusExponent_mem_Icc (by norm_num) (hr₁_gt.trans hr₁₂)
          ⟨hout.le, hz_r1.trans hr₁₂.le⟩
      have hθ_le_r1 : θ ≤ Complex.annulusExponent (1 / 2) r₂ r₁ := by
        have hden : 0 < Real.log (r₂ / (1 / 2)) :=
          Real.log_pos ((one_lt_div (by norm_num)).mpr (hr₁_gt.trans hr₁₂))
        dsimp only [θ]
        rw [Complex.annulusExponent_def, Complex.annulusExponent_def]
        refine div_le_div_of_nonneg_right ?_ hden.le
        exact Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hz_r1 (by norm_num))
      have hθ_le_α : θ ≤ α := hθ_le_r1.trans (annulusExponent_le_fixed hσ₀_lo hσ₀_hi hη0 hη1)
      have hM : A₁ ≤ A₁ + K₂ := by linarith
      have hM' : K₂ ≤ A₁ + K₂ := by linarith
      have hAK_pos : 0 < A₁ + K₂ := by positivity
      have h1 : A₁ ^ (1 - θ) ≤ (A₁ + K₂) ^ (1 - θ) :=
        Real.rpow_le_rpow hA₁_pos.le hM (sub_nonneg.mpr hθ_mem.2)
      have h2 : K₂ ^ θ ≤ (A₁ + K₂) ^ θ :=
        Real.rpow_le_rpow hK₂_pos.le hM' hθ_mem.1
      have h3 : B ^ θ ≤ B ^ α := Real.rpow_le_rpow_of_exponent_le hB hθ_le_α
      calc ‖L z‖ ≤ A₁ ^ (1 - θ) * (K₂ * B) ^ θ := h3c
        _ = A₁ ^ (1 - θ) * K₂ ^ θ * B ^ θ := by
              rw [Real.mul_rpow hK₂_pos.le (by linarith), mul_assoc]
        _ ≤ (A₁ + K₂) ^ (1 - θ) * (A₁ + K₂) ^ θ * B ^ α := by
              refine mul_le_mul (mul_le_mul h1 h2 (Real.rpow_nonneg hK₂_pos.le _)
                (Real.rpow_nonneg hAK_pos.le _)) h3 (Real.rpow_nonneg (by linarith) _)
                (mul_nonneg (Real.rpow_nonneg hAK_pos.le _) (Real.rpow_nonneg hAK_pos.le _))
        _ = (A₁ + K₂) * B ^ α := by
              rw [← Real.rpow_add hAK_pos, sub_add_cancel, Real.rpow_one]
  -- Step 4: Conclude `‖(f z)⁻¹‖ = exp (-(L z).re) ≤ exp ‖L z‖`.
  have hz_ball : z ∈ ball c R := closedBall_subset_ball (hr₁₂.trans hr₂R) hz
  rw [← hL_exp z hz_ball, ← Complex.exp_neg, Complex.norm_exp, neg_re]
  refine Real.exp_le_exp.mpr ?_
  have hneg : -(L z).re ≤ ‖L z‖ := (neg_le_abs _).trans (Complex.abs_re_le_norm (L z))
  exact hneg.trans hLz_le

/-! ### Section 5: Local zero-free box bounds for primitive characters and `riemannZeta` -/

/-- Helper: every point `w ∈ ball (3 + t₀ * I) (3 - σ₀ - η / 4)` satisfies
`σ₀ < w.re`, `w.re ≤ 6`, `|w.im - t₀| ≤ 4`, and `|w.im| ≤ |t₀| + 4`. -/
private lemma mem_ball_coords {σ₀ t₀ η : ℝ} (hσ₀_lo : (1 / 2 : ℝ) ≤ σ₀)
    (hη0 : 0 < η) {w : ℂ} (hw : w ∈ ball ((3 : ℂ) + (t₀ : ℂ) * I) (3 - σ₀ - η / 4)) :
    σ₀ < w.re ∧ w.re ≤ 6 ∧ |w.im - t₀| ≤ 4 ∧ |w.im| ≤ |t₀| + 4 := by
  have hdist : ‖w - ((3 : ℂ) + (t₀ : ℂ) * I)‖ < 3 - σ₀ - η / 4 := by
    simpa only [mem_ball, dist_eq_norm] using hw
  have hre : |w.re - 3| ≤ ‖w - ((3 : ℂ) + (t₀ : ℂ) * I)‖ := by
    simpa using Complex.abs_re_le_norm (w - ((3 : ℂ) + (t₀ : ℂ) * I))
  have him : |w.im - t₀| ≤ ‖w - ((3 : ℂ) + (t₀ : ℂ) * I)‖ := by
    simpa using Complex.abs_im_le_norm (w - ((3 : ℂ) + (t₀ : ℂ) * I))
  have hre_abs : |w.re - 3| < 3 - σ₀ - η / 4 := lt_of_le_of_lt hre hdist
  have him_le : |w.im - t₀| ≤ 4 := by linarith
  have hzim : |w.im| ≤ |t₀| + 4 := by linarith [abs_sub_abs_le_abs_sub w.im t₀]
  exact ⟨by linarith [(abs_lt.mp hre_abs).1], by linarith [(abs_lt.mp hre_abs).2], him_le, hzim⟩

/-- Local zero-free box bound for **primitive nonprincipal** characters `χ ≠ 1`. -/
private lemma exists_norm_invLFunction_le_of_zeroFree_box_primitive_ne_one
    {η ε : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 2) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ ≠ 1 → ∀ {σ₀ t₀ : ℝ}, (1 / 2 : ℝ) ≤ σ₀ → σ₀ ≤ 1 →
      (∀ ρ : ℂ, χ.LFunction ρ = 0 → σ₀ < ρ.re → ρ.re < 1 → |ρ.im - t₀| ≤ 4 → False) →
      ∀ σ : ℝ, σ₀ + η ≤ σ → σ ≤ 2 →
        ‖invLFunction χ ((σ : ℂ) + (t₀ : ℂ) * I)‖ ≤ C * ((q : ℝ) * (|t₀| + 4)) ^ ε := by
  obtain ⟨C₁, A₁, B₁, hC₁, hA₁, hB₁, hstrip⟩ := exists_norm_LFunction_le_on_strip (1 / 2) 6
  set C₁' : ℝ := max 1 C₁
  obtain ⟨K_log, hK_log, hlogK⟩ :=
    exists_log_strip_bound_le C₁' A₁ B₁ (le_max_left _ _) hA₁ hB₁
  set K_eff : ℝ := max (1 / Real.log 2) K_log
  set α : ℝ := Complex.annulusExponent (1 / 2) (5 / 2 - η / 2) (5 / 2 - η)
  have hα_mem : α ∈ Ioo (0 : ℝ) 1 :=
    Complex.annulusExponent_mem_Ioo (by norm_num) ⟨by linarith, by linarith⟩
  set B₀ : ℝ := max 1 (Real.log 4)
  set K_tot : ℝ := (2 * B₀ + 3 * (B₀ + π) + 24 / η * (1 + B₀ + π)) * K_eff ^ α
  obtain ⟨C, hC, hexp_bd⟩ := exp_mul_log_rpow_le_mul_rpow hα_mem.1.le hα_mem.2 hε
    (K := K_tot) (by positivity)
  refine ⟨C, hC, fun {q} _ χ hχ hne {σ₀ t₀} hσ₀_lo hσ₀_hi hzf σ hσ_lo hσ_hi ↦ ?_⟩
  have hq3 : 3 ≤ q := three_le_level_of_ne_one_dirichlet_bounds hne
  have hqR : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
  set c : ℂ := (3 : ℂ) + (t₀ : ℂ) * I
  set X : ℝ := (q : ℝ) * (|t₀| + 4)
  have hX2 : 2 ≤ X := by dsimp [X]; nlinarith [abs_nonneg t₀]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogX_ge : Real.log 2 ≤ Real.log X := Real.log_le_log zero_lt_two hX2
  set B : ℝ := K_eff * Real.log X
  have hB1 : 1 ≤ B := by
    have h1 : (1 / Real.log 2) * Real.log 2 ≤ K_eff * Real.log X :=
      mul_le_mul (le_max_left _ _) hlogX_ge hlog2.le (by positivity)
    rw [one_div_mul_cancel hlog2.ne'] at h1
    exact h1
  have hne_ball : ∀ w ∈ ball c (3 - σ₀ - η / 4), χ.LFunction w ≠ 0 := by
    intro w hw h0
    obtain ⟨hw_lo, _, hw_im, _⟩ := mem_ball_coords hσ₀_lo hη0 hw
    by_cases hw1 : w.re < 1
    · exact hzf w h0 hw_lo hw1 hw_im
    · push Not at hw1
      exact χ.LFunction_ne_zero_of_one_le_re (Or.inl hne) hw1 h0
  have hinner : ∀ w ∈ ball c 1, |Real.log ‖χ.LFunction w‖| ≤ B₀ := by
    intro w hw
    have hdist : ‖w - c‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hw
    have hre : |w.re - 3| < 1 := lt_of_le_of_lt (by simpa [c] using Complex.abs_re_le_norm (w - c))
      hdist
    have hw2 : 2 ≤ w.re := by linarith [(abs_lt.mp hre).1]
    have hlo := one_fourth_le_norm_LFunction_of_two_le_re χ hw2
    have hhi := norm_LFunction_le_two_of_two_le_re χ hw2
    have hlog_hi : Real.log ‖χ.LFunction w‖ ≤ Real.log 4 :=
      Real.log_le_log (by linarith) (by linarith)
    have hlog_lo : -(Real.log 4) ≤ Real.log ‖χ.LFunction w‖ := by
      rw [← Real.log_inv, show (4 : ℝ)⁻¹ = 1 / 4 by norm_num]
      exact Real.log_le_log (by norm_num) hlo
    exact (abs_le.mpr ⟨hlog_lo, hlog_hi⟩).trans (le_max_right _ _)
  have houter : ∀ w ∈ ball c (3 - σ₀ - η / 4), Real.log ‖χ.LFunction w‖ ≤ B := by
    intro w hw
    obtain ⟨hw_lo, hw_hi, _, hzim⟩ := mem_ball_coords hσ₀_lo hη0 hw
    have hbd := hstrip χ hχ hne w (by linarith) hw_hi
    have hpos : 0 < ‖χ.LFunction w‖ := norm_pos_iff.mpr (hne_ball w hw)
    have hleM : ‖χ.LFunction w‖ ≤ 2 * C₁' * (q : ℝ) ^ A₁ * (|t₀| + 10) ^ B₁ := by
      have hC_le : C₁ ≤ 2 * C₁' := by linarith [le_max_right (1 : ℝ) C₁, le_max_left (1 : ℝ) C₁]
      have hpow_le : (|w.im| + 4) ^ B₁ ≤ (|t₀| + 10) ^ B₁ :=
        Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
      calc ‖χ.LFunction w‖ ≤ C₁ * (q : ℝ) ^ A₁ * (|w.im| + 4) ^ B₁ := hbd
        _ ≤ (2 * C₁') * (q : ℝ) ^ A₁ * (|t₀| + 10) ^ B₁ := by gcongr
    calc Real.log ‖χ.LFunction w‖
        ≤ Real.log (2 * C₁' * (q : ℝ) ^ A₁ * (|t₀| + 10) ^ B₁) := Real.log_le_log hpos hleM
      _ ≤ K_log * Real.log X := hlogK hq3 t₀
      _ ≤ K_eff * Real.log X := mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
  have hz_mem : (σ : ℂ) + (t₀ : ℂ) * I ∈ closedBall c (3 - σ₀ - η) := by
    rw [mem_closedBall, dist_eq_norm]
    have hsub : ((σ : ℂ) + (t₀ : ℂ) * I) - c = ((σ - 3 : ℝ) : ℂ) := by
      dsimp [c]; push_cast; ring
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    linarith
  rw [invLFunction_eq_inv_of_ne_one hne]
  have hcore := norm_inv_le_exp_rpow_of_zeroFree_ball hσ₀_lo hσ₀_hi hη0 hη1 (le_max_left _ _) hB1
    (differentiable_LFunction hne).differentiableOn hne_ball hinner houter hz_mem
  have hBα : B ^ α = K_eff ^ α * (Real.log X) ^ α :=
    Real.mul_rpow (by positivity) (by linarith)
  refine hcore.trans ?_
  rw [hBα, ← mul_assoc]
  exact hexp_bd X hX2

/-- Polynomial growth bound for the entire function `riemannZeta₁` on the vertical strip
`1 / 2 ≤ s.re ≤ 6`: there exist `C ≥ 1` and `A ≥ 1` such that
`‖riemannZeta₁ s‖ ≤ C * (|s.im| + 4) ^ A` for all `s` with `1 / 2 ≤ s.re ≤ 6`. -/
private lemma exists_norm_riemannZeta₁_le_on_strip :
    ∃ C A : ℝ, 1 ≤ C ∧ 1 ≤ A ∧ ∀ s : ℂ, (1 / 2 : ℝ) ≤ s.re → s.re ≤ 6 →
      ‖riemannZeta₁ s‖ ≤ C * (|s.im| + 4) ^ A := by
  obtain ⟨Cs, As, hCs, hAs, hstrip⟩ := RiemannZeta.exists_norm_riemannZeta_le_on_strip (1 / 2) 6
  have hcomp : IsCompact (Set.Icc (1 / 2 : ℝ) 6 ×ℂ Set.Icc (-1 : ℝ) 1) :=
    isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨M₀, hM₀⟩ := hcomp.exists_bound_of_continuousOn
    differentiable_riemannZeta₁.continuous.continuousOn
  set C : ℝ := max 1 (max M₀ (6 * Cs))
  set A : ℝ := max 1 (As + 1)
  refine ⟨C, A, le_max_left _ _, le_max_left _ _, fun s hlo hhi ↦ ?_⟩
  have hbase : (1 : ℝ) ≤ |s.im| + 4 := by linarith [abs_nonneg s.im]
  by_cases him : |s.im| ≤ 1
  · have hmem : s ∈ Set.Icc (1 / 2 : ℝ) 6 ×ℂ Set.Icc (-1 : ℝ) 1 := ⟨⟨hlo, hhi⟩, abs_le.mp him⟩
    calc ‖riemannZeta₁ s‖ ≤ M₀ := hM₀ s hmem
      _ ≤ C * 1 := by rw [mul_one]; exact (le_max_left _ _).trans (le_max_right _ _)
      _ ≤ C * (|s.im| + 4) ^ A := by
            gcongr; exact Real.one_le_rpow hbase (by linarith [le_max_left (1 : ℝ) (As + 1)])
  · push Not at him
    have hs1 : s ≠ 1 := fun h ↦ by rw [h, one_im, abs_zero] at him; linarith
    have hz1 : riemannZeta₁ s = (s - 1) * riemannZeta s := by
      rw [riemannZeta_eq_inv_sub_mul hs1]; field_simp [sub_ne_zero.mpr hs1]
    have hsub : ‖s - 1‖ ≤ 6 * (|s.im| + 4) := by
      have htri := Complex.norm_le_abs_re_add_abs_im (s - 1)
      simp only [sub_re, one_re, sub_im, one_im, sub_zero] at htri
      have hre_abs : |s.re - 1| ≤ 5 := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith [abs_nonneg s.im]
    have hζ := hstrip s hlo hhi him.le
    have h14 : (1 + |s.im|) ^ As ≤ (|s.im| + 4) ^ As :=
      Real.rpow_le_rpow (by positivity) (by linarith) hAs
    rw [hz1, norm_mul]
    calc ‖s - 1‖ * ‖riemannZeta s‖
        ≤ (6 * (|s.im| + 4)) * (Cs * (|s.im| + 4) ^ As) := by
            gcongr; exact hζ.trans (by gcongr)
      _ = (6 * Cs) * ((|s.im| + 4) ^ As * (|s.im| + 4)) := by ring
      _ = (6 * Cs) * (|s.im| + 4) ^ (As + 1) := by
            rw [Real.rpow_add (by positivity), Real.rpow_one]
      _ ≤ C * (|s.im| + 4) ^ A := by
            gcongr
            · exact (le_max_right _ _).trans (le_max_right _ _)
            · exact le_max_right _ _

/-- Local zero-free box bound for `riemannZeta` at small heights `|t₀| ≤ 5`, proved via the
entire function `riemannZeta₁` on `ball (3 + t₀ * I) (3 - σ₀ - η / 4)`. -/
private lemma exists_norm_invLFunction_le_of_zeroFree_box_modOne_small
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {σ₀ t₀ : ℝ}, (1 / 2 : ℝ) ≤ σ₀ → σ₀ ≤ 1 → |t₀| ≤ 5 →
      (∀ ρ : ℂ, riemannZeta ρ = 0 → σ₀ < ρ.re → ρ.re < 1 → |ρ.im - t₀| ≤ 4 → False) →
      ∀ σ : ℝ, σ₀ + η ≤ σ → σ ≤ 2 →
        ‖invLFunction (1 : DirichletCharacter ℂ 1) ((σ : ℂ) + (t₀ : ℂ) * I)‖ ≤ C := by
  obtain ⟨C₁, A₁, hC₁, hA₁, hstrip₁⟩ := exists_norm_riemannZeta₁_le_on_strip
  set α : ℝ := Complex.annulusExponent (1 / 2) (5 / 2 - η / 2) (5 / 2 - η)
  set B₀ : ℝ := max 1 (Real.log 20)
  set B : ℝ := max 1 (Real.log (C₁ * (13 : ℝ) ^ A₁))
  set C : ℝ := 8 * Real.exp ((2 * B₀ + 3 * (B₀ + π) + 24 / η * (1 + B₀ + π)) * B ^ α)
  refine ⟨C, by positivity, fun {σ₀ t₀} hσ₀_lo hσ₀_hi ht5 hzf σ hσ_lo hσ_hi ↦ ?_⟩
  set c : ℂ := (3 : ℂ) + (t₀ : ℂ) * I
  set z : ℂ := (σ : ℂ) + (t₀ : ℂ) * I
  have hz_mem : z ∈ closedBall c (3 - σ₀ - η) := by
    rw [mem_closedBall, dist_eq_norm]
    have hsub : z - c = ((σ - 3 : ℝ) : ℂ) := by dsimp [z, c]; push_cast; ring
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    linarith
  have hne_ball : ∀ w ∈ ball c (3 - σ₀ - η / 4), riemannZeta₁ w ≠ 0 := by
    intro w hw h0
    rcases eq_or_ne w 1 with rfl | hw1
    · rw [riemannZeta₁_one] at h0; exact one_ne_zero h0
    · have hζ0 : riemannZeta w = 0 := by rw [riemannZeta_eq_inv_sub_mul hw1, h0, mul_zero]
      obtain ⟨hw_lo, _, hw_im, _⟩ := mem_ball_coords hσ₀_lo hη0 hw
      by_cases hre1 : w.re < 1
      · exact hzf w hζ0 hw_lo hre1 hw_im
      · push Not at hre1
        exact riemannZeta_ne_zero_of_one_le_re hre1 hζ0
  have hinner : ∀ w ∈ ball c 1, |Real.log ‖riemannZeta₁ w‖| ≤ B₀ := by
    intro w hw
    have hdist : ‖w - c‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hw
    have hre : |w.re - 3| < 1 :=
      lt_of_le_of_lt (by simpa [c] using Complex.abs_re_le_norm (w - c)) hdist
    have him : |w.im - t₀| < 1 :=
      lt_of_le_of_lt (by simpa [c] using Complex.abs_im_le_norm (w - c)) hdist
    have hw2 : 2 ≤ w.re := by linarith [(abs_lt.mp hre).1]
    have hw4 : w.re ≤ 4 := by linarith [(abs_lt.mp hre).2]
    have hwim6 : |w.im| ≤ 6 := by linarith [abs_sub_abs_le_abs_sub w.im t₀]
    have hw1 : w ≠ 1 := fun h ↦ by simp [h] at hw2
    have hz1 : riemannZeta₁ w = (w - 1) * riemannZeta w := by
      rw [riemannZeta_eq_inv_sub_mul hw1]; field_simp [sub_ne_zero.mpr hw1]
    have hsub_lo : (1 : ℝ) ≤ ‖w - 1‖ := by
      calc (1 : ℝ) ≤ w.re - 1 := by linarith
        _ ≤ |w.re - 1| := le_abs_self _
        _ ≤ ‖w - 1‖ := by simpa using Complex.abs_re_le_norm (w - 1)
    have hsub_hi : ‖w - 1‖ ≤ 10 := by
      have htri := Complex.norm_le_abs_re_add_abs_im (w - 1)
      simp only [sub_re, one_re, sub_im, one_im, sub_zero] at htri
      have hre_abs : |w.re - 1| ≤ 3 := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    have hζ_lo : (1 / 4 : ℝ) ≤ ‖riemannZeta w‖ :=
      RiemannZeta.one_fourth_le_norm_riemannZeta_of_two_le_re hw2
    have hζ_hi : ‖riemannZeta w‖ ≤ 2 := by
      have h1 := RiemannZeta.norm_riemannZeta_le_one_add_inv (by linarith : 1 < w.re)
      have hinv : 1 / (w.re - 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
    have hlo : (1 / 20 : ℝ) ≤ ‖riemannZeta₁ w‖ := by
      rw [hz1, norm_mul]
      calc (1 / 20 : ℝ) ≤ 1 * (1 / 4) := by norm_num
        _ ≤ ‖w - 1‖ * ‖riemannZeta w‖ := by gcongr
    have hhi : ‖riemannZeta₁ w‖ ≤ 20 := by
      rw [hz1, norm_mul]
      calc ‖w - 1‖ * ‖riemannZeta w‖ ≤ 10 * 2 := by gcongr
        _ = 20 := by norm_num
    have hlog_hi : Real.log ‖riemannZeta₁ w‖ ≤ Real.log 20 :=
      Real.log_le_log (by linarith) hhi
    have hlog_lo : -(Real.log 20) ≤ Real.log ‖riemannZeta₁ w‖ := by
      rw [← Real.log_inv, show (20 : ℝ)⁻¹ = 1 / 20 by norm_num]
      exact Real.log_le_log (by norm_num) hlo
    exact (abs_le.mpr ⟨hlog_lo, hlog_hi⟩).trans (le_max_right _ _)
  have houter : ∀ w ∈ ball c (3 - σ₀ - η / 4), Real.log ‖riemannZeta₁ w‖ ≤ B := by
    intro w hw
    obtain ⟨hw_lo, hw_hi, _, hzim⟩ := mem_ball_coords hσ₀_lo hη0 hw
    have hpos : 0 < ‖riemannZeta₁ w‖ := norm_pos_iff.mpr (hne_ball w hw)
    have hbd := hstrip₁ w (by linarith) hw_hi
    have hle : ‖riemannZeta₁ w‖ ≤ C₁ * (13 : ℝ) ^ A₁ := by
      calc ‖riemannZeta₁ w‖ ≤ C₁ * (|w.im| + 4) ^ A₁ := hbd
        _ ≤ C₁ * (13 : ℝ) ^ A₁ := by gcongr; linarith
    exact (Real.log_le_log hpos hle).trans (le_max_right _ _)
  have hcore := norm_inv_le_exp_rpow_of_zeroFree_ball hσ₀_lo hσ₀_hi hη0 hη1
    (le_max_left _ _) (le_max_left _ _) differentiable_riemannZeta₁.differentiableOn
    hne_ball hinner houter hz_mem
  have heq_inv : invLFunction (1 : DirichletCharacter ℂ 1) z = (z - 1) * (riemannZeta₁ z)⁻¹ := by
    rcases eq_or_ne z 1 with hz1 | hz1
    · rw [hz1]; simp
    · rw [invLFunction_eq_inv_of_s_ne_one _ hz1, LFunction_modOne_eq,
        riemannZeta_eq_inv_sub_mul hz1, mul_inv, inv_inv]
  have hz_sub : ‖z - 1‖ ≤ 8 := by
    have htri := Complex.norm_le_abs_re_add_abs_im (z - 1)
    have hre : (z - 1).re = σ - 1 := by simp [z]
    have him : (z - 1).im = t₀ := by simp [z]
    rw [hre, him] at htri
    have hre_abs : |σ - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  rw [heq_inv, norm_mul]
  calc ‖z - 1‖ * ‖(riemannZeta₁ z)⁻¹‖
      ≤ 8 * Real.exp ((2 * B₀ + 3 * (B₀ + π) + 24 / η * (1 + B₀ + π)) * B ^ α) := by gcongr
    _ = C := rfl

/-- Local zero-free box bound for `riemannZeta` at large heights `5 < |t₀|`, applied directly to
`riemannZeta` on `ball (3 + t₀ * I) (3 - σ₀ - η / 4)`. -/
private lemma exists_norm_invLFunction_le_of_zeroFree_box_modOne_large
    {η ε : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 2) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {σ₀ t₀ : ℝ}, (1 / 2 : ℝ) ≤ σ₀ → σ₀ ≤ 1 → 5 < |t₀| →
      (∀ ρ : ℂ, riemannZeta ρ = 0 → σ₀ < ρ.re → ρ.re < 1 → |ρ.im - t₀| ≤ 4 → False) →
      ∀ σ : ℝ, σ₀ + η ≤ σ → σ ≤ 2 →
        ‖invLFunction (1 : DirichletCharacter ℂ 1) ((σ : ℂ) + (t₀ : ℂ) * I)‖ ≤
          C * (|t₀| + 4) ^ ε := by
  obtain ⟨Cs, As, hCs, hAs, hstripζ⟩ := RiemannZeta.exists_norm_riemannZeta_le_on_strip (1 / 2) 6
  set α : ℝ := Complex.annulusExponent (1 / 2) (5 / 2 - η / 2) (5 / 2 - η)
  have hα_mem : α ∈ Ioo (0 : ℝ) 1 :=
    Complex.annulusExponent_mem_Ioo (by norm_num) ⟨by linarith, by linarith⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set Cs' : ℝ := max 1 Cs
  set As' : ℝ := max 1 As
  set K_log : ℝ := (Real.log Cs' + As' * Real.log 3) / Real.log 2 + As' + 1
  set K_eff : ℝ := max (1 / Real.log 2) K_log
  set B₀ : ℝ := max 1 (Real.log 4)
  set K_tot : ℝ := (2 * B₀ + 3 * (B₀ + π) + 24 / η * (1 + B₀ + π)) * K_eff ^ α
  obtain ⟨C, hC, hexp_bd⟩ := exp_mul_log_rpow_le_mul_rpow hα_mem.1.le hα_mem.2 hε
    (K := K_tot) (by positivity)
  refine ⟨C, hC, fun {σ₀ t₀} hσ₀_lo hσ₀_hi ht5 hzf σ hσ_lo hσ_hi ↦ ?_⟩
  set c : ℂ := (3 : ℂ) + (t₀ : ℂ) * I
  set z : ℂ := (σ : ℂ) + (t₀ : ℂ) * I
  have hz_mem : z ∈ closedBall c (3 - σ₀ - η) := by
    rw [mem_closedBall, dist_eq_norm]
    have hsub : z - c = ((σ - 3 : ℝ) : ℂ) := by dsimp [z, c]; push_cast; ring
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    linarith
  have him_gt1 : ∀ w ∈ ball c (3 - σ₀ - η / 4), 1 < |w.im| := by
    intro w hw
    obtain ⟨_, _, hw_im, _⟩ := mem_ball_coords hσ₀_lo hη0 hw
    linarith [abs_sub_abs_le_abs_sub t₀ w.im, abs_sub_comm t₀ w.im]
  have hdiff_ball : DifferentiableOn ℂ riemannZeta (ball c (3 - σ₀ - η / 4)) := by
    intro w hw
    have hw1 : w ≠ 1 := fun h ↦ by
      have := him_gt1 w hw; rw [h, one_im, abs_zero] at this; linarith
    exact (differentiableAt_riemannZeta hw1).differentiableWithinAt
  have hne_ball : ∀ w ∈ ball c (3 - σ₀ - η / 4), riemannZeta w ≠ 0 := by
    intro w hw h0
    obtain ⟨hw_lo, _, hw_im, _⟩ := mem_ball_coords hσ₀_lo hη0 hw
    by_cases hre1 : w.re < 1
    · exact hzf w h0 hw_lo hre1 hw_im
    · push Not at hre1
      exact riemannZeta_ne_zero_of_one_le_re hre1 h0
  have hinner : ∀ w ∈ ball c 1, |Real.log ‖riemannZeta w‖| ≤ B₀ := by
    intro w hw
    have hdist : ‖w - c‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hw
    have hre : |w.re - 3| < 1 :=
      lt_of_le_of_lt (by simpa [c] using Complex.abs_re_le_norm (w - c)) hdist
    have hw2 : 2 ≤ w.re := by linarith [(abs_lt.mp hre).1]
    have hlo := RiemannZeta.one_fourth_le_norm_riemannZeta_of_two_le_re hw2
    have hhi : ‖riemannZeta w‖ ≤ 2 := by
      have h1 := RiemannZeta.norm_riemannZeta_le_one_add_inv (by linarith : 1 < w.re)
      have hinv : 1 / (w.re - 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
    have hlog_hi : Real.log ‖riemannZeta w‖ ≤ Real.log 4 :=
      Real.log_le_log (by linarith) (by linarith)
    have hlog_lo : -(Real.log 4) ≤ Real.log ‖riemannZeta w‖ := by
      rw [← Real.log_inv, show (4 : ℝ)⁻¹ = 1 / 4 by norm_num]
      exact Real.log_le_log (by norm_num) hlo
    exact (abs_le.mpr ⟨hlog_lo, hlog_hi⟩).trans (le_max_right _ _)
  set X : ℝ := |t₀| + 4
  have hX2 : 2 ≤ X := by dsimp [X]; linarith [abs_nonneg t₀]
  have hlogX_ge : Real.log 2 ≤ Real.log X := Real.log_le_log zero_lt_two hX2
  set B : ℝ := K_eff * Real.log X
  have hB1 : 1 ≤ B := by
    have h1 : (1 / Real.log 2) * Real.log 2 ≤ K_eff * Real.log X :=
      mul_le_mul (le_max_left _ _) hlogX_ge hlog2.le (by positivity)
    rw [one_div_mul_cancel hlog2.ne'] at h1
    exact h1
  have houter : ∀ w ∈ ball c (3 - σ₀ - η / 4), Real.log ‖riemannZeta w‖ ≤ B := by
    intro w hw
    obtain ⟨hw_lo, hw_hi, _, hzim⟩ := mem_ball_coords hσ₀_lo hη0 hw
    have hpos : 0 < ‖riemannZeta w‖ := norm_pos_iff.mpr (hne_ball w hw)
    have hbd := hstripζ w (by linarith) hw_hi (him_gt1 w hw).le
    have h1_le : 1 + |w.im| ≤ 3 * X := by dsimp [X]; linarith [abs_nonneg t₀]
    have hleM : ‖riemannZeta w‖ ≤ Cs' * (3 * X) ^ As' := by
      calc ‖riemannZeta w‖ ≤ Cs * (1 + |w.im|) ^ As := hbd
        _ ≤ Cs' * (3 * X) ^ As := by gcongr; exact le_max_right _ _
        _ ≤ Cs' * (3 * X) ^ As' := by
              gcongr
              · dsimp [X]; linarith [abs_nonneg t₀]
              · exact le_max_right _ _
    have hlog_bd : Real.log (Cs' * (3 * X) ^ As') ≤ K_log * Real.log X := by
      have hXpos : 0 < X := by linarith
      rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity),
        Real.log_mul (by norm_num) hXpos.ne']
      have hconst_nn : 0 ≤ Real.log Cs' + As' * Real.log 3 := by
        have h1 : 0 ≤ Real.log Cs' := Real.log_nonneg (le_max_left _ _)
        have h2 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
        have h3 : 0 ≤ As' := by linarith [le_max_left (1 : ℝ) As]
        positivity
      have hrat : (1 : ℝ) ≤ Real.log X / Real.log 2 := (one_le_div hlog2).mpr hlogX_ge
      have hc : Real.log Cs' + As' * Real.log 3 ≤
          (Real.log Cs' + As' * Real.log 3) / Real.log 2 * Real.log X := by
        have hmul := mul_le_mul_of_nonneg_left hrat hconst_nn
        have heq : (Real.log Cs' + As' * Real.log 3) / Real.log 2 * Real.log X =
            (Real.log Cs' + As' * Real.log 3) * (Real.log X / Real.log 2) := by ring
        linarith
      have hlogX_nn : 0 ≤ Real.log X := by linarith
      dsimp [K_log]
      linarith
    calc Real.log ‖riemannZeta w‖ ≤ Real.log (Cs' * (3 * X) ^ As') := Real.log_le_log hpos hleM
      _ ≤ K_log * Real.log X := hlog_bd
      _ ≤ K_eff * Real.log X := mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
  have hz_ne1 : z ≠ 1 := fun h ↦ by
    have him : t₀ = 0 := by
      have := congrArg Complex.im h
      simpa [z] using this
    rw [him, abs_zero] at ht5; linarith
  rw [invLFunction_eq_inv_of_s_ne_one _ hz_ne1, LFunction_modOne_eq]
  have hcore := norm_inv_le_exp_rpow_of_zeroFree_ball hσ₀_lo hσ₀_hi hη0 hη1
    (le_max_left _ _) hB1 hdiff_ball hne_ball hinner houter hz_mem
  have hBα : B ^ α = K_eff ^ α * (Real.log X) ^ α :=
    Real.mul_rpow (by positivity) (by linarith)
  refine hcore.trans ?_
  rw [hBα, ← mul_assoc]
  exact hexp_bd X hX2

/-- Local zero-free box bound for the principal character modulo `1` (i.e. `riemannZeta`). -/
private lemma exists_norm_invLFunction_le_of_zeroFree_box_modOne
    {η ε : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 2) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {σ₀ t₀ : ℝ}, (1 / 2 : ℝ) ≤ σ₀ → σ₀ ≤ 1 →
      (∀ ρ : ℂ, riemannZeta ρ = 0 → σ₀ < ρ.re → ρ.re < 1 → |ρ.im - t₀| ≤ 4 → False) →
      ∀ σ : ℝ, σ₀ + η ≤ σ → σ ≤ 2 →
        ‖invLFunction (1 : DirichletCharacter ℂ 1) ((σ : ℂ) + (t₀ : ℂ) * I)‖ ≤
          C * (|t₀| + 4) ^ ε := by
  obtain ⟨C₁, hC₁, hsmall⟩ := exists_norm_invLFunction_le_of_zeroFree_box_modOne_small hη0 hη1
  obtain ⟨C₂, hC₂, hlarge⟩ := exists_norm_invLFunction_le_of_zeroFree_box_modOne_large hη0 hη1 hε
  refine ⟨max C₁ C₂, by positivity, fun {σ₀ t₀} hσ₀_lo hσ₀_hi hzf σ hσ_lo hσ_hi ↦ ?_⟩
  rcases le_or_gt |t₀| 5 with ht5 | ht5
  · have ht_ge1 : (1 : ℝ) ≤ (|t₀| + 4) ^ ε :=
      Real.one_le_rpow (by linarith [abs_nonneg t₀]) hε.le
    calc ‖invLFunction (1 : DirichletCharacter ℂ 1) ((σ : ℂ) + (t₀ : ℂ) * I)‖
        ≤ C₁ := hsmall hσ₀_lo hσ₀_hi ht5 hzf σ hσ_lo hσ_hi
      _ = C₁ * 1 := (mul_one _).symm
      _ ≤ max C₁ C₂ * (|t₀| + 4) ^ ε := by gcongr; exact le_max_left _ _
  · exact (hlarge hσ₀_lo hσ₀_hi ht5 hzf σ hσ_lo hσ_hi).trans (by gcongr; exact le_max_right _ _)

/-! ### Section 6: Unified local zero-free box theorem and global `GQRH` corollary -/

/-- **Uniform local zero-free rectangle bound for `invLFunction`**: for every `η ∈ (0, 1 / 2]` and
`ε > 0`, there exists a constant `C > 0` (independent of `q`, `χ`, `σ₀`, `t₀`, `σ`) such that for
every modulus `q ≥ 1`, every Dirichlet character `χ : DirichletCharacter ℂ q`, every `σ₀ ∈ [1/2, 1]`
and `t₀ : ℝ` for which `χ.LFunction` has no zeros in `(σ₀, 1) × [t₀ - 4, t₀ + 4]`, and every
`σ ∈ [σ₀ + η, 2]`,
`‖invLFunction χ (σ + t₀ * I)‖ ≤ C * (q * (|t₀| + 4)) ^ ε`. -/
theorem exists_norm_invLFunction_le_of_zeroFree_box {η ε : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 2)
    (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {σ₀ t₀ : ℝ},
      (1 / 2 : ℝ) ≤ σ₀ → σ₀ ≤ 1 →
      (∀ ρ : ℂ, χ.LFunction ρ = 0 → σ₀ < ρ.re → ρ.re < 1 → |ρ.im - t₀| ≤ 4 → False) →
      ∀ σ : ℝ, σ₀ + η ≤ σ → σ ≤ 2 →
        ‖invLFunction χ ((σ : ℂ) + (t₀ : ℂ) * I)‖ ≤ C * ((q : ℝ) * (|t₀| + 4)) ^ ε := by
  obtain ⟨C_eul, hC_eul, heul⟩ := exists_norm_invLFunction_le_primitiveCharacter (ε := ε / 2)
    (half_pos hε)
  obtain ⟨C_prim, hC_prim, hprim⟩ :=
    exists_norm_invLFunction_le_of_zeroFree_box_primitive_ne_one hη0 hη1 (half_pos hε)
  obtain ⟨C_zeta, hC_zeta, hzeta⟩ :=
    exists_norm_invLFunction_le_of_zeroFree_box_modOne hη0 hη1 (half_pos hε)
  refine ⟨C_eul * max C_prim C_zeta, by positivity,
    fun {q} _ χ {σ₀ t₀} hσ₀_lo hσ₀_hi hzf σ hσ_lo hσ_hi ↦ ?_⟩
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr (NeZero.pos q)
  have hcond_le : (χ.conductor : ℝ) ≤ (q : ℝ) :=
    Nat.cast_le.mpr (Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level)
  have ht1 : (1 : ℝ) ≤ |t₀| + 4 := by linarith [abs_nonneg t₀]
  have hz_re : (1 / 2 : ℝ) ≤ ((σ : ℂ) + (t₀ : ℂ) * I).re := by simp; linarith
  have hred := heul χ hz_re
  -- Transfer the zero-free box from `χ` to `χ.primitiveCharacter`.
  have hzf_prim : ∀ ρ : ℂ,
      @LFunction _ ⟨χ.conductor_ne_zero⟩ χ.primitiveCharacter ρ = 0 →
      σ₀ < ρ.re → ρ.re < 1 → |ρ.im - t₀| ≤ 4 → False := by
    intro ρ h0 hlo hhi him
    have hρ1 : ρ ≠ 1 := fun h ↦ by simp [h] at hhi
    have hcl := LFunction_changeLevel χ.conductor_dvd_level χ.primitiveCharacter (Or.inr hρ1)
    rw [χ.changeLevel_primitiveCharacter, h0, zero_mul] at hcl
    exact hzf ρ hcl hlo hhi him
  -- Bound the primitive factor by `max C_prim C_zeta * (q * (|t₀| + 4)) ^ (ε / 2)`.
  have hprim_bd :
      ‖@invLFunction _ ⟨χ.conductor_ne_zero⟩ χ.primitiveCharacter ((σ : ℂ) + (t₀ : ℂ) * I)‖ ≤
        max C_prim C_zeta * ((q : ℝ) * (|t₀| + 4)) ^ (ε / 2) := by
    rcases eq_or_ne χ.primitiveCharacter 1 with h1 | hne1
    · have hcond1 : χ.conductor = 1 :=
        (eq_one_iff_conductor_eq_one (χ := χ)).mp <| by
          rw [← χ.changeLevel_primitiveCharacter, h1, map_one]
      have hzf_zeta : ∀ ρ : ℂ, riemannZeta ρ = 0 → σ₀ < ρ.re → ρ.re < 1 → |ρ.im - t₀| ≤ 4 →
          False := by
        intro ρ h0 hlo hhi him
        have hρ1 : ρ ≠ 1 := fun h ↦ by simp [h] at hhi
        have hcl : χ.LFunction ρ = 0 := by
          rw [← χ.changeLevel_primitiveCharacter, h1, map_one]
          have htriv := LFunctionTrivChar_eq_mul_riemannZeta (N := q) hρ1
          change (1 : DirichletCharacter ℂ q).LFunction ρ = 0
          rw [show (1 : DirichletCharacter ℂ q).LFunction ρ = LFunctionTrivChar q ρ from rfl,
            htriv, h0, mul_zero]
        exact hzf ρ hcl hlo hhi him
      have heq_one :
          @invLFunction _ ⟨χ.conductor_ne_zero⟩ χ.primitiveCharacter ((σ : ℂ) + (t₀ : ℂ) * I) =
            invLFunction (1 : DirichletCharacter ℂ 1) ((σ : ℂ) + (t₀ : ℂ) * I) := by
        rcases eq_or_ne ((σ : ℂ) + (t₀ : ℂ) * I) 1 with hz1 | hz1
        · rw [hz1, h1, invLFunction_one_one, invLFunction_one_one]
        · rw [invLFunction_eq_inv_of_s_ne_one _ hz1, invLFunction_eq_inv_of_s_ne_one _ hz1,
            LFunction_modOne_eq, h1]
          have htriv := LFunctionTrivChar_eq_mul_riemannZeta (N := χ.conductor) hz1
          change (LFunctionTrivChar χ.conductor _)⁻¹ = _
          rw [htriv, hcond1, Nat.primeFactors_one, Finset.prod_empty, one_mul]
      rw [heq_one]
      have hzb := hzeta hσ₀_lo hσ₀_hi hzf_zeta σ hσ_lo hσ_hi
      have hpow_le : (|t₀| + 4) ^ (ε / 2) ≤ ((q : ℝ) * (|t₀| + 4)) ^ (ε / 2) :=
        Real.rpow_le_rpow (by positivity) (le_mul_of_one_le_left (by positivity) hq1)
          (half_pos hε).le
      calc ‖invLFunction (1 : DirichletCharacter ℂ 1) ((σ : ℂ) + (t₀ : ℂ) * I)‖
          ≤ C_zeta * (|t₀| + 4) ^ (ε / 2) := hzb
        _ ≤ max C_prim C_zeta * ((q : ℝ) * (|t₀| + 4)) ^ (ε / 2) := by
            gcongr; exact le_max_right _ _
    · have hpb := hprim χ.primitiveCharacter χ.primitiveCharacter_isPrimitive hne1
        hσ₀_lo hσ₀_hi hzf_prim σ hσ_lo hσ_hi
      have hpow_le : ((χ.conductor : ℝ) * (|t₀| + 4)) ^ (ε / 2) ≤
          ((q : ℝ) * (|t₀| + 4)) ^ (ε / 2) :=
        Real.rpow_le_rpow (by positivity) (by gcongr) (half_pos hε).le
      calc ‖@invLFunction _ ⟨χ.conductor_ne_zero⟩ χ.primitiveCharacter ((σ : ℂ) + (t₀ : ℂ) * I)‖
          ≤ C_prim * ((χ.conductor : ℝ) * (|t₀| + 4)) ^ (ε / 2) := hpb
        _ ≤ max C_prim C_zeta * ((q : ℝ) * (|t₀| + 4)) ^ (ε / 2) := by
            gcongr; exact le_max_left _ _
  have hq_le : (q : ℝ) ^ (ε / 2) ≤ ((q : ℝ) * (|t₀| + 4)) ^ (ε / 2) :=
    Real.rpow_le_rpow (by positivity) (le_mul_of_one_le_right (by positivity) ht1) (half_pos hε).le
  calc ‖invLFunction χ ((σ : ℂ) + (t₀ : ℂ) * I)‖
      ≤ C_eul * (q : ℝ) ^ (ε / 2) *
          ‖@invLFunction _ ⟨χ.conductor_ne_zero⟩ χ.primitiveCharacter ((σ : ℂ) + (t₀ : ℂ) * I)‖ :=
        hred
    _ ≤ C_eul * ((q : ℝ) * (|t₀| + 4)) ^ (ε / 2) *
          (max C_prim C_zeta * ((q : ℝ) * (|t₀| + 4)) ^ (ε / 2)) := by
        gcongr
    _ = C_eul * max C_prim C_zeta *
          (((q : ℝ) * (|t₀| + 4)) ^ (ε / 2) * ((q : ℝ) * (|t₀| + 4)) ^ (ε / 2)) := by ring
    _ = C_eul * max C_prim C_zeta * ((q : ℝ) * (|t₀| + 4)) ^ ε := by
        rw [← Real.rpow_add (by positivity), add_halves]

/-- **Global reciprocal bound under `GeneralizedQuasiRiemannHypothesis a`**: assuming
`GeneralizedQuasiRiemannHypothesis a` with `1 / 2 ≤ a`, for every `η > 0` and `ε > 0`, there
exists `C > 0` such that `‖invLFunction χ s‖ ≤ C * (q * (|s.im| + 4)) ^ ε` uniformly for all
moduli `q ≥ 1`, Dirichlet characters `χ : DirichletCharacter ℂ q`, and `s : ℂ` with
`a + η ≤ s.re`. -/
theorem exists_norm_invLFunction_le_of_generalizedQuasiRiemannHypothesis {a η ε : ℝ}
    (ha : (1 / 2 : ℝ) ≤ a) (hη : 0 < η) (hε : 0 < ε)
    (hGQRH : GeneralizedQuasiRiemannHypothesis a) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      a + η ≤ s.re → ‖invLFunction χ s‖ ≤ C * ((q : ℝ) * (|s.im| + 4)) ^ ε := by
  set η' : ℝ := min η (1 / 2)
  have hη'_pos : 0 < η' := lt_min hη (by norm_num)
  have hη'_le : η' ≤ 1 / 2 := min_le_right _ _
  obtain ⟨C₀, hC₀, hbox⟩ := exists_norm_invLFunction_le_of_zeroFree_box hη'_pos hη'_le hε
  refine ⟨max 4 C₀, by positivity, fun {q} _ χ s hs ↦ ?_⟩
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr (NeZero.pos q)
  have hbase : (1 : ℝ) ≤ (q : ℝ) * (|s.im| + 4) := by nlinarith [abs_nonneg s.im]
  have hpow1 : (1 : ℝ) ≤ ((q : ℝ) * (|s.im| + 4)) ^ ε := Real.one_le_rpow hbase hε.le
  rcases le_or_gt 2 s.re with hge2 | hlt2
  · calc ‖invLFunction χ s‖ ≤ 4 := norm_invLFunction_le_four_of_two_le_re χ hge2
      _ = 4 * 1 := (mul_one _).symm
      _ ≤ max 4 C₀ * ((q : ℝ) * (|s.im| + 4)) ^ ε := by gcongr; exact le_max_left _ _
  · set σ₀ : ℝ := min a 1
    have hσ₀_lo : (1 / 2 : ℝ) ≤ σ₀ := le_min ha (by norm_num)
    have hσ₀_hi : σ₀ ≤ 1 := min_le_right _ _
    have hzf : ∀ ρ : ℂ, χ.LFunction ρ = 0 → σ₀ < ρ.re → ρ.re < 1 → |ρ.im - s.im| ≤ 4 → False := by
      intro ρ h0 hlo hhi _
      have hρ1 : ρ ≠ 1 := fun h ↦ by simp [h] at hhi
      rcases le_or_gt a 1 with ha1 | ha1
      · have ha_eq : σ₀ = a := min_eq_left ha1
        rw [ha_eq] at hlo
        exact hGQRH.LFunction_ne_zero χ hlo (Or.inr hρ1) h0
      · have h1_eq : σ₀ = 1 := min_eq_right ha1.le
        rw [h1_eq] at hlo
        linarith
    have hσ_lo : σ₀ + η' ≤ s.re := by
      have h1 : σ₀ ≤ a := min_le_left _ _
      have h2 : η' ≤ η := min_le_left _ _
      linarith
    have hs_eq : ((s.re : ℂ) + (s.im : ℂ) * I) = s := Complex.re_add_im s
    have hbd := hbox χ hσ₀_lo hσ₀_hi hzf s.re hσ_lo hlt2.le
    rw [hs_eq] at hbd
    exact hbd.trans (by gcongr; exact le_max_right _ _)

end DirichletCharacter
