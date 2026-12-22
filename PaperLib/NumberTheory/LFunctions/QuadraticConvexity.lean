module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import TauCeti.Analysis.Complex.FiniteOrder
public import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Character

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import PaperLib.NumberTheory.LFunctions.DirichletBounds
import PaperLib.NumberTheory.LSeries.Uncompleted
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import TauCeti.Analysis.Complex.PhragmenLindelof.VerticalStrip
import TauCeti.Analysis.SpecialFunctions.Gamma.Reciprocal.Growth
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.Dirichlet.Basic
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.Dirichlet.Growth
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Realization

/-!
# Critical-Line Conductor Exponents and Convexity Bounds for Real Quadratic Dirichlet $L$-Functions

This module establishes the analytic properties of the complex-valued primitive Dirichlet character
`χ_D = (TauCeti.Multiquadratic.fundamentalDiscriminantChar D hD).ringHomComp (Int.castRingHom ℂ)`
for positive fundamental discriminants `1 < D`, defines the critical-line conductor exponent
predicate `DirichletCharacter.IsQuadraticCriticalLineExponent θ`, and proves the convexity bound
`DirichletCharacter.isQuadraticCriticalLineExponent_one_fourth` (`θ = 1 / 4`) in Lean with standard
axioms via
the asymmetric functional equation (`DirichletCharacter.LFunction_one_sub_eq_of_even`), Stirling
bounds (`RiemannZeta.exists_norm_chi_factor_le`), and the Phragmén–Lindelöf vertical-strip
maximum principle (`TauCeti.PhragmenLindelof.vertical_strip_of_isBigO_exp_rpow`).

## Main declarations

* `DirichletCharacter.isPrimitive_fundamentalDiscriminantChar_complex`,
  `DirichletCharacter.fundamentalDiscriminantChar_complex_ne_one`,
  `DirichletCharacter.even_fundamentalDiscriminantChar_complex`,
  `DirichletCharacter.inv_fundamentalDiscriminantChar_complex`,
  `DirichletCharacter.differentiable_LFunction_fundamentalDiscriminantChar`,
  `DirichletCharacter.isFiniteOrder_LFunction_of_even`,
  `DirichletCharacter.isFiniteOrder_LFunction_fundamentalDiscriminantChar`: primitivity,
  nonprincipality, parity, self-duality, entirety, and finite order of `χ_D.LFunction`.
* `DirichletCharacter.IsQuadraticCriticalLineExponent`,
  `DirichletCharacter.isQuadraticCriticalLineExponent_def`,
  `DirichletCharacter.IsQuadraticCriticalLineExponent.mono`,
  `DirichletCharacter.IsQuadraticCriticalLineExponent.nonneg`: critical-line conductor exponent
  predicate and monotonicity.
* `DirichletCharacter.exists_norm_LFunction_half_add_mul_I_le_of_even`,
  `DirichletCharacter.isQuadraticCriticalLineExponent_one_fourth`: Phragmén–Lindelöf convexity
  bound on the critical line (`θ = 1 / 4`).

## References

* Dimitrios Chatzakos, Gergely Harcos, Ikuya Kaneko, *The Prime Geodesic Theorem in Arithmetic
  Progressions*, arXiv:2309.04186 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Complex Real Filter Set
open scoped Topology

namespace DirichletCharacter

open TauCeti.LFunctions TauCeti.Multiquadratic

/-! ### Section 1: Analytic properties of fundamental-discriminant characters -/

private lemma fundamentalDiscriminantChar_ringHomComp_eq_cast (D : ℤ)
    (hD : Int.IsFundamentalDiscr D) :
    ((fundamentalDiscriminantChar D hD).ringHomComp (Int.castRingHom ℂ) :
      DirichletCharacter ℂ D.natAbs) = fundamentalDiscriminantCharCast ℂ D hD := by
  ext a
  simp

private lemma orderLE_natCast_cpow_mul {N : ℕ} [NeZero N] (c : ℂ) :
    TauCeti.OrderLE (fun s : ℂ ↦ (N : ℂ) ^ (c * s)) 1 := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [show (fun s : ℂ ↦ (N : ℂ) ^ (c * s)) =
    fun s : ℂ ↦ Complex.exp ((Complex.log (N : ℂ) * c) * s) from
    funext fun s ↦ by rw [Complex.cpow_def_of_ne_zero hN, mul_assoc]]
  exact TauCeti.orderLE_cexp_mul (Complex.log (N : ℂ) * c)

/-- The complex-valued character of a fundamental discriminant `D` is primitive of conductor
`D.natAbs`. -/
theorem isPrimitive_fundamentalDiscriminantChar_complex {D : ℤ} (hD : Int.IsFundamentalDiscr D) :
    DirichletCharacter.IsPrimitive
      ((fundamentalDiscriminantChar D hD).ringHomComp (Int.castRingHom ℂ)) := by
  rw [fundamentalDiscriminantChar_ringHomComp_eq_cast]
  exact isPrimitive_fundamentalDiscriminantCharCast (R := ℂ) hD

/-- For every fundamental discriminant `1 < D`, the complex-valued character `χ_D` is
nonprincipal. -/
theorem fundamentalDiscriminantChar_complex_ne_one {D : ℤ} (hDgt : 1 < D)
    (hD : Int.IsFundamentalDiscr D) :
    (fundamentalDiscriminantChar D hD).ringHomComp (Int.castRingHom ℂ) ≠ 1 := by
  rw [fundamentalDiscriminantChar_ringHomComp_eq_cast]
  exact (fundamentalDiscriminantCharCast_eq_one_iff (R := ℂ) hD).not.mpr (by omega)

/-- For every positive fundamental discriminant `1 < D`, the complex-valued character `χ_D` is
even (`χ_D (-1) = 1`). -/
theorem even_fundamentalDiscriminantChar_complex {D : ℤ} (hDgt : 1 < D)
    (hD : Int.IsFundamentalDiscr D) :
    DirichletCharacter.Even
      ((fundamentalDiscriminantChar D hD).ringHomComp (Int.castRingHom ℂ)) := by
  rw [DirichletCharacter.Even, MulChar.ringHomComp_apply, fundamentalDiscriminantChar_neg_one hD]
  have hsign : D.sign = 1 := Int.sign_eq_one_of_pos (by omega)
  simp [hsign]

/-- The complex-valued character `χ_D` of a fundamental discriminant is quadratic, hence
self-inverse (`χ_D⁻¹ = χ_D`). -/
theorem inv_fundamentalDiscriminantChar_complex {D : ℤ} (hD : Int.IsFundamentalDiscr D) :
    ((fundamentalDiscriminantChar D hD).ringHomComp (Int.castRingHom ℂ))⁻¹ =
      (fundamentalDiscriminantChar D hD).ringHomComp (Int.castRingHom ℂ) := by
  rw [fundamentalDiscriminantChar_ringHomComp_eq_cast]
  exact (fundamentalDiscriminantCharCast_isQuadratic (R := ℂ) hD).inv

/-- For every fundamental discriminant `1 < D`, `χ_D.LFunction` is entire on `ℂ`. -/
theorem differentiable_LFunction_fundamentalDiscriminantChar {D : ℤ} (hDgt : 1 < D)
    (hD : Int.IsFundamentalDiscr D) [NeZero D.natAbs] :
    Differentiable ℂ
      (DirichletCharacter.LFunction
        ((fundamentalDiscriminantChar D hD).ringHomComp (Int.castRingHom ℂ))) :=
  DirichletCharacter.differentiable_LFunction (fundamentalDiscriminantChar_complex_ne_one hDgt hD)

/-- Every even nonprincipal primitive complex Dirichlet $L$-function `χ.LFunction` has finite
growth order (`TauCeti.IsFiniteOrder χ.LFunction`). -/
theorem isFiniteOrder_LFunction_of_even {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (he : χ.Even) :
    TauCeti.IsFiniteOrder χ.LFunction := by
  have hL_eq : χ.LFunction = fun s : ℂ ↦
      (q : ℂ) ^ ((-1 / 2 : ℂ) * s) * (Complex.Gammaℝ s)⁻¹ *
        (dirichletData χ hχ).entireCompletion s := by
    funext s
    have hp0 : (dirichletData χ hχ).polarOrder s = 0 := by
      rw [dirichletData_polarOrder_eq_zero χ hχ hne]; rfl
    rw [← PaperLib.LSeries.dirichletData_lFunction_eq χ hχ hne,
      PaperLib.LSeries.HasMeromorphicContinuation.lFunction_apply_of_polarOrder_eq_zero
        (dirichletData_hasMeromorphicContinuation χ hχ) hp0,
      congrFun (dirichletData_entireCompletion_eq χ hχ hne) s,
      dirichletData_conductor, PNat.mk_coe, AnalyticLFunctionData.invGammaFactor_def,
      dirichletData_gammaFactor, he.gammaFactor_def, dirichletData_completed,
      show (-s / 2 : ℂ) = (-1 / 2 : ℂ) * s by ring]
  rw [hL_eq]
  have hinvG : TauCeti.OrderLE (fun s : ℂ ↦ (Complex.Gammaℝ s)⁻¹) 1 :=
    TauCeti.orderLE_one_of_norm_le_exp_mul_log Complex.norm_inv_Gammaℝ_le_exp_mul_log
  exact ((orderLE_natCast_cpow_mul (-1 / 2)).mul hinvG).mul
    (dirichletData_entireCompletion_orderLE_one χ hχ) |>.isFiniteOrder

/-- For every fundamental discriminant `1 < D`, `χ_D.LFunction` has finite order on `ℂ`. -/
theorem isFiniteOrder_LFunction_fundamentalDiscriminantChar {D : ℤ} (hDgt : 1 < D)
    (hD : Int.IsFundamentalDiscr D) [NeZero D.natAbs] :
    TauCeti.IsFiniteOrder
      (DirichletCharacter.LFunction
        ((fundamentalDiscriminantChar D hD).ringHomComp (Int.castRingHom ℂ))) :=
  isFiniteOrder_LFunction_of_even
    (isPrimitive_fundamentalDiscriminantChar_complex hD)
    (fundamentalDiscriminantChar_complex_ne_one hDgt hD)
    (even_fundamentalDiscriminantChar_complex hDgt hD)

/-! ### Section 2: Critical-line conductor exponent predicate -/

/-- Critical-line conductor exponent predicate for real quadratic Dirichlet $L$-functions
`L(1/2 + it, χ_D)` over positive fundamental discriminants `1 < D`: `0 ≤ θ` and there exists a
uniform polynomial height exponent `A ≥ 0` such that for every `ε > 0`,
`‖L(1/2 + it, χ_D)‖ ≤ C * D^(θ + ε) * (1 + |t|)^A`. -/
def IsQuadraticCriticalLineExponent (θ : ℝ) : Prop :=
  0 ≤ θ ∧ ∃ A : ℝ, 0 ≤ A ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ (D : ℤ) (hDgt : 1 < D) (hD : Int.IsFundamentalDiscr D) (t : ℝ),
      have : NeZero D.natAbs := ⟨by omega⟩
      ‖DirichletCharacter.LFunction
          ((fundamentalDiscriminantChar D hD).ringHomComp (Int.castRingHom ℂ))
          ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C * (D : ℝ) ^ (θ + ε) * (1 + |t|) ^ A

/-- Definitional expansion of `DirichletCharacter.IsQuadraticCriticalLineExponent`. -/
theorem isQuadraticCriticalLineExponent_def (θ : ℝ) :
    IsQuadraticCriticalLineExponent θ ↔
      0 ≤ θ ∧ ∃ A : ℝ, 0 ≤ A ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ (D : ℤ) (hDgt : 1 < D) (hD : Int.IsFundamentalDiscr D) (t : ℝ),
          have : NeZero D.natAbs := ⟨by omega⟩
          ‖DirichletCharacter.LFunction
              ((fundamentalDiscriminantChar D hD).ringHomComp (Int.castRingHom ℂ))
              ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
            C * (D : ℝ) ^ (θ + ε) * (1 + |t|) ^ A :=
  Iff.rfl

/-- Any admissible critical-line conductor exponent is nonnegative. -/
theorem IsQuadraticCriticalLineExponent.nonneg {θ : ℝ}
    (hθ : IsQuadraticCriticalLineExponent θ) : 0 ≤ θ :=
  hθ.1

/-- Monotonicity of `IsQuadraticCriticalLineExponent`: any larger exponent `θ₂ ≥ θ₁` is also
admissible. -/
theorem IsQuadraticCriticalLineExponent.mono {θ₁ θ₂ : ℝ} (h12 : θ₁ ≤ θ₂)
    (hθ₁ : IsQuadraticCriticalLineExponent θ₁) : IsQuadraticCriticalLineExponent θ₂ := by
  refine ⟨hθ₁.1.trans h12, ?_⟩
  obtain ⟨A, hA, hε⟩ := hθ₁.2
  refine ⟨A, hA, fun ε hε0 ↦ ?_⟩
  obtain ⟨C, hC, hbd⟩ := hε ε hε0
  refine ⟨C, hC, fun D hDgt hD t ↦ ?_⟩
  have : NeZero D.natAbs := ⟨by omega⟩
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ D)
  refine (hbd D hDgt hD t).trans ?_
  gcongr

/-! ### Section 3: Phragmén–Lindelöf convexity bound under standard Lean axioms -/

private lemma norm_LFunction_le_one_add_inv {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    ‖χ.LFunction s‖ ≤ 1 + 1 / (s.re - 1) := by
  have hsum : Summable (fun n : ℕ ↦ LSeries.term (fun k : ℕ ↦ χ k) s n) :=
    χ.LSeriesSummable_of_one_lt_re hs
  have hsum1 : Summable (fun n : ℕ ↦ LSeries.term (fun k : ℕ ↦ χ k) s (n + 1)) :=
    (summable_nat_add_iff 1).mpr hsum
  have hzeta_sum : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-s.re)) :=
    (TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re hs).summable
  have hterm_le : ∀ n : ℕ, ‖LSeries.term (fun k : ℕ ↦ χ k) s (n + 1)‖ ≤
      ((n : ℝ) + 1) ^ (-s.re) := fun n ↦ by
    rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n), norm_div,
      Complex.norm_natCast_cpow_of_pos (Nat.succ_pos n)]
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [Real.rpow_neg hn.le, ← one_div]
    push_cast
    exact div_le_div_of_nonneg_right (χ.norm_le_one _) (by positivity)
  have hzeta_real : ∑' n : ℕ, ((n : ℝ) + 1) ^ (-s.re) ≤ 1 + 1 / (s.re - 1) := by
    have hz_eq : riemannZeta (s.re : ℂ) = ((∑' n : ℕ, ((n : ℝ) + 1) ^ (-s.re) : ℝ) : ℂ) := by
      rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa using hs), Complex.ofReal_tsum]
      refine tsum_congr fun n ↦ ?_
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow hn.le, one_div, ← Complex.ofReal_inv, ← Real.rpow_neg hn.le,
        Complex.ofReal_cpow hn.le]
    have hnorm : ‖riemannZeta (s.re : ℂ)‖ = ∑' n : ℕ, ((n : ℝ) + 1) ^ (-s.re) := by
      rw [hz_eq, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (tsum_nonneg fun n ↦ Real.rpow_nonneg (by positivity) _)]
    rw [← hnorm]
    exact RiemannZeta.norm_riemannZeta_le_one_add_inv (by simpa using hs)
  rw [χ.LFunction_eq_LSeries hs, LSeries, hsum.tsum_eq_zero_add, LSeries.term_zero, zero_add]
  exact (norm_tsum_le_tsum_norm hsum1.norm).trans
    ((hsum1.norm.tsum_le_tsum hterm_le hzeta_sum).trans hzeta_real)

private lemma one_add_abs_rpow_mul_exp_neg_sq_le {α : ℝ} (hα : 0 ≤ α) (u : ℝ) :
    (1 + |u|) ^ α * Real.exp (-u ^ 2) ≤ 2 ^ α * (⌈α / 2⌉₊.factorial : ℝ) := by
  let m : ℕ := ⌈α / 2⌉₊
  have hm_fac : (1 : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  rcases le_total |u| 1 with hu | hu
  · have h1 : (1 + |u|) ^ α ≤ 2 ^ α := Real.rpow_le_rpow (by positivity) (by linarith) hα
    have h2 : Real.exp (-u ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [sq_nonneg u])
    exact (mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)).trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hm_fac (by positivity))
  · have h1 : (1 + |u|) ^ α ≤ (2 * |u|) ^ α := Real.rpow_le_rpow (by positivity) (by linarith) hα
    have h3 : |u| ^ α ≤ (u ^ 2) ^ m := by
      have hsq : |u| ^ α = (u ^ 2) ^ (α / 2) := by
        rw [← sq_abs u, ← Real.rpow_natCast |u| 2, ← Real.rpow_mul (abs_nonneg u)]; congr 1; ring
      rw [hsq, ← Real.rpow_natCast (u ^ 2) m]
      exact Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_abs u]) (Nat.le_ceil _)
    have h4 : (u ^ 2) ^ m * Real.exp (-u ^ 2) ≤ (m.factorial : ℝ) := by
      have hpow := Real.pow_div_factorial_le_exp (u ^ 2) (sq_nonneg u) m
      rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))] at hpow
      calc (u ^ 2) ^ m * Real.exp (-u ^ 2)
          ≤ (Real.exp (u ^ 2) * (m.factorial : ℝ)) * Real.exp (-u ^ 2) := by gcongr
        _ = (m.factorial : ℝ) * (Real.exp (u ^ 2) * Real.exp (-u ^ 2)) := by ring
        _ = (m.factorial : ℝ) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    calc (1 + |u|) ^ α * Real.exp (-u ^ 2)
        ≤ (2 ^ α * |u| ^ α) * Real.exp (-u ^ 2) := by
          rw [← Real.mul_rpow zero_le_two (abs_nonneg u)]; gcongr
      _ ≤ 2 ^ α * ((u ^ 2) ^ m * Real.exp (-u ^ 2)) := by rw [mul_assoc]; gcongr
      _ ≤ 2 ^ α * (m.factorial : ℝ) := mul_le_mul_of_nonneg_left h4 (by positivity)

private lemma phragmen_lindelof_convexity_mul_interp {σ₁ σ₂ M₁ M₂ α : ℝ}
    (hσ : σ₁ < σ₂) (hα : 0 ≤ α) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) :
    ∃ C > 0, ∀ {L : ℂ → ℂ} {Q : ℝ}, 1 ≤ Q →
      Differentiable ℂ L → TauCeti.IsFiniteOrder L →
      (∀ t : ℝ, ‖L ((σ₁ : ℂ) + (t : ℂ) * I)‖ ≤ M₁ * (Q * (1 + |t|)) ^ α) →
      (∀ t : ℝ, ‖L ((σ₂ : ℂ) + (t : ℂ) * I)‖ ≤ M₂) →
      ∀ s : ℂ, s.re ∈ Set.Icc σ₁ σ₂ →
        ‖L s‖ ≤ C * (Q * (1 + |s.im|)) ^ (α * (σ₂ - s.re) / (σ₂ - σ₁)) := by
  let B : ℝ := max (σ₁ ^ 2) (σ₂ ^ 2)
  let Kα : ℝ := 2 ^ α * (⌈α / 2⌉₊.factorial : ℝ)
  let C : ℝ := max (M₁ * Real.exp B * Kα) (M₂ * Real.exp B) + 1
  have hC : 0 < C := by
    have : 0 ≤ max (M₁ * Real.exp B * Kα) (M₂ * Real.exp B) := le_max_of_le_right (by positivity)
    dsimp [C]; linarith
  refine ⟨C, hC, fun {L Q} hQ1 hL hord h₁ h₂ s hs ↦ ?_⟩
  let t₀ : ℝ := s.im
  let R₁ : ℝ := 1 + |t₀|
  have hR₁1 : 1 ≤ R₁ := le_add_of_nonneg_right (abs_nonneg t₀)
  have hR₁0 : 0 < R₁ := by linarith
  have hQ0 : 0 < Q := by linarith
  let R : ℝ := Q * R₁
  have hR1 : 1 ≤ R := one_le_mul_of_one_le_of_one_le hQ1 hR₁1
  have hR0 : 0 < R := mul_pos hQ0 hR₁0
  let q_exp : ℂ → ℂ := fun w ↦ -(α : ℂ) * ((σ₂ : ℂ) - w) / ((σ₂ : ℂ) - (σ₁ : ℂ))
  let F : ℂ → ℂ := fun w ↦ L w * Complex.exp ((w - (t₀ : ℂ) * I) ^ 2) * (R : ℂ) ^ (q_exp w)
  have hF_diff : Differentiable ℂ F :=
    (hL.mul ((differentiable_id.sub_const _).pow 2).cexp).mul (Differentiable.const_cpow
      (((differentiable_const (-(α : ℂ))).mul
        ((differentiable_const (σ₂ : ℂ)).sub differentiable_id)).div_const _)
      (Or.inl (ofReal_ne_zero.mpr hR0.ne')))
  have hq_re : ∀ w : ℂ, (q_exp w).re = -α * (σ₂ - w.re) / (σ₂ - σ₁) := fun w ↦ by
    have hsub : ((σ₂ : ℂ) - (σ₁ : ℂ)) = ((σ₂ - σ₁ : ℝ) : ℂ) := by push_cast; rfl
    dsimp [q_exp]; rw [hsub, Complex.div_ofReal_re]
    simp only [neg_mul, neg_re, mul_re, ofReal_re, sub_re, ofReal_im, sub_im, zero_mul, sub_zero]
  have hnorm_Rpow : ∀ w : ℂ, ‖(R : ℂ) ^ (q_exp w)‖ = R ^ (-α * (σ₂ - w.re) / (σ₂ - σ₁)) :=
    fun w ↦ by rw [Complex.norm_cpow_eq_rpow_re_of_pos hR0, hq_re]
  have hnorm_exp : ∀ w : ℂ,
      ‖Complex.exp ((w - (t₀ : ℂ) * I) ^ 2)‖ = Real.exp (w.re ^ 2 - (w.im - t₀) ^ 2) :=
    fun w ↦ by
      rw [Complex.norm_exp]; congr 1
      simp only [sq, mul_re, sub_re, sub_im, ofReal_re, mul_im, ofReal_im, I_re, I_im]; ring
  have hF_ord : ∃ A B₀ : ℝ, F =O[Bornology.cobounded ℂ ⊓ 𝓟 (Complex.re ⁻¹' Set.Ioo σ₁ σ₂)]
      (fun w ↦ Real.exp (B₀ * ‖w‖ ^ A)) := by
    obtain ⟨A, hA⟩ := TauCeti.isFiniteOrder_def.mp hord
    refine ⟨A + 1, 1, Asymptotics.IsBigO.trans (g := L) ?_ ?_⟩
    · refine Asymptotics.IsBigO.of_bound (Real.exp B) ?_
      rw [Filter.eventually_inf_principal]
      refine Eventually.of_forall fun w hw ↦ ?_
      have hw' := Set.Ioo_subset_Icc_self hw
      have hre_sq : w.re ^ 2 ≤ B := by
        rcases le_total w.re 0 with hneg | hpos
        · exact (by nlinarith [hw'.1] : w.re ^ 2 ≤ σ₁ ^ 2).trans (le_max_left _ _)
        · exact (by nlinarith [hw'.2] : w.re ^ 2 ≤ σ₂ ^ 2).trans (le_max_right _ _)
      have hexp_bd : ‖Complex.exp ((w - (t₀ : ℂ) * I) ^ 2)‖ ≤ Real.exp B := by
        rw [hnorm_exp]; exact Real.exp_le_exp.mpr (by linarith [sq_nonneg (w.im - t₀)])
      have hR_bd : ‖(R : ℂ) ^ (q_exp w)‖ ≤ 1 := by
        rw [hnorm_Rpow]; refine Real.rpow_le_one_of_one_le_of_nonpos hR1 ?_
        have hpos : 0 ≤ α * (σ₂ - w.re) / (σ₂ - σ₁) :=
          div_nonneg (mul_nonneg hα (by linarith [hw.2])) (sub_pos.mpr hσ).le
        linarith [show -α * (σ₂ - w.re) / (σ₂ - σ₁) = -(α * (σ₂ - w.re) / (σ₂ - σ₁)) by ring]
      dsimp [F]; rw [norm_mul, norm_mul]
      calc ‖L w‖ * ‖Complex.exp ((w - (t₀ : ℂ) * I) ^ 2)‖ * ‖(R : ℂ) ^ (q_exp w)‖
          ≤ ‖L w‖ * Real.exp B * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hexp_bd (norm_nonneg _)) hR_bd
              (norm_nonneg _) (by positivity)
        _ = Real.exp B * ‖L w‖ := by ring
    · simpa only [one_mul] using (hA.isBigO (by linarith : A < A + 1)).mono inf_le_left
  have hleft : ∀ w : ℂ, w.re = σ₁ → ‖F w‖ ≤ C := fun w hw ↦ by
    have hw_eq : w = (σ₁ : ℂ) + (w.im : ℂ) * I := by apply Complex.ext <;> simp [hw]
    have hLw : ‖L w‖ ≤ M₁ * (Q * (1 + |w.im|)) ^ α := by simpa [← hw_eq] using h₁ w.im
    have hexp_w : ‖Complex.exp ((w - (t₀ : ℂ) * I) ^ 2)‖ ≤
        Real.exp B * Real.exp (-(w.im - t₀) ^ 2) := by
      rw [hnorm_exp, hw, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [le_max_left (σ₁ ^ 2) (σ₂ ^ 2)])
    have hR_w : ‖(R : ℂ) ^ (q_exp w)‖ = Q ^ (-α) * R₁ ^ (-α) := by
      rw [hnorm_Rpow, hw]
      have hsub : σ₂ - σ₁ ≠ 0 := (sub_pos.mpr hσ).ne'
      rw [show -α * (σ₂ - σ₁) / (σ₂ - σ₁) = -α by field_simp]
      exact Real.mul_rpow hQ0.le hR₁0.le
    have htri : 1 + |w.im| ≤ R₁ * (1 + |w.im - t₀|) := by
      have h1 : |w.im| ≤ |t₀| + |w.im - t₀| := by
        simpa [sub_add_cancel] using abs_add_le t₀ (w.im - t₀)
      dsimp [R₁]; nlinarith [abs_nonneg t₀, abs_nonneg (w.im - t₀)]
    have hpow_ratio : (1 + |w.im|) ^ α * R₁ ^ (-α) ≤ (1 + |w.im - t₀|) ^ α := by
      rw [Real.rpow_neg hR₁0.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hR₁0 α),
        ← Real.mul_rpow (by positivity) (by positivity), mul_comm (1 + |w.im - t₀|)]
      exact Real.rpow_le_rpow (by positivity) htri hα
    have hQ_mul : Q ^ α * Q ^ (-α) = 1 := by
      rw [← Real.rpow_add hQ0, add_neg_cancel, Real.rpow_zero]
    dsimp [F]; rw [norm_mul, norm_mul, hR_w]
    calc ‖L w‖ * ‖Complex.exp ((w - (t₀ : ℂ) * I) ^ 2)‖ * (Q ^ (-α) * R₁ ^ (-α))
        ≤ (M₁ * (Q * (1 + |w.im|)) ^ α) * (Real.exp B * Real.exp (-(w.im - t₀) ^ 2)) *
            (Q ^ (-α) * R₁ ^ (-α)) := by gcongr
      _ = M₁ * Real.exp B * (Q ^ α * Q ^ (-α)) *
            (((1 + |w.im|) ^ α * R₁ ^ (-α)) * Real.exp (-(w.im - t₀) ^ 2)) := by
            rw [Real.mul_rpow hQ0.le (by positivity)]; ring
      _ = M₁ * Real.exp B * (((1 + |w.im|) ^ α * R₁ ^ (-α)) * Real.exp (-(w.im - t₀) ^ 2)) := by
            rw [hQ_mul, mul_one]
      _ ≤ M₁ * Real.exp B * ((1 + |w.im - t₀|) ^ α * Real.exp (-(w.im - t₀) ^ 2)) := by gcongr
      _ ≤ M₁ * Real.exp B * Kα := by gcongr; exact one_add_abs_rpow_mul_exp_neg_sq_le hα (w.im - t₀)
      _ ≤ C := by dsimp [C]; linarith [le_max_left (M₁ * Real.exp B * Kα) (M₂ * Real.exp B)]
  have hright : ∀ w : ℂ, w.re = σ₂ → ‖F w‖ ≤ C := fun w hw ↦ by
    have hw_eq : w = (σ₂ : ℂ) + (w.im : ℂ) * I := by apply Complex.ext <;> simp [hw]
    have hLw : ‖L w‖ ≤ M₂ := by simpa [← hw_eq] using h₂ w.im
    have hexp_w : ‖Complex.exp ((w - (t₀ : ℂ) * I) ^ 2)‖ ≤ Real.exp B := by
      rw [hnorm_exp, hw]
      exact Real.exp_le_exp.mpr
        (by linarith [le_max_right (σ₁ ^ 2) (σ₂ ^ 2), sq_nonneg (w.im - t₀)])
    have hR_w : ‖(R : ℂ) ^ (q_exp w)‖ = 1 := by
      rw [hnorm_Rpow, hw, sub_self, mul_zero, zero_div, Real.rpow_zero]
    dsimp [F]; rw [norm_mul, norm_mul, hR_w, mul_one]
    calc ‖L w‖ * ‖Complex.exp ((w - (t₀ : ℂ) * I) ^ 2)‖
        ≤ M₂ * Real.exp B := mul_le_mul hLw hexp_w (norm_nonneg _) hM₂
      _ ≤ C := by dsimp [C]; linarith [le_max_right (M₁ * Real.exp B * Kα) (M₂ * Real.exp B)]
  have hstrip := TauCeti.PhragmenLindelof.vertical_strip_of_isBigO_exp_rpow
    hσ hF_diff.diffContOnCl hF_ord hleft hright hs
  have hexp_s : 1 ≤ ‖Complex.exp ((s - (t₀ : ℂ) * I) ^ 2)‖ := by
    rw [hnorm_exp]; dsimp [t₀]
    rw [sub_self, zero_pow two_ne_zero, sub_zero, Real.one_le_exp_iff]; exact sq_nonneg s.re
  have hR_s : ‖(R : ℂ) ^ (q_exp s)‖ = R ^ (-(α * (σ₂ - s.re) / (σ₂ - σ₁))) := by
    rw [hnorm_Rpow]; congr 1; ring
  dsimp [F] at hstrip; rw [norm_mul, norm_mul, hR_s] at hstrip
  have hL_mul : ‖L s‖ * R ^ (-(α * (σ₂ - s.re) / (σ₂ - σ₁))) ≤ C :=
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (norm_nonneg _) hexp_s)
      (Real.rpow_nonneg hR0.le _)).trans hstrip
  rw [Real.rpow_neg hR0.le, ← div_eq_mul_inv,
    div_le_iff₀ (Real.rpow_pos_of_pos hR0 _)] at hL_mul
  exact hL_mul

/-- **Critical-line convexity bound for even primitive Dirichlet $L$-functions**: for every
`η ∈ (0, 1]`, there exists a constant `C > 0` (independent of `q`, `χ`, and `t`) such that for
every even primitive nonprincipal character `χ : DirichletCharacter ℂ q` and every `t : ℝ`,
`‖χ.LFunction (1 / 2 + t * I)‖ ≤ C * q ^ (1 / 4 + η / 2) * (1 + |t|) ^ (1 / 4 + η / 2)`. -/
theorem exists_norm_LFunction_half_add_mul_I_le_of_even {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) :
    ∃ C > 0, ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ ≠ 1 → χ.Even → ∀ t : ℝ,
        ‖χ.LFunction ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          C * (q : ℝ) ^ (1 / 4 + η / 2) * (1 + |t|) ^ (1 / 4 + η / 2) := by
  obtain ⟨Cχ, hCχ, hχ_fac⟩ := RiemannZeta.exists_norm_chi_factor_le (B := 2) (by norm_num)
  let M₂ : ℝ := 1 + 1 / η
  let M₁ : ℝ := Cχ * M₂
  have hM₂ : 0 ≤ M₂ := by dsimp [M₂]; positivity
  have hM₁ : 0 ≤ M₁ := by dsimp [M₁]; positivity
  obtain ⟨C, hC, hPL⟩ := phragmen_lindelof_convexity_mul_interp
    (σ₁ := -η) (σ₂ := 1 + η) (M₁ := M₁) (M₂ := M₂) (α := 1 / 2 + η)
    (by linarith) (by linarith) hM₁ hM₂
  refine ⟨C, hC, fun {q} _ χ hχ hne he t ↦ ?_⟩
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.one_le_of_lt (NeZero.pos q)
  have hq0 : (0 : ℝ) < (q : ℝ) := by linarith
  have h₁ : ∀ y : ℝ, ‖χ.LFunction ((-η : ℂ) + (y : ℂ) * I)‖ ≤
      M₁ * ((q : ℝ) * (1 + |y|)) ^ (1 / 2 + η) := fun y ↦ by
    set w : ℂ := (-η : ℂ) + (y : ℂ) * I
    set s : ℂ := 1 - w
    have hw_eq : w = 1 - s := by simp [s]
    have hs_re : s.re = 1 + η := by simp [s, w]
    have hs_im : |s.im| = |y| := by simp [s, w]
    have hs_pos : 0 < s.re := by linarith
    have hs_gt1 : 1 < s.re := by linarith
    have hfe := LFunction_one_sub_eq_of_even hχ hne he hs_pos
    rw [← hw_eq] at hfe
    rw [hfe, norm_mul, norm_mul, norm_mul, norm_mul, DirichletCharacter.norm_rootNumber hχ,
      one_mul]
    have hq_norm : ‖(q : ℂ) ^ (s - 1 / 2)‖ = (q : ℝ) ^ (1 / 2 + η) := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hq0, sub_re, hs_re,
        show (1 / 2 : ℂ).re = 1 / 2 by norm_num]
      congr 1; ring
    have hfac_norm : ‖Complex.Gammaℂ s * Complex.cos (π * s / 2)‖ ≤
        Cχ * (1 + |y|) ^ (1 / 2 + η) := by
      have hbd := hχ_fac s (by linarith) (by linarith)
      rw [Complex.Gammaℂ_def]
      rw [hs_re, hs_im] at hbd
      simpa only [show 1 + η - 1 / 2 = 1 / 2 + η by ring] using hbd
    have hL_norm : ‖χ⁻¹.LFunction s‖ ≤ M₂ := by
      refine (norm_LFunction_le_one_add_inv χ⁻¹ hs_gt1).trans ?_
      rw [hs_re, add_sub_cancel_left]
    calc ‖(q : ℂ) ^ (s - 1 / 2)‖ * ‖Complex.Gammaℂ s‖ * ‖Complex.cos (π * s / 2)‖ *
          ‖χ⁻¹.LFunction s‖
        = (q : ℝ) ^ (1 / 2 + η) * ‖Complex.Gammaℂ s * Complex.cos (π * s / 2)‖ *
            ‖χ⁻¹.LFunction s‖ := by rw [hq_norm, norm_mul]; ring
      _ ≤ (q : ℝ) ^ (1 / 2 + η) * (Cχ * (1 + |y|) ^ (1 / 2 + η)) * M₂ := by gcongr
      _ = M₁ * ((q : ℝ) * (1 + |y|)) ^ (1 / 2 + η) := by
            rw [Real.mul_rpow hq0.le (by positivity)]; dsimp [M₁]; ring
  have h₂ : ∀ y : ℝ, ‖χ.LFunction (((1 + η : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤ M₂ := fun y ↦ by
    have hre : (((1 + η : ℝ) : ℂ) + (y : ℂ) * I).re = 1 + η := by simp
    refine (norm_LFunction_le_one_add_inv χ (by linarith)).trans ?_
    rw [hre, add_sub_cancel_left]
  have hmid := hPL hq1 (DirichletCharacter.differentiable_LFunction hne)
    (isFiniteOrder_LFunction_of_even hχ hne he)
    (fun y ↦ by simpa using h₁ y) (fun y ↦ by simpa using h₂ y)
    ((1 / 2 : ℂ) + (t : ℂ) * I) ⟨by norm_num; linarith, by norm_num; linarith⟩
  have hre_mid : ((1 / 2 : ℂ) + (t : ℂ) * I).re = 1 / 2 := by simp
  have him_mid : ((1 / 2 : ℂ) + (t : ℂ) * I).im = t := by simp
  have hexp_eq : (1 / 2 + η) * (1 + η - 1 / 2) / (1 + η - -η) = 1 / 4 + η / 2 := by
    have hden : 1 + 2 * η ≠ 0 := by linarith
    have hnum : (1 / 2 + η) * (1 + η - 1 / 2) = (1 / 4 + η / 2) * (1 + η - -η) := by ring
    rw [hnum, mul_div_cancel_right₀ _ (by linarith)]
  rw [hre_mid, him_mid, hexp_eq, Real.mul_rpow hq0.le (by positivity)] at hmid
  simpa only [mul_assoc] using hmid

/-- **Convexity bound for real quadratic Dirichlet $L$-functions**: `1 / 4` is an admissible
critical-line conductor exponent (`IsQuadraticCriticalLineExponent (1 / 4)`). -/
theorem isQuadraticCriticalLineExponent_one_fourth :
    IsQuadraticCriticalLineExponent (1 / 4) := by
  refine ⟨by norm_num, 1, zero_le_one, fun ε hε ↦ ?_⟩
  let η : ℝ := min ε 1
  have hη0 : 0 < η := lt_min hε zero_lt_one
  have hη1 : η ≤ 1 := min_le_right ε 1
  have hηε : η ≤ ε := min_le_left ε 1
  obtain ⟨C, hC, hbd⟩ := exists_norm_LFunction_half_add_mul_I_le_of_even hη0 hη1
  refine ⟨C, hC, fun D hDgt hD t ↦ ?_⟩
  have : NeZero D.natAbs := ⟨by omega⟩
  have hDnat : (D.natAbs : ℝ) = (D : ℝ) := by
    rw [← Int.cast_natCast (R := ℝ) D.natAbs, Int.natAbs_of_nonneg (by omega)]
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ D)
  have ht1 : (1 : ℝ) ≤ 1 + |t| := le_add_of_nonneg_right (abs_nonneg t)
  have hmain := hbd ((fundamentalDiscriminantChar D hD).ringHomComp (Int.castRingHom ℂ))
    (isPrimitive_fundamentalDiscriminantChar_complex hD)
    (fundamentalDiscriminantChar_complex_ne_one hDgt hD)
    (even_fundamentalDiscriminantChar_complex hDgt hD) t
  rw [hDnat] at hmain
  refine hmain.trans ?_
  have hD_pow : (D : ℝ) ^ (1 / 4 + η / 2) ≤ (D : ℝ) ^ (1 / 4 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hD1 (by linarith)
  have ht_pow : (1 + |t|) ^ (1 / 4 + η / 2) ≤ (1 + |t|) ^ (1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
  gcongr

end DirichletCharacter
