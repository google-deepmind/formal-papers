module

public import Mathlib.NumberTheory.ModularForms.Basic
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.NumberTheory.ModularForms.QExpansion
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.Weighted
public import TauCeti.NumberTheory.ModularForms.SiegelFunction.Basic
public import PaperLib.NumberTheory.BernoulliPolynomial.PeriodicBernoulli

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.ZetaValues
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import TauCeti.NumberTheory.ModularForms.SiegelFunction.Transform

/-!
# Weight-Two Torsion Eisenstein Series, Holomorphic Antiderivatives, and Period Cocycles

Weight-two torsion Eisenstein series $G_2^{\alpha,\beta}$ on $\mathbb{H}$, their normalized form
$E_2^{\alpha,\beta} = (2\pi^2)^{-1} G_2^{\alpha,\beta}$, their explicit holomorphic antiderivatives
$\widetilde{F}_{\alpha,\beta}$ via `TauCeti.ModularForm.siegelFunction`, the exact
$\mathrm{SL}(2, \mathbb{Z})$ period 1-cocycle, and straight-line period integrals on $\mathbb{H}$.

## Main declarations

- `TorsionEisenstein.sl2Action`, `TorsionEisenstein.torsionWeight`,
  `TorsionEisenstein.sum_torsionWeight_eq_zero`, `TorsionEisenstein.torsionG2MF`,
  `TorsionEisenstein.normalizedTorsionG2`, `TorsionEisenstein.torsionG2_slash_apply`,
  `TorsionEisenstein.normalizedTorsionG2_slash_apply`,
  `TorsionEisenstein.valueAtInfty_torsionG2`,
  `TorsionEisenstein.valueAtInfty_normalizedTorsionG2`.
- `TorsionEisenstein.torsionG2Antideriv`, `TorsionEisenstein.hasDerivAt_torsionG2Antideriv`,
  `TorsionEisenstein.cexp_pi_I_torsionG2Antideriv`, `TorsionEisenstein.torsionG2Antideriv_T`,
  `TorsionEisenstein.torsionG2Antideriv_S`.
- `TorsionEisenstein.torsionPeriodCocycle`, `TorsionEisenstein.torsionPeriodCocycle_eq_of_mem`,
  `TorsionEisenstein.torsionPeriodCocycle_mul`, `TorsionEisenstein.torsionPeriodCocycle_T`,
  `TorsionEisenstein.torsionPeriodCocycle_S`, `TorsionEisenstein.upperHalfSegment`,
  `TorsionEisenstein.torsionPeriodIntegral`, `TorsionEisenstein.torsionPeriodIntegral_eq_sub`,
  `TorsionEisenstein.torsionPeriodIntegral_eq_cocycle`,
  `TorsionEisenstein.unnormalizedTorsionPeriodIntegral`,
  `TorsionEisenstein.unnormalizedTorsionPeriodIntegral_eq_two_pi_sq_mul`.

## References

* Peter Xu, *Classical periods of Eisenstein series and Bernoulli polynomials in the equivariant
  cohomology of a torus*, arXiv:2408.00962 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Matrix CongruenceSubgroup ModularForm Filter Set
open UpperHalfPlane hiding I
open scoped Real MatrixGroups Topology

namespace TorsionEisenstein

/-! ### Left `SL(2, ℤ)` action on `(ZMod N)²` -/

/-- Standard left action of $\mathrm{SL}(2, \mathbb{Z})$ on $\mathrm{Fin}\,2 \to \mathrm{ZMod}\,N$
via reduction modulo $N$ and matrix-vector multiplication. -/
def sl2Action {N : ℕ} (γ : SL(2, ℤ)) (x : Fin 2 → ZMod N) : Fin 2 → ZMod N :=
  ((γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom (ZMod N))).mulVec x

/-- Definitional unfolding of `TorsionEisenstein.sl2Action`. -/
theorem sl2Action_def {N : ℕ} (γ : SL(2, ℤ)) (x : Fin 2 → ZMod N) :
    sl2Action γ x =
      ((γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom (ZMod N))).mulVec x := by rfl

@[simp] theorem sl2Action_one {N : ℕ} (x : Fin 2 → ZMod N) : sl2Action 1 x = x := by
  ext i; fin_cases i <;> simp [sl2Action, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

@[simp] theorem sl2Action_mul {N : ℕ} (γ₁ γ₂ : SL(2, ℤ)) (x : Fin 2 → ZMod N) :
    sl2Action (γ₁ * γ₂) x = sl2Action γ₁ (sl2Action γ₂ x) := by
  ext i; fin_cases i <;>
    simp [sl2Action, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply] <;> ring

@[simp] theorem sl2Action_inv_mul {N : ℕ} (γ : SL(2, ℤ)) (x : Fin 2 → ZMod N) :
    sl2Action γ⁻¹ (sl2Action γ x) = x := by rw [← sl2Action_mul, inv_mul_cancel, sl2Action_one]

@[simp] theorem sl2Action_mul_inv {N : ℕ} (γ : SL(2, ℤ)) (x : Fin 2 → ZMod N) :
    sl2Action γ (sl2Action γ⁻¹ x) = x := by rw [← sl2Action_mul, mul_inv_cancel, sl2Action_one]

/-- The `SL(2, ℤ)` action preserves nonzeroness of torsion points. -/
theorem sl2Action_ne_zero {N : ℕ} (γ : SL(2, ℤ)) {x : Fin 2 → ZMod N} (hx : x ≠ 0) :
    sl2Action γ x ≠ 0 := by
  intro h; apply hx; have h1 := congrArg (sl2Action γ⁻¹) h
  rw [sl2Action_inv_mul] at h1; simpa [sl2Action, Matrix.mulVec_zero] using h1

/-- Explicit formula for `sl2Action ModularGroup.T⁻¹`. -/
theorem sl2Action_T_inv {N : ℕ} (x : Fin 2 → ZMod N) :
    sl2Action ModularGroup.T⁻¹ x = ![x 0 - x 1, x 1] := by
  have h : sl2Action ModularGroup.T ![x 0 - x 1, x 1] = x := by
    ext i; fin_cases i <;>
      simp [sl2Action, ModularGroup.T, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have := congrArg (sl2Action ModularGroup.T⁻¹) h; simpa using this.symm

/-- Explicit formula for `sl2Action ModularGroup.S⁻¹`. -/
theorem sl2Action_S_inv {N : ℕ} (x : Fin 2 → ZMod N) :
    sl2Action ModularGroup.S⁻¹ x = ![x 1, -x 0] := by
  have h : sl2Action ModularGroup.S ![x 1, -x 0] = x := by
    ext i; fin_cases i <;>
      simp [sl2Action, ModularGroup.S, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have := congrArg (sl2Action ModularGroup.S⁻¹) h; simpa using this.symm

/-! ### Private arithmetic and analytic helpers -/

private abbrev eN (N : ℕ) (a : ℂ) : ℂ := Complex.exp (2 * π * I * a / (N : ℂ))

private abbrev frac {N : ℕ} (a : ZMod N) : ℝ := (a.val : ℝ) / (N : ℝ)

private lemma tsum_int_split {f : ℤ → ℂ} (hf : Summable f) :
    ∑' n : ℤ, f n = f 0 + (∑' k : ℕ, f ((k : ℤ) + 1)) + ∑' k : ℕ, f (-((k : ℤ) + 1)) := by
  have hpi : Function.Injective (fun k : ℕ ↦ (k : ℤ) + 1) := fun a b h ↦ by dsimp at h; omega
  have hni : Function.Injective (fun k : ℕ ↦ -((k : ℤ) + 1)) := fun a b h ↦ by dsimp at h; omega
  have hp : HasSum (fun n : ℤ ↦ if 0 < n then f n else 0) (∑' k : ℕ, f ((k : ℤ) + 1)) :=
    (hpi.hasSum_iff fun n hn ↦ by
      split_ifs with hlt <;> [exact absurd ⟨(n - 1).toNat, by dsimp; omega⟩ hn; rfl]).mp
      ((hf.comp_injective hpi).hasSum.congr_fun fun k ↦ by
        simp only [Function.comp_apply, show (0 : ℤ) < (k : ℤ) + 1 by omega, ↓reduceIte])
  have hn : HasSum (fun n : ℤ ↦ if n < 0 then f n else 0) (∑' k : ℕ, f (-((k : ℤ) + 1))) :=
    (hni.hasSum_iff fun n h ↦ by
      split_ifs with hlt <;> [exact absurd ⟨(-n - 1).toNat, by dsimp; omega⟩ h; rfl]).mp
      ((hf.comp_injective hni).hasSum.congr_fun fun k ↦ by
        simp only [Function.comp_apply, show -((k : ℤ) + 1) < 0 by omega, ↓reduceIte])
  refine ((((hasSum_ite_eq 0 (f 0)).add hp).add hn).congr_fun fun n ↦ ?_).tsum_eq
  rcases lt_trichotomy n 0 with h | rfl | h
  · simp [h.ne, h, not_lt.mpr h.le]
  · simp
  · simp [h.ne', h, not_lt.mpr h.le]

private lemma frac_lt_one {N : ℕ} [NeZero N] (a : ZMod N) : frac a < 1 := by
  rw [frac, div_lt_one (Nat.cast_pos.mpr (NeZero.pos N))]; exact_mod_cast ZMod.val_lt a

private lemma frac_pos {N : ℕ} [NeZero N] {a : ZMod N} (ha : a ≠ 0) : 0 < frac a :=
  div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h ↦ ha ((ZMod.val_eq_zero _).mp h)))
    (Nat.cast_pos.mpr (NeZero.pos N))

private lemma eN_eq_of_modEq {N : ℕ} [NeZero N] {a b : ℤ} (h : (a : ZMod N) = (b : ZMod N)) :
    eN N (a : ℂ) = eN N (b : ℂ) := by
  rcases (ZMod.intCast_eq_intCast_iff_dvd_sub a b N).mp h with ⟨k, hk⟩
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hsub : (b : ℂ) = (a : ℂ) + (N : ℂ) * (k : ℂ) := by
    have h1 : (b : ℂ) - (a : ℂ) = (N : ℂ) * (k : ℂ) := by exact_mod_cast hk
    linear_combination h1
  rw [eN, eN, show 2 * π * I * (b : ℂ) / (N : ℂ) =
      2 * π * I * (a : ℂ) / (N : ℂ) + (k : ℂ) * (2 * π * I) by rw [hsub]; field_simp [hN],
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma eN_val_eq {N : ℕ} [NeZero N] (a : ℤ) :
    eN N ((a : ZMod N).val : ℂ) = eN N (a : ℂ) := by
  simpa using eN_eq_of_modEq (N := N)
    (show ((((a : ZMod N).val : ℕ) : ℤ) : ZMod N) = (a : ZMod N) by simp)

private lemma eN_ne_one {N : ℕ} [NeZero N] {a : ZMod N} (ha : a ≠ 0) : eN N (a.val : ℂ) ≠ 1 := by
  intro h1; rcases Complex.exp_eq_one_iff.mp h1 with ⟨k, hk⟩
  have hpi : (2 * (Real.pi : ℂ) * I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have hkR : frac a = (k : ℝ) := Complex.ofReal_injective (by
    push_cast; apply mul_left_cancel₀ hpi
    calc (2 * π * I : ℂ) * ((a.val : ℂ) / (N : ℂ)) = 2 * π * I * (a.val : ℂ) / (N : ℂ) := by ring
      _ = (k : ℂ) * (2 * π * I) := hk
      _ = (2 * π * I) * (k : ℂ) := by ring)
  have : (0 : ℤ) < k := by exact_mod_cast (hkR ▸ frac_pos ha)
  have : k < 1 := by exact_mod_cast (hkR ▸ frac_lt_one a)
  omega

private lemma eN_add {N : ℕ} [NeZero N] (a b : ZMod N) :
    eN N ((a + b).val : ℂ) = eN N (a.val : ℂ) * eN N (b.val : ℂ) := by
  rw [eN, eN, ← Complex.exp_add]
  have heq := eN_eq_of_modEq (N := N)
    (show ((((a + b).val : ℕ) : ℤ) : ZMod N) = ((((a.val + b.val : ℕ) : ℤ)) : ZMod N) by simp)
  rw [show 2 * π * I * (a.val : ℂ) / (N : ℂ) + 2 * π * I * (b.val : ℂ) / (N : ℂ) =
    2 * π * I * ((((a.val + b.val : ℕ) : ℤ) : ℂ)) / (N : ℂ) by push_cast; ring]
  simpa [eN] using heq

private lemma zpow_neg_two_eq (z : ℂ) : z ^ (-2 : ℤ) = (z ^ 2)⁻¹ := by
  rw [_root_.zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]

/-! ### Weight-two torsion Eisenstein series -/

/-- Additive character weight attached to $x \in (\mathrm{ZMod}\,N)^2$:
$m \mapsto \exp(2\pi i (m_0 x_0 + m_1 x_1) / N)$. -/
def torsionWeight (N : ℕ) (x : Fin 2 → ZMod N) : (Fin 2 → ZMod N) → ℂ :=
  fun m ↦ Complex.exp
    (2 * π * I * (((m 0).val * (x 0).val + (m 1).val * (x 1).val : ℕ) : ℂ) / (N : ℂ))

/-- Definitional unfolding of `TorsionEisenstein.torsionWeight`. -/
theorem torsionWeight_def (N : ℕ) (x m : Fin 2 → ZMod N) :
    torsionWeight N x m = Complex.exp
      (2 * π * I * (((m 0).val * (x 0).val + (m 1).val * (x 1).val : ℕ) : ℂ) / (N : ℂ)) := by rfl

private lemma torsionWeight_eq_dot {N : ℕ} [NeZero N] (x m : Fin 2 → ZMod N) :
    torsionWeight N x m = eN N ((m ⬝ᵥ x).val : ℂ) := by
  rw [torsionWeight_def]
  simpa [eN] using eN_eq_of_modEq (N := N)
    (show ((((m 0).val * (x 0).val + (m 1).val * (x 1).val : ℕ) : ℤ) : ZMod N) =
      ((((m ⬝ᵥ x).val : ℕ) : ℤ) : ZMod N) by simp [dotProduct, Fin.sum_univ_two])

/-- For every nonzero $x \in (\mathrm{ZMod}\,N)^2$, `torsionWeight N x` has zero total mass. -/
theorem sum_torsionWeight_eq_zero {N : ℕ} [NeZero N] {x : Fin 2 → ZMod N} (hx : x ≠ 0) :
    ∑ m, torsionWeight N x m = 0 := by
  have hex : ∃ m₀ : Fin 2 → ZMod N, torsionWeight N x m₀ ≠ 1 := by
    by_cases h0 : x 0 ≠ 0
    · refine ⟨![1, 0], ?_⟩
      rw [torsionWeight_eq_dot, show (![1, 0] : Fin 2 → ZMod N) ⬝ᵥ x = x 0 by
        simp [dotProduct, Fin.sum_univ_two]]; exact eN_ne_one h0
    · push Not at h0; refine ⟨![0, 1], ?_⟩
      rw [torsionWeight_eq_dot, show (![0, 1] : Fin 2 → ZMod N) ⬝ᵥ x = x 1 by
        simp [dotProduct, Fin.sum_univ_two]]
      exact eN_ne_one fun h1 ↦ hx (by ext i; fin_cases i <;> assumption)
  rcases hex with ⟨m₀, hm₀⟩
  have hshift : torsionWeight N x m₀ * ∑ m, torsionWeight N x m = ∑ m, torsionWeight N x m := by
    rw [Finset.mul_sum]
    refine (Finset.sum_congr rfl fun m _ ↦ ?_).trans
      (Equiv.sum_comp (Equiv.addLeft m₀) (torsionWeight N x))
    rw [torsionWeight_eq_dot, torsionWeight_eq_dot, torsionWeight_eq_dot, Equiv.coe_addLeft,
      add_dotProduct, eN_add]
  exact (mul_eq_zero.mp (by linear_combination hshift :
    (torsionWeight N x m₀ - 1) * ∑ m, torsionWeight N x m = 0)).resolve_left (sub_ne_zero.mpr hm₀)

/-- Weight-two torsion Eisenstein series $G_2^x$ as a modular form of weight $2$ and level
$\Gamma(N)$. -/
def torsionG2MF (N : ℕ) [NeZero N] (x : Fin 2 → ZMod N) :
    ModularForm (CongruenceSubgroup.Gamma N) 2 :=
  TauCeti.EisensteinSeries.weightedG2MF (torsionWeight N x)

/-- Definitional unfolding of `TorsionEisenstein.torsionG2MF`. -/
theorem torsionG2MF_def (N : ℕ) [NeZero N] (x : Fin 2 → ZMod N) :
    torsionG2MF N x = TauCeti.EisensteinSeries.weightedG2MF (torsionWeight N x) := by rfl

@[simp] theorem coe_torsionG2MF (N : ℕ) [NeZero N] (x : Fin 2 → ZMod N) :
    (torsionG2MF N x : ℍ → ℂ) = TauCeti.EisensteinSeries.weightedG2 (torsionWeight N x) :=
  TauCeti.EisensteinSeries.coe_weightedG2MF (torsionWeight N x)

/-- Normalized weight-two torsion Eisenstein series $E_2^x = (2\pi^2)^{-1} G_2^x$ as a modular
form of weight $2$ and level $\Gamma(N)$. -/
def normalizedTorsionG2 (N : ℕ) [NeZero N] (x : Fin 2 → ZMod N) :
    ModularForm (CongruenceSubgroup.Gamma N) 2 :=
  ((2 * (Real.pi : ℂ) ^ 2)⁻¹) • torsionG2MF N x

/-- Definitional unfolding of `TorsionEisenstein.normalizedTorsionG2`. -/
theorem normalizedTorsionG2_def (N : ℕ) [NeZero N] (x : Fin 2 → ZMod N) :
    normalizedTorsionG2 N x = ((2 * (Real.pi : ℂ) ^ 2)⁻¹) • torsionG2MF N x := by rfl

@[simp] theorem normalizedTorsionG2_apply (N : ℕ) [NeZero N] (x : Fin 2 → ZMod N) (τ : ℍ) :
    normalizedTorsionG2 N x τ = (2 * (Real.pi : ℂ) ^ 2)⁻¹ * torsionG2MF N x τ := by rfl

/-- Weight-$2$ slash action of $\mathrm{SL}(2, \mathbb{Z})$ on `torsionG2MF`. -/
theorem torsionG2_slash_apply {N : ℕ} [NeZero N] (x : Fin 2 → ZMod N) (γ : SL(2, ℤ)) :
    (torsionG2MF N x : ℍ → ℂ) ∣[(2 : ℤ)] γ = (torsionG2MF N (sl2Action γ⁻¹ x) : ℍ → ℂ) := by
  rw [coe_torsionG2MF, coe_torsionG2MF, TauCeti.EisensteinSeries.weightedG2_slash_apply]
  congr 1; ext a; rw [torsionWeight_eq_dot, torsionWeight_eq_dot]; congr 3
  simp only [sl2Action, Matrix.vecMul, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply]; ring

/-- Weight-$2$ slash action of $\mathrm{SL}(2, \mathbb{Z})$ on `normalizedTorsionG2`. -/
theorem normalizedTorsionG2_slash_apply {N : ℕ} [NeZero N] (x : Fin 2 → ZMod N) (γ : SL(2, ℤ)) :
    (normalizedTorsionG2 N x : ℍ → ℂ) ∣[(2 : ℤ)] γ =
      (normalizedTorsionG2 N (sl2Action γ⁻¹ x) : ℍ → ℂ) := by
  ext τ; have h := congrFun (torsionG2_slash_apply x γ) τ
  simp only [SL_slash_apply, normalizedTorsionG2_apply, coe_torsionG2MF] at h ⊢; rw [← h]; ring

private lemma tsum_exp_int_mul_zpow_neg_two (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∑' n : ℤ, Complex.exp (2 * π * I * (n : ℂ) * (t : ℂ)) * (n : ℂ) ^ (-2 : ℤ) =
      2 * (Real.pi : ℂ) ^ 2 * (bernoulliFun 2 t : ℂ) := by
  have hcos_c := Complex.hasSum_ofReal.mpr (by
    convert hasSum_one_div_nat_pow_mul_cos (k := 1) one_ne_zero ht using 1
    simp only [Nat.reduceMul, Nat.factorial_two, Nat.cast_ofNat, bernoulliFun]; ring :
      HasSum (fun n : ℕ ↦ (1 / (n : ℝ) ^ 2) * Real.cos (2 * π * (n : ℝ) * t))
        (π ^ 2 * bernoulliFun 2 t))
  have hsum_int : Summable (fun n : ℤ ↦
      Complex.exp (2 * π * I * (n : ℂ) * (t : ℂ)) * (n : ℂ) ^ (-2 : ℤ)) := by
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨(Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).of_norm_bounded fun n ↦ ?_,
      (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).of_norm_bounded fun n ↦ ?_⟩
    · rw [norm_mul, show 2 * π * I * ((n : ℤ) : ℂ) * (t : ℂ) = ((2 * π * (n : ℝ) * t : ℝ) : ℂ) * I
        by push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul, zpow_neg_two_eq]; simp
    · rw [norm_mul, show 2 * π * I * ((-(n : ℤ) : ℤ) : ℂ) * (t : ℂ) =
        ((-(2 * π * (n : ℝ) * t) : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul, zpow_neg_two_eq]; simp
  have hpos1 : Summable (fun k : ℕ ↦
      Complex.exp (2 * π * I * (((k : ℤ) + 1 : ℤ) : ℂ) * (t : ℂ)) *
        (((k : ℤ) + 1 : ℤ) : ℂ) ^ (-2 : ℤ)) := hsum_int.comp_injective fun a b h ↦ by omega
  have hneg1 : Summable (fun k : ℕ ↦
      Complex.exp (2 * π * I * ((-((k : ℤ) + 1) : ℤ) : ℂ) * (t : ℂ)) *
        ((-((k : ℤ) + 1) : ℤ) : ℂ) ^ (-2 : ℤ)) := hsum_int.comp_injective fun a b h ↦ by omega
  rw [tsum_int_split hsum_int, add_assoc, ← hpos1.tsum_add hneg1]
  have hpair : ∀ k : ℕ, Complex.exp (2 * π * I * (((k : ℤ) + 1 : ℤ) : ℂ) * (t : ℂ)) *
        (((k : ℤ) + 1 : ℤ) : ℂ) ^ (-2 : ℤ) +
      Complex.exp (2 * π * I * ((-((k : ℤ) + 1) : ℤ) : ℂ) * (t : ℂ)) *
        ((-((k : ℤ) + 1) : ℤ) : ℂ) ^ (-2 : ℤ) =
      2 * ((1 / ((k + 1 : ℕ) : ℝ) ^ 2 *
        Real.cos (2 * π * ((k + 1 : ℕ) : ℝ) * t) : ℝ) : ℂ) := fun k ↦ by
    have hcos_e : (Real.cos (2 * π * ((k + 1 : ℕ) : ℝ) * t) : ℂ) =
        (Complex.exp (2 * π * I * ((k + 1 : ℕ) : ℂ) * (t : ℂ)) +
          Complex.exp (-(2 * π * I * ((k + 1 : ℕ) : ℂ) * (t : ℂ)))) / 2 := by
      rw [Complex.ofReal_cos, Complex.cos,
        show ((2 * π * ((k + 1 : ℕ) : ℝ) * t : ℝ) : ℂ) * I =
          2 * π * I * ((k + 1 : ℕ) : ℂ) * (t : ℂ) by push_cast; ring,
        show -((2 * π * ((k + 1 : ℕ) : ℝ) * t : ℝ) : ℂ) * I =
          -(2 * π * I * ((k + 1 : ℕ) : ℂ) * (t : ℂ)) by push_cast; ring]
    rw [zpow_neg_two_eq, zpow_neg_two_eq,
      show 2 * π * I * (((k : ℤ) + 1 : ℤ) : ℂ) * (t : ℂ) =
        2 * π * I * ((k + 1 : ℕ) : ℂ) * (t : ℂ) by push_cast; ring,
      show 2 * π * I * ((-((k : ℤ) + 1) : ℤ) : ℂ) * (t : ℂ) =
        -(2 * π * I * ((k + 1 : ℕ) : ℂ) * (t : ℂ)) by push_cast; ring,
      show (((-((k : ℤ) + 1) : ℤ) : ℂ) ^ 2) = (((k + 1 : ℕ) : ℂ) ^ 2) by push_cast; ring,
      show ((((k : ℤ) + 1 : ℤ) : ℂ) ^ 2) = (((k + 1 : ℕ) : ℂ) ^ 2) by push_cast; ring,
      Complex.ofReal_mul, hcos_e]; push_cast; ring
  have hshift := hcos_c.tsum_eq
  rw [hcos_c.summable.tsum_eq_zero_add] at hshift
  simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero,
    zero_mul, Complex.ofReal_zero, zero_add] at hshift
  rw [tsum_congr hpair, tsum_mul_left, hshift]
  simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero,
    _root_.zero_zpow (-2 : ℤ) (by decide), zero_add, Complex.ofReal_mul, Complex.ofReal_pow]; ring

/-- Value at $i\infty$ of `torsionG2MF N x` for $x \neq 0$:
$2\pi^2 \widetilde{B}_2((x\,1).\mathrm{val} / N)$. -/
theorem valueAtInfty_torsionG2 {N : ℕ} [NeZero N] {x : Fin 2 → ZMod N} (hx : x ≠ 0) :
    UpperHalfPlane.valueAtInfty (torsionG2MF N x : ℍ → ℂ) =
      2 * (Real.pi : ℂ) ^ 2 * Real.periodicBernoulli 2 (((x 1).val : ℝ) / (N : ℝ)) := by
  rw [coe_torsionG2MF, TauCeti.EisensteinSeries.valueAtInfty_weightedG2,
    sum_torsionWeight_eq_zero hx]
  simp only [mul_zero, zero_mul, sub_zero]
  have hβ0 : (0 : ℝ) ≤ frac (x 1) := by positivity
  have hβ1 : frac (x 1) < 1 := frac_lt_one (x 1)
  rw [Real.periodicBernoulli_eq_bernoulliFun_fract (by simp), Int.fract_eq_self.mpr ⟨hβ0, hβ1⟩,
    ← tsum_exp_int_mul_zpow_neg_two _ ⟨hβ0, hβ1.le⟩]
  refine tsum_congr fun n ↦ congrArg (· * _) ?_
  rw [torsionWeight_eq_dot, show (((↑) ∘ ![0, n] : Fin 2 → ZMod N) ⬝ᵥ x) =
    ((n * ((x 1).val : ℤ) : ℤ) : ZMod N) by simp [dotProduct, Fin.sum_univ_two], eN_val_eq, eN]
  congr 1; push_cast; ring

/-- Value at $i\infty$ of `normalizedTorsionG2 N x` for $x \neq 0$:
$\widetilde{B}_2((x\,1).\mathrm{val} / N)$. -/
theorem valueAtInfty_normalizedTorsionG2 {N : ℕ} [NeZero N] {x : Fin 2 → ZMod N} (hx : x ≠ 0) :
    UpperHalfPlane.valueAtInfty (normalizedTorsionG2 N x : ℍ → ℂ) =
      Real.periodicBernoulli 2 (((x 1).val : ℝ) / (N : ℝ)) := by
  have hpi : (2 * (Real.pi : ℂ) ^ 2 : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  have hval := valueAtInfty_torsionG2 hx
  rw [coe_torsionG2MF, TauCeti.EisensteinSeries.valueAtInfty_weightedG2] at hval
  have hlim : Tendsto (normalizedTorsionG2 N x : ℍ → ℂ) atImInfty
      (𝓝 ((2 * (Real.pi : ℂ) ^ 2)⁻¹ *
        (2 * (Real.pi : ℂ) ^ 2 * Real.periodicBernoulli 2 (frac (x 1))))) := by
    rw [show (normalizedTorsionG2 N x : ℍ → ℂ) = fun τ ↦ (2 * (Real.pi : ℂ) ^ 2)⁻¹ *
      TauCeti.EisensteinSeries.weightedG2 (torsionWeight N x) τ by
      ext τ; simp [normalizedTorsionG2_apply], ← hval]
    exact (TauCeti.EisensteinSeries.tendsto_weightedG2_atImInfty (torsionWeight N x)).const_mul _
  rw [UpperHalfPlane.valueAtInfty, hlim.limUnder_eq]; field_simp [hpi]

/-! ### Explicit holomorphic antiderivative via Siegel functions -/

/-- Explicit holomorphic antiderivative $\widetilde{F}_x(\tau)$ of `normalizedTorsionG2 N x` on
the upper half-plane $\mathbb{H}$. -/
def torsionG2Antideriv (N : ℕ) (x : Fin 2 → ZMod N) (τ : ℍ) : ℂ :=
  (Real.periodicBernoulli 2 (((x 1).val : ℝ) / (N : ℝ)) : ℂ) * (τ : ℂ) +
    (if x 1 = 0 ∧ x ≠ 0 then
      ((Real.pi : ℂ) * I)⁻¹ * Complex.log (2 * Real.sin (π * (((x 0).val : ℝ) / (N : ℝ))))
    else 0) +
    ((Real.pi : ℂ) * I)⁻¹ *
      ((∑' k : ℕ, if 0 < (k : ℝ) + ((x 1).val : ℝ) / (N : ℝ) then
        Complex.log (1 - Complex.exp (2 * π * I *
          ((((k : ℝ) + ((x 1).val : ℝ) / (N : ℝ) : ℝ) : ℂ) * (τ : ℂ) -
            ((((x 0).val : ℝ) / (N : ℝ) : ℝ) : ℂ)))) else 0) +
      ∑' k : ℕ, Complex.log (1 - Complex.exp (2 * π * I *
        ((((k : ℝ) + 1 - ((x 1).val : ℝ) / (N : ℝ) : ℝ) : ℂ) * (τ : ℂ) +
          ((((x 0).val : ℝ) / (N : ℝ) : ℝ) : ℂ)))))

/-- Definitional unfolding of `TorsionEisenstein.torsionG2Antideriv`. -/
theorem torsionG2Antideriv_def (N : ℕ) (x : Fin 2 → ZMod N) (τ : ℍ) :
    torsionG2Antideriv N x τ =
      (Real.periodicBernoulli 2 (((x 1).val : ℝ) / (N : ℝ)) : ℂ) * (τ : ℂ) +
        (if x 1 = 0 ∧ x ≠ 0 then
          ((Real.pi : ℂ) * I)⁻¹ * Complex.log (2 * Real.sin (π * (((x 0).val : ℝ) / (N : ℝ))))
        else 0) +
        ((Real.pi : ℂ) * I)⁻¹ *
          ((∑' k : ℕ, if 0 < (k : ℝ) + ((x 1).val : ℝ) / (N : ℝ) then
            Complex.log (1 - Complex.exp (2 * π * I *
              ((((k : ℝ) + ((x 1).val : ℝ) / (N : ℝ) : ℝ) : ℂ) * (τ : ℂ) -
                ((((x 0).val : ℝ) / (N : ℝ) : ℝ) : ℂ)))) else 0) +
          ∑' k : ℕ, Complex.log (1 - Complex.exp (2 * π * I *
            ((((k : ℝ) + 1 - ((x 1).val : ℝ) / (N : ℝ) : ℝ) : ℂ) * (τ : ℂ) +
              ((((x 0).val : ℝ) / (N : ℝ) : ℝ) : ℂ))))) := by rfl

section AntiderivHelpers

private def expTerm (a₀ θ : ℝ) (k : ℕ) (z : ℂ) : ℂ :=
  Complex.exp (2 * π * I * ((((k : ℝ) + a₀ : ℝ) : ℂ) * z + (θ : ℂ)))

private def logTerm (a₀ θ : ℝ) (k : ℕ) (z : ℂ) : ℂ := Complex.log (1 - expTerm a₀ θ k z)

private lemma norm_expTerm (a₀ θ : ℝ) (k : ℕ) (z : ℂ) :
    ‖expTerm a₀ θ k z‖ = Real.exp (-(2 * π * ((k : ℝ) + a₀) * z.im)) := by
  rw [expTerm, Complex.norm_exp]; congr 1
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]; ring

private lemma norm_expTerm_mul (a₀ θ : ℝ) (k : ℕ) (z : ℂ) :
    ‖expTerm a₀ θ k z‖ = Real.exp (-(2 * π * a₀ * z.im)) * Real.exp (-(2 * π * z.im)) ^ k := by
  rw [norm_expTerm, ← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; ring

private lemma norm_expTerm_lt_one {a₀ : ℝ} (ha₀ : 0 < a₀) (θ : ℝ) (k : ℕ) {z : ℂ}
    (hz : 0 < z.im) : ‖expTerm a₀ θ k z‖ < 1 := by
  rw [norm_expTerm, Real.exp_lt_one_iff]
  exact neg_lt_zero.mpr (by have := Real.pi_pos; positivity)

private lemma one_sub_expTerm_re_pos {a₀ : ℝ} (ha₀ : 0 < a₀) (θ : ℝ) (k : ℕ) {z : ℂ}
    (hz : 0 < z.im) : 0 < (1 - expTerm a₀ θ k z).re := by
  have := norm_expTerm_lt_one ha₀ θ k hz; have := Complex.re_le_norm (expTerm a₀ θ k z)
  simp only [Complex.sub_re, Complex.one_re]; linarith

private lemma summable_lin_geom (a₀ : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun k : ℕ ↦ ((k : ℝ) + a₀) * r ^ k := by
  have h1 : Summable fun k : ℕ ↦ (k : ℝ) * r ^ k := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1
      (show ‖r‖ < 1 by rwa [Real.norm_of_nonneg hr0])
  convert h1.add ((summable_geometric_of_lt_one hr0 hr1).mul_left a₀) using 1; ext k; ring

private lemma exp_neg_lt_one {x : ℝ} (hx : 0 < x) : Real.exp (-x) < 1 :=
  Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)

private lemma summable_logTerm {a₀ : ℝ} (ha₀ : 0 < a₀) (θ : ℝ) {z : ℂ} (hz : 0 < z.im) :
    Summable (fun k : ℕ ↦ logTerm a₀ θ k z) := by
  set r₀ := Real.exp (-(2 * π * a₀ * z.im)); set r := Real.exp (-(2 * π * z.im))
  have hr₀_pos : 0 < r₀ := Real.exp_pos _; have hr_pos : 0 < r := Real.exp_pos _
  have hr₀_lt : r₀ < 1 := exp_neg_lt_one (by have := Real.pi_pos; positivity)
  have hr_lt : r < 1 := exp_neg_lt_one (by have := Real.pi_pos; positivity)
  refine ((summable_geometric_of_lt_one hr_pos.le hr_lt).mul_left
    (((1 - r₀)⁻¹ / 2 + 1) * r₀)).of_norm_bounded fun k ↦ ?_
  have hnorm := norm_expTerm_mul a₀ θ k z
  have hw_le : ‖expTerm a₀ θ k z‖ ≤ r₀ :=
    hnorm ▸ mul_le_of_le_one_right hr₀_pos.le (pow_le_one₀ hr_pos.le hr_lt.le)
  have hlog := Complex.norm_log_one_add_le (z := -expTerm a₀ θ k z) (by rw [norm_neg]; linarith)
  rw [show 1 + -expTerm a₀ θ k z = 1 - expTerm a₀ θ k z by ring, norm_neg] at hlog
  have h1 : ‖expTerm a₀ θ k z‖ ^ 2 * (1 - ‖expTerm a₀ θ k z‖)⁻¹ ≤ ‖expTerm a₀ θ k z‖ * (1 - r₀)⁻¹ :=
    mul_le_mul (by nlinarith [norm_nonneg (expTerm a₀ θ k z)])
      (inv_anti₀ (by linarith) (by linarith)) (inv_nonneg.mpr (by linarith)) (norm_nonneg _)
  unfold logTerm; rw [hnorm] at hlog h1; linarith

private lemma tsum_logTerm_succ {a₀ : ℝ} (ha₀ : 0 < a₀) (θ : ℝ) (τ : ℍ) :
    ∑' k : ℕ, logTerm a₀ θ k τ = logTerm a₀ θ 0 τ + ∑' k : ℕ, logTerm (a₀ + 1) θ k τ := by
  rw [(summable_logTerm ha₀ θ τ.im_pos).tsum_eq_zero_add]
  exact congrArg _ (tsum_congr fun k ↦ by simp only [logTerm, expTerm]; congr 3; push_cast; ring)

private lemma hasDerivAt_tsum_logTerm {a₀ : ℝ} (ha₀ : 0 < a₀) (θ : ℝ) (τ : ℍ) :
    HasDerivAt (fun z : ℂ ↦ ∑' k : ℕ, logTerm a₀ θ k z)
      (∑' k : ℕ, (-2 * π * I * (((k : ℝ) + a₀ : ℝ) : ℂ)) *
        expTerm a₀ θ k τ / (1 - expTerm a₀ θ k τ)) (τ : ℂ) := by
  have hτim : 0 < (τ : ℂ).im := τ.im_pos
  set r₀ := Real.exp (-(π * a₀ * (τ : ℂ).im)); set r := Real.exp (-(π * (τ : ℂ).im))
  have hr₀_pos : 0 < r₀ := Real.exp_pos _; have hr_pos : 0 < r := Real.exp_pos _
  have hr₀_lt : r₀ < 1 := exp_neg_lt_one (by have := Real.pi_pos; positivity)
  have hr_lt : r < 1 := exp_neg_lt_one (by have := Real.pi_pos; positivity)
  refine hasDerivAt_tsum_of_isPreconnected
    (g' := fun (k : ℕ) (z : ℂ) ↦ (-2 * π * I * (((k : ℝ) + a₀ : ℝ) : ℂ)) *
      expTerm a₀ θ k z / (1 - expTerm a₀ θ k z))
    ((summable_lin_geom a₀ hr_pos.le hr_lt).mul_left (2 * π * r₀ / (1 - r₀)))
    (isOpen_lt continuous_const Complex.continuous_im)
    (convex_halfSpace_im_gt ((τ : ℂ).im / 2)).isPreconnected
    (fun k z hz ↦ ?_) (fun k z hz ↦ ?_) (show (τ : ℂ).im / 2 < (τ : ℂ).im by linarith)
    (summable_logTerm ha₀ θ hτim) (show (τ : ℂ).im / 2 < (τ : ℂ).im by linarith)
  · have hzim : 0 < z.im := by change (τ : ℂ).im / 2 < z.im at hz; linarith
    have hlin0 : HasDerivAt (fun w : ℂ ↦ (((k : ℝ) + a₀ : ℝ) : ℂ) * w + (θ : ℂ))
        (((k : ℝ) + a₀ : ℝ) : ℂ) z := by
      simpa using ((hasDerivAt_id z).const_mul (((k : ℝ) + a₀ : ℝ) : ℂ)).add_const (θ : ℂ)
    unfold logTerm expTerm
    convert ((hlin0.const_mul (2 * π * I)).cexp.const_sub 1).clog
      (Or.inl (one_sub_expTerm_re_pos ha₀ θ k hzim)) using 1; ring
  · change (τ : ℂ).im / 2 < z.im at hz; have hka : 0 < (k : ℝ) + a₀ := by positivity
    have hnorm_le : ‖expTerm a₀ θ k z‖ ≤ r₀ * r ^ k := by
      rw [norm_expTerm, ← Real.exp_natCast_mul, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [mul_pos Real.pi_pos hka])
    have hdenom_ge : 1 - r₀ ≤ ‖1 - expTerm a₀ θ k z‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (expTerm a₀ θ k z)
      have := hnorm_le.trans (mul_le_of_le_one_right hr₀_pos.le (pow_le_one₀ hr_pos.le hr_lt.le))
      rw [norm_one] at htri; linarith
    rw [norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg hka.le]
    calc 2 * π * ((k : ℝ) + a₀) * ‖expTerm a₀ θ k z‖ / ‖1 - expTerm a₀ θ k z‖
        ≤ 2 * π * ((k : ℝ) + a₀) * (r₀ * r ^ k) / (1 - r₀) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnorm_le (by positivity))
            (by linarith) hdenom_ge
      _ = 2 * π * r₀ / (1 - r₀) * (((k : ℝ) + a₀) * r ^ k) := by ring

private lemma hasProd_one_sub_expTerm {a₀ : ℝ} (ha₀ : 0 < a₀) (θ : ℝ) {z : ℂ} (hz : 0 < z.im) :
    HasProd (fun k : ℕ ↦ 1 - expTerm a₀ θ k z) (Complex.exp (∑' k : ℕ, logTerm a₀ θ k z)) := by
  refine ((Complex.continuous_exp.tendsto _).comp
    (summable_logTerm ha₀ θ hz).hasSum).congr fun s ↦ ?_
  dsimp only [Function.comp_apply]; rw [Complex.exp_sum]
  refine Finset.prod_congr rfl fun k _ ↦ Complex.exp_log fun h0 ↦ by
    have := one_sub_expTerm_re_pos ha₀ θ k hz; rw [h0, Complex.zero_re] at this
    exact lt_irrefl _ this

private lemma dft_exp_zmod_neg {N : ℕ} [NeZero N] (b m : ZMod N) :
    ZMod.dft (fun r : ZMod N ↦ eN N ((r * b).val : ℂ)) (-m) = if m = -b then (N : ℂ) else 0 := by
  rw [ZMod.dft_apply]
  have hterm : ∀ r : ZMod N,
      ZMod.stdAddChar (-(r * -m)) • eN N ((r * b).val : ℂ) = eN N ((r * (m + b)).val : ℂ) := by
    intro r
    have hstd : (ZMod.stdAddChar (-(r * -m)) : ℂ) = eN N ((r * m).val : ℂ) := by
      rw [mul_neg, neg_neg]
      conv_lhs => rw [show r * m = ((((r * m).val : ℕ) : ℤ) : ZMod N) by simp]
      rw [ZMod.stdAddChar_coe, eN]; push_cast; ring_nf
    rw [smul_eq_mul, hstd, ← eN_add, mul_add]
  rw [Finset.sum_congr rfl fun r _ ↦ hterm r]
  split_ifs with hm
  · subst hm; simp [eN, ZMod.card]
  · have hne : m + b ≠ 0 := fun h ↦ hm (eq_neg_of_add_eq_zero_left h)
    have hshift : eN N ((m + b).val : ℂ) * ∑ r : ZMod N, eN N ((r * (m + b)).val : ℂ) =
        ∑ r : ZMod N, eN N ((r * (m + b)).val : ℂ) := by
      rw [Finset.mul_sum]
      refine (Finset.sum_congr rfl fun r _ ↦ ?_).trans
        (Equiv.sum_comp (Equiv.addLeft (1 : ZMod N)) _)
      rw [← eN_add, Equiv.coe_addLeft, show m + b + r * (m + b) = (1 + r) * (m + b) by ring]
    exact (mul_eq_zero.mp (by linear_combination hshift :
      (eN N ((m + b).val : ℂ) - 1) * _ = 0)).resolve_left (sub_ne_zero.mpr (eN_ne_one hne))

private lemma tsum_pnat_zmod_eq {N : ℕ} [NeZero N] (b : ZMod N) (g : ℕ+ → ℂ) :
    ∑' m : ℕ+, (if (m : ZMod N) = -b then g m else 0) =
      ∑' k : ℕ, g ⟨k * N + (N - b.val), by have := ZMod.val_lt b; omega⟩ := by
  let f : ℕ → ℕ+ := fun k ↦ ⟨k * N + (N - b.val), by have := ZMod.val_lt b; omega⟩
  have hf_inj : Function.Injective f := fun k₁ k₂ h ↦
    Nat.eq_of_mul_eq_mul_right (NeZero.pos N) (Nat.add_right_cancel (congrArg Subtype.val h))
  have hf_mem : ∀ k : ℕ, ((f k : ℕ) : ZMod N) = -b := fun k ↦ by
    change ((k * N + (N - b.val) : ℕ) : ZMod N) = -b
    rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add,
      Nat.cast_sub (ZMod.val_lt b).le, ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub]
  have hf_supp : Function.support (fun m : ℕ+ ↦ if (m : ZMod N) = -b then g m else 0) ⊆
      Set.range f := by
    intro m hm; simp only [Function.mem_support, ne_eq] at hm
    have heq : ((m : ℕ) : ZMod N) = -b := by by_contra h; exact hm (by simp [h])
    have hpos := m.pos; have hlt := ZMod.val_lt b
    have hmod : (m : ℕ) % N = (N - b.val) % N := (ZMod.natCast_eq_natCast_iff' _ _ N).mp
      (by rw [heq, Nat.cast_sub hlt.le, ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub])
    by_cases hb0 : b.val = 0
    · rcases Nat.dvd_of_mod_eq_zero (by simpa [hb0] using hmod) with ⟨q, hq⟩
      cases q with
      | zero => simp at hq
      | succ q' =>
        refine ⟨q', Subtype.ext ?_⟩
        change q' * N + (N - b.val) = (m : ℕ); rw [hb0, Nat.sub_zero, hq, mul_comm, Nat.mul_succ]
    · have hmod' : (m : ℕ) % N = N - b.val := hmod.trans (Nat.mod_eq_of_lt (by omega))
      refine ⟨(m : ℕ) / N, Subtype.ext ?_⟩
      change (m : ℕ) / N * N + (N - b.val) = (m : ℕ)
      have hdm := Nat.div_add_mod (m : ℕ) N; rw [hmod', mul_comm] at hdm; exact hdm
  rw [← hf_inj.tsum_eq hf_supp]; exact tsum_congr fun k ↦ by simp only [hf_mem k, ↓reduceIte]; rfl

private lemma tsum_nat_tsum_expTerm_pow {a₀ : ℝ} (ha₀ : 0 < a₀) (θ : ℝ) (τ : ℍ) :
    ∑' n : ℕ, ∑' k : ℕ, (((k : ℝ) + a₀ : ℝ) : ℂ) * expTerm a₀ θ k τ ^ (n + 1) =
      ∑' k : ℕ, (((k : ℝ) + a₀ : ℝ) : ℂ) * (expTerm a₀ θ k τ / (1 - expTerm a₀ θ k τ)) := by
  have hτim : 0 < (τ : ℂ).im := τ.im_pos
  set r₀ := Real.exp (-(2 * π * a₀ * (τ : ℂ).im)); set r := Real.exp (-(2 * π * (τ : ℂ).im))
  have hr₀_pos : 0 < r₀ := Real.exp_pos _; have hr_pos : 0 < r := Real.exp_pos _
  have hr₀_lt : r₀ < 1 := exp_neg_lt_one (by have := Real.pi_pos; positivity)
  have hr_lt : r < 1 := exp_neg_lt_one (by have := Real.pi_pos; positivity)
  have hprod_sum : Summable (Function.uncurry fun k n : ℕ ↦
      (((k : ℝ) + a₀ : ℝ) : ℂ) * expTerm a₀ θ k τ ^ (n + 1)) := by
    have h2 : Summable fun k : ℕ ↦ ((k : ℝ) + a₀) * (r₀ * r ^ k) := by
      convert (summable_lin_geom a₀ hr_pos.le hr_lt).mul_left r₀ using 1; ext k; ring
    refine (h2.mul_of_nonneg (summable_geometric_of_lt_one hr₀_pos.le hr₀_lt)
      (fun k ↦ by positivity) (fun n ↦ pow_nonneg hr₀_pos.le n)).of_norm_bounded fun ⟨k, n⟩ ↦ ?_
    rw [Function.uncurry_apply_pair, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), norm_pow, norm_expTerm_mul, pow_succ']
    have hpow : (r₀ * r ^ k) ^ n ≤ r₀ ^ n := pow_le_pow_left₀ (by positivity)
      (mul_le_of_le_one_right hr₀_pos.le (pow_le_one₀ hr_pos.le hr_lt.le)) n
    calc ((k : ℝ) + a₀) * (r₀ * r ^ k * (r₀ * r ^ k) ^ n)
        ≤ ((k : ℝ) + a₀) * (r₀ * r ^ k * r₀ ^ n) := by gcongr
      _ = ((k : ℝ) + a₀) * (r₀ * r ^ k) * r₀ ^ n := by ring
  rw [hprod_sum.tsum_comm]; refine tsum_congr fun k ↦ ?_
  rw [tsum_mul_left]; congr 1; simp_rw [pow_succ']
  rw [tsum_mul_left, tsum_geometric_of_norm_lt_one (norm_expTerm_lt_one ha₀ θ k hτim),
    div_eq_mul_inv]

private lemma weightedG2Row_pos_eq {N : ℕ} [NeZero N] (x : Fin 2 → ZMod N) (τ : ℍ) (n : ℕ) :
    TauCeti.EisensteinSeries.weightedG2Row (torsionWeight N x) τ ((n : ℤ) + 1) =
      -4 * (Real.pi : ℂ) ^ 2 * ∑' k : ℕ, (((k : ℝ) + (1 - frac (x 1)) : ℝ) : ℂ) *
        expTerm (1 - frac (x 1)) (frac (x 0)) k τ ^ (n + 1) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  let c : ℕ := n + 1
  let z : ℍ := ⟨(c : ℂ) * (τ : ℂ), by
    rw [show ((c : ℂ) * (τ : ℂ)).im = (c : ℝ) * (τ : ℂ).im by simp [Complex.mul_im]]
    exact mul_pos (by positivity) τ.im_pos⟩
  rw [TauCeti.EisensteinSeries.weightedG2Row_def]
  have hfactor : ∀ d : ℤ, torsionWeight N x ((↑) ∘ ![((n : ℤ) + 1), d]) *
        EisensteinSeries.eisSummand 2 ![((n : ℤ) + 1), d] τ =
      Complex.exp (2 * π * I * (c : ℂ) * (frac (x 0) : ℂ)) *
        (eN N (((d : ZMod N) * x 1).val : ℂ) * ((z : ℂ) + (d : ℂ)) ^ (-2 : ℤ)) := fun d ↦ by
    have heis : EisensteinSeries.eisSummand 2 ![((n : ℤ) + 1), d] τ =
        ((z : ℂ) + (d : ℂ)) ^ (-2 : ℤ) := by
      simp only [EisensteinSeries.eisSummand, z, c]; push_cast; rfl
    rw [heis, torsionWeight_eq_dot, show ((((↑) ∘ ![((n : ℤ) + 1), d] : Fin 2 → ZMod N) ⬝ᵥ x)) =
        ((((c : ℤ) * ((x 0).val : ℤ) + (((d : ZMod N) * x 1).val : ℤ) : ℤ) : ZMod N)) by
          simp [dotProduct, Fin.sum_univ_two, c], eN_val_eq, eN, eN,
      show 2 * π * I * ((((c : ℤ) * ((x 0).val : ℤ) + (((d : ZMod N) * x 1).val : ℤ) : ℤ) : ℂ)) /
        (N : ℂ) = 2 * π * I * (c : ℂ) * (frac (x 0) : ℂ) +
          2 * π * I * (((d : ZMod N) * x 1).val : ℂ) / (N : ℂ) by
        simp only [frac]; push_cast; field_simp [hN], Complex.exp_add, mul_assoc]
  rw [tsum_congr hfactor, tsum_mul_left]
  have hq : ∑' d : ℤ, eN N (((d : ZMod N) * x 1).val : ℂ) * ((z : ℂ) + (d : ℂ)) ^ (-2 : ℤ) =
      (-2 * π * I) ^ 2 / (N : ℂ) ^ 2 * ∑' m : ℕ+, (if (m : ZMod N) = -x 1 then
        (N : ℂ) * (m : ℂ) * Complex.exp (2 * π * I * (z : ℂ) / (N : ℂ)) ^ (m : ℕ) else 0) := by
    have h0 := TauCeti.EisensteinSeries.qExpansion_identity_zmod (v := N)
      (fun r : ZMod N ↦ eN N ((r * x 1).val : ℂ)) (k := 2) le_rfl z
    simp only [Nat.reduceSub, Nat.factorial_one, Nat.cast_one, one_mul, pow_one,
      dft_exp_zmod_neg (x 1)] at h0
    rw [show ((-2 : ℤ)) = -((2 : ℕ) : ℤ) from rfl, h0]
    congr 1; refine tsum_congr fun m ↦ ?_; split_ifs <;> simp
  rw [hq, tsum_pnat_zmod_eq (x 1), ← mul_assoc, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_; simp only [PNat.mk_coe]
  have hm_eq : (((k * N + (N - (x 1).val) : ℕ) : ℂ)) =
      (N : ℂ) * (((k : ℝ) + (1 - frac (x 1)) : ℝ) : ℂ) := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (ZMod.val_lt (x 1)).le]
    simp only [frac]; push_cast; field_simp [hN]
  have hexp_eq : Complex.exp (2 * π * I * (c : ℂ) * (frac (x 0) : ℂ)) *
      Complex.exp (2 * π * I * (z : ℂ) / (N : ℂ)) ^ (k * N + (N - (x 1).val)) =
      expTerm (1 - frac (x 1)) (frac (x 0)) k τ ^ (n + 1) := by
    rw [expTerm, ← exp_natCast_mul, ← exp_natCast_mul, ← Complex.exp_add]; congr 1
    rw [hm_eq]; simp only [z, c, frac]; push_cast; field_simp [hN]; ring
  have hpref : (-2 * (Real.pi : ℂ) * I) ^ 2 / (N : ℂ) ^ 2 * ((N : ℂ) *
      ((N : ℂ) * (((k : ℝ) + (1 - frac (x 1)) : ℝ) : ℂ))) =
      -4 * (Real.pi : ℂ) ^ 2 * (((k : ℝ) + (1 - frac (x 1)) : ℝ) : ℂ) := by
    field_simp [hN]; rw [Complex.I_sq]; ring
  rw [hm_eq]
  linear_combination (-4 * (Real.pi : ℂ) ^ 2 * (((k : ℝ) + (1 - frac (x 1)) : ℝ) : ℂ)) * hexp_eq +
    (Complex.exp (2 * π * I * (c : ℂ) * (frac (x 0) : ℂ)) *
      Complex.exp (2 * π * I * (z : ℂ) / (N : ℂ)) ^ (k * N + (N - (x 1).val))) * hpref

private lemma weightedG2Row_neg_eq {N : ℕ} [NeZero N] (x : Fin 2 → ZMod N) (τ : ℍ) (n : ℕ) :
    TauCeti.EisensteinSeries.weightedG2Row (torsionWeight N x) τ (-((n : ℤ) + 1)) =
      -4 * (Real.pi : ℂ) ^ 2 * if x 1 = 0 then
        ∑' k : ℕ, (((k : ℝ) + 1 : ℝ) : ℂ) * expTerm 1 (-frac (x 0)) k τ ^ (n + 1)
      else ∑' k : ℕ, (((k : ℝ) + frac (x 1) : ℝ) : ℂ) *
        expTerm (frac (x 1)) (-frac (x 0)) k τ ^ (n + 1) := by
  have hrow_neg : TauCeti.EisensteinSeries.weightedG2Row (torsionWeight N x) τ (-((n : ℤ) + 1)) =
      TauCeti.EisensteinSeries.weightedG2Row (torsionWeight N (-x)) τ ((n : ℤ) + 1) := by
    rw [TauCeti.EisensteinSeries.weightedG2Row_def, TauCeti.EisensteinSeries.weightedG2Row_def,
      ← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun d ↦ congrArg₂ (· * ·) ?_ ?_
    · rw [torsionWeight_eq_dot, torsionWeight_eq_dot]; congr 3
      simp only [Function.comp_apply, Equiv.neg_apply, dotProduct, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.neg_apply,
        Int.cast_neg, Int.cast_add, Int.cast_one]; ring
    · simp only [EisensteinSeries.eisSummand, Equiv.neg_apply, zpow_neg_two_eq]
      congr 1; push_cast; ring
  rw [hrow_neg, weightedG2Row_pos_eq (-x) τ n]; congr 1
  have hα_mod : ∀ a : ℝ, ∀ k : ℕ,
      expTerm a (frac ((-x) 0)) k τ = expTerm a (-frac (x 0)) k τ := fun a k ↦ by
    have heq := eN_eq_of_modEq (N := N)
      (show (((((-x) 0).val : ℕ) : ℤ) : ZMod N) = ((-(x 0).val : ℤ) : ZMod N) by simp)
    rw [eN, eN] at heq
    rw [expTerm, expTerm,
      show 2 * π * I * ((((k : ℝ) + a : ℝ) : ℂ) * (τ : ℂ) + (frac ((-x) 0) : ℂ)) =
        2 * π * I * (((k : ℝ) + a : ℝ) : ℂ) * (τ : ℂ) +
          2 * π * I * (((((-x) 0).val : ℕ) : ℤ) : ℂ) / (N : ℂ) by simp only [frac]; push_cast; ring,
      show 2 * π * I * ((((k : ℝ) + a : ℝ) : ℂ) * (τ : ℂ) + ((-frac (x 0) : ℝ) : ℂ)) =
        2 * π * I * (((k : ℝ) + a : ℝ) : ℂ) * (τ : ℂ) +
          2 * π * I * ((-(x 0).val : ℤ) : ℂ) / (N : ℂ) by simp only [frac]; push_cast; ring,
      Complex.exp_add, Complex.exp_add, heq]
  split_ifs with hx1
  · have hval : ((-x) 1).val = 0 := by simp [hx1]
    simp only [frac, hval, Nat.cast_zero, zero_div, sub_zero]
    exact tsum_congr fun k ↦ by rw [hα_mod]
  · have : NeZero (x 1) := ⟨hx1⟩
    have h1sub : 1 - frac ((-x) 1) = frac (x 1) := by
      simp only [frac, Pi.neg_apply, ZMod.val_neg_of_ne_zero (x 1),
        Nat.cast_sub (ZMod.val_lt (x 1)).le]
      field_simp [Nat.cast_ne_zero.mpr (NeZero.ne N)]; ring
    rw [h1sub]; exact tsum_congr fun k ↦ by rw [hα_mod]

private lemma torsionG2Antideriv_split {N : ℕ} [NeZero N] {x : Fin 2 → ZMod N} (hx : x ≠ 0)
    (τ : ℍ) :
    torsionG2Antideriv N x τ =
      (Real.periodicBernoulli 2 (frac (x 1)) : ℂ) * (τ : ℂ) +
        (if x 1 = 0 then ((Real.pi : ℂ) * I)⁻¹ * Complex.log (2 * Real.sin (π * frac (x 0)))
          else 0) + ((Real.pi : ℂ) * I)⁻¹ *
          ((if x 1 = 0 then ∑' k : ℕ, logTerm 1 (-frac (x 0)) k τ
            else ∑' k : ℕ, logTerm (frac (x 1)) (-frac (x 0)) k τ) +
            ∑' k : ℕ, logTerm (1 - frac (x 1)) (frac (x 0)) k τ) := by
  rw [torsionG2Antideriv_def]; simp only [eq_true hx, and_true]; congr 2; congr 1
  · split_ifs with hx1
    · have hval : (x 1).val = 0 := by rw [hx1, ZMod.val_zero]
      simp only [hval, Nat.cast_zero, zero_div, add_zero]
      have hsumm : Summable (fun k : ℕ ↦ if 0 < (k : ℝ) then
          Complex.log (1 - Complex.exp (2 * π * I * (((k : ℝ) : ℂ) * (τ : ℂ) -
            (frac (x 0) : ℂ)))) else 0) := by
        rw [← summable_nat_add_iff 1]
        refine (summable_logTerm one_pos (-frac (x 0)) τ.im_pos).congr fun k ↦ ?_
        simp only [show (0 : ℝ) < ((k + 1 : ℕ) : ℝ) by positivity, ↓reduceIte, logTerm, expTerm]
        congr 3; push_cast; ring
      rw [hsumm.tsum_eq_zero_add]
      simp only [Nat.cast_zero, lt_self_iff_false, ↓reduceIte, zero_add]
      exact tsum_congr fun k ↦ by
        simp only [show (0 : ℝ) < ((k + 1 : ℕ) : ℝ) by positivity, ↓reduceIte, logTerm, expTerm]
        congr 3; push_cast; ring
    · have hβpos := frac_pos hx1
      exact tsum_congr fun k ↦ by
        simp only [show 0 < (k : ℝ) + frac (x 1) by positivity, ↓reduceIte, logTerm, expTerm]
        congr 3; push_cast; ring
  · exact tsum_congr fun k ↦ by simp only [logTerm, expTerm]; congr 3; push_cast; ring

end AntiderivHelpers

/-- The function `torsionG2Antideriv N x` is a holomorphic antiderivative of
`normalizedTorsionG2 N x` on the upper half-plane $\mathbb{H}$. -/
theorem hasDerivAt_torsionG2Antideriv {N : ℕ} [NeZero N] {x : Fin 2 → ZMod N} (hx : x ≠ 0)
    (τ : ℍ) :
    HasDerivAt (fun z : ℂ ↦ if hz : 0 < z.im then torsionG2Antideriv N x ⟨z, hz⟩ else 0)
      (normalizedTorsionG2 N x τ) (τ : ℂ) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hpiI : (Real.pi : ℂ) * I ≠ 0 := mul_ne_zero hpi I_ne_zero
  have h2pi2 : (2 * (Real.pi : ℂ) ^ 2 : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hpi)
  have hβ1_pos : 0 < 1 - frac (x 1) := by linarith [frac_lt_one (x 1)]
  let c0 : ℂ := if x 1 = 0 then ((Real.pi : ℂ) * I)⁻¹ *
    Complex.log (2 * Real.sin (π * frac (x 0))) else 0
  let F : ℂ → ℂ := fun z ↦ (Real.periodicBernoulli 2 (frac (x 1)) : ℂ) * z + c0 +
    ((Real.pi : ℂ) * I)⁻¹ * ((if x 1 = 0 then ∑' k : ℕ, logTerm 1 (-frac (x 0)) k z
      else ∑' k : ℕ, logTerm (frac (x 1)) (-frac (x 0)) k z) +
      ∑' k : ℕ, logTerm (1 - frac (x 1)) (frac (x 0)) k z)
  have hEq : (fun z : ℂ ↦ if hz : 0 < z.im then torsionG2Antideriv N x ⟨z, hz⟩ else 0) =ᶠ[𝓝 (τ : ℂ)]
      F := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds τ.im_pos] with z hz
    simp only [hz, ↓reduceDIte, torsionG2Antideriv_split hx ⟨z, hz⟩, F, c0]
  have hd1 : HasDerivAt (fun z : ℂ ↦ if x 1 = 0 then ∑' k : ℕ, logTerm 1 (-frac (x 0)) k z
        else ∑' k : ℕ, logTerm (frac (x 1)) (-frac (x 0)) k z)
      (if x 1 = 0 then ∑' k : ℕ, (-2 * π * I * (((k : ℝ) + 1 : ℝ) : ℂ)) *
          expTerm 1 (-frac (x 0)) k τ / (1 - expTerm 1 (-frac (x 0)) k τ)
        else ∑' k : ℕ, (-2 * π * I * (((k : ℝ) + frac (x 1) : ℝ) : ℂ)) *
          expTerm (frac (x 1)) (-frac (x 0)) k τ /
            (1 - expTerm (frac (x 1)) (-frac (x 0)) k τ)) (τ : ℂ) := by
    split_ifs with hx1
    · exact hasDerivAt_tsum_logTerm one_pos _ τ
    · exact hasDerivAt_tsum_logTerm (frac_pos hx1) _ τ
  have hlin : HasDerivAt (fun z : ℂ ↦ (Real.periodicBernoulli 2 (frac (x 1)) : ℂ) * z + c0)
      (Real.periodicBernoulli 2 (frac (x 1)) : ℂ) (τ : ℂ) := by
    simpa using ((hasDerivAt_id (τ : ℂ)).const_mul
      (Real.periodicBernoulli 2 (frac (x 1)) : ℂ)).add_const c0
  refine ((hlin.add ((hd1.add (hasDerivAt_tsum_logTerm hβ1_pos _ τ)).const_mul
    ((Real.pi : ℂ) * I)⁻¹)).congr_of_eventuallyEq hEq).congr_deriv ?_
  rw [normalizedTorsionG2_apply, coe_torsionG2MF,
    ← (TauCeti.EisensteinSeries.hasSum_weightedG2Row (sum_torsionWeight_eq_zero hx) τ).tsum_eq,
    tsum_int_split (TauCeti.EisensteinSeries.summable_weightedG2Row (torsionWeight N x) τ)]
  have h0 : TauCeti.EisensteinSeries.weightedG2Row (torsionWeight N x) τ 0 =
      2 * (Real.pi : ℂ) ^ 2 * Real.periodicBernoulli 2 (frac (x 1)) := by
    rw [← valueAtInfty_torsionG2 hx, coe_torsionG2MF,
      TauCeti.EisensteinSeries.valueAtInfty_weightedG2, sum_torsionWeight_eq_zero hx]
    simp only [mul_zero, zero_mul, sub_zero, TauCeti.EisensteinSeries.weightedG2Row_def]
    exact tsum_congr fun d ↦ congrArg _ (by simp [EisensteinSeries.eisSummand])
  have hpos : ∑' n : ℕ, TauCeti.EisensteinSeries.weightedG2Row (torsionWeight N x) τ ((n : ℤ) + 1) =
      -4 * (Real.pi : ℂ) ^ 2 * ∑' k : ℕ, (((k : ℝ) + (1 - frac (x 1)) : ℝ) : ℂ) *
        (expTerm (1 - frac (x 1)) (frac (x 0)) k τ /
          (1 - expTerm (1 - frac (x 1)) (frac (x 0)) k τ)) := by
    simp_rw [weightedG2Row_pos_eq, tsum_mul_left, tsum_nat_tsum_expTerm_pow hβ1_pos]
  have hneg : ∑' n : ℕ, TauCeti.EisensteinSeries.weightedG2Row (torsionWeight N x) τ
        (-((n : ℤ) + 1)) = -4 * (Real.pi : ℂ) ^ 2 * if x 1 = 0 then
          ∑' k : ℕ, (((k : ℝ) + 1 : ℝ) : ℂ) *
            (expTerm 1 (-frac (x 0)) k τ / (1 - expTerm 1 (-frac (x 0)) k τ))
        else ∑' k : ℕ, (((k : ℝ) + frac (x 1) : ℝ) : ℂ) *
          (expTerm (frac (x 1)) (-frac (x 0)) k τ /
            (1 - expTerm (frac (x 1)) (-frac (x 0)) k τ)) := by
    simp_rw [weightedG2Row_neg_eq, tsum_mul_left]; congr 1
    split_ifs with hx1
    · exact tsum_nat_tsum_expTerm_pow one_pos _ τ
    · exact tsum_nat_tsum_expTerm_pow (frac_pos hx1) _ τ
  have hfac : ∀ (a₀ θ : ℝ), ∑' k : ℕ, (-2 * (Real.pi : ℂ) * I * (((k : ℝ) + a₀ : ℝ) : ℂ)) *
        expTerm a₀ θ k τ / (1 - expTerm a₀ θ k τ) = (-2 * (Real.pi : ℂ) * I) *
        ∑' k : ℕ, (((k : ℝ) + a₀ : ℝ) : ℂ) * (expTerm a₀ θ k τ / (1 - expTerm a₀ θ k τ)) :=
    fun a₀ θ ↦ by rw [← tsum_mul_left]; exact tsum_congr fun k ↦ by ring
  rw [h0, hpos, hneg]; simp_rw [hfac]
  split_ifs <;> (field_simp [hpi, hpiI, h2pi2]; ring)

private lemma mul_phase_cancel (A B e1 w1 P1 P2 : ℂ) (h : A * B = 1) :
    e1 * ((w1 * P1) * P2) = -A * (-e1 * B * w1 * (P1 * P2)) := by
  linear_combination -(e1 * w1 * P1 * P2) * h

/-- Exponential relation linking `torsionG2Antideriv` to `TauCeti.ModularForm.siegelFunction`. -/
theorem cexp_pi_I_torsionG2Antideriv {N : ℕ} [NeZero N] {x : Fin 2 → ZMod N} (hx : x ≠ 0)
    (τ : ℍ) :
    Complex.exp ((Real.pi : ℂ) * I * torsionG2Antideriv N x τ) =
      (if x 1 = 0 then I else
        -Complex.exp ((Real.pi : ℂ) * I * ((((x 0).val : ℝ) / (N : ℝ) : ℝ) : ℂ) *
          (((((x 1).val : ℝ) / (N : ℝ) : ℝ) : ℂ) - 1))) *
      TauCeti.ModularForm.siegelFunction
        ![((x 1).val : ℝ) / (N : ℝ), -(((x 0).val : ℝ) / (N : ℝ))] τ := by
  have hpiI : (Real.pi : ℂ) * I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) I_ne_zero
  set α := frac (x 0); set β := frac (x 1); have hβ1 : β < 1 := frac_lt_one (x 1)
  have hper : Real.periodicBernoulli 2 β = bernoulliFun 2 β := by
    rw [Real.periodicBernoulli_eq_bernoulliFun_fract (by simp),
      Int.fract_eq_self.mpr ⟨by positivity, hβ1⟩]
  rw [torsionG2Antideriv_split hx τ, hper, mul_add, mul_add, mul_inv_cancel_left₀ hpiI,
    Complex.exp_add, Complex.exp_add, Complex.exp_add,
    TauCeti.ModularForm.siegelFunction_eq_mul_tprod_mul_tprod _ τ.im_pos]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [(hasProd_one_sub_expTerm (by linarith : 0 < 1 - β) α τ.im_pos).tprod_eq.symm,
    show (∏' k : ℕ, (1 - expTerm (1 - β) α k τ)) =
        ∏' n : ℕ, (1 - Complex.exp (2 * π * I * (τ : ℂ)) ^ (n + 1) *
          Complex.exp (-(2 * π * I * ((β : ℂ) * (τ : ℂ) + ((-α : ℝ) : ℂ))))) from
      tprod_congr fun n ↦ by
        congr 1; rw [expTerm, ← exp_natCast_mul, ← Complex.exp_add]; congr 1; push_cast; ring,
    show Complex.exp ((Real.pi : ℂ) * I * ((bernoulliFun 2 β : ℂ) * (τ : ℂ))) =
        Complex.exp ((Real.pi : ℂ) * I * (bernoulliFun 2 β : ℂ) * (τ : ℂ)) by congr 1; ring]
  split_ifs with hx1
  · have hβ_eq : β = 0 := by simp [β, frac, hx1]
    have hx0ne : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i <;> assumption)
    have hsin_pos : 0 < 2 * Real.sin (π * α) := by
      linarith [Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (frac_pos hx0ne))
        (by nlinarith [Real.pi_pos, frac_lt_one (x 0)])]
    rw [mul_inv_cancel_left₀ hpiI, Complex.exp_log (by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul]
      exact Complex.ofReal_ne_zero.mpr hsin_pos.ne'),
      (hasProd_one_sub_expTerm one_pos (-α) τ.im_pos).tprod_eq.symm,
      show (∏' k : ℕ, (1 - expTerm 1 (-α) k τ)) =
          ∏' n : ℕ, (1 - Complex.exp (2 * π * I * (τ : ℂ)) ^ (n + 1) *
            Complex.exp (2 * π * I * ((β : ℂ) * (τ : ℂ) + ((-α : ℝ) : ℂ)))) from
        tprod_congr fun n ↦ by
          congr 1; rw [expTerm, hβ_eq, ← exp_natCast_mul, ← Complex.exp_add]
          congr 1; push_cast; ring]
    have hsin_eq : (2 * Real.sin (π * α) : ℂ) =
        I * (-Complex.exp ((Real.pi : ℂ) * I * ((-α : ℝ) : ℂ) * ((β : ℂ) - 1)) *
          (1 - Complex.exp (2 * π * I * ((β : ℂ) * (τ : ℂ) + ((-α : ℝ) : ℂ))))) := by
      rw [hβ_eq, Complex.ofReal_sin, Complex.sin]
      simp only [Complex.ofReal_zero, zero_mul, zero_add, zero_sub, Complex.ofReal_neg, mul_neg,
        neg_neg, mul_one]
      have h1 : Complex.exp (-(2 * π * I * (α : ℂ))) =
          Complex.exp (-((Real.pi : ℂ) * I * (α : ℂ))) ^ 2 := by
        rw [sq, ← Complex.exp_add]; congr 1; ring
      have h2 : Complex.exp ((Real.pi : ℂ) * I * (α : ℂ)) *
          Complex.exp (-((Real.pi : ℂ) * I * (α : ℂ))) = 1 := by
        rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      rw [show ((π * α : ℝ) : ℂ) * I = (Real.pi : ℂ) * I * (α : ℂ) by push_cast; ring,
        show -((π * α : ℝ) : ℂ) * I = -((Real.pi : ℂ) * I * (α : ℂ)) by push_cast; ring, h1]
      linear_combination -I * Complex.exp (-((Real.pi : ℂ) * I * (α : ℂ))) * h2
    rw [hsin_eq]; ring
  · have hβ_pos : 0 < β := frac_pos hx1
    have h0_ne : (1 : ℂ) - expTerm β (-α) 0 τ ≠ 0 := fun h0 ↦ by
      have := one_sub_expTerm_re_pos hβ_pos (-α) 0 τ.im_pos; rw [h0, Complex.zero_re] at this
      exact lt_irrefl _ this
    have htprod : Complex.exp (∑' k : ℕ, logTerm β (-α) k τ) =
        (1 - Complex.exp (2 * π * I * ((β : ℂ) * (τ : ℂ) + ((-α : ℝ) : ℂ)))) *
          ∏' n : ℕ, (1 - Complex.exp (2 * π * I * (τ : ℂ)) ^ (n + 1) *
            Complex.exp (2 * π * I * ((β : ℂ) * (τ : ℂ) + ((-α : ℝ) : ℂ)))) := by
      rw [tsum_logTerm_succ hβ_pos (-α) τ, Complex.exp_add, logTerm, Complex.exp_log h0_ne,
        ← (hasProd_one_sub_expTerm (by linarith : 0 < β + 1) (-α) τ.im_pos).tprod_eq]
      congr 1
      · congr 1; rw [expTerm]; congr 1; push_cast; ring
      · exact tprod_congr fun n ↦ by
          congr 1; rw [expTerm, ← exp_natCast_mul, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [mul_zero, Complex.exp_zero, mul_one, htprod]
    exact mul_phase_cancel _ _ _ _ _ _ (by
      rw [← Complex.exp_add, show (Real.pi : ℂ) * I * (α : ℂ) * ((β : ℂ) - 1) +
        (Real.pi : ℂ) * I * ((-α : ℝ) : ℂ) * ((β : ℂ) - 1) = 0 by push_cast; ring,
        Complex.exp_zero])

/-- Exact transformation of `torsionG2Antideriv` under
$T = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$. -/
theorem torsionG2Antideriv_T {N : ℕ} [NeZero N] {x : Fin 2 → ZMod N} (hx : x ≠ 0) (τ : ℍ) :
    torsionG2Antideriv N x (ModularGroup.T • τ) -
        torsionG2Antideriv N (sl2Action ModularGroup.T⁻¹ x) τ =
      Real.periodicBernoulli 2 (((x 1).val : ℝ) / (N : ℝ)) := by
  have hx' := sl2Action_ne_zero ModularGroup.T⁻¹ hx
  have hT1 : (sl2Action ModularGroup.T⁻¹ x) 1 = x 1 := by simp [sl2Action_T_inv]
  have hT0 : (sl2Action ModularGroup.T⁻¹ x) 0 = x 0 - x 1 := by simp [sl2Action_T_inv]
  have hTτ : ((ModularGroup.T • τ : ℍ) : ℂ) = (τ : ℂ) + 1 := by
    rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd]; push_cast; ring
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hexp_shift : ∀ (a θ₁ θ₂ : ℝ) (k : ℕ),
      Complex.exp (2 * π * I * (((a : ℂ) + (θ₁ : ℂ)) - (θ₂ : ℂ))) = 1 →
        expTerm a θ₁ k ((ModularGroup.T • τ : ℍ) : ℂ) = expTerm a θ₂ k τ := fun a θ₁ θ₂ k h1 ↦ by
    rw [expTerm, expTerm, hTτ, show 2 * π * I * ((((k : ℝ) + a : ℝ) : ℂ) * ((τ : ℂ) + 1) +
        (θ₁ : ℂ)) = 2 * π * I * ((((k : ℝ) + a : ℝ) : ℂ) * (τ : ℂ) + (θ₂ : ℂ)) +
        (k : ℂ) * (2 * π * I) + 2 * π * I * (((a : ℂ) + (θ₁ : ℂ)) - (θ₂ : ℂ)) by push_cast; ring,
      Complex.exp_add, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, h1, mul_one, mul_one]
  have hmod1 : Complex.exp (2 * π * I * ((((frac (x 1) : ℂ) + ((-frac (x 0) : ℝ) : ℂ)) -
      ((-frac (x 0 - x 1) : ℝ) : ℂ)))) = 1 := by
    have h := eN_eq_of_modEq (N := N) (b := 0) (show ((((x 1).val : ℤ) - ((x 0).val : ℤ) +
      ((x 0 - x 1).val : ℤ) : ℤ) : ZMod N) = ((0 : ℤ) : ZMod N) by simp)
    rw [show 2 * π * I * ((((frac (x 1) : ℂ) + ((-frac (x 0) : ℝ) : ℂ)) -
      ((-frac (x 0 - x 1) : ℝ) : ℂ))) = 2 * π * I *
      (((((x 1).val : ℤ) - ((x 0).val : ℤ) + ((x 0 - x 1).val : ℤ) : ℤ) : ℂ)) / (N : ℂ) by
      simp only [frac]; push_cast; field_simp [hN]; ring]
    simpa [eN] using h
  have hmod2 : Complex.exp (2 * π * I * (((((1 - frac (x 1) : ℝ) : ℂ) + (frac (x 0) : ℂ)) -
      (frac (x 0 - x 1) : ℂ)))) = 1 := by
    have h := eN_eq_of_modEq (N := N) (b := 0) (show ((((N : ℤ) - ((x 1).val : ℤ) +
      ((x 0).val : ℤ) - ((x 0 - x 1).val : ℤ) : ℤ)) : ZMod N) = ((0 : ℤ) : ZMod N) by simp; ring)
    rw [show 2 * π * I * (((((1 - frac (x 1) : ℝ) : ℂ) + (frac (x 0) : ℂ)) -
      (frac (x 0 - x 1) : ℂ))) = 2 * π * I *
      (((((N : ℤ) - ((x 1).val : ℤ) + ((x 0).val : ℤ) - ((x 0 - x 1).val : ℤ) : ℤ) : ℂ))) /
        (N : ℂ) by simp only [frac]; push_cast; field_simp [hN]]
    simpa [eN] using h
  rw [torsionG2Antideriv_split hx (ModularGroup.T • τ), torsionG2Antideriv_split hx' τ,
    hT1, hT0]
  have hl2 : ∀ k, logTerm (1 - frac (x 1)) (frac (x 0)) k ((ModularGroup.T • τ : ℍ) : ℂ) =
      logTerm (1 - frac (x 1)) (frac (x 0 - x 1)) k τ := fun k ↦
    congrArg (fun w ↦ Complex.log (1 - w)) (hexp_shift _ _ _ k hmod2)
  simp_rw [hl2]
  split_ifs with hx1
  · have hl1 : ∀ k, logTerm 1 (-frac (x 0)) k ((ModularGroup.T • τ : ℍ) : ℂ) =
        logTerm 1 (-frac (x 0 - x 1)) k τ := fun k ↦ by
      refine congrArg (fun w ↦ Complex.log (1 - w)) (hexp_shift _ _ _ k ?_)
      simp [hx1, sub_zero, Complex.exp_two_pi_mul_I]
    simp_rw [hl1, hx1, sub_zero, hTτ]; ring
  · have hl1 : ∀ k, logTerm (frac (x 1)) (-frac (x 0)) k ((ModularGroup.T • τ : ℍ) : ℂ) =
        logTerm (frac (x 1)) (-frac (x 0 - x 1)) k τ := fun k ↦
      congrArg (fun w ↦ Complex.log (1 - w)) (hexp_shift _ _ _ k hmod1)
    simp_rw [hl1, hTτ]; ring

section CocycleAndSHelpers

private lemma hasDerivAt_mobius (γ : SL(2, ℤ)) (τ : ℍ) :
    HasDerivAt (fun z : ℂ ↦ (((γ 0 0 : ℤ) : ℂ) * z + ((γ 0 1 : ℤ) : ℂ)) /
      (((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ)))
      ((UpperHalfPlane.denom γ τ) ^ (-2 : ℤ)) (τ : ℂ) := by
  have hd_ne : ((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ 1 1 : ℤ) : ℂ) ≠ 0 := by
    simpa [UpperHalfPlane.denom] using UpperHalfPlane.denom_ne_zero γ τ
  have h1 : HasDerivAt (fun z : ℂ ↦ ((γ 0 0 : ℤ) : ℂ) * z + ((γ 0 1 : ℤ) : ℂ))
      ((γ 0 0 : ℤ) : ℂ) (τ : ℂ) := by
    simpa using ((hasDerivAt_id (τ : ℂ)).const_mul ((γ 0 0 : ℤ) : ℂ)).add_const ((γ 0 1 : ℤ) : ℂ)
  have h2 : HasDerivAt (fun z : ℂ ↦ ((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ))
      ((γ 1 0 : ℤ) : ℂ) (τ : ℂ) := by
    simpa using ((hasDerivAt_id (τ : ℂ)).const_mul ((γ 1 0 : ℤ) : ℂ)).add_const ((γ 1 1 : ℤ) : ℂ)
  convert h1.div h2 hd_ne using 1
  have hdet : ((γ 0 0 : ℤ) : ℂ) * ((γ 1 1 : ℤ) : ℂ) -
      ((γ 0 1 : ℤ) : ℂ) * ((γ 1 0 : ℤ) : ℂ) = 1 := by
    exact_mod_cast (by have := γ.prop; rwa [Matrix.det_fin_two] at this :
      (γ 0 0 : ℤ) * (γ 1 1 : ℤ) - (γ 0 1 : ℤ) * (γ 1 0 : ℤ) = 1)
  rw [show UpperHalfPlane.denom γ τ = ((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ 1 1 : ℤ) : ℂ) by
    simp [UpperHalfPlane.denom], zpow_neg_two_eq, ← one_div]
  congr 1; linear_combination -hdet

private lemma torsionG2Antideriv_diff_const {N : ℕ} [NeZero N] {x : Fin 2 → ZMod N} (hx : x ≠ 0)
    (γ : SL(2, ℤ)) (τ₁ τ₂ : ℍ) :
    torsionG2Antideriv N x (γ • τ₁) - torsionG2Antideriv N (sl2Action γ⁻¹ x) τ₁ =
      torsionG2Antideriv N x (γ • τ₂) - torsionG2Antideriv N (sl2Action γ⁻¹ x) τ₂ := by
  let extF : (Fin 2 → ZMod N) → ℂ → ℂ := fun y z ↦
    if hz : 0 < z.im then torsionG2Antideriv N y ⟨z, hz⟩ else 0
  let mob : ℂ → ℂ := fun z ↦ (((γ 0 0 : ℤ) : ℂ) * z + ((γ 0 1 : ℤ) : ℂ)) /
    (((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ))
  let h : ℂ → ℂ := fun z ↦ extF x (mob z) - extF (sl2Action γ⁻¹ x) z
  have hmob : ∀ τ : ℍ, mob (τ : ℂ) = ((γ • τ : ℍ) : ℂ) := fun τ ↦ by
    simp [mob, UpperHalfPlane.specialLinearGroup_apply]
  have hderiv : ∀ z ∈ upperHalfPlaneSet, HasDerivAt h 0 z := fun z hz ↦ by
    let τ : ℍ := ⟨z, hz⟩
    have hd1 : HasDerivAt (extF x) (normalizedTorsionG2 N x (γ • τ)) (mob z) := by
      have h0 := hasDerivAt_torsionG2Antideriv hx (γ • τ); rwa [← hmob τ] at h0
    have hslash : normalizedTorsionG2 N x (γ • τ) * (UpperHalfPlane.denom γ τ) ^ (-2 : ℤ) =
        normalizedTorsionG2 N (sl2Action γ⁻¹ x) τ := by
      simpa [SL_slash_apply] using congrFun (normalizedTorsionG2_slash_apply x γ) τ
    have hsub := (hd1.comp z (hasDerivAt_mobius γ τ)).sub
      (hasDerivAt_torsionG2Antideriv (sl2Action_ne_zero γ⁻¹ hx) τ)
    rwa [hslash, sub_self] at hsub
  have hconst := isOpen_upperHalfPlaneSet.is_const_of_deriv_eq_zero
    (convex_halfSpace_im_gt 0).isPreconnected
    (fun z hz ↦ (hderiv z hz).differentiableAt.differentiableWithinAt)
    (fun z hz ↦ (hderiv z hz).deriv) τ₁.im_pos τ₂.im_pos
  have him1 : 0 < ((γ • τ₁ : ℍ) : ℂ).im := (γ • τ₁).im_pos
  have him2 : 0 < ((γ • τ₂ : ℍ) : ℂ).im := (γ • τ₂).im_pos
  have hτ1 : 0 < (τ₁ : ℂ).im := τ₁.im_pos; have hτ2 : 0 < (τ₂ : ℂ).im := τ₂.im_pos
  simp only [h, extF, hmob, him1, him2, hτ1, hτ2, ↓reduceDIte] at hconst; exact hconst

private lemma re_div_pi_I_mul (z : ℂ) : (((Real.pi : ℂ) * I)⁻¹ * z).re = z.im / π := by
  have hinv : ((Real.pi : ℂ) * I)⁻¹ = -I / (Real.pi : ℂ) := by
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, I_ne_zero]; simp [Complex.I_sq]
  rw [hinv, div_mul_eq_mul_div, Complex.div_ofReal_re, neg_mul, Complex.neg_re,
    Complex.I_mul_re, neg_neg]

private lemma exp_neg_pi_lt : Real.exp (-π) < 1 / 8 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h8 : (8 : ℝ) < Real.exp π := calc
    (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
    _ ≤ (Real.exp 1) ^ 3 := by gcongr
    _ = Real.exp 3 := by rw [← Real.exp_natCast_mul]; norm_num
    _ < Real.exp π := Real.exp_lt_exp.mpr Real.pi_gt_three
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos π) (by norm_num : (0 : ℝ) < 1 / 8)]
  norm_num; exact h8

private lemma abs_re_div_pi_I_tsum_logTerm_le {a₀ : ℝ} (ha₀ : 1 / 2 ≤ a₀) (θ : ℝ) :
    |(((Real.pi : ℂ) * I)⁻¹ * ∑' k : ℕ, logTerm a₀ θ k UpperHalfPlane.I).re| ≤
      (3 / (2 * π)) * (Real.exp (-(2 * π * a₀)) / (1 - Real.exp (-(2 * π)))) := by
  have hsum := (summable_logTerm (by linarith) θ UpperHalfPlane.I.im_pos).mul_left
    ((Real.pi : ℂ) * I)⁻¹
  have hre_map : (∑' k : ℕ, ((Real.pi : ℂ) * I)⁻¹ * logTerm a₀ θ k UpperHalfPlane.I).re =
      ∑' k : ℕ, (((Real.pi : ℂ) * I)⁻¹ * logTerm a₀ θ k UpperHalfPlane.I).re :=
    Complex.reCLM.map_tsum hsum
  rw [← tsum_mul_left, hre_map]
  set r₀ := Real.exp (-(2 * π * a₀)); set r := Real.exp (-(2 * π))
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])
  have hbound : ∀ k : ℕ,
      |(((Real.pi : ℂ) * I)⁻¹ * logTerm a₀ θ k UpperHalfPlane.I).re| ≤
        (3 / (2 * π)) * r₀ * r ^ k := fun k ↦ by
    have hnorm : ‖expTerm a₀ θ k UpperHalfPlane.I‖ = r₀ * r ^ k := by
      simpa [UpperHalfPlane.coe_I] using norm_expTerm_mul a₀ θ k UpperHalfPlane.I
    have hle_half : ‖expTerm a₀ θ k UpperHalfPlane.I‖ ≤ 1 / 2 := by
      have h1 : r₀ ≤ Real.exp (-π) := Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
      have h2 : r₀ * r ^ k ≤ r₀ :=
        mul_le_of_le_one_right (Real.exp_pos _).le (pow_le_one₀ hr_pos.le hr_lt.le)
      linarith [exp_neg_pi_lt, hnorm]
    rw [re_div_pi_I_mul, abs_div, abs_of_pos Real.pi_pos]
    have h1 : |(logTerm a₀ θ k UpperHalfPlane.I).im| ≤
        (3 / 2) * ‖expTerm a₀ θ k UpperHalfPlane.I‖ :=
      (Complex.abs_im_le_norm _).trans (by
        simpa [logTerm, sub_eq_add_neg] using
          Complex.norm_log_one_add_half_le_self (z := -expTerm a₀ θ k UpperHalfPlane.I)
            (by simpa using hle_half))
    calc |(logTerm a₀ θ k UpperHalfPlane.I).im| / π
        ≤ ((3 / 2) * ‖expTerm a₀ θ k UpperHalfPlane.I‖) / π :=
          div_le_div_of_nonneg_right h1 Real.pi_pos.le
      _ = (3 / (2 * π)) * r₀ * r ^ k := by rw [hnorm]; ring
  calc |∑' k : ℕ, (((Real.pi : ℂ) * I)⁻¹ * logTerm a₀ θ k UpperHalfPlane.I).re|
      ≤ ∑' k : ℕ, |(((Real.pi : ℂ) * I)⁻¹ * logTerm a₀ θ k UpperHalfPlane.I).re| :=
        norm_tsum_le_tsum_norm (Complex.reCLM.summable hsum).norm
    _ ≤ ∑' k : ℕ, (3 / (2 * π)) * r₀ * r ^ k :=
        (Complex.reCLM.summable hsum).norm.tsum_le_tsum hbound
          ((summable_geometric_of_lt_one hr_pos.le hr_lt).mul_left _)
    _ = (3 / (2 * π)) * (r₀ / (1 - r)) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le hr_lt]; ring

private lemma abs_re_torsionG2Antideriv_I_lt {N : ℕ} [NeZero N] {x : Fin 2 → ZMod N}
    (hx : x ≠ 0) : |(torsionG2Antideriv N x UpperHalfPlane.I).re| < 3 / 5 := by
  set α := frac (x 0); set β := frac (x 1); have hβ1 : β < 1 := frac_lt_one (x 1)
  have hre_c0 : (if x 1 = 0 then ((Real.pi : ℂ) * I)⁻¹ *
      Complex.log (2 * Real.sin (π * α)) else 0).re = 0 := by
    split_ifs with hx1
    · have hx0ne : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i <;> assumption)
      have hsin_pos : 0 < 2 * Real.sin (π * α) := by
        linarith [Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (frac_pos hx0ne))
          (by nlinarith [Real.pi_pos, frac_lt_one (x 0)])]
      rw [re_div_pi_I_mul, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
        ← Complex.ofReal_log hsin_pos.le, Complex.ofReal_im, zero_div]
    · simp
  have he2 : Real.exp (-(2 * π)) < 1 / 64 := by
    rw [show Real.exp (-(2 * π)) = Real.exp (-π) * Real.exp (-π) by
      rw [← Real.exp_add]; congr 1; ring]
    nlinarith [Real.exp_pos (-π), exp_neg_pi_lt]
  have h32pi : 3 / (2 * π) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith [Real.pi_gt_three]
  have htail_half : (3 / (2 * π)) *
      (Real.exp (-(2 * π * (1 / 2))) / (1 - Real.exp (-(2 * π)))) < 1 / 12 := by
    have h1 : Real.exp (-(2 * π * (1 / 2))) / (1 - Real.exp (-(2 * π))) < 1 / 6 := by
      rw [show -(2 * π * (1 / 2)) = -π by ring, div_lt_iff₀ (by linarith)]
      linarith [exp_neg_pi_lt]
    nlinarith [div_nonneg (Real.exp_pos (-(2 * π * (1 / 2)))).le (by linarith :
      0 ≤ 1 - Real.exp (-(2 * π)))]
  have htail_one : (3 / (2 * π)) *
      (Real.exp (-(2 * π * 1)) / (1 - Real.exp (-(2 * π)))) < 1 / 100 := by
    have h1 : Real.exp (-(2 * π * 1)) / (1 - Real.exp (-(2 * π))) < 1 / 50 := by
      rw [show -(2 * π * 1) = -(2 * π) by ring, div_lt_iff₀ (by linarith)]; linarith
    nlinarith [div_nonneg (Real.exp_pos (-(2 * π * 1))).le (by linarith :
      0 ≤ 1 - Real.exp (-(2 * π)))]
  have hsingle : ∀ {a₀ : ℝ} (ha₀ : 0 < a₀) (θ : ℝ),
      |(((Real.pi : ℂ) * I)⁻¹ * logTerm a₀ θ 0 UpperHalfPlane.I).re| < 1 / 2 := fun ha₀ θ ↦ by
    rw [re_div_pi_I_mul, logTerm, Complex.log_im, abs_div, abs_of_pos Real.pi_pos,
      div_lt_iff₀ Real.pi_pos]
    have := Complex.abs_arg_lt_pi_div_two_iff.mpr
      (Or.inl (one_sub_expTerm_re_pos ha₀ θ 0 UpperHalfPlane.I.im_pos)); linarith
  have hmono : ∀ {a b : ℝ}, b ≤ a → 1 / 2 ≤ b → ∀ θ : ℝ,
      |(((Real.pi : ℂ) * I)⁻¹ * ∑' k : ℕ, logTerm a θ k UpperHalfPlane.I).re| ≤
        (3 / (2 * π)) * (Real.exp (-(2 * π * b)) / (1 - Real.exp (-(2 * π)))) :=
    fun {a b} hba hb θ ↦ (abs_re_div_pi_I_tsum_logTerm_le (by linarith) θ).trans
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])) (by linarith)) (by positivity))
  rw [torsionG2Antideriv_split hx UpperHalfPlane.I, Complex.add_re, Complex.add_re,
    show ((Real.periodicBernoulli 2 β : ℂ) * (UpperHalfPlane.I : ℂ)).re = 0 by
      simp [UpperHalfPlane.coe_I], hre_c0, zero_add, zero_add, mul_add, Complex.add_re]
  split_ifs with hx1
  · rw [show 1 - frac (x 1) = 1 by simp [frac, hx1]]
    linarith [abs_add_le
      (((Real.pi : ℂ) * I)⁻¹ * ∑' k : ℕ, logTerm 1 (-α) k UpperHalfPlane.I).re
      (((Real.pi : ℂ) * I)⁻¹ * ∑' k : ℕ, logTerm 1 α k UpperHalfPlane.I).re,
      abs_re_div_pi_I_tsum_logTerm_le (a₀ := 1) (by norm_num) (-α),
      abs_re_div_pi_I_tsum_logTerm_le (a₀ := 1) (by norm_num) α]
  · have hβ_pos : 0 < β := frac_pos hx1
    by_cases hhalf : β ≤ 1 / 2
    · rw [tsum_logTerm_succ hβ_pos (-α) UpperHalfPlane.I, mul_add, Complex.add_re]
      linarith [abs_add_le
        ((((Real.pi : ℂ) * I)⁻¹ * logTerm β (-α) 0 UpperHalfPlane.I).re +
          (((Real.pi : ℂ) * I)⁻¹ * ∑' k : ℕ, logTerm (β + 1) (-α) k UpperHalfPlane.I).re)
        (((Real.pi : ℂ) * I)⁻¹ * ∑' k : ℕ, logTerm (1 - β) α k UpperHalfPlane.I).re,
        abs_add_le (((Real.pi : ℂ) * I)⁻¹ * logTerm β (-α) 0 UpperHalfPlane.I).re
          (((Real.pi : ℂ) * I)⁻¹ * ∑' k : ℕ, logTerm (β + 1) (-α) k UpperHalfPlane.I).re,
        hsingle hβ_pos (-α), hmono (a := β + 1) (b := 1) (by linarith) (by norm_num) (-α),
        hmono (a := 1 - β) (b := 1 / 2) (by linarith) (by norm_num) α]
    · push Not at hhalf; have h1β_pos : 0 < 1 - β := by linarith
      rw [tsum_logTerm_succ h1β_pos α UpperHalfPlane.I, mul_add, Complex.add_re]
      linarith [abs_add_le
        (((Real.pi : ℂ) * I)⁻¹ * ∑' k : ℕ, logTerm β (-α) k UpperHalfPlane.I).re
        ((((Real.pi : ℂ) * I)⁻¹ * logTerm (1 - β) α 0 UpperHalfPlane.I).re +
          (((Real.pi : ℂ) * I)⁻¹ * ∑' k : ℕ, logTerm (1 - β + 1) α k UpperHalfPlane.I).re),
        abs_add_le (((Real.pi : ℂ) * I)⁻¹ * logTerm (1 - β) α 0 UpperHalfPlane.I).re
          (((Real.pi : ℂ) * I)⁻¹ * ∑' k : ℕ, logTerm (1 - β + 1) α k UpperHalfPlane.I).re,
        hsingle h1β_pos α, hmono (a := β) (b := 1 / 2) hhalf.le (by norm_num) (-α),
        hmono (a := 1 - β + 1) (b := 1) (by linarith) (by norm_num) α]

end CocycleAndSHelpers

/-- Exact transformation of `torsionG2Antideriv` under
$S = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$:
$\widetilde{F}_x(-1/\tau) - \widetilde{F}_{S^{-1} x}(\tau) =
2 \widetilde{B}_1(\alpha) \widetilde{B}_1(\beta)$. -/
theorem torsionG2Antideriv_S {N : ℕ} [NeZero N] {x : Fin 2 → ZMod N} (hx : x ≠ 0) (τ : ℍ) :
    torsionG2Antideriv N x (ModularGroup.S • τ) -
        torsionG2Antideriv N (sl2Action ModularGroup.S⁻¹ x) τ =
      2 * Real.periodicBernoulli 1 (((x 0).val : ℝ) / (N : ℝ)) *
        Real.periodicBernoulli 1 (((x 1).val : ℝ) / (N : ℝ)) := by
  rw [torsionG2Antideriv_diff_const hx ModularGroup.S τ UpperHalfPlane.I]
  have hx' := sl2Action_ne_zero ModularGroup.S⁻¹ hx
  have hSI : ModularGroup.S • UpperHalfPlane.I = UpperHalfPlane.I := by
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk, UpperHalfPlane.coe_I]; simp
  set α := frac (x 0); set β := frac (x 1)
  have hB1 : ∀ a : ZMod N, Real.periodicBernoulli 1 (frac a) =
      if a = 0 then 0 else frac a - 1 / 2 := fun a ↦ by
    rw [Real.periodicBernoulli_one, Int.fract_eq_self.mpr ⟨by positivity, frac_lt_one a⟩]
    by_cases ha : a = 0
    · simp [ha, frac]
    · simp only [ha, (frac_pos ha).ne', ↓reduceIte]
  have hS0 : (sl2Action ModularGroup.S⁻¹ x) 0 = x 1 := by simp [sl2Action_S_inv]
  have hS1 : (sl2Action ModularGroup.S⁻¹ x) 1 = -x 0 := by simp [sl2Action_S_inv]
  have hexp_ratio : Complex.exp ((Real.pi : ℂ) * I *
        torsionG2Antideriv N x (ModularGroup.S • UpperHalfPlane.I)) =
      Complex.exp ((Real.pi : ℂ) * I *
        ((2 * Real.periodicBernoulli 1 α * Real.periodicBernoulli 1 β : ℝ) : ℂ)) *
      Complex.exp ((Real.pi : ℂ) * I *
        torsionG2Antideriv N (sl2Action ModularGroup.S⁻¹ x) UpperHalfPlane.I) := by
    rw [cexp_pi_I_torsionG2Antideriv hx, cexp_pi_I_torsionG2Antideriv hx', hB1 (x 0), hB1 (x 1)]
    have hS_siegel : TauCeti.ModularForm.siegelFunction ![β, -α]
          ((ModularGroup.S • UpperHalfPlane.I : ℍ) : ℂ) =
        -I * TauCeti.ModularForm.siegelFunction ![-α, -β] (UpperHalfPlane.I : ℂ) := by
      rw [show ((ModularGroup.S • UpperHalfPlane.I : ℍ) : ℂ) = -1 / (UpperHalfPlane.I : ℂ) by
        rw [UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk, neg_div, one_div, inv_neg]]
      simpa using TauCeti.ModularForm.siegelFunction_apply_neg_one_div ![β, -α]
        UpperHalfPlane.I.im_pos
    rw [hS_siegel]
    by_cases hx0 : x 0 = 0
    · have hx1 : x 1 ≠ 0 := fun h ↦ hx (by ext i; fin_cases i <;> assumption)
      have hα_eq : α = 0 := by simp [α, frac, hx0]
      have hS1_0 : (sl2Action ModularGroup.S⁻¹ x) 1 = 0 := by simp [hS1, hx0]
      simp only [hx0, hx1, hS1_0, hS0, ↓reduceIte, mul_zero, zero_mul, Complex.ofReal_zero,
        Complex.exp_zero, one_mul, ZMod.val_zero, Nat.cast_zero, zero_div]
      rw [hα_eq, neg_zero]; ring
    · have hS1_ne : (sl2Action ModularGroup.S⁻¹ x) 1 ≠ 0 := by simp [hS1, hx0]
      have : NeZero (x 0) := ⟨hx0⟩
      have hval_S1 : (((sl2Action ModularGroup.S⁻¹ x) 1).val : ℝ) / (N : ℝ) = 1 - α := by
        rw [hS1, ZMod.val_neg_of_ne_zero (x 0), Nat.cast_sub (ZMod.val_lt (x 0)).le]
        simp only [α, frac]; field_simp [Nat.cast_ne_zero.mpr (NeZero.ne N)]
      have hshift := TauCeti.ModularForm.siegelFunction_add_intCast ![-α, -β] ![1, 0]
        UpperHalfPlane.I.im_pos
      rw [show (![-α, -β] + fun i : Fin 2 ↦ ((![(1 : ℤ), 0] i : ℤ) : ℝ)) = ![1 - α, -β] by
        ext i; fin_cases i <;> simp [sub_eq_neg_add]] at hshift
      have hshift' : TauCeti.ModularForm.siegelFunction ![1 - α, -β] (UpperHalfPlane.I : ℂ) =
          -Complex.exp ((Real.pi : ℂ) * I * (β : ℂ)) *
            TauCeti.ModularForm.siegelFunction ![-α, -β] (UpperHalfPlane.I : ℂ) := by
        simpa [show -((Real.pi : ℂ) * I * (((-β : ℝ) : ℂ) - 0 * ((-α : ℝ) : ℂ))) =
            (Real.pi : ℂ) * I * (β : ℂ) by push_cast; ring] using hshift
      have hg_rel : TauCeti.ModularForm.siegelFunction ![-α, -β] (UpperHalfPlane.I : ℂ) =
          -Complex.exp (-((Real.pi : ℂ) * I * (β : ℂ))) *
            TauCeti.ModularForm.siegelFunction ![1 - α, -β] (UpperHalfPlane.I : ℂ) := by
        rw [hshift']
        have hc : Complex.exp (-((Real.pi : ℂ) * I * (β : ℂ))) *
            Complex.exp ((Real.pi : ℂ) * I * (β : ℂ)) = 1 := by
          rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
        linear_combination -TauCeti.ModularForm.siegelFunction ![-α, -β] (UpperHalfPlane.I : ℂ) * hc
      rw [hg_rel, hval_S1, hS0]
      by_cases hx1 : x 1 = 0
      · have hβ_eq : β = 0 := by simp [β, frac, hx1]
        simp only [hx0, hx1, hS1_ne, ↓reduceIte, mul_zero, zero_mul, Complex.ofReal_zero,
          Complex.exp_zero, one_mul, hβ_eq, neg_zero, ZMod.val_zero, Nat.cast_zero, zero_div]
        linear_combination
          TauCeti.ModularForm.siegelFunction ![1 - α, 0] (UpperHalfPlane.I : ℂ) * Complex.I_sq
      · simp only [hx0, hx1, hS1_ne, ↓reduceIte]
        have hI_eq : (I : ℂ) = Complex.exp ((Real.pi : ℂ) * I / 2) := by
          rw [show (Real.pi : ℂ) * I / 2 = ((Real.pi / 2 : ℝ) : ℂ) * I by push_cast; ring,
            Complex.exp_mul_I]; simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
        have hcomb : -I * (-Complex.exp (-((Real.pi : ℂ) * I * (β : ℂ)))) =
            Complex.exp ((Real.pi : ℂ) * I / 2 - (Real.pi : ℂ) * I * (β : ℂ)) := by
          calc -I * (-Complex.exp (-((Real.pi : ℂ) * I * (β : ℂ))))
              = I * Complex.exp (-((Real.pi : ℂ) * I * (β : ℂ))) := by ring
            _ = Complex.exp ((Real.pi : ℂ) * I / 2) *
                  Complex.exp (-((Real.pi : ℂ) * I * (β : ℂ))) := by rw [← hI_eq]
            _ = Complex.exp ((Real.pi : ℂ) * I / 2 - (Real.pi : ℂ) * I * (β : ℂ)) := by
                rw [← Complex.exp_add, sub_eq_add_neg]
        have hlhs : -Complex.exp ((Real.pi : ℂ) * I * (α : ℂ) * ((β : ℂ) - 1)) *
            (-I * (-Complex.exp (-((Real.pi : ℂ) * I * (β : ℂ))))) =
            -Complex.exp ((Real.pi : ℂ) * I * ((2 * (α - 1 / 2) * (β - 1 / 2) : ℝ) : ℂ)) *
              Complex.exp ((Real.pi : ℂ) * I * (β : ℂ) * ((1 - (α : ℂ)) - 1)) := by
          rw [hcomb, neg_mul, neg_mul, ← Complex.exp_add, ← Complex.exp_add]
          congr 2; push_cast; ring
        set G := TauCeti.ModularForm.siegelFunction ![1 - α, -β] (UpperHalfPlane.I : ℂ)
        calc -Complex.exp ((Real.pi : ℂ) * I * (α : ℂ) * ((β : ℂ) - 1)) *
              (-I * (-Complex.exp (-((Real.pi : ℂ) * I * (β : ℂ))) * G))
            = (-Complex.exp ((Real.pi : ℂ) * I * (α : ℂ) * ((β : ℂ) - 1)) *
                (-I * (-Complex.exp (-((Real.pi : ℂ) * I * (β : ℂ)))))) * G := by ring
          _ = Complex.exp ((Real.pi : ℂ) * I * ((2 * (α - 1 / 2) * (β - 1 / 2) : ℝ) : ℂ)) *
              (-Complex.exp ((Real.pi : ℂ) * I * (β : ℂ) * (((1 - α : ℝ) : ℂ) - 1)) * G) := by
              rw [hlhs]; push_cast; ring
  have hexp_eq : Complex.exp ((Real.pi : ℂ) * I *
      (torsionG2Antideriv N x (ModularGroup.S • UpperHalfPlane.I) -
        torsionG2Antideriv N (sl2Action ModularGroup.S⁻¹ x) UpperHalfPlane.I -
        ((2 * Real.periodicBernoulli 1 α * Real.periodicBernoulli 1 β : ℝ) : ℂ))) = 1 := by
    rw [mul_sub, mul_sub, Complex.exp_sub, Complex.exp_sub, hexp_ratio]
    field_simp [Complex.exp_ne_zero]
  rcases Complex.exp_eq_one_iff.mp hexp_eq with ⟨k, hk⟩
  have hpiI : (Real.pi : ℂ) * I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) I_ne_zero
  have hdiff : torsionG2Antideriv N x (ModularGroup.S • UpperHalfPlane.I) -
      torsionG2Antideriv N (sl2Action ModularGroup.S⁻¹ x) UpperHalfPlane.I -
      ((2 * Real.periodicBernoulli 1 α * Real.periodicBernoulli 1 β : ℝ) : ℂ) = 2 * (k : ℂ) :=
    mul_left_cancel₀ hpiI (by linear_combination hk)
  have hk_zero : k = 0 := by
    have hre := congrArg Complex.re hdiff
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.re_ofNat,
      Complex.intCast_re, Complex.im_ofNat, Complex.intCast_im, mul_zero, sub_zero, hSI] at hre
    have hB1_le : ∀ t : ℝ, |Real.periodicBernoulli 1 t| ≤ 1 / 2 := fun t ↦ by
      rw [Real.periodicBernoulli_one]; split_ifs
      · norm_num
      · rw [abs_le]; exact ⟨by linarith [Int.fract_nonneg t], by linarith [Int.fract_lt_one t]⟩
    have hprod_le : |2 * Real.periodicBernoulli 1 α * Real.periodicBernoulli 1 β| ≤ 1 / 2 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith [hB1_le α, hB1_le β, abs_nonneg (Real.periodicBernoulli 1 α),
        abs_nonneg (Real.periodicBernoulli 1 β)]
    have h2k : |(2 * (k : ℝ))| < 2 := by
      rw [← hre]
      linarith [abs_sub ((torsionG2Antideriv N x UpperHalfPlane.I).re -
          (torsionG2Antideriv N (sl2Action ModularGroup.S⁻¹ x) UpperHalfPlane.I).re)
          (2 * Real.periodicBernoulli 1 α * Real.periodicBernoulli 1 β),
        abs_sub (torsionG2Antideriv N x UpperHalfPlane.I).re
          (torsionG2Antideriv N (sl2Action ModularGroup.S⁻¹ x) UpperHalfPlane.I).re,
        abs_re_torsionG2Antideriv_I_lt hx, abs_re_torsionG2Antideriv_I_lt hx']
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2k
    have hk_abs := abs_lt.mp (by linarith : |(k : ℝ)| < 1)
    have : (-1 : ℤ) < k := by exact_mod_cast hk_abs.1
    have : k < 1 := by exact_mod_cast hk_abs.2
    omega
  rw [hk_zero, Int.cast_zero, mul_zero] at hdiff
  simpa [Complex.ofReal_mul, α, β, frac] using sub_eq_zero.mp hdiff

/-! ### Period cocycle and period integrals -/

/-- Exact $\mathrm{SL}(2, \mathbb{Z})$ period 1-cocycle attached to `normalizedTorsionG2 N x`:
$\Psi(\gamma)(x) = \widetilde{F}_x(\gamma \cdot i) - \widetilde{F}_{\gamma^{-1} x}(i)$. -/
def torsionPeriodCocycle (N : ℕ) (γ : SL(2, ℤ)) (x : Fin 2 → ZMod N) : ℂ :=
  torsionG2Antideriv N x (γ • UpperHalfPlane.I) -
    torsionG2Antideriv N (sl2Action γ⁻¹ x) UpperHalfPlane.I

/-- Definitional unfolding of `TorsionEisenstein.torsionPeriodCocycle`. -/
theorem torsionPeriodCocycle_def (N : ℕ) (γ : SL(2, ℤ)) (x : Fin 2 → ZMod N) :
    torsionPeriodCocycle N γ x = torsionG2Antideriv N x (γ • UpperHalfPlane.I) -
      torsionG2Antideriv N (sl2Action γ⁻¹ x) UpperHalfPlane.I := by rfl

/-- Base-point independence of `torsionPeriodCocycle`. -/
theorem torsionPeriodCocycle_eq_of_mem {N : ℕ} [NeZero N] {x : Fin 2 → ZMod N} (hx : x ≠ 0)
    (γ : SL(2, ℤ)) (τ : ℍ) :
    torsionPeriodCocycle N γ x =
      torsionG2Antideriv N x (γ • τ) - torsionG2Antideriv N (sl2Action γ⁻¹ x) τ :=
  torsionG2Antideriv_diff_const hx γ UpperHalfPlane.I τ

/-- 1-cocycle identity for `torsionPeriodCocycle`. -/
theorem torsionPeriodCocycle_mul {N : ℕ} [NeZero N] {x : Fin 2 → ZMod N} (hx : x ≠ 0)
    (γ₂ γ₁ : SL(2, ℤ)) :
    torsionPeriodCocycle N (γ₂ * γ₁) x =
      torsionPeriodCocycle N γ₂ x + torsionPeriodCocycle N γ₁ (sl2Action γ₂⁻¹ x) := by
  rw [torsionPeriodCocycle_def, torsionPeriodCocycle_eq_of_mem hx γ₂ (γ₁ • UpperHalfPlane.I),
    torsionPeriodCocycle_def, mul_smul, _root_.mul_inv_rev, sl2Action_mul]; ring

/-- Value of `torsionPeriodCocycle` on $T = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$. -/
theorem torsionPeriodCocycle_T {N : ℕ} [NeZero N] {x : Fin 2 → ZMod N} (hx : x ≠ 0) :
    torsionPeriodCocycle N ModularGroup.T x =
      Real.periodicBernoulli 2 (((x 1).val : ℝ) / (N : ℝ)) :=
  torsionG2Antideriv_T hx UpperHalfPlane.I

/-- Value of `torsionPeriodCocycle` on $S = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$. -/
theorem torsionPeriodCocycle_S {N : ℕ} [NeZero N] {x : Fin 2 → ZMod N} (hx : x ≠ 0) :
    torsionPeriodCocycle N ModularGroup.S x =
      2 * Real.periodicBernoulli 1 (((x 0).val : ℝ) / (N : ℝ)) *
        Real.periodicBernoulli 1 (((x 1).val : ℝ) / (N : ℝ)) :=
  torsionG2Antideriv_S hx UpperHalfPlane.I

/-- Straight-line segment in $\mathbb{H}$ connecting $\tau_0$ to $\tau_1$, for $t \in [0, 1]$. -/
def upperHalfSegment (τ₀ τ₁ : ℍ) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : ℍ :=
  ⟨((1 - t : ℝ) : ℂ) * (τ₀ : ℂ) + (t : ℂ) * (τ₁ : ℂ), by
    have h0 : 0 < (τ₀ : ℂ).im := τ₀.im_pos; have h1 : 0 < (τ₁ : ℂ).im := τ₁.im_pos
    rw [show (((1 - t : ℝ) : ℂ) * (τ₀ : ℂ) + (t : ℂ) * (τ₁ : ℂ)).im =
      (1 - t) * (τ₀ : ℂ).im + t * (τ₁ : ℂ).im by simp [Complex.add_im, Complex.mul_im]]
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · linarith
    · linarith [mul_nonneg (show 0 ≤ 1 - t by linarith [ht.2]) h0.le, mul_pos ht0 h1]⟩

@[simp] theorem upperHalfSegment_coe (τ₀ τ₁ : ℍ) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (upperHalfSegment τ₀ τ₁ t ht : ℂ) = ((1 - t : ℝ) : ℂ) * (τ₀ : ℂ) + (t : ℂ) * (τ₁ : ℂ) := by
  rfl

@[simp] theorem upperHalfSegment_zero (τ₀ τ₁ : ℍ) :
    upperHalfSegment τ₀ τ₁ 0 ⟨le_rfl, zero_le_one⟩ = τ₀ := by
  apply UpperHalfPlane.ext; simp [upperHalfSegment]

@[simp] theorem upperHalfSegment_one (τ₀ τ₁ : ℍ) :
    upperHalfSegment τ₀ τ₁ 1 ⟨zero_le_one, le_rfl⟩ = τ₁ := by
  apply UpperHalfPlane.ext; simp [upperHalfSegment]

/-- Period integral $\int_{\tau_0}^{\tau_1} E_2^x(\tau)\,d\tau$ along `upperHalfSegment`. -/
def torsionPeriodIntegral (N : ℕ) [NeZero N] (x : Fin 2 → ZMod N) (τ₀ τ₁ : ℍ) : ℂ :=
  ∫ t in (0 : ℝ)..1, ((τ₁ : ℂ) - (τ₀ : ℂ)) *
    (if ht : t ∈ Set.Icc (0 : ℝ) 1 then
      normalizedTorsionG2 N x (upperHalfSegment τ₀ τ₁ t ht) else 0)

/-- Definitional unfolding of `TorsionEisenstein.torsionPeriodIntegral`. -/
theorem torsionPeriodIntegral_def (N : ℕ) [NeZero N] (x : Fin 2 → ZMod N) (τ₀ τ₁ : ℍ) :
    torsionPeriodIntegral N x τ₀ τ₁ = ∫ t in (0 : ℝ)..1, ((τ₁ : ℂ) - (τ₀ : ℂ)) *
      (if ht : t ∈ Set.Icc (0 : ℝ) 1 then
        normalizedTorsionG2 N x (upperHalfSegment τ₀ τ₁ t ht) else 0) := by rfl

/-- Evaluation of `torsionPeriodIntegral` via the fundamental theorem of calculus and
`torsionG2Antideriv`. -/
theorem torsionPeriodIntegral_eq_sub {N : ℕ} [NeZero N] {x : Fin 2 → ZMod N} (hx : x ≠ 0)
    (τ₀ τ₁ : ℍ) :
    torsionPeriodIntegral N x τ₀ τ₁ = torsionG2Antideriv N x τ₁ - torsionG2Antideriv N x τ₀ := by
  rw [torsionPeriodIntegral_def]
  let γpath : ℝ → ℂ := fun t ↦ ((1 - t : ℝ) : ℂ) * (τ₀ : ℂ) + (t : ℂ) * (τ₁ : ℂ)
  let extF : ℂ → ℂ := fun z ↦ if hz : 0 < z.im then torsionG2Antideriv N x ⟨z, hz⟩ else 0
  let f : ℝ → ℂ := fun t ↦ ((τ₁ : ℂ) - (τ₀ : ℂ)) * (if ht : t ∈ Set.Icc (0 : ℝ) 1 then
    normalizedTorsionG2 N x (upperHalfSegment τ₀ τ₁ t ht) else 0)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γpath ((τ₁ : ℂ) - (τ₀ : ℂ)) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ ((1 - s : ℝ) : ℂ)) (-1 : ℂ) t := by
      simpa using ((hasDerivAt_id t).const_sub (1 : ℝ)).ofReal_comp
    have h2 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) t := by
      simpa using (hasDerivAt_id t).ofReal_comp
    convert (h1.mul_const (τ₀ : ℂ)).add (h2.mul_const (τ₁ : ℂ)) using 1; ring
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s ↦ extF (γpath s)) (f t) t := by
    intro t ht; rw [Set.uIcc_of_le zero_le_one] at ht
    have hEq : f t = normalizedTorsionG2 N x (upperHalfSegment τ₀ τ₁ t ht) *
        ((τ₁ : ℂ) - (τ₀ : ℂ)) := by simp only [f, ht, ↓reduceDIte]; ring
    rw [hEq]
    exact (hasDerivAt_torsionG2Antideriv hx (upperHalfSegment τ₀ τ₁ t ht)).comp t (hγ_deriv t)
  have hint : IntervalIntegrable f MeasureTheory.volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le zero_le_one]
    refine continuousOn_const.mul (continuousOn_iff_continuous_domRestrict.mpr ?_)
    have hγc : Continuous (fun t : Set.Icc (0 : ℝ) 1 ↦ γpath t.val) :=
      ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_subtypeVal)).mul
        continuous_const).add ((Complex.continuous_ofReal.comp continuous_subtypeVal).mul
        continuous_const)
    have hpath : Continuous (fun t : Set.Icc (0 : ℝ) 1 ↦ upperHalfSegment τ₀ τ₁ t.val t.property) :=
      continuous_induced_rng.mpr (by
        convert hγc using 1; ext t; exact upperHalfSegment_coe τ₀ τ₁ t.val t.property)
    refine ((normalizedTorsionG2 N x).holo'.continuous.comp hpath).congr fun t ↦ ?_
    simp only [Function.comp_apply, Set.domRestrict_apply, t.property, ↓reduceDIte]; rfl
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [extF, γpath, τ₁.im_pos, τ₀.im_pos]

/-- When $\gamma \in \mathrm{SL}(2, \mathbb{Z})$ fixes $x$, the period integral from $\tau_0$ to
$\gamma \tau_0$ equals `torsionPeriodCocycle N γ x`. -/
theorem torsionPeriodIntegral_eq_cocycle {N : ℕ} [NeZero N] {x : Fin 2 → ZMod N} (hx : x ≠ 0)
    {γ : SL(2, ℤ)} (hγ : sl2Action γ x = x) (τ₀ : ℍ) :
    torsionPeriodIntegral N x τ₀ (γ • τ₀) = torsionPeriodCocycle N γ x := by
  have hγ_inv : sl2Action γ⁻¹ x = x := by
    have := congrArg (sl2Action γ⁻¹) hγ; simpa using this.symm
  rw [torsionPeriodIntegral_eq_sub hx τ₀ (γ • τ₀), torsionPeriodCocycle_eq_of_mem hx γ τ₀, hγ_inv]

/-- Unnormalized period integral $\int_{\tau_0}^{\tau_1} G_2^x(\tau)\,d\tau$ along
`upperHalfSegment`. -/
def unnormalizedTorsionPeriodIntegral (N : ℕ) [NeZero N] (x : Fin 2 → ZMod N) (τ₀ τ₁ : ℍ) : ℂ :=
  ∫ t in (0 : ℝ)..1, ((τ₁ : ℂ) - (τ₀ : ℂ)) *
    (if ht : t ∈ Set.Icc (0 : ℝ) 1 then
      torsionG2MF N x (upperHalfSegment τ₀ τ₁ t ht) else 0)

/-- Definitional unfolding of `TorsionEisenstein.unnormalizedTorsionPeriodIntegral`. -/
theorem unnormalizedTorsionPeriodIntegral_def (N : ℕ) [NeZero N] (x : Fin 2 → ZMod N)
    (τ₀ τ₁ : ℍ) :
    unnormalizedTorsionPeriodIntegral N x τ₀ τ₁ = ∫ t in (0 : ℝ)..1, ((τ₁ : ℂ) - (τ₀ : ℂ)) *
      (if ht : t ∈ Set.Icc (0 : ℝ) 1 then
        torsionG2MF N x (upperHalfSegment τ₀ τ₁ t ht) else 0) := by rfl

/-- Scaling relation between `unnormalizedTorsionPeriodIntegral` and `torsionPeriodIntegral`. -/
theorem unnormalizedTorsionPeriodIntegral_eq_two_pi_sq_mul (N : ℕ) [NeZero N]
    (x : Fin 2 → ZMod N) (τ₀ τ₁ : ℍ) :
    unnormalizedTorsionPeriodIntegral N x τ₀ τ₁ =
      2 * (Real.pi : ℂ) ^ 2 * torsionPeriodIntegral N x τ₀ τ₁ := by
  have hpi : (2 * (Real.pi : ℂ) ^ 2 : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  rw [unnormalizedTorsionPeriodIntegral_def, torsionPeriodIntegral_def,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  split_ifs with ht
  · rw [normalizedTorsionG2_apply]; field_simp [hpi]
  · ring

end TorsionEisenstein
