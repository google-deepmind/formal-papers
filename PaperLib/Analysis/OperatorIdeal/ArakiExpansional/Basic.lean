module

public import PaperLib.Analysis.UnboundedOperator.SpectralCalculus
public import TauCeti.MeasureTheory.Integral.FullSimplex

import PaperLib.Analysis.Calculus.HermiteGenocchi.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Function.Jacobian

/-!
# Spectral Unitary Groups and Araki's Dyson Simplex Expansional

This module constructs the one-parameter spectral unitary group `LinearPMap.expUnitary`
(`e^{i t D}`) of an unbounded self-adjoint operator `D` on a complex Hilbert space `H` together
with Araki's time-ordered Dyson simplex terms `LinearPMap.arakiExpansionalTerm` and norm-convergent
Dyson expansional `LinearPMap.arakiExpansional` (`e^{i ξ (D + t R)}`) for bounded, not necessarily
self-adjoint or normal perturbations `R : H →L[ℂ] H`.

We establish the one-parameter unitary group law, adjoint inversion, isometric action, strong and
joint continuity, and diagonal action on eigenvectors for `LinearPMap.expUnitary`, prove the sharp
simplex operator-norm bound `(n!)⁻¹ (|ξ| ‖R‖)^n` and unit-interval / interval Volterra recurrences
for `LinearPMap.arakiExpansionalTerm`, derive absolute operator-norm convergence, exponential norm
bounds, strong continuity, and the Duhamel Volterra equation for `LinearPMap.arakiExpansional`, and
deduce the cocycle semigroup identity `ℰ(D, R; t, ξ₁ + ξ₂) = ℰ(D, R; t, ξ₁) ∘L ℰ(D, R; t, ξ₂)` via
iterated Volterra bounds.

## Main declarations

* `LinearPMap.expUnitarySymbol`, `LinearPMap.expUnitary`: bounded Borel symbol `r ↦ exp(i t r)` and
  spectral unitary group `e^{i t D} : H →L[ℂ] H` of a self-adjoint operator `D`.
* `LinearPMap.expUnitary_zero`, `LinearPMap.expUnitary_add`, `LinearPMap.adjoint_expUnitary`,
  `LinearPMap.norm_expUnitary_apply`, `LinearPMap.norm_expUnitary_le_one`,
  `LinearPMap.continuous_expUnitary_apply`, `LinearPMap.continuous_expUnitary_prod`,
  `LinearPMap.expUnitary_apply_of_apply_eq_smul`: algebraic, isometric, strong/joint continuity, and
  eigenvector properties of `e^{i t D}`.
* `LinearPMap.dysonChain`, `LinearPMap.simplexWeights`,
  `LinearPMap.simplexWeights_simplexMapAmbient`, `LinearPMap.arakiExpansionalTerm`: time-ordered
  Dyson operator chains, simplex barycentric weights, and the `n`-th Dyson simplex operator
  `E_n(D, R; ξ) : H →L[ℂ] H`.
* `LinearPMap.norm_arakiExpansionalTerm_le`, `LinearPMap.continuous_arakiExpansionalTerm_apply`,
  `LinearPMap.arakiExpansionalTerm_succ_eq_integral_Icc`,
  `LinearPMap.arakiExpansionalTerm_succ_eq_intervalIntegral`: factorial operator-norm bound, strong
  continuity, and Volterra step recurrences for `E_n(D, R; ξ)`.
* `LinearPMap.arakiExpansional`, `LinearPMap.summable_norm_arakiExpansionalTerm`,
  `LinearPMap.summable_arakiExpansionalTerm`, `LinearPMap.hasSum_arakiExpansionalTerm`,
  `LinearPMap.arakiExpansional_apply`, `LinearPMap.norm_arakiExpansional_le`,
  `LinearPMap.continuous_arakiExpansional_apply`: Araki's Dyson expansional `ℰ(D, R; t, ξ)`,
  absolute operator-norm convergence, exponential norm bound `exp(|t| |ξ| ‖R‖)`, and strong
  continuity.
* `LinearPMap.arakiExpansional_eq_add_intervalIntegral`, `LinearPMap.arakiExpansional_add`: Duhamel
  Volterra integral equation and cocycle semigroup law.

## References

* Alain Connes, Walter D. van Suijlekom, *Quadratic Forms, Real Zeros and Echoes of the Spectral
  Action*, arXiv:2511.23257 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex MeasureTheory Filter Topology Finset Set WithLp TauCeti
open scoped InnerProductSpace ENNReal NNReal Pointwise

namespace LinearPMap

section ExpUnitary

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Bounded Borel symbol `λ ↦ exp(i t λ)` on `ℝ` for the spectral unitary group of a self-adjoint
operator. -/
def expUnitarySymbol (t : ℝ) : BoundedBorelFunction ℝ :=
  BoundedBorelFunction.ofFunction (fun r : ℝ ↦ Complex.exp (I * (t : ℂ) * (r : ℂ)))
    (Complex.continuous_exp.measurable.comp
      (measurable_const.mul Complex.continuous_ofReal.measurable))
    ⟨1, zero_le_one, fun r ↦ by
      have h : I * (t : ℂ) * (r : ℂ) = ((t * r : ℝ) : ℂ) * I := by push_cast; ring
      rw [h, Complex.norm_exp_ofReal_mul_I]⟩

/-- Unfolding formula for `LinearPMap.expUnitarySymbol`. -/
theorem expUnitarySymbol_def (t : ℝ) :
    expUnitarySymbol t = BoundedBorelFunction.ofFunction
      (fun r : ℝ ↦ Complex.exp (I * (t : ℂ) * (r : ℂ)))
      (Complex.continuous_exp.measurable.comp
        (measurable_const.mul Complex.continuous_ofReal.measurable))
      ⟨1, zero_le_one, fun r ↦ by
        have h : I * (t : ℂ) * (r : ℂ) = ((t * r : ℝ) : ℂ) * I := by push_cast; ring
        rw [h, Complex.norm_exp_ofReal_mul_I]⟩ := (rfl)

/-- Pointwise evaluation of `LinearPMap.expUnitarySymbol`. -/
@[simp, grind =]
theorem expUnitarySymbol_apply (t r : ℝ) :
    expUnitarySymbol t r = Complex.exp (I * (t : ℂ) * (r : ℂ)) :=
  BoundedBorelFunction.ofFunction_apply ..

/-- At `t = 0`, `expUnitarySymbol 0` is the constant unit symbol `1`. -/
@[simp]
theorem expUnitarySymbol_zero : expUnitarySymbol 0 = 1 := by
  ext r; simp

/-- Multiplicative law `expUnitarySymbol (t₁ + t₂) = expUnitarySymbol t₁ * expUnitarySymbol t₂`. -/
theorem expUnitarySymbol_add (t₁ t₂ : ℝ) :
    expUnitarySymbol (t₁ + t₂) = expUnitarySymbol t₁ * expUnitarySymbol t₂ := by
  ext r
  simp only [_root_.mul_apply, expUnitarySymbol_apply, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- Involution law `star (expUnitarySymbol t) = expUnitarySymbol (-t)`. -/
@[simp]
theorem star_expUnitarySymbol (t : ℝ) :
    star (expUnitarySymbol t) = expUnitarySymbol (-t) := by
  ext r
  simp only [BoundedBorelFunction.star_apply, expUnitarySymbol_apply, RCLike.star_def,
    ← Complex.exp_conj]
  congr 1; simp [mul_assoc]

/-- The spectral unitary group `e^{i t D} : H →L[ℂ] H` of an unbounded self-adjoint operator `D`,
defined by integrating `r ↦ exp(i t r)` against `D.spectralPVM hD`. -/
def expUnitary (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D) (t : ℝ) : H →L[ℂ] H :=
  (D.spectralPVM hD).integral (expUnitarySymbol t)

/-- Unfolding formula for `LinearPMap.expUnitary`. -/
theorem expUnitary_def (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D) (t : ℝ) :
    D.expUnitary hD t = (D.spectralPVM hD).integral (expUnitarySymbol t) := (rfl)

/-- At `t = 0`, `expUnitary D hD 0` is the identity operator `1`. -/
@[simp, grind =]
theorem expUnitary_zero (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D) :
    D.expUnitary hD 0 = 1 := by
  rw [expUnitary_def, expUnitarySymbol_zero, map_one]

/-- One-parameter group law `e^{i (t₁ + t₂) D} = e^{i t₁ D} ∘L e^{i t₂ D}`. -/
theorem expUnitary_add (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D) (t₁ t₂ : ℝ) :
    D.expUnitary hD (t₁ + t₂) = (D.expUnitary hD t₁).comp (D.expUnitary hD t₂) := by
  rw [expUnitary_def, expUnitarySymbol_add, map_mul]; rfl

/-- Adjoint law `(e^{i t D})† = e^{-i t D}`. -/
@[simp]
theorem adjoint_expUnitary (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D) (t : ℝ) :
    ContinuousLinearMap.adjoint (D.expUnitary hD t) = D.expUnitary hD (-t) := by
  rw [← ContinuousLinearMap.star_eq_adjoint, expUnitary_def, ← map_star, star_expUnitarySymbol,
    expUnitary_def]

/-- Pointwise norm preservation `‖e^{i t D} x‖ = ‖x‖`. -/
@[simp]
theorem norm_expUnitary_apply (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D) (t : ℝ) (x : H) :
    ‖D.expUnitary hD t x‖ = ‖x‖ := by
  have hsq : ‖D.expUnitary hD t x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [expUnitary_def, (D.spectralPVM hD).norm_sq_integral_apply]
    have h1 : ∀ r : ℝ, ‖expUnitarySymbol t r‖ ^ 2 = 1 := fun r ↦ by
      rw [expUnitarySymbol_apply,
        show I * (t : ℂ) * (r : ℂ) = ((t * r : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_pow]
    simp_rw [h1]
    rw [integral_const, smul_eq_mul, mul_one, (D.spectralPVM hD).diag_real_univ]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Operator norm bound `‖e^{i t D}‖ ≤ 1`. -/
theorem norm_expUnitary_le_one (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D) (t : ℝ) :
    ‖D.expUnitary hD t‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [norm_expUnitary_apply, one_mul]

/-- Strong continuity of the spectral unitary group: `t ↦ e^{i t D} x` is continuous for every
`x : H`. -/
@[fun_prop]
theorem continuous_expUnitary_apply (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D) (x : H) :
    Continuous (fun t : ℝ ↦ D.expUnitary hD t x) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  refine (D.spectralPVM hD).tendsto_integral_apply_filter_of_dominated_convergence (M := 1) x
    (Eventually.of_forall fun t ↦ Eventually.of_forall fun r ↦ by
      rw [expUnitarySymbol_apply,
        show I * (t : ℂ) * (r : ℂ) = ((t * r : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I])
    (Eventually.of_forall fun r ↦ ?_)
  simp_rw [expUnitarySymbol_apply]
  exact (Complex.continuous_exp.comp
    ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).tendsto t₀

/-- Joint continuity of `(t, x) ↦ e^{i t D} x` on `ℝ × H`. -/
theorem continuous_expUnitary_prod (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D) :
    Continuous (fun p : ℝ × H ↦ D.expUnitary hD p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, x₀⟩
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hcont := (continuous_expUnitary_apply D hD x₀).tendsto t₀
  rw [Metric.tendsto_nhds] at hcont
  filter_upwards [prod_mem_nhds (hcont (ε / 2) (half_pos hε))
    (Metric.ball_mem_nhds x₀ (half_pos hε))] with ⟨t, x⟩ ⟨ht, hx⟩
  change dist (D.expUnitary hD t x₀) (D.expUnitary hD t₀ x₀) < ε / 2 at ht
  change dist x x₀ < ε / 2 at hx
  rw [dist_eq_norm] at ht hx ⊢
  calc
    ‖D.expUnitary hD t x - D.expUnitary hD t₀ x₀‖
      = ‖D.expUnitary hD t (x - x₀) + (D.expUnitary hD t x₀ - D.expUnitary hD t₀ x₀)‖ := by
          rw [ContinuousLinearMap.map_sub]; abel_nf
    _ ≤ ‖D.expUnitary hD t (x - x₀)‖ + ‖D.expUnitary hD t x₀ - D.expUnitary hD t₀ x₀‖ :=
          norm_add_le _ _
    _ = ‖x - x₀‖ + ‖D.expUnitary hD t x₀ - D.expUnitary hD t₀ x₀‖ := by
          rw [norm_expUnitary_apply]
    _ < ε / 2 + ε / 2 := add_lt_add hx ht
    _ = ε := add_halves ε

/-- Diagonal action on eigenvectors: if `e ∈ D.domain` satisfies `D e = λ • e` (`λ : ℝ`), then
`e^{i t D} e = exp(i t λ) • e`. -/
theorem expUnitary_apply_of_apply_eq_smul {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    {e : H} (he : e ∈ D.domain) {lam : ℝ} (hDe : D ⟨e, he⟩ = (lam : ℂ) • e) (t : ℝ) :
    D.expUnitary hD t e = Complex.exp (I * (t : ℂ) * (lam : ℂ)) • e := by
  have hIm : (I : ℂ).im ≠ 0 := by simp
  have hIl : I - (lam : ℂ) ≠ 0 := by
    intro h0; have := congrArg Complex.im h0; simp at this
  have hres : D.resolvent I e = (I - (lam : ℂ))⁻¹ • e := by
    have h1 := D.resolvent_smul_sub_apply hD.I_mem_continuousResolventSet ⟨e, he⟩
    change D.resolvent I (I • e - D ⟨e, he⟩) = e at h1
    rw [hDe, ← sub_smul, ContinuousLinearMap.map_smul] at h1
    simpa [inv_smul_smul₀ hIl] using congrArg ((I - (lam : ℂ))⁻¹ • ·) h1
  set P := D.spectralPVM hD
  have hdiag_zero : ∫ r : ℝ, ‖(BoundedBorelFunction.resolventSymbol I hIm -
      (I - (lam : ℂ))⁻¹ • (1 : BoundedBorelFunction ℝ)) r‖ ^ 2 ∂(P.diag e) = 0 := by
    rw [← P.norm_sq_integral_apply]
    have hsub : P.integral (BoundedBorelFunction.resolventSymbol I hIm -
        (I - (lam : ℂ))⁻¹ • (1 : BoundedBorelFunction ℝ)) e = 0 := by
      rw [_root_.map_sub P.integral, _root_.map_smul P.integral, _root_.map_one P.integral,
        _root_.sub_apply, _root_.smul_apply, one_apply_eq_self, spectralPVM_resolvent hD hIm,
        hres, sub_self]
    rw [hsub, norm_zero]; norm_num
  have hint : Integrable (fun r : ℝ ↦ ‖(BoundedBorelFunction.resolventSymbol I hIm -
      (I - (lam : ℂ))⁻¹ • (1 : BoundedBorelFunction ℝ)) r‖ ^ 2) (P.diag e) := by
    set g := BoundedBorelFunction.resolventSymbol I hIm -
      (I - (lam : ℂ))⁻¹ • (1 : BoundedBorelFunction ℝ)
    exact Integrable.of_bound (g.measurable.norm.pow_const 2).aestronglyMeasurable (‖g‖ ^ 2)
      (Eventually.of_forall fun r ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (g.norm_coe_le_norm r) 2)
  have hae0 := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun _ ↦ sq_nonneg _) hint).mp hdiag_zero
  have hae_eq : ∀ᵐ r ∂(P.diag e), r = lam := by
    filter_upwards [hae0] with r hr
    have hsub0 : (I - (r : ℂ))⁻¹ - (I - (lam : ℂ))⁻¹ = 0 := by
      have hn0 : ‖(BoundedBorelFunction.resolventSymbol I hIm -
          (I - (lam : ℂ))⁻¹ • (1 : BoundedBorelFunction ℝ)) r‖ = 0 :=
        sq_eq_zero_iff.mp hr
      simpa using norm_eq_zero.mp hn0
    have hsub_eq := inv_injective (sub_eq_zero.mp hsub0)
    exact Complex.ofReal_injective (by linear_combination -hsub_eq)
  have hnorm_diff : ‖D.expUnitary hD t e - Complex.exp (I * (t : ℂ) * (lam : ℂ)) • e‖ ^ 2 = 0 := by
    have heq_vec : D.expUnitary hD t e - Complex.exp (I * (t : ℂ) * (lam : ℂ)) • e =
        P.integral (expUnitarySymbol t -
          Complex.exp (I * (t : ℂ) * (lam : ℂ)) • (1 : BoundedBorelFunction ℝ)) e := by
      rw [_root_.map_sub P.integral, _root_.map_smul P.integral, _root_.map_one P.integral,
        _root_.sub_apply, _root_.smul_apply, one_apply_eq_self, ← expUnitary_def]
    rw [heq_vec, P.norm_sq_integral_apply]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hae_eq] with r hr
    subst hr; simp
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_diff))

end ExpUnitary

/-! ### Araki's Dyson simplex expansional and cocycle semigroup law -/

section ArakiExpansional

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Recursive time-ordered product `e^{i s_0 ξ D} R e^{i s_1 ξ D} ⋯ R e^{i s_n ξ D}` for a tuple
of barycentric weights `s : Fin (n + 1) → ℝ`. -/
def dysonChain (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D) (R : H →L[ℂ] H) (ξ : ℝ) :
    ∀ {n : ℕ}, (Fin (n + 1) → ℝ) → H →L[ℂ] H
  | 0, s => D.expUnitary hD (s 0 * ξ)
  | _ + 1, s =>
      (D.expUnitary hD (s 0 * ξ)).comp (R.comp (dysonChain D hD R ξ (Fin.tail s)))

/-- Base equation for `LinearPMap.dysonChain` at `n = 0`. -/
@[simp, grind =]
theorem dysonChain_zero (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D) (R : H →L[ℂ] H) (ξ : ℝ)
    (s : Fin 1 → ℝ) :
    dysonChain D hD R ξ s = D.expUnitary hD (s 0 * ξ) := (rfl)

/-- Step equation for `LinearPMap.dysonChain` at `n + 1`. -/
@[simp, grind =]
theorem dysonChain_succ (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D) (R : H →L[ℂ] H) (ξ : ℝ)
    {n : ℕ} (s : Fin (n + 2) → ℝ) :
    dysonChain D hD R ξ s =
      (D.expUnitary hD (s 0 * ξ)).comp (R.comp (dysonChain D hD R ξ (Fin.tail s))) := (rfl)

/-- Scaling the weight tuple `s` by `r` in `LinearPMap.dysonChain` scales the time parameter `ξ`
by `r`. -/
theorem dysonChain_smul_weights (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D) (R : H →L[ℂ] H)
    (r ξ : ℝ) :
    ∀ {n : ℕ} (s : Fin (n + 1) → ℝ),
      dysonChain D hD R ξ (fun j ↦ r * s j) = dysonChain D hD R (r * ξ) s
  | 0, s => by
      simp only [dysonChain_zero]
      congr 1; ring
  | n + 1, s => by
      simp only [dysonChain_succ]
      have h0 : r * s 0 * ξ = s 0 * (r * ξ) := by ring
      have htail : (Fin.tail fun j ↦ r * s j) = fun j ↦ r * Fin.tail s j := rfl
      rw [h0, htail, dysonChain_smul_weights D hD R r ξ (Fin.tail s)]

/-- Operator-norm bound `‖dysonChain D hD R ξ s‖ ≤ ‖R‖ ^ n` for any `s : Fin (n + 1) → ℝ`. -/
theorem norm_dysonChain_le (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D) (R : H →L[ℂ] H) (ξ : ℝ) :
    ∀ {n : ℕ} (s : Fin (n + 1) → ℝ), ‖dysonChain D hD R ξ s‖ ≤ ‖R‖ ^ n
  | 0, s => by simpa using norm_expUnitary_le_one D hD (s 0 * ξ)
  | n + 1, s => by
      rw [dysonChain_succ, pow_succ']
      calc
        ‖(D.expUnitary hD (s 0 * ξ)).comp (R.comp (dysonChain D hD R ξ (Fin.tail s)))‖
          ≤ ‖D.expUnitary hD (s 0 * ξ)‖ * ‖R.comp (dysonChain D hD R ξ (Fin.tail s))‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * (‖R‖ * ‖dysonChain D hD R ξ (Fin.tail s)‖) :=
            mul_le_mul (norm_expUnitary_le_one D hD _)
              (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) zero_le_one
        _ ≤ ‖R‖ * ‖R‖ ^ n := by
            rw [one_mul]
            exact mul_le_mul_of_nonneg_left (norm_dysonChain_le D hD R ξ (Fin.tail s))
              (norm_nonneg _)

/-- Joint strong continuity of `(s, ξ) ↦ dysonChain D hD R ξ s x`. -/
theorem continuous_dysonChain_apply (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D)
    (R : H →L[ℂ] H) :
    ∀ {n : ℕ} (x : H),
      Continuous fun p : (Fin (n + 1) → ℝ) × ℝ ↦
        dysonChain D hD R p.2 p.1 x
  | 0, x =>
      (continuous_expUnitary_apply D hD x).comp
        (((continuous_apply (0 : Fin 1)).comp continuous_fst).mul continuous_snd)
  | n + 1, x => by
      have htail : Continuous (fun p : (Fin (n + 2) → ℝ) × ℝ ↦ (Fin.tail p.1, p.2)) :=
        (continuous_pi fun i : Fin (n + 1) ↦
          (continuous_apply i.succ).comp continuous_fst).prodMk continuous_snd
      have hrec : Continuous (fun p : (Fin (n + 2) → ℝ) × ℝ ↦
          R (dysonChain D hD R p.2 (Fin.tail p.1) x)) :=
        R.continuous.comp ((continuous_dysonChain_apply D hD R x).comp htail)
      exact (continuous_expUnitary_prod D hD).comp
        ((((continuous_apply (0 : Fin (n + 2))).comp continuous_fst).mul continuous_snd).prodMk
          hrec)

/-- Barycentric weights `s_0(u) = 1 - ∑ k, u_k`, `s_{k+1}(u) = u_k` associated with a point
`u : EuclideanSpace ℝ (Fin n)` of the full-dimensional simplex. -/
def simplexWeights {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) : Fin (n + 1) → ℝ :=
  Fin.cons (1 - ∑ k : Fin n, u k) (fun k ↦ u k)

/-- Unfolding formula for `LinearPMap.simplexWeights`. -/
theorem simplexWeights_def {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    simplexWeights u = Fin.cons (1 - ∑ k : Fin n, u k) (fun k ↦ u k) := (rfl)

/-- Zeroth barycentric coordinate `s_0(u) = 1 - ∑ k, u_k`. -/
@[simp, grind =]
theorem simplexWeights_zero {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    simplexWeights u 0 = 1 - ∑ k : Fin n, u k := Fin.cons_zero _ _

/-- Successor barycentric coordinate `s_{k+1}(u) = u_k`. -/
@[simp, grind =]
theorem simplexWeights_succ {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    simplexWeights u k.succ = u k := Fin.cons_succ _ _ _

/-- The barycentric coordinates `simplexWeights u` sum to `1`. -/
theorem sum_simplexWeights {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    ∑ j : Fin (n + 1), simplexWeights u j = 1 := by
  rw [Fin.sum_univ_succ]; simp

/-- Vertex permutation equivariance of `LinearPMap.simplexWeights`:
`simplexWeights (TauCeti.simplexMapAmbient σ u) = simplexWeights u ∘ σ.symm`. -/
theorem simplexWeights_simplexMapAmbient {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (u : EuclideanSpace ℝ (Fin n)) :
    simplexWeights (TauCeti.simplexMapAmbient σ u) = simplexWeights u ∘ σ.symm := by
  ext k
  let δ : Fin (n + 1) → (Fin (n + 1) → ℝ) := fun j r ↦ if j = r then 1 else 0
  have hbary := Lagrange.simplexBarycenter_simplexMapAmbient_perm δ σ u
  have heval : ∀ (w : Fin (n + 1) → (Fin (n + 1) → ℝ)) (z : EuclideanSpace ℝ (Fin n)),
      Lagrange.simplexBarycenter w z k = ∑ r : Fin (n + 1), simplexWeights z r * w r k := by
    intro w z
    rw [Lagrange.simplexBarycenter_apply, Fin.sum_univ_succ (n := n)]
    simp
  have h1 := congrFun hbary k
  rw [heval, heval] at h1
  have hlhs : (∑ r : Fin (n + 1),
      simplexWeights (TauCeti.simplexMapAmbient σ u) r * δ r k) =
      simplexWeights (TauCeti.simplexMapAmbient σ u) k := by
    rw [Finset.sum_eq_single k]
    · simp [δ]
    · intro r _ hrk; simp [δ, hrk]
    · simp
  have hrhs : (∑ r : Fin (n + 1),
      simplexWeights u r * (δ ∘ σ) r k) =
      simplexWeights u (σ.symm k) := by
    rw [Finset.sum_eq_single (σ.symm k)]
    · simp [δ]
    · intro r _ hr
      have hne : σ r ≠ k := fun h ↦ hr (σ.symm_apply_eq.mpr h.symm).symm
      simp [δ, hne]
    · simp
  rwa [hlhs, hrhs] at h1

private lemma simplexWeights_insertNth_comp_swap {n : ℕ} (s : ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    let σ : Equiv.Perm (Fin (n + 2)) := Equiv.swap 0 ((0 : Fin (n + 1)).succ)
    let w := simplexWeights (toLp 2 (Fin.insertNth 0 s ((1 - s) • u.ofLp))) ∘ σ
    w 0 = s ∧ Fin.tail w = fun j : Fin (n + 1) ↦ (1 - s) * simplexWeights u j := by
  intro σ w
  refine ⟨?_, ?_⟩
  · change simplexWeights (toLp 2 (Fin.insertNth 0 s ((1 - s) • u.ofLp))) (σ 0) = s
    rw [show σ 0 = (0 : Fin (n + 1)).succ from Equiv.swap_apply_left _ _, simplexWeights_succ]
    exact Fin.insertNth_apply_same (α := fun _ ↦ ℝ) 0 s ((1 - s) • u.ofLp)
  · ext j
    cases j using Fin.cases with
    | zero =>
      change simplexWeights (toLp 2 (Fin.insertNth 0 s ((1 - s) • u.ofLp)))
        (σ (0 : Fin (n + 1)).succ) = (1 - s) * (1 - ∑ k : Fin n, u k)
      rw [show σ (0 : Fin (n + 1)).succ = 0 from Equiv.swap_apply_right _ _, simplexWeights_zero]
      have hsum_ins : ∑ k : Fin (n + 1),
          (toLp 2 (Fin.insertNth 0 s ((1 - s) • u.ofLp)) : EuclideanSpace ℝ (Fin (n + 1))) k =
          s + (1 - s) * ∑ k : Fin n, u k := by
        change ∑ k : Fin (n + 1), Fin.insertNth (α := fun _ ↦ ℝ) 0 s ((1 - s) • u.ofLp) k = _
        rw [Fin.sum_univ_succ]
        have hsucc : ∀ k : Fin n,
            Fin.insertNth (α := fun _ ↦ ℝ) 0 s ((1 - s) • u.ofLp) k.succ =
              (1 - s) * u k := fun k ↦
          Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ) 0 s ((1 - s) • u.ofLp) k
        simp_rw [Fin.insertNth_apply_same, hsucc, ← Finset.mul_sum]
      rw [hsum_ins]; ring
    | succ k =>
      have hk1 : k.succ.succ ≠ (0 : Fin (n + 1)).succ :=
        Fin.succ_inj.not.mpr (Fin.succ_ne_zero k)
      have hσk : σ k.succ.succ = k.succ.succ :=
        Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) hk1
      change simplexWeights (toLp 2 (Fin.insertNth 0 s ((1 - s) • u.ofLp)))
        (σ k.succ.succ) = (1 - s) * u k
      rw [hσk, simplexWeights_succ]
      exact Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ) 0 s ((1 - s) • u.ofLp) k

/-- Continuity of `u ↦ simplexWeights u` on `EuclideanSpace ℝ (Fin n)`. -/
@[fun_prop]
theorem continuous_simplexWeights (n : ℕ) :
    Continuous (simplexWeights (n := n)) := by
  refine continuous_pi fun j ↦ ?_
  cases j using Fin.cases with
  | zero =>
    simp only [simplexWeights_zero]
    have hsum : Continuous (fun u : EuclideanSpace ℝ (Fin n) ↦ ∑ k : Fin n, u k) := by
      have hu : ∀ k : Fin n, Continuous (fun u : EuclideanSpace ℝ (Fin n) ↦ u k) := fun k ↦
        (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous
      fun_prop
    exact continuous_const.sub hsum
  | succ k =>
    simp only [simplexWeights_succ]
    exact (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous

private lemma continuous_dysonSimplexIntegrand (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D)
    (R : H →L[ℂ] H) (n : ℕ) (x : H) :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      dysonChain D hD R p.2 (simplexWeights p.1) x) :=
  (continuous_dysonChain_apply D hD R x).comp
    (((continuous_simplexWeights n).comp continuous_fst).prodMk continuous_snd)

private def arakiExpansionalTermRaw (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D) (R : H →L[ℂ] H)
    (ξ : ℝ) (n : ℕ) (x : H) : H :=
  (I * (ξ : ℂ)) ^ n •
    ∫ u in TauCeti.fullSimplex n, dysonChain D hD R ξ (simplexWeights u) x

private lemma arakiExpansionalTermRaw_def (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D) (R : H →L[ℂ] H)
    (ξ : ℝ) (n : ℕ) (x : H) :
    arakiExpansionalTermRaw D hD R ξ n x =
      (I * (ξ : ℂ)) ^ n •
        ∫ u in TauCeti.fullSimplex n, dysonChain D hD R ξ (simplexWeights u) x := (rfl)

/-- The `n`-th Dyson simplex term `arakiExpansionalTerm D hD R ξ n : H →L[ℂ] H`, defined by strong
Bochner integration over `TauCeti.fullSimplex n`:
`x ↦ (i ξ)^n • ∫ u in fullSimplex n, e^{i s_0(u) ξ D} R ⋯ R e^{i s_n(u) ξ D} x`. -/
def arakiExpansionalTerm (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D) (R : H →L[ℂ] H)
    (ξ : ℝ) (n : ℕ) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := arakiExpansionalTermRaw D hD R ξ n
      map_add' := fun x y ↦ by
        rw [arakiExpansionalTermRaw_def, arakiExpansionalTermRaw_def, arakiExpansionalTermRaw_def]
        have hadd : (fun u : EuclideanSpace ℝ (Fin n) ↦
            dysonChain D hD R ξ (simplexWeights u) (x + y)) =
            fun u ↦ dysonChain D hD R ξ (simplexWeights u) x +
              dysonChain D hD R ξ (simplexWeights u) y :=
          funext fun u ↦ ContinuousLinearMap.map_add _ x y
        have hcx : Continuous (fun u : EuclideanSpace ℝ (Fin n) ↦
            dysonChain D hD R ξ (simplexWeights u) x) :=
          (continuous_dysonSimplexIntegrand D hD R n x).comp (continuous_id.prodMk continuous_const)
        have hcy : Continuous (fun u : EuclideanSpace ℝ (Fin n) ↦
            dysonChain D hD R ξ (simplexWeights u) y) :=
          (continuous_dysonSimplexIntegrand D hD R n y).comp (continuous_id.prodMk continuous_const)
        rw [hadd, integral_add
          (hcx.continuousOn.integrableOn_compact (TauCeti.isCompact_fullSimplex n)).integrable
          (hcy.continuousOn.integrableOn_compact (TauCeti.isCompact_fullSimplex n)).integrable,
          smul_add]
      map_smul' := fun c x ↦ by
        rw [arakiExpansionalTermRaw_def, arakiExpansionalTermRaw_def]
        have hsmul : (fun u : EuclideanSpace ℝ (Fin n) ↦
            dysonChain D hD R ξ (simplexWeights u) (c • x)) =
            fun u ↦ c • dysonChain D hD R ξ (simplexWeights u) x :=
          funext fun u ↦ ContinuousLinearMap.map_smul _ c x
        rw [hsmul, integral_smul, smul_comm]; rfl }
    ((|ξ| * ‖R‖) ^ n / (n.factorial : ℝ)) fun x ↦ by
      change ‖arakiExpansionalTermRaw D hD R ξ n x‖ ≤ _
      rw [arakiExpansionalTermRaw_def]
      rw [norm_smul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, div_mul_eq_mul_div, mul_pow, mul_assoc]
      have hvol : (∫ u in TauCeti.fullSimplex n,
          ‖dysonChain D hD R ξ (simplexWeights u) x‖) ≤
          (n.factorial : ℝ)⁻¹ * (‖R‖ ^ n * ‖x‖) := by
        have hb : ∀ u ∈ TauCeti.fullSimplex n,
            ‖dysonChain D hD R ξ (simplexWeights u) x‖ ≤ ‖R‖ ^ n * ‖x‖ := fun u _ ↦
          (ContinuousLinearMap.le_opNorm _ x).trans
            (mul_le_mul_of_nonneg_right (norm_dysonChain_le D hD R ξ _) (norm_nonneg x))
        calc
          (∫ u in TauCeti.fullSimplex n, ‖dysonChain D hD R ξ (simplexWeights u) x‖)
            ≤ volume.real (TauCeti.fullSimplex n) * (‖R‖ ^ n * ‖x‖) := by
                have := norm_setIntegral_le_of_norm_le_const (μ := volume)
                  (TauCeti.isCompact_fullSimplex n).measure_lt_top
                  (f := fun u ↦ ‖dysonChain D hD R ξ (simplexWeights u) x‖)
                  (fun u hu ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hb u hu)
                rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at this
                linarith
          _ = (n.factorial : ℝ)⁻¹ * (‖R‖ ^ n * ‖x‖) := by
                rw [TauCeti.volume_real_fullSimplex]
      calc
        |ξ| ^ n * ‖∫ u in TauCeti.fullSimplex n, dysonChain D hD R ξ (simplexWeights u) x‖
          ≤ |ξ| ^ n * ∫ u in TauCeti.fullSimplex n,
              ‖dysonChain D hD R ξ (simplexWeights u) x‖ :=
            mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
        _ ≤ |ξ| ^ n * ((n.factorial : ℝ)⁻¹ * (‖R‖ ^ n * ‖x‖)) :=
            mul_le_mul_of_nonneg_left hvol (by positivity)
        _ = |ξ| ^ n * (‖R‖ ^ n * ‖x‖) / (n.factorial : ℝ) := by ring

/-- Pointwise integral formula for `LinearPMap.arakiExpansionalTerm`. -/
@[simp, grind =]
theorem arakiExpansionalTerm_apply (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D) (R : H →L[ℂ] H)
    (ξ : ℝ) (n : ℕ) (x : H) :
    arakiExpansionalTerm D hD R ξ n x =
      (I * (ξ : ℂ)) ^ n •
        ∫ u in TauCeti.fullSimplex n, dysonChain D hD R ξ (simplexWeights u) x := (rfl)

private lemma arakiExpansionalTerm_def (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D) (R : H →L[ℂ] H)
    (ξ : ℝ) (n : ℕ) :
    ⇑(arakiExpansionalTerm D hD R ξ n) = arakiExpansionalTermRaw D hD R ξ n := (rfl)

/-- At `n = 0`, `arakiExpansionalTerm` recovers `expUnitary D hD ξ`. -/
@[simp]
theorem arakiExpansionalTerm_zero (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D) (R : H →L[ℂ] H)
    (ξ : ℝ) :
    arakiExpansionalTerm D hD R ξ 0 = D.expUnitary hD ξ := by
  ext x
  rw [arakiExpansionalTerm_apply, pow_zero, one_smul]
  have hconst : ∀ u : EuclideanSpace ℝ (Fin 0),
      dysonChain D hD R ξ (simplexWeights u) x = D.expUnitary hD ξ x := fun u ↦ by
    simp
  simp_rw [hconst]
  rw [setIntegral_const, TauCeti.volume_real_fullSimplex 0]; simp

/-- At `ξ = 0`, `arakiExpansionalTerm D hD R 0 (n + 1) = 0`. -/
@[simp]
theorem arakiExpansionalTerm_zero_xi_succ (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D)
    (R : H →L[ℂ] H) (n : ℕ) :
    arakiExpansionalTerm D hD R 0 (n + 1) = 0 := by
  ext x; simp [arakiExpansionalTerm_apply]

/-- At `R = 0`, `arakiExpansionalTerm D hD 0 ξ (n + 1) = 0`. -/
@[simp]
theorem arakiExpansionalTerm_zero_right_succ (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D)
    (ξ : ℝ) (n : ℕ) :
    arakiExpansionalTerm D hD 0 ξ (n + 1) = 0 := by
  ext x; simp [arakiExpansionalTerm_apply]

/-- Sharp simplex operator norm bound `‖arakiExpansionalTerm D hD R ξ n‖ ≤ (|ξ| * ‖R‖)^n / n!`. -/
theorem norm_arakiExpansionalTerm_le (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D) (R : H →L[ℂ] H)
    (ξ : ℝ) (n : ℕ) :
    ‖arakiExpansionalTerm D hD R ξ n‖ ≤ (|ξ| * ‖R‖) ^ n / (n.factorial : ℝ) :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- Strong continuity of `ξ ↦ arakiExpansionalTerm D hD R ξ n x`. -/
@[fun_prop]
theorem continuous_arakiExpansionalTerm_apply (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D)
    (R : H →L[ℂ] H) (n : ℕ) (x : H) :
    Continuous (fun ξ : ℝ ↦ arakiExpansionalTerm D hD R ξ n x) := by
  simp_rw [arakiExpansionalTerm_apply]
  refine Continuous.smul (by fun_prop) ?_
  rw [continuous_iff_continuousAt]
  intro ξ₀
  have hcont_prod := continuous_dysonSimplexIntegrand D hD R n x
  refine tendsto_integral_filter_of_dominated_convergence
    (bound := fun _ ↦ ‖R‖ ^ n * ‖x‖)
    (Eventually.of_forall fun ξ ↦
      ((hcont_prod.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable).restrict)
    (Eventually.of_forall fun ξ ↦ (ae_restrict_mem
      (TauCeti.isClosed_fullSimplex n).measurableSet).mono fun u _ ↦
        (ContinuousLinearMap.le_opNorm _ x).trans
          (mul_le_mul_of_nonneg_right (norm_dysonChain_le D hD R ξ _) (norm_nonneg x)))
    (integrableOn_const (TauCeti.isCompact_fullSimplex n).measure_ne_top).integrable
    (Eventually.of_forall fun u ↦
      (hcont_prod.comp (continuous_const.prodMk continuous_id)).tendsto ξ₀)

/-- Unit-interval Volterra step recurrence for `arakiExpansionalTerm`:
`E_{n+1}(ξ) x = (i ξ) • ∫ r in Icc 0 1, e^{i (1 - r) ξ D} (R (E_n(r ξ) x))`. -/
theorem arakiExpansionalTerm_succ_eq_integral_Icc (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D)
    (R : H →L[ℂ] H) (ξ : ℝ) (n : ℕ) (x : H) :
    arakiExpansionalTerm D hD R ξ (n + 1) x =
      (I * (ξ : ℂ)) • ∫ r in Icc (0 : ℝ) 1,
        D.expUnitary hD ((1 - r) * ξ) (R (arakiExpansionalTerm D hD R (r * ξ) n x)) := by
  rw [arakiExpansionalTerm_apply]
  have hp : (I * (ξ : ℂ)) ^ (n + 1) = (I * (ξ : ℂ)) * (I * (ξ : ℂ)) ^ n := pow_succ' _ n
  rw [hp, mul_smul, ← integral_smul]
  congr 1
  let σ : Equiv.Perm (Fin (n + 2)) := Equiv.swap 0 ((0 : Fin (n + 1)).succ)
  have hperm := (TauCeti.simplexMapAmbient σ).setIntegral_comp_of_image_eq volume
    (TauCeti.isCompact_fullSimplex (n + 1)).measure_lt_top.ne
    (TauCeti.image_simplexMapAmbient_perm σ)
    (fun u ↦ (I * (ξ : ℂ)) ^ n • dysonChain D hD R ξ (simplexWeights u) x)
  rw [← hperm]
  have hw (u : EuclideanSpace ℝ (Fin (n + 1))) :
      simplexWeights (TauCeti.simplexMapAmbient σ u) = simplexWeights u ∘ σ := by
    simpa [σ, Equiv.swap_inv] using simplexWeights_simplexMapAmbient σ u
  simp_rw [hw]
  set F : EuclideanSpace ℝ (Fin (n + 1)) → H :=
    fun u ↦ (I * (ξ : ℂ)) ^ n • dysonChain D hD R ξ (simplexWeights u ∘ σ) x
  have hint : IntegrableOn F (TauCeti.fullSimplex (n + 1)) := by
    have hcont : Continuous F :=
      continuous_const.smul ((continuous_dysonChain_apply D hD R x).comp
        ((continuous_pi fun j ↦ (continuous_apply (σ j)).comp
          (continuous_simplexWeights (n + 1))).prodMk continuous_const))
    exact hcont.continuousOn.integrableOn_compact (TauCeti.isCompact_fullSimplex (n + 1))
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
  set Γ := e.symm.trans (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ))
  have hΓ : MeasurePreserving Γ :=
    (PiLp.volume_preserving_toLp _).comp
      (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm
  have hΓ_app (q : ℝ × (Fin n → ℝ)) :
      Γ q = toLp 2 (Fin.insertNth 0 q.1 q.2) := by
    simp [Γ, e, MeasurableEquiv.piFinSuccAbove_symm_apply]
  set S : Set (ℝ × (Fin n → ℝ)) := Γ ⁻¹' TauCeti.fullSimplex (n + 1)
  have hSm : MeasurableSet S :=
    (TauCeti.isClosed_fullSimplex (n + 1)).measurableSet.preimage Γ.measurable
  have hintS : IntegrableOn (fun q ↦ F (Γ q)) S :=
    (hΓ.integrableOn_comp_preimage Γ.measurableEmbedding).2 hint
  have hmemS (s : ℝ) (y : Fin n → ℝ) :
      (s, y) ∈ S ↔ s ∈ Icc (0 : ℝ) 1 ∧ (∀ k, 0 ≤ y k) ∧ ∑ k, y k ≤ 1 - s := by
    rw [Set.mem_preimage, hΓ_app, TauCeti.toLp_insertNth_mem_fullSimplex_iff,
      TauCeti.mem_coordinateSimplex, Set.mem_Icc, Set.mem_Icc]
    constructor
    · rintro ⟨⟨hy0, hy1⟩, h1, h2⟩
      have hsum0 : 0 ≤ ∑ k, y k := Finset.sum_nonneg fun k _ ↦ hy0 k
      exact ⟨⟨h1, by linarith⟩, hy0, by linarith⟩
    · rintro ⟨⟨hs0, hs1⟩, hy0, hys⟩
      exact ⟨⟨hy0, by linarith⟩, hs0, by linarith⟩
  have hsub1 : ∫ s in Icc (0 : ℝ) 1,
        D.expUnitary hD (s * ξ) (R (arakiExpansionalTerm D hD R ((1 - s) * ξ) n x)) =
      ∫ r in Icc (0 : ℝ) 1,
        D.expUnitary hD ((1 - r) * ξ) (R (arakiExpansionalTerm D hD R (r * ξ) n x)) := by
    rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le zero_le_one]
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun r : ℝ ↦ D.expUnitary hD ((1 - r) * ξ) (R (arakiExpansionalTerm D hD R (r * ξ) n x)))
      1 (a := 0) (b := 1)
    rw [sub_self, sub_zero] at hcomp
    simpa [sub_sub_cancel] using hcomp
  rw [← hsub1]
  calc
    ∫ u in TauCeti.fullSimplex (n + 1), F u
      = ∫ q in S, F (Γ q) := (hΓ.setIntegral_preimage_emb Γ.measurableEmbedding F _).symm
    _ = ∫ q, S.indicator (fun q ↦ F (Γ q)) q := (integral_indicator hSm).symm
    _ = ∫ s, ∫ y, S.indicator (fun q ↦ F (Γ q)) (s, y) :=
          integral_prod _ ((integrable_indicator_iff hSm).2 hintS)
    _ = ∫ s in Ico (0 : ℝ) 1, ∫ y, S.indicator (fun q ↦ F (Γ q)) (s, y) := by
          rw [← integral_Icc_eq_integral_Ico, ← integral_indicator measurableSet_Icc]
          congr 1 with s
          by_cases hs : s ∈ Icc (0 : ℝ) 1
          · rw [indicator_of_mem hs]
          · rw [indicator_of_notMem hs]
            exact integral_eq_zero_of_ae (Eventually.of_forall fun y ↦
              indicator_of_notMem (fun h ↦ hs ((hmemS s y).1 h).1) _)
    _ = ∫ s in Ico (0 : ℝ) 1,
          D.expUnitary hD (s * ξ) (R (arakiExpansionalTerm D hD R ((1 - s) * ξ) n x)) := by
          refine setIntegral_congr_fun measurableSet_Ico fun s hs ↦ ?_
          set r : ℝ := 1 - s
          have hr_pos : 0 < r := sub_pos.mpr hs.2
          have hs_nonneg : 0 ≤ s := hs.1
          have hind_eq : (fun y : Fin n → ℝ ↦ S.indicator (fun q ↦ F (Γ q)) (s, y)) =
              (r • TauCeti.coordinateSimplex (Fin n)).indicator (fun y ↦ F (Γ (s, y))) := by
            ext y
            have hiff : (s, y) ∈ S ↔ y ∈ r • TauCeti.coordinateSimplex (Fin n) := by
              rw [hmemS, Set.mem_smul_set_iff_inv_smul_mem₀ hr_pos.ne',
                TauCeti.mem_coordinateSimplex]
              simp only [Set.mem_Icc, hs_nonneg, hs.2.le, and_self, true_and, Pi.smul_apply,
                smul_eq_mul, ← Finset.mul_sum]
              constructor
              · rintro ⟨hy0, hyr⟩
                refine ⟨fun k ↦ mul_nonneg (inv_nonneg.2 hr_pos.le) (hy0 k), ?_⟩
                rwa [inv_mul_le_iff₀ hr_pos, mul_one]
              · rintro ⟨hy0, hyr⟩
                refine ⟨fun k ↦ ?_, ?_⟩
                · have := mul_nonneg hr_pos.le (hy0 k)
                  rwa [← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul] at this
                · rwa [inv_mul_le_iff₀ hr_pos, mul_one] at hyr
            by_cases h : (s, y) ∈ S
            · rw [indicator_of_mem h, indicator_of_mem (hiff.mp h)]
            · rw [indicator_of_notMem h, indicator_of_notMem (mt hiff.mpr h)]
          have hmeas_r : MeasurableSet (r • TauCeti.coordinateSimplex (Fin n)) := by
            have hpre : r • TauCeti.coordinateSimplex (Fin n) =
                (fun y : Fin n → ℝ ↦ r⁻¹ • y) ⁻¹' TauCeti.coordinateSimplex (Fin n) := by
              ext y; exact Set.mem_smul_set_iff_inv_smul_mem₀ hr_pos.ne' _ _
            rw [hpre]
            exact (TauCeti.isClosed_coordinateSimplex (Fin n)).measurableSet.preimage
              ((continuous_const (y := r⁻¹)).smul continuous_id).measurable
          rw [hind_eq, integral_indicator hmeas_r]
          have hscale := Measure.setIntegral_comp_smul_of_pos (μ := volume)
            (f := fun y : Fin n → ℝ ↦ F (Γ (s, y)))
            (s := TauCeti.coordinateSimplex (Fin n)) (R := r) hr_pos
          have hdim : Module.finrank ℝ (Fin n → ℝ) = n := by simp
          rw [hdim] at hscale
          rw [show (∫ y in r • TauCeti.coordinateSimplex (Fin n), F (Γ (s, y))) =
            r ^ n • ∫ z in TauCeti.coordinateSimplex (Fin n), F (Γ (s, r • z)) by
              have := congrArg ((r ^ n) • ·) hscale
              simpa [smul_smul, mul_inv_cancel₀ (pow_ne_zero n hr_pos.ne')] using this.symm,
            TauCeti.setIntegral_coordinateSimplex_eq_fullSimplex]
          have hpoint (u : EuclideanSpace ℝ (Fin n)) :
              F (Γ (s, r • u.ofLp)) =
                (I * (ξ : ℂ)) ^ n •
                  ((D.expUnitary hD (s * ξ)).comp R)
                    (dysonChain D hD R (r * ξ) (simplexWeights u) x) := by
            dsimp only [F, r]
            rw [hΓ_app, dysonChain_succ]
            obtain ⟨hw0, hwtail⟩ := simplexWeights_insertNth_comp_swap s u
            rw [hw0, hwtail, dysonChain_smul_weights]; rfl
          have hcx : Continuous (fun u : EuclideanSpace ℝ (Fin n) ↦
              dysonChain D hD R (r * ξ) (simplexWeights u) x) :=
            (continuous_dysonSimplexIntegrand D hD R n x).comp
              (continuous_id.prodMk continuous_const)
          simp_rw [hpoint]
          rw [integral_smul,
            ContinuousLinearMap.integral_comp_comm ((D.expUnitary hD (s * ξ)).comp R)
              (hcx.continuousOn.integrableOn_compact (TauCeti.isCompact_fullSimplex n)).integrable,
            arakiExpansionalTerm_apply, ContinuousLinearMap.map_smul,
            ContinuousLinearMap.map_smul, ContinuousLinearMap.comp_apply,
            ← Complex.coe_smul, smul_smul]
          congr 1
          push_cast; rw [mul_pow, mul_pow, mul_pow]; ring
    _ = ∫ s in Icc (0 : ℝ) 1,
          D.expUnitary hD (s * ξ) (R (arakiExpansionalTerm D hD R ((1 - s) * ξ) n x)) :=
          integral_Icc_eq_integral_Ico.symm

/-- Interval Volterra recurrence for `arakiExpansionalTerm`:
`E_{n+1}(ξ) x = I • ∫ σ in 0..ξ, e^{i (ξ - σ) D} (R (E_n(σ) x))`. -/
theorem arakiExpansionalTerm_succ_eq_intervalIntegral (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D)
    (R : H →L[ℂ] H) (ξ : ℝ) (n : ℕ) (x : H) :
    arakiExpansionalTerm D hD R ξ (n + 1) x =
      I • ∫ σ in (0 : ℝ)..ξ,
        D.expUnitary hD (ξ - σ) (R (arakiExpansionalTerm D hD R σ n x)) := by
  rw [arakiExpansionalTerm_succ_eq_integral_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hsub : ∀ r : ℝ, (1 - r) * ξ = ξ - r * ξ := fun r ↦ by ring
  simp_rw [hsub]
  have hmul := intervalIntegral.smul_integral_comp_mul_right
    (fun σ : ℝ ↦ D.expUnitary hD (ξ - σ) (R (arakiExpansionalTerm D hD R σ n x)))
    ξ (a := (0 : ℝ)) (b := 1)
  rw [zero_mul, one_mul] at hmul
  rw [mul_smul, Complex.coe_smul, hmul]

/-- **Araki's Dyson expansional** `arakiExpansional D hD R t ξ : H →L[ℂ] H` (`e^{i ξ (D + t R)}`),
defined as the operator-norm series `∑' n : ℕ, t ^ n • arakiExpansionalTerm D hD R ξ n`. -/
def arakiExpansional (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D) (R : H →L[ℂ] H)
    (t ξ : ℝ) : H →L[ℂ] H :=
  ∑' n : ℕ, t ^ n • arakiExpansionalTerm D hD R ξ n

/-- Unfolding formula for `LinearPMap.arakiExpansional`. -/
theorem arakiExpansional_def (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D) (R : H →L[ℂ] H)
    (t ξ : ℝ) :
    arakiExpansional D hD R t ξ = ∑' n : ℕ, t ^ n • arakiExpansionalTerm D hD R ξ n := (rfl)

/-- Absolute operator-norm summability of the Dyson series
`∑' n, ‖t ^ n • arakiExpansionalTerm D hD R ξ n‖`. -/
theorem summable_norm_arakiExpansionalTerm (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D)
    (R : H →L[ℂ] H) (t ξ : ℝ) :
    Summable (fun n : ℕ ↦ ‖t ^ n • arakiExpansionalTerm D hD R ξ n‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (Real.summable_pow_div_factorial (|t| * |ξ| * ‖R‖))
  rw [norm_smul, Real.norm_eq_abs, abs_pow]
  calc
    |t| ^ n * ‖arakiExpansionalTerm D hD R ξ n‖
      ≤ |t| ^ n * ((|ξ| * ‖R‖) ^ n / (n.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left (norm_arakiExpansionalTerm_le D hD R ξ n) (by positivity)
    _ = (|t| * |ξ| * ‖R‖) ^ n / (n.factorial : ℝ) := by
        simp_rw [mul_pow]; ring

/-- Operator-norm summability of the Dyson series `∑' n, t ^ n • arakiExpansionalTerm D hD R ξ n`
in `H →L[ℂ] H`. -/
theorem summable_arakiExpansionalTerm (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D)
    (R : H →L[ℂ] H) (t ξ : ℝ) :
    Summable (fun n : ℕ ↦ t ^ n • arakiExpansionalTerm D hD R ξ n) :=
  .of_norm (summable_norm_arakiExpansionalTerm D hD R t ξ)

/-- Operator-norm `HasSum` expansion of `LinearPMap.arakiExpansional`. -/
theorem hasSum_arakiExpansionalTerm (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D)
    (R : H →L[ℂ] H) (t ξ : ℝ) :
    HasSum (fun n : ℕ ↦ t ^ n • arakiExpansionalTerm D hD R ξ n)
      (arakiExpansional D hD R t ξ) :=
  arakiExpansional_def D hD R t ξ ▸ (summable_arakiExpansionalTerm D hD R t ξ).hasSum

/-- Pointwise series evaluation of `LinearPMap.arakiExpansional`. -/
theorem arakiExpansional_apply (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D) (R : H →L[ℂ] H)
    (t ξ : ℝ) (x : H) :
    arakiExpansional D hD R t ξ x =
      ∑' n : ℕ, t ^ n • arakiExpansionalTerm D hD R ξ n x :=
  ((hasSum_arakiExpansionalTerm D hD R t ξ).mapL
    (ContinuousLinearMap.apply ℂ H x)).tsum_eq.symm

/-- At `t = 0`, `arakiExpansional D hD R 0 ξ` reduces to the unperturbed unitary `e^{i ξ D}`. -/
@[simp, grind =]
theorem arakiExpansional_zero_t (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D) (R : H →L[ℂ] H)
    (ξ : ℝ) :
    arakiExpansional D hD R 0 ξ = D.expUnitary hD ξ := by
  rw [arakiExpansional_def, tsum_eq_single 0]
  · simp
  · intro n hn
    rw [zero_pow hn, zero_smul]

/-- At `ξ = 0`, `arakiExpansional D hD R t 0` is the identity operator `1`. -/
@[simp, grind =]
theorem arakiExpansional_zero_xi (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D) (R : H →L[ℂ] H)
    (t : ℝ) :
    arakiExpansional D hD R t 0 = 1 := by
  rw [arakiExpansional_def, tsum_eq_single 0]
  · simp
  · intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    simp

/-- At `R = 0`, `arakiExpansional D hD 0 t ξ` reduces to the unperturbed unitary `e^{i ξ D}`. -/
@[simp, grind =]
theorem arakiExpansional_zero_right (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D) (t ξ : ℝ) :
    arakiExpansional D hD 0 t ξ = D.expUnitary hD ξ := by
  rw [arakiExpansional_def, tsum_eq_single 0]
  · simp
  · intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    simp

/-- Exponential operator-norm bound `‖arakiExpansional D hD R t ξ‖ ≤ exp(|t| * |ξ| * ‖R‖)`. -/
theorem norm_arakiExpansional_le (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D) (R : H →L[ℂ] H)
    (t ξ : ℝ) :
    ‖arakiExpansional D hD R t ξ‖ ≤ Real.exp (|t| * |ξ| * ‖R‖) := by
  rw [arakiExpansional_def]
  calc
    ‖∑' n : ℕ, t ^ n • arakiExpansionalTerm D hD R ξ n‖
      ≤ ∑' n : ℕ, ‖t ^ n • arakiExpansionalTerm D hD R ξ n‖ :=
        norm_tsum_le_tsum_norm (summable_norm_arakiExpansionalTerm D hD R t ξ)
    _ ≤ ∑' n : ℕ, (|t| * |ξ| * ‖R‖) ^ n / (n.factorial : ℝ) := by
        refine Summable.tsum_le_tsum (fun n ↦ ?_)
          (summable_norm_arakiExpansionalTerm D hD R t ξ)
          (Real.summable_pow_div_factorial (|t| * |ξ| * ‖R‖))
        rw [norm_smul, Real.norm_eq_abs, abs_pow]
        calc
          |t| ^ n * ‖arakiExpansionalTerm D hD R ξ n‖
            ≤ |t| ^ n * ((|ξ| * ‖R‖) ^ n / (n.factorial : ℝ)) :=
              mul_le_mul_of_nonneg_left (norm_arakiExpansionalTerm_le D hD R ξ n) (by positivity)
          _ = (|t| * |ξ| * ‖R‖) ^ n / (n.factorial : ℝ) := by
              simp_rw [mul_pow]; ring
    _ = Real.exp (|t| * |ξ| * ‖R‖) := by
        rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

/-- Strong continuity of `ξ ↦ arakiExpansional D hD R t ξ x` on `ℝ`. -/
@[fun_prop]
theorem continuous_arakiExpansional_apply (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D)
    (R : H →L[ℂ] H) (t : ℝ) (x : H) :
    Continuous (fun ξ : ℝ ↦ arakiExpansional D hD R t ξ x) := by
  rw [continuous_iff_continuousAt]
  intro ξ₀
  simp_rw [arakiExpansional_apply]
  set B : ℝ := |ξ₀| + 1
  have hB_pos : 0 < B := by positivity
  have hmem : ξ₀ ∈ Metric.ball (0 : ℝ) B := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
    linarith
  refine (continuousOn_tsum
    (f := fun n (ξ : ℝ) ↦ t ^ n • arakiExpansionalTerm D hD R ξ n x)
    (s := Metric.ball (0 : ℝ) B)
    (u := fun n : ℕ ↦ (|t| * B * ‖R‖) ^ n / (n.factorial : ℝ) * ‖x‖)
    (fun n ↦ (continuous_const.smul
      (continuous_arakiExpansionalTerm_apply D hD R n x)).continuousOn)
    ((Real.summable_pow_div_factorial (|t| * B * ‖R‖)).mul_right ‖x‖)
    fun n ξ hξ ↦ ?_).continuousAt (Metric.isOpen_ball.mem_nhds hmem)
  have hξ_le : |ξ| ≤ B := by
    have hlt := Metric.mem_ball.mp hξ
    rw [dist_zero_right, Real.norm_eq_abs] at hlt
    exact hlt.le
  rw [norm_smul, Real.norm_eq_abs, abs_pow]
  calc
    |t| ^ n * ‖arakiExpansionalTerm D hD R ξ n x‖
      ≤ |t| ^ n * (((|ξ| * ‖R‖) ^ n / (n.factorial : ℝ)) * ‖x‖) := by
        gcongr
        exact (ContinuousLinearMap.le_opNorm _ x).trans
          (mul_le_mul_of_nonneg_right (norm_arakiExpansionalTerm_le D hD R ξ n)
            (norm_nonneg x))
    _ ≤ |t| ^ n * (((B * ‖R‖) ^ n / (n.factorial : ℝ)) * ‖x‖) := by gcongr
    _ = (|t| * B * ‖R‖) ^ n / (n.factorial : ℝ) * ‖x‖ := by
        simp_rw [mul_pow]; ring

/-- **Duhamel Volterra equation** for Araki's Dyson expansional:
`arakiExpansional D hD R t ξ x` equals
`e^{i ξ D} x + (I * t) • ∫ σ in 0..ξ, e^{i (ξ - σ) D} (R (arakiExpansional D hD R t σ x))`. -/
theorem arakiExpansional_eq_add_intervalIntegral (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D)
    (R : H →L[ℂ] H) (t ξ : ℝ) (x : H) :
    arakiExpansional D hD R t ξ x =
      D.expUnitary hD ξ x + (I * (t : ℂ)) • ∫ σ in (0 : ℝ)..ξ,
        D.expUnitary hD (ξ - σ) (R (arakiExpansional D hD R t σ x)) := by
  rw [arakiExpansional_apply]
  have hsum : Summable (fun n : ℕ ↦ t ^ n • arakiExpansionalTerm D hD R ξ n x) :=
    (summable_arakiExpansionalTerm D hD R t ξ).mapL (ContinuousLinearMap.apply ℂ H x)
  rw [hsum.tsum_eq_zero_add]
  simp only [pow_zero, one_smul, arakiExpansionalTerm_zero]
  congr 1
  have hint_hasSum :
      HasSum (fun n : ℕ ↦ ∫ r in Icc (0 : ℝ) 1,
          t ^ n • D.expUnitary hD ((1 - r) * ξ)
            (R (arakiExpansionalTerm D hD R (r * ξ) n x)))
        (∫ r in Icc (0 : ℝ) 1,
          D.expUnitary hD ((1 - r) * ξ) (R (arakiExpansional D hD R t (r * ξ) x))) := by
    let g : ℕ → ℝ → H := fun n r ↦
      t ^ n • D.expUnitary hD ((1 - r) * ξ) (R (arakiExpansionalTerm D hD R (r * ξ) n x))
    have hg_cont : ∀ n, Continuous (g n) := fun n ↦
      continuous_const.smul ((continuous_expUnitary_prod D hD).comp
        (((continuous_const.sub continuous_id).mul continuous_const).prodMk
          (R.continuous.comp ((continuous_arakiExpansionalTerm_apply D hD R n x).comp
            (continuous_id.mul continuous_const)))))
    have hg_bound : ∀ n, ∀ r ∈ Icc (0 : ℝ) 1,
        ‖g n r‖ ≤ (|t| * |ξ| * ‖R‖) ^ n / (n.factorial : ℝ) * (‖R‖ * ‖x‖) := fun n r hr ↦ by
      have hr_abs : |r| ≤ 1 := by rw [abs_of_nonneg hr.1]; exact hr.2
      dsimp only [g]
      rw [norm_smul, Real.norm_eq_abs, abs_pow, norm_expUnitary_apply]
      calc
        |t| ^ n * ‖R (arakiExpansionalTerm D hD R (r * ξ) n x)‖
          ≤ |t| ^ n * (‖R‖ * (((|r * ξ| * ‖R‖) ^ n / (n.factorial : ℝ)) * ‖x‖)) := by
              gcongr
              exact (R.le_opNorm _).trans (mul_le_mul_of_nonneg_left
                ((ContinuousLinearMap.le_opNorm _ x).trans
                  (mul_le_mul_of_nonneg_right (norm_arakiExpansionalTerm_le D hD R _ n)
                    (norm_nonneg x))) (norm_nonneg R))
        _ ≤ |t| ^ n * (‖R‖ * (((1 * |ξ| * ‖R‖) ^ n / (n.factorial : ℝ)) * ‖x‖)) := by
              rw [abs_mul]; gcongr
        _ = (|t| * |ξ| * ‖R‖) ^ n / (n.factorial : ℝ) * (‖R‖ * ‖x‖) := by
              rw [one_mul]; simp_rw [mul_pow]; ring
    have hhasSum : ∀ r ∈ Icc (0 : ℝ) 1,
        HasSum (fun n ↦ g n r)
          (D.expUnitary hD ((1 - r) * ξ) (R (arakiExpansional D hD R t (r * ξ) x))) := fun r _ ↦ by
      have hs := ((hasSum_arakiExpansionalTerm D hD R t (r * ξ)).mapL
        (ContinuousLinearMap.apply ℂ H x)).mapL ((D.expUnitary hD ((1 - r) * ξ)).comp R)
      exact hs.congr_fun fun n ↦ by simp [g]
    exact hasSum_integral_of_dominated_convergence
      (fun n _ ↦ (|t| * |ξ| * ‖R‖) ^ n / (n.factorial : ℝ) * (‖R‖ * ‖x‖))
      (fun n ↦ (hg_cont n).aestronglyMeasurable.restrict)
      (fun n ↦ (ae_restrict_mem measurableSet_Icc).mono (hg_bound n))
      (Eventually.of_forall fun _ ↦
        (Real.summable_pow_div_factorial (|t| * |ξ| * ‖R‖)).mul_right _)
      continuous_const.integrableOn_Icc
      ((ae_restrict_mem measurableSet_Icc).mono hhasSum)
  have hmul := intervalIntegral.smul_integral_comp_mul_right
    (fun σ : ℝ ↦ D.expUnitary hD (ξ - σ) (R (arakiExpansional D hD R t σ x)))
    ξ (a := (0 : ℝ)) (b := 1)
  rw [zero_mul, one_mul] at hmul
  have hsub : ∀ r : ℝ, ξ - r * ξ = (1 - r) * ξ := fun r ↦ by ring
  simp_rw [hsub] at hmul
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc] at hmul
  have hrhs : (I * (t : ℂ)) • (∫ σ in (0 : ℝ)..ξ,
        D.expUnitary hD (ξ - σ) (R (arakiExpansional D hD R t σ x))) =
      (I * (t : ℂ) * (ξ : ℂ)) • ∫ r in Icc (0 : ℝ) 1,
        D.expUnitary hD ((1 - r) * ξ) (R (arakiExpansional D hD R t (r * ξ) x)) := by
    rw [← hmul, ← Complex.coe_smul, smul_smul]
  rw [hrhs, (hint_hasSum.const_smul (I * (t : ℂ) * (ξ : ℂ))).tsum_eq.symm]
  refine tsum_congr fun n ↦ ?_
  rw [arakiExpansionalTerm_succ_eq_integral_Icc, integral_smul, ← Complex.coe_smul,
    ← Complex.coe_smul, smul_smul, smul_smul]
  congr 1; push_cast; rw [pow_succ']; ring

private lemma eq_zero_of_volterra_bound {E : Type*} [NormedAddCommGroup E] {K : ℝ} (hK : 0 ≤ K)
    {Δ : ℝ → E} (hΔ_cont : Continuous Δ)
    (hΔ : ∀ ξ : ℝ, ‖Δ ξ‖ ≤ K * |∫ σ in (0 : ℝ)..ξ, ‖Δ σ‖|) :
    ∀ ξ : ℝ, Δ ξ = 0 := by
  intro ξ₀
  let g : ℝ → ℝ := fun r ↦ max ‖Δ r‖ ‖Δ (-r)‖
  have hg_cont : Continuous g := hΔ_cont.norm.max (hΔ_cont.comp continuous_neg).norm
  have hg_vol : ∀ {r : ℝ}, 0 ≤ r → g r ≤ K * ∫ u in (0 : ℝ)..r, g u := fun {r} hr ↦ by
    refine max_le ?_ ?_
    · have habs : |∫ u in (0 : ℝ)..r, ‖Δ u‖| = ∫ u in (0 : ℝ)..r, ‖Δ u‖ :=
        abs_of_nonneg (intervalIntegral.integral_nonneg hr fun _ _ ↦ norm_nonneg _)
      refine (habs ▸ hΔ r).trans (mul_le_mul_of_nonneg_left ?_ hK)
      exact intervalIntegral.integral_mono_on hr (hΔ_cont.norm.intervalIntegrable 0 r)
        (hg_cont.intervalIntegrable 0 r) fun u _ ↦ le_max_left _ _
    · have hcomp := intervalIntegral.integral_comp_neg (fun u : ℝ ↦ ‖Δ u‖)
        (a := (0 : ℝ)) (b := r)
      simp only [neg_zero] at hcomp
      have hsymm : |∫ σ in (0 : ℝ)..(-r), ‖Δ σ‖| = ∫ u in (0 : ℝ)..r, ‖Δ (-u)‖ := by
        rw [intervalIntegral.integral_symm (-r) 0, abs_neg, ← hcomp]
        exact abs_of_nonneg (intervalIntegral.integral_nonneg hr fun _ _ ↦ norm_nonneg _)
      refine (hsymm ▸ hΔ (-r)).trans (mul_le_mul_of_nonneg_left ?_ hK)
      exact intervalIntegral.integral_mono_on hr
        ((hΔ_cont.comp continuous_neg).norm.intervalIntegrable 0 r)
        (hg_cont.intervalIntegrable 0 r) fun u _ ↦ le_max_right _ _
  set A : ℝ := |ξ₀|
  have hA : 0 ≤ A := abs_nonneg ξ₀
  obtain ⟨r_max, _, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr hA) hg_cont.continuousOn
  set M : ℝ := g r_max
  have hiter : ∀ m : ℕ, ∀ r ∈ Icc (0 : ℝ) A,
      g r ≤ M * ((K * r) ^ m / (m.factorial : ℝ)) := by
    intro m
    induction m with
    | zero =>
      intro r hr; simpa using hmax hr
    | succ m ih =>
      intro r hr
      have hpoly_int : IntervalIntegrable
          (fun u : ℝ ↦ M * ((K * u) ^ m / (m.factorial : ℝ))) volume 0 r :=
        (continuous_const.mul
          (((continuous_const.mul continuous_id).pow m).div_const _)).intervalIntegrable 0 r
      have hmono : (∫ u in (0 : ℝ)..r, g u) ≤
          ∫ u in (0 : ℝ)..r, M * ((K * u) ^ m / (m.factorial : ℝ)) :=
        intervalIntegral.integral_mono_on hr.1 (hg_cont.intervalIntegrable 0 r) hpoly_int
          fun u hu ↦ ih u ⟨hu.1, hu.2.trans hr.2⟩
      have heval : (∫ u in (0 : ℝ)..r, M * ((K * u) ^ m / (m.factorial : ℝ))) =
          M * (K ^ m / (m.factorial : ℝ)) * (r ^ (m + 1) / (m + 1 : ℝ)) := by
        have hfn : (fun u : ℝ ↦ M * ((K * u) ^ m / (m.factorial : ℝ))) =
            fun u ↦ (M * (K ^ m / (m.factorial : ℝ))) * u ^ m := by
          ext u; rw [mul_pow]; ring
        rw [hfn, intervalIntegral.integral_const_mul, integral_pow,
          zero_pow (Nat.succ_ne_zero m), sub_zero]
      calc
        g r ≤ K * ∫ u in (0 : ℝ)..r, g u := hg_vol hr.1
        _ ≤ K * (M * (K ^ m / (m.factorial : ℝ)) * (r ^ (m + 1) / (m + 1 : ℝ))) :=
          mul_le_mul_of_nonneg_left (heval ▸ hmono) hK
        _ = M * ((K * r) ^ (m + 1) / ((m + 1).factorial : ℝ)) := by
          have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
          have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
          rw [Nat.factorial_succ, mul_pow]; simp_rw [pow_succ']
          push_cast; field_simp [hfac, hm1]
  have hnorm_le_g : ‖Δ ξ₀‖ ≤ g A := by
    rcases le_total 0 ξ₀ with h0 | h0
    · simp only [g, A, abs_of_nonneg h0, le_max_left]
    · simp only [g, A, abs_of_nonpos h0, neg_neg, le_max_right]
  have htend : Tendsto (fun m : ℕ ↦ M * ((K * A) ^ m / (m.factorial : ℝ))) atTop (𝓝 0) := by
    simpa using ((Real.summable_pow_div_factorial (K * A)).tendsto_atTop_zero).const_mul M
  exact norm_eq_zero.mp (le_antisymm
    (ge_of_tendsto htend (Eventually.of_forall fun m ↦
      hnorm_le_g.trans (hiter m A ⟨hA, le_rfl⟩)))
    (norm_nonneg _))

/-- **Cocycle / semigroup identity** for Araki's Dyson expansional:
`arakiExpansional D hD R t (ξ₁ + ξ₂)` equals
`(arakiExpansional D hD R t ξ₁).comp (arakiExpansional D hD R t ξ₂)`. -/
theorem arakiExpansional_add (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D) (R : H →L[ℂ] H)
    (t ξ₁ ξ₂ : ℝ) :
    arakiExpansional D hD R t (ξ₁ + ξ₂) =
      (arakiExpansional D hD R t ξ₁).comp (arakiExpansional D hD R t ξ₂) := by
  ext x
  let Φ : ℝ → H := fun u ↦ arakiExpansional D hD R t (u + ξ₂) x
  let Ψ : ℝ → H := fun u ↦ arakiExpansional D hD R t u (arakiExpansional D hD R t ξ₂ x)
  have hΦ_cont : Continuous Φ :=
    (continuous_arakiExpansional_apply D hD R t x).comp (continuous_id.add continuous_const)
  have hΨ_cont : Continuous Ψ :=
    continuous_arakiExpansional_apply D hD R t (arakiExpansional D hD R t ξ₂ x)
  have hΦ_eq : ∀ u : ℝ,
      Φ u = D.expUnitary hD u (arakiExpansional D hD R t ξ₂ x) +
        (I * (t : ℂ)) • ∫ σ in (0 : ℝ)..u, D.expUnitary hD (u - σ) (R (Φ σ)) := fun u ↦ by
    dsimp only [Φ]
    rw [arakiExpansional_eq_add_intervalIntegral D hD R t (u + ξ₂) x,
      arakiExpansional_eq_add_intervalIntegral D hD R t ξ₂ x,
      ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul,
      ← ContinuousLinearMap.comp_apply, ← expUnitary_add]
    have h_int_cont : Continuous (fun σ : ℝ ↦
        D.expUnitary hD (u + ξ₂ - σ) (R (arakiExpansional D hD R t σ x))) :=
      (continuous_expUnitary_prod D hD).comp
        ((continuous_const.sub continuous_id).prodMk
          (R.continuous.comp (continuous_arakiExpansional_apply D hD R t x)))
    have h_int1 : IntervalIntegrable
        (fun σ : ℝ ↦ D.expUnitary hD (u + ξ₂ - σ) (R (arakiExpansional D hD R t σ x)))
        volume 0 ξ₂ := h_int_cont.intervalIntegrable 0 ξ₂
    have h_int2 : IntervalIntegrable
        (fun σ : ℝ ↦ D.expUnitary hD (u + ξ₂ - σ) (R (arakiExpansional D hD R t σ x)))
        volume ξ₂ (u + ξ₂) := h_int_cont.intervalIntegrable ξ₂ (u + ξ₂)
    rw [← intervalIntegral.integral_add_adjacent_intervals h_int1 h_int2, smul_add, add_assoc]
    congr 1
    have hsplit1 :
        D.expUnitary hD u (∫ σ in (0 : ℝ)..ξ₂,
          D.expUnitary hD (ξ₂ - σ) (R (arakiExpansional D hD R t σ x))) =
        ∫ σ in (0 : ℝ)..ξ₂,
          D.expUnitary hD (u + ξ₂ - σ) (R (arakiExpansional D hD R t σ x)) := by
      have hint_ξ₂ : IntervalIntegrable
          (fun σ : ℝ ↦ D.expUnitary hD (ξ₂ - σ) (R (arakiExpansional D hD R t σ x)))
          volume 0 ξ₂ :=
        ((continuous_expUnitary_prod D hD).comp
          ((continuous_const.sub continuous_id).prodMk
            (R.continuous.comp (continuous_arakiExpansional_apply D hD R t x)))).intervalIntegrable
          0 ξ₂
      rw [← (D.expUnitary hD u).intervalIntegral_comp_comm hint_ξ₂]
      refine intervalIntegral.integral_congr fun σ _ ↦ ?_
      rw [← ContinuousLinearMap.comp_apply, ← expUnitary_add]
      congr 2; ring
    have hsplit2 :
        (∫ σ in ξ₂..(u + ξ₂),
          D.expUnitary hD (u + ξ₂ - σ) (R (arakiExpansional D hD R t σ x))) =
        ∫ σ in (0 : ℝ)..u, D.expUnitary hD (u - σ) (R (Φ σ)) := by
      have hshift := intervalIntegral.integral_comp_add_right
        (fun τ : ℝ ↦ D.expUnitary hD (u + ξ₂ - τ) (R (arakiExpansional D hD R t τ x)))
        ξ₂ (a := (0 : ℝ)) (b := u)
      rw [zero_add] at hshift
      rw [← hshift]
      refine intervalIntegral.integral_congr fun σ _ ↦ ?_
      dsimp only [Φ]
      congr 2; ring
    rw [hsplit1, hsplit2]
  have hΨ_eq : ∀ u : ℝ,
      Ψ u = D.expUnitary hD u (arakiExpansional D hD R t ξ₂ x) +
        (I * (t : ℂ)) • ∫ σ in (0 : ℝ)..u, D.expUnitary hD (u - σ) (R (Ψ σ)) := fun u ↦
    arakiExpansional_eq_add_intervalIntegral D hD R t u (arakiExpansional D hD R t ξ₂ x)
  have hΔ_zero := eq_zero_of_volterra_bound (K := |t| * ‖R‖) (by positivity)
    (hΦ_cont.sub hΨ_cont) (fun u ↦ ?_) ξ₁
  · exact sub_eq_zero.mp hΔ_zero
  · have hΦ_int : IntervalIntegrable
        (fun σ : ℝ ↦ D.expUnitary hD (u - σ) (R (Φ σ))) volume 0 u :=
      ((continuous_expUnitary_prod D hD).comp
        ((continuous_const.sub continuous_id).prodMk
          (R.continuous.comp hΦ_cont))).intervalIntegrable 0 u
    have hΨ_int : IntervalIntegrable
        (fun σ : ℝ ↦ D.expUnitary hD (u - σ) (R (Ψ σ))) volume 0 u :=
      ((continuous_expUnitary_prod D hD).comp
        ((continuous_const.sub continuous_id).prodMk
          (R.continuous.comp hΨ_cont))).intervalIntegrable 0 u
    have hdiff : Φ u - Ψ u =
        (I * (t : ℂ)) • ∫ σ in (0 : ℝ)..u, D.expUnitary hD (u - σ) (R ((Φ - Ψ) σ)) := by
      rw [hΦ_eq u, hΨ_eq u, add_sub_add_left_eq_sub, ← smul_sub,
        ← intervalIntegral.integral_sub hΦ_int hΨ_int]
      congr 1
      refine intervalIntegral.integral_congr fun σ _ ↦ ?_
      simp [Pi.sub_apply, ContinuousLinearMap.map_sub]
    rw [Pi.sub_apply, hdiff, norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs]
    have hnorm_int := intervalIntegral.norm_integral_le_abs_integral_norm (μ := volume)
      (f := fun σ : ℝ ↦ D.expUnitary hD (u - σ) (R ((Φ - Ψ) σ))) (a := 0) (b := u)
    have hmono : |∫ σ in (0 : ℝ)..u, ‖D.expUnitary hD (u - σ) (R ((Φ - Ψ) σ))‖| ≤
        ‖R‖ * |∫ σ in (0 : ℝ)..u, ‖(Φ - Ψ) σ‖| := by
      have hint1 : IntervalIntegrable
          (fun σ : ℝ ↦ ‖D.expUnitary hD (u - σ) (R ((Φ - Ψ) σ))‖) volume 0 u := by
        simp_rw [norm_expUnitary_apply]
        exact (R.continuous.comp (hΦ_cont.sub hΨ_cont)).norm.intervalIntegrable 0 u
      have hint2 : IntervalIntegrable (fun σ : ℝ ↦ ‖R‖ * ‖(Φ - Ψ) σ‖) volume 0 u :=
        (continuous_const.mul (hΦ_cont.sub hΨ_cont).norm).intervalIntegrable 0 u
      rcases le_or_gt 0 u with hu0 | hu0
      · rw [abs_of_nonneg (intervalIntegral.integral_nonneg hu0 fun _ _ ↦ norm_nonneg _),
          abs_of_nonneg (intervalIntegral.integral_nonneg hu0 fun _ _ ↦ norm_nonneg _),
          ← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_mono_on hu0 hint1 hint2 fun σ _ ↦ by
          rw [norm_expUnitary_apply]; exact R.le_opNorm _
      · rw [intervalIntegral.integral_symm u 0, abs_neg,
          intervalIntegral.integral_symm u 0, abs_neg,
          abs_of_nonneg (intervalIntegral.integral_nonneg hu0.le fun _ _ ↦ norm_nonneg _),
          abs_of_nonneg (intervalIntegral.integral_nonneg hu0.le fun _ _ ↦ norm_nonneg _),
          ← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_mono_on hu0.le hint1.symm hint2.symm fun σ _ ↦ by
          rw [norm_expUnitary_apply]; exact R.le_opNorm _
    calc
      |t| * ‖∫ σ in (0 : ℝ)..u, D.expUnitary hD (u - σ) (R ((Φ - Ψ) σ))‖
        ≤ |t| * |∫ σ in (0 : ℝ)..u, ‖D.expUnitary hD (u - σ) (R ((Φ - Ψ) σ))‖| :=
          mul_le_mul_of_nonneg_left hnorm_int (abs_nonneg t)
      _ ≤ |t| * (‖R‖ * |∫ σ in (0 : ℝ)..u, ‖(Φ - Ψ) σ‖|) :=
          mul_le_mul_of_nonneg_left hmono (abs_nonneg t)
      _ = |t| * ‖R‖ * |∫ σ in (0 : ℝ)..u, ‖(Φ - Ψ) σ‖| := by ring

end ArakiExpansional

end LinearPMap

end
