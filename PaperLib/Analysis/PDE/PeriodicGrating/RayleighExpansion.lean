module

public import PaperLib.Analysis.PDE.PeriodicGrating.QuasiPeriodicTrace
public import PaperLib.Analysis.PlanarElasticScattering.LameOperator.Differential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.SpecialFunctions.Exp.Deriv
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Exterior Rayleigh Expansions: Smoothness, Slice Orthogonality, and Evanescent Decay

Upward-propagating exterior Rayleigh expansions for the two-dimensional Helmholtz equation on
periodic grating geometries of period `Λ > 0`, horizontal quasi-momentum `α ∈ ℝ`, wavenumber
`κ ∈ ℝ`, and truncation height `h ∈ ℝ`:

1. **Exterior Rayleigh expansion, regularity, and Helmholtz PDE**
   (`PeriodicGrating.rayleighExpansion`, `PeriodicGrating.rayleighExpansion_quasiPeriodic`,
   `PeriodicGrating.rayleighExpansion_contDiffOn`,
   `PeriodicGrating.contDiffOn_planarPartial_rayleighExpansion`,
   `PeriodicGrating.planarScalarLaplacian_rayleighExpansion`): smooth `C^∞` convergence on
   `{p | h < p 1}`, `α`-quasi-periodicity of the expansion and its partial derivatives, termwise
   first partial derivatives, and pointwise Helmholtz equation `Δ u + κ² u = 0`.
2. **Slice Fourier orthogonality, Parseval identities, uniqueness, and evanescent decay**
   (`PeriodicGrating.integral_rayleighExpansion_mul_exp_neg`,
   `PeriodicGrating.integral_rayleighExpansion_mul_star`,
   `PeriodicGrating.integral_planarPartial_one_rayleighExpansion_mul_star`,
   `PeriodicGrating.integral_norm_sq_rayleighExpansion_slice`,
   `PeriodicGrating.rayleighExpansion_l2_slice_bound`,
   `PeriodicGrating.eq_zero_of_rayleighExpansion_slice_ae_eq_zero`,
   `PeriodicGrating.rayleighExpansion_decay_of_propagating_eq_zero`): horizontal slice Fourier
   inversion, orthogonality against continuous functions, Parseval slice identities, `L²` slice
   energy bound, slice uniqueness, and uniform exponential vertical decay of evanescent modes.

Foundational results proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `PeriodicGrating.rayleighExpansion`, `PeriodicGrating.rayleighExpansion_quasiPeriodic`,
  `PeriodicGrating.rayleighExpansion_contDiffOn`,
  `PeriodicGrating.contDiffOn_planarPartial_rayleighExpansion`,
  `PeriodicGrating.continuousOn_planarPartial_rayleighExpansion`,
  `PeriodicGrating.continuousOn_planarPartial_second_rayleighExpansion`,
  `PeriodicGrating.planarPartial_rayleighExpansion_quasiPeriodic`,
  `PeriodicGrating.planarPartial_zero_rayleighExpansion`,
  `PeriodicGrating.planarPartial_one_rayleighExpansion`,
  `PeriodicGrating.planarScalarLaplacian_rayleighExpansion`.
- `PeriodicGrating.integral_rayleighExpansion_mul_exp_neg`,
  `PeriodicGrating.integral_rayleighExpansion_mul_star`,
  `PeriodicGrating.integral_planarPartial_one_rayleighExpansion_mul_star`,
  `PeriodicGrating.eq_zero_of_rayleighExpansion_slice_ae_eq_zero`.
- `PeriodicGrating.integral_norm_sq_rayleighExpansion_slice`,
  `PeriodicGrating.integral_norm_sq_planarPartial_zero_rayleighExpansion_slice`,
  `PeriodicGrating.integral_norm_sq_planarPartial_one_rayleighExpansion_slice`,
  `PeriodicGrating.rayleighExpansion_l2_slice_bound`,
  `PeriodicGrating.rayleighExpansion_decay_of_propagating_eq_zero`.

## References

* Jue Wang, Yujie Wang, Lei Zhang, Enxi Zheng, *Near-field reconstruction of periodic structures
  with superimposed illumination*, arXiv:2404.07763 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PeriodicGrating

open Complex Filter MeasureTheory
open scoped ContDiff ENNReal Topology

/-! ### 1. Exterior Rayleigh Expansion, Smoothness, and Helmholtz Equation -/

/-- Exterior upward-propagating Rayleigh expansion
`u(x, y) = ∑_{n ∈ ℤ} u_n exp(i α_n x + i β_n (y - h))` associated with boundary Fourier data
`u ∈ H^{1/2}` at vertical height `h`. -/
def rayleighExpansion (Λ α κ h : ℝ) (u : TauCeti.CircleSobolev (1 / 2) ℂ)
    (p : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ∑' n : ℤ, u.coeff n *
    Complex.exp (Complex.I * (quasiFreq Λ α n : ℂ) * (p 0 : ℂ) +
      Complex.I * rayleighBeta Λ α κ n * ((p 1 - h : ℝ) : ℂ))

/-- Unapplied definitional equality for `rayleighExpansion`. -/
theorem rayleighExpansion_def (Λ α κ h : ℝ) (u : TauCeti.CircleSobolev (1 / 2) ℂ) :
    rayleighExpansion Λ α κ h u = fun p : EuclideanSpace ℝ (Fin 2) ↦
      ∑' n : ℤ, u.coeff n *
        Complex.exp (Complex.I * (quasiFreq Λ α n : ℂ) * (p 0 : ℂ) +
          Complex.I * rayleighBeta Λ α κ n * ((p 1 - h : ℝ) : ℂ)) := by rfl

@[simp, grind =]
theorem rayleighExpansion_apply (Λ α κ h : ℝ) (u : TauCeti.CircleSobolev (1 / 2) ℂ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    rayleighExpansion Λ α κ h u p =
      ∑' n : ℤ, u.coeff n *
        Complex.exp (Complex.I * (quasiFreq Λ α n : ℂ) * (p 0 : ℂ) +
          Complex.I * rayleighBeta Λ α κ n * ((p 1 - h : ℝ) : ℂ)) := by rfl

/-- `α`-quasi-periodicity of the exterior Rayleigh expansion under horizontal translation by the
grating period `Λ ≠ 0`: `u(x + Λ, y) = exp(i α Λ) u(x, y)`. -/
theorem rayleighExpansion_quasiPeriodic {Λ α κ h : ℝ} (hΛ : Λ ≠ 0)
    (u : TauCeti.CircleSobolev (1 / 2) ℂ) (p : EuclideanSpace ℝ (Fin 2)) :
    rayleighExpansion Λ α κ h u (Elasticity.planarRealVecMk (p 0 + Λ) (p 1)) =
      Complex.exp (Complex.I * ((α * Λ : ℝ) : ℂ)) * rayleighExpansion Λ α κ h u p := by
  rw [rayleighExpansion_apply, rayleighExpansion_apply,
    Elasticity.planarRealVecMk_zero_apply, Elasticity.planarRealVecMk_one_apply, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hexp :
      Complex.I * (quasiFreq Λ α n : ℂ) * ((p 0 + Λ : ℝ) : ℂ) +
        Complex.I * rayleighBeta Λ α κ n * ((p 1 - h : ℝ) : ℂ) =
      (Complex.I * ((α * Λ : ℝ) : ℂ) + (n : ℂ) * (2 * ↑Real.pi * Complex.I)) +
        (Complex.I * (quasiFreq Λ α n : ℂ) * (p 0 : ℂ) +
          Complex.I * rayleighBeta Λ α κ n * ((p 1 - h : ℝ) : ℂ)) := by
    have hp := congr_arg (fun r : ℝ ↦ (r : ℂ)) (quasiFreq_period hΛ α n)
    push_cast at hp ⊢
    linear_combination Complex.I * hp
  rw [hexp, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  ring

/-- `α`-quasi-periodicity of the coordinate partial derivatives `∂_j u` of the exterior Rayleigh
expansion under horizontal translation by the grating period `Λ ≠ 0`. -/
theorem planarPartial_rayleighExpansion_quasiPeriodic {Λ α κ h : ℝ} (hΛ : Λ ≠ 0)
    (u : TauCeti.CircleSobolev (1 / 2) ℂ) (j : Fin 2) (p : EuclideanSpace ℝ (Fin 2)) :
    Elasticity.planarPartial j (rayleighExpansion Λ α κ h u)
        (Elasticity.planarRealVecMk (p 0 + Λ) (p 1)) =
      Complex.exp (Complex.I * ((α * Λ : ℝ) : ℂ)) *
        Elasticity.planarPartial j (rayleighExpansion Λ α κ h u) p := by
  let a : EuclideanSpace ℝ (Fin 2) := Elasticity.planarRealVecMk Λ 0
  have hshift : (fun q : EuclideanSpace ℝ (Fin 2) ↦ rayleighExpansion Λ α κ h u (q + a)) =
      fun q ↦ Complex.exp (Complex.I * ((α * Λ : ℝ) : ℂ)) * rayleighExpansion Λ α κ h u q := by
    ext q
    have hqa : q + a = Elasticity.planarRealVecMk (q 0 + Λ) (q 1) := by
      ext i; fin_cases i <;> simp [a]
    rw [hqa, rayleighExpansion_quasiPeriodic hΛ u q]
  have h1 : fderiv ℝ (fun q ↦ rayleighExpansion Λ α κ h u (q + a)) p =
      fderiv ℝ (rayleighExpansion Λ α κ h u) (p + a) :=
    fderiv_comp_add_right a
  have h2 : Elasticity.planarPartial j (fun q ↦ rayleighExpansion Λ α κ h u (q + a)) p =
      Elasticity.planarPartial j (rayleighExpansion Λ α κ h u) (p + a) := by
    rw [Elasticity.planarPartial_def, Elasticity.planarPartial_def, h1]
  have hpa : p + a = Elasticity.planarRealVecMk (p 0 + Λ) (p 1) := by
    ext i; fin_cases i <;> simp [a]
  rw [← hpa, ← h2, hshift, Elasticity.planarPartial_const_mul]

private lemma continuous_planarRealVecMk_slice (y : ℝ) :
    Continuous (fun x : ℝ ↦ Elasticity.planarRealVecMk x y) := by
  refine Continuous.comp (PiLp.continuousLinearEquiv 2 ℝ _).symm.continuous ?_
  exact continuous_pi fun i ↦ by fin_cases i <;> fun_prop

private def rayleighPhaseCLM (Λ α κ : ℝ) (n : ℤ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
  (Complex.I * (quasiFreq Λ α n : ℂ)) •
      (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) 0)) +
    (Complex.I * rayleighBeta Λ α κ n) •
      (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) 1))

private lemma rayleighPhaseCLM_apply (Λ α κ : ℝ) (n : ℤ) (q : EuclideanSpace ℝ (Fin 2)) :
    rayleighPhaseCLM Λ α κ n q =
      Complex.I * (quasiFreq Λ α n : ℂ) * (q 0 : ℂ) +
        Complex.I * rayleighBeta Λ α κ n * (q 1 : ℂ) := by
  simp [rayleighPhaseCLM]

private lemma norm_rayleighPhaseCLM_le (Λ α κ : ℝ) (n : ℤ) :
    ‖rayleighPhaseCLM Λ α κ n‖ ≤ |quasiFreq Λ α n| + ‖rayleighBeta Λ α κ n‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun q ↦ ?_
  rw [rayleighPhaseCLM_apply]
  have hq0 : ‖(q 0 : ℂ)‖ ≤ ‖q‖ := by rw [Complex.norm_real]; exact PiLp.norm_apply_le q 0
  have hq1 : ‖(q 1 : ℂ)‖ ≤ ‖q‖ := by rw [Complex.norm_real]; exact PiLp.norm_apply_le q 1
  calc ‖Complex.I * (quasiFreq Λ α n : ℂ) * (q 0 : ℂ) +
          Complex.I * rayleighBeta Λ α κ n * (q 1 : ℂ)‖
      ≤ ‖Complex.I * (quasiFreq Λ α n : ℂ) * (q 0 : ℂ)‖ +
          ‖Complex.I * rayleighBeta Λ α κ n * (q 1 : ℂ)‖ := norm_add_le _ _
    _ = |quasiFreq Λ α n| * ‖(q 0 : ℂ)‖ + ‖rayleighBeta Λ α κ n‖ * ‖(q 1 : ℂ)‖ := by
          rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_I, one_mul, one_mul,
            Complex.norm_real, Real.norm_eq_abs]
    _ ≤ |quasiFreq Λ α n| * ‖q‖ + ‖rayleighBeta Λ α κ n‖ * ‖q‖ := by gcongr
    _ = (|quasiFreq Λ α n| + ‖rayleighBeta Λ α κ n‖) * ‖q‖ := by ring

private lemma exists_rayleighPhase_weight_bound {Λ α κ : ℝ} (hΛ : 0 < Λ) :
    ∃ Cφ : ℝ, 0 ≤ Cφ ∧ ∀ n : ℤ,
      |quasiFreq Λ α n| + ‖rayleighBeta Λ α κ n‖ ≤ Cφ * TauCeti.CircleSobolev.weight 1 n := by
  obtain ⟨Cβ, hCβ0, hCβ⟩ := norm_rayleighBeta_le_weight (Λ := Λ) (α := α) (κ := κ) hΛ
  refine ⟨(|α| + 2 * Real.pi / Λ) + Cβ, by positivity, fun n ↦ ?_⟩
  linarith [abs_quasiFreq_le_weight (α := α) hΛ n, hCβ n]

private lemma hasCompactSupport_iterate_deriv_smoothTransition :
    ∀ j : ℕ, HasCompactSupport (deriv^[j + 1] Real.smoothTransition)
  | 0 => Real.smoothTransition.hasCompactSupport_deriv
  | j + 1 => by
      rw [Function.iterate_succ_apply']
      exact (hasCompactSupport_iterate_deriv_smoothTransition j).deriv

private lemma exists_bound_iteratedFDeriv_smoothTransition (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, ‖iteratedFDeriv ℝ k Real.smoothTransition t‖ ≤ M := by
  cases k with
  | zero =>
      refine ⟨1, zero_le_one, fun t ↦ ?_⟩
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
      exact Real.smoothTransition.abs_le_one t
  | succ j =>
      have hcpt := hasCompactSupport_iterate_deriv_smoothTransition j
      have hcont : Continuous (deriv^[j + 1] Real.smoothTransition) :=
        (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞)).iterate_deriv (j + 1)).continuous
      obtain ⟨C, hC⟩ := hcont.bounded_above_of_compact_support hcpt
      refine ⟨max C 0, le_max_right _ _, fun t ↦ ?_⟩
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate]
      exact (hC t).trans (le_max_left _ _)

private def stripCutoff (h δ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (Real.smoothTransition ((p 1 - (h + δ)) / δ) : ℂ)

private lemma stripCutoff_eq_zero {h δ : ℝ} (hδ : 0 < δ) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p 1 ≤ h + δ) : stripCutoff h δ p = 0 := by
  simp only [stripCutoff, ofReal_eq_zero]
  exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)

private lemma stripCutoff_eq_one {h δ : ℝ} (hδ : 0 < δ) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : h + 2 * δ ≤ p 1) : stripCutoff h δ p = 1 := by
  simp only [stripCutoff, ofReal_eq_one]
  exact Real.smoothTransition.one_of_one_le ((one_le_div hδ).mpr (by linarith))

private lemma contDiff_stripCutoff (h δ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (stripCutoff h δ) := by
  unfold stripCutoff
  exact Complex.ofRealCLM.contDiff.comp <|
    Real.smoothTransition.contDiff.comp <|
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.sub contDiff_const).div_const δ)

private lemma exists_bound_iteratedFDeriv_stripCutoff (h δ : ℝ) (i : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p : EuclideanSpace ℝ (Fin 2),
      ‖iteratedFDeriv ℝ i (stripCutoff h δ) p‖ ≤ M := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    δ⁻¹ • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
  let ψ : ℝ → ℝ := fun y ↦ Real.smoothTransition (y - δ⁻¹ * (h + δ))
  have heq : stripCutoff h δ = Complex.ofRealLI ∘ (ψ ∘ L) := by
    ext p
    simp only [stripCutoff, Function.comp_apply, Complex.ofRealLI_apply, ψ, L,
      smul_apply, EuclideanSpace.proj, PiLp.proj_apply, smul_eq_mul]
    congr 2
    ring
  obtain ⟨M₀, hM₀, hbound₀⟩ := exists_bound_iteratedFDeriv_smoothTransition i
  refine ⟨M₀ * ‖L‖ ^ i, by positivity, fun p ↦ ?_⟩
  have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ :=
    Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  rw [heq, Complex.ofRealLI.norm_iteratedFDeriv_comp_left
    ((hψ_cd.comp L.contDiff).contDiffAt) (mod_cast le_top)]
  refine (L.norm_iteratedFDeriv_comp_right_le hψ_cd p (mod_cast le_top)).trans ?_
  have hsub : ‖iteratedFDeriv ℝ i ψ (L p)‖ =
      ‖iteratedFDeriv ℝ i Real.smoothTransition (L p - δ⁻¹ * (h + δ))‖ := by
    dsimp only [ψ]
    rw [iteratedFDeriv_comp_sub]
  rw [hsub]
  exact mul_le_mul_of_nonneg_right (hbound₀ _) (pow_nonneg (norm_nonneg L) i)

private def rayleighModeExp (Λ α κ h : ℝ) (n : ℤ) (p : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  Complex.exp (rayleighPhaseCLM Λ α κ n (p - Elasticity.planarRealVecMk 0 h))

private lemma rayleighModeExp_eq (Λ α κ h : ℝ) (n : ℤ) (p : EuclideanSpace ℝ (Fin 2)) :
    rayleighModeExp Λ α κ h n p =
      Complex.exp (Complex.I * (quasiFreq Λ α n : ℂ) * (p 0 : ℂ) +
        Complex.I * rayleighBeta Λ α κ n * ((p 1 - h : ℝ) : ℂ)) := by
  simp [rayleighModeExp, rayleighPhaseCLM_apply]

private lemma norm_rayleighModeExp_eq (Λ α κ h : ℝ) (n : ℤ) (p : EuclideanSpace ℝ (Fin 2)) :
    ‖rayleighModeExp Λ α κ h n p‖ = Real.exp (-((rayleighBeta Λ α κ n).im * (p 1 - h))) := by
  rw [rayleighModeExp_eq, Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

private lemma contDiff_rayleighModeExp (Λ α κ h : ℝ) (n : ℤ) :
    ContDiff ℝ (⊤ : ℕ∞) (rayleighModeExp Λ α κ h n) :=
  ((Complex.contDiff_exp (𝕜 := ℂ)).restrict_scalars ℝ).comp
    ((rayleighPhaseCLM Λ α κ n).contDiff.comp (contDiff_id.sub contDiff_const))

private lemma hasFDerivAt_rayleighModeExp (Λ α κ h : ℝ) (n : ℤ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (rayleighModeExp Λ α κ h n)
      (rayleighModeExp Λ α κ h n p • rayleighPhaseCLM Λ α κ n) p := by
  let a := Elasticity.planarRealVecMk 0 h
  have hlin : HasFDerivAt (fun q ↦ rayleighPhaseCLM Λ α κ n (q - a))
      (rayleighPhaseCLM Λ α κ n) p := by
    have hcomp := (rayleighPhaseCLM Λ α κ n).hasFDerivAt.comp p
      ((hasFDerivAt_id p).sub_const a)
    simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using hcomp
  have hexp :=
    (Complex.hasDerivAt_exp (rayleighPhaseCLM Λ α κ n (p - a))).hasFDerivAt.restrictScalars ℝ
  refine (hexp.comp p hlin).congr_fderiv ?_
  ext v
  simp [rayleighModeExp, a, mul_comm]

private lemma norm_iteratedFDeriv_rayleighModeExp_le (Λ α κ h : ℝ) (n : ℤ) (j : ℕ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    ‖iteratedFDeriv ℝ j (rayleighModeExp Λ α κ h n) p‖ ≤
      Real.exp (-((rayleighBeta Λ α κ n).im * (p 1 - h))) *
        (|quasiFreq Λ α n| + ‖rayleighBeta Λ α κ n‖) ^ j := by
  let a := Elasticity.planarRealVecMk 0 h
  let g : EuclideanSpace ℝ (Fin 2) → ℂ := fun q ↦ Complex.exp (rayleighPhaseCLM Λ α κ n q)
  have hsub : iteratedFDeriv ℝ j (rayleighModeExp Λ α κ h n) p = iteratedFDeriv ℝ j g (p - a) :=
    iteratedFDeriv_comp_sub (f := g) j a p
  rw [hsub]
  refine ((rayleighPhaseCLM Λ α κ n).norm_iteratedFDeriv_cexp_comp_le j (p - a)).trans ?_
  have hexp : ‖Complex.exp (rayleighPhaseCLM Λ α κ n (p - a))‖ =
      Real.exp (-((rayleighBeta Λ α κ n).im * (p 1 - h))) := by
    simpa [rayleighModeExp, a] using norm_rayleighModeExp_eq Λ α κ h n p
  rw [hexp]
  gcongr
  exact norm_rayleighPhaseCLM_le Λ α κ n

private lemma exp_neg_im_rayleighBeta_le_of_ge {Λ α κ B c δ d : ℝ}
    (hδ : 0 < δ) (hd_ge : δ ≤ d)
    (hB_exp : ∀ n : ℤ, ∀ t : ℝ, 0 ≤ t →
      ‖Complex.exp (Complex.I * rayleighBeta Λ α κ n * (t : ℂ))‖ ≤
        Real.exp ((B - c * |(n : ℝ)|) * t)) (n : ℤ) :
    Real.exp (-((rayleighBeta Λ α κ n).im * d)) ≤
      Real.exp (B * δ) * Real.exp (-((c * δ) * |(n : ℝ)|)) := by
  have hd_nonneg : 0 ≤ d := hδ.le.trans hd_ge
  by_cases hcn : B ≤ c * |(n : ℝ)|
  · have h1 := hB_exp n d hd_nonneg
    rw [norm_exp_I_mul_rayleighBeta_eq] at h1
    have h2 : (B - c * |(n : ℝ)|) * d ≤ (B - c * |(n : ℝ)|) * δ :=
      mul_le_mul_of_nonpos_left hd_ge (by linarith)
    calc Real.exp (-((rayleighBeta Λ α κ n).im * d))
        ≤ Real.exp ((B - c * |(n : ℝ)|) * d) := h1
      _ ≤ Real.exp ((B - c * |(n : ℝ)|) * δ) := Real.exp_le_exp.mpr h2
      _ = Real.exp (B * δ) * Real.exp (-((c * δ) * |(n : ℝ)|)) := by
          rw [← Real.exp_add]; congr 1; ring
  · calc Real.exp (-((rayleighBeta Λ α κ n).im * d))
        ≤ 1 := Real.exp_le_one_iff.mpr
          (neg_nonpos.mpr (mul_nonneg (im_rayleighBeta_nonneg Λ α κ n) hd_nonneg))
      _ ≤ Real.exp ((B - c * |(n : ℝ)|) * δ) :=
          Real.one_le_exp (mul_nonneg (by linarith [not_le.mp hcn]) hδ.le)
      _ = Real.exp (B * δ) * Real.exp (-((c * δ) * |(n : ℝ)|)) := by
          rw [← Real.exp_add]; congr 1; ring

private lemma contDiff_stripCutoff_weightedRayleigh {Λ α κ h δ r K : ℝ}
    (hΛ : 0 < Λ) (hδ : 0 < δ) (hK : 0 ≤ K) {a : ℤ → ℂ}
    (ha : ∀ n : ℤ, ‖a n‖ ≤ K * TauCeti.CircleSobolev.weight r n) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : EuclideanSpace ℝ (Fin 2) ↦
      ∑' n : ℤ, stripCutoff h δ p * (a n * rayleighModeExp Λ α κ h n p)) := by
  obtain ⟨Cφ, hCφ0, hphase⟩ := exists_rayleighPhase_weight_bound (α := α) (κ := κ) hΛ
  obtain ⟨c, B, hc, -, hB_exp, -⟩ := exists_evanescent_exp_bound (α := α) (κ := κ) hΛ
  let Mcut : ℕ → ℝ := fun i ↦ Classical.choose (exists_bound_iteratedFDeriv_stripCutoff h δ i)
  have hMcut_nonneg : ∀ i : ℕ, 0 ≤ Mcut i := fun i ↦
    (Classical.choose_spec (exists_bound_iteratedFDeriv_stripCutoff h δ i)).1
  have hMcut : ∀ (i : ℕ) (p : EuclideanSpace ℝ (Fin 2)),
      ‖iteratedFDeriv ℝ i (stripCutoff h δ) p‖ ≤ Mcut i := fun i ↦
    (Classical.choose_spec (exists_bound_iteratedFDeriv_stripCutoff h δ i)).2
  let v : ℕ → ℤ → ℝ := fun k n ↦
    (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * Mcut i * Cφ ^ (k - i)) *
      K * Real.exp (B * δ) *
      (TauCeti.CircleSobolev.weight (r + (k : ℝ)) n * Real.exp (-((c * δ) * |(n : ℝ)|)))
  refine contDiff_tsum (v := v) (N := (⊤ : ℕ∞)) ?_ ?_ ?_
  · intro n
    exact (contDiff_stripCutoff h δ).mul (contDiff_const.mul (contDiff_rayleighModeExp Λ α κ h n))
  · intro k _
    exact (TauCeti.CircleSobolev.summable_weight_mul_exp_neg (r + (k : ℝ))
      (mul_pos hc hδ)).mul_left _
  · intro k n p _
    by_cases hp : p 1 < h + δ
    · have heq0 :
          (fun q ↦ stripCutoff h δ q * (a n * rayleighModeExp Λ α κ h n q)) =ᶠ[𝓝 p] 0 := by
        filter_upwards [(isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
          continuous_const).mem_nhds hp] with q hq
        change stripCutoff h δ q * (a n * rayleighModeExp Λ α κ h n q) = 0
        rw [stripCutoff_eq_zero hδ (le_of_lt hq), zero_mul]
      have hzero : iteratedFDeriv ℝ k
          (fun q ↦ stripCutoff h δ q * (a n * rayleighModeExp Λ α κ h n q)) p = 0 := by
        rw [(heq0.iteratedFDeriv ℝ k).eq_of_nhds]; simp
      rw [hzero, norm_zero]
      refine mul_nonneg (mul_nonneg (mul_nonneg ?_ hK) (Real.exp_pos _).le)
        (mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _) (Real.exp_pos _).le)
      exact Finset.sum_nonneg fun i _ ↦ by positivity [hMcut_nonneg i]
    · have hd_ge : δ ≤ p 1 - h := by linarith [not_lt.mp hp]
      have hmode_cd : ContDiff ℝ (⊤ : ℕ∞) (fun q ↦ a n * rayleighModeExp Λ α κ h n q) :=
        contDiff_const.mul (contDiff_rayleighModeExp Λ α κ h n)
      refine (norm_iteratedFDeriv_mul_le (N := ((⊤ : ℕ∞) : ℕ∞ω)) (n := k)
        (contDiff_stripCutoff h δ) hmode_cd p (mod_cast (le_top : (k : ℕ∞) ≤ ⊤))).trans ?_
      have hexp_bound := exp_neg_im_rayleighBeta_le_of_ge hδ hd_ge hB_exp n
      have hterm_bound : ∀ i ∈ Finset.range (k + 1),
          (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (stripCutoff h δ) p‖ *
            ‖iteratedFDeriv ℝ (k - i) (fun q ↦ a n * rayleighModeExp Λ α κ h n q) p‖ ≤
          ((k.choose i : ℝ) * Mcut i * Cφ ^ (k - i)) *
            (K * Real.exp (B * δ) *
              (TauCeti.CircleSobolev.weight (r + (k : ℝ)) n *
                Real.exp (-((c * δ) * |(n : ℝ)|)))) := by
        intro i hi
        have hsmul : ‖iteratedFDeriv ℝ (k - i) (fun q ↦ a n * rayleighModeExp Λ α κ h n q) p‖ ≤
            ‖a n‖ * ‖iteratedFDeriv ℝ (k - i) (rayleighModeExp Λ α κ h n) p‖ := by
          let Lmul : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ (a n)
          have hL : ‖Lmul‖ ≤ ‖a n‖ :=
            ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z ↦ by simp [Lmul]
          exact (Lmul.norm_iteratedFDeriv_comp_left (x := p)
            ((contDiff_rayleighModeExp Λ α κ h n).contDiffAt) (n := k - i) (by simp)).trans
            (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
        have hw_pow : (|quasiFreq Λ α n| + ‖rayleighBeta Λ α κ n‖) ^ (k - i) ≤
            Cφ ^ (k - i) * TauCeti.CircleSobolev.weight (k : ℝ) n := by
          calc (|quasiFreq Λ α n| + ‖rayleighBeta Λ α κ n‖) ^ (k - i)
              ≤ (Cφ * TauCeti.CircleSobolev.weight 1 n) ^ (k - i) :=
                pow_le_pow_left₀ (by positivity) (hphase n) (k - i)
            _ = Cφ ^ (k - i) * TauCeti.CircleSobolev.weight ((k - i : ℕ) : ℝ) n := by
                rw [mul_pow, TauCeti.CircleSobolev.weight_def, Real.rpow_one,
                  TauCeti.CircleSobolev.weight_def, Real.rpow_natCast]
            _ ≤ Cφ ^ (k - i) * TauCeti.CircleSobolev.weight (k : ℝ) n := by
                gcongr
                exact TauCeti.CircleSobolev.weight_le_weight (by exact_mod_cast Nat.sub_le k i) n
        have hmode2 : ‖iteratedFDeriv ℝ (k - i) (fun q ↦ a n * rayleighModeExp Λ α κ h n q) p‖ ≤
            Cφ ^ (k - i) * K * Real.exp (B * δ) *
              (TauCeti.CircleSobolev.weight (r + (k : ℝ)) n *
                Real.exp (-((c * δ) * |(n : ℝ)|))) := by
          have hprod_bound := mul_le_mul hexp_bound hw_pow (by positivity) (by positivity)
          calc ‖iteratedFDeriv ℝ (k - i) (fun q ↦ a n * rayleighModeExp Λ α κ h n q) p‖
              ≤ ‖a n‖ * (Real.exp (-((rayleighBeta Λ α κ n).im * (p 1 - h))) *
                  (|quasiFreq Λ α n| + ‖rayleighBeta Λ α κ n‖) ^ (k - i)) :=
                hsmul.trans (mul_le_mul_of_nonneg_left
                  (norm_iteratedFDeriv_rayleighModeExp_le Λ α κ h n (k - i) p) (norm_nonneg _))
            _ ≤ (K * TauCeti.CircleSobolev.weight r n) *
                  ((Real.exp (B * δ) * Real.exp (-((c * δ) * |(n : ℝ)|))) *
                    (Cφ ^ (k - i) * TauCeti.CircleSobolev.weight (k : ℝ) n)) :=
                mul_le_mul (ha n) hprod_bound (by positivity)
                  (mul_nonneg hK (TauCeti.CircleSobolev.weight_nonneg _ _))
            _ = Cφ ^ (k - i) * K * Real.exp (B * δ) *
                  (TauCeti.CircleSobolev.weight (r + (k : ℝ)) n *
                    Real.exp (-((c * δ) * |(n : ℝ)|))) := by
                rw [TauCeti.CircleSobolev.weight_add]; ring
        have hchoose : (0 : ℝ) ≤ (k.choose i : ℝ) := Nat.cast_nonneg _
        calc (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (stripCutoff h δ) p‖ *
              ‖iteratedFDeriv ℝ (k - i) (fun q ↦ a n * rayleighModeExp Λ α κ h n q) p‖
            ≤ (k.choose i : ℝ) * Mcut i *
                (Cφ ^ (k - i) * K * Real.exp (B * δ) *
                  (TauCeti.CircleSobolev.weight (r + (k : ℝ)) n *
                    Real.exp (-((c * δ) * |(n : ℝ)|)))) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hMcut i p) hchoose) hmode2
                (norm_nonneg _) (mul_nonneg hchoose (hMcut_nonneg i))
          _ = ((k.choose i : ℝ) * Mcut i * Cφ ^ (k - i)) *
                (K * Real.exp (B * δ) *
                  (TauCeti.CircleSobolev.weight (r + (k : ℝ)) n *
                    Real.exp (-((c * δ) * |(n : ℝ)|)))) := by ring
      calc ∑ i ∈ Finset.range (k + 1),
            (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (stripCutoff h δ) p‖ *
              ‖iteratedFDeriv ℝ (k - i) (fun q ↦ a n * rayleighModeExp Λ α κ h n q) p‖
          ≤ ∑ i ∈ Finset.range (k + 1),
              ((k.choose i : ℝ) * Mcut i * Cφ ^ (k - i)) *
                (K * Real.exp (B * δ) *
                  (TauCeti.CircleSobolev.weight (r + (k : ℝ)) n *
                    Real.exp (-((c * δ) * |(n : ℝ)|)))) := Finset.sum_le_sum hterm_bound
        _ = v k n := by dsimp only [v]; rw [← Finset.sum_mul]; ring

private lemma contDiffOn_weightedRayleigh {Λ α κ h r K : ℝ} (hΛ : 0 < Λ) (hK : 0 ≤ K)
    {a : ℤ → ℂ} (ha : ∀ n : ℤ, ‖a n‖ ≤ K * TauCeti.CircleSobolev.weight r n) :
    ContDiffOn ℝ ∞
      (fun p : EuclideanSpace ℝ (Fin 2) ↦ ∑' n : ℤ, a n * rayleighModeExp Λ α κ h n p)
      {p : EuclideanSpace ℝ (Fin 2) | h < p 1} := by
  refine contDiffOn_of_locally_contDiffOn fun p hp ↦ ?_
  have hp_gt : h < p 1 := hp
  let δ : ℝ := (p 1 - h) / 4
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  let U : Set (EuclideanSpace ℝ (Fin 2)) := {q : EuclideanSpace ℝ (Fin 2) | h + 2 * δ < q 1}
  have hU_open : IsOpen U :=
    isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  have hpU : p ∈ U := by change h + 2 * δ < p 1; dsimp only [δ]; linarith
  refine ⟨U, hU_open, hpU, ?_⟩
  refine ((contDiff_stripCutoff_weightedRayleigh
    (α := α) (κ := κ) (h := h) hΛ hδ hK ha).contDiffOn
    (s := {q | h < q 1} ∩ U)).congr fun q hq ↦ ?_
  refine tsum_congr fun n ↦ ?_
  rw [stripCutoff_eq_one hδ (le_of_lt hq.2), one_mul]

private lemma rayleighExpansion_eq_weightedRayleigh (Λ α κ h : ℝ)
    (u : TauCeti.CircleSobolev (1 / 2) ℂ) :
    rayleighExpansion Λ α κ h u =
      fun q ↦ ∑' n : ℤ, u.coeff n * rayleighModeExp Λ α κ h n q := by
  ext q
  rw [rayleighExpansion_apply]
  exact tsum_congr fun n ↦ by rw [rayleighModeExp_eq]

private lemma norm_coeff_le_mul_weight (u : TauCeti.CircleSobolev (1 / 2) ℂ) (n : ℤ) :
    ‖u.coeff n‖ ≤ ‖u‖ * TauCeti.CircleSobolev.weight (-(1 / 2 : ℝ)) n := by
  rw [mul_comm]
  exact TauCeti.CircleSobolev.norm_coeff_le u n

private lemma norm_mul_weight1_le {a f : ℤ → ℂ} {r K C : ℝ}
    (ha : ∀ n : ℤ, ‖a n‖ ≤ K * TauCeti.CircleSobolev.weight r n)
    (hf : ∀ n : ℤ, ‖f n‖ ≤ C * TauCeti.CircleSobolev.weight 1 n) (n : ℤ) :
    ‖a n * f n‖ ≤ (K * C) * TauCeti.CircleSobolev.weight (r + 1) n := by
  rw [norm_mul]
  have h1 : 0 ≤ K * TauCeti.CircleSobolev.weight r n :=
    (norm_nonneg (a n)).trans (ha n)
  calc ‖a n‖ * ‖f n‖
      ≤ (K * TauCeti.CircleSobolev.weight r n) * (C * TauCeti.CircleSobolev.weight 1 n) :=
        mul_le_mul (ha n) (hf n) (norm_nonneg _) h1
    _ = (K * C) * (TauCeti.CircleSobolev.weight r n * TauCeti.CircleSobolev.weight 1 n) := by ring
    _ = (K * C) * TauCeti.CircleSobolev.weight (r + 1) n := by
        rw [← TauCeti.CircleSobolev.weight_add]

private lemma norm_coeff_mul_I_quasiFreq_le {Λ : ℝ} (α : ℝ) (hΛ : 0 < Λ)
    (u : TauCeti.CircleSobolev (1 / 2) ℂ) (n : ℤ) :
    ‖u.coeff n * (Complex.I * (quasiFreq Λ α n : ℂ))‖ ≤
      (‖u‖ * (|α| + 2 * Real.pi / Λ)) * TauCeti.CircleSobolev.weight (1 / 2 : ℝ) n := by
  have hf : ∀ m : ℤ,
      ‖Complex.I * (quasiFreq Λ α m : ℂ)‖ ≤
        (|α| + 2 * Real.pi / Λ) * TauCeti.CircleSobolev.weight 1 m := by
    intro m
    rw [norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact abs_quasiFreq_le_weight hΛ m
  simpa only [show (-(1 / 2 : ℝ) + 1 : ℝ) = 1 / 2 by norm_num]
    using norm_mul_weight1_le (norm_coeff_le_mul_weight u) hf n

private lemma norm_coeff_mul_I_rayleighBeta_le {Λ α κ Cβ : ℝ}
    (hCβ : ∀ n : ℤ, ‖rayleighBeta Λ α κ n‖ ≤ Cβ * TauCeti.CircleSobolev.weight 1 n)
    (u : TauCeti.CircleSobolev (1 / 2) ℂ) (n : ℤ) :
    ‖u.coeff n * (Complex.I * rayleighBeta Λ α κ n)‖ ≤
      (‖u‖ * Cβ) * TauCeti.CircleSobolev.weight (1 / 2 : ℝ) n := by
  have hf : ∀ m : ℤ, ‖Complex.I * rayleighBeta Λ α κ m‖ ≤
      Cβ * TauCeti.CircleSobolev.weight 1 m := by
    intro m
    rw [norm_mul, norm_I, one_mul]
    exact hCβ m
  simpa only [show (-(1 / 2 : ℝ) + 1 : ℝ) = 1 / 2 by norm_num]
    using norm_mul_weight1_le (norm_coeff_le_mul_weight u) hf n

/-- Smoothness (`C^∞` over `ℝ`) of the exterior Rayleigh expansion on the open upper half-plane
`{p : EuclideanSpace ℝ (Fin 2) | h < p 1}`. -/
theorem rayleighExpansion_contDiffOn {Λ α κ h : ℝ} (hΛ : 0 < Λ)
    (u : TauCeti.CircleSobolev (1 / 2) ℂ) :
    ContDiffOn ℝ ∞ (rayleighExpansion Λ α κ h u) {p : EuclideanSpace ℝ (Fin 2) | h < p 1} := by
  have ha : ∀ n : ℤ, ‖u.coeff n‖ ≤ ‖u‖ * TauCeti.CircleSobolev.weight (-(1 / 2 : ℝ)) n :=
    norm_coeff_le_mul_weight u
  refine (contDiffOn_weightedRayleigh (α := α) (κ := κ) (h := h) hΛ (norm_nonneg u) ha).congr
    fun p _ ↦ ?_
  rw [rayleighExpansion_apply]
  exact tsum_congr fun n ↦ by rw [rayleighModeExp_eq]

/-- Smoothness (`C^∞` over `ℝ`) of the first coordinate partial derivatives
`∂_j (rayleighExpansion Λ α κ h u)` on the open upper half-plane `{p | h < p 1}`. -/
theorem contDiffOn_planarPartial_rayleighExpansion {Λ α κ h : ℝ} (hΛ : 0 < Λ)
    (u : TauCeti.CircleSobolev (1 / 2) ℂ) (j : Fin 2) :
    ContDiffOn ℝ ∞ (Elasticity.planarPartial j (rayleighExpansion Λ α κ h u))
      {p : EuclideanSpace ℝ (Fin 2) | h < p 1} := by
  have hopen : IsOpen {p : EuclideanSpace ℝ (Fin 2) | h < p 1} :=
    isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  have hfd := (rayleighExpansion_contDiffOn (α := α) (κ := κ) (h := h) hΛ u).fderiv_of_isOpen
    hopen (m := ∞) (by simp)
  exact (ContinuousLinearMap.apply ℝ ℂ (Elasticity.planarBasis j)).contDiff.comp_contDiffOn hfd

/-- Continuity of the first coordinate partial derivatives `∂_j (rayleighExpansion Λ α κ h u)` on
the open upper half-plane `{p | h < p 1}`. -/
theorem continuousOn_planarPartial_rayleighExpansion {Λ α κ h : ℝ} (hΛ : 0 < Λ)
    (u : TauCeti.CircleSobolev (1 / 2) ℂ) (j : Fin 2) :
    ContinuousOn (Elasticity.planarPartial j (rayleighExpansion Λ α κ h u))
      {p : EuclideanSpace ℝ (Fin 2) | h < p 1} :=
  (contDiffOn_planarPartial_rayleighExpansion hΛ u j).continuousOn

/-- Continuity of the second coordinate partial derivatives
`∂_{j₁} (∂_{j₂} (rayleighExpansion Λ α κ h u))` on the open upper half-plane `{p | h < p 1}`. -/
theorem continuousOn_planarPartial_second_rayleighExpansion {Λ α κ h : ℝ} (hΛ : 0 < Λ)
    (u : TauCeti.CircleSobolev (1 / 2) ℂ) (j₁ j₂ : Fin 2) :
    ContinuousOn
      (Elasticity.planarPartial j₁ (Elasticity.planarPartial j₂ (rayleighExpansion Λ α κ h u)))
      {p : EuclideanSpace ℝ (Fin 2) | h < p 1} := by
  have hopen : IsOpen {p : EuclideanSpace ℝ (Fin 2) | h < p 1} :=
    isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  have h1 := contDiffOn_planarPartial_rayleighExpansion (α := α) (κ := κ) (h := h) hΛ u j₂
  have hfd := h1.fderiv_of_isOpen hopen (m := 0) (by simp)
  exact
    (ContinuousLinearMap.apply ℝ ℂ (Elasticity.planarBasis j₁)).continuous.comp_continuousOn
      hfd.continuousOn

private lemma summable_weightedRayleigh {Λ α κ h r K : ℝ} (hΛ : 0 < Λ) (hK : 0 ≤ K)
    {a : ℤ → ℂ} (ha : ∀ n : ℤ, ‖a n‖ ≤ K * TauCeti.CircleSobolev.weight r n)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : h < p 1) :
    Summable (fun n : ℤ ↦ ‖a n * rayleighModeExp Λ α κ h n p‖) := by
  obtain ⟨c, B, hc, -, hB_exp, -⟩ := exists_evanescent_exp_bound (α := α) (κ := κ) hΛ
  let d := p 1 - h
  have hd : 0 < d := sub_pos.mpr hp
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((TauCeti.CircleSobolev.summable_weight_mul_exp_neg r (mul_pos hc hd)).mul_left
      (K * Real.exp (B * d)))
  rw [norm_mul, norm_rayleighModeExp_eq]
  have hexp : Real.exp (-((rayleighBeta Λ α κ n).im * d)) ≤
      Real.exp (B * d) * Real.exp (-((c * d) * |(n : ℝ)|)) := by
    have h1 := hB_exp n d hd.le
    rw [norm_exp_I_mul_rayleighBeta_eq] at h1
    exact h1.trans_eq (by rw [← Real.exp_add]; congr 1; ring)
  calc ‖a n‖ * Real.exp (-((rayleighBeta Λ α κ n).im * d))
      ≤ (K * TauCeti.CircleSobolev.weight r n) *
          (Real.exp (B * d) * Real.exp (-((c * d) * |(n : ℝ)|))) :=
        mul_le_mul (ha n) hexp (Real.exp_pos _).le
          (mul_nonneg hK (TauCeti.CircleSobolev.weight_nonneg _ _))
    _ = K * Real.exp (B * d) *
          (TauCeti.CircleSobolev.weight r n * Real.exp (-((c * d) * |(n : ℝ)|))) := by ring

private lemma hasFDerivAt_weightedRayleigh {Λ α κ h r K : ℝ} (hΛ : 0 < Λ) (hK : 0 ≤ K)
    {a : ℤ → ℂ} (ha : ∀ n : ℤ, ‖a n‖ ≤ K * TauCeti.CircleSobolev.weight r n)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : h < p 1) :
    HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ ∑' n : ℤ, a n * rayleighModeExp Λ α κ h n q)
      (∑' n : ℤ, (a n * rayleighModeExp Λ α κ h n p) • rayleighPhaseCLM Λ α κ n) p := by
  let δ : ℝ := (p 1 - h) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  let s : Set (EuclideanSpace ℝ (Fin 2)) := {q : EuclideanSpace ℝ (Fin 2) | h + δ < q 1}
  have hs_open : IsOpen s :=
    isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  have hs_conv : Convex ℝ s := by
    intro q₁ hq₁ q₂ hq₂ t₁ t₂ ht₁ ht₂ ht
    change h + δ < (t₁ • q₁ + t₂ • q₂) 1
    have h1 : h + δ < q₁ 1 := hq₁
    have h2 : h + δ < q₂ 1 := hq₂
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    by_cases ht₁0 : t₁ = 0
    · subst ht₁0; simp only [zero_add] at ht; subst ht; linarith
    · have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁ (Ne.symm ht₁0)
      have hmul1 : t₁ * (h + δ) < t₁ * q₁ 1 := mul_lt_mul_of_pos_left h1 ht₁_pos
      have hmul2 : t₂ * (h + δ) ≤ t₂ * q₂ 1 := mul_le_mul_of_nonneg_left h2.le ht₂
      have hsum : (t₁ + t₂) * (h + δ) = h + δ := by rw [ht, one_mul]
      linarith
  obtain ⟨Cφ, hCφ0, hphase⟩ := exists_rayleighPhase_weight_bound (α := α) (κ := κ) hΛ
  obtain ⟨c, B, hc, -, hB_exp, -⟩ := exists_evanescent_exp_bound (α := α) (κ := κ) hΛ
  let bound : ℤ → ℝ := fun n ↦
    K * Cφ * Real.exp (B * δ) *
      (TauCeti.CircleSobolev.weight (r + 1) n * Real.exp (-((c * δ) * |(n : ℝ)|)))
  have hbound_sum : Summable bound :=
    (TauCeti.CircleSobolev.summable_weight_mul_exp_neg (r + 1) (mul_pos hc hδ)).mul_left _
  have hps : p ∈ s := by change h + δ < p 1; dsimp only [δ]; linarith
  refine hasFDerivAt_tsum_of_isPreconnected (u := bound)
    (f := fun n q ↦ a n * rayleighModeExp Λ α κ h n q)
    (f' := fun n q ↦ (a n * rayleighModeExp Λ α κ h n q) • rayleighPhaseCLM Λ α κ n)
    hbound_sum hs_open hs_conv.isPreconnected ?_ ?_ hps
    (summable_weightedRayleigh (α := α) (κ := κ) (h := h) hΛ hK ha hp).of_norm hps
  · intro n q _
    refine ((hasFDerivAt_rayleighModeExp Λ α κ h n q).const_mul (a n)).congr_fderiv ?_
    ext v; simp [mul_assoc]
  · intro n q hq
    have hq_ge : δ ≤ q 1 - h := by have : h + δ < q 1 := hq; linarith
    rw [norm_smul, norm_mul, norm_rayleighModeExp_eq]
    have hexp := exp_neg_im_rayleighBeta_le_of_ge hδ hq_ge hB_exp n
    have hφ := (norm_rayleighPhaseCLM_le Λ α κ n).trans (hphase n)
    calc ‖a n‖ * Real.exp (-((rayleighBeta Λ α κ n).im * (q 1 - h))) *
            ‖rayleighPhaseCLM Λ α κ n‖
        ≤ (K * TauCeti.CircleSobolev.weight r n) *
            (Real.exp (B * δ) * Real.exp (-((c * δ) * |(n : ℝ)|))) *
            (Cφ * TauCeti.CircleSobolev.weight 1 n) := by
          refine mul_le_mul (mul_le_mul (ha n) hexp (Real.exp_pos _).le
            (mul_nonneg hK (TauCeti.CircleSobolev.weight_nonneg _ _))) hφ (norm_nonneg _) ?_
          positivity [TauCeti.CircleSobolev.weight_nonneg r n]
      _ = bound n := by dsimp only [bound]; rw [TauCeti.CircleSobolev.weight_add]; ring

private lemma summable_weightedRayleigh_fderiv {Λ α κ h r K : ℝ} (hΛ : 0 < Λ) (hK : 0 ≤ K)
    {a : ℤ → ℂ} (ha : ∀ n : ℤ, ‖a n‖ ≤ K * TauCeti.CircleSobolev.weight r n)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : h < p 1) :
    Summable (fun n : ℤ ↦
      (a n * rayleighModeExp Λ α κ h n p) • rayleighPhaseCLM Λ α κ n) := by
  obtain ⟨Cφ, hCφ0, hphase⟩ := exists_rayleighPhase_weight_bound (α := α) (κ := κ) hΛ
  have hf_bound : ∀ n : ℤ,
      ‖((TauCeti.CircleSobolev.weight 1 n * Cφ : ℝ) : ℂ)‖ ≤
        Cφ * TauCeti.CircleSobolev.weight 1 n := by
    intro n
    rw [Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _) hCφ0), mul_comm]
  have hsum1 := summable_weightedRayleigh (α := α) (κ := κ) (h := h) (r := r + 1)
    (K := K * Cφ) (a := fun n ↦ a n * ((TauCeti.CircleSobolev.weight 1 n * Cφ : ℝ) : ℂ))
    hΛ (by positivity) (fun n ↦ norm_mul_weight1_le ha hf_bound n) hp
  refine Summable.of_norm_bounded hsum1 fun n ↦ ?_
  rw [norm_smul, norm_mul, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _) hCφ0)]
  have hφ : ‖rayleighPhaseCLM Λ α κ n‖ ≤ TauCeti.CircleSobolev.weight 1 n * Cφ := by
    rw [mul_comm]; exact (norm_rayleighPhaseCLM_le Λ α κ n).trans (hphase n)
  calc ‖a n‖ * ‖rayleighModeExp Λ α κ h n p‖ * ‖rayleighPhaseCLM Λ α κ n‖
      ≤ ‖a n‖ * ‖rayleighModeExp Λ α κ h n p‖ * (TauCeti.CircleSobolev.weight 1 n * Cφ) :=
        mul_le_mul_of_nonneg_left hφ (by positivity)
    _ = ‖a n‖ * (TauCeti.CircleSobolev.weight 1 n * Cφ) *
          ‖rayleighModeExp Λ α κ h n p‖ := by ring

private lemma planarPartial_zero_weightedRayleigh {Λ α κ h r K : ℝ} (hΛ : 0 < Λ) (hK : 0 ≤ K)
    {a : ℤ → ℂ} (ha : ∀ n : ℤ, ‖a n‖ ≤ K * TauCeti.CircleSobolev.weight r n)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : h < p 1) :
    Elasticity.planarPartial 0 (fun q ↦ ∑' n : ℤ, a n * rayleighModeExp Λ α κ h n q) p =
      ∑' n : ℤ, (a n * (Complex.I * (quasiFreq Λ α n : ℂ))) * rayleighModeExp Λ α κ h n p := by
  have hfd := hasFDerivAt_weightedRayleigh (α := α) (κ := κ) (h := h) hΛ hK ha hp
  rw [hfd.planarPartial]
  have hs := summable_weightedRayleigh_fderiv (α := α) (κ := κ) (h := h) hΛ hK ha hp
  have heval := (ContinuousLinearMap.apply ℝ ℂ (Elasticity.planarBasis 0)).map_tsum hs
  change ((ContinuousLinearMap.apply ℝ ℂ (Elasticity.planarBasis 0))
    (∑' n : ℤ, (a n * rayleighModeExp Λ α κ h n p) • rayleighPhaseCLM Λ α κ n)) = _
  rw [heval]
  refine tsum_congr fun n ↦ ?_
  have hne : (1 : Fin 2) ≠ (0 : Fin 2) := by decide
  simp only [ContinuousLinearMap.apply_apply, smul_apply,
    rayleighPhaseCLM_apply, Elasticity.planarBasis_apply, ↓reduceIte, hne,
    ofReal_one, mul_one, ofReal_zero, mul_zero, add_zero, smul_eq_mul]
  ring

private lemma planarPartial_one_weightedRayleigh {Λ α κ h r K : ℝ} (hΛ : 0 < Λ) (hK : 0 ≤ K)
    {a : ℤ → ℂ} (ha : ∀ n : ℤ, ‖a n‖ ≤ K * TauCeti.CircleSobolev.weight r n)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : h < p 1) :
    Elasticity.planarPartial 1 (fun q ↦ ∑' n : ℤ, a n * rayleighModeExp Λ α κ h n q) p =
      ∑' n : ℤ, (a n * (Complex.I * rayleighBeta Λ α κ n)) * rayleighModeExp Λ α κ h n p := by
  have hfd := hasFDerivAt_weightedRayleigh (α := α) (κ := κ) (h := h) hΛ hK ha hp
  rw [hfd.planarPartial]
  have hs := summable_weightedRayleigh_fderiv (α := α) (κ := κ) (h := h) hΛ hK ha hp
  have heval := (ContinuousLinearMap.apply ℝ ℂ (Elasticity.planarBasis 1)).map_tsum hs
  change ((ContinuousLinearMap.apply ℝ ℂ (Elasticity.planarBasis 1))
    (∑' n : ℤ, (a n * rayleighModeExp Λ α κ h n p) • rayleighPhaseCLM Λ α κ n)) = _
  rw [heval]
  refine tsum_congr fun n ↦ ?_
  have hne : (0 : Fin 2) ≠ (1 : Fin 2) := by decide
  simp only [ContinuousLinearMap.apply_apply, smul_apply,
    rayleighPhaseCLM_apply, Elasticity.planarBasis_apply, hne, ↓reduceIte,
    ofReal_zero, mul_zero, zero_add, ofReal_one, mul_one, smul_eq_mul]
  ring

/-- Termwise horizontal derivative `∂_0 u` of the exterior Rayleigh expansion at any point
`p` in the open upper half-plane `{p | h < p 1}`. -/
theorem planarPartial_zero_rayleighExpansion {Λ α κ h : ℝ} (hΛ : 0 < Λ)
    (u : TauCeti.CircleSobolev (1 / 2) ℂ) {p : EuclideanSpace ℝ (Fin 2)} (hp : h < p 1) :
    Elasticity.planarPartial 0 (rayleighExpansion Λ α κ h u) p =
      ∑' n : ℤ, (u.coeff n * (Complex.I * (quasiFreq Λ α n : ℂ))) *
        Complex.exp (Complex.I * (quasiFreq Λ α n : ℂ) * (p 0 : ℂ) +
          Complex.I * rayleighBeta Λ α κ n * ((p 1 - h : ℝ) : ℂ)) := by
  rw [rayleighExpansion_eq_weightedRayleigh,
    planarPartial_zero_weightedRayleigh hΛ (norm_nonneg u) (norm_coeff_le_mul_weight u) hp]
  exact tsum_congr fun n ↦ by rw [rayleighModeExp_eq]

/-- Termwise vertical derivative `∂_1 u` of the exterior Rayleigh expansion at any point
`p` in the open upper half-plane `{p | h < p 1}`. -/
theorem planarPartial_one_rayleighExpansion {Λ α κ h : ℝ} (hΛ : 0 < Λ)
    (u : TauCeti.CircleSobolev (1 / 2) ℂ) {p : EuclideanSpace ℝ (Fin 2)} (hp : h < p 1) :
    Elasticity.planarPartial 1 (rayleighExpansion Λ α κ h u) p =
      ∑' n : ℤ, (u.coeff n * (Complex.I * rayleighBeta Λ α κ n)) *
        Complex.exp (Complex.I * (quasiFreq Λ α n : ℂ) * (p 0 : ℂ) +
          Complex.I * rayleighBeta Λ α κ n * ((p 1 - h : ℝ) : ℂ)) := by
  rw [rayleighExpansion_eq_weightedRayleigh,
    planarPartial_one_weightedRayleigh hΛ (norm_nonneg u) (norm_coeff_le_mul_weight u) hp]
  exact tsum_congr fun n ↦ by rw [rayleighModeExp_eq]

/-- Pointwise Helmholtz equation `Δ u(p) + κ² u(p) = 0` satisfied by `rayleighExpansion` at every
point `p` in the open upper half-plane `{p | h < p 1}`. -/
theorem planarScalarLaplacian_rayleighExpansion {Λ α κ h : ℝ} (hΛ : 0 < Λ)
    (u : TauCeti.CircleSobolev (1 / 2) ℂ) {p : EuclideanSpace ℝ (Fin 2)} (hp : h < p 1) :
    Elasticity.planarScalarLaplacian (rayleighExpansion Λ α κ h u) p +
      ((κ ^ 2 : ℝ) : ℂ) * rayleighExpansion Λ α κ h u p = 0 := by
  have heq_fn := rayleighExpansion_eq_weightedRayleigh Λ α κ h u
  have ha0 := norm_coeff_le_mul_weight u
  obtain ⟨Cβ, hCβ0, hCβ⟩ := norm_rayleighBeta_le_weight (Λ := Λ) (α := α) (κ := κ) hΛ
  let Cα : ℝ := |α| + 2 * Real.pi / Λ
  have hCα0 : 0 ≤ Cα := by positivity
  have ha_x := norm_coeff_mul_I_quasiFreq_le α hΛ u
  have ha_y := norm_coeff_mul_I_rayleighBeta_le hCβ u
  have hU_nhds : {q : EuclideanSpace ℝ (Fin 2) | h < q 1} ∈ 𝓝 p :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).mem_nhds hp
  have hdx_eq : Elasticity.planarPartial 0 (rayleighExpansion Λ α κ h u) =ᶠ[𝓝 p]
      fun q ↦ ∑' n : ℤ,
        (u.coeff n * (Complex.I * (quasiFreq Λ α n : ℂ))) * rayleighModeExp Λ α κ h n q := by
    filter_upwards [hU_nhds] with q hq
    rw [heq_fn]
    exact planarPartial_zero_weightedRayleigh hΛ (norm_nonneg u) ha0 hq
  have hdy_eq : Elasticity.planarPartial 1 (rayleighExpansion Λ α κ h u) =ᶠ[𝓝 p]
      fun q ↦ ∑' n : ℤ,
        (u.coeff n * (Complex.I * rayleighBeta Λ α κ n)) * rayleighModeExp Λ α κ h n q := by
    filter_upwards [hU_nhds] with q hq
    rw [heq_fn]
    exact planarPartial_one_weightedRayleigh hΛ (norm_nonneg u) ha0 hq
  have hdxx : Elasticity.planarPartial 0
      (Elasticity.planarPartial 0 (rayleighExpansion Λ α κ h u)) p =
      ∑' n : ℤ, ((u.coeff n * (Complex.I * (quasiFreq Λ α n : ℂ))) *
        (Complex.I * (quasiFreq Λ α n : ℂ))) * rayleighModeExp Λ α κ h n p := by
    rw [Elasticity.planarPartial_congr_nhds 0 hdx_eq]
    exact planarPartial_zero_weightedRayleigh hΛ (by positivity) ha_x hp
  have hdyy : Elasticity.planarPartial 1
      (Elasticity.planarPartial 1 (rayleighExpansion Λ α κ h u)) p =
      ∑' n : ℤ, ((u.coeff n * (Complex.I * rayleighBeta Λ α κ n)) *
        (Complex.I * rayleighBeta Λ α κ n)) * rayleighModeExp Λ α κ h n p := by
    rw [Elasticity.planarPartial_congr_nhds 1 hdy_eq]
    exact planarPartial_one_weightedRayleigh hΛ (by positivity) ha_y hp
  have hα_bd : ∀ n : ℤ,
      ‖Complex.I * (quasiFreq Λ α n : ℂ)‖ ≤ Cα * TauCeti.CircleSobolev.weight 1 n := by
    intro n
    rw [norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact abs_quasiFreq_le_weight hΛ n
  have hβ_bd : ∀ n : ℤ,
      ‖Complex.I * rayleighBeta Λ α κ n‖ ≤ Cβ * TauCeti.CircleSobolev.weight 1 n := by
    intro n; rw [norm_mul, norm_I, one_mul]; exact hCβ n
  have hs_xx : Summable (fun n : ℤ ↦
      ((u.coeff n * (Complex.I * (quasiFreq Λ α n : ℂ))) *
        (Complex.I * (quasiFreq Λ α n : ℂ))) * rayleighModeExp Λ α κ h n p) :=
    (summable_weightedRayleigh (α := α) (κ := κ) (h := h) (r := 3 / 2)
      (K := ‖u‖ * Cα * Cα) hΛ (by positivity) (fun n ↦ by
        simpa only [show (1 / 2 + 1 : ℝ) = 3 / 2 by norm_num] using
          norm_mul_weight1_le ha_x hα_bd n) hp).of_norm
  have hs_yy : Summable (fun n : ℤ ↦
      ((u.coeff n * (Complex.I * rayleighBeta Λ α κ n)) *
        (Complex.I * rayleighBeta Λ α κ n)) * rayleighModeExp Λ α κ h n p) :=
    (summable_weightedRayleigh (α := α) (κ := κ) (h := h) (r := 3 / 2)
      (K := ‖u‖ * Cβ * Cβ) hΛ (by positivity) (fun n ↦ by
        simpa only [show (1 / 2 + 1 : ℝ) = 3 / 2 by norm_num] using
          norm_mul_weight1_le ha_y hβ_bd n) hp).of_norm
  have hs_0_base : Summable (fun n : ℤ ↦ u.coeff n * rayleighModeExp Λ α κ h n p) :=
    (summable_weightedRayleigh (α := α) (κ := κ) (h := h) hΛ (norm_nonneg u) ha0 hp).of_norm
  have hs_0 : Summable (fun n : ℤ ↦
      ((κ ^ 2 : ℝ) : ℂ) * (u.coeff n * rayleighModeExp Λ α κ h n p)) :=
    hs_0_base.mul_left _
  rw [Elasticity.planarScalarLaplacian_def, hdxx, hdyy, heq_fn]
  dsimp only
  rw [← hs_0_base.tsum_mul_left, ← hs_xx.tsum_add hs_yy, ← (hs_xx.add hs_yy).tsum_add hs_0]
  have hzero_term : ∀ n : ℤ,
      ((u.coeff n * (Complex.I * (quasiFreq Λ α n : ℂ))) *
          (Complex.I * (quasiFreq Λ α n : ℂ))) * rayleighModeExp Λ α κ h n p +
        ((u.coeff n * (Complex.I * rayleighBeta Λ α κ n)) *
          (Complex.I * rayleighBeta Λ α κ n)) * rayleighModeExp Λ α κ h n p +
        ((κ ^ 2 : ℝ) : ℂ) * (u.coeff n * rayleighModeExp Λ α κ h n p) = 0 := by
    intro n
    have hdisp := rayleighBeta_sq Λ α κ n
    push_cast
    calc ((u.coeff n * (Complex.I * (quasiFreq Λ α n : ℂ))) *
            (Complex.I * (quasiFreq Λ α n : ℂ))) * rayleighModeExp Λ α κ h n p +
          ((u.coeff n * (Complex.I * rayleighBeta Λ α κ n)) *
            (Complex.I * rayleighBeta Λ α κ n)) * rayleighModeExp Λ α κ h n p +
          (κ : ℂ) ^ 2 * (u.coeff n * rayleighModeExp Λ α κ h n p)
        = u.coeff n * rayleighModeExp Λ α κ h n p *
            (Complex.I ^ 2 * (quasiFreq Λ α n : ℂ) ^ 2 +
              Complex.I ^ 2 * rayleighBeta Λ α κ n ^ 2 + (κ : ℂ) ^ 2) := by ring
      _ = 0 := by rw [Complex.I_sq, hdisp]; ring
  simp_rw [hzero_term, tsum_zero]

/-! ### 2. Slice Orthogonality, Parseval Identities, Uniqueness, and Evanescent Decay -/

private lemma rayleighModeExp_slice (Λ α κ h x y : ℝ) (n : ℤ) :
    rayleighModeExp Λ α κ h n (Elasticity.planarRealVecMk x y) =
      Complex.exp (Complex.I * rayleighBeta Λ α κ n * ((y - h : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (quasiFreq Λ α n : ℂ) * (x : ℂ)) := by
  rw [rayleighModeExp_eq, Elasticity.planarRealVecMk_zero_apply,
    Elasticity.planarRealVecMk_one_apply, Complex.exp_add, mul_comm]

private lemma star_exp_I_mul_real (r : ℝ) :
    star (Complex.exp (Complex.I * (r : ℂ))) = Complex.exp (-Complex.I * (r : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  simp

private lemma intervalIntegral_exp_sub_quasiFreq {Λ α : ℝ} (hΛ : 0 < Λ) (m n : ℤ) :
    (∫ x in (0 : ℝ)..Λ,
      Complex.exp (Complex.I * ((quasiFreq Λ α m - quasiFreq Λ α n : ℝ) : ℂ) * (x : ℂ))) =
      if m = n then (Λ : ℂ) else 0 := by
  by_cases hmn : m = n
  · subst hmn; simp
  · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hmn]
    have hdiff : quasiFreq Λ α m - quasiFreq Λ α n =
        2 * Real.pi / Λ * ((m - n : ℤ) : ℝ) := by
      rw [quasiFreq_apply, quasiFreq_apply, Int.cast_sub]; ring
    let c : ℂ := Complex.I * ((quasiFreq Λ α m - quasiFreq Λ α n : ℝ) : ℂ)
    have hc_ne : c ≠ 0 := by
      dsimp only [c]; rw [hdiff]
      refine mul_ne_zero Complex.I_ne_zero ?_
      rw [ofReal_ne_zero]
      exact mul_ne_zero (by positivity) (Int.cast_ne_zero.mpr (sub_ne_zero.mpr hmn))
    rw [integral_exp_mul_complex hc_ne]
    have hexpΛ : Complex.exp (c * (Λ : ℂ)) = 1 := by
      have hcΛ : c * (Λ : ℂ) = ((m - n : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
        dsimp only [c]; rw [hdiff]
        have hΛc : (Λ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hΛ.ne'
        push_cast; field_simp [hΛc]
      rw [hcΛ]; exact Complex.exp_int_mul_two_pi_mul_I (m - n)
    simp [hexpΛ]

private lemma intervalIntegral_weightedRayleigh_mul_star {Λ α κ h y r K : ℝ}
    (hΛ : 0 < Λ) (hy : h < y) (hK : 0 ≤ K) {a : ℤ → ℂ}
    (ha : ∀ n : ℤ, ‖a n‖ ≤ K * TauCeti.CircleSobolev.weight r n) {g : ℝ → ℂ}
    (hg : ContinuousOn g (Set.uIcc 0 Λ)) :
    (∫ x in (0 : ℝ)..Λ,
      (∑' n : ℤ, a n * rayleighModeExp Λ α κ h n (Elasticity.planarRealVecMk x y)) *
        star (g x)) =
      ∑' n : ℤ, a n * Complex.exp (Complex.I * rayleighBeta Λ α κ n * ((y - h : ℝ) : ℂ)) *
        star (∫ x in (0 : ℝ)..Λ,
          g x * Complex.exp (-Complex.I * (quasiFreq Λ α n : ℂ) * (x : ℂ))) := by
  obtain ⟨c, B, hc, -, hB_exp, -⟩ := exists_evanescent_exp_bound (α := α) (κ := κ) hΛ
  let d : ℝ := y - h
  have hd : 0 < d := sub_pos.mpr hy
  obtain ⟨M, hM⟩ := isCompact_uIcc.exists_bound_of_continuousOn hg
  have hM0 : 0 ≤ max M 0 := le_max_right _ _
  let F : ℤ → ℝ → ℂ := fun n x ↦
    a n * rayleighModeExp Λ α κ h n (Elasticity.planarRealVecMk x y) * star (g x)
  have hF_bound : ∀ (n : ℤ) (x : ℝ), x ∈ Set.uIcc 0 Λ →
      ‖F n x‖ ≤ (K * Real.exp (B * d) * max M 0) *
        (TauCeti.CircleSobolev.weight r n * Real.exp (-((c * d) * |(n : ℝ)|))) := by
    intro n x hx
    dsimp only [F]
    rw [norm_mul, norm_mul, norm_star, norm_rayleighModeExp_eq,
      Elasticity.planarRealVecMk_one_apply]
    have hexp : Real.exp (-((rayleighBeta Λ α κ n).im * d)) ≤
        Real.exp (B * d) * Real.exp (-((c * d) * |(n : ℝ)|)) := by
      have h1 := hB_exp n d hd.le
      rw [norm_exp_I_mul_rayleighBeta_eq] at h1
      exact h1.trans_eq (by rw [← Real.exp_add]; congr 1; ring)
    have hgx : ‖g x‖ ≤ max M 0 := (hM x hx).trans (le_max_left _ _)
    calc ‖a n‖ * Real.exp (-((rayleighBeta Λ α κ n).im * d)) * ‖g x‖
        ≤ (K * TauCeti.CircleSobolev.weight r n) *
            (Real.exp (B * d) * Real.exp (-((c * d) * |(n : ℝ)|))) * max M 0 :=
          mul_le_mul (mul_le_mul (ha n) hexp (Real.exp_pos _).le
            (mul_nonneg hK (TauCeti.CircleSobolev.weight_nonneg _ _))) hgx (norm_nonneg _)
            (by positivity [TauCeti.CircleSobolev.weight_nonneg r n])
      _ = (K * Real.exp (B * d) * max M 0) *
            (TauCeti.CircleSobolev.weight r n * Real.exp (-((c * d) * |(n : ℝ)|))) := by ring
  have hF_int : ∀ n : ℤ, Integrable (F n) (volume.restrict (Set.Ioc 0 Λ)) := by
    intro n
    have hcont : ContinuousOn (F n) (Set.uIcc 0 Λ) :=
      (continuousOn_const.mul ((contDiff_rayleighModeExp Λ α κ h n).continuous.comp
        (continuous_planarRealVecMk_slice y)).continuousOn).mul hg.star
    exact (hcont.intervalIntegrable).1
  have hF_sum_int : Summable fun n : ℤ ↦ ∫ x in Set.Ioc 0 Λ, ‖F n x‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) ((TauCeti.CircleSobolev.summable_weight_mul_exp_neg r
        (mul_pos hc hd)).mul_left (Λ * (K * Real.exp (B * d) * max M 0)))
    have hle : (∫ x in Set.Ioc 0 Λ, ‖F n x‖) ≤
        ∫ _ in Set.Ioc 0 Λ, (K * Real.exp (B * d) * max M 0) *
          (TauCeti.CircleSobolev.weight r n * Real.exp (-((c * d) * |(n : ℝ)|))) := by
      refine setIntegral_mono_on (hF_int n).norm (integrableOn_const measure_Ioc_lt_top.ne)
        measurableSet_Ioc fun x hx ↦ hF_bound n x ?_
      rw [Set.uIcc_of_le hΛ.le]
      exact ⟨hx.1.le, hx.2⟩
    refine hle.trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hΛ.le, sub_zero]
    ring
  have hpw : ∀ x : ℝ,
      (∑' n : ℤ, a n * rayleighModeExp Λ α κ h n (Elasticity.planarRealVecMk x y)) *
        star (g x) = ∑' n : ℤ, F n x := by
    intro x
    have hs := (summable_weightedRayleigh (α := α) (κ := κ) (h := h)
      (p := Elasticity.planarRealVecMk x y) hΛ hK ha (by simp [hy])).of_norm
    rw [← hs.tsum_mul_right]
  simp_rw [hpw]
  conv_lhs => rw [intervalIntegral.integral_of_le hΛ.le]
  rw [← integral_tsum_of_summable_integral_norm hF_int hF_sum_int]
  refine tsum_congr fun n ↦ ?_
  rw [← intervalIntegral.integral_of_le hΛ.le]
  have heq_n : (fun x : ℝ ↦ F n x) = fun x : ℝ ↦
      (a n * Complex.exp (Complex.I * rayleighBeta Λ α κ n * ((y - h : ℝ) : ℂ))) *
        star (g x * Complex.exp (-Complex.I * (quasiFreq Λ α n : ℂ) * (x : ℂ))) := by
    ext x
    dsimp only [F]
    rw [rayleighModeExp_slice, star_mul', ← mul_assoc]
    have hst : star (Complex.exp (-Complex.I * (quasiFreq Λ α n : ℂ) * (x : ℂ))) =
        Complex.exp (Complex.I * (quasiFreq Λ α n : ℂ) * (x : ℂ)) := by
      have harg : -Complex.I * (quasiFreq Λ α n : ℂ) * (x : ℂ) =
          -Complex.I * ((quasiFreq Λ α n * x : ℝ) : ℂ) := by push_cast; ring
      have harg2 : Complex.I * (quasiFreq Λ α n : ℂ) * (x : ℂ) =
          Complex.I * ((quasiFreq Λ α n * x : ℝ) : ℂ) := by push_cast; ring
      rw [harg, harg2, ← star_exp_I_mul_real, star_star]
    rw [hst]
    ring
  rw [heq_n, intervalIntegral.integral_const_mul]
  congr 1
  simpa only [Complex.star_def] using
    (intervalIntegral.intervalIntegral_conj
      (f := fun x : ℝ ↦ g x * Complex.exp (-Complex.I * (quasiFreq Λ α n : ℂ) * (x : ℂ)))
      (a := 0) (b := Λ) (μ := volume))

private lemma intervalIntegral_weightedRayleigh_mul_exp_neg {Λ α κ h y r K : ℝ}
    (hΛ : 0 < Λ) (hy : h < y) (hK : 0 ≤ K) {a : ℤ → ℂ}
    (ha : ∀ n : ℤ, ‖a n‖ ≤ K * TauCeti.CircleSobolev.weight r n) (n : ℤ) :
    (∫ x in (0 : ℝ)..Λ,
      (∑' m : ℤ, a m * rayleighModeExp Λ α κ h m (Elasticity.planarRealVecMk x y)) *
        Complex.exp (-Complex.I * (quasiFreq Λ α n : ℂ) * (x : ℂ))) =
      (Λ : ℂ) * a n * Complex.exp (Complex.I * rayleighBeta Λ α κ n * ((y - h : ℝ) : ℂ)) := by
  have h1 := intervalIntegral_weightedRayleigh_mul_star (α := α) (κ := κ) (h := h) hΛ hy hK ha
    (g := fun x ↦ Complex.exp (Complex.I * (quasiFreq Λ α n : ℂ) * (x : ℂ)))
    (by fun_prop : Continuous fun x : ℝ ↦
      Complex.exp (Complex.I * (quasiFreq Λ α n : ℂ) * (x : ℂ))).continuousOn
  have hstar_eq : (fun x : ℝ ↦
      (∑' m : ℤ, a m * rayleighModeExp Λ α κ h m (Elasticity.planarRealVecMk x y)) *
        Complex.exp (-Complex.I * (quasiFreq Λ α n : ℂ) * (x : ℂ))) =
      fun x : ℝ ↦
        (∑' m : ℤ, a m * rayleighModeExp Λ α κ h m (Elasticity.planarRealVecMk x y)) *
          star (Complex.exp (Complex.I * (quasiFreq Λ α n : ℂ) * (x : ℂ))) := by
    ext x
    have harg1 : Complex.I * (quasiFreq Λ α n : ℂ) * (x : ℂ) =
        Complex.I * ((quasiFreq Λ α n * x : ℝ) : ℂ) := by push_cast; ring
    have harg2 : -Complex.I * (quasiFreq Λ α n : ℂ) * (x : ℂ) =
        -Complex.I * ((quasiFreq Λ α n * x : ℝ) : ℂ) := by push_cast; ring
    rw [harg1, harg2, star_exp_I_mul_real]
  rw [hstar_eq, h1]
  have hterm : ∀ m : ℤ,
      a m * Complex.exp (Complex.I * rayleighBeta Λ α κ m * ((y - h : ℝ) : ℂ)) *
        star (∫ x in (0 : ℝ)..Λ,
          Complex.exp (Complex.I * (quasiFreq Λ α n : ℂ) * (x : ℂ)) *
            Complex.exp (-Complex.I * (quasiFreq Λ α m : ℂ) * (x : ℂ))) =
        if m = n then
          (Λ : ℂ) * a n * Complex.exp (Complex.I * rayleighBeta Λ α κ n * ((y - h : ℝ) : ℂ))
        else 0 := by
    intro m
    have hexp_eq : (fun x : ℝ ↦
        Complex.exp (Complex.I * (quasiFreq Λ α n : ℂ) * (x : ℂ)) *
          Complex.exp (-Complex.I * (quasiFreq Λ α m : ℂ) * (x : ℂ))) =
        fun x : ℝ ↦
          Complex.exp (Complex.I * ((quasiFreq Λ α n - quasiFreq Λ α m : ℝ) : ℂ) * (x : ℂ)) := by
      ext x; rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp_eq, intervalIntegral_exp_sub_quasiFreq hΛ n m]
    by_cases hmn : m = n
    · subst hmn; simp only [↓reduceIte, Complex.star_def, Complex.conj_ofReal]; ring
    · have hnm : n ≠ m := Ne.symm hmn; simp [hmn, hnm]
  simp_rw [hterm, tsum_ite_eq]

/-- Horizontal slice Fourier orthogonality: integrating `rayleighExpansion Λ α κ h u (x, y)`
against `exp(-i α_n x)` over `[0, Λ]` for `y > h` recovers `Λ u_n exp(i β_n (y - h))`. -/
theorem integral_rayleighExpansion_mul_exp_neg {Λ α κ h y : ℝ} (hΛ : 0 < Λ) (hy : h < y)
    (u : TauCeti.CircleSobolev (1 / 2) ℂ) (n : ℤ) :
    (∫ x in (0 : ℝ)..Λ,
      rayleighExpansion Λ α κ h u (Elasticity.planarRealVecMk x y) *
        Complex.exp (-Complex.I * (quasiFreq Λ α n : ℂ) * (x : ℂ))) =
      (Λ : ℂ) * u.coeff n *
        Complex.exp (Complex.I * rayleighBeta Λ α κ n * ((y - h : ℝ) : ℂ)) := by
  simp_rw [rayleighExpansion_eq_weightedRayleigh]
  exact intervalIntegral_weightedRayleigh_mul_exp_neg hΛ hy (norm_nonneg u)
    (norm_coeff_le_mul_weight u) n

private lemma intervalIntegral_norm_sq_weightedRayleigh {Λ α κ h y r K : ℝ}
    (hΛ : 0 < Λ) (hy : h < y) (hK : 0 ≤ K) {a : ℤ → ℂ}
    (ha : ∀ n : ℤ, ‖a n‖ ≤ K * TauCeti.CircleSobolev.weight r n) :
    (∫ x in (0 : ℝ)..Λ,
      ‖∑' n : ℤ, a n * rayleighModeExp Λ α κ h n (Elasticity.planarRealVecMk x y)‖ ^ 2) =
      Λ * ∑' n : ℤ,
        ‖a n * Complex.exp (Complex.I * rayleighBeta Λ α κ n * ((y - h : ℝ) : ℂ))‖ ^ 2 := by
  let g : ℝ → ℂ := fun x ↦
    ∑' n : ℤ, a n * rayleighModeExp Λ α κ h n (Elasticity.planarRealVecMk x y)
  have hg_cont : Continuous g :=
    (contDiffOn_weightedRayleigh (α := α) (κ := κ) (h := h) hΛ hK ha).continuousOn.comp_continuous
      (continuous_planarRealVecMk_slice y) fun x ↦ by simp [hy]
  have hcomplex := intervalIntegral_weightedRayleigh_mul_star (α := α) (κ := κ) (h := h)
    hΛ hy hK ha hg_cont.continuousOn
  have hlhs : ((∫ x in (0 : ℝ)..Λ, ‖g x‖ ^ 2 : ℝ) : ℂ) =
      ∫ x in (0 : ℝ)..Λ, g x * star (g x) := by
    rw [← intervalIntegral.integral_ofReal]
    congr 1; ext x
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hrhs : (∑' n : ℤ,
      a n * Complex.exp (Complex.I * rayleighBeta Λ α κ n * ((y - h : ℝ) : ℂ)) *
        star (∫ x in (0 : ℝ)..Λ,
          g x * Complex.exp (-Complex.I * (quasiFreq Λ α n : ℂ) * (x : ℂ)))) =
      ((Λ * ∑' n : ℤ,
        ‖a n * Complex.exp (Complex.I * rayleighBeta Λ α κ n * ((y - h : ℝ) : ℂ))‖ ^ 2 : ℝ) :
        ℂ) := by
    dsimp only [g]
    simp_rw [intervalIntegral_weightedRayleigh_mul_exp_neg hΛ hy hK ha]
    have hterm : ∀ n : ℤ,
        a n * Complex.exp (Complex.I * rayleighBeta Λ α κ n * ((y - h : ℝ) : ℂ)) *
          star ((Λ : ℂ) * a n *
            Complex.exp (Complex.I * rayleighBeta Λ α κ n * ((y - h : ℝ) : ℂ))) =
        (Λ : ℂ) *
          ((‖a n * Complex.exp (Complex.I * rayleighBeta Λ α κ n * ((y - h : ℝ) : ℂ))‖ ^ 2 : ℝ) :
            ℂ) := by
      intro n
      set z : ℂ := a n * Complex.exp (Complex.I * rayleighBeta Λ α κ n * ((y - h : ℝ) : ℂ))
      have hz : (Λ : ℂ) * a n *
          Complex.exp (Complex.I * rayleighBeta Λ α κ n * ((y - h : ℝ) : ℂ)) =
          (Λ : ℂ) * z := by ring
      rw [hz, star_mul', Complex.star_def, Complex.conj_ofReal, ← mul_assoc, mul_comm z (Λ : ℂ),
        mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    simp_rw [hterm]
    rw [Complex.ofReal_mul, Complex.ofReal_tsum, tsum_mul_left]
  exact Complex.ofReal_injective (hlhs.trans (hcomplex.trans hrhs))

private lemma summable_norm_sq_rayleigh_mode {Λ α κ h y r K : ℝ}
    (hΛ : 0 < Λ) (hy : h < y) (hK : 0 ≤ K) {a : ℤ → ℂ}
    (ha : ∀ n : ℤ, ‖a n‖ ≤ K * TauCeti.CircleSobolev.weight r n) :
    Summable fun n : ℤ ↦
      ‖a n * Complex.exp (Complex.I * rayleighBeta Λ α κ n * ((y - h : ℝ) : ℂ))‖ ^ 2 := by
  have hs := summable_weightedRayleigh (α := α) (κ := κ) (h := h)
    (p := Elasticity.planarRealVecMk 0 y) hΛ hK ha (by simp [hy])
  have hnorm_eq : ∀ n : ℤ,
      ‖a n * Complex.exp (Complex.I * rayleighBeta Λ α κ n * ((y - h : ℝ) : ℂ))‖ =
        ‖a n * rayleighModeExp Λ α κ h n (Elasticity.planarRealVecMk 0 y)‖ := by
    intro n
    rw [norm_mul, norm_mul, norm_exp_I_mul_rayleighBeta_eq, norm_rayleighModeExp_eq,
      Elasticity.planarRealVecMk_one_apply]
  simp_rw [hnorm_eq, sq]
  exact (hs.mul_of_nonneg hs (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).comp_injective
    fun _ _ h ↦ (Prod.mk.inj h).1

/-- Horizontal slice pairing of `rayleighExpansion Λ α κ h u` at height `y > h` against
`star (g x)` for any continuous function `g` on `[0, Λ]`. -/
theorem integral_rayleighExpansion_mul_star {Λ α κ h y : ℝ} (hΛ : 0 < Λ) (hy : h < y)
    (u : TauCeti.CircleSobolev (1 / 2) ℂ) {g : ℝ → ℂ}
    (hg : ContinuousOn g (Set.uIcc 0 Λ)) :
    (∫ x in (0 : ℝ)..Λ,
      rayleighExpansion Λ α κ h u (Elasticity.planarRealVecMk x y) * star (g x)) =
      ∑' n : ℤ, u.coeff n *
        Complex.exp (Complex.I * rayleighBeta Λ α κ n * ((y - h : ℝ) : ℂ)) *
        star (∫ x in (0 : ℝ)..Λ,
          g x * Complex.exp (-Complex.I * (quasiFreq Λ α n : ℂ) * (x : ℂ))) := by
  simp_rw [rayleighExpansion_eq_weightedRayleigh]
  exact intervalIntegral_weightedRayleigh_mul_star hΛ hy (norm_nonneg u)
    (norm_coeff_le_mul_weight u) hg

/-- Horizontal slice pairing of `∂_1 (rayleighExpansion Λ α κ h u)` at height `y > h` against
`star (g x)` for any continuous function `g` on `[0, Λ]`. -/
theorem integral_planarPartial_one_rayleighExpansion_mul_star {Λ α κ h y : ℝ} (hΛ : 0 < Λ)
    (hy : h < y) (u : TauCeti.CircleSobolev (1 / 2) ℂ) {g : ℝ → ℂ}
    (hg : ContinuousOn g (Set.uIcc 0 Λ)) :
    (∫ x in (0 : ℝ)..Λ,
      Elasticity.planarPartial 1 (rayleighExpansion Λ α κ h u)
          (Elasticity.planarRealVecMk x y) * star (g x)) =
      ∑' n : ℤ, (u.coeff n * (Complex.I * rayleighBeta Λ α κ n)) *
        Complex.exp (Complex.I * rayleighBeta Λ α κ n * ((y - h : ℝ) : ℂ)) *
        star (∫ x in (0 : ℝ)..Λ,
          g x * Complex.exp (-Complex.I * (quasiFreq Λ α n : ℂ) * (x : ℂ))) := by
  obtain ⟨Cβ, hCβ0, hCβ⟩ := norm_rayleighBeta_le_weight (Λ := Λ) (α := α) (κ := κ) hΛ
  have ha_y := norm_coeff_mul_I_rayleighBeta_le hCβ u
  have heq : (fun x : ℝ ↦
      Elasticity.planarPartial 1 (rayleighExpansion Λ α κ h u)
          (Elasticity.planarRealVecMk x y) * star (g x)) =
      fun x : ℝ ↦
        (∑' n : ℤ, (u.coeff n * (Complex.I * rayleighBeta Λ α κ n)) *
          rayleighModeExp Λ α κ h n (Elasticity.planarRealVecMk x y)) * star (g x) := by
    ext x
    rw [rayleighExpansion_eq_weightedRayleigh,
      planarPartial_one_weightedRayleigh hΛ (norm_nonneg u) (norm_coeff_le_mul_weight u)
        (by simp [hy])]
  rw [heq]
  exact intervalIntegral_weightedRayleigh_mul_star hΛ hy (by positivity) ha_y hg

/-- Horizontal slice Parseval identity for `rayleighExpansion Λ α κ h u` at height `y > h`. -/
theorem integral_norm_sq_rayleighExpansion_slice {Λ α κ h y : ℝ} (hΛ : 0 < Λ) (hy : h < y)
    (u : TauCeti.CircleSobolev (1 / 2) ℂ) :
    (∫ x in (0 : ℝ)..Λ,
      ‖rayleighExpansion Λ α κ h u (Elasticity.planarRealVecMk x y)‖ ^ 2) =
      Λ * ∑' n : ℤ,
        ‖u.coeff n * Complex.exp (Complex.I * rayleighBeta Λ α κ n * ((y - h : ℝ) : ℂ))‖ ^ 2 := by
  rw [rayleighExpansion_eq_weightedRayleigh]
  exact intervalIntegral_norm_sq_weightedRayleigh hΛ hy (norm_nonneg u)
    (norm_coeff_le_mul_weight u)

/-- Horizontal slice Parseval identity for `∂_0 (rayleighExpansion Λ α κ h u)` at height
`y > h`. -/
theorem integral_norm_sq_planarPartial_zero_rayleighExpansion_slice {Λ α κ h y : ℝ}
    (hΛ : 0 < Λ) (hy : h < y) (u : TauCeti.CircleSobolev (1 / 2) ℂ) :
    (∫ x in (0 : ℝ)..Λ,
      ‖Elasticity.planarPartial 0 (rayleighExpansion Λ α κ h u)
        (Elasticity.planarRealVecMk x y)‖ ^ 2) =
      Λ * ∑' n : ℤ,
        ‖u.coeff n * (Complex.I * (quasiFreq Λ α n : ℂ)) *
          Complex.exp (Complex.I * rayleighBeta Λ α κ n * ((y - h : ℝ) : ℂ))‖ ^ 2 := by
  have ha_x := norm_coeff_mul_I_quasiFreq_le α hΛ u
  have heq : (fun x : ℝ ↦
      ‖Elasticity.planarPartial 0 (rayleighExpansion Λ α κ h u)
        (Elasticity.planarRealVecMk x y)‖ ^ 2) =
      fun x : ℝ ↦
        ‖∑' n : ℤ, (u.coeff n * (Complex.I * (quasiFreq Λ α n : ℂ))) *
          rayleighModeExp Λ α κ h n (Elasticity.planarRealVecMk x y)‖ ^ 2 := by
    ext x
    rw [rayleighExpansion_eq_weightedRayleigh,
      planarPartial_zero_weightedRayleigh hΛ (norm_nonneg u) (norm_coeff_le_mul_weight u)
        (by simp [hy])]
  rw [heq]
  exact intervalIntegral_norm_sq_weightedRayleigh hΛ hy (by positivity) ha_x

/-- Horizontal slice Parseval identity for `∂_1 (rayleighExpansion Λ α κ h u)` at height
`y > h`. -/
theorem integral_norm_sq_planarPartial_one_rayleighExpansion_slice {Λ α κ h y : ℝ}
    (hΛ : 0 < Λ) (hy : h < y) (u : TauCeti.CircleSobolev (1 / 2) ℂ) :
    (∫ x in (0 : ℝ)..Λ,
      ‖Elasticity.planarPartial 1 (rayleighExpansion Λ α κ h u)
        (Elasticity.planarRealVecMk x y)‖ ^ 2) =
      Λ * ∑' n : ℤ,
        ‖u.coeff n * (Complex.I * rayleighBeta Λ α κ n) *
          Complex.exp (Complex.I * rayleighBeta Λ α κ n * ((y - h : ℝ) : ℂ))‖ ^ 2 := by
  obtain ⟨Cβ, hCβ0, hCβ⟩ := norm_rayleighBeta_le_weight (Λ := Λ) (α := α) (κ := κ) hΛ
  have ha_y := norm_coeff_mul_I_rayleighBeta_le hCβ u
  have heq : (fun x : ℝ ↦
      ‖Elasticity.planarPartial 1 (rayleighExpansion Λ α κ h u)
        (Elasticity.planarRealVecMk x y)‖ ^ 2) =
      fun x : ℝ ↦
        ‖∑' n : ℤ, (u.coeff n * (Complex.I * rayleighBeta Λ α κ n)) *
          rayleighModeExp Λ α κ h n (Elasticity.planarRealVecMk x y)‖ ^ 2 := by
    ext x
    rw [rayleighExpansion_eq_weightedRayleigh,
      planarPartial_one_weightedRayleigh hΛ (norm_nonneg u) (norm_coeff_le_mul_weight u)
        (by simp [hy])]
  rw [heq]
  exact intervalIntegral_norm_sq_weightedRayleigh hΛ hy (by positivity) ha_y

/-- Summability of the horizontal Parseval series for `rayleighExpansion Λ α κ h u` at `y > h`. -/
theorem summable_norm_sq_rayleighExpansion_slice {Λ α κ h y : ℝ} (hΛ : 0 < Λ) (hy : h < y)
    (u : TauCeti.CircleSobolev (1 / 2) ℂ) :
    Summable fun n : ℤ ↦
      ‖u.coeff n * Complex.exp (Complex.I * rayleighBeta Λ α κ n * ((y - h : ℝ) : ℂ))‖ ^ 2 :=
  summable_norm_sq_rayleigh_mode hΛ hy (norm_nonneg u) (norm_coeff_le_mul_weight u)

/-- Summability of the horizontal Parseval series for `∂_0 (rayleighExpansion Λ α κ h u)` at
`y > h`. -/
theorem summable_norm_sq_planarPartial_zero_rayleighExpansion_slice {Λ α κ h y : ℝ}
    (hΛ : 0 < Λ) (hy : h < y) (u : TauCeti.CircleSobolev (1 / 2) ℂ) :
    Summable fun n : ℤ ↦
      ‖u.coeff n * (Complex.I * (quasiFreq Λ α n : ℂ)) *
        Complex.exp (Complex.I * rayleighBeta Λ α κ n * ((y - h : ℝ) : ℂ))‖ ^ 2 :=
  summable_norm_sq_rayleigh_mode hΛ hy (by positivity) (norm_coeff_mul_I_quasiFreq_le α hΛ u)

/-- Summability of the horizontal Parseval series for `∂_1 (rayleighExpansion Λ α κ h u)` at
`y > h`. -/
theorem summable_norm_sq_planarPartial_one_rayleighExpansion_slice {Λ α κ h y : ℝ}
    (hΛ : 0 < Λ) (hy : h < y) (u : TauCeti.CircleSobolev (1 / 2) ℂ) :
    Summable fun n : ℤ ↦
      ‖u.coeff n * (Complex.I * rayleighBeta Λ α κ n) *
        Complex.exp (Complex.I * rayleighBeta Λ α κ n * ((y - h : ℝ) : ℂ))‖ ^ 2 := by
  obtain ⟨Cβ, hCβ0, hCβ⟩ := norm_rayleighBeta_le_weight (Λ := Λ) (α := α) (κ := κ) hΛ
  exact summable_norm_sq_rayleigh_mode hΛ hy (by positivity)
    (norm_coeff_mul_I_rayleighBeta_le hCβ u)

private lemma norm_exp_I_mul_rayleighBeta_le_one {Λ α κ d : ℝ} (hd : 0 ≤ d) (n : ℤ) :
    ‖Complex.exp (Complex.I * rayleighBeta Λ α κ n * (d : ℂ))‖ ≤ 1 := by
  rw [norm_exp_I_mul_rayleighBeta_eq]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (im_rayleighBeta_nonneg Λ α κ n) hd))

/-- Uniform horizontal `L²` slice bound `∫_0^Λ ‖u(x, y)‖² dx ≤ Λ ‖u‖_{H^{1/2}}²` for `y > h`. -/
theorem rayleighExpansion_l2_slice_bound {Λ α κ h y : ℝ} (hΛ : 0 < Λ) (hy : h < y)
    (u : TauCeti.CircleSobolev (1 / 2) ℂ) :
    (∫ x in (0 : ℝ)..Λ,
      ‖rayleighExpansion Λ α κ h u (Elasticity.planarRealVecMk x y)‖ ^ 2) ≤ Λ * ‖u‖ ^ 2 := by
  rw [integral_norm_sq_rayleighExpansion_slice hΛ hy u]
  refine mul_le_mul_of_nonneg_left ?_ hΛ.le
  rw [TauCeti.CircleSobolev.norm_sq_eq_tsum]
  have hs1 := summable_norm_sq_rayleighExpansion_slice (α := α) (κ := κ) (h := h) hΛ hy u
  have hs2 := (TauCeti.CircleSobolev.hasSum_norm_sq u).summable
  refine Summable.tsum_le_tsum (fun n ↦ ?_) hs1 hs2
  have hw : 1 ≤ TauCeti.CircleSobolev.weight (2 * (1 / 2 : ℝ)) n :=
    TauCeti.CircleSobolev.one_le_weight (by norm_num) n
  have hexp : ‖Complex.exp (Complex.I * rayleighBeta Λ α κ n * ((y - h : ℝ) : ℂ))‖ ^ 2 ≤ 1 := by
    have h1 := norm_exp_I_mul_rayleighBeta_le_one (Λ := Λ) (α := α) (κ := κ) (sub_pos.mpr hy).le n
    nlinarith [norm_nonneg (Complex.exp (Complex.I * rayleighBeta Λ α κ n * ((y - h : ℝ) : ℂ)))]
  rw [norm_mul, mul_pow]
  calc ‖u.coeff n‖ ^ 2 * ‖Complex.exp (Complex.I * rayleighBeta Λ α κ n * ((y - h : ℝ) : ℂ))‖ ^ 2
      ≤ ‖u.coeff n‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left hexp (sq_nonneg _)
    _ = 1 * ‖u.coeff n‖ ^ 2 := by ring
    _ ≤ TauCeti.CircleSobolev.weight (2 * (1 / 2 : ℝ)) n * ‖u.coeff n‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hw (sq_nonneg _)

/-- Horizontal slice uniqueness: if `rayleighExpansion Λ α κ h u (x, y) = 0` for almost every
`x ∈ (0, Λ)` at some fixed height `y > h`, then `u = 0`. -/
theorem eq_zero_of_rayleighExpansion_slice_ae_eq_zero {Λ α κ h y : ℝ} (hΛ : 0 < Λ) (hy : h < y)
    {u : TauCeti.CircleSobolev (1 / 2) ℂ}
    (hslice : ∀ᵐ x ∂MeasureTheory.volume.restrict (Set.Ioo 0 Λ),
      rayleighExpansion Λ α κ h u (Elasticity.planarRealVecMk x y) = 0) :
    u = 0 := by
  ext n
  rw [TauCeti.CircleSobolev.coeff_zero, Pi.zero_apply]
  have hint_zero : (∫ x in (0 : ℝ)..Λ,
      rayleighExpansion Λ α κ h u (Elasticity.planarRealVecMk x y) *
        Complex.exp (-Complex.I * (quasiFreq Λ α n : ℂ) * (x : ℂ))) = 0 := by
    rw [intervalIntegral.integral_of_le hΛ.le, ← MeasureTheory.restrict_Ioo_eq_restrict_Ioc]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hslice] with x hx
    simp only [Pi.zero_apply, hx, zero_mul]
  rw [integral_rayleighExpansion_mul_exp_neg hΛ hy u n] at hint_zero
  have hΛ_ne : (Λ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hΛ.ne'
  have hexp_ne : Complex.exp (Complex.I * rayleighBeta Λ α κ n * ((y - h : ℝ) : ℂ)) ≠ 0 :=
    Complex.exp_ne_zero _
  rcases mul_eq_zero.mp hint_zero with h1 | h2
  · exact (mul_eq_zero.mp h1).resolve_left hΛ_ne
  · exact absurd h2 hexp_ne

/-- Uniform exponential vertical decay of purely evanescent Rayleigh expansions and their first
partial derivatives: if all modes with `|α_n| ≤ |κ|` vanish (equivalently `|α_n| ≤ κ` when
`κ ≥ 0`), then there exist `γ > 0` and `C ≥ 0` such that `‖u(p)‖`, `‖∂_0 u(p)‖`, and
`‖∂_1 u(p)‖` are bounded by `C * exp(-γ * (p 1 - h))` uniformly on every horizontal strip
`{p | h + δ ≤ p 1}` (`δ > 0`). -/
theorem rayleighExpansion_decay_of_propagating_eq_zero {Λ α κ h δ : ℝ} (hΛ : 0 < Λ)
    (hκ : 0 ≤ κ) (hδ : 0 < δ) {u : TauCeti.CircleSobolev (1 / 2) ℂ}
    (hprop : ∀ n : ℤ, |quasiFreq Λ α n| ≤ κ → u.coeff n = 0) :
    ∃ (γ C : ℝ), 0 < γ ∧ 0 ≤ C ∧
      ∀ p : EuclideanSpace ℝ (Fin 2), h + δ ≤ p 1 →
        ‖rayleighExpansion Λ α κ h u p‖ ≤ C * Real.exp (-(γ * (p 1 - h))) ∧
        ‖Elasticity.planarPartial 0 (rayleighExpansion Λ α κ h u) p‖ ≤
          C * Real.exp (-(γ * (p 1 - h))) ∧
        ‖Elasticity.planarPartial 1 (rayleighExpansion Λ α κ h u) p‖ ≤
          C * Real.exp (-(γ * (p 1 - h))) := by
  obtain ⟨γ₀, hγ₀, him_ge⟩ := exists_pos_im_rayleighBeta_div_weight (α := α) (κ := κ) hΛ
  obtain ⟨Cβ, hCβ0, hCβ⟩ := norm_rayleighBeta_le_weight (Λ := Λ) (α := α) (κ := κ) hΛ
  let Cα : ℝ := |α| + 2 * Real.pi / Λ
  let γ : ℝ := γ₀ / 2
  have hγ : 0 < γ := half_pos hγ₀
  have hsum_w : Summable (fun n : ℤ ↦
      TauCeti.CircleSobolev.weight (1 / 2 : ℝ) n * Real.exp (-((γ * δ) * |(n : ℝ)|))) :=
    TauCeti.CircleSobolev.summable_weight_mul_exp_neg (1 / 2 : ℝ) (mul_pos hγ hδ)
  let S : ℝ := ∑' n : ℤ,
    TauCeti.CircleSobolev.weight (1 / 2 : ℝ) n * Real.exp (-((γ * δ) * |(n : ℝ)|))
  have hS_nonneg : 0 ≤ S :=
    tsum_nonneg fun n ↦ mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _) (Real.exp_pos _).le
  let M : ℝ := max 1 (max Cα Cβ)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMα : Cα ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hMβ : Cβ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  let C : ℝ := ‖u‖ * M * S
  refine ⟨γ, C, hγ, by positivity, fun p hp ↦ ?_⟩
  have hp_gt : h < p 1 := by linarith
  have hd_ge : δ ≤ p 1 - h := by linarith
  have hd_pos : 0 < p 1 - h := sub_pos.mpr hp_gt
  have hmode_decay : ∀ n : ℤ,
      ‖u.coeff n‖ * ‖rayleighModeExp Λ α κ h n p‖ ≤
        ‖u‖ * TauCeti.CircleSobolev.weight (-(1 / 2 : ℝ)) n *
          Real.exp (-((γ * δ) * |(n : ℝ)|)) * Real.exp (-(γ * (p 1 - h))) := by
    intro n
    by_cases hle : |quasiFreq Λ α n| ≤ κ
    · rw [hprop n hle, norm_zero, zero_mul]
      positivity [TauCeti.CircleSobolev.weight_nonneg (-(1 / 2 : ℝ)) n]
    · have hlt : |κ| < |quasiFreq Λ α n| := by rwa [abs_of_nonneg hκ, ← not_le]
      have hexp_le : Real.exp (-((rayleighBeta Λ α κ n).im * (p 1 - h))) ≤
          Real.exp (-((γ * δ) * |(n : ℝ)|)) * Real.exp (-(γ * (p 1 - h))) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hw_ge1 : 1 ≤ TauCeti.CircleSobolev.weight 1 n :=
          TauCeti.CircleSobolev.one_le_weight zero_le_one n
        have hw_ge_abs : |(n : ℝ)| ≤ TauCeti.CircleSobolev.weight 1 n := by
          rw [TauCeti.CircleSobolev.weight_def, Real.rpow_one]; linarith
        have h1 : (γ * TauCeti.CircleSobolev.weight 1 n + γ * TauCeti.CircleSobolev.weight 1 n) *
            (p 1 - h) ≤ (rayleighBeta Λ α κ n).im * (p 1 - h) := by
          have : γ * TauCeti.CircleSobolev.weight 1 n + γ * TauCeti.CircleSobolev.weight 1 n =
              γ₀ * TauCeti.CircleSobolev.weight 1 n := by dsimp only [γ]; ring
          rw [this]
          exact mul_le_mul_of_nonneg_right (him_ge n hlt) hd_pos.le
        have h2 : (γ * δ) * |(n : ℝ)| ≤ γ * TauCeti.CircleSobolev.weight 1 n * (p 1 - h) := by
          calc (γ * δ) * |(n : ℝ)|
              ≤ (γ * (p 1 - h)) * TauCeti.CircleSobolev.weight 1 n :=
                mul_le_mul (mul_le_mul_of_nonneg_left hd_ge hγ.le) hw_ge_abs
                  (abs_nonneg _) (mul_nonneg hγ.le hd_pos.le)
            _ = γ * TauCeti.CircleSobolev.weight 1 n * (p 1 - h) := by ring
        have h3 : γ * (p 1 - h) ≤ γ * TauCeti.CircleSobolev.weight 1 n * (p 1 - h) := by
          calc γ * (p 1 - h) = γ * 1 * (p 1 - h) := by ring
            _ ≤ γ * TauCeti.CircleSobolev.weight 1 n * (p 1 - h) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw_ge1 hγ.le) hd_pos.le
        linarith
      rw [norm_rayleighModeExp_eq]
      calc ‖u.coeff n‖ * Real.exp (-((rayleighBeta Λ α κ n).im * (p 1 - h)))
          ≤ (TauCeti.CircleSobolev.weight (-(1 / 2 : ℝ)) n * ‖u‖) *
              (Real.exp (-((γ * δ) * |(n : ℝ)|)) * Real.exp (-(γ * (p 1 - h)))) :=
            mul_le_mul (TauCeti.CircleSobolev.norm_coeff_le u n) hexp_le (Real.exp_pos _).le
              (mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _) (norm_nonneg u))
        _ = ‖u‖ * TauCeti.CircleSobolev.weight (-(1 / 2 : ℝ)) n *
              Real.exp (-((γ * δ) * |(n : ℝ)|)) * Real.exp (-(γ * (p 1 - h))) := by ring
  have ha0 := norm_coeff_le_mul_weight u
  have heq_fn := rayleighExpansion_eq_weightedRayleigh Λ α κ h u
  have hsum_bound : ∀ (a : ℤ → ℂ),
      (∀ n : ℤ, ‖a n‖ * ‖rayleighModeExp Λ α κ h n p‖ ≤
        (‖u‖ * M * Real.exp (-(γ * (p 1 - h)))) *
          (TauCeti.CircleSobolev.weight (1 / 2 : ℝ) n * Real.exp (-((γ * δ) * |(n : ℝ)|)))) →
      ‖∑' n : ℤ, a n * rayleighModeExp Λ α κ h n p‖ ≤ C * Real.exp (-(γ * (p 1 - h))) := by
    intro a ha_le
    have hle' : ∀ n : ℤ, ‖a n * rayleighModeExp Λ α κ h n p‖ ≤
        (‖u‖ * M * Real.exp (-(γ * (p 1 - h)))) *
          (TauCeti.CircleSobolev.weight (1 / 2 : ℝ) n * Real.exp (-((γ * δ) * |(n : ℝ)|))) := by
      intro n; rw [norm_mul]; exact ha_le n
    have hs : Summable (fun n : ℤ ↦ ‖a n * rayleighModeExp Λ α κ h n p‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle' (hsum_w.mul_left _)
    calc ‖∑' n : ℤ, a n * rayleighModeExp Λ α κ h n p‖
        ≤ ∑' n : ℤ, ‖a n * rayleighModeExp Λ α κ h n p‖ := norm_tsum_le_tsum_norm hs
      _ ≤ ∑' n : ℤ, (‖u‖ * M * Real.exp (-(γ * (p 1 - h)))) *
            (TauCeti.CircleSobolev.weight (1 / 2 : ℝ) n * Real.exp (-((γ * δ) * |(n : ℝ)|))) :=
          Summable.tsum_le_tsum hle' hs (hsum_w.mul_left _)
      _ = C * Real.exp (-(γ * (p 1 - h))) := by dsimp only [C]; rw [tsum_mul_left]; ring
  have hmul_decay : ∀ (f : ℤ → ℂ),
      (∀ n : ℤ, ‖f n‖ ≤ M * TauCeti.CircleSobolev.weight 1 n) →
      ∀ n : ℤ, ‖u.coeff n * f n‖ * ‖rayleighModeExp Λ α κ h n p‖ ≤
        (‖u‖ * M * Real.exp (-(γ * (p 1 - h)))) *
          (TauCeti.CircleSobolev.weight (1 / 2 : ℝ) n * Real.exp (-((γ * δ) * |(n : ℝ)|))) := by
    intro f hf n
    rw [norm_mul]
    calc ‖u.coeff n‖ * ‖f n‖ * ‖rayleighModeExp Λ α κ h n p‖
        = (‖u.coeff n‖ * ‖rayleighModeExp Λ α κ h n p‖) * ‖f n‖ := by ring
      _ ≤ (‖u‖ * TauCeti.CircleSobolev.weight (-(1 / 2 : ℝ)) n *
            Real.exp (-((γ * δ) * |(n : ℝ)|)) * Real.exp (-(γ * (p 1 - h)))) *
            (M * TauCeti.CircleSobolev.weight 1 n) :=
          mul_le_mul (hmode_decay n) (hf n) (norm_nonneg _)
            (by positivity [TauCeti.CircleSobolev.weight_nonneg (-(1 / 2 : ℝ)) n])
      _ = (‖u‖ * M * Real.exp (-(γ * (p 1 - h)))) *
            ((TauCeti.CircleSobolev.weight (-(1 / 2 : ℝ)) n * TauCeti.CircleSobolev.weight 1 n) *
              Real.exp (-((γ * δ) * |(n : ℝ)|))) := by ring
      _ = (‖u‖ * M * Real.exp (-(γ * (p 1 - h)))) *
            (TauCeti.CircleSobolev.weight (1 / 2 : ℝ) n * Real.exp (-((γ * δ) * |(n : ℝ)|))) := by
          rw [← TauCeti.CircleSobolev.weight_add]; norm_num
  have hval : ‖rayleighExpansion Λ α κ h u p‖ ≤ C * Real.exp (-(γ * (p 1 - h))) := by
    rw [heq_fn]
    refine hsum_bound u.coeff fun n ↦ ?_
    have hw : TauCeti.CircleSobolev.weight (-(1 / 2 : ℝ)) n ≤
        M * TauCeti.CircleSobolev.weight (1 / 2 : ℝ) n :=
      (TauCeti.CircleSobolev.weight_le_weight (by norm_num) n).trans
        (le_mul_of_one_le_left (TauCeti.CircleSobolev.weight_nonneg _ _) hM1)
    calc ‖u.coeff n‖ * ‖rayleighModeExp Λ α κ h n p‖
        ≤ ‖u‖ * TauCeti.CircleSobolev.weight (-(1 / 2 : ℝ)) n *
            Real.exp (-((γ * δ) * |(n : ℝ)|)) * Real.exp (-(γ * (p 1 - h))) := hmode_decay n
      _ ≤ ‖u‖ * (M * TauCeti.CircleSobolev.weight (1 / 2 : ℝ) n) *
            Real.exp (-((γ * δ) * |(n : ℝ)|)) * Real.exp (-(γ * (p 1 - h))) := by gcongr
      _ = (‖u‖ * M * Real.exp (-(γ * (p 1 - h)))) *
            (TauCeti.CircleSobolev.weight (1 / 2 : ℝ) n * Real.exp (-((γ * δ) * |(n : ℝ)|))) := by
          ring
  have hdx : ‖Elasticity.planarPartial 0 (rayleighExpansion Λ α κ h u) p‖ ≤
      C * Real.exp (-(γ * (p 1 - h))) := by
    rw [heq_fn, planarPartial_zero_weightedRayleigh hΛ (norm_nonneg u) ha0 hp_gt]
    refine hsum_bound _ (hmul_decay _ fun n ↦ ?_)
    rw [norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (abs_quasiFreq_le_weight hΛ n).trans
      (mul_le_mul_of_nonneg_right hMα (TauCeti.CircleSobolev.weight_nonneg _ _))
  have hdy : ‖Elasticity.planarPartial 1 (rayleighExpansion Λ α κ h u) p‖ ≤
      C * Real.exp (-(γ * (p 1 - h))) := by
    rw [heq_fn, planarPartial_one_weightedRayleigh hΛ (norm_nonneg u) ha0 hp_gt]
    refine hsum_bound _ (hmul_decay _ fun n ↦ ?_)
    rw [norm_mul, norm_I, one_mul]
    exact (hCβ n).trans (mul_le_mul_of_nonneg_right hMβ (TauCeti.CircleSobolev.weight_nonneg _ _))
  exact ⟨hval, hdx, hdy⟩

end PeriodicGrating

end
