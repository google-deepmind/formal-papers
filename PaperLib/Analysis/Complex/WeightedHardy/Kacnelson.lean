/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Normed.Group.Tannery
import TauCeti.Analysis.Fourier.ExpNegAbs

/-!
# Kacnel'son's Lower-Triangular Diagonal Similarity Theorem

Let $H$ be a complex Hilbert space equipped with a countable Hilbert basis $(b_n)_{n \ge 0}$, and
let $M : H \to H$ be a bounded linear operator. When $D$ is a (possibly unbounded) positive
diagonal operator $b_n \mapsto d_n b_n$ satisfying the ordered vanishing condition
$d_m < d_n \implies \langle b_m, M b_n \rangle = 0$, the formal conjugate $D^{-1} M D$ extends
uniquely to a bounded linear operator on all of $H$ with $\|D^{-1} M D\| \le \|M\|$. Specializing
to lower-triangular $M$ ($\langle b_m, M b_n \rangle = 0$ for $m < n$) and a monotone sequence
$(\gamma_n)_{n \ge 0}$ of positive reals yields $\|\Gamma^{-1} M \Gamma\| \le \|M\|$.

Rather than truncating to finite-dimensional subspaces and appealing to subharmonicity on a half
plane, we construct the operator directly on the full Hilbert space via Lorentzian phase averaging:
conjugating $A$ on $\ell^2(\mathbb{N}, \mathbb{C})$ by the strongly continuous one-parameter unitary
group $(U_t x)_n = e^{i \rho_n t} x_n$ ($\rho_n = -\log d_n$) and Bochner-integrating against the
unit-mass Lorentzian kernel $\bigl(\pi (1 + t^2)\bigr)^{-1}$ multiplies the $(m, n)$ matrix entry of
$A$ by $e^{-|\rho_n - \rho_m|}$, which agrees with $d_n / d_m$ whenever $d_n \le d_m$.

## Main declarations

- `Real.integrable_inv_pi_mul_one_add_sq`, `Real.integral_inv_pi_mul_one_add_sq`,
  `Complex.integrable_inv_pi_mul_one_add_sq_mul_exp_I`,
  `Complex.integral_inv_pi_mul_one_add_sq_mul_exp_I`: integrability, unit mass, and oscillatory
  Fourier pairing of the normalized Lorentzian kernel $(\pi (1 + t^2))^{-1}$.
- `lp.phaseIso`, `lp.phaseAvgCLM`: unitary diagonal phase multiplication on $\ell^2(\mathbb{N},
  \mathbb{C})$ and the contractive Lorentzian Schur-multiplier operator with matrix entries
  $e^{-|\rho_n - \rho_m|} a_{m,n}$.
- `lp.existsUnique_clm_single_eq_div_mul`, `lp.diagConjCLM`, `lp.diagConjCLM_single_apply`,
  `lp.inner_single_diagConjCLM_single`, `lp.norm_diagConjCLM_le`,
  `lp.diagConjCLM_apply_of_summable`, `lp.eq_diagConjCLM_of_single_eq`: ordered diagonal similarity
  $D^{-1} A D$ on $\ell^2(\mathbb{N}, \mathbb{C})$.
- `HilbertBasis.diagConjCLM`, `HilbertBasis.kacnelsonConjCLM`,
  `HilbertBasis.inner_kacnelsonConjCLM_basis`, `HilbertBasis.norm_kacnelsonConjCLM_le`,
  `HilbertBasis.eq_kacnelsonConjCLM_of_inner_eq`,
  `HilbertBasis.inner_kacnelsonConjCLM_apply_of_summable`: ordered diagonal similarity and
  Kacnel'son's lower-triangular diagonal similarity theorem on any complex inner product space
  with a `ℕ`-indexed `HilbertBasis`.
- `lp.forwardShift`, `lp.norm_diagConjCLM_forwardShift_succ`, `lp.upperRankOneCLM`,
  `lp.existsUnique_upperRankOneCLM_conj_norm_eq_two`,
  `lp.exists_forwardShift_conj_nonmonotone_norm_ge_two`,
  `lp.exists_forwardShift_conj_neg_weights_norm_ge_two`: non-diagonal sharpness witness attaining
  norm `1` under unbounded weights, together with counterexamples refuting `‖B‖ ≤ ‖A‖` when
  lower-triangularity, monotonicity, or positivity is dropped.

## References

* Pascal Lefèvre, Daniel Li, Hervé Queffélec, Luis Rodríguez-Piazza, *Characterization of
  weighted Hardy spaces on which all composition operators are bounded*, arXiv:2312.03482 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Topology
open scoped ENNReal FourierTransform InnerProductSpace

/-! ### Section 1: Lorentzian Kernel and Fourier Pairing -/

namespace Real

/-- The normalized Lorentzian density `t ↦ (π (1 + t²))⁻¹` is integrable over `ℝ`. -/
theorem integrable_inv_pi_mul_one_add_sq :
    Integrable (fun t : ℝ ↦ (Real.pi * (1 + t ^ 2))⁻¹) := by
  have hfun : (fun t : ℝ ↦ (Real.pi * (1 + t ^ 2))⁻¹) =
      fun t : ℝ ↦ Real.pi⁻¹ * (1 + t ^ 2)⁻¹ := funext fun t ↦ mul_inv _ _
  rw [hfun]
  exact integrable_inv_one_add_sq.const_mul Real.pi⁻¹

/-- The normalized Lorentzian density `t ↦ (π (1 + t²))⁻¹` has total integral `1` over `ℝ`. -/
theorem integral_inv_pi_mul_one_add_sq :
    (∫ t : ℝ, (Real.pi * (1 + t ^ 2))⁻¹) = 1 := by
  have hfun : (fun t : ℝ ↦ (Real.pi * (1 + t ^ 2))⁻¹) =
      fun t : ℝ ↦ Real.pi⁻¹ * (1 + t ^ 2)⁻¹ := funext fun t ↦ mul_inv _ _
  rw [hfun, integral_const_mul, integral_univ_inv_one_add_sq, inv_mul_cancel₀ Real.pi_ne_zero]

end Real

namespace Complex

/-- For every real frequency `x`, the oscillatory Lorentzian integrand
`t ↦ (π (1 + t²))⁻¹ exp(i x t)` is Bochner-integrable over `ℝ`. -/
theorem integrable_inv_pi_mul_one_add_sq_mul_exp_I (x : ℝ) :
    Integrable (fun t : ℝ ↦
      ((Real.pi * (1 + t ^ 2))⁻¹ : ℂ) *
        Complex.exp (Complex.I * (x : ℂ) * (t : ℂ))) := by
  have hcont_inv : Continuous (fun t : ℝ ↦ ((Real.pi * (1 + t ^ 2))⁻¹ : ℂ)) := by
    have hreal : Continuous (fun t : ℝ ↦ (Real.pi * (1 + t ^ 2))⁻¹) :=
      (continuous_const.mul (continuous_const.add (continuous_id.pow 2))).inv₀ fun t ↦
        (by positivity : 0 < Real.pi * (1 + t ^ 2)).ne'
    exact (Complex.continuous_ofReal.comp hreal).congr fun t ↦ by
      dsimp only [Function.comp_apply]
      push_cast
      rfl
  have hcont : Continuous (fun t : ℝ ↦
      ((Real.pi * (1 + t ^ 2))⁻¹ : ℂ) *
        Complex.exp (Complex.I * (x : ℂ) * (t : ℂ))) := hcont_inv.mul (by fun_prop)
  refine Real.integrable_inv_pi_mul_one_add_sq.mono' hcont.aestronglyMeasurable ?_
  filter_upwards with t
  have hpos : 0 ≤ (Real.pi * (1 + t ^ 2))⁻¹ := by positivity
  have hcast : ((Real.pi * (1 + t ^ 2))⁻¹ : ℂ) = (((Real.pi * (1 + t ^ 2))⁻¹ : ℝ) : ℂ) := by
    push_cast; rfl
  have hexp : ‖Complex.exp (Complex.I * (x : ℂ) * (t : ℂ))‖ = 1 := by
    have harg : Complex.I * (x : ℂ) * (t : ℂ) = (((x * t : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  rw [norm_mul, hcast, Complex.norm_of_nonneg hpos, hexp, mul_one]

/-- Pairing the normalized Lorentzian kernel `(π (1 + t²))⁻¹` against `exp(i x t)` over `ℝ`
recovers the two-sided real exponential `exp(-|x|)`. -/
theorem integral_inv_pi_mul_one_add_sq_mul_exp_I (x : ℝ) :
    (∫ t : ℝ, ((Real.pi * (1 + t ^ 2))⁻¹ : ℂ) *
      Complex.exp (Complex.I * (x : ℂ) * (t : ℂ))) = (Real.exp (-|x|) : ℂ) := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  let f : ℝ → ℂ := fun u ↦ (Real.exp (-(2 * Real.pi * |u|)) : ℂ)
  have hf_cont : Continuous f := by fun_prop
  have hf_int : Integrable f := (TauCeti.integrable_exp_neg_mul_abs h2pi).ofReal
  have hFf : 𝓕 f = fun t : ℝ ↦ ((Real.pi * (1 + t ^ 2))⁻¹ : ℂ) := by
    ext t
    rw [TauCeti.fourier_exp_neg_mul_abs h2pi]
    have hcast : ((Real.pi * (1 + t ^ 2))⁻¹ : ℂ) = (((Real.pi * (1 + t ^ 2))⁻¹ : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.ofReal_inj]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have h1t : 1 + t ^ 2 ≠ 0 := by positivity
    field_simp
  have hFf_int : Integrable (𝓕 f) := by
    rw [hFf]
    refine Real.integrable_inv_pi_mul_one_add_sq.ofReal.congr ?_
    filter_upwards with t
    push_cast; rfl
  have hinv := congrFun (hf_cont.fourierInv_fourier_eq hf_int hFf_int) (x / (2 * Real.pi))
  rw [hFf, Real.fourierInv_eq'] at hinv
  have habs : -(2 * Real.pi * |x / (2 * Real.pi)|) = -|x| := by
    rw [abs_div, abs_of_pos h2pi]; field_simp
  dsimp only [f] at hinv
  rw [habs] at hinv
  rw [← hinv]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm]
  congr 1; congr 1
  push_cast [RCLike.inner_apply, starRingEnd_apply, star_trivial]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

end Complex

/-! ### Section 2: Ordered Diagonal Similarity on `lp (fun _ : ℕ ↦ ℂ) 2` -/

namespace lp

private lemma norm_exp_I_mul_ofReal (a b : ℝ) :
    ‖Complex.exp (Complex.I * (a : ℂ) * (b : ℂ))‖ = 1 := by
  have harg : Complex.I * (a : ℂ) * (b : ℂ) = (((a * b : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma inner_single_one_left_eq (m : ℕ) (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    ⟪lp.single 2 m (1 : ℂ), x⟫_ℂ = x m := by rw [lp.inner_single_left]; simp

private lemma norm_single_two_one (n : ℕ) :
    ‖lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ)‖ = 1 := by
  rw [lp.norm_single (E := fun _ : ℕ ↦ ℂ) (by norm_num) n (1 : ℂ), norm_one]

private lemma norm_apply_le_norm_two (x : lp (fun _ : ℕ ↦ ℂ) 2) (m : ℕ) : ‖x m‖ ≤ ‖x‖ :=
  lp.norm_apply_le_norm (E := fun _ : ℕ ↦ ℂ) (p := 2) (by norm_num : (2 : ℝ≥0∞) ≠ 0) x m

/-- `Memℓp` preservation for coordinatewise multiplication by unit-modulus phases `exp(i ρ_n t)`. -/
theorem memℓp_exp_I_mul (ρ : ℕ → ℝ) (t : ℝ) (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    Memℓp (fun n : ℕ ↦ Complex.exp (Complex.I * (ρ n : ℂ) * (t : ℂ)) * x n) 2 := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  refine memℓp_gen ((lp.memℓp x).summable hp |>.congr fun n ↦ ?_)
  rw [norm_mul, norm_exp_I_mul_ofReal, one_mul]

/-- Norm preservation for coordinatewise multiplication by unit-modulus phases `exp(i ρ_n t)`. -/
theorem norm_exp_I_mul_eq (ρ : ℕ → ℝ) (t : ℝ) (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    ‖(⟨fun n : ℕ ↦ Complex.exp (Complex.I * (ρ n : ℂ) * (t : ℂ)) * x n,
        memℓp_exp_I_mul ρ t x⟩ : lp (fun _ : ℕ ↦ ℂ) 2)‖ = ‖x‖ := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hsum := lp.hasSum_norm hp (⟨fun n : ℕ ↦ Complex.exp (Complex.I * (ρ n : ℂ) * (t : ℂ)) * x n,
    memℓp_exp_I_mul ρ t x⟩ : lp (fun _ : ℕ ↦ ℂ) 2)
  have heq : (fun n : ℕ ↦ ‖(⟨fun k : ℕ ↦ Complex.exp (Complex.I * (ρ k : ℂ) * (t : ℂ)) * x k,
      memℓp_exp_I_mul ρ t x⟩ : lp (fun _ : ℕ ↦ ℂ) 2) n‖ ^ (2 : ℝ≥0∞).toReal) =
      fun n : ℕ ↦ ‖x n‖ ^ (2 : ℝ≥0∞).toReal := funext fun n ↦ by
    change ‖Complex.exp (Complex.I * (ρ n : ℂ) * (t : ℂ)) * x n‖ ^ (2 : ℝ≥0∞).toReal = _
    rw [norm_mul, norm_exp_I_mul_ofReal, one_mul]
  rw [heq] at hsum
  exact Real.rpow_left_injOn hp.ne' (norm_nonneg _) (norm_nonneg _)
    (hsum.unique (lp.hasSum_norm hp x))

/-- Unitary diagonal phase multiplication `(x_n) ↦ (exp(i ρ_n t) x_n)` on `ℓ²(ℕ, ℂ)`. -/
noncomputable def phaseIso (ρ : ℕ → ℝ) (t : ℝ) :
    lp (fun _ : ℕ ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 where
  toFun x := ⟨fun n ↦ Complex.exp (Complex.I * (ρ n : ℂ) * (t : ℂ)) * x n, memℓp_exp_I_mul ρ t x⟩
  map_add' x y := lp.ext (funext fun n ↦ mul_add _ (x n) (y n))
  map_smul' c x := lp.ext (funext fun n ↦ mul_left_comm _ c (x n))
  invFun x := ⟨fun n ↦ Complex.exp (Complex.I * (ρ n : ℂ) * ((-t : ℝ) : ℂ)) * x n,
    memℓp_exp_I_mul ρ (-t) x⟩
  left_inv x := lp.ext (funext fun n ↦ by
    change Complex.exp (Complex.I * (ρ n : ℂ) * ((-t : ℝ) : ℂ)) *
      (Complex.exp (Complex.I * (ρ n : ℂ) * (t : ℂ)) * x n) = x n
    rw [← mul_assoc, ← Complex.exp_add]
    have h0 : Complex.I * (ρ n : ℂ) * ((-t : ℝ) : ℂ) + Complex.I * (ρ n : ℂ) * (t : ℂ) = 0 := by
      push_cast; ring
    rw [h0, Complex.exp_zero, one_mul])
  right_inv x := lp.ext (funext fun n ↦ by
    change Complex.exp (Complex.I * (ρ n : ℂ) * (t : ℂ)) *
      (Complex.exp (Complex.I * (ρ n : ℂ) * ((-t : ℝ) : ℂ)) * x n) = x n
    rw [← mul_assoc, ← Complex.exp_add]
    have h0 : Complex.I * (ρ n : ℂ) * (t : ℂ) + Complex.I * (ρ n : ℂ) * ((-t : ℝ) : ℂ) = 0 := by
      push_cast; ring
    rw [h0, Complex.exp_zero, one_mul])
  norm_map' x := norm_exp_I_mul_eq ρ t x

/-- Definitional coordinate formula for `lp.phaseIso`. -/
theorem phaseIso_def (ρ : ℕ → ℝ) (t : ℝ) (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    (phaseIso ρ t x : ℕ → ℂ) =
      fun n : ℕ ↦ Complex.exp (Complex.I * (ρ n : ℂ) * (t : ℂ)) * x n := rfl

@[simp, grind =] theorem phaseIso_apply (ρ : ℕ → ℝ) (t : ℝ) (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    phaseIso ρ t x n = Complex.exp (Complex.I * (ρ n : ℂ) * (t : ℂ)) * x n := rfl

@[simp, grind =] theorem phaseIso_symm (ρ : ℕ → ℝ) (t : ℝ) :
    (phaseIso ρ t).symm = phaseIso ρ (-t) := by ext x : 1; exact lp.ext (funext fun _ ↦ rfl)

@[simp] theorem phaseIso_zero (ρ : ℕ → ℝ) :
    phaseIso ρ 0 = LinearIsometryEquiv.refl ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := by
  ext x : 1; exact lp.ext (funext fun n ↦ by simp)

@[simp, grind =] theorem phaseIso_single (ρ : ℕ → ℝ) (t : ℝ) (n : ℕ) (c : ℂ) :
    phaseIso ρ t (lp.single 2 n c) =
      lp.single 2 n (Complex.exp (Complex.I * (ρ n : ℂ) * (t : ℂ)) * c) :=
  lp.ext (funext fun m ↦ by
    simp only [phaseIso_apply, lp.single_apply, Pi.single_apply]
    split_ifs with hmn
    · subst hmn; rfl
    · exact mul_zero _)

private lemma continuous_phaseIso_left (ρ : ℕ → ℝ) (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    Continuous (fun t : ℝ ↦ phaseIso ρ t x) := by
  rw [continuous_iff_continuousAt]; intro t₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have h2 : (2 : ℝ≥0∞).toReal = (2 : ℕ) := by norm_num
  have hnorm_sq : ∀ t : ℝ, ‖phaseIso ρ t x - phaseIso ρ t₀ x‖ ^ 2 =
      ∑' n : ℕ, ‖phaseIso ρ t x n - phaseIso ρ t₀ x n‖ ^ 2 := fun t ↦ by
    simpa only [h2, Real.rpow_natCast, FunLike.coe_sub, Pi.sub_apply] using
      (lp.hasSum_norm hp (phaseIso ρ t x - phaseIso ρ t₀ x)).tsum_eq.symm
  have hsum_x : Summable (fun n : ℕ ↦ 4 * ‖x n‖ ^ 2) := by
    have hx := (lp.memℓp x).summable hp
    simp only [h2, Real.rpow_natCast] at hx; exact hx.mul_left 4
  have hlim_sq : Tendsto (fun t : ℝ ↦ ‖phaseIso ρ t x - phaseIso ρ t₀ x‖ ^ 2) (𝓝 t₀) (𝓝 0) := by
    simp_rw [hnorm_sq]; rw [(tsum_zero : ∑' _ : ℕ, (0 : ℝ) = 0).symm]
    refine tendsto_tsum_of_dominated_convergence hsum_x (fun n ↦ ?_)
      (Eventually.of_forall fun t n ↦ ?_)
    · have hcont : Continuous (fun t : ℝ ↦ ‖phaseIso ρ t x n - phaseIso ρ t₀ x n‖ ^ 2) := by
        simp only [phaseIso_apply]; fun_prop
      simpa using hcont.tendsto t₀
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      have htri : ‖phaseIso ρ t x n - phaseIso ρ t₀ x n‖ ≤ 2 * ‖x n‖ :=
        (norm_sub_le _ _).trans_eq (by
          simp only [phaseIso_apply, norm_mul, norm_exp_I_mul_ofReal, one_mul, two_mul])
      exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans_eq (by ring)
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hlim_sq
  rw [Real.sqrt_zero] at hsqrt; exact hsqrt.congr fun t ↦ Real.sqrt_sq (norm_nonneg _)

private lemma continuous_phaseIso_joint (ρ : ℕ → ℝ) :
    Continuous (fun p : ℝ × lp (fun _ : ℕ ↦ ℂ) 2 ↦ phaseIso ρ p.1 p.2) := by
  rw [continuous_iff_continuousAt]; rintro ⟨t₀, x₀⟩
  rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  have h1 := Metric.tendsto_nhds.mp (continuous_snd.tendsto (t₀, x₀)) (ε / 2) (half_pos hε)
  have h2 := Metric.tendsto_nhds.mp
    (((continuous_phaseIso_left ρ x₀).comp continuous_fst).tendsto (t₀, x₀)) (ε / 2) (half_pos hε)
  filter_upwards [h1, h2] with p hp1 hp2
  refine (dist_triangle _ (phaseIso ρ p.1 x₀) _).trans_lt ?_
  rw [(phaseIso ρ p.1).isometry.dist_eq]
  exact (add_lt_add hp1 hp2).trans_eq (add_halves ε)

section PhaseAvg

variable (A : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) (ρ : ℕ → ℝ)

/-- Bochner integrability of the Lorentzian phase-conjugated orbit
`t ↦ (π (1 + t²))⁻¹ • U_{-t} A U_t x` on `ℓ²(ℕ, ℂ)`. -/
theorem integrable_phaseAvgIntegrand (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    Integrable (fun t : ℝ ↦ (Real.pi * (1 + t ^ 2))⁻¹ • phaseIso ρ (-t) (A (phaseIso ρ t x))) := by
  have hcont_inv : Continuous (fun t : ℝ ↦ (Real.pi * (1 + t ^ 2))⁻¹) :=
    (continuous_const.mul (continuous_const.add (continuous_id.pow 2))).inv₀ fun t ↦
      (by positivity : 0 < Real.pi * (1 + t ^ 2)).ne'
  have hcont : Continuous (fun t : ℝ ↦
      (Real.pi * (1 + t ^ 2))⁻¹ • phaseIso ρ (-t) (A (phaseIso ρ t x))) :=
    hcont_inv.smul ((continuous_phaseIso_joint ρ).comp
      (continuous_neg.prodMk (A.continuous.comp (continuous_phaseIso_left ρ x))))
  refine (Real.integrable_inv_pi_mul_one_add_sq.mul_const (‖A‖ * ‖x‖)).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
  have hpos : 0 ≤ (Real.pi * (1 + t ^ 2))⁻¹ := by positivity
  rw [norm_smul, Real.norm_of_nonneg hpos, (phaseIso ρ (-t)).norm_map]
  exact mul_le_mul_of_nonneg_left
    (by simpa only [(phaseIso ρ t).norm_map] using A.le_opNorm (phaseIso ρ t x)) hpos

/-- Norm bound `‖∫ t, (π (1 + t²))⁻¹ • U_{-t} A U_t x‖ ≤ ‖A‖ * ‖x‖` for the Lorentzian
phase-averaged operator on `ℓ²(ℕ, ℂ)`. -/
theorem norm_integral_phaseAvgIntegrand_le (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    ‖∫ t : ℝ, (Real.pi * (1 + t ^ 2))⁻¹ • phaseIso ρ (-t) (A (phaseIso ρ t x))‖ ≤ ‖A‖ * ‖x‖ := by
  calc
    ‖∫ t : ℝ, (Real.pi * (1 + t ^ 2))⁻¹ • phaseIso ρ (-t) (A (phaseIso ρ t x))‖
        ≤ ∫ t : ℝ, ‖(Real.pi * (1 + t ^ 2))⁻¹ • phaseIso ρ (-t) (A (phaseIso ρ t x))‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ t : ℝ, (Real.pi * (1 + t ^ 2))⁻¹ * (‖A‖ * ‖x‖) := by
      refine integral_mono (integrable_phaseAvgIntegrand A ρ x).norm
        (Real.integrable_inv_pi_mul_one_add_sq.mul_const (‖A‖ * ‖x‖)) fun t ↦ ?_
      have hpos : 0 ≤ (Real.pi * (1 + t ^ 2))⁻¹ := by positivity
      rw [norm_smul, Real.norm_of_nonneg hpos, (phaseIso ρ (-t)).norm_map]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [(phaseIso ρ t).norm_map] using A.le_opNorm (phaseIso ρ t x)) hpos
    _ = ‖A‖ * ‖x‖ := by rw [integral_mul_const, Real.integral_inv_pi_mul_one_add_sq, one_mul]

/-- Contractive Lorentzian phase-averaging operator on `ℓ²(ℕ, ℂ)` defined by Bochner-integrating
`U_{-t} A U_t` against `(π (1 + t²))⁻¹`, multiplying the `(m, n)` matrix entry of `A` by
`exp(-|ρ n - ρ m|)`. -/
noncomputable def phaseAvgCLM : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ∫ t : ℝ, (Real.pi * (1 + t ^ 2))⁻¹ • phaseIso ρ (-t) (A (phaseIso ρ t x))
      map_add' := fun x y ↦ by
        have hfun : (fun t : ℝ ↦
            (Real.pi * (1 + t ^ 2))⁻¹ • phaseIso ρ (-t) (A (phaseIso ρ t (x + y)))) =
            (fun t : ℝ ↦ (Real.pi * (1 + t ^ 2))⁻¹ • phaseIso ρ (-t) (A (phaseIso ρ t x))) +
            (fun t : ℝ ↦ (Real.pi * (1 + t ^ 2))⁻¹ • phaseIso ρ (-t) (A (phaseIso ρ t y))) :=
          funext fun t ↦ by simp only [Pi.add_apply, map_add, smul_add]
        rw [hfun]
        exact integral_add (integrable_phaseAvgIntegrand A ρ x) (integrable_phaseAvgIntegrand A ρ y)
      map_smul' := fun c x ↦ by
        simp only [RingHom.id_apply]
        have hfun : (fun t : ℝ ↦
            (Real.pi * (1 + t ^ 2))⁻¹ • phaseIso ρ (-t) (A (phaseIso ρ t (c • x)))) =
            fun t : ℝ ↦ c • ((Real.pi * (1 + t ^ 2))⁻¹ • phaseIso ρ (-t) (A (phaseIso ρ t x))) :=
          funext fun t ↦ by rw [map_smul, map_smul, map_smul, smul_comm]
        rw [hfun, integral_smul] }
    ‖A‖ (norm_integral_phaseAvgIntegrand_le A ρ)

/-- Definitional Bochner-integral formula for `lp.phaseAvgCLM`. -/
theorem phaseAvgCLM_def (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    phaseAvgCLM A ρ x =
      ∫ t : ℝ, (Real.pi * (1 + t ^ 2))⁻¹ • phaseIso ρ (-t) (A (phaseIso ρ t x)) := rfl

/-- Lorentzian phase averaging does not increase the operator norm: `‖phaseAvgCLM A ρ‖ ≤ ‖A‖`. -/
theorem norm_phaseAvgCLM_le : ‖phaseAvgCLM A ρ‖ ≤ ‖A‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg A) (norm_integral_phaseAvgIntegrand_le A ρ)

@[simp, grind =] theorem phaseAvgCLM_single_apply (n m : ℕ) :
    (phaseAvgCLM A ρ (lp.single 2 n 1)) m =
      (Real.exp (-|ρ n - ρ m|) : ℂ) * (A (lp.single 2 n 1)) m := by
  have heval := (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 m).integral_comp_comm
    (integrable_phaseAvgIntegrand A ρ (lp.single 2 n 1))
  change (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 m) (phaseAvgCLM A ρ (lp.single 2 n 1)) = _
  rw [phaseAvgCLM_def, ← heval]
  have hfun : (fun t : ℝ ↦ (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 m)
      ((Real.pi * (1 + t ^ 2))⁻¹ • phaseIso ρ (-t) (A (phaseIso ρ t (lp.single 2 n 1))))) =
      fun t : ℝ ↦ (((Real.pi * (1 + t ^ 2))⁻¹ : ℂ) *
        Complex.exp (Complex.I * ((ρ n - ρ m : ℝ) : ℂ) * (t : ℂ))) * (A (lp.single 2 n 1)) m :=
    funext fun t ↦ by
      have hsingle : phaseIso ρ t (lp.single 2 n 1) =
          Complex.exp (Complex.I * (ρ n : ℂ) * (t : ℂ)) • lp.single 2 n (1 : ℂ) := by
        rw [phaseIso_single, mul_one, ← lp.single_smul, smul_eq_mul, mul_one]
      change (((Real.pi * (1 + t ^ 2))⁻¹ •
        phaseIso ρ (-t) (A (phaseIso ρ t (lp.single 2 n 1)))) m : ℂ) = _
      rw [hsingle, map_smul, FunLike.coe_smul, Pi.smul_apply, phaseIso_apply, FunLike.coe_smul,
        Pi.smul_apply, Complex.real_smul, smul_eq_mul, ← mul_assoc, ← mul_assoc]
      congr 1; rw [mul_assoc, ← Complex.exp_add]; congr 1
      · push_cast; rfl
      · congr 1; push_cast; ring
  rw [hfun, integral_mul_const, Complex.integral_inv_pi_mul_one_add_sq_mul_exp_I]

end PhaseAvg

/-- Equivalence between the coordinate and inner-product formulations of the ordered vanishing
hypothesis on `ℓ²(ℕ, ℂ)`. -/
theorem forall_single_apply_eq_zero_iff_inner_eq_zero
    (A : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) (d : ℕ → ℝ) :
    (∀ m n : ℕ, d m < d n → (A (lp.single 2 n 1)) m = 0) ↔
      (∀ m n : ℕ, d m < d n → ⟪lp.single 2 m (1 : ℂ), A (lp.single 2 n 1)⟫_ℂ = 0) := by
  simp_rw [inner_single_one_left_eq]

section DiagConj

variable (A : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) (d : ℕ → ℝ)
  (hd : ∀ n : ℕ, 0 < d n) (hA : ∀ m n : ℕ, d m < d n → (A (lp.single 2 n 1)) m = 0)

include hd hA in
private lemma phaseAvgCLM_neg_log_single_apply (m n : ℕ) :
    (phaseAvgCLM A (fun k ↦ -Real.log (d k)) (lp.single 2 n 1)) m =
      ((d n / d m : ℝ) : ℂ) * (A (lp.single 2 n 1)) m := by
  rw [phaseAvgCLM_single_apply]
  by_cases hlt : d m < d n
  · rw [hA m n hlt, mul_zero, mul_zero]
  · have hlog : Real.log (d n) ≤ Real.log (d m) := Real.log_le_log (hd n) (le_of_not_gt hlt)
    have habs : -|(-Real.log (d n)) - (-Real.log (d m))| = Real.log (d n) - Real.log (d m) := by
      have hsub : (-Real.log (d n)) - (-Real.log (d m)) = Real.log (d m) - Real.log (d n) := by
        ring
      rw [hsub, abs_of_nonneg (sub_nonneg.mpr hlog)]; ring
    rw [habs, Real.exp_sub, Real.exp_log (hd n), Real.exp_log (hd m)]

include hd hA in
/-- Under positive weights `d` and ordered vanishing `d m < d n → (A e_n)_m = 0`, there exists a
unique bounded linear operator `B` on `ℓ²(ℕ, ℂ)` with matrix entries `(d n / d m) (A e_n)_m`. -/
theorem existsUnique_clm_single_eq_div_mul :
    ∃! B : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
      ∀ m n : ℕ, (B (lp.single 2 n 1)) m = ((d n / d m : ℝ) : ℂ) * (A (lp.single 2 n 1)) m := by
  refine ⟨phaseAvgCLM A (fun k ↦ -Real.log (d k)),
    phaseAvgCLM_neg_log_single_apply A d hd hA, fun B hB ↦ ?_⟩
  refine lp.ext_continuousLinearMap (ENNReal.ofNat_ne_top (n := nat_lit 2)) fun n ↦
    ContinuousLinearMap.ext_ring (lp.ext (funext fun m ↦ ?_))
  simp only [ContinuousLinearMap.comp_apply, lp.singleContinuousLinearMap_apply]
  rw [hB m n, phaseAvgCLM_neg_log_single_apply A d hd hA m n]

/-- The bounded diagonal similarity operator `D⁻¹ A D` on `ℓ²(ℕ, ℂ)` associated with a positive
weight sequence `d` satisfying `d m < d n → (A (lp.single 2 n 1)) m = 0`. -/
noncomputable def diagConjCLM : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  (existsUnique_clm_single_eq_div_mul A d hd hA).choose

/-- Definitional characterization of `lp.diagConjCLM`. -/
theorem diagConjCLM_def :
    diagConjCLM A d hd hA = (existsUnique_clm_single_eq_div_mul A d hd hA).choose := rfl

@[simp, grind =] theorem diagConjCLM_single_apply (n m : ℕ) :
    (diagConjCLM A d hd hA (lp.single 2 n 1)) m =
      ((d n / d m : ℝ) : ℂ) * (A (lp.single 2 n 1)) m :=
  (existsUnique_clm_single_eq_div_mul A d hd hA).choose_spec.1 m n

/-- Any continuous linear operator on `ℓ²(ℕ, ℂ)` matching the basis action of `D⁻¹ A D` equals
`lp.diagConjCLM A d hd hA`. -/
theorem eq_diagConjCLM_of_single_eq (B : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
    (hB : ∀ m n : ℕ, (B (lp.single 2 n 1)) m = ((d n / d m : ℝ) : ℂ) * (A (lp.single 2 n 1)) m) :
    B = diagConjCLM A d hd hA :=
  (existsUnique_clm_single_eq_div_mul A d hd hA).choose_spec.2 B hB

/-- `lp.diagConjCLM A d hd hA` coincides with the Lorentzian phase-averaging integral operator at
log-weights `ρ n = -log (d n)`. -/
theorem diagConjCLM_eq_phaseAvgCLM :
    diagConjCLM A d hd hA = phaseAvgCLM A (fun n ↦ -Real.log (d n)) :=
  (eq_diagConjCLM_of_single_eq A d hd hA _ (phaseAvgCLM_neg_log_single_apply A d hd hA)).symm

/-- Matrix entries of `lp.diagConjCLM` with respect to the canonical basis in inner-product form. -/
theorem inner_single_diagConjCLM_single (m n : ℕ) :
    ⟪lp.single 2 m (1 : ℂ), diagConjCLM A d hd hA (lp.single 2 n 1)⟫_ℂ =
      ((d n / d m : ℝ) : ℂ) * ⟪lp.single 2 m (1 : ℂ), A (lp.single 2 n 1)⟫_ℂ := by
  simp_rw [inner_single_one_left_eq, diagConjCLM_single_apply]

/-- Inner-product uniqueness criterion for `lp.diagConjCLM`. -/
theorem eq_diagConjCLM_of_inner_single_eq (B : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
    (hB : ∀ m n : ℕ, ⟪lp.single 2 m (1 : ℂ), B (lp.single 2 n 1)⟫_ℂ =
      ((d n / d m : ℝ) : ℂ) * ⟪lp.single 2 m (1 : ℂ), A (lp.single 2 n 1)⟫_ℂ) :
    B = diagConjCLM A d hd hA :=
  eq_diagConjCLM_of_single_eq A d hd hA B fun m n ↦ by
    simpa only [inner_single_one_left_eq] using hB m n

/-- Ordered diagonal similarity on `ℓ²(ℕ, ℂ)` is norm-contractive:
`‖diagConjCLM A d hd hA‖ ≤ ‖A‖`. -/
theorem norm_diagConjCLM_le : ‖diagConjCLM A d hd hA‖ ≤ ‖A‖ :=
  diagConjCLM_eq_phaseAvgCLM A d hd hA ▸ norm_phaseAvgCLM_le A _

/-- On any vector `x` in the domain of the diagonal operator `D` (`Memℓp (fun n ↦ d n * x n) 2`),
`lp.diagConjCLM A d hd hA x` agrees coordinatewise with `D⁻¹ (A (D x))`. -/
theorem diagConjCLM_apply_of_summable
    {x : lp (fun _ : ℕ ↦ ℂ) 2} (hx : Memℓp (fun n : ℕ ↦ (d n : ℂ) * x n) 2) (m : ℕ) :
    (diagConjCLM A d hd hA x) m =
      ((d m)⁻¹ : ℂ) * (A ⟨fun n : ℕ ↦ (d n : ℂ) * x n, hx⟩) m := by
  let evalM : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] ℂ := lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 m
  let Dx : lp (fun _ : ℕ ↦ ℂ) 2 := ⟨fun n : ℕ ↦ (d n : ℂ) * x n, hx⟩
  have h1 := (evalM.comp (diagConjCLM A d hd hA)).hasSum
    (lp.hasSum_single (ENNReal.ofNat_ne_top (n := nat_lit 2)) x)
  have h2 := ((evalM.comp A).hasSum
    (lp.hasSum_single (ENNReal.ofNat_ne_top (n := nat_lit 2)) Dx)).mul_left ((d m)⁻¹ : ℂ)
  refine h1.unique (h2.congr_fun fun n ↦ ?_)
  have hs1 : lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (x n) = x n • lp.single 2 n (1 : ℂ) := by
    rw [← lp.single_smul, smul_eq_mul, mul_one]
  have hs2 : lp.single (E := fun _ : ℕ ↦ ℂ) 2 n ((d n : ℂ) * x n) =
      ((d n : ℂ) * x n) • lp.single 2 n (1 : ℂ) := by
    rw [← lp.single_smul, smul_eq_mul, mul_one]
  change (diagConjCLM A d hd hA (lp.single 2 n (x n))) m =
    ((d m)⁻¹ : ℂ) * (A (lp.single 2 n ((d n : ℂ) * x n))) m
  rw [hs1, hs2, map_smul, map_smul, FunLike.coe_smul, FunLike.coe_smul, Pi.smul_apply,
    Pi.smul_apply, diagConjCLM_single_apply, smul_eq_mul, smul_eq_mul, Complex.ofReal_div]
  have hdm : (d m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hd m).ne'
  field_simp

end DiagConj

end lp

/-! ### Section 3: Kacnel'son's Theorem on Hilbert Spaces -/

namespace HilbertBasis

section ReprConj

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (b : HilbertBasis ℕ ℂ H) (M : H →L[ℂ] H)

/-- Coordinate representation `b.repr ∘ M ∘ b.repr.symm` of a bounded operator `M : H →L[ℂ] H` on
`ℓ²(ℕ, ℂ)` with respect to a `ℕ`-indexed Hilbert basis `b`. -/
noncomputable def reprConjCLM : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  b.repr.toLinearIsometry.toContinuousLinearMap ∘L M ∘L
    b.repr.symm.toLinearIsometry.toContinuousLinearMap

/-- Definitional unfolding of `HilbertBasis.reprConjCLM`. -/
theorem reprConjCLM_def : b.reprConjCLM M =
    b.repr.toLinearIsometry.toContinuousLinearMap ∘L M ∘L
      b.repr.symm.toLinearIsometry.toContinuousLinearMap := rfl

@[simp, grind =] theorem reprConjCLM_apply (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    b.reprConjCLM M x = b.repr (M (b.repr.symm x)) := rfl

@[grind =] theorem reprConjCLM_single_apply (n m : ℕ) :
    (b.reprConjCLM M (lp.single 2 n 1)) m = ⟪b m, M (b n)⟫_ℂ := by
  rw [reprConjCLM_apply, b.repr_symm_single, b.repr_apply_apply]

@[simp] theorem norm_reprConjCLM : ‖b.reprConjCLM M‖ = ‖M‖ := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun x ↦ ?_)
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (b.reprConjCLM M)) fun v ↦ ?_)
  · rw [reprConjCLM_apply, b.repr.norm_map]
    simpa only [b.repr.symm.norm_map] using M.le_opNorm (b.repr.symm x)
  · have hv : M v = b.repr.symm (b.reprConjCLM M (b.repr v)) := by
      rw [reprConjCLM_apply, b.repr.symm_apply_apply, b.repr.symm_apply_apply]
    rw [hv, b.repr.symm.norm_map]
    simpa only [b.repr.norm_map] using (b.reprConjCLM M).le_opNorm (b.repr v)

/-- Transfer of the ordered vanishing condition along `b.repr`. -/
theorem reprConjCLM_single_eq_zero_of_lt (d : ℕ → ℝ)
    (hM : ∀ m n : ℕ, d m < d n → ⟪b m, M (b n)⟫_ℂ = 0) :
    ∀ m n : ℕ, d m < d n → (b.reprConjCLM M (lp.single 2 n 1)) m = 0 := fun m n hlt ↦ by
  rw [reprConjCLM_single_apply]; exact hM m n hlt

end ReprConj

section SummableDomain

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (b : HilbertBasis ℕ ℂ H) (d : ℕ → ℝ)

private lemma memℓp_mul_repr_of_summable {x : H}
    (hx : Summable fun n : ℕ ↦ ‖⟪b n, x⟫_ℂ‖ ^ 2 * (d n) ^ 2) :
    Memℓp (fun n : ℕ ↦ (d n : ℂ) * b.repr x n) 2 := by
  have h2 : (2 : ℝ≥0∞).toReal = (2 : ℕ) := by norm_num
  refine memℓp_gen ?_; simp only [h2, Real.rpow_natCast, b.repr_apply_apply]
  exact hx.congr fun n ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_comm]

/-- Square-summability of weighted coordinates `‖⟪b n, x⟫‖² (d n)²` implies norm-summability of the
weighted orthogonal series `∑' n, (d n * ⟪b n, x⟫) • b n` in `H`. -/
theorem summable_mul_inner_smul_of_summable {x : H}
    (hx : Summable fun n : ℕ ↦ ‖⟪b n, x⟫_ℂ‖ ^ 2 * (d n) ^ 2) :
    Summable (fun n : ℕ ↦ ((d n : ℂ) * ⟪b n, x⟫_ℂ) • b n) := by
  let Dx : lp (fun _ : ℕ ↦ ℂ) 2 :=
    ⟨fun n : ℕ ↦ (d n : ℂ) * b.repr x n, b.memℓp_mul_repr_of_summable d hx⟩
  have hDx : ∀ n : ℕ, Dx n = (d n : ℂ) * b.repr x n := fun _ ↦ rfl
  exact (b.hasSum_repr_symm Dx).summable.congr fun n ↦ by rw [hDx n, b.repr_apply_apply]

end SummableDomain

section DiagConj

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (b : HilbertBasis ℕ ℂ H) (M : H →L[ℂ] H) (d : ℕ → ℝ) (hd : ∀ n : ℕ, 0 < d n)
  (hM : ∀ m n : ℕ, d m < d n → ⟪b m, M (b n)⟫_ℂ = 0)

/-- Ordered diagonal similarity operator `D⁻¹ M D : H →L[ℂ] H` relative to `b : HilbertBasis ℕ ℂ H`
and positive weights `d : ℕ → ℝ` satisfying `d m < d n → ⟪b m, M (b n)⟫_ℂ = 0`. -/
noncomputable def diagConjCLM : H →L[ℂ] H :=
  b.repr.symm.toLinearIsometry.toContinuousLinearMap ∘L
    lp.diagConjCLM (b.reprConjCLM M) d hd (b.reprConjCLM_single_eq_zero_of_lt M d hM) ∘L
    b.repr.toLinearIsometry.toContinuousLinearMap

/-- Definitional formula for `HilbertBasis.diagConjCLM`. -/
theorem diagConjCLM_def : b.diagConjCLM M d hd hM =
    b.repr.symm.toLinearIsometry.toContinuousLinearMap ∘L
      lp.diagConjCLM (b.reprConjCLM M) d hd (b.reprConjCLM_single_eq_zero_of_lt M d hM) ∘L
      b.repr.toLinearIsometry.toContinuousLinearMap := rfl

@[simp, grind =] theorem diagConjCLM_apply (x : H) :
    b.diagConjCLM M d hd hM x = b.repr.symm
      (lp.diagConjCLM (b.reprConjCLM M) d hd
        (b.reprConjCLM_single_eq_zero_of_lt M d hM) (b.repr x)) := rfl

@[grind =] theorem inner_diagConjCLM_basis (m n : ℕ) :
    ⟪b m, b.diagConjCLM M d hd hM (b n)⟫_ℂ = ((d n / d m : ℝ) : ℂ) * ⟪b m, M (b n)⟫_ℂ := by
  rw [← b.repr_apply_apply, diagConjCLM_apply, b.repr.apply_symm_apply, b.repr_self,
    lp.diagConjCLM_single_apply, reprConjCLM_single_apply]

/-- Ordered diagonal similarity on `H` does not increase the operator norm:
`‖b.diagConjCLM M d hd hM‖ ≤ ‖M‖`. -/
theorem norm_diagConjCLM_le : ‖b.diagConjCLM M d hd hM‖ ≤ ‖M‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun x ↦ ?_
  rw [diagConjCLM_apply, b.repr.symm.norm_map]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    ((mul_le_mul_of_nonneg_right (lp.norm_diagConjCLM_le _ d hd _) (norm_nonneg _)).trans_eq
      (by rw [norm_reprConjCLM, b.repr.norm_map]))

/-- Uniqueness of `b.diagConjCLM`: any continuous linear operator `B : H →L[ℂ] H` sharing its
basis matrix entries equals `b.diagConjCLM M d hd hM`. -/
theorem eq_diagConjCLM_of_inner_eq (B : H →L[ℂ] H)
    (hB : ∀ m n : ℕ, ⟪b m, B (b n)⟫_ℂ = ((d n / d m : ℝ) : ℂ) * ⟪b m, M (b n)⟫_ℂ) :
    B = b.diagConjCLM M d hd hM := by
  have hrepr := lp.eq_diagConjCLM_of_single_eq (b.reprConjCLM M) d hd
    (b.reprConjCLM_single_eq_zero_of_lt M d hM) (b.reprConjCLM B) fun m n ↦ by
      rw [reprConjCLM_single_apply, reprConjCLM_single_apply, hB m n]
  ext x; apply b.repr.injective
  have hx : b.repr (B x) = b.reprConjCLM B (b.repr x) := by
    rw [reprConjCLM_apply, b.repr.symm_apply_apply]
  rw [hx, hrepr, diagConjCLM_apply, b.repr.apply_symm_apply]

/-- On any vector `x : H` in the domain of the diagonal operator `D` (`∑ ‖⟪b n, x⟫‖² d_n² < ∞`),
`b.diagConjCLM M d hd hM x` satisfies `⟪b m, (D⁻¹ M D) x⟫ = d_m⁻¹ ⟪b m, M (D x)⟫`. -/
theorem inner_diagConjCLM_apply_of_summable {x : H}
    (hx : Summable fun n : ℕ ↦ ‖⟪b n, x⟫_ℂ‖ ^ 2 * (d n) ^ 2) (m : ℕ) :
    ⟪b m, b.diagConjCLM M d hd hM x⟫_ℂ =
      ((d m)⁻¹ : ℂ) * ⟪b m, M (∑' n : ℕ, ((d n : ℂ) * ⟪b n, x⟫_ℂ) • b n)⟫_ℂ := by
  let hDx := b.memℓp_mul_repr_of_summable d hx
  let Dx : lp (fun _ : ℕ ↦ ℂ) 2 := ⟨fun n : ℕ ↦ (d n : ℂ) * b.repr x n, hDx⟩
  have hDx_apply : ∀ n : ℕ, Dx n = (d n : ℂ) * b.repr x n := fun _ ↦ rfl
  have htsum : (∑' n : ℕ, ((d n : ℂ) * ⟪b n, x⟫_ℂ) • b n) = b.repr.symm Dx :=
    ((b.hasSum_repr_symm Dx).congr_fun fun n ↦ by rw [hDx_apply n, b.repr_apply_apply]).tsum_eq
  rw [← b.repr_apply_apply, diagConjCLM_apply, b.repr.apply_symm_apply, htsum,
    lp.diagConjCLM_apply_of_summable _ d hd _ hDx m]
  congr 1; change (b.reprConjCLM M Dx) m = _; rw [reprConjCLM_apply, b.repr_apply_apply]

end DiagConj

section Kacnelson

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (b : HilbertBasis ℕ ℂ H) (M : H →L[ℂ] H)
  (γ : ℕ → ℝ) (hγ_pos : ∀ j : ℕ, 0 < γ j) (hγ_mono : Monotone γ)
  (hM : ∀ m n : ℕ, m < n → ⟪b m, M (b n)⟫_ℂ = 0)

/-- **Kacnel'son's Diagonal Similarity Operator**: for a bounded operator `M : H →L[ℂ] H` whose
matrix with respect to `b : HilbertBasis ℕ ℂ H` is lower-triangular (`m < n → ⟪b m, M (b n)⟫ = 0`)
and a monotone sequence `γ : ℕ → ℝ` of positive reals, `Γ⁻¹ M Γ` extends to a bounded linear
operator on `H` of norm at most `‖M‖`. -/
noncomputable def kacnelsonConjCLM : H →L[ℂ] H :=
  b.diagConjCLM M γ hγ_pos fun m n hlt ↦ hM m n (lt_of_not_ge fun hnm ↦ (hγ_mono hnm).not_gt hlt)

/-- Definitional specialization of `HilbertBasis.kacnelsonConjCLM` to `HilbertBasis.diagConjCLM`. -/
theorem kacnelsonConjCLM_def : b.kacnelsonConjCLM M γ hγ_pos hγ_mono hM =
    b.diagConjCLM M γ hγ_pos fun m n hlt ↦
      hM m n (lt_of_not_ge fun hnm ↦ (hγ_mono hnm).not_gt hlt) := rfl

/-- Matrix entries of `HilbertBasis.kacnelsonConjCLM` with respect to `b`:
`⟪b m, (Γ⁻¹ M Γ) (b n)⟫ = (γ n / γ m) * ⟪b m, M (b n)⟫`. -/
@[simp, grind =] theorem inner_kacnelsonConjCLM_basis (m n : ℕ) :
    ⟪b m, b.kacnelsonConjCLM M γ hγ_pos hγ_mono hM (b n)⟫_ℂ =
      ((γ n / γ m : ℝ) : ℂ) * ⟪b m, M (b n)⟫_ℂ :=
  b.inner_diagConjCLM_basis M γ hγ_pos _ m n

/-- **Kacnel'son's Inequality**: for any lower-triangular bounded operator `M` on `H` and any
monotone sequence `γ` of positive reals, `‖Γ⁻¹ M Γ‖ ≤ ‖M‖`. -/
theorem norm_kacnelsonConjCLM_le : ‖b.kacnelsonConjCLM M γ hγ_pos hγ_mono hM‖ ≤ ‖M‖ :=
  b.norm_diagConjCLM_le M γ hγ_pos _

/-- Uniqueness of `HilbertBasis.kacnelsonConjCLM` from its basis matrix entries. -/
theorem eq_kacnelsonConjCLM_of_inner_eq (B : H →L[ℂ] H)
    (hB : ∀ m n : ℕ, ⟪b m, B (b n)⟫_ℂ = ((γ n / γ m : ℝ) : ℂ) * ⟪b m, M (b n)⟫_ℂ) :
    B = b.kacnelsonConjCLM M γ hγ_pos hγ_mono hM :=
  b.eq_diagConjCLM_of_inner_eq M γ hγ_pos _ B hB

/-- Action of `HilbertBasis.kacnelsonConjCLM` on vectors in the domain of the diagonal operator `Γ`
(`Summable fun n ↦ ‖⟪b n, x⟫_ℂ‖ ^ 2 * (γ n) ^ 2`). -/
theorem inner_kacnelsonConjCLM_apply_of_summable {x : H}
    (hx : Summable fun n : ℕ ↦ ‖⟪b n, x⟫_ℂ‖ ^ 2 * (γ n) ^ 2) (m : ℕ) :
    ⟪b m, b.kacnelsonConjCLM M γ hγ_pos hγ_mono hM x⟫_ℂ =
      ((γ m)⁻¹ : ℂ) * ⟪b m, M (∑' n : ℕ, ((γ n : ℂ) * ⟪b n, x⟫_ℂ) • b n)⟫_ℂ :=
  b.inner_diagConjCLM_apply_of_summable M γ hγ_pos _ hx m

end Kacnelson

end HilbertBasis

/-! ### Section 4: Non-Vacuity and Hypothesis-Sharpness Witnesses -/

namespace lp

/-- Coordinate right-shift sequence `(0, x_0, x_1, …)` on `ℕ → ℂ`. -/
def shiftSeq (x : ℕ → ℂ) : ℕ → ℂ | 0 => 0 | n + 1 => x n

/-- Shifting a sequence in `ℓ²(ℕ, ℂ)` right by one index preserves the `ℓ²` norm series. -/
theorem hasSum_norm_shiftSeq (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    HasSum (fun m : ℕ ↦ ‖shiftSeq x m‖ ^ (2 : ℝ≥0∞).toReal) (‖x‖ ^ (2 : ℝ≥0∞).toReal) := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have h0 : ‖shiftSeq x 0‖ ^ (2 : ℝ≥0∞).toReal = 0 := by
    change ‖(0 : ℂ)‖ ^ (2 : ℝ≥0∞).toReal = 0
    rw [_root_.norm_zero, Real.zero_rpow hp.ne']
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, h0, sub_zero]
  exact lp.hasSum_norm hp x

/-- The unilateral forward shift `e_n ↦ e_{n + 1}` as a linear isometry on `ℓ²(ℕ, ℂ)`. -/
noncomputable def forwardShift : lp (fun _ : ℕ ↦ ℂ) 2 →ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 where
  toFun x := ⟨shiftSeq x, memℓp_gen (hasSum_norm_shiftSeq x).summable⟩
  map_add' x y := lp.ext (funext fun m ↦ by
    cases m with | zero => exact (zero_add 0).symm | succ _ => rfl)
  map_smul' c x := lp.ext (funext fun m ↦ by
    cases m with | zero => exact (mul_zero c).symm | succ _ => rfl)
  norm_map' x := by
    have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    have h1 := lp.hasSum_norm hp
      (⟨shiftSeq x, memℓp_gen (hasSum_norm_shiftSeq x).summable⟩ : lp (fun _ : ℕ ↦ ℂ) 2)
    exact Real.rpow_left_injOn hp.ne' (norm_nonneg _) (norm_nonneg _)
      (h1.unique (hasSum_norm_shiftSeq x))

/-- Definitional action of `lp.forwardShift` via `lp.shiftSeq`. -/
theorem forwardShift_def (x : lp (fun _ : ℕ ↦ ℂ) 2) (m : ℕ) : forwardShift x m = shiftSeq x m := rfl

@[simp, grind =] theorem forwardShift_apply_zero (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    forwardShift x 0 = 0 := rfl

@[simp, grind =] theorem forwardShift_apply_succ (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    forwardShift x (n + 1) = x n := rfl

@[simp, grind =] theorem forwardShift_single (n : ℕ) (c : ℂ) :
    forwardShift (lp.single 2 n c) = lp.single 2 (n + 1) c :=
  lp.ext (funext fun m ↦ by
    cases m with
    | zero => simp [lp.single_apply]
    | succ _ => simp [lp.single_apply, Pi.single_apply])

@[simp] theorem norm_forwardShift_toContinuousLinearMap :
    ‖forwardShift.toContinuousLinearMap‖ = 1 := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_) ?_
  · rw [one_mul, LinearIsometry.coe_toContinuousLinearMap, forwardShift.norm_map]
  · have h0 := forwardShift.toContinuousLinearMap.le_opNorm (lp.single 2 0 (1 : ℂ))
    rwa [LinearIsometry.coe_toContinuousLinearMap, forwardShift_single, norm_single_two_one,
      norm_single_two_one, mul_one] at h0

/-- The unilateral forward shift is strictly lower-triangular: `(S e_n)_m = 0` whenever `m < n`. -/
theorem forwardShift_lower_triangular (m n : ℕ) (hmn : m < n) :
    (forwardShift.toContinuousLinearMap (lp.single 2 n 1)) m = 0 := by
  change (forwardShift (lp.single 2 n 1)) m = 0
  rw [forwardShift_single, lp.single_apply, Pi.single_eq_of_ne (by omega)]

/-- The unilateral forward shift is genuinely non-diagonal (`(S e_0)_1 = 1`). -/
theorem forwardShift_not_diagonal :
    (forwardShift.toContinuousLinearMap (lp.single 2 0 1)) 1 = 1 := by
  change (forwardShift (lp.single 2 0 1)) 1 = 1
  rw [forwardShift_single, lp.single_apply_self]

/-- Non-vacuity and norm-attainment witness for `lp.diagConjCLM`: conjugating the non-diagonal
forward shift `e_n ↦ e_{n+1}` by the unbounded strictly increasing weights `d n = n + 1` yields a
bounded weighted shift of exact operator norm `1 = ‖forwardShift‖`. -/
theorem norm_diagConjCLM_forwardShift_succ :
    ‖diagConjCLM forwardShift.toContinuousLinearMap (fun n : ℕ ↦ (n : ℝ) + 1)
      (fun n ↦ by positivity)
      (fun m n hlt ↦ forwardShift_lower_triangular m n
        (by exact_mod_cast (add_lt_add_iff_right 1).mp hlt))‖ = 1 := by
  set B := diagConjCLM forwardShift.toContinuousLinearMap (fun n : ℕ ↦ (n : ℝ) + 1)
    (fun n ↦ by positivity)
    (fun m n hlt ↦ forwardShift_lower_triangular m n
      (by exact_mod_cast (add_lt_add_iff_right 1).mp hlt))
  refine le_antisymm
    ((norm_diagConjCLM_le _ _ _ _).trans_eq norm_forwardShift_toContinuousLinearMap)
    (le_of_tendsto_of_tendsto' (f := fun n : ℕ ↦ ((n : ℝ) + 1) / ((n : ℝ) + 2))
      (g := fun _ : ℕ ↦ ‖B‖) (b := atTop) ?_ tendsto_const_nhds fun n ↦ ?_)
  · have hfun : (fun n : ℕ ↦ ((n : ℝ) + 1) / ((n : ℝ) + 2)) =
        fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2) := funext fun n ↦ by
      have hden : (n : ℝ) + 2 ≠ 0 := by positivity
      field_simp; ring
    rw [hfun]
    have hdiv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1)).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1)).sub hdiv
  · have hentry : (B (lp.single 2 n 1)) (n + 1) = ((((n : ℝ) + 1) / ((n : ℝ) + 2) : ℝ) : ℂ) := by
      rw [diagConjCLM_single_apply]
      change ((((n : ℝ) + 1) / (((n + 1 : ℕ) : ℝ) + 1) : ℝ) : ℂ) *
        (forwardShift (lp.single 2 n 1)) (n + 1) = _
      rw [forwardShift_single, lp.single_apply_self, mul_one]; push_cast; ring_nf
    have hpos : 0 ≤ ((n : ℝ) + 1) / ((n : ℝ) + 2) := by positivity
    have hle := B.le_opNorm (lp.single 2 n (1 : ℂ))
    rw [norm_single_two_one, mul_one] at hle
    calc
      ((n : ℝ) + 1) / ((n : ℝ) + 2) = ‖(B (lp.single 2 n 1)) (n + 1)‖ := by
        rw [hentry, Complex.norm_of_nonneg hpos]
      _ ≤ ‖B (lp.single 2 n 1)‖ := norm_apply_le_norm_two (B (lp.single 2 n 1)) (n + 1)
      _ ≤ ‖B‖ := hle

/-- The upper-triangular rank-1 operator `x ↦ (x 1) • e_0` on `ℓ²(ℕ, ℂ)`. -/
noncomputable def upperRankOneCLM : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 1).smulRight (lp.single 2 0 (1 : ℂ))

/-- Definitional formula for `lp.upperRankOneCLM`. -/
theorem upperRankOneCLM_def (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    upperRankOneCLM x = (x 1) • lp.single 2 0 (1 : ℂ) := rfl

@[simp, grind =] theorem upperRankOneCLM_apply (x : lp (fun _ : ℕ ↦ ℂ) 2) (m : ℕ) :
    upperRankOneCLM x m = if m = 0 then x 1 else 0 := by
  rw [upperRankOneCLM_def, FunLike.coe_smul, Pi.smul_apply, lp.single_apply, Pi.single_apply,
    smul_eq_mul]
  split_ifs with hm
  · exact mul_one (x 1)
  · exact mul_zero (x 1)

@[simp, grind =] theorem upperRankOneCLM_single (n : ℕ) (c : ℂ) :
    upperRankOneCLM (lp.single 2 n c) = if n = 1 then lp.single 2 0 c else 0 := by
  by_cases hn : n = 1
  · subst hn; rw [ite_eq_left rfl]
    exact lp.ext (funext fun m ↦ by
      rw [upperRankOneCLM_apply, lp.single_apply, lp.single_apply, Pi.single_eq_same,
        Pi.single_apply])
  · rw [ite_eq_right hn]
    exact lp.ext (funext fun m ↦ by
      rw [upperRankOneCLM_apply, FunLike.coe_zero, Pi.zero_apply, lp.single_apply,
        Pi.single_eq_of_ne (Ne.symm hn), ite_self])

@[simp] theorem norm_upperRankOneCLM : ‖upperRankOneCLM‖ = 1 := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_) ?_
  · rw [upperRankOneCLM_def, norm_smul, norm_single_two_one, mul_one, one_mul]
    exact norm_apply_le_norm_two x 1
  · have h1 := upperRankOneCLM.le_opNorm (lp.single 2 1 (1 : ℂ))
    rwa [upperRankOneCLM_single, ite_eq_left rfl, norm_single_two_one, norm_single_two_one,
      mul_one] at h1

private def stepOneTwo (n : ℕ) : ℝ := if n = 0 then 1 else 2

/-- **Sharpness of the lower-triangularity hypothesis**: for the upper-triangular rank-1 operator
`A x = (x 1) • e_0` (`‖A‖ = 1`) and the positive monotone sequence `γ 0 = 1, γ (n + 1) = 2`, the
unique operator `B` with `⟪e_m, B e_n⟫ = (γ n / γ m) ⟪e_m, A e_n⟫` equals `2 • A` and has
`‖B‖ = 2 > 1 = ‖A‖`. -/
theorem existsUnique_upperRankOneCLM_conj_norm_eq_two :
    (∀ n : ℕ, 0 < (if n = 0 then (1 : ℝ) else 2)) ∧
      Monotone (fun n : ℕ ↦ if n = 0 then (1 : ℝ) else 2) ∧ ‖upperRankOneCLM‖ = 1 ∧
      (∃! B : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
        ∀ m n : ℕ, ⟪lp.single 2 m (1 : ℂ), B (lp.single 2 n 1)⟫_ℂ =
          (((if n = 0 then (1 : ℝ) else 2) / (if m = 0 then 1 else 2) : ℝ) : ℂ) *
            ⟪lp.single 2 m (1 : ℂ), upperRankOneCLM (lp.single 2 n 1)⟫_ℂ) ∧
      ∀ B : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
        (∀ m n : ℕ, ⟪lp.single 2 m (1 : ℂ), B (lp.single 2 n 1)⟫_ℂ =
          (((if n = 0 then (1 : ℝ) else 2) / (if m = 0 then 1 else 2) : ℝ) : ℂ) *
            ⟪lp.single 2 m (1 : ℂ), upperRankOneCLM (lp.single 2 n 1)⟫_ℂ) →
          B = (2 : ℂ) • upperRankOneCLM ∧ ‖B‖ = 2 := by
  change (∀ n : ℕ, 0 < stepOneTwo n) ∧ Monotone stepOneTwo ∧ ‖upperRankOneCLM‖ = 1 ∧
    (∃! B : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
      ∀ m n : ℕ, ⟪lp.single 2 m (1 : ℂ), B (lp.single 2 n 1)⟫_ℂ =
        ((stepOneTwo n / stepOneTwo m : ℝ) : ℂ) *
          ⟪lp.single 2 m (1 : ℂ), upperRankOneCLM (lp.single 2 n 1)⟫_ℂ) ∧
    ∀ B : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
      (∀ m n : ℕ, ⟪lp.single 2 m (1 : ℂ), B (lp.single 2 n 1)⟫_ℂ =
        ((stepOneTwo n / stepOneTwo m : ℝ) : ℂ) *
          ⟪lp.single 2 m (1 : ℂ), upperRankOneCLM (lp.single 2 n 1)⟫_ℂ) →
        B = (2 : ℂ) • upperRankOneCLM ∧ ‖B‖ = 2
  have hγ_pos : ∀ n : ℕ, 0 < stepOneTwo n := fun n ↦ by unfold stepOneTwo; split_ifs <;> norm_num
  have hγ_mono : Monotone stepOneTwo := fun m n hmn ↦ by
    unfold stepOneTwo; split_ifs with hm hn <;> first | exact le_rfl | omega | norm_num
  have h2A : ∀ m n : ℕ,
      ⟪lp.single 2 m (1 : ℂ), ((2 : ℂ) • upperRankOneCLM) (lp.single 2 n 1)⟫_ℂ =
        ((stepOneTwo n / stepOneTwo m : ℝ) : ℂ) *
          ⟪lp.single 2 m (1 : ℂ), upperRankOneCLM (lp.single 2 n 1)⟫_ℂ := fun m n ↦ by
    simp only [inner_single_one_left_eq, smul_apply, smul_eq_mul, upperRankOneCLM_apply,
      lp.single_apply, Pi.single_apply]
    split_ifs with hm hn
    · subst hm; have hn1 : 1 = n := hn; subst hn1; unfold stepOneTwo; norm_num
    · ring
    · ring
  have huniq : ∀ B : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
      (∀ m n : ℕ, ⟪lp.single 2 m (1 : ℂ), B (lp.single 2 n 1)⟫_ℂ =
        ((stepOneTwo n / stepOneTwo m : ℝ) : ℂ) *
          ⟪lp.single 2 m (1 : ℂ), upperRankOneCLM (lp.single 2 n 1)⟫_ℂ) →
        B = (2 : ℂ) • upperRankOneCLM := fun B hB ↦ by
    refine lp.ext_continuousLinearMap (ENNReal.ofNat_ne_top (n := nat_lit 2)) fun n ↦
      ContinuousLinearMap.ext_ring (lp.ext (funext fun m ↦ ?_))
    simp only [ContinuousLinearMap.comp_apply, lp.singleContinuousLinearMap_apply]
    have hm := hB m n; have hm2 := h2A m n
    simp only [inner_single_one_left_eq] at hm hm2; rw [hm, hm2]
  have hnorm2 : ‖(2 : ℂ) • upperRankOneCLM‖ = 2 := by
    refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_) ?_
    · rw [smul_apply, upperRankOneCLM_def, norm_smul, norm_smul, Complex.norm_ofNat,
        norm_single_two_one, mul_one]
      exact mul_le_mul_of_nonneg_left (norm_apply_le_norm_two x 1) (by norm_num)
    · have h1 := ((2 : ℂ) • upperRankOneCLM).le_opNorm (lp.single 2 1 (1 : ℂ))
      rwa [smul_apply, upperRankOneCLM_single, ite_eq_left rfl, norm_smul, Complex.norm_ofNat,
        norm_single_two_one, norm_single_two_one, mul_one, mul_one] at h1
  exact ⟨hγ_pos, hγ_mono, norm_upperRankOneCLM, ⟨(2 : ℂ) • upperRankOneCLM, h2A, huniq⟩,
    fun B hB ↦ ⟨huniq B hB, (huniq B hB) ▸ hnorm2⟩⟩

/-- **Sharpness of monotonicity**: for the lower-triangular forward shift `S` (`‖S‖ = 1`) and the
positive non-monotone sequence `γ 0 = 2, γ (n + 1) = 1`, there exists a bounded operator `B` with
`(B e_n)_m = (γ n / γ m) (S e_n)_m`, and every such operator satisfies `2 ≤ ‖B‖`. -/
theorem exists_forwardShift_conj_nonmonotone_norm_ge_two :
    (∀ n : ℕ, 0 < (if n = 0 then (2 : ℝ) else 1)) ∧
      (∃ B : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
        ∀ m n : ℕ, (B (lp.single 2 n 1)) m =
          (((if n = 0 then (2 : ℝ) else 1) / (if m = 0 then 2 else 1) : ℝ) : ℂ) *
            (forwardShift.toContinuousLinearMap (lp.single 2 n 1)) m) ∧
      ∀ B : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
        (∀ m n : ℕ, (B (lp.single 2 n 1)) m =
          (((if n = 0 then (2 : ℝ) else 1) / (if m = 0 then 2 else 1) : ℝ) : ℂ) *
            (forwardShift.toContinuousLinearMap (lp.single 2 n 1)) m) → 2 ≤ ‖B‖ := by
  refine ⟨fun n ↦ by split_ifs <;> norm_num, ?_, ?_⟩
  · let R0 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
      (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 0).smulRight (lp.single 2 1 (1 : ℂ))
    refine ⟨forwardShift.toContinuousLinearMap + R0, fun m n ↦ ?_⟩
    have hR0 : (R0 (lp.single 2 n 1)) m = (lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ)) 0 *
        (lp.single (E := fun _ : ℕ ↦ ℂ) 2 1 (1 : ℂ)) m := by
      simp [R0, ContinuousLinearMap.smulRight_apply, lp.evalCLM]
    rw [add_apply, FunLike.coe_add, Pi.add_apply, hR0]
    change (forwardShift (lp.single 2 n 1)) m + (lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ)) 0 *
      (lp.single (E := fun _ : ℕ ↦ ℂ) 2 1 (1 : ℂ)) m = _ * (forwardShift (lp.single 2 n 1)) m
    rw [forwardShift_single]; simp only [lp.single_apply, Pi.single_apply]
    by_cases hn : n = 0
    · subst hn; by_cases hm : m = 1
      · subst hm; norm_num
      · simp [hm]
    · simp only [Ne.symm hn, ↓reduceIte, zero_mul, add_zero]
      by_cases hm : m = n + 1
      · subst hm; simp [hn]
      · simp [hm]
  · intro B hB
    have h01 := hB 1 0
    change (B (lp.single 2 0 1)) 1 =
      ((((if (0 : ℕ) = 0 then (2 : ℝ) else 1) / (if (1 : ℕ) = 0 then 2 else 1)) : ℝ) : ℂ) *
        (forwardShift (lp.single 2 0 1)) 1 at h01
    rw [forwardShift_single, lp.single_apply_self] at h01; norm_num at h01
    have hle := B.le_opNorm (lp.single 2 0 (1 : ℂ))
    rw [norm_single_two_one, mul_one] at hle
    calc
      (2 : ℝ) = ‖(B (lp.single 2 0 1)) 1‖ := by rw [h01]; norm_num
      _ ≤ ‖B (lp.single 2 0 1)‖ := norm_apply_le_norm_two _ 1
      _ ≤ ‖B‖ := hle

/-- **Sharpness of positivity**: for the lower-triangular forward shift `S` (`‖S‖ = 1`) and the
monotone everywhere-nonzero negative sequence `γ 0 = -2, γ (n + 1) = -1`, there exists a bounded
operator `B` with `(B e_n)_m = (γ n / γ m) (S e_n)_m`, and every such `B` satisfies `2 ≤ ‖B‖`. -/
theorem exists_forwardShift_conj_neg_weights_norm_ge_two :
    (∀ n : ℕ, (if n = 0 then (-2 : ℝ) else -1) ≠ 0) ∧
      Monotone (fun n : ℕ ↦ if n = 0 then (-2 : ℝ) else -1) ∧
      (∃ B : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
        ∀ m n : ℕ, (B (lp.single 2 n 1)) m =
          (((if n = 0 then (-2 : ℝ) else -1) / (if m = 0 then -2 else -1) : ℝ) : ℂ) *
            (forwardShift.toContinuousLinearMap (lp.single 2 n 1)) m) ∧
      ∀ B : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
        (∀ m n : ℕ, (B (lp.single 2 n 1)) m =
          (((if n = 0 then (-2 : ℝ) else -1) / (if m = 0 then -2 else -1) : ℝ) : ℂ) *
            (forwardShift.toContinuousLinearMap (lp.single 2 n 1)) m) → 2 ≤ ‖B‖ := by
  have hmono : Monotone (fun n : ℕ ↦ if n = 0 then (-2 : ℝ) else -1) := fun m n hmn ↦ by
    dsimp only; split_ifs with hm hn <;> first | exact le_rfl | omega | norm_num
  obtain ⟨_, ⟨B, hB⟩, hbound⟩ := exists_forwardShift_conj_nonmonotone_norm_ge_two
  have hratio : ∀ m n : ℕ, (if n = 0 then (-2 : ℝ) else -1) / (if m = 0 then -2 else -1) =
      (if n = 0 then (2 : ℝ) else 1) / (if m = 0 then 2 else 1) := fun m n ↦ by
    split_ifs <;> norm_num
  refine ⟨fun n ↦ by split_ifs <;> norm_num, hmono, ⟨B, fun m n ↦ ?_⟩,
    fun B' hB' ↦ hbound B' fun m n ↦ ?_⟩
  · rw [hratio m n]; exact hB m n
  · rw [← hratio m n]; exact hB' m n

end lp
