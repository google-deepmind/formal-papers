module

public import PaperLib.Analysis.Sobolev.PeriodicBox.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Free Schrödinger Propagator, Duhamel Integral, Multiplier Compactness, and Volterra Equations

This module develops dispersive evolution and functional-analytic tools on periodic box Sobolev
spaces `PeriodicBoxSobolev L s` (`PeriodicBox.Basic`):

* the unitary free Schrödinger group `schrodinger L s t` ($e^{it\Delta}$), its strong and joint
  continuity, and its $H^{s+2} \to H^s$ infinitesimal generator;
* the Duhamel integral `duhamel L s g t`, its continuity, change-of-variables and Fourier-mode
  identities, equivalence with the modal ODE system, and $C^1$ differentiation formula;
* a general compactness multiplier convergence theorem on `Lp ℂ 2 μ` over an arbitrary measure
  space;
* a continuous integral Grönwall inequality and global existence, uniqueness, and exponential
  growth bounds for linear Volterra equations driven by strongly continuous non-expansive operator
  families on any complex Banach space via exponential Bielicki rescaling.

## Main declarations

* Free Schrödinger propagator: `PeriodicBox.schrodingerPhase`, `PeriodicBox.schrodinger`,
  `PeriodicBox.schrodinger_coeff`, `PeriodicBox.norm_schrodinger`,
  `PeriodicBox.inner_schrodinger`, `PeriodicBox.inner_schrodinger_left`,
  `PeriodicBox.schrodinger_zero`, `PeriodicBox.schrodinger_add`,
  `PeriodicBox.schrodinger_neg_comp`, `PeriodicBox.schrodinger_symm`,
  `PeriodicBox.schrodinger_comm_inclusion`, `PeriodicBox.schrodinger_comm_negLaplacian`,
  `PeriodicBox.continuous_schrodinger_apply`, `PeriodicBox.continuous_schrodinger_uncurry`,
  `PeriodicBox.hasDerivAt_inclusion_schrodinger`,
  `PeriodicBox.norm_inclusion_schrodinger_sub_le`.
* Duhamel integral and characterization: `PeriodicBox.duhamel`, `PeriodicBox.duhamel_zero`,
  `PeriodicBox.intervalIntegrable_schrodinger_comp`, `PeriodicBox.duhamel_eq_schrodinger_integral`,
  `PeriodicBox.duhamel_eq_change_var`, `PeriodicBox.norm_duhamel_le`,
  `PeriodicBox.continuousOn_duhamel`, `PeriodicBox.duhamel_coeff`,
  `PeriodicBox.inclusion_duhamel`, `PeriodicBox.duhamel_iff_modal_ode`,
  `PeriodicBox.duhamel_of_hasDerivWithinAt`, `PeriodicBox.hasDerivWithinAt_duhamel`,
  `PeriodicBox.freqSq_mul_duhamel_coeff`.
* Compactness multiplier convergence: `PeriodicBox.tendsto_mul_lp_of_bdd_ae_norm_tendsto_zero`,
  `PeriodicBox.tendsto_mul_lp_uniform_of_isCompact`,
  `PeriodicBox.tendsto_iSup_mul_lp_of_isCompact`.
* Volterra Grönwall and global linear Volterra theorem:
  `PeriodicBox.norm_le_exp_of_volterra_ineq`,
  `PeriodicBox.exists_unique_volterra_stronglyContinuous`.

## References

* Alessandro Duca, Vahagn Nersesyan, *Bilinear control and growth of Sobolev norms for the
  nonlinear Schr\"odinger equation*, arXiv:2101.12103 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace PeriodicBox

/-! ### 1. Unitary Free Schrödinger Propagator -/

section Propagator

variable {d : ℕ} {L : Fin d → ℝ} {r s : ℝ}

/-- The Fourier phase multiplier `exp(-i * t * freqSq L k)` of the free Schrödinger group
`e^{itΔ}` at mode `k`. -/
def schrodingerPhase (L : Fin d → ℝ) (t : ℝ) (k : Fin d → ℤ) : ℂ :=
  Complex.exp (-Complex.I * ((t * freqSq L k : ℝ) : ℂ))

theorem schrodingerPhase_def (L : Fin d → ℝ) (t : ℝ) (k : Fin d → ℤ) :
    schrodingerPhase L t k = Complex.exp (-Complex.I * ((t * freqSq L k : ℝ) : ℂ)) := by rfl

@[simp] theorem norm_schrodingerPhase (L : Fin d → ℝ) (t : ℝ) (k : Fin d → ℤ) :
    ‖schrodingerPhase L t k‖ = 1 := by
  rw [schrodingerPhase_def,
    show -Complex.I * ((t * freqSq L k : ℝ) : ℂ) = ((-(t * freqSq L k) : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

@[simp] theorem schrodingerPhase_zero (L : Fin d → ℝ) (k : Fin d → ℤ) :
    schrodingerPhase L 0 k = 1 := by
  simp [schrodingerPhase_def]

/-- Additivity of `schrodingerPhase` in time `t`. -/
theorem schrodingerPhase_add (L : Fin d → ℝ) (t₁ t₂ : ℝ) (k : Fin d → ℤ) :
    schrodingerPhase L (t₁ + t₂) k = schrodingerPhase L t₁ k * schrodingerPhase L t₂ k := by
  rw [schrodingerPhase_def, schrodingerPhase_def, schrodingerPhase_def, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- Time reversal conjugates `schrodingerPhase`. -/
theorem schrodingerPhase_neg (L : Fin d → ℝ) (t : ℝ) (k : Fin d → ℤ) :
    schrodingerPhase L (-t) k = starRingEnd ℂ (schrodingerPhase L t k) := by
  rw [schrodingerPhase_def, schrodingerPhase_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_mul, Complex.ofReal_neg]
  ring

@[simp] theorem schrodingerPhase_neg_mul (L : Fin d → ℝ) (t : ℝ) (k : Fin d → ℤ) :
    schrodingerPhase L (-t) k * schrodingerPhase L t k = 1 := by
  rw [← schrodingerPhase_add, neg_add_cancel, schrodingerPhase_zero]

@[simp] theorem schrodingerPhase_mul_neg (L : Fin d → ℝ) (t : ℝ) (k : Fin d → ℤ) :
    schrodingerPhase L t k * schrodingerPhase L (-t) k = 1 := by
  rw [← schrodingerPhase_add, add_neg_cancel, schrodingerPhase_zero]

private lemma continuous_schrodingerPhase (L : Fin d → ℝ) (k : Fin d → ℤ) :
    Continuous fun t : ℝ ↦ schrodingerPhase L t k := by
  simp only [schrodingerPhase_def]; fun_prop

private lemma memℓp_schrodinger (L : Fin d → ℝ) (s t : ℝ) (u : PeriodicBoxSobolev L s) :
    Memℓp (fun k ↦ normWeight L s k • (schrodingerPhase L t k * u.coeff k)) 2 :=
  u.memℓp.mono' fun k ↦ by
    rw [norm_smul, norm_smul, norm_mul, norm_schrodingerPhase, one_mul]

private def schrodingerFun (L : Fin d → ℝ) (s t : ℝ) (u : PeriodicBoxSobolev L s) :
    PeriodicBoxSobolev L s :=
  ⟨fun k ↦ schrodingerPhase L t k * u.coeff k, memℓp_schrodinger L s t u⟩

private lemma norm_schrodingerFun (L : Fin d → ℝ) (s t : ℝ) (u : PeriodicBoxSobolev L s) :
    ‖schrodingerFun L s t u‖ = ‖u‖ := by
  have h1 := hasSum_norm_sq (schrodingerFun L s t u)
  have heq : (fun k ↦ boxVol L * (1 + freqSq L k) ^ s * ‖(schrodingerFun L s t u).coeff k‖ ^ 2) =
      fun k ↦ boxVol L * (1 + freqSq L k) ^ s * ‖u.coeff k‖ ^ 2 := by
    ext k
    change boxVol L * (1 + freqSq L k) ^ s * ‖schrodingerPhase L t k * u.coeff k‖ ^ 2 = _
    rw [norm_mul, norm_schrodingerPhase, one_mul]
  rw [heq] at h1
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (h1.unique (hasSum_norm_sq u))

/-- The unitary free Schrödinger propagator `e^{itΔ}` on `PeriodicBoxSobolev L s`, multiplying
the `k`-th Fourier coefficient by `schrodingerPhase L t k = exp(-i * t * freqSq L k)`. -/
def schrodinger (L : Fin d → ℝ) (s t : ℝ) :
    PeriodicBoxSobolev L s ≃ₗᵢ[ℂ] PeriodicBoxSobolev L s where
  toFun := schrodingerFun L s t
  map_add' _ _ := by ext k; exact mul_add _ _ _
  map_smul' _ _ := by ext k; exact mul_left_comm _ _ _
  invFun := schrodingerFun L s (-t)
  left_inv u := by
    ext k
    change schrodingerPhase L (-t) k * (schrodingerPhase L t k * u.coeff k) = u.coeff k
    rw [← mul_assoc, schrodingerPhase_neg_mul, one_mul]
  right_inv u := by
    ext k
    change schrodingerPhase L t k * (schrodingerPhase L (-t) k * u.coeff k) = u.coeff k
    rw [← mul_assoc, schrodingerPhase_mul_neg, one_mul]
  norm_map' := norm_schrodingerFun L s t

theorem schrodinger_def (t : ℝ) (u : PeriodicBoxSobolev L s) :
    (schrodinger L s t u).coeff = fun k ↦ schrodingerPhase L t k * u.coeff k := by rfl

@[simp] theorem schrodinger_coeff (t : ℝ) (u : PeriodicBoxSobolev L s) (k : Fin d → ℤ) :
    (schrodinger L s t u).coeff k = schrodingerPhase L t k * u.coeff k := by rfl

/-- `schrodinger L s t` is an exact isometry on `PeriodicBoxSobolev L s`. -/
theorem norm_schrodinger (t : ℝ) (u : PeriodicBoxSobolev L s) :
    ‖schrodinger L s t u‖ = ‖u‖ :=
  (schrodinger L s t).norm_map u

/-- `schrodinger L s t` preserves the `PeriodicBoxSobolev L s` inner product. -/
theorem inner_schrodinger (t : ℝ) (u v : PeriodicBoxSobolev L s) :
    ⟪schrodinger L s t u, schrodinger L s t v⟫_ℂ = ⟪u, v⟫_ℂ :=
  (schrodinger L s t).inner_map_map u v

@[simp] theorem schrodinger_zero (u : PeriodicBoxSobolev L s) : schrodinger L s 0 u = u := by
  ext k; simp

/-- Group law `e^{i(t₁ + t₂)Δ} u = e^{it₁Δ}(e^{it₂Δ} u)`. -/
theorem schrodinger_add (t₁ t₂ : ℝ) (u : PeriodicBoxSobolev L s) :
    schrodinger L s (t₁ + t₂) u = schrodinger L s t₁ (schrodinger L s t₂ u) := by
  ext k; simp only [schrodinger_coeff, schrodingerPhase_add, mul_assoc]

@[simp] theorem schrodinger_neg_comp (t : ℝ) (u : PeriodicBoxSobolev L s) :
    schrodinger L s (-t) (schrodinger L s t u) = u := by
  rw [← schrodinger_add, neg_add_cancel, schrodinger_zero]

@[simp] theorem schrodinger_comp_neg (t : ℝ) (u : PeriodicBoxSobolev L s) :
    schrodinger L s t (schrodinger L s (-t) u) = u := by
  rw [← schrodinger_add, add_neg_cancel, schrodinger_zero]

/-- The inverse of `schrodinger L s t` is `schrodinger L s (-t)`. -/
@[simp] theorem schrodinger_symm (t : ℝ) :
    (schrodinger L s t).symm = schrodinger L s (-t) := by
  ext u k; rfl

/-- Adjoint identity `⟪e^{itΔ} u, v⟫ = ⟪u, e^{-itΔ} v⟫`. -/
theorem inner_schrodinger_left (t : ℝ) (u v : PeriodicBoxSobolev L s) :
    ⟪schrodinger L s t u, v⟫_ℂ = ⟪u, schrodinger L s (-t) v⟫_ℂ := by
  rw [← inner_schrodinger (-t), schrodinger_neg_comp]

/-- `schrodinger` commutes with the canonical Sobolev inclusion `Hˢ → Hʳ` (`r ≤ s`). -/
@[simp] theorem schrodinger_comm_inclusion (h : r ≤ s) (t : ℝ) (u : PeriodicBoxSobolev L s) :
    inclusion h (schrodinger L s t u) = schrodinger L r t (inclusion h u) := by
  ext k; simp

/-- `schrodinger` commutes with the negative periodic Laplacian `-Δ : Hˢ⁺² → Hˢ`. -/
@[simp] theorem schrodinger_comm_negLaplacian (t : ℝ) (u : PeriodicBoxSobolev L (s + 2)) :
    negLaplacian L s (schrodinger L (s + 2) t u) = schrodinger L s t (negLaplacian L s u) := by
  ext k; simp [mul_left_comm]

private lemma summable_sq_normWeight_mul_norm_coeff (u : PeriodicBoxSobolev L s) :
    Summable fun k ↦ (normWeight L s k * ‖u.coeff k‖) ^ 2 := by
  convert (hasSum_norm_sq u).summable using 1
  ext k; rw [mul_pow, normWeight_sq]

/-- Strong continuity of `t ↦ schrodinger L s t u` on `PeriodicBoxSobolev L s`. -/
theorem continuous_schrodinger_apply (u : PeriodicBoxSobolev L s) :
    Continuous fun t : ℝ ↦ schrodinger L s t u := by
  rw [continuous_iff_continuousAt]
  intro t₀
  refine tendsto_of_tendsto_coeff
    (bound := fun k ↦ 4 * (normWeight L s k * ‖u.coeff k‖) ^ 2)
    ((summable_sq_normWeight_mul_norm_coeff u).mul_left 4)
    (fun k ↦ ((continuous_schrodingerPhase L k).mul continuous_const).continuousAt)
    (Eventually.of_forall fun t k ↦ ?_)
  simp only [schrodinger_coeff, ← sub_mul, norm_mul]
  have hdiff : ‖schrodingerPhase L t k - schrodingerPhase L t₀ k‖ ≤ 2 :=
    (norm_sub_le _ _).trans_eq (by rw [norm_schrodingerPhase, norm_schrodingerPhase]; norm_num)
  have hle : normWeight L s k *
      (‖schrodingerPhase L t k - schrodingerPhase L t₀ k‖ * ‖u.coeff k‖) ≤
      2 * (normWeight L s k * ‖u.coeff k‖) := by
    nlinarith [mul_nonneg (normWeight_nonneg L s k) (norm_nonneg (u.coeff k))]
  exact (pow_le_pow_left₀ (mul_nonneg (normWeight_nonneg L s k) (by positivity)) hle 2).trans_eq
    (by ring)

/-- Joint continuity of `(t, u) ↦ schrodinger L s t u` on `ℝ × PeriodicBoxSobolev L s`. -/
theorem continuous_schrodinger_uncurry :
    Continuous fun p : ℝ × PeriodicBoxSobolev L s ↦ schrodinger L s p.1 p.2 := by
  rw [Metric.continuous_iff]
  intro ⟨t₀, u₀⟩ ε hε
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.1
    (continuous_schrodinger_apply u₀).continuousAt (ε / 2) (half_pos hε)
  refine ⟨min δ (ε / 2), lt_min hδ (half_pos hε), fun ⟨t, u⟩ h ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at h
  have h1 : dist (schrodinger L s t u) (schrodinger L s t u₀) < ε / 2 := by
    rw [dist_eq_norm, ← map_sub, norm_schrodinger, ← dist_eq_norm]
    exact h.2.trans_le (min_le_right _ _)
  exact (dist_triangle _ (schrodinger L s t u₀) _).trans_lt
    (by linarith [hcont (h.1.trans_le (min_le_left _ _))])

private lemma norm_exp_I_ofReal_sub_one_le (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ≤ |θ| := by
  have hder (x : ℝ) : HasDerivAt (fun y : ℝ ↦ Complex.exp (Complex.I * (y : ℂ)))
      (Complex.I * Complex.exp (Complex.I * (x : ℂ))) x := by
    have h1 : HasDerivAt (fun y : ℝ ↦ Complex.I * (y : ℂ)) Complex.I x := by
      simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_id x)).const_mul
        Complex.I
    simpa [mul_comm] using h1.cexp
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := θ)
    (fun x _ ↦ hder x) ((by fun_prop : Continuous _).intervalIntegrable 0 θ)
  rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at hftc
  rw [← hftc]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const (C := 1)
    (f := fun x : ℝ ↦ Complex.I * Complex.exp (Complex.I * (x : ℂ))) (a := 0) (b := θ)
    fun x _ ↦ by
      rw [norm_mul, Complex.norm_I, one_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]

private lemma norm_schrodingerPhase_sub_one_le (L : Fin d → ℝ) (t : ℝ) (k : Fin d → ℤ) :
    ‖schrodingerPhase L t k - 1‖ ≤ |t| * freqSq L k := by
  have h := norm_exp_I_ofReal_sub_one_le (-(t * freqSq L k))
  rw [show Complex.I * ((-(t * freqSq L k) : ℝ) : ℂ) = -Complex.I * ((t * freqSq L k : ℝ) : ℂ) by
      push_cast; ring] at h
  rw [schrodingerPhase_def]
  exact h.trans_eq (by rw [abs_neg, abs_mul, abs_of_nonneg (freqSq_nonneg L k)])

private lemma normWeight_mul_freqSq_le (L : Fin d → ℝ) (s : ℝ) (k : Fin d → ℤ) :
    normWeight L s k * freqSq L k ≤ normWeight L (s + 2) k := by
  rw [normWeight_def L (s + 2) k, sobolevWeight_add, ← mul_assoc, ← normWeight_def,
    show sobolevWeight L 2 k = 1 + freqSq L k by
      rw [sobolevWeight_def, div_self two_ne_zero, Real.rpow_one]]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (normWeight_nonneg L s k)

/-- Elementary Lipschitz bound in time for the free Schrödinger group on `Hˢ⁺² → Hˢ`:
`‖e^{itΔ} u - u‖_{Hˢ} ≤ |t| * ‖-Δ u‖_{Hˢ}`. -/
theorem norm_inclusion_schrodinger_sub_le (t : ℝ) (u : PeriodicBoxSobolev L (s + 2)) :
    ‖inclusion (by linarith : s ≤ s + 2) (schrodinger L (s + 2) t u - u)‖ ≤
      |t| * ‖negLaplacian L s u‖ := by
  have hsq : ‖inclusion (by linarith : s ≤ s + 2) (schrodinger L (s + 2) t u - u)‖ ^ 2 ≤
      (|t| * ‖negLaplacian L s u‖) ^ 2 := by
    rw [mul_pow]
    refine hasSum_le (fun k ↦ ?_)
      (hasSum_norm_sq (inclusion (by linarith : s ≤ s + 2) (schrodinger L (s + 2) t u - u)))
      ((hasSum_norm_sq (negLaplacian L s u)).mul_left (|t| ^ 2))
    simp only [inclusion_coeff, sub_coeff, schrodinger_coeff, negLaplacian_coeff, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (freqSq_nonneg L k)]
    rw [show schrodingerPhase L t k * u.coeff k - u.coeff k =
        (schrodingerPhase L t k - 1) * u.coeff k by ring, norm_mul]
    have hnn : 0 ≤ boxVol L * (1 + freqSq L k) ^ s :=
      mul_nonneg (boxVol_pos L).le (Real.rpow_nonneg (by linarith [freqSq_nonneg L k]) s)
    have hmul : (‖schrodingerPhase L t k - 1‖ * ‖u.coeff k‖) ^ 2 ≤
        |t| ^ 2 * (freqSq L k * ‖u.coeff k‖) ^ 2 := by
      have h1 : ‖schrodingerPhase L t k - 1‖ * ‖u.coeff k‖ ≤
          |t| * (freqSq L k * ‖u.coeff k‖) :=
        (mul_le_mul_of_nonneg_right (norm_schrodingerPhase_sub_one_le L t k)
          (norm_nonneg _)).trans_eq (by ring)
      simpa [mul_pow] using pow_le_pow_left₀ (by positivity) h1 2
    calc boxVol L * (1 + freqSq L k) ^ s * (‖schrodingerPhase L t k - 1‖ * ‖u.coeff k‖) ^ 2
        ≤ boxVol L * (1 + freqSq L k) ^ s * (|t| ^ 2 * (freqSq L k * ‖u.coeff k‖) ^ 2) :=
          mul_le_mul_of_nonneg_left hmul hnn
      _ = |t| ^ 2 * (boxVol L * (1 + freqSq L k) ^ s * (freqSq L k * ‖u.coeff k‖) ^ 2) := by ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

/-- Infinitesimal generator of the free Schrödinger group from `Hˢ⁺²` into `Hˢ`:
`d/dt (e^{itΔ} u) = -i (-Δ)(e^{itΔ} u) = i Δ (e^{itΔ} u)`. -/
theorem hasDerivAt_inclusion_schrodinger (t : ℝ) (u : PeriodicBoxSobolev L (s + 2)) :
    HasDerivAt
      (fun τ : ℝ ↦ inclusion (by linarith : s ≤ s + 2) (schrodinger L (s + 2) τ u))
      (-Complex.I • negLaplacian L s (schrodinger L (s + 2) t u)) t := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  set v := schrodinger L (s + 2) t u
  have hcoeff_rhs (k : Fin d → ℤ) :
      ((-Complex.I) • negLaplacian L s v).coeff k =
        (-Complex.I * (freqSq L k : ℂ)) * v.coeff k := by simp [mul_assoc]
  have hslope_coeff (h : ℝ) (k : Fin d → ℤ) :
      (h⁻¹ • (inclusion (by linarith : s ≤ s + 2) (schrodinger L (s + 2) (t + h) u) -
        inclusion (by linarith : s ≤ s + 2) (schrodinger L (s + 2) t u))).coeff k =
      ((h : ℂ)⁻¹ * (schrodingerPhase L h k - 1)) * v.coeff k := by
    rw [show t + h = h + t by ring, schrodinger_add h t u, real_smul_coeff, sub_coeff,
      inclusion_coeff, inclusion_coeff, schrodinger_coeff, Complex.ofReal_inv]
    ring
  refine tendsto_of_tendsto_coeff
    (bound := fun k ↦ 4 * (normWeight L (s + 2) k * ‖u.coeff k‖) ^ 2)
    ((summable_sq_normWeight_mul_norm_coeff u).mul_left 4) (fun k ↦ ?_) ?_
  · rw [show (fun h : ℝ ↦ (h⁻¹ • (inclusion (by linarith : s ≤ s + 2)
        (schrodinger L (s + 2) (t + h) u) -
        inclusion (by linarith : s ≤ s + 2) (schrodinger L (s + 2) t u))).coeff k) =
        fun h : ℝ ↦ ((h : ℂ)⁻¹ * (schrodingerPhase L h k - 1)) * v.coeff k from
          funext fun h ↦ hslope_coeff h k, hcoeff_rhs k]
    set c : ℂ := -Complex.I * (freqSq L k : ℂ)
    have hder : HasDerivAt (fun τ : ℝ ↦ schrodingerPhase L τ k) c 0 := by
      have hlin : HasDerivAt (fun τ : ℝ ↦ c * (τ : ℂ)) c 0 := by
        simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_id 0)).const_mul c
      have heq : (fun τ : ℝ ↦ schrodingerPhase L τ k) = fun τ : ℝ ↦ Complex.exp (c * (τ : ℂ)) := by
        ext τ; rw [schrodingerPhase_def]; congr 1; simp only [c, Complex.ofReal_mul]; ring
      rw [heq]; simpa [mul_zero, Complex.exp_zero] using hlin.cexp
    have hlim : Tendsto (fun h : ℝ ↦ (h : ℂ)⁻¹ * (schrodingerPhase L h k - 1)) (𝓝[≠] 0) (𝓝 c) := by
      simpa [zero_add, Complex.real_smul, Complex.ofReal_inv, schrodingerPhase_zero] using
        hasDerivAt_iff_tendsto_slope_zero.1 hder
    exact hlim.mul_const (v.coeff k)
  · filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0) k
    rw [hslope_coeff, hcoeff_rhs, ← sub_mul, norm_mul]
    have hnorm_v : ‖v.coeff k‖ = ‖u.coeff k‖ := by
      change ‖schrodingerPhase L t k * u.coeff k‖ = ‖u.coeff k‖
      rw [norm_mul, norm_schrodingerPhase, one_mul]
    rw [hnorm_v]
    have h1 : ‖(h : ℂ)⁻¹ * (schrodingerPhase L h k - 1)‖ ≤ freqSq L k := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
      calc |h|⁻¹ * ‖schrodingerPhase L h k - 1‖
          ≤ |h|⁻¹ * (|h| * freqSq L k) :=
            mul_le_mul_of_nonneg_left (norm_schrodingerPhase_sub_one_le L h k) (by positivity)
        _ = freqSq L k := by field_simp [abs_ne_zero.mpr hh]
    have h2 : ‖-Complex.I * (freqSq L k : ℂ)‖ = freqSq L k := by
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (freqSq_nonneg L k)]
    have hdiff : ‖(h : ℂ)⁻¹ * (schrodingerPhase L h k - 1) - (-Complex.I * (freqSq L k : ℂ))‖ ≤
        2 * freqSq L k := (norm_sub_le _ _).trans (by linarith)
    have hle : normWeight L s k *
        (‖(h : ℂ)⁻¹ * (schrodingerPhase L h k - 1) - (-Complex.I * (freqSq L k : ℂ))‖ *
          ‖u.coeff k‖) ≤ 2 * (normWeight L (s + 2) k * ‖u.coeff k‖) :=
      calc _ ≤ normWeight L s k * ((2 * freqSq L k) * ‖u.coeff k‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdiff (norm_nonneg _))
              (normWeight_nonneg L s k)
        _ = 2 * ((normWeight L s k * freqSq L k) * ‖u.coeff k‖) := by ring
        _ ≤ 2 * (normWeight L (s + 2) k * ‖u.coeff k‖) := by
            gcongr; exact normWeight_mul_freqSq_le L s k
    exact (pow_le_pow_left₀ (mul_nonneg (normWeight_nonneg L s k) (by positivity)) hle 2).trans_eq
      (by ring)

end Propagator

/-! ### 2. Duhamel Integral, Continuity, Modal ODE Equivalence, and Differentiation -/

section Duhamel

variable {d : ℕ} {L : Fin d → ℝ} {r s : ℝ}

/-- The free Schrödinger Duhamel integral `∫ τ in 0..t, e^{i(t - τ)Δ} g(τ)` in
`PeriodicBoxSobolev L s`. -/
def duhamel (L : Fin d → ℝ) (s : ℝ) (g : ℝ → PeriodicBoxSobolev L s) (t : ℝ) :
    PeriodicBoxSobolev L s :=
  ∫ τ in (0 : ℝ)..t, schrodinger L s (t - τ) (g τ)

theorem duhamel_def (L : Fin d → ℝ) (s : ℝ) (g : ℝ → PeriodicBoxSobolev L s) (t : ℝ) :
    duhamel L s g t = ∫ τ in (0 : ℝ)..t, schrodinger L s (t - τ) (g τ) := by rfl

@[simp] theorem duhamel_zero (g : ℝ → PeriodicBoxSobolev L s) : duhamel L s g 0 = 0 := by
  simp [duhamel_def]

/-- Scalar multiplication commutes with the Duhamel integral. -/
theorem duhamel_smul (c : ℂ) (g : ℝ → PeriodicBoxSobolev L s) (t : ℝ) :
    duhamel L s (fun τ ↦ c • g τ) t = c • duhamel L s g t := by
  simp only [duhamel_def, map_smul, intervalIntegral.integral_smul]

/-- For a curve `g` continuous on `uIcc a b`, `τ ↦ schrodinger L s (t - τ) (g τ)` is interval
integrable on `a..b`. -/
theorem intervalIntegrable_schrodinger_comp {a b : ℝ} {g : ℝ → PeriodicBoxSobolev L s}
    (t : ℝ) (hg : ContinuousOn g (Set.uIcc a b)) :
    IntervalIntegrable (fun τ ↦ schrodinger L s (t - τ) (g τ)) volume a b :=
  (continuous_schrodinger_uncurry.comp_continuousOn
    ((continuousOn_const.sub continuousOn_id).prodMk hg)).intervalIntegrable

/-- Factoring `e^{itΔ}` out of the Duhamel integral:
`duhamel L s g t = e^{itΔ} ∫ τ in 0..t, e^{-iτΔ} g(τ)`. -/
theorem duhamel_eq_schrodinger_integral {t : ℝ} {g : ℝ → PeriodicBoxSobolev L s}
    (hg : ContinuousOn g (Set.uIcc 0 t)) :
    duhamel L s g t = schrodinger L s t (∫ τ in (0 : ℝ)..t, schrodinger L s (-τ) (g τ)) := by
  have hint : IntervalIntegrable (fun τ ↦ schrodinger L s (-τ) (g τ)) volume 0 t := by
    simpa only [zero_sub] using intervalIntegrable_schrodinger_comp (0 : ℝ) hg
  let T : PeriodicBoxSobolev L s →L[ℂ] PeriodicBoxSobolev L s :=
    (schrodinger L s t).toContinuousLinearEquiv
  have hcomm : ∫ τ in (0 : ℝ)..t, T (schrodinger L s (-τ) (g τ)) =
      T (∫ τ in (0 : ℝ)..t, schrodinger L s (-τ) (g τ)) :=
    T.intervalIntegral_comp_comm hint
  rw [duhamel_def]
  change ∫ τ in (0 : ℝ)..t, schrodinger L s (t - τ) (g τ) =
    T (∫ τ in (0 : ℝ)..t, schrodinger L s (-τ) (g τ))
  rw [← hcomm]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  change schrodinger L s (t - τ) (g τ) = schrodinger L s t (schrodinger L s (-τ) (g τ))
  rw [sub_eq_add_neg, schrodinger_add]

/-- Change of variables `τ ↦ t - τ` in the Duhamel integral:
`duhamel L s g t = ∫ τ in 0..t, e^{iτΔ} g(t - τ)`. -/
theorem duhamel_eq_change_var (t : ℝ) (g : ℝ → PeriodicBoxSobolev L s) :
    duhamel L s g t = ∫ τ in (0 : ℝ)..t, schrodinger L s τ (g (t - τ)) := by
  have h := intervalIntegral.integral_comp_sub_left
    (f := fun τ ↦ schrodinger L s τ (g (t - τ))) (a := (0 : ℝ)) (b := t) t
  simp only [sub_self, sub_zero, sub_sub_cancel] at h
  exact h

/-- Norm bound for the Duhamel integral: `‖duhamel L s g t‖ ≤ ∫ τ in 0..t, ‖g τ‖` for `0 ≤ t`. -/
theorem norm_duhamel_le {t : ℝ} (ht : 0 ≤ t) (g : ℝ → PeriodicBoxSobolev L s) :
    ‖duhamel L s g t‖ ≤ ∫ τ in (0 : ℝ)..t, ‖g τ‖ := by
  rw [duhamel_def]
  calc ‖∫ τ in (0 : ℝ)..t, schrodinger L s (t - τ) (g τ)‖
      ≤ ∫ τ in (0 : ℝ)..t, ‖schrodinger L s (t - τ) (g τ)‖ :=
        intervalIntegral.norm_integral_le_integral_norm ht
    _ = ∫ τ in (0 : ℝ)..t, ‖g τ‖ := by simp_rw [norm_schrodinger]

/-- Continuity of the Duhamel integral `t ↦ duhamel L s g t` on `[0, T]` for `g` continuous on
`[0, T]`. -/
theorem continuousOn_duhamel {T : ℝ} (hT : 0 ≤ T) {g : ℝ → PeriodicBoxSobolev L s}
    (hg : ContinuousOn g (Set.Icc 0 T)) :
    ContinuousOn (duhamel L s g) (Set.Icc 0 T) := by
  have hg_neg : ContinuousOn (fun τ ↦ schrodinger L s (-τ) (g τ)) (Set.uIcc 0 T) := by
    rw [Set.uIcc_of_le hT]
    exact continuous_schrodinger_uncurry.comp_continuousOn (continuousOn_id.neg.prodMk hg)
  have hprim : ContinuousOn (fun t ↦ ∫ τ in (0 : ℝ)..t, schrodinger L s (-τ) (g τ))
      (Set.Icc 0 T) := by
    simpa only [Set.uIcc_of_le hT] using
      intervalIntegral.continuousOn_primitive_interval (hg_neg.integrableOn_compact isCompact_uIcc)
  have hcont : ContinuousOn
      (fun t ↦ schrodinger L s t (∫ τ in (0 : ℝ)..t, schrodinger L s (-τ) (g τ)))
      (Set.Icc 0 T) :=
    continuous_schrodinger_uncurry.comp_continuousOn (continuousOn_id.prodMk hprim)
  refine hcont.congr fun t ht ↦ ?_
  exact duhamel_eq_schrodinger_integral
    (hg.mono (by rw [Set.uIcc_of_le ht.1]; exact Set.Icc_subset_Icc_right ht.2))

/-- Fourier coefficients of the Duhamel integral:
`(duhamel L s g t).coeff k = ∫ τ in 0..t, schrodingerPhase L (t - τ) k * (g τ).coeff k`. -/
theorem duhamel_coeff (t : ℝ) {g : ℝ → PeriodicBoxSobolev L s}
    (hg : ContinuousOn g (Set.uIcc 0 t)) (k : Fin d → ℤ) :
    (duhamel L s g t).coeff k =
      ∫ τ in (0 : ℝ)..t, schrodingerPhase L (t - τ) k * (g τ).coeff k := by
  rw [duhamel_def, ← coeffCLM_apply L s k,
    ← (coeffCLM L s k).intervalIntegral_comp_comm (intervalIntegrable_schrodinger_comp t hg)]
  exact intervalIntegral.integral_congr fun τ _ ↦ by simp

/-- Canonical Sobolev inclusions commute with the Duhamel integral. -/
theorem inclusion_duhamel (h : r ≤ s) (t : ℝ) {g : ℝ → PeriodicBoxSobolev L s}
    (hg : ContinuousOn g (Set.uIcc 0 t)) :
    inclusion h (duhamel L s g t) = duhamel L r (fun τ ↦ inclusion h (g τ)) t := by
  rw [duhamel_def, duhamel_def,
    ← (inclusion (L := L) h).intervalIntegral_comp_comm (intervalIntegrable_schrodinger_comp t hg)]
  exact intervalIntegral.integral_congr fun τ _ ↦ schrodinger_comm_inclusion h (t - τ) (g τ)

private lemma hasDerivAt_schrodingerPhase (L : Fin d → ℝ) (k : Fin d → ℤ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ schrodingerPhase L τ k)
      ((-Complex.I * (freqSq L k : ℂ)) * schrodingerPhase L t k) t := by
  set c : ℂ := -Complex.I * (freqSq L k : ℂ)
  have hlin : HasDerivAt (fun τ : ℝ ↦ c * (τ : ℂ)) c t := by
    simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)).const_mul c
  have heq : (fun τ : ℝ ↦ schrodingerPhase L τ k) = fun τ : ℝ ↦ Complex.exp (c * (τ : ℂ)) := by
    ext τ; rw [schrodingerPhase_def]; congr 1; simp only [c, Complex.ofReal_mul]; ring
  have hd := hlin.cexp
  rw [← heq] at hd
  exact hd.congr_deriv (by rw [mul_comm, ← congrFun heq t])

private lemma hasDerivAt_schrodingerPhase_neg (L : Fin d → ℝ) (k : Fin d → ℤ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ schrodingerPhase L (-τ) k)
      ((Complex.I * (freqSq L k : ℂ)) * schrodingerPhase L (-t) k) t := by
  have h := (hasDerivAt_schrodingerPhase L k (-t)).scomp t (hasDerivAt_neg t)
  exact h.congr_deriv (by simp [neg_mul])

private lemma integral_eq_sub_of_hasDerivWithinAt_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {T : ℝ} {f f' : ℝ → E}
    (hf' : ContinuousOn f' (Set.Icc 0 T))
    (hderiv : ∀ τ ∈ Set.Icc 0 T, HasDerivWithinAt f (f' τ) (Set.Icc 0 T) τ)
    {a b : ℝ} (ha : a ∈ Set.Icc 0 T) (hb : b ∈ Set.Icc 0 T) (hab : a ≤ b) :
    ∫ τ in a..b, f' τ = f b - f a := by
  have hsub : Set.Icc a b ⊆ Set.Icc 0 T := fun x hx ↦ ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩
  have hcont_all : ContinuousOn f (Set.Icc 0 T) := fun τ hτ ↦ (hderiv τ hτ).continuousWithinAt
  have hdiff : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x := fun x hx ↦
    (hderiv x (hsub ⟨hx.1.le, hx.2.le⟩)).hasDerivAt
      (Filter.mem_of_superset (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦ hsub ⟨hy.1.le, hy.2.le⟩)
  have hint : IntervalIntegrable f' volume a b := by
    rw [← Set.uIcc_of_le hab] at hsub; exact (hf'.mono hsub).intervalIntegrable
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (hcont_all.mono hsub) hdiff hint

/-- **Modal ODE characterization of the Duhamel formula**: for `g` continuous on `[0, T]` (`0 ≤ T`),
`u` satisfies `u t = e^{itΔ} u₀ + duhamel L s g t` on `[0, T]` if and only if every Fourier mode
`t ↦ (u t).coeff k` solves the scalar initial value problem
`d/dt (u t)_k = -i |μ_k|² (u t)_k + (g t)_k`, `(u 0)_k = (u₀)_k` on `[0, T]`. -/
theorem duhamel_iff_modal_ode {T : ℝ} (hT : 0 ≤ T) {u g : ℝ → PeriodicBoxSobolev L s}
    {u₀ : PeriodicBoxSobolev L s} (hg : ContinuousOn g (Set.Icc 0 T)) :
    (∀ t ∈ Set.Icc 0 T, u t = schrodinger L s t u₀ + duhamel L s g t) ↔
      ∀ k : Fin d → ℤ, (u 0).coeff k = u₀.coeff k ∧
        ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt (fun τ ↦ (u τ).coeff k)
          ((-Complex.I * (freqSq L k : ℂ)) * (u t).coeff k + (g t).coeff k)
          (Set.Icc 0 T) t := by
  have hg_k (k : Fin d → ℤ) : ContinuousOn (fun σ ↦ (g σ).coeff k) (Set.Icc 0 T) := by
    simpa only [Function.comp_def, coeffCLM_apply] using
      (coeffCLM L s k).continuous.comp_continuousOn hg
  have hph_neg (k : Fin d → ℤ) :
      ContinuousOn (fun σ : ℝ ↦ schrodingerPhase L (-σ) k) (Set.Icc 0 T) :=
    ((continuous_schrodingerPhase L k).comp continuous_neg).continuousOn
  constructor
  · intro hduh k
    refine ⟨by rw [hduh 0 ⟨le_rfl, hT⟩]; simp, fun t ht ↦ ?_⟩
    have : Fact (t ∈ Set.Icc 0 T) := ⟨ht⟩
    let φ : ℝ → ℂ := fun σ ↦ schrodingerPhase L (-σ) k * (g σ).coeff k
    have hφ_cont : ContinuousOn φ (Set.Icc 0 T) := (hph_neg k).mul (hg_k k)
    have hφ_int : IntervalIntegrable φ volume 0 t :=
      (hφ_cont.mono (by
        rw [Set.uIcc_of_le ht.1]; exact Set.Icc_subset_Icc_right ht.2)).intervalIntegrable
    have hmeas : StronglyMeasurableAtFilter φ (𝓝[Set.Icc 0 T] t) volume :=
      hφ_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t
    have hint_der : HasDerivWithinAt (fun τ ↦ u₀.coeff k + ∫ σ in (0 : ℝ)..τ, φ σ)
        (φ t) (Set.Icc 0 T) t :=
      (intervalIntegral.integral_hasDerivWithinAt_right hφ_int hmeas
        (hφ_cont t ht)).const_add (u₀.coeff k)
    have hprod := (hasDerivAt_schrodingerPhase L k t).hasDerivWithinAt.mul hint_der
    have hcongr : Set.EqOn (fun τ ↦ (u τ).coeff k)
        (fun τ ↦ schrodingerPhase L τ k * (u₀.coeff k + ∫ σ in (0 : ℝ)..τ, φ σ))
        (Set.Icc 0 T) := fun τ hτ ↦ by
      dsimp only
      have hsub : Set.uIcc 0 τ ⊆ Set.Icc 0 T := by
        rw [Set.uIcc_of_le hτ.1]; exact Set.Icc_subset_Icc_right hτ.2
      rw [hduh τ hτ, add_coeff, schrodinger_coeff, duhamel_coeff τ (hg.mono hsub) k,
        mul_add, ← intervalIntegral.integral_const_mul]
      congr 1
      refine intervalIntegral.integral_congr fun σ _ ↦ ?_
      simp only [φ, ← mul_assoc, ← schrodingerPhase_add, sub_eq_add_neg]
    refine (hprod.congr hcongr (hcongr ht)).congr_deriv ?_
    have hct : (u t).coeff k = schrodingerPhase L t k * (u₀.coeff k + ∫ σ in (0 : ℝ)..t, φ σ) :=
      hcongr ht
    rw [hct]; simp only [φ, ← mul_assoc, schrodingerPhase_mul_neg, one_mul]
  · intro hmode t ht
    ext k
    have hsub : Set.uIcc 0 t ⊆ Set.Icc 0 T := by
      rw [Set.uIcc_of_le ht.1]; exact Set.Icc_subset_Icc_right ht.2
    obtain ⟨h0, hder⟩ := hmode k
    let w : ℝ → ℂ := fun τ ↦ schrodingerPhase L (-τ) k * (u τ).coeff k
    let w' : ℝ → ℂ := fun τ ↦ schrodingerPhase L (-τ) k * (g τ).coeff k
    have hw'_cont : ContinuousOn w' (Set.Icc 0 T) := (hph_neg k).mul (hg_k k)
    have hw_der : ∀ τ ∈ Set.Icc 0 T, HasDerivWithinAt w (w' τ) (Set.Icc 0 T) τ := fun τ hτ ↦
      ((hasDerivAt_schrodingerPhase_neg L k τ).hasDerivWithinAt.mul (hder τ hτ)).congr_deriv
        (by simp only [w']; ring)
    have hftc := integral_eq_sub_of_hasDerivWithinAt_Icc hw'_cont hw_der ⟨le_rfl, hT⟩ ht ht.1
    have hwt : w t = u₀.coeff k + ∫ τ in (0 : ℝ)..t, w' τ := by rw [hftc]; simp [w, h0]
    have hu_eq : (u t).coeff k = schrodingerPhase L t k * w t := by
      simp only [w, ← mul_assoc, schrodingerPhase_mul_neg, one_mul]
    rw [hu_eq, hwt, mul_add, add_coeff, schrodinger_coeff, duhamel_coeff t (hg.mono hsub) k,
      ← intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    simp only [w', ← mul_assoc, ← schrodingerPhase_add, sub_eq_add_neg]

private lemma hasDerivWithinAt_coeff {f : ℝ → PeriodicBoxSobolev L s} {f' : PeriodicBoxSobolev L s}
    {S : Set ℝ} {t : ℝ} (h : HasDerivWithinAt f f' S t) (k : Fin d → ℤ) :
    HasDerivWithinAt (fun τ ↦ (f τ).coeff k) (f'.coeff k) S t := by
  have h1 := ((coeffCLM L s k).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t h
  simpa only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars', coeffCLM_apply] using h1

/-- Any solution of `i u'(t) = -Δ u(t) + f(t)` on `[0, T]` satisfies the Duhamel integral
identity `u(t) = e^{itΔ} u(0) - i duhamel L s f t`. -/
theorem duhamel_of_hasDerivWithinAt {T : ℝ} (hT : 0 ≤ T)
    {u : ℝ → PeriodicBoxSobolev L (s + 2)} {u' f : ℝ → PeriodicBoxSobolev L s}
    (hf : ContinuousOn f (Set.Icc 0 T))
    (hderiv : ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun τ ↦ inclusion (by linarith : s ≤ s + 2) (u τ))
        (u' t) (Set.Icc 0 T) t)
    (heq : ∀ t ∈ Set.Icc 0 T, Complex.I • u' t = negLaplacian L s (u t) + f t)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    inclusion (by linarith : s ≤ s + 2) (u t) =
      schrodinger L s t (inclusion (by linarith : s ≤ s + 2) (u 0)) +
        (-Complex.I) • duhamel L s f t := by
  rw [← duhamel_smul]
  refine (duhamel_iff_modal_ode hT
    (u := fun τ ↦ inclusion (by linarith : s ≤ s + 2) (u τ))
    (g := fun τ ↦ (-Complex.I) • f τ) (hf.const_smul (-Complex.I))).2
    (fun k ↦ ⟨rfl, fun τ hτ ↦ ?_⟩) t ht
  refine (hasDerivWithinAt_coeff (hderiv τ hτ) k).congr_deriv ?_
  have heq_k := congrArg (fun w : PeriodicBoxSobolev L s ↦ (-Complex.I) * w.coeff k) (heq τ hτ)
  simp only [smul_coeff, add_coeff, negLaplacian_coeff, inclusion_coeff] at heq_k ⊢
  calc (u' τ).coeff k
      = (-Complex.I) * (Complex.I * (u' τ).coeff k) := by
          rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
    _ = (-Complex.I) * ((freqSq L k : ℂ) * (u τ).coeff k + (f τ).coeff k) := heq_k
    _ = (-Complex.I * (freqSq L k : ℂ)) * (u τ).coeff k + (-Complex.I) * (f τ).coeff k := by ring

private lemma norm_slope_sub_le_of_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T η : ℝ} {g g' : ℝ → E}
    (hderiv : ∀ τ ∈ Set.Icc 0 T, HasDerivWithinAt g (g' τ) (Set.Icc 0 T) τ)
    {a b : ℝ} (ha : a ∈ Set.Icc 0 T) (hb : b ∈ Set.Icc 0 T) (hne : a ≠ b)
    (hη : ∀ x ∈ Set.uIcc a b, ‖g' x - g' b‖ ≤ η) :
    ‖(a - b)⁻¹ • (g a - g b) - g' b‖ ≤ η := by
  have hsub : Set.uIcc a b ⊆ Set.Icc 0 T := Set.uIcc_subset_Icc ha hb
  have hψ : ∀ x ∈ Set.uIcc a b,
      HasDerivWithinAt (fun y ↦ g y - y • g' b) (g' x - g' b) (Set.uIcc a b) x := fun x hx ↦
    ((hderiv x (hsub hx)).mono hsub).sub
      (by simpa using (hasDerivWithinAt_id x (Set.uIcc a b)).smul_const (g' b))
  have hmvt := (convex_uIcc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hψ hη
    Set.right_mem_uIcc Set.left_mem_uIcc
  have hdiff : (g a - a • g' b) - (g b - b • g' b) = (g a - g b) - (a - b) • g' b := by
    rw [sub_smul]; abel
  rw [hdiff, Real.norm_eq_abs] at hmvt
  have hpos : 0 < |a - b| := abs_pos.2 (sub_ne_zero.2 hne)
  have heq : (a - b)⁻¹ • (g a - g b) - g' b = (a - b)⁻¹ • ((g a - g b) - (a - b) • g' b) := by
    symm; rw [smul_sub, smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hne), one_smul]
  rw [heq, norm_smul, Real.norm_eq_abs, abs_inv]
  calc |a - b|⁻¹ * ‖(g a - g b) - (a - b) • g' b‖
      ≤ |a - b|⁻¹ * (η * |a - b|) := mul_le_mul_of_nonneg_left hmvt (by positivity)
    _ = η := by field_simp [hpos.ne']

private lemma intervalIntegrable_schrodinger_sub {T : ℝ} {h : ℝ → PeriodicBoxSobolev L s}
    (hh : ContinuousOn h (Set.Icc 0 T)) {r a b : ℝ} (hr : r ∈ Set.Icc 0 T)
    (ha : a ∈ Set.Icc 0 r) (hb : b ∈ Set.Icc 0 r) :
    IntervalIntegrable (fun τ ↦ schrodinger L s τ (h (r - τ))) volume a b :=
  (continuous_schrodinger_uncurry.comp_continuousOn (continuousOn_id.prodMk
    (hh.comp (continuousOn_const.sub continuousOn_id) fun τ hτ ↦ by
      have hτ' : τ ∈ Set.Icc 0 r := Set.uIcc_subset_Icc ha hb hτ
      exact ⟨sub_nonneg.2 hτ'.2, by dsimp; linarith [hτ'.1, hr.2]⟩))).intervalIntegrable

private lemma norm_avg_schrodinger_sub_le {T t a b c δ ε : ℝ} {g : ℝ → PeriodicBoxSobolev L s}
    (hg : ContinuousOn g (Set.Icc 0 T)) (hab : a ≤ b) (hpos : 0 < δ) (hδT : δ ≤ T)
    (hba : b - a = δ)
    (hg0 : ∀ x ∈ Set.Icc 0 T, |x| ≤ δ → ‖g x - g 0‖ < ε / 6)
    (hSt : ∀ x, |x - t| ≤ δ → ‖schrodinger L s x (g 0) - schrodinger L s t (g 0)‖ < ε / 6)
    (hτ_prop : ∀ τ ∈ Set.Icc a b, c - τ ∈ Set.Icc 0 δ ∧ |τ - t| ≤ δ) :
    ‖(δ⁻¹ • ∫ τ in a..b, schrodinger L s τ (g (c - τ))) - schrodinger L s t (g 0)‖ ≤ ε / 3 := by
  have hconst : schrodinger L s t (g 0) = δ⁻¹ • ∫ _τ in a..b, schrodinger L s t (g 0) := by
    rw [intervalIntegral.integral_const, hba, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
  have hint1 : IntervalIntegrable (fun τ ↦ schrodinger L s τ (g (c - τ))) volume a b :=
    (continuous_schrodinger_uncurry.comp_continuousOn (continuousOn_id.prodMk
      (hg.comp (continuousOn_const.sub continuousOn_id) fun τ hτ ↦ by
        rw [Set.uIcc_of_le hab] at hτ
        exact ⟨(hτ_prop τ hτ).1.1, (hτ_prop τ hτ).1.2.trans hδT⟩))).intervalIntegrable
  rw [hconst, ← smul_sub, ← intervalIntegral.integral_sub hint1 intervalIntegrable_const,
    norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le)]
  have hnorm : ‖∫ τ in a..b, (schrodinger L s τ (g (c - τ)) - schrodinger L s t (g 0))‖ ≤
      (ε / 3) * |b - a| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ ?_
    rw [Set.uIoc_of_le hab] at hτ
    obtain ⟨hcτ, hτt⟩ := hτ_prop τ ⟨hτ.1.le, hτ.2⟩
    have h1 := hg0 (c - τ) ⟨hcτ.1, hcτ.2.trans hδT⟩ (by rw [abs_of_nonneg hcτ.1]; exact hcτ.2)
    have h2 := hSt τ hτt
    calc ‖schrodinger L s τ (g (c - τ)) - schrodinger L s t (g 0)‖
        ≤ ‖schrodinger L s τ (g (c - τ) - g 0)‖ +
            ‖schrodinger L s τ (g 0) - schrodinger L s t (g 0)‖ := by
          simpa only [map_sub, sub_add_sub_cancel] using
            norm_add_le (schrodinger L s τ (g (c - τ)) - schrodinger L s τ (g 0))
              (schrodinger L s τ (g 0) - schrodinger L s t (g 0))
      _ ≤ ε / 3 := by rw [norm_schrodinger]; linarith
  calc δ⁻¹ * ‖∫ τ in a..b, (schrodinger L s τ (g (c - τ)) - schrodinger L s t (g 0))‖
      ≤ δ⁻¹ * ((ε / 3) * |b - a|) := mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ = ε / 3 := by rw [abs_of_nonneg (sub_nonneg.2 hab), hba]; field_simp [hpos.ne']

/-- **Differentiation of the Duhamel integral for `C¹` forcing**: if `g` has continuous
derivative `g'` on `[0, T]` (`0 ≤ T`), then `duhamel L s g` is differentiable within `[0, T]` at
every `t ∈ [0, T]` with derivative `e^{itΔ} g(0) + duhamel L s g' t`. -/
theorem hasDerivWithinAt_duhamel {T : ℝ} (hT : 0 ≤ T) {g g' : ℝ → PeriodicBoxSobolev L s}
    (hg' : ContinuousOn g' (Set.Icc 0 T))
    (hderiv : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt g (g' t) (Set.Icc 0 T) t)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (duhamel L s g)
      (schrodinger L s t (g 0) + duhamel L s g' t) (Set.Icc 0 T) t := by
  have hg : ContinuousOn g (Set.Icc 0 T) := fun τ hτ ↦ (hderiv τ hτ).continuousWithinAt
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg'
  have hT1 : 0 < T + 1 := by linarith
  obtain ⟨δ₁, hδ₁, hg0⟩ := Metric.continuousWithinAt_iff.1
    (hg 0 ⟨le_rfl, hT⟩) (ε / 6) (by positivity)
  obtain ⟨δ₂, hδ₂, hSt⟩ := Metric.continuousAt_iff.1
    (continuous_schrodinger_apply (g 0)).continuousAt (ε / 6) (by positivity)
  obtain ⟨δ₃, hδ₃, hunif⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hg') (ε / (3 * (T + 1))) (by positivity)
  let δ₄ : ℝ := ε / (3 * (max M 0 + 1))
  have hδ₄ : 0 < δ₄ := by positivity
  refine ⟨min (min δ₁ δ₂) (min δ₃ δ₄), lt_min (lt_min hδ₁ hδ₂) (lt_min hδ₃ hδ₄),
    fun r ⟨hrI, hrne⟩ hdist ↦ ?_⟩
  have hrne' : r ≠ t := hrne
  have hrt1 : |r - t| < δ₁ :=
    (Real.dist_eq r t ▸ hdist).trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hrt2 : |r - t| < δ₂ :=
    (Real.dist_eq r t ▸ hdist).trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hrt3 : |r - t| < δ₃ :=
    (Real.dist_eq r t ▸ hdist).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hrt4 : |r - t| < δ₄ :=
    (Real.dist_eq r t ▸ hdist).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hrt_le_T : |r - t| ≤ T := abs_sub_le_iff.2 ⟨by linarith [hrI.2, ht.1],
    by linarith [ht.2, hrI.1]⟩
  have hbd_end (a b c : ℝ) (hab : a ≤ b) (hba : b - a = |r - t|)
      (hp : ∀ τ ∈ Set.Icc a b, c - τ ∈ Set.Icc 0 |r - t| ∧ |τ - t| ≤ |r - t|) :=
    norm_avg_schrodinger_sub_le hg hab (abs_pos.2 (sub_ne_zero.2 hrne')) hrt_le_T hba
      (fun x hx hxd ↦ by
        rw [← dist_eq_norm]; exact hg0 hx (by rw [Real.dist_eq, sub_zero]; exact hxd.trans_lt hrt1))
      (fun x hxd ↦ by
        rw [← dist_eq_norm]; exact hSt (by rw [Real.dist_eq]; exact hxd.trans_lt hrt2))
      hp
  have hbd_bulk : ∀ m ∈ Set.Icc 0 (min r t),
      ‖∫ τ in (0 : ℝ)..m, schrodinger L s τ
        ((r - t)⁻¹ • (g (r - τ) - g (t - τ)) - g' (t - τ))‖ ≤ ε / 3 := fun m hm ↦ by
    have hnorm : ‖∫ τ in (0 : ℝ)..m, schrodinger L s τ
        ((r - t)⁻¹ • (g (r - τ) - g (t - τ)) - g' (t - τ))‖ ≤
        (ε / (3 * (T + 1))) * |m - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ ?_
      rw [Set.uIoc_of_le hm.1] at hτ; rw [norm_schrodinger, show r - t = (r - τ) - (t - τ) by ring]
      have hτr : r - τ ∈ Set.Icc 0 T :=
        ⟨by linarith [hτ.2, hm.2, min_le_left r t], by linarith [hτ.1, hrI.2]⟩
      have hτt : t - τ ∈ Set.Icc 0 T :=
        ⟨by linarith [hτ.2, hm.2, min_le_right r t], by linarith [hτ.1, ht.2]⟩
      refine norm_slope_sub_le_of_bound hderiv hτr hτt (fun h ↦ hrne' (by linarith)) fun x hx ↦ ?_
      rw [← dist_eq_norm]
      refine (hunif x (Set.uIcc_subset_Icc hτr hτt hx) (t - τ) hτt ?_).le
      rw [Real.dist_eq]; rw [Set.mem_uIcc] at hx
      exact (abs_sub_le_iff.2 (by rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        constructor <;> linarith [le_abs_self (r - t), neg_le_abs (r - t)])).trans_lt hrt3
    calc ‖∫ τ in (0 : ℝ)..m, _‖
        ≤ (ε / (3 * (T + 1))) * m := by rwa [sub_zero, abs_of_nonneg hm.1] at hnorm
      _ ≤ (ε / (3 * (T + 1))) * (T + 1) := by
          gcongr; linarith [hm.2.trans ((min_le_right r t).trans ht.2)]
      _ = ε / 3 := by field_simp [hT1.ne']
  have hsub_bulk : ∀ m ∈ Set.Icc 0 (min r t),
      (r - t)⁻¹ • ((∫ τ in (0 : ℝ)..m, schrodinger L s τ (g (r - τ))) -
        ∫ τ in (0 : ℝ)..m, schrodinger L s τ (g (t - τ))) -
        ∫ τ in (0 : ℝ)..m, schrodinger L s τ (g' (t - τ)) =
      ∫ τ in (0 : ℝ)..m, schrodinger L s τ
        ((r - t)⁻¹ • (g (r - τ) - g (t - τ)) - g' (t - τ)) := fun m hm ↦ by
    have hi_r := intervalIntegrable_schrodinger_sub hg hrI ⟨le_rfl, hrI.1⟩
      ⟨hm.1, hm.2.trans (min_le_left _ _)⟩
    have hi_t := intervalIntegrable_schrodinger_sub hg ht ⟨le_rfl, ht.1⟩
      ⟨hm.1, hm.2.trans (min_le_right _ _)⟩
    have hi_g' := intervalIntegrable_schrodinger_sub hg' ht ⟨le_rfl, ht.1⟩
      ⟨hm.1, hm.2.trans (min_le_right _ _)⟩
    have hsmul (τ c : ℝ) (x : PeriodicBoxSobolev L s) :
        c • schrodinger L s τ x = schrodinger L s τ (c • x) := by
      rw [← Complex.coe_smul, ← Complex.coe_smul, map_smul]
    have hi_diff : IntervalIntegrable
        (fun τ ↦ schrodinger L s τ ((r - t)⁻¹ • (g (r - τ) - g (t - τ)))) volume 0 m := by
      convert (hi_r.sub hi_t).smul (r - t)⁻¹ using 1
      funext τ; dsimp only [Pi.smul_apply]; rw [← map_sub, hsmul]
    rw [← intervalIntegral.integral_sub hi_r hi_t, ← intervalIntegral.integral_smul,
      intervalIntegral.integral_congr (fun τ _ ↦ by rw [← map_sub, hsmul]),
      ← intervalIntegral.integral_sub hi_diff hi_g']
    exact intervalIntegral.integral_congr fun τ _ ↦ by rw [← map_sub]
  rw [dist_eq_norm, slope_def_module, duhamel_eq_change_var r g, duhamel_eq_change_var t g,
    duhamel_eq_change_var t g']
  rcases lt_or_gt_of_ne hrne' with hlt | hgt
  · have hsplit_g := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_schrodinger_sub hg ht ⟨le_rfl, ht.1⟩ ⟨hrI.1, hlt.le⟩)
      (intervalIntegrable_schrodinger_sub hg ht ⟨hrI.1, hlt.le⟩ ⟨ht.1, le_rfl⟩)
    have hsplit_g' := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_schrodinger_sub hg' ht ⟨le_rfl, ht.1⟩ ⟨hrI.1, hlt.le⟩)
      (intervalIntegrable_schrodinger_sub hg' ht ⟨hrI.1, hlt.le⟩ ⟨ht.1, le_rfl⟩)
    have hneg : -(r - t)⁻¹ = |r - t|⁻¹ := by
      rw [abs_of_neg (sub_neg.2 hlt), ← inv_neg, neg_sub]
    have hdiff_eq : (r - t)⁻¹ • ((∫ τ in (0 : ℝ)..r, schrodinger L s τ (g (r - τ))) -
        ∫ τ in (0 : ℝ)..t, schrodinger L s τ (g (t - τ))) -
        (schrodinger L s t (g 0) + ∫ τ in (0 : ℝ)..t, schrodinger L s τ (g' (t - τ))) =
        ((|r - t|⁻¹ • ∫ τ in r..t, schrodinger L s τ (g (t - τ))) - schrodinger L s t (g 0)) +
        (∫ τ in (0 : ℝ)..r, schrodinger L s τ
          ((r - t)⁻¹ • (g (r - τ) - g (t - τ)) - g' (t - τ))) -
        ∫ τ in r..t, schrodinger L s τ (g' (t - τ)) := by
      rw [← hsplit_g, ← hsplit_g', ← hsub_bulk r ⟨hrI.1, le_min le_rfl hlt.le⟩,
        sub_add_eq_sub_sub, smul_sub, ← hneg, neg_smul]; abel_nf; module
    rw [hdiff_eq]
    have h1 := hbd_end r t t hlt.le (by rw [abs_of_neg (sub_neg.2 hlt)]; ring) fun τ hτ ↦
      ⟨⟨sub_nonneg.2 hτ.2, by rw [abs_of_neg (sub_neg.2 hlt)]; linarith [hτ.1]⟩,
       by rw [abs_of_nonpos (sub_nonpos.2 hτ.2), abs_of_neg (sub_neg.2 hlt)]; linarith [hτ.1]⟩
    have h2 := hbd_bulk r ⟨hrI.1, le_min le_rfl hlt.le⟩
    have h3 : ‖∫ τ in r..t, schrodinger L s τ (g' (t - τ))‖ < ε / 3 := by
      have hle : ‖∫ τ in r..t, schrodinger L s τ (g' (t - τ))‖ ≤ max M 0 * |t - r| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ by
          rw [Set.uIoc_of_le hlt.le] at hτ; rw [norm_schrodinger]
          exact (hM (t - τ) ⟨sub_nonneg.2 hτ.2, by linarith [hτ.1, hrI.1, ht.2]⟩).trans
            (le_max_left _ _)
      calc ‖∫ τ in r..t, schrodinger L s τ (g' (t - τ))‖
          ≤ (max M 0 + 1) * |r - t| := (abs_sub_comm t r ▸ hle).trans (by gcongr; linarith)
        _ < (max M 0 + 1) * δ₄ := by gcongr
        _ = ε / 3 := by dsimp only [δ₄]; field_simp [(by positivity : (0 : ℝ) < max M 0 + 1).ne']
    calc ‖((|r - t|⁻¹ • ∫ τ in r..t, schrodinger L s τ (g (t - τ))) - schrodinger L s t (g 0)) +
          (∫ τ in (0 : ℝ)..r,
            schrodinger L s τ ((r - t)⁻¹ • (g (r - τ) - g (t - τ)) - g' (t - τ))) -
          ∫ τ in r..t, schrodinger L s τ (g' (t - τ))‖
        ≤ ‖((|r - t|⁻¹ • ∫ τ in r..t, schrodinger L s τ (g (t - τ))) - schrodinger L s t (g 0)) +
            ∫ τ in (0 : ℝ)..r,
              schrodinger L s τ ((r - t)⁻¹ • (g (r - τ) - g (t - τ)) - g' (t - τ))‖ +
          ‖∫ τ in r..t, schrodinger L s τ (g' (t - τ))‖ := norm_sub_le _ _
      _ ≤ ‖(|r - t|⁻¹ • ∫ τ in r..t, schrodinger L s τ (g (t - τ))) - schrodinger L s t (g 0)‖ +
          ‖∫ τ in (0 : ℝ)..r,
            schrodinger L s τ ((r - t)⁻¹ • (g (r - τ) - g (t - τ)) - g' (t - τ))‖ +
          ‖∫ τ in r..t, schrodinger L s τ (g' (t - τ))‖ := add_le_add (norm_add_le _ _) le_rfl
      _ < ε := by linarith
  · have hsplit_g := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_schrodinger_sub hg hrI ⟨le_rfl, hrI.1⟩ ⟨ht.1, hgt.le⟩)
      (intervalIntegrable_schrodinger_sub hg hrI ⟨ht.1, hgt.le⟩ ⟨hrI.1, le_rfl⟩)
    have hdiff_eq : (r - t)⁻¹ • ((∫ τ in (0 : ℝ)..r, schrodinger L s τ (g (r - τ))) -
        ∫ τ in (0 : ℝ)..t, schrodinger L s τ (g (t - τ))) -
        (schrodinger L s t (g 0) + ∫ τ in (0 : ℝ)..t, schrodinger L s τ (g' (t - τ))) =
        ((|r - t|⁻¹ • ∫ τ in t..r, schrodinger L s τ (g (r - τ))) - schrodinger L s t (g 0)) +
        ∫ τ in (0 : ℝ)..t, schrodinger L s τ
          ((r - t)⁻¹ • (g (r - τ) - g (t - τ)) - g' (t - τ)) := by
      rw [← hsplit_g, ← hsub_bulk t ⟨ht.1, le_min hgt.le le_rfl⟩, add_sub_right_comm, smul_add,
        abs_of_pos (sub_pos.2 hgt)]; abel
    rw [hdiff_eq]
    have h1 := hbd_end t r r hgt.le (by rw [abs_of_pos (sub_pos.2 hgt)]) fun τ hτ ↦
      ⟨⟨sub_nonneg.2 hτ.2, by rw [abs_of_pos (sub_pos.2 hgt)]; linarith [hτ.1]⟩,
       by rw [abs_of_nonneg (sub_nonneg.2 hτ.1), abs_of_pos (sub_pos.2 hgt)]; linarith [hτ.2]⟩
    have h2 := hbd_bulk t ⟨ht.1, le_min hgt.le le_rfl⟩
    exact (norm_add_le _ _).trans_lt (by linarith)

/-- Fourier-mode elliptic identity for the Duhamel integral of a `C¹` forcing curve `g`:
`freqSq L k * (duhamel L s g t).coeff k` equals
`(I • (e^{itΔ} g(0) + duhamel L s g' t - g(t))).coeff k`.
Combined with `ofNegLaplacian`, this upgrades `duhamel L s g t` to
`PeriodicBoxSobolev L (s + 2)`. -/
theorem freqSq_mul_duhamel_coeff {T : ℝ} (hT : 0 ≤ T) {g g' : ℝ → PeriodicBoxSobolev L s}
    (hg' : ContinuousOn g' (Set.Icc 0 T))
    (hderiv : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt g (g' t) (Set.Icc 0 T) t)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (k : Fin d → ℤ) :
    (freqSq L k : ℂ) * (duhamel L s g t).coeff k =
      (Complex.I • (schrodinger L s t (g 0) + duhamel L s g' t - g t)).coeff k := by
  rcases eq_or_lt_of_le hT with rfl | hTpos
  · have ht0 : t = 0 := le_antisymm ht.2 ht.1; subst ht0; simp
  · have hg : ContinuousOn g (Set.Icc 0 T) := fun τ hτ ↦ (hderiv τ hτ).continuousWithinAt
    have hd1 := hasDerivWithinAt_coeff (hasDerivWithinAt_duhamel hT hg' hderiv ht) k
    have hd2 := ((duhamel_iff_modal_ode hT hg (u := duhamel L s g) (u₀ := 0)).1
      (fun τ _ ↦ by simp) k).2 t ht
    have heq : ((schrodinger L s t (g 0) + duhamel L s g' t).coeff k) =
        (-Complex.I * (freqSq L k : ℂ)) * (duhamel L s g t).coeff k + (g t).coeff k := by
      rw [← hd1.derivWithin (uniqueDiffOn_Icc hTpos t ht),
        hd2.derivWithin (uniqueDiffOn_Icc hTpos t ht)]
    have hmul := congrArg (Complex.I * ·) heq
    simp only [smul_coeff, sub_coeff, add_coeff] at hmul ⊢
    calc (freqSq L k : ℂ) * (duhamel L s g t).coeff k
        = Complex.I * ((-Complex.I * (freqSq L k : ℂ)) * (duhamel L s g t).coeff k) := by
            rw [← mul_assoc, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
      _ = Complex.I * ((schrodinger L s t (g 0)).coeff k + (duhamel L s g' t).coeff k -
            (g t).coeff k) := by rw [mul_sub, hmul]; ring

end Duhamel

/-! ### 3. General Compactness Multiplier Convergence on `Lp ℂ 2 μ` -/

section CompactnessMultiplier

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

private lemma eLpNorm_mul_le_of_ae_le {f g : α → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hf_meas : AEStronglyMeasurable f μ) (hg_meas : AEStronglyMeasurable g μ)
    (hf : ∀ᵐ x ∂μ, ‖f x‖ ≤ M) :
    eLpNorm (fun x ↦ f x * g x) 2 μ ≤ ENNReal.ofReal M * eLpNorm g 2 μ := by
  have h1 : eLpNorm (fun x ↦ f x * g x) 2 μ ≤ eLpNorm ((M : ℂ) • g) 2 μ := by
    refine eLpNorm_mono_ae (hf_meas.mul hg_meas) ?_
    filter_upwards [hf] with x hx
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hM]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  exact h1.trans_eq (by
    rw [eLpNorm_const_smul, eNorm_eq_nnNorm, Complex.nnNorm_real, Real.nnNorm_of_nonneg hM,
      ENNReal.ofReal_eq_coe_nnreal hM])

private lemma eLpNorm_mul_le_of_right_le {f g : α → ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hf_meas : AEStronglyMeasurable f μ) (hg_meas : AEStronglyMeasurable g μ)
    (hg : ∀ᵐ x ∂μ, ‖g x‖ ≤ R) :
    eLpNorm (fun x ↦ f x * g x) 2 μ ≤ ENNReal.ofReal R * eLpNorm f 2 μ := by
  simpa only [mul_comm] using eLpNorm_mul_le_of_ae_le hR hg_meas hf_meas hg

/-- Pointwise `L²` convergence of uniformly bounded `L²`-vanishing multipliers: if each `a n` is
a.e. strongly measurable with `‖a n x‖ ≤ M` a.e. and `eLpNorm (a n) 2 μ → 0`, then
`eLpNorm (a n * g) 2 μ → 0` for every `g : Lp ℂ 2 μ`. -/
theorem tendsto_mul_lp_of_bdd_ae_norm_tendsto_zero {a : ℕ → α → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (ha_meas : ∀ n, AEStronglyMeasurable (a n) μ)
    (ha_bdd : ∀ n, ∀ᵐ x ∂μ, ‖a n x‖ ≤ M)
    (ha_tendsto : Tendsto (fun n ↦ eLpNorm (a n) 2 μ) atTop (𝓝 0))
    (g : Lp ℂ 2 μ) :
    Tendsto (fun n ↦ eLpNorm (fun x ↦ a n x * g x) 2 μ) atTop (𝓝 0) := by
  let g0 : α → ℂ := (Lp.aestronglyMeasurable g).mk g
  have hg0_sm : StronglyMeasurable g0 := (Lp.aestronglyMeasurable g).stronglyMeasurable_mk
  have hg0_ae : (g : α → ℂ) =ᵐ[μ] g0 := (Lp.aestronglyMeasurable g).ae_eq_mk
  let trunc (R : ℕ) (x : α) : ℂ := {y | ‖g0 y‖ ≤ (R : ℝ)}.indicator g0 x
  let tail (R : ℕ) (x : α) : ℂ := g0 x - trunc R x
  have hmeas_set (R : ℕ) : MeasurableSet {y | ‖g0 y‖ ≤ (R : ℝ)} :=
    measurableSet_le hg0_sm.norm.measurable measurable_const
  have htrunc_sm (R : ℕ) : StronglyMeasurable (trunc R) := hg0_sm.indicator (hmeas_set R)
  have htail_sm (R : ℕ) : StronglyMeasurable (tail R) := hg0_sm.sub (htrunc_sm R)
  have htail_norm (R : ℕ) (x : α) : ‖tail R x‖ ≤ ‖g0 x‖ := by
    by_cases hx : ‖g0 x‖ ≤ (R : ℝ)
    · simp [tail, trunc, Set.indicator_of_mem (show x ∈ {y | ‖g0 y‖ ≤ (R : ℝ)} from hx)]
    · simp [tail, trunc, Set.indicator_of_notMem (show x ∉ {y | ‖g0 y‖ ≤ (R : ℝ)} from hx)]
  have htail_lint : Tendsto (fun R : ℕ ↦ ∫⁻ x, ‖tail R x‖ₑ ^ (2 : ℝ) ∂μ) atTop (𝓝 0) := by
    have hdom_ne_top : ∫⁻ x, ‖g0 x‖ₑ ^ (2 : ℝ) ∂μ ≠ ⊤ := by
      have hlt := Lp.eLpNorm_lt_top g
      rw [eLpNorm_congr_ae hg0_ae,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
          hg0_sm.aestronglyMeasurable] at hlt
      simp only [ENNReal.toReal_ofNat, one_div] at hlt
      intro htop; rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hlt; exact lt_irrefl ⊤ hlt
    have hlim := tendsto_lintegral_of_dominated_convergence (F := fun R x ↦ ‖tail R x‖ₑ ^ (2 : ℝ))
      (f := fun _ ↦ (0 : ℝ≥0∞)) (bound := fun x ↦ ‖g0 x‖ₑ ^ (2 : ℝ))
      (fun R ↦ (htail_sm R).eNorm.pow_const (2 : ℝ))
      (fun R ↦ Eventually.of_forall fun x ↦
        ENNReal.rpow_le_rpow
          (by rw [← ofReal_norm, ← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (htail_norm R x))
          (by norm_num))
      hdom_ne_top
      (Eventually.of_forall fun x ↦ by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop (Nat.ceil ‖g0 x‖)] with R hR
        have hx : ‖g0 x‖ ≤ (R : ℝ) := (Nat.le_ceil ‖g0 x‖).trans (Nat.cast_le.2 hR)
        simp [tail, trunc, Set.indicator_of_mem (show x ∈ {y | ‖g0 y‖ ≤ (R : ℝ)} from hx)])
    simpa only [lintegral_zero] using hlim
  have htail_eLp : Tendsto (fun R : ℕ ↦ eLpNorm (tail R) 2 μ) atTop (𝓝 0) := by
    have h := ((ENNReal.continuous_rpow_const (y := 1 / (2 : ℝ))).tendsto 0).comp htail_lint
    rw [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num)] at h
    refine h.congr fun R ↦ ?_
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      (htail_sm R).aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat]
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  have hε2 : (0 : ℝ≥0∞) < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨R, hR⟩ := ENNReal.tendsto_atTop_zero.1
    (by simpa only [mul_zero] using
      ENNReal.Tendsto.const_mul htail_eLp (Or.inr ENNReal.ofReal_ne_top) :
      Tendsto (fun R : ℕ ↦ ENNReal.ofReal M * eLpNorm (tail R) 2 μ) atTop (𝓝 0)) (ε / 2) hε2
  obtain ⟨N₀, hN₀⟩ := ENNReal.tendsto_atTop_zero.1
    (by simpa only [mul_zero] using
      ENNReal.Tendsto.const_mul ha_tendsto (Or.inr ENNReal.ofReal_ne_top) :
      Tendsto (fun n : ℕ ↦ ENNReal.ofReal (R : ℝ) * eLpNorm (a n) 2 μ) atTop (𝓝 0)) (ε / 2) hε2
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hsplit : (fun x ↦ a n x * g x) =ᵐ[μ]
      (fun x ↦ a n x * tail R x) + (fun x ↦ a n x * trunc R x) := by
    filter_upwards [hg0_ae] with x hx; simp only [Pi.add_apply, hx, tail]; ring
  rw [eLpNorm_congr_ae hsplit]
  have h1 : eLpNorm (fun x ↦ a n x * tail R x) 2 μ ≤ ε / 2 :=
    (eLpNorm_mul_le_of_ae_le hM (ha_meas n) (htail_sm R).aestronglyMeasurable (ha_bdd n)).trans
      (hR R le_rfl)
  have h2 : eLpNorm (fun x ↦ a n x * trunc R x) 2 μ ≤ ε / 2 := by
    refine (eLpNorm_mul_le_of_right_le (Nat.cast_nonneg R) (ha_meas n)
      (htrunc_sm R).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)).trans (hN₀ n hn)
    by_cases hx : ‖g0 x‖ ≤ (R : ℝ)
    · simpa [trunc, Set.indicator_of_mem (show x ∈ {y | ‖g0 y‖ ≤ (R : ℝ)} from hx)] using hx
    · simp [trunc, Set.indicator_of_notMem (show x ∉ {y | ‖g0 y‖ ≤ (R : ℝ)} from hx),
        Nat.cast_nonneg]
  exact (eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans
    ((add_le_add h1 h2).trans_eq (ENNReal.add_halves ε))

/-- **Compactness multiplier theorem (uniform ε-N form)**: if each `a n : α → ℂ` is a.e. strongly
measurable with `‖a n x‖ ≤ M` a.e. and `eLpNorm (a n) 2 μ → 0`, then `eLpNorm (a n * g) 2 μ → 0`
uniformly over every compact subset `K ⊆ Lp ℂ 2 μ`. -/
theorem tendsto_mul_lp_uniform_of_isCompact {a : ℕ → α → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (ha_meas : ∀ n, AEStronglyMeasurable (a n) μ)
    (ha_bdd : ∀ n, ∀ᵐ x ∂μ, ‖a n x‖ ≤ M)
    (ha_tendsto : Tendsto (fun n ↦ eLpNorm (a n) 2 μ) atTop (𝓝 0))
    {K : Set (Lp ℂ 2 μ)} (hK : IsCompact K) :
    ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ g ∈ K,
      (eLpNorm (fun x ↦ a n x * g x) 2 μ).toReal < ε := by
  classical
  intro ε hε
  let δ : ℝ := ε / (2 * (M + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨F, _, hcov⟩ := hK.elim_nhds_subcover (fun g ↦ Metric.ball g δ)
    (fun g _ ↦ Metric.ball_mem_nhds g hδ)
  have hex : ∀ g : Lp ℂ 2 μ, ∃ N : ℕ, ∀ n ≥ N,
      (eLpNorm (fun x ↦ a n x * g x) 2 μ).toReal < ε / 2 := fun g ↦ by
    have hlim := tendsto_mul_lp_of_bdd_ae_norm_tendsto_zero hM ha_meas ha_bdd ha_tendsto g
    have htoReal : Tendsto (fun n ↦ (eLpNorm (fun x ↦ a n x * g x) 2 μ).toReal) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.toReal_zero] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hlim
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 htoReal) (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    simpa [Real.dist_eq, abs_of_nonneg ENNReal.toReal_nonneg] using hN n hn
  choose Nfun hNfun using hex
  refine ⟨F.sup Nfun, fun n hn g hg ↦ ?_⟩
  obtain ⟨g₀, hg₀F, hg_ball⟩ := Set.mem_iUnion₂.1 (hcov hg)
  have hsplit : (fun x ↦ a n x * g x) =ᵐ[μ]
      (fun x ↦ a n x * ((g - g₀ : Lp ℂ 2 μ) x)) + (fun x ↦ a n x * g₀ x) := by
    filter_upwards [Lp.coeFn_sub g g₀] with x hx; simp only [Pi.add_apply, hx, Pi.sub_apply]; ring
  have htri : eLpNorm (fun x ↦ a n x * g x) 2 μ ≤
      eLpNorm (fun x ↦ a n x * ((g - g₀ : Lp ℂ 2 μ) x)) 2 μ +
        eLpNorm (fun x ↦ a n x * g₀ x) 2 μ := by
    rw [eLpNorm_congr_ae hsplit]; exact eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hmul1 := eLpNorm_mul_le_of_ae_le hM (ha_meas n) (Lp.aestronglyMeasurable (g - g₀)) (ha_bdd n)
  have hmul2 := eLpNorm_mul_le_of_ae_le hM (ha_meas n) (Lp.aestronglyMeasurable g₀) (ha_bdd n)
  have hne1 : eLpNorm (fun x ↦ a n x * ((g - g₀ : Lp ℂ 2 μ) x)) 2 μ ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top (g - g₀)))
      hmul1
  have hne2 : eLpNorm (fun x ↦ a n x * g₀ x) 2 μ ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top g₀)) hmul2
  have htoReal_le : (eLpNorm (fun x ↦ a n x * g x) 2 μ).toReal ≤
      (eLpNorm (fun x ↦ a n x * ((g - g₀ : Lp ℂ 2 μ) x)) 2 μ).toReal +
        (eLpNorm (fun x ↦ a n x * g₀ x) 2 μ).toReal := by
    rw [← ENNReal.toReal_add hne1 hne2]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hne1, hne2⟩) htri
  have h1 : (eLpNorm (fun x ↦ a n x * ((g - g₀ : Lp ℂ 2 μ) x)) 2 μ).toReal ≤ M * ‖g - g₀‖ :=
    (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _))
      hmul1).trans_eq (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM, Lp.norm_def])
  have hdist : ‖g - g₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hg_ball
  have h1' : M * ‖g - g₀‖ < ε / 2 :=
    calc M * ‖g - g₀‖ ≤ (M + 1) * ‖g - g₀‖ := by gcongr; linarith
      _ < (M + 1) * δ := by gcongr
      _ = ε / 2 := by dsimp only [δ]; field_simp [(by positivity : (0 : ℝ) < M + 1).ne']
  have h2 : (eLpNorm (fun x ↦ a n x * g₀ x) 2 μ).toReal < ε / 2 :=
    hNfun g₀ n ((Finset.le_sup (f := Nfun) hg₀F).trans hn)
  linarith

/-- **Compactness multiplier theorem (`iSup` form)**: for every compact `K ⊆ Lp ℂ 2 μ`,
`⨆ g : K, (eLpNorm (a n * g) 2 μ).toReal → 0` as `n → ∞`. -/
theorem tendsto_iSup_mul_lp_of_isCompact {a : ℕ → α → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (ha_meas : ∀ n, AEStronglyMeasurable (a n) μ)
    (ha_bdd : ∀ n, ∀ᵐ x ∂μ, ‖a n x‖ ≤ M)
    (ha_tendsto : Tendsto (fun n ↦ eLpNorm (a n) 2 μ) atTop (𝓝 0))
    {K : Set (Lp ℂ 2 μ)} (hK : IsCompact K) :
    Tendsto (fun n ↦ ⨆ g : K, (eLpNorm (fun x ↦ a n x * (g : Lp ℂ 2 μ) x) 2 μ).toReal)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := tendsto_mul_lp_uniform_of_isCompact hM ha_meas ha_bdd ha_tendsto hK
    (ε / 2) (half_pos hε)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hnn : 0 ≤ ⨆ g : K, (eLpNorm (fun x ↦ a n x * (g : Lp ℂ 2 μ) x) 2 μ).toReal :=
    Real.iSup_nonneg fun _ ↦ ENNReal.toReal_nonneg
  have hle : (⨆ g : K, (eLpNorm (fun x ↦ a n x * (g : Lp ℂ 2 μ) x) 2 μ).toReal) ≤ ε / 2 := by
    by_cases hne : K.Nonempty
    · have : Nonempty K := hne.to_subtype
      exact ciSup_le fun g ↦ (hN₀ n hn g.val g.property).le
    · rw [Set.not_nonempty_iff_eq_empty.1 hne]
      have : IsEmpty (∅ : Set (Lp ℂ 2 μ)) := Set.isEmpty_coe_sort.2 rfl
      rw [Real.iSup_of_isEmpty]; exact (half_pos hε).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  linarith

end CompactnessMultiplier

/-! ### 4. Volterra Grönwall Inequality and Bielicki-Norm Global Linear Volterra Theorem -/

section Volterra

/-- **Linear Volterra Grönwall inequality**: if `u : ℝ → ℝ` is continuous on `[0, T]` and
satisfies `u t ≤ A + M * ∫ τ in 0..t, u τ` on `[0, T]` with `0 ≤ M`, then
`u t ≤ A * Real.exp (M * t)` for all `t ∈ [0, T]`. -/
theorem norm_le_exp_of_volterra_ineq {T M A : ℝ} (hM : 0 ≤ M)
    {u : ℝ → ℝ} (hu : ContinuousOn u (Set.Icc 0 T))
    (hineq : ∀ t ∈ Set.Icc 0 T, u t ≤ A + M * ∫ τ in (0 : ℝ)..t, u τ)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    u t ≤ A * Real.exp (M * t) := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hu_uIcc : ContinuousOn u (Set.uIcc 0 T) := by rwa [Set.uIcc_of_le hT]
  let I : ℝ → ℝ := fun r ↦ ∫ τ in (0 : ℝ)..r, u τ
  let w : ℝ → ℝ := fun r ↦ Real.exp (-M * r) * (A + M * I r)
  have hI_cont : ContinuousOn I (Set.Icc 0 T) := by
    simpa only [Set.uIcc_of_le hT] using
      intervalIntegral.continuousOn_primitive_interval (hu_uIcc.integrableOn_compact isCompact_uIcc)
  have hw_cont : ContinuousOn w (Set.Icc 0 T) :=
    ((by fun_prop : Continuous fun r : ℝ ↦ Real.exp (-M * r)).continuousOn).mul
      (continuousOn_const.add (continuousOn_const.mul hI_cont))
  have hw_deriv : ∀ r ∈ interior (Set.Icc 0 T),
      HasDerivAt w (M * Real.exp (-M * r) * (u r - (A + M * I r))) r := fun r hr ↦ by
    rw [interior_Icc] at hr
    have hI_der : HasDerivAt I (u r) r :=
      intervalIntegral.integral_hasDerivAt_right
        ((hu.mono (by
          rw [Set.uIcc_of_le hr.1.le]; exact Set.Icc_subset_Icc_right hr.2.le)).intervalIntegrable)
        ((hu.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo r hr)
        (hu.continuousAt (Icc_mem_nhds hr.1 hr.2))
    have hexp_der : HasDerivAt (fun x : ℝ ↦ Real.exp (-M * x)) (-M * Real.exp (-M * r)) r := by
      have hlin : HasDerivAt (fun x : ℝ ↦ -M * x) (-M) r := by
        simpa using (hasDerivAt_id r).const_mul (-M)
      exact hlin.exp.congr_deriv (mul_comm _ _)
    exact (hexp_der.mul ((hasDerivAt_const r A).add (hI_der.const_mul M))).congr_deriv
      (by dsimp only [Pi.add_apply]; ring)
  have hw_anti : AntitoneOn w (Set.Icc 0 T) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hw_cont
      (fun r hr ↦ (hw_deriv r hr).differentiableAt.differentiableWithinAt)
      (fun r hr ↦ by
        rw [(hw_deriv r hr).deriv]; rw [interior_Icc] at hr
        exact mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg hM (Real.exp_pos _).le) (sub_nonpos.2 (hineq r ⟨hr.1.le, hr.2.le⟩)))
  have hw_le : w t ≤ A := by simpa [w, I] using hw_anti ⟨le_rfl, hT⟩ ht ht.1
  have h1 : A + M * I t ≤ A * Real.exp (M * t) := by
    have hexp : Real.exp (-M * t) * Real.exp (M * t) = 1 := by
      rw [← Real.exp_add, show -M * t + M * t = 0 by ring, Real.exp_zero]
    calc A + M * I t = w t * Real.exp (M * t) := by
            dsimp only [w]; rw [mul_right_comm, hexp, one_mul]
      _ ≤ A * Real.exp (M * t) := mul_le_mul_of_nonneg_right hw_le (Real.exp_pos _).le
  exact (hineq t ht).trans h1

section BanachVolterra

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

private lemma continuous_uncurry_of_stronglyContinuous_nonexpansive
    {S : ℝ → X →L[ℂ] X} (hS_cont : ∀ x, Continuous fun t ↦ S t x)
    (hS_norm : ∀ t x, ‖S t x‖ ≤ ‖x‖) :
    Continuous fun p : ℝ × X ↦ S p.1 p.2 := by
  rw [Metric.continuous_iff]
  intro ⟨t₀, x₀⟩ ε hε
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.1 (hS_cont x₀).continuousAt (ε / 2) (half_pos hε)
  refine ⟨min δ (ε / 2), lt_min hδ (half_pos hε), fun ⟨t, x⟩ h ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at h
  have h1 : dist (S t x) (S t x₀) < ε / 2 := by
    rw [dist_eq_norm, ← map_sub]
    exact (hS_norm t (x - x₀)).trans_lt
      (by rw [← dist_eq_norm]; exact h.2.trans_le (min_le_right _ _))
  exact (dist_triangle _ (S t x₀) _).trans_lt
    (by linarith [hcont (h.1.trans_le (min_le_left _ _))])

private lemma continuousOn_comp_of_stronglyContinuous_bdd {T M : ℝ}
    {B : ℝ → X →L[ℂ] X} (hB_cont : ∀ x, ContinuousOn (fun t ↦ B t x) (Set.Icc 0 T))
    (hB_norm : ∀ t ∈ Set.Icc 0 T, ∀ x, ‖B t x‖ ≤ M * ‖x‖)
    {w : ℝ → X} (hw : ContinuousOn w (Set.Icc 0 T)) :
    ContinuousOn (fun t ↦ B t (w t)) (Set.Icc 0 T) := by
  intro t₀ ht₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hM1 : 0 < max M 0 + 1 := by positivity
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousWithinAt_iff.1 (hB_cont (w t₀) t₀ ht₀) (ε / 2)
    (half_pos hε)
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuousWithinAt_iff.1 (hw t₀ ht₀)
    (ε / (2 * (max M 0 + 1))) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht hdist ↦ ?_⟩
  have ha : ‖B t (w t) - B t (w t₀)‖ < ε / 2 := by
    rw [← map_sub]
    have hw_lt : ‖w t - w t₀‖ < ε / (2 * (max M 0 + 1)) := by
      rw [← dist_eq_norm]; exact h2 ht (hdist.trans_le (min_le_right _ _))
    calc ‖B t (w t - w t₀)‖ ≤ M * ‖w t - w t₀‖ := hB_norm t ht _
      _ ≤ (max M 0 + 1) * ‖w t - w t₀‖ := by gcongr; exact (le_max_left M 0).trans (by linarith)
      _ < (max M 0 + 1) * (ε / (2 * (max M 0 + 1))) := by gcongr
      _ = ε / 2 := by field_simp [hM1.ne']
  have hb : ‖B t (w t₀) - B t₀ (w t₀)‖ < ε / 2 := by
    rw [← dist_eq_norm]; exact h1 ht (hdist.trans_le (min_le_left _ _))
  rw [dist_eq_norm]
  calc ‖B t (w t) - B t₀ (w t₀)‖
      = ‖(B t (w t) - B t (w t₀)) + (B t (w t₀) - B t₀ (w t₀))‖ := by abel_nf
    _ ≤ ‖B t (w t) - B t (w t₀)‖ + ‖B t (w t₀) - B t₀ (w t₀)‖ := norm_add_le _ _
    _ < ε := by linarith

private lemma continuousOn_volterraIntegral {T : ℝ} (hT : 0 ≤ T)
    {S : ℝ → X →L[ℂ] X} (hS_cont : ∀ x, Continuous fun t ↦ S t x)
    (hS_norm : ∀ t x, ‖S t x‖ ≤ ‖x‖)
    {h : ℝ → X} (hh : ContinuousOn h (Set.Icc 0 T)) :
    ContinuousOn (fun t ↦ ∫ τ in (0 : ℝ)..t, S (t - τ) (h τ)) (Set.Icc 0 T) := by
  have hS_joint := continuous_uncurry_of_stronglyContinuous_nonexpansive hS_cont hS_norm
  have hK : IsCompact (h '' Set.Icc 0 T) := isCompact_Icc.image_of_continuousOn hh
  have hunif := ((isCompact_Icc (a := (0 : ℝ)) (b := T)).prod hK).uniformContinuousOn_of_continuous
    hS_joint.continuousOn
  obtain ⟨H, hH⟩ := isCompact_Icc.exists_bound_of_continuousOn hh
  have hH1 : 0 < max H 0 + 1 := by positivity
  have hT1 : 0 < T + 1 := by linarith
  have hint : ∀ r ∈ Set.Icc 0 T, ∀ a b, a ∈ Set.Icc 0 r → b ∈ Set.Icc 0 r →
      IntervalIntegrable (fun τ ↦ S (r - τ) (h τ)) volume a b := fun r hr a b ha hb ↦
    (hS_joint.comp_continuousOn ((continuousOn_const.sub continuousOn_id).prodMk
      (hh.mono ((Set.uIcc_subset_Icc ha hb).trans
        (Set.Icc_subset_Icc_right hr.2))))).intervalIntegrable
  intro t₀ ht₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hS_unif⟩ := Metric.uniformContinuousOn_iff.1 hunif
    (ε / (2 * (T + 1))) (by positivity)
  let δ₂ : ℝ := ε / (2 * (max H 0 + 1))
  have hδ₂ : 0 < δ₂ := by positivity
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht hdist ↦ ?_⟩
  have hd1 : |t - t₀| < δ₁ := (Real.dist_eq t t₀ ▸ hdist).trans_le (min_le_left _ _)
  have hd2 : |t - t₀| < δ₂ := (Real.dist_eq t t₀ ▸ hdist).trans_le (min_le_right _ _)
  have hstep : ∀ a b, a ∈ Set.Icc 0 T → b ∈ Set.Icc 0 T → a ≤ b → b - a < δ₁ → b - a < δ₂ →
      ‖(∫ τ in (0 : ℝ)..b, S (b - τ) (h τ)) - ∫ τ in (0 : ℝ)..a, S (a - τ) (h τ)‖ < ε :=
    fun a b ha hb hab hba1 hba2 ↦ by
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hint b hb 0 a ⟨le_rfl, hb.1⟩ ⟨ha.1, hab⟩) (hint b hb a b ⟨ha.1, hab⟩ ⟨hb.1, le_rfl⟩)
      rw [← hsplit, add_sub_right_comm,
        ← intervalIntegral.integral_sub (hint b hb 0 a ⟨le_rfl, hb.1⟩ ⟨ha.1, hab⟩)
          (hint a ha 0 a ⟨le_rfl, ha.1⟩ ⟨ha.1, le_rfl⟩)]
      have h1 : ‖∫ τ in (0 : ℝ)..a, (S (b - τ) (h τ) - S (a - τ) (h τ))‖ ≤ ε / 2 := by
        have hle : ‖∫ τ in (0 : ℝ)..a, (S (b - τ) (h τ) - S (a - τ) (h τ))‖ ≤
            (ε / (2 * (T + 1))) * |a - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ by
            rw [Set.uIoc_of_le ha.1] at hτ
            have hτI : τ ∈ Set.Icc 0 T := ⟨hτ.1.le, hτ.2.trans ha.2⟩
            rw [← dist_eq_norm]
            refine (hS_unif (b - τ, h τ) ⟨⟨by linarith [hτ.2], by linarith [hτ.1, hb.2]⟩,
              Set.mem_image_of_mem h hτI⟩
              (a - τ, h τ) ⟨⟨by linarith [hτ.2], by linarith [hτ.1, ha.2]⟩,
              Set.mem_image_of_mem h hτI⟩ ?_).le
            rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq,
              show (b - τ) - (a - τ) = b - a by ring, abs_of_nonneg (sub_nonneg.2 hab)]
            exact hba1
        calc ‖∫ τ in (0 : ℝ)..a, _‖
            ≤ (ε / (2 * (T + 1))) * a := by rwa [sub_zero, abs_of_nonneg ha.1] at hle
          _ ≤ (ε / (2 * (T + 1))) * (T + 1) := by gcongr; linarith [ha.2]
          _ = ε / 2 := by field_simp [hT1.ne']
      have h2 : ‖∫ τ in a..b, S (b - τ) (h τ)‖ < ε / 2 := by
        have hle : ‖∫ τ in a..b, S (b - τ) (h τ)‖ ≤ max H 0 * |b - a| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ by
            rw [Set.uIoc_of_le hab] at hτ
            exact (hS_norm _ _).trans
              ((hH τ ⟨ha.1.trans hτ.1.le, hτ.2.trans hb.2⟩).trans (le_max_left _ _))
        calc ‖∫ τ in a..b, _‖
            ≤ max H 0 * (b - a) := by rwa [abs_of_nonneg (sub_nonneg.2 hab)] at hle
          _ ≤ (max H 0 + 1) * (b - a) := by gcongr; linarith
          _ < (max H 0 + 1) * δ₂ := by gcongr
          _ = ε / 2 := by dsimp only [δ₂]; field_simp [hH1.ne']
      exact (norm_add_le _ _).trans_lt (by linarith)
  rw [dist_eq_norm]
  rcases le_total t₀ t with hle | hle
  · exact hstep t₀ t ht₀ ht hle (by rwa [abs_of_nonneg (sub_nonneg.2 hle)] at hd1)
      (by rwa [abs_of_nonneg (sub_nonneg.2 hle)] at hd2)
  · rw [norm_sub_rev]
    exact hstep t t₀ ht ht₀ hle
      (by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hle)] at hd1; exact hd1)
      (by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hle)] at hd2; exact hd2)

private lemma norm_volterraIntegral_le {T M : ℝ}
    {S B : ℝ → X →L[ℂ] X} (hS_cont : ∀ x, Continuous fun t ↦ S t x)
    (hS_norm : ∀ t x, ‖S t x‖ ≤ ‖x‖)
    (hB_cont : ∀ x, ContinuousOn (fun t ↦ B t x) (Set.Icc 0 T))
    (hB_norm : ∀ t ∈ Set.Icc 0 T, ∀ x, ‖B t x‖ ≤ M * ‖x‖)
    {z : ℝ → X} (hz : ContinuousOn z (Set.Icc 0 T)) {r : ℝ} (hr : r ∈ Set.Icc 0 T) :
    ‖∫ τ in (0 : ℝ)..r, S (r - τ) (B τ (z τ))‖ ≤ M * ∫ τ in (0 : ℝ)..r, ‖z τ‖ := by
  have hS_joint := continuous_uncurry_of_stronglyContinuous_nonexpansive hS_cont hS_norm
  have hsub : Set.uIcc 0 r ⊆ Set.Icc 0 T := by
    rw [Set.uIcc_of_le hr.1]; exact Set.Icc_subset_Icc_right hr.2
  have hi : IntervalIntegrable (fun τ ↦ S (r - τ) (B τ (z τ))) volume 0 r :=
    (hS_joint.comp_continuousOn ((continuousOn_const.sub continuousOn_id).prodMk
      ((continuousOn_comp_of_stronglyContinuous_bdd hB_cont hB_norm hz).mono
        hsub))).intervalIntegrable
  calc ‖∫ τ in (0 : ℝ)..r, S (r - τ) (B τ (z τ))‖
      ≤ ∫ τ in (0 : ℝ)..r, ‖S (r - τ) (B τ (z τ))‖ :=
        intervalIntegral.norm_integral_le_integral_norm hr.1
    _ ≤ ∫ τ in (0 : ℝ)..r, M * ‖z τ‖ :=
        intervalIntegral.integral_mono_on hr.1 hi.norm
          ((hz.norm.mono hsub).const_mul M).intervalIntegrable
          fun τ hτ ↦ (hS_norm _ _).trans (hB_norm τ ⟨hτ.1, hτ.2.trans hr.2⟩ _)
    _ = M * ∫ τ in (0 : ℝ)..r, ‖z τ‖ := intervalIntegral.integral_const_mul M _

/-- **Bielicki-norm global linear Volterra theorem**: on any complex Banach space `X`, given
`0 ≤ T`, a strongly continuous non-expansive linear family `S : ℝ → X →L[ℂ] X`, a strongly
continuous uniformly bounded linear family `B : ℝ → X →L[ℂ] X` (`‖B t x‖ ≤ M * ‖x‖` on `[0, T]`),
and continuous forcing `f` on `[0, T]`, there exists a unique continuous solution `v` on `[0, T]`
of `v t = f t + ∫ τ in 0..t, S (t - τ) (B τ (v τ))`, satisfying the sharp exponential bound
`‖v t‖ ≤ C * Real.exp (M * t)` whenever `‖f τ‖ ≤ C` on `[0, t]`. -/
theorem exists_unique_volterra_stronglyContinuous [CompleteSpace X] {T M : ℝ} (hT : 0 ≤ T)
    (hM : 0 ≤ M) {S B : ℝ → X →L[ℂ] X}
    (hS_cont : ∀ x, Continuous fun t ↦ S t x)
    (hS_norm : ∀ t x, ‖S t x‖ ≤ ‖x‖)
    (hB_cont : ∀ x, ContinuousOn (fun t ↦ B t x) (Set.Icc 0 T))
    (hB_norm : ∀ t ∈ Set.Icc 0 T, ∀ x, ‖B t x‖ ≤ M * ‖x‖)
    {f : ℝ → X} (hf : ContinuousOn f (Set.Icc 0 T)) :
    ∃ v : ℝ → X,
      ContinuousOn v (Set.Icc 0 T) ∧
      (∀ t ∈ Set.Icc 0 T, v t = f t + ∫ τ in (0 : ℝ)..t, S (t - τ) (B τ (v τ))) ∧
      (∀ w : ℝ → X, ContinuousOn w (Set.Icc 0 T) →
        (∀ t ∈ Set.Icc 0 T, w t = f t + ∫ τ in (0 : ℝ)..t, S (t - τ) (B τ (w τ))) →
        ∀ t ∈ Set.Icc 0 T, w t = v t) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ C : ℝ, (∀ τ ∈ Set.Icc 0 t, ‖f τ‖ ≤ C) →
        ‖v t‖ ≤ C * Real.exp (M * t)) := by
  let lam : ℝ := 2 * M + 1
  have hlam : 0 < lam := by positivity
  let ext (w : C(Set.Icc 0 T, X)) (t : ℝ) : X := w (Set.projIcc 0 T hT t)
  have hext_cont (w : C(Set.Icc 0 T, X)) : Continuous (ext w) :=
    w.continuous.comp continuous_projIcc
  have hext_eq (w : C(Set.Icc 0 T, X)) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
      ext w t = w ⟨t, ht⟩ := by simp [ext, Set.projIcc_of_mem hT ht]
  let hfun (w : C(Set.Icc 0 T, X)) (τ : ℝ) : X := Real.exp (lam * τ) • B τ (ext w τ)
  have hhfun_cont (w : C(Set.Icc 0 T, X)) : ContinuousOn (hfun w) (Set.Icc 0 T) :=
    ((by fun_prop : Continuous fun τ : ℝ ↦ Real.exp (lam * τ)).continuousOn).smul
      (continuousOn_comp_of_stronglyContinuous_bdd hB_cont hB_norm (hext_cont w).continuousOn)
  let Ψ : C(Set.Icc 0 T, X) → C(Set.Icc 0 T, X) := fun w ↦
    { toFun := fun t ↦ Real.exp (-lam * t.val) •
        (f t.val + ∫ τ in (0 : ℝ)..t.val, S (t.val - τ) (hfun w τ))
      continuous_toFun := continuousOn_iff_continuous_domRestrict.1 <|
        ((by fun_prop : Continuous fun r : ℝ ↦ Real.exp (-lam * r)).continuousOn).smul
          (hf.add (continuousOn_volterraIntegral hT hS_cont hS_norm (hhfun_cont w))) }
  have hS_joint := continuous_uncurry_of_stronglyContinuous_nonexpansive hS_cont hS_norm
  have hcontr : ContractingWith (1 / 2 : ℝ≥0) Ψ := by
    refine ⟨by norm_num, lipschitzWith_iff_dist_le_mul.2 fun w₁ w₂ ↦ ?_⟩
    rw [ContinuousMap.dist_le (by positivity : (0 : ℝ) ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist w₁ w₂)]
    intro t
    have hi (w : C(Set.Icc 0 T, X)) :
        IntervalIntegrable (fun τ ↦ S (t.val - τ) (hfun w τ)) volume 0 t.val :=
      (hS_joint.comp_continuousOn ((continuousOn_const.sub continuousOn_id).prodMk
        ((hhfun_cont w).mono (by
          rw [Set.uIcc_of_le t.property.1]
          exact Set.Icc_subset_Icc_right t.property.2)))).intervalIntegrable
    rw [dist_eq_norm]
    have hdiff : Ψ w₁ t - Ψ w₂ t = Real.exp (-lam * t.val) •
        ∫ τ in (0 : ℝ)..t.val, S (t.val - τ) (Real.exp (lam * τ) • B τ (ext w₁ τ - ext w₂ τ)) := by
      change Real.exp (-lam * t.val) • (f t.val +
          ∫ τ in (0 : ℝ)..t.val, S (t.val - τ) (hfun w₁ τ)) -
          Real.exp (-lam * t.val) • (f t.val + ∫ τ in (0 : ℝ)..t.val, S (t.val - τ) (hfun w₂ τ)) = _
      rw [← smul_sub, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub (hi w₁) (hi w₂)]
      congr 1; refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      simp only [hfun, ← map_sub, ← smul_sub]
    rw [hdiff, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hbd : ‖∫ τ in (0 : ℝ)..t.val,
        S (t.val - τ) (Real.exp (lam * τ) • B τ (ext w₁ τ - ext w₂ τ))‖ ≤
        ∫ τ in (0 : ℝ)..t.val, M * dist w₁ w₂ * Real.exp (lam * τ) := by
      refine (intervalIntegral.norm_integral_le_integral_norm t.property.1).trans ?_
      refine intervalIntegral.integral_mono_on t.property.1 ?_
        ((by fun_prop : Continuous _).intervalIntegrable 0 t.val) fun τ hτ ↦ ?_
      · refine (IntervalIntegrable.norm ?_)
        convert (hi w₁).sub (hi w₂) using 1
        ext τ; simp only [hfun, ← map_sub, ← smul_sub]
      · have hτT : τ ∈ Set.Icc 0 T := ⟨hτ.1, hτ.2.trans t.property.2⟩
        have hdw : ‖ext w₁ τ - ext w₂ τ‖ ≤ dist w₁ w₂ := by
          rw [hext_eq w₁ hτT, hext_eq w₂ hτT, dist_eq_norm]
          exact ContinuousMap.norm_coe_le_norm (w₁ - w₂) ⟨τ, hτT⟩
        calc ‖S (t.val - τ) (Real.exp (lam * τ) • B τ (ext w₁ τ - ext w₂ τ))‖
            ≤ Real.exp (lam * τ) * ‖B τ (ext w₁ τ - ext w₂ τ)‖ :=
              (hS_norm _ _).trans_eq (by rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le])
          _ ≤ Real.exp (lam * τ) * (M * dist w₁ w₂) :=
              mul_le_mul_of_nonneg_left ((hB_norm τ hτT _).trans (by gcongr)) (Real.exp_pos _).le
          _ = M * dist w₁ w₂ * Real.exp (lam * τ) := by ring
    have hint_exp : ∫ τ in (0 : ℝ)..t.val, Real.exp (lam * τ) =
        (Real.exp (lam * t.val) - 1) / lam := by
      have hder (τ : ℝ) : HasDerivAt (fun x : ℝ ↦ Real.exp (lam * x) / lam)
          (Real.exp (lam * τ)) τ := by
        simpa [mul_div_cancel_right₀ _ hlam.ne'] using
          (((hasDerivAt_id τ).const_mul lam).congr_deriv (mul_one lam)).exp.div_const lam
      simpa [mul_zero, Real.exp_zero, sub_div] using
        intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := t.val)
          (fun τ _ ↦ hder τ) ((by fun_prop : Continuous _).intervalIntegrable 0 t.val)
    have hexp : Real.exp (-lam * t.val) * Real.exp (lam * t.val) = 1 := by
      rw [← Real.exp_add, show -lam * t.val + lam * t.val = 0 by ring, Real.exp_zero]
    calc Real.exp (-lam * t.val) *
          ‖∫ τ in (0 : ℝ)..t.val, S (t.val - τ) (Real.exp (lam * τ) • B τ (ext w₁ τ - ext w₂ τ))‖
        ≤ Real.exp (-lam * t.val) * (M * dist w₁ w₂ * ((Real.exp (lam * t.val) - 1) / lam)) := by
          rw [← hint_exp, ← intervalIntegral.integral_const_mul]
          exact mul_le_mul_of_nonneg_left hbd (Real.exp_pos _).le
      _ = (M / lam) * (1 - Real.exp (-lam * t.val)) * dist w₁ w₂ := by
          calc Real.exp (-lam * t.val) * (M * dist w₁ w₂ * ((Real.exp (lam * t.val) - 1) / lam))
              = (M / lam) * (Real.exp (-lam * t.val) * (Real.exp (lam * t.val) - 1)) *
                  dist w₁ w₂ := by ring
            _ = (M / lam) * (1 - Real.exp (-lam * t.val)) * dist w₁ w₂ := by
                rw [mul_sub, hexp, mul_one]
      _ ≤ (1 / 2 : ℝ) * 1 * dist w₁ w₂ := by
          have h1 : M / lam ≤ 1 / 2 := by
            rw [div_le_div_iff₀ hlam zero_lt_two]; dsimp only [lam]; linarith
          have h2 : 1 - Real.exp (-lam * t.val) ≤ 1 := by linarith [Real.exp_pos (-lam * t.val)]
          have h2nn : 0 ≤ 1 - Real.exp (-lam * t.val) := by
            have : Real.exp (-lam * t.val) ≤ Real.exp 0 :=
                Real.exp_le_exp.2 (by nlinarith [t.property.1])
            linarith [Real.exp_zero]
          gcongr
      _ = ((1 / 2 : ℝ≥0) : ℝ) * dist w₁ w₂ := by norm_num
  obtain ⟨w, hw_fix, _, _⟩ := hcontr.exists_fixedPoint (0 : C(Set.Icc 0 T, X)) (edist_ne_top _ _)
  let v : ℝ → X := fun t ↦ Real.exp (lam * t) • ext w t
  have hv_cont : ContinuousOn v (Set.Icc 0 T) :=
    ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (lam * t)).continuousOn).smul
      (hext_cont w).continuousOn
  have hv_eq : ∀ t ∈ Set.Icc 0 T, v t = f t + ∫ τ in (0 : ℝ)..t, S (t - τ) (B τ (v τ)) := by
    intro t ht
    have hpt := DFunLike.congr_fun hw_fix ⟨t, ht⟩
    change Real.exp (-lam * t) • (f t + ∫ τ in (0 : ℝ)..t, S (t - τ) (hfun w τ)) = w ⟨t, ht⟩ at hpt
    have hmul := congrArg (Real.exp (lam * t) • ·) hpt
    rw [smul_smul, ← Real.exp_add, show lam * t + -lam * t = 0 by ring, Real.exp_zero,
      one_smul] at hmul
    rw [show v t = Real.exp (lam * t) • w ⟨t, ht⟩ by simp [v, hext_eq w ht], ← hmul]
    congr 1; refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    simp only [hfun, v]; congr 1; rw [← Complex.coe_smul, ← Complex.coe_smul, map_smul]
  refine ⟨v, hv_cont, hv_eq, ?_, ?_⟩
  · intro u hu_cont hu_eq t ht
    have hineq : ∀ r ∈ Set.Icc 0 T, ‖(u - v) r‖ ≤ 0 + M * ∫ τ in (0 : ℝ)..r, ‖(u - v) τ‖ := by
      intro r hr
      have hi (z : ℝ → X) (hz : ContinuousOn z (Set.Icc 0 T)) :
          IntervalIntegrable (fun τ ↦ S (r - τ) (B τ (z τ))) volume 0 r :=
        (hS_joint.comp_continuousOn ((continuousOn_const.sub continuousOn_id).prodMk
          ((continuousOn_comp_of_stronglyContinuous_bdd hB_cont hB_norm hz).mono
            (by rw [Set.uIcc_of_le hr.1]; exact Set.Icc_subset_Icc_right hr.2)))).intervalIntegrable
      have heq_int : (∫ τ in (0 : ℝ)..r, (S (r - τ) (B τ (u τ)) - S (r - τ) (B τ (v τ)))) =
          ∫ τ in (0 : ℝ)..r, S (r - τ) (B τ ((u - v) τ)) :=
        intervalIntegral.integral_congr fun τ _ ↦ by
          dsimp only [Pi.sub_apply]; rw [← map_sub, ← map_sub]
      dsimp only [Pi.sub_apply]
      rw [hu_eq r hr, hv_eq r hr, add_sub_add_left_eq_sub, zero_add,
        ← intervalIntegral.integral_sub (hi u hu_cont) (hi v hv_cont), heq_int]
      exact norm_volterraIntegral_le hS_cont hS_norm hB_cont hB_norm (hu_cont.sub hv_cont) hr
    have h0 := norm_le_exp_of_volterra_ineq hM (hu_cont.sub hv_cont).norm hineq ht
    rw [zero_mul] at h0
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)
  · intro t ht C hC
    have hsub : Set.Icc 0 t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht.2
    refine norm_le_exp_of_volterra_ineq hM (hv_cont.norm.mono hsub) (fun r hr ↦ ?_) ⟨ht.1, le_rfl⟩
    rw [hv_eq r (hsub hr)]
    exact (norm_add_le _ _).trans (add_le_add (hC r hr)
      (norm_volterraIntegral_le hS_cont hS_norm hB_cont hB_norm hv_cont (hsub hr)))

end BanachVolterra

end Volterra

end PeriodicBox
