module

public import PaperLib.Analysis.Fourier.BandLimited
public import PaperLib.NumericalAnalysis.Approximation.Kernel

/-!
# Generalized Multiquadrics, Saddle-Point Interpolation, and Spectral Native Spaces

This module develops four components of radial basis function and scattered-data approximation
theory on top of `PaperLib.NumericalAnalysis.Approximation.Kernel` and
`PaperLib.Analysis.Fourier.BandLimited`:

1. **Generalized multiquadrics (`RadialBasis`)**: CPD order
   $m(\beta) = \max(\lceil\beta/2\rceil, 0)$, admissibility $\beta \notin 2\mathbb{N}$,
   unnormalized, $\Gamma$-normalized, and sign-normalized profiles and kernels on seminormed
   spaces, exact values at $\beta \in \{-1, 1\}$, and positivity
   $(-1)^{m(\beta)}\,\Gamma(-\beta / 2) > 0$.
2. **CPD saddle-point interpolants (`Matrix`)**: coefficient and interpolant extraction from
   `Matrix.existsUnique_cpdSaddlePoint`, nodal interpolation, polynomial reproduction,
   positive-scale CPD preservation, nonzero-scale system invariance, and two-step comparison.
3. **Weighted Fourier native spaces (`MeasureTheory`)**: membership and weighted spectral $L^2$
   norm via `Lp.bochnerPlancherelEquiv`, embeddings of $\sigma$-band-limited $L^2$ and real
   functions under $w(\xi) \ge c_0 > 0$ on $\{\|\xi\| \le \sigma\}$, and `Real.sinc` witnesses.
4. **1D scattered fill-distance bounds (`Metric`)**: bounds on $[a, b]$ from $\delta$-nets,
   arbitrary samples in uniform width-$\delta$ subintervals, midpoints, and uniform grids.

## Main declarations

* `RadialBasis.multiquadricCPDOrder`, `RadialBasis.IsAdmissibleMultiquadricExponent`,
  `RadialBasis.unnormalizedMultiquadric`, `RadialBasis.gammaNormalizedMultiquadric`,
  `RadialBasis.generalizedMultiquadric`, `RadialBasis.inverseMultiquadric`,
  `RadialBasis.multiquadricKernel`, `RadialBasis.unnormalizedMultiquadricKernel`,
  `RadialBasis.gammaNormalizedMultiquadricKernel`, `RadialBasis.gamma_neg_half_ne_zero`,
  `RadialBasis.gamma_neg_half_mul_neg_one_pow_pos`, `RadialBasis.inverseMultiquadric_eq_inv_sqrt`,
  `RadialBasis.unnormalizedMultiquadric_one`, `RadialBasis.generalizedMultiquadric_neg_one`,
  `RadialBasis.generalizedMultiquadric_one`.
* `Matrix.cpdSaddleCoeffs`, `Matrix.cpdSaddleInterpolant`, `Matrix.cpdSaddleCoeffs_spec`,
  `Matrix.cpdSaddleCoeffs_unique`, `Matrix.cpdSaddleInterpolant_apply_node`,
  `Matrix.cpdSaddleInterpolant_congr_data`, `Matrix.cpdSaddleInterpolant_eq_of_mem`,
  `Matrix.IsStrictlyCPD.smul_pos`, `Matrix.cpdSaddleInterpolant_smul_pos`,
  `Matrix.cpdSaddleSystem_smul_ne_zero`, `Matrix.abs_sub_cpdSaddleInterpolant_le_of_eq_on_nodes`.
* `MeasureTheory.Lp.MemWeightedFourierNative`, `MeasureTheory.Lp.weightedFourierNativeNormSq`,
  `MeasureTheory.Lp.weightedFourierNativeNorm`,
  `MeasureTheory.Lp.IsBandLimited.memWeightedFourierNative`,
  `MeasureTheory.Lp.IsBandLimited.weightedFourierNativeNormSq_le`,
  `MeasureTheory.Lp.IsBandLimited.weightedFourierNativeNorm_le`,
  `MeasureTheory.IsRealBandLimited.memWeightedFourierNative`,
  `MeasureTheory.IsRealBandLimited.weightedFourierNativeNorm_le`,
  `MeasureTheory.memWeightedFourierNative_sinc_const_one`,
  `MeasureTheory.not_memWeightedFourierNative_sinc_const_zero`.
* `Metric.fillDistance_Icc_le_of_forall_exists_mem`,
  `Metric.fillDistance_Icc_uniform_subintervals_le`,
  `Metric.fillDistance_Icc_midpoints_le_half`, `Metric.fillDistance_Icc_uniformGrid_le`.
-/

public section

/-! ### Generalized multiquadric radial basis functions -/

namespace RadialBasis

/-- The conditional positive definiteness order $m(\beta) = \max(\lceil \beta / 2 \rceil, 0)$
associated to a generalized multiquadric exponent $\beta \in \mathbb{R}$. -/
noncomputable def multiquadricCPDOrder (β : ℝ) : ℕ :=
  if β ≤ 0 then 0 else Nat.ceil (β / 2)

theorem multiquadricCPDOrder_def (β : ℝ) :
    multiquadricCPDOrder β = if β ≤ 0 then 0 else Nat.ceil (β / 2) := by rfl

@[simp, grind =]
theorem multiquadricCPDOrder_of_nonpos {β : ℝ} (hβ : β ≤ 0) :
    multiquadricCPDOrder β = 0 := by simp [multiquadricCPDOrder, hβ]

theorem multiquadricCPDOrder_of_pos {β : ℝ} (hβ : 0 < β) :
    multiquadricCPDOrder β = Nat.ceil (β / 2) := by simp [multiquadricCPDOrder, not_le.mpr hβ]

theorem multiquadricCPDOrder_neg_one : multiquadricCPDOrder (-1) = 0 :=
  multiquadricCPDOrder_of_nonpos (by norm_num)

@[simp, grind =]
theorem multiquadricCPDOrder_one : multiquadricCPDOrder 1 = 1 := by
  rw [multiquadricCPDOrder_of_pos zero_lt_one, Nat.ceil_eq_iff (by norm_num)]; norm_num

@[simp, grind =]
theorem multiquadricCPDOrder_three : multiquadricCPDOrder 3 = 2 := by
  rw [multiquadricCPDOrder_of_pos (by norm_num), Nat.ceil_eq_iff (by norm_num)]; norm_num

/-- A generalized multiquadric exponent $\beta \in \mathbb{R}$ is admissible if $\beta \notin
2\mathbb{N}$, avoiding the poles of $\Gamma(-\beta / 2)$. -/
def IsAdmissibleMultiquadricExponent (β : ℝ) : Prop :=
  ∀ k : ℕ, β ≠ 2 * (k : ℝ)

theorem isAdmissibleMultiquadricExponent_def (β : ℝ) :
    IsAdmissibleMultiquadricExponent β = (∀ k : ℕ, β ≠ 2 * (k : ℝ)) := by rfl

@[simp, grind =]
theorem isAdmissibleMultiquadricExponent_iff {β : ℝ} :
    IsAdmissibleMultiquadricExponent β ↔ ∀ k : ℕ, β ≠ 2 * (k : ℝ) := Iff.rfl

/-- Positive witness: $\beta = -1$ is admissible. -/
theorem isAdmissibleMultiquadricExponent_neg_one : IsAdmissibleMultiquadricExponent (-1) :=
  fun k h ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]

/-- Positive witness: $\beta = 1$ is admissible. -/
theorem isAdmissibleMultiquadricExponent_one : IsAdmissibleMultiquadricExponent 1 :=
  fun k h ↦ by
    have hk : (2 * k : ℕ) = 1 := by exact_mod_cast h.symm
    omega

/-- Positive witness: $\beta = 3$ is admissible. -/
theorem isAdmissibleMultiquadricExponent_three : IsAdmissibleMultiquadricExponent 3 :=
  fun k h ↦ by
    have hk : (2 * k : ℕ) = 3 := by exact_mod_cast h.symm
    omega

/-- Positive witness: $\beta = 1 / 2$ is admissible. -/
theorem isAdmissibleMultiquadricExponent_half : IsAdmissibleMultiquadricExponent (1 / 2) :=
  fun k h ↦ by
    have hk : (4 * k : ℕ) = 1 := by
      have h4 : (4 : ℝ) * (k : ℝ) = 1 := by linarith
      exact_mod_cast h4
    omega

/-- Negative witness: $\beta = 0$ is not admissible. -/
theorem not_isAdmissibleMultiquadricExponent_zero : ¬ IsAdmissibleMultiquadricExponent 0 :=
  fun h ↦ h 0 (by norm_num)

/-- Negative witness: $\beta = 2$ is not admissible. -/
theorem not_isAdmissibleMultiquadricExponent_two : ¬ IsAdmissibleMultiquadricExponent 2 :=
  fun h ↦ h 1 (by norm_num)

/-- For every admissible exponent $\beta \notin 2\mathbb{N}$, $\Gamma(-\beta / 2) \ne 0$. -/
theorem gamma_neg_half_ne_zero {β : ℝ} (hβ : IsAdmissibleMultiquadricExponent β) :
    Real.Gamma (-β / 2) ≠ 0 :=
  Real.Gamma_ne_zero fun k hk ↦ hβ k (by linarith)

private lemma gamma_neg_shift_pos (m : ℕ) {s : ℝ} (hs : 0 < s + (m : ℝ))
    (hneg : ∀ j : ℕ, j < m → s + (j : ℝ) < 0) :
    0 < (-1 : ℝ) ^ m * Real.Gamma s := by
  induction m generalizing s with
  | zero =>
    simp only [Nat.cast_zero, add_zero, pow_zero, one_mul] at hs ⊢
    exact Real.Gamma_pos_of_pos hs
  | succ m ih =>
    have hs0 : s < 0 := by simpa using hneg 0 (Nat.succ_pos m)
    have hih : 0 < (-1 : ℝ) ^ m * Real.Gamma (s + 1) := by
      refine ih (s := s + 1) (by push_cast at hs ⊢; linarith) fun j hj ↦ ?_
      have hlt := hneg (j + 1) (Nat.succ_lt_succ hj)
      push_cast at hlt ⊢; linarith
    rw [Real.Gamma_add_one hs0.ne] at hih
    have hrewrite :
        (-1 : ℝ) ^ m * (s * Real.Gamma s) = (-s) * ((-1 : ℝ) ^ (m + 1) * Real.Gamma s) := by
      rw [pow_succ]; ring
    rw [hrewrite] at hih
    exact pos_of_mul_pos_right hih (by linarith)

/-- For every admissible exponent $\beta \notin 2\mathbb{N}$, the sign-normalized Gamma factor
$(-1)^{m(\beta)} \Gamma(-\beta / 2)$ is strictly positive. -/
theorem gamma_neg_half_mul_neg_one_pow_pos {β : ℝ} (hβ : IsAdmissibleMultiquadricExponent β) :
    0 < Real.Gamma (-β / 2) * (-1 : ℝ) ^ multiquadricCPDOrder β := by
  rw [mul_comm]
  rcases le_or_gt β 0 with hle | hpos
  · have hlt : β < 0 := lt_of_le_of_ne hle (by simpa using hβ 0)
    rw [multiquadricCPDOrder_of_nonpos hle, pow_zero, one_mul]
    exact Real.Gamma_pos_of_pos (by linarith)
  · rw [multiquadricCPDOrder_of_pos hpos]
    set m : ℕ := Nat.ceil (β / 2)
    have hm_pos : 0 < m := Nat.ceil_pos.mpr (by linarith)
    have hgt : 0 < -β / 2 + (m : ℝ) := by
      have hne : β / 2 ≠ (m : ℝ) := fun heq ↦ hβ m (by linarith)
      linarith [lt_of_le_of_ne (Nat.le_ceil (β / 2)) hne]
    refine gamma_neg_shift_pos m hgt fun j hj ↦ ?_
    have hlt_ceil : ((m - 1 : ℕ) : ℝ) < β / 2 := lt_of_not_ge fun hle' ↦ by
      have := Nat.ceil_le.mpr hle'; omega
    have hj_cast : (j : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_pred_of_lt hj
    linarith

/-- The unnormalized generalized multiquadric radial profile
$\phi_{\beta, c}^{\mathrm{raw}}(r) = (c^2 + r^2)^{\beta / 2}$. -/
noncomputable def unnormalizedMultiquadric (β c r : ℝ) : ℝ :=
  (c ^ 2 + r ^ 2) ^ (β / 2)

theorem unnormalizedMultiquadric_def (β c r : ℝ) :
    unnormalizedMultiquadric β c r = (c ^ 2 + r ^ 2) ^ (β / 2) := by rfl

@[simp, grind =]
theorem unnormalizedMultiquadric_neg_right (β c r : ℝ) :
    unnormalizedMultiquadric β c (-r) = unnormalizedMultiquadric β c r := by
  simp [unnormalizedMultiquadric]

@[simp, grind =]
theorem unnormalizedMultiquadric_neg_left (β c r : ℝ) :
    unnormalizedMultiquadric β (-c) r = unnormalizedMultiquadric β c r := by
  simp [unnormalizedMultiquadric]

/-- Strict positivity of `unnormalizedMultiquadric` whenever $c^2 + r^2 > 0$. -/
theorem unnormalizedMultiquadric_pos_of_pos (β : ℝ) {c r : ℝ} (h : 0 < c ^ 2 + r ^ 2) :
    0 < unnormalizedMultiquadric β c r := Real.rpow_pos_of_pos h (β / 2)

/-- Strict positivity of `unnormalizedMultiquadric` for any nonzero shape parameter $c \ne 0$. -/
theorem unnormalizedMultiquadric_pos (β : ℝ) {c : ℝ} (hc : c ≠ 0) (r : ℝ) :
    0 < unnormalizedMultiquadric β c r := unnormalizedMultiquadric_pos_of_pos β (by positivity)

/-- Specialization of `unnormalizedMultiquadric` at $\beta = 1$:
$(c^2 + r^2)^{1/2} = \sqrt{c^2 + r^2}$. -/
@[simp, grind =]
theorem unnormalizedMultiquadric_one (c r : ℝ) :
    unnormalizedMultiquadric 1 c r = Real.sqrt (c ^ 2 + r ^ 2) := by
  rw [unnormalizedMultiquadric, Real.sqrt_eq_rpow]

/-- The $\Gamma$-normalized generalized multiquadric radial profile
$\phi_{\beta, c}^{\Gamma}(r) = \Gamma(-\beta / 2)\,(c^2 + r^2)^{\beta / 2}$. -/
noncomputable def gammaNormalizedMultiquadric (β c r : ℝ) : ℝ :=
  Real.Gamma (-β / 2) * (c ^ 2 + r ^ 2) ^ (β / 2)

theorem gammaNormalizedMultiquadric_def (β c r : ℝ) :
    gammaNormalizedMultiquadric β c r = Real.Gamma (-β / 2) * (c ^ 2 + r ^ 2) ^ (β / 2) := by rfl

@[simp, grind =]
theorem gammaNormalizedMultiquadric_neg_right (β c r : ℝ) :
    gammaNormalizedMultiquadric β c (-r) = gammaNormalizedMultiquadric β c r := by
  simp [gammaNormalizedMultiquadric]

@[simp, grind =]
theorem gammaNormalizedMultiquadric_neg_left (β c r : ℝ) :
    gammaNormalizedMultiquadric β (-c) r = gammaNormalizedMultiquadric β c r := by
  simp [gammaNormalizedMultiquadric]

/-- The sign- and $\Gamma$-normalized generalized multiquadric radial profile
$\phi_{\beta, c}(r) = \Gamma(-\beta / 2)\,(-1)^{m(\beta)}\,(c^2 + r^2)^{\beta / 2}$. -/
noncomputable def generalizedMultiquadric (β c r : ℝ) : ℝ :=
  Real.Gamma (-β / 2) * (-1 : ℝ) ^ multiquadricCPDOrder β * (c ^ 2 + r ^ 2) ^ (β / 2)

theorem generalizedMultiquadric_def (β c r : ℝ) :
    generalizedMultiquadric β c r =
      Real.Gamma (-β / 2) * (-1 : ℝ) ^ multiquadricCPDOrder β * (c ^ 2 + r ^ 2) ^ (β / 2) := by
  rfl

@[simp, grind =]
theorem generalizedMultiquadric_neg_right (β c r : ℝ) :
    generalizedMultiquadric β c (-r) = generalizedMultiquadric β c r := by
  simp [generalizedMultiquadric]

@[simp, grind =]
theorem generalizedMultiquadric_neg_left (β c r : ℝ) :
    generalizedMultiquadric β (-c) r = generalizedMultiquadric β c r := by
  simp [generalizedMultiquadric]

/-- Strict positivity of `generalizedMultiquadric` for every admissible exponent $\beta$ and
nonzero shape parameter $c \ne 0$. -/
theorem generalizedMultiquadric_pos {β c : ℝ} (hβ : IsAdmissibleMultiquadricExponent β)
    (hc : c ≠ 0) (r : ℝ) : 0 < generalizedMultiquadric β c r :=
  mul_pos (gamma_neg_half_mul_neg_one_pow_pos hβ) (unnormalizedMultiquadric_pos β hc r)

/-- The inverse multiquadric radial profile $\phi_{-1, c}(r) = (c^2 + r^2)^{-1/2}$. -/
noncomputable def inverseMultiquadric (c r : ℝ) : ℝ := unnormalizedMultiquadric (-1) c r

theorem inverseMultiquadric_def (c r : ℝ) :
    inverseMultiquadric c r = unnormalizedMultiquadric (-1) c r := by rfl

@[simp, grind =]
theorem inverseMultiquadric_neg_right (c r : ℝ) :
    inverseMultiquadric c (-r) = inverseMultiquadric c r := by simp [inverseMultiquadric]

@[simp, grind =]
theorem inverseMultiquadric_neg_left (c r : ℝ) :
    inverseMultiquadric (-c) r = inverseMultiquadric c r := by simp [inverseMultiquadric]

/-- Closed-form identity: `inverseMultiquadric c r = (Real.sqrt (c ^ 2 + r ^ 2))⁻¹`. -/
theorem inverseMultiquadric_eq_inv_sqrt (c r : ℝ) :
    inverseMultiquadric c r = (Real.sqrt (c ^ 2 + r ^ 2))⁻¹ := by
  rw [inverseMultiquadric, unnormalizedMultiquadric, neg_div,
    Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]

/-- Closed-form specialization at $\beta = -1$: $\sqrt{\pi}\,(\sqrt{c^2 + r^2})^{-1}$. -/
theorem generalizedMultiquadric_neg_one (c r : ℝ) :
    generalizedMultiquadric (-1) c r = Real.sqrt Real.pi * (Real.sqrt (c ^ 2 + r ^ 2))⁻¹ := by
  have hhalf : (-(-1 : ℝ) / 2) = 1 / 2 := by norm_num
  rw [generalizedMultiquadric, multiquadricCPDOrder_neg_one, pow_zero, mul_one, hhalf,
    Real.Gamma_one_half_eq]
  simpa [inverseMultiquadric, unnormalizedMultiquadric] using
    congrArg (Real.sqrt Real.pi * ·) (inverseMultiquadric_eq_inv_sqrt c r)

/-- Closed-form specialization at $\beta = 1$: $2\sqrt{\pi}\sqrt{c^2 + r^2}$. -/
theorem generalizedMultiquadric_one (c r : ℝ) :
    generalizedMultiquadric 1 c r = 2 * Real.sqrt Real.pi * Real.sqrt (c ^ 2 + r ^ 2) := by
  have hGamma : Real.Gamma (-1 / 2 : ℝ) = -2 * Real.sqrt Real.pi := by
    have hrec := Real.Gamma_add_one (s := (-1 / 2 : ℝ)) (by norm_num)
    rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.Gamma_one_half_eq] at hrec; linarith
  rw [generalizedMultiquadric, multiquadricCPDOrder_one, pow_one, hGamma, ← Real.sqrt_eq_rpow]
  ring

section Kernel

variable {E : Type*} [SeminormedAddCommGroup E]

/-- The sign- and $\Gamma$-normalized generalized multiquadric kernel
$K_{\beta, c}(x, y) = \phi_{\beta, c}(\|x - y\|)$ on a seminormed additive commutative group. -/
noncomputable def multiquadricKernel (β c : ℝ) (x y : E) : ℝ :=
  generalizedMultiquadric β c ‖x - y‖

theorem multiquadricKernel_def (β c : ℝ) (x y : E) :
    multiquadricKernel β c x y = generalizedMultiquadric β c ‖x - y‖ := by rfl

theorem multiquadricKernel_symm (β c : ℝ) (x y : E) :
    multiquadricKernel β c x y = multiquadricKernel β c y x := by
  rw [multiquadricKernel, multiquadricKernel, norm_sub_rev]

@[simp, grind =]
theorem multiquadricKernel_neg_param (β c : ℝ) (x y : E) :
    multiquadricKernel β (-c) x y = multiquadricKernel β c x y := by simp [multiquadricKernel]

/-- The unnormalized generalized multiquadric kernel
$K_{\beta, c}^{\mathrm{raw}}(x, y) = (c^2 + \|x - y\|^2)^{\beta / 2}$. -/
noncomputable def unnormalizedMultiquadricKernel (β c : ℝ) (x y : E) : ℝ :=
  unnormalizedMultiquadric β c ‖x - y‖

theorem unnormalizedMultiquadricKernel_def (β c : ℝ) (x y : E) :
    unnormalizedMultiquadricKernel β c x y = unnormalizedMultiquadric β c ‖x - y‖ := by rfl

theorem unnormalizedMultiquadricKernel_symm (β c : ℝ) (x y : E) :
    unnormalizedMultiquadricKernel β c x y = unnormalizedMultiquadricKernel β c y x := by
  rw [unnormalizedMultiquadricKernel, unnormalizedMultiquadricKernel, norm_sub_rev]

@[simp, grind =]
theorem unnormalizedMultiquadricKernel_neg_param (β c : ℝ) (x y : E) :
    unnormalizedMultiquadricKernel β (-c) x y = unnormalizedMultiquadricKernel β c x y := by
  simp [unnormalizedMultiquadricKernel]

/-- The $\Gamma$-normalized generalized multiquadric kernel
$K_{\beta, c}^{\Gamma}(x, y) = \Gamma(-\beta / 2)\,(c^2 + \|x - y\|^2)^{\beta / 2}$. -/
noncomputable def gammaNormalizedMultiquadricKernel (β c : ℝ) (x y : E) : ℝ :=
  gammaNormalizedMultiquadric β c ‖x - y‖

theorem gammaNormalizedMultiquadricKernel_def (β c : ℝ) (x y : E) :
    gammaNormalizedMultiquadricKernel β c x y =
      gammaNormalizedMultiquadric β c ‖x - y‖ := by rfl

theorem gammaNormalizedMultiquadricKernel_symm (β c : ℝ) (x y : E) :
    gammaNormalizedMultiquadricKernel β c x y = gammaNormalizedMultiquadricKernel β c y x := by
  rw [gammaNormalizedMultiquadricKernel, gammaNormalizedMultiquadricKernel, norm_sub_rev]

@[simp, grind =]
theorem gammaNormalizedMultiquadricKernel_neg_param (β c : ℝ) (x y : E) :
    gammaNormalizedMultiquadricKernel β (-c) x y = gammaNormalizedMultiquadricKernel β c x y := by
  simp [gammaNormalizedMultiquadricKernel]

theorem multiquadricKernel_eq_mul_unnormalized (β c : ℝ) (x y : E) :
    multiquadricKernel β c x y =
      (Real.Gamma (-β / 2) * (-1 : ℝ) ^ multiquadricCPDOrder β) *
        unnormalizedMultiquadricKernel β c x y := by rfl

theorem gammaNormalizedMultiquadricKernel_eq_mul_unnormalized (β c : ℝ) (x y : E) :
    gammaNormalizedMultiquadricKernel β c x y =
      Real.Gamma (-β / 2) * unnormalizedMultiquadricKernel β c x y := by rfl

end Kernel

end RadialBasis

/-! ### CPD saddle-point interpolant and scale invariance -/

namespace Matrix

section CPDSaddleInterpolant

variable {Ω : Type*} {P : Submodule ℝ (Ω → ℝ)} {Φ : Ω → Ω → ℝ} {Q N : ℕ}

/-- The unique coefficient pair $(c, d) \in \mathbb{R}^N \times \mathbb{R}^Q$ solving the
conditionally positive definite saddle-point interpolation system
`Matrix.existsUnique_cpdSaddlePoint`. -/
noncomputable def cpdSaddleCoeffs (hΦ : IsStrictlyCPD P Φ) (b : Module.Basis (Fin Q) ℝ P)
    {x : Fin N → Ω} (hx : Function.Injective x)
    (huni : ∀ p ∈ P, (∀ k, p (x k) = 0) → p = 0) (y : Fin N → ℝ) :
    (Fin N → ℝ) × (Fin Q → ℝ) :=
  (existsUnique_cpdSaddlePoint hΦ b hx huni y).choose

/-- Specification of `Matrix.cpdSaddleCoeffs`: it solves both the nodal interpolation equations
and the $\mathcal{P}$-moment annihilation constraints. -/
theorem cpdSaddleCoeffs_spec (hΦ : IsStrictlyCPD P Φ) (b : Module.Basis (Fin Q) ℝ P)
    {x : Fin N → Ω} (hx : Function.Injective x)
    (huni : ∀ p ∈ P, (∀ k, p (x k) = 0) → p = 0) (y : Fin N → ℝ) :
    (∀ k, ∑ j, (cpdSaddleCoeffs hΦ b hx huni y).1 j * Φ (x k) (x j) +
        ∑ l, (cpdSaddleCoeffs hΦ b hx huni y).2 l * (b l : Ω → ℝ) (x k) = y k) ∧
      (∀ l, ∑ j, (cpdSaddleCoeffs hΦ b hx huni y).1 j * (b l : Ω → ℝ) (x j) = 0) :=
  (existsUnique_cpdSaddlePoint hΦ b hx huni y).choose_spec.1

/-- Uniqueness of `Matrix.cpdSaddleCoeffs`: any solution `(c, d)` of the saddle-point system
coincides with `cpdSaddleCoeffs`. -/
theorem cpdSaddleCoeffs_unique (hΦ : IsStrictlyCPD P Φ) (b : Module.Basis (Fin Q) ℝ P)
    {x : Fin N → Ω} (hx : Function.Injective x)
    (huni : ∀ p ∈ P, (∀ k, p (x k) = 0) → p = 0) (y : Fin N → ℝ)
    {cd : (Fin N → ℝ) × (Fin Q → ℝ)}
    (hcd : (∀ k, ∑ j, cd.1 j * Φ (x k) (x j) + ∑ l, cd.2 l * (b l : Ω → ℝ) (x k) = y k) ∧
      (∀ l, ∑ j, cd.1 j * (b l : Ω → ℝ) (x j) = 0)) :
    cd = cpdSaddleCoeffs hΦ b hx huni y :=
  (existsUnique_cpdSaddlePoint hΦ b hx huni y).choose_spec.2 cd hcd

/-- The conditionally positive definite saddle-point interpolant
$s(z) = \sum_{j} c_j \Phi(z, x_j) + \sum_{l} d_l b_l(z)$ determined by `Matrix.cpdSaddleCoeffs`. -/
noncomputable def cpdSaddleInterpolant (hΦ : IsStrictlyCPD P Φ) (b : Module.Basis (Fin Q) ℝ P)
    {x : Fin N → Ω} (hx : Function.Injective x)
    (huni : ∀ p ∈ P, (∀ k, p (x k) = 0) → p = 0) (y : Fin N → ℝ) (z : Ω) : ℝ :=
  ∑ j, (cpdSaddleCoeffs hΦ b hx huni y).1 j * Φ z (x j) +
    ∑ l, (cpdSaddleCoeffs hΦ b hx huni y).2 l * (b l : Ω → ℝ) z

theorem cpdSaddleInterpolant_def (hΦ : IsStrictlyCPD P Φ) (b : Module.Basis (Fin Q) ℝ P)
    {x : Fin N → Ω} (hx : Function.Injective x)
    (huni : ∀ p ∈ P, (∀ k, p (x k) = 0) → p = 0) (y : Fin N → ℝ) (z : Ω) :
    cpdSaddleInterpolant hΦ b hx huni y z =
      ∑ j, (cpdSaddleCoeffs hΦ b hx huni y).1 j * Φ z (x j) +
        ∑ l, (cpdSaddleCoeffs hΦ b hx huni y).2 l * (b l : Ω → ℝ) z := by rfl

/-- Nodal interpolation property: `cpdSaddleInterpolant` reproduces the prescribed data $y_k$ at
every node $x_k$. -/
@[simp]
theorem cpdSaddleInterpolant_apply_node (hΦ : IsStrictlyCPD P Φ) (b : Module.Basis (Fin Q) ℝ P)
    {x : Fin N → Ω} (hx : Function.Injective x)
    (huni : ∀ p ∈ P, (∀ k, p (x k) = 0) → p = 0) (y : Fin N → ℝ) (k : Fin N) :
    cpdSaddleInterpolant hΦ b hx huni y (x k) = y k :=
  (cpdSaddleCoeffs_spec hΦ b hx huni y).1 k

/-- Data congruence: identical nodal data vectors produce identical saddle-point interpolants. -/
theorem cpdSaddleInterpolant_congr_data (hΦ : IsStrictlyCPD P Φ) (b : Module.Basis (Fin Q) ℝ P)
    {x : Fin N → Ω} (hx : Function.Injective x)
    (huni : ∀ p ∈ P, (∀ k, p (x k) = 0) → p = 0) {y₁ y₂ : Fin N → ℝ} (hy : y₁ = y₂) (z : Ω) :
    cpdSaddleInterpolant hΦ b hx huni y₁ z = cpdSaddleInterpolant hΦ b hx huni y₂ z := by
  subst hy; rfl

/-- **Polynomial reproduction**: if $p \in \mathcal{P}$, then the saddle-point interpolant to its
nodal values $k \mapsto p(x_k)$ reproduces $p$ identically on $\Omega$. -/
theorem cpdSaddleInterpolant_eq_of_mem (hΦ : IsStrictlyCPD P Φ) (b : Module.Basis (Fin Q) ℝ P)
    {x : Fin N → Ω} (hx : Function.Injective x)
    (huni : ∀ p ∈ P, (∀ k, p (x k) = 0) → p = 0) {p : Ω → ℝ} (hp : p ∈ P) (z : Ω) :
    cpdSaddleInterpolant hΦ b hx huni (fun k ↦ p (x k)) z = p z := by
  let d : Fin Q → ℝ := fun l ↦ b.repr ⟨p, hp⟩ l
  have hp_repr : ∀ w : Ω, ∑ l, d l * (b l : Ω → ℝ) w = p w := fun w ↦ by
    have hfun : (∑ l, d l • (b l : Ω → ℝ)) = p := by
      simpa only [Submodule.subtype_apply, map_sum, map_smul] using
        congrArg (Submodule.subtype P) (b.sum_repr ⟨p, hp⟩)
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hfun w
  have hcd : ((0 : Fin N → ℝ), d) = cpdSaddleCoeffs hΦ b hx huni (fun k ↦ p (x k)) :=
    cpdSaddleCoeffs_unique hΦ b hx huni _ ⟨fun k ↦ by simp [hp_repr (x k)], fun _ ↦ by simp⟩
  rw [cpdSaddleInterpolant, ← hcd]
  simp [hp_repr z]

/-- Positive scalar multiples preserve strict conditional positive definiteness. -/
theorem IsStrictlyCPD.smul_pos (hΦ : IsStrictlyCPD P Φ) {α : ℝ} (hα : 0 < α) :
    IsStrictlyCPD P (fun u v ↦ α * Φ u v) := by
  rw [isStrictlyCPD_iff] at hΦ ⊢
  refine ⟨fun u v ↦ by rw [hΦ.1 u v], fun M x hx c hc hann ↦ ?_⟩
  have hfactor :
      ∑ j, ∑ k, c j * c k * (α * Φ (x j) (x k)) =
        α * ∑ j, ∑ k, c j * c k * Φ (x j) (x k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hfactor]
  exact mul_pos hα (hΦ.2 M x hx c hc hann)

/-- **Nonzero-scale invariance of the saddle-point system**: for any $\alpha \ne 0$ (including
negative scaling factors such as $\Gamma(-\beta / 2) < 0$), if $(c, d)$ solves the $\Phi$
saddle-point system, then $(\alpha^{-1} c, d)$ solves the $(\alpha \Phi)$ saddle-point system and
defines the exact same interpolant at every point $z \in \Omega$. -/
theorem cpdSaddleSystem_smul_ne_zero {α : ℝ} (hα : α ≠ 0) (b : Module.Basis (Fin Q) ℝ P)
    {x : Fin N → Ω} {y : Fin N → ℝ} {c : Fin N → ℝ} {d : Fin Q → ℝ}
    (h1 : ∀ k, ∑ j, c j * Φ (x k) (x j) + ∑ l, d l * (b l : Ω → ℝ) (x k) = y k)
    (h2 : ∀ l, ∑ j, c j * (b l : Ω → ℝ) (x j) = 0) :
    (∀ k, ∑ j, (α⁻¹ • c) j * (α * Φ (x k) (x j)) + ∑ l, d l * (b l : Ω → ℝ) (x k) = y k) ∧
      (∀ l, ∑ j, (α⁻¹ • c) j * (b l : Ω → ℝ) (x j) = 0) ∧
      ∀ z : Ω,
        ∑ j, (α⁻¹ • c) j * (α * Φ z (x j)) + ∑ l, d l * (b l : Ω → ℝ) z =
          ∑ j, c j * Φ z (x j) + ∑ l, d l * (b l : Ω → ℝ) z := by
  have hpoint : ∀ z : Ω,
      ∑ j, (α⁻¹ • c) j * (α * Φ z (x j)) = ∑ j, c j * Φ z (x j) := fun z ↦
    Finset.sum_congr rfl fun j _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hα]
  refine ⟨fun k ↦ by rw [hpoint (x k)]; exact h1 k, fun l ↦ ?_, fun z ↦ by rw [hpoint z]⟩
  have hterm :
      ∑ j, (α⁻¹ • c) j * (b l : Ω → ℝ) (x j) = α⁻¹ * ∑ j, c j * (b l : Ω → ℝ) (x j) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_assoc]
  rw [hterm, h2 l, mul_zero]

/-- **Scale invariance under positive kernel scaling**: multiplying a strictly CPD kernel $\Phi$
by any $\alpha > 0$ leaves the saddle-point interpolant pointwise unchanged on $\Omega$. -/
theorem cpdSaddleInterpolant_smul_pos (hΦ : IsStrictlyCPD P Φ) {α : ℝ} (hα : 0 < α)
    (b : Module.Basis (Fin Q) ℝ P) {x : Fin N → Ω} (hx : Function.Injective x)
    (huni : ∀ p ∈ P, (∀ k, p (x k) = 0) → p = 0) (y : Fin N → ℝ) (z : Ω) :
    cpdSaddleInterpolant (hΦ.smul_pos hα) b hx huni y z =
      cpdSaddleInterpolant hΦ b hx huni y z := by
  let cd := cpdSaddleCoeffs hΦ b hx huni y
  have hspec := cpdSaddleCoeffs_spec hΦ b hx huni y
  obtain ⟨h1', h2', hpt⟩ := cpdSaddleSystem_smul_ne_zero hα.ne' b hspec.1 hspec.2
  have hcd' : (α⁻¹ • cd.1, cd.2) = cpdSaddleCoeffs (hΦ.smul_pos hα) b hx huni y :=
    cpdSaddleCoeffs_unique (hΦ.smul_pos hα) b hx huni y ⟨h1', h2'⟩
  rw [cpdSaddleInterpolant, cpdSaddleInterpolant, ← hcd']
  exact hpt z

/-- **Two-step triangle inequality for data-matching auxiliary functions**: if $f$ and $g$ agree
at all interpolation nodes $x_k$, then their saddle-point interpolants coincide identically and
$|f(z) - s_f(z)| \le |f(z) - g(z)| + |g(z) - s_g(z)|$ for every $z \in \Omega$. -/
theorem abs_sub_cpdSaddleInterpolant_le_of_eq_on_nodes (hΦ : IsStrictlyCPD P Φ)
    (b : Module.Basis (Fin Q) ℝ P) {x : Fin N → Ω} (hx : Function.Injective x)
    (huni : ∀ p ∈ P, (∀ k, p (x k) = 0) → p = 0) {f g : Ω → ℝ}
    (hfg : ∀ k, f (x k) = g (x k)) (z : Ω) :
    cpdSaddleInterpolant hΦ b hx huni (f ∘ x) z =
        cpdSaddleInterpolant hΦ b hx huni (g ∘ x) z ∧
      |f z - cpdSaddleInterpolant hΦ b hx huni (f ∘ x) z| ≤
        |f z - g z| + |g z - cpdSaddleInterpolant hΦ b hx huni (g ∘ x) z| := by
  have heq : cpdSaddleInterpolant hΦ b hx huni (f ∘ x) z =
      cpdSaddleInterpolant hΦ b hx huni (g ∘ x) z :=
    cpdSaddleInterpolant_congr_data hΦ b hx huni (funext hfg) z
  exact ⟨heq, heq ▸ abs_sub_le (f z) (g z) (cpdSaddleInterpolant hΦ b hx huni (g ∘ x) z)⟩

end CPDSaddleInterpolant

end Matrix

/-! ### Weighted Fourier native-space seminorm and band-limited embedding -/

namespace MeasureTheory

section WeightedFourierNative

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace Lp

/-- An $L^2$ function $f \in L^2(E; \mathbb{C})$ belongs to the weighted Fourier native space
with spectral weight $w : E \to \mathbb{R}$ if $w(\xi) > 0$ almost everywhere on the support of
$\widehat{f}$ and $\xi \mapsto \|\widehat{f}(\xi)\|^2 / w(\xi)$ is Lebesgue integrable. -/
def MemWeightedFourierNative (w : E → ℝ) (f : Lp (α := E) ℂ 2 volume) : Prop :=
  (∀ᵐ ξ ∂volume, (bochnerPlancherelEquiv E ℂ f) ξ ≠ 0 → 0 < w ξ) ∧
    Integrable (fun ξ : E ↦ ‖(bochnerPlancherelEquiv E ℂ f) ξ‖ ^ 2 / w ξ) volume

theorem memWeightedFourierNative_def (w : E → ℝ) (f : Lp (α := E) ℂ 2 volume) :
    MemWeightedFourierNative w f =
      ((∀ᵐ ξ ∂volume, (bochnerPlancherelEquiv E ℂ f) ξ ≠ 0 → 0 < w ξ) ∧
        Integrable (fun ξ : E ↦ ‖(bochnerPlancherelEquiv E ℂ f) ξ‖ ^ 2 / w ξ) volume) := by
  rfl

@[simp, grind =]
theorem memWeightedFourierNative_iff {w : E → ℝ} {f : Lp (α := E) ℂ 2 volume} :
    MemWeightedFourierNative w f ↔
      (∀ᵐ ξ ∂volume, (bochnerPlancherelEquiv E ℂ f) ξ ≠ 0 → 0 < w ξ) ∧
        Integrable (fun ξ : E ↦ ‖(bochnerPlancherelEquiv E ℂ f) ξ‖ ^ 2 / w ξ) volume :=
  Iff.rfl

/-- The squared weighted Fourier native-space norm
$\|f\|_{w}^2 = \int_E \|\widehat{f}(\xi)\|^2 / w(\xi)\,d\xi$. -/
noncomputable def weightedFourierNativeNormSq (w : E → ℝ)
    (f : Lp (α := E) ℂ 2 volume) : ℝ :=
  ∫ ξ : E, ‖(bochnerPlancherelEquiv E ℂ f) ξ‖ ^ 2 / w ξ

theorem weightedFourierNativeNormSq_def (w : E → ℝ) (f : Lp (α := E) ℂ 2 volume) :
    weightedFourierNativeNormSq w f =
      ∫ ξ : E, ‖(bochnerPlancherelEquiv E ℂ f) ξ‖ ^ 2 / w ξ := by rfl

/-- The weighted Fourier native-space norm
$\|f\|_w = \bigl(\int_E \|\widehat{f}(\xi)\|^2 / w(\xi)\,d\xi\bigr)^{1/2}$. -/
noncomputable def weightedFourierNativeNorm (w : E → ℝ) (f : Lp (α := E) ℂ 2 volume) : ℝ :=
  Real.sqrt (weightedFourierNativeNormSq w f)

theorem weightedFourierNativeNorm_def (w : E → ℝ) (f : Lp (α := E) ℂ 2 volume) :
    weightedFourierNativeNorm w f = Real.sqrt (weightedFourierNativeNormSq w f) := by rfl

/-- Nonnegativity of `weightedFourierNativeNormSq` on the weighted Fourier native space. -/
theorem weightedFourierNativeNormSq_nonneg {w : E → ℝ} {f : Lp (α := E) ℂ 2 volume}
    (hf : MemWeightedFourierNative w f) : 0 ≤ weightedFourierNativeNormSq w f := by
  rw [weightedFourierNativeNormSq]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hf.1] with ξ hξ
  by_cases h0 : (bochnerPlancherelEquiv E ℂ f) ξ = 0
  · simp [h0]
  · exact div_nonneg (sq_nonneg _) (hξ h0).le

/-- Nonnegativity of `weightedFourierNativeNorm`. -/
theorem weightedFourierNativeNorm_nonneg (w : E → ℝ) (f : Lp (α := E) ℂ 2 volume) :
    0 ≤ weightedFourierNativeNorm w f := Real.sqrt_nonneg _

/-- **Band-limited native-space membership**: if $f \in L^2(E; \mathbb{C})$ is
$\sigma$-band-limited and $w$ is measurable with $w(\xi) \ge c_0 > 0$ on
$\{\xi : \|\xi\| \le \sigma\}$, then $f$ belongs to the weighted Fourier native space. -/
theorem IsBandLimited.memWeightedFourierNative {σ c₀ : ℝ} (hc₀ : 0 < c₀)
    {f : Lp (α := E) ℂ 2 volume} (hf : IsBandLimited σ f) {w : E → ℝ} (hw_meas : Measurable w)
    (hw : ∀ ξ : E, ‖ξ‖ ≤ σ → c₀ ≤ w ξ) : MemWeightedFourierNative w f := by
  have hf_ae := Lp.isBandLimited_iff.mp hf
  refine ⟨?_, ?_⟩
  · filter_upwards [hf_ae] with ξ hξ hne
    exact lt_of_lt_of_le hc₀ (hw ξ (by by_contra hnot; exact hne (hξ (lt_of_not_ge hnot))))
  · refine Lp.integrable_norm_sq_div_of_ae_eq_zero (M := (Real.sqrt c₀)⁻¹) hf_ae hw_meas
      fun ξ hξ ↦ ⟨inv_nonneg.mpr (lt_of_lt_of_le hc₀ (hw ξ hξ)).le, ?_⟩
    rw [inv_pow, Real.sq_sqrt hc₀.le]
    exact inv_anti₀ hc₀ (hw ξ hξ)

/-- **Squared weighted native-space norm bound for band-limited functions**: under
$w(\xi) \ge c_0 > 0$ on $\{\|\xi\| \le \sigma\}$, $\|f\|_w^2 \le c_0^{-1} \|f\|_{L^2}^2$. -/
theorem IsBandLimited.weightedFourierNativeNormSq_le {σ c₀ : ℝ} (hc₀ : 0 < c₀)
    {f : Lp (α := E) ℂ 2 volume} (hf : IsBandLimited σ f) {w : E → ℝ} (hw_meas : Measurable w)
    (hw : ∀ ξ : E, ‖ξ‖ ≤ σ → c₀ ≤ w ξ) :
    weightedFourierNativeNormSq w f ≤ (1 / c₀) * ‖f‖ ^ 2 := by
  have hf_ae := Lp.isBandLimited_iff.mp hf
  have hbd := Lp.integral_norm_sq_div_le_of_ae_eq_zero (M := (Real.sqrt c₀)⁻¹) hf_ae hw_meas
    fun ξ hξ ↦ ⟨inv_nonneg.mpr (lt_of_lt_of_le hc₀ (hw ξ hξ)).le, by
      rw [inv_pow, Real.sq_sqrt hc₀.le]; exact inv_anti₀ hc₀ (hw ξ hξ)⟩
  have hnorm_sq : ∫ ξ : E, ‖(bochnerPlancherelEquiv E ℂ f) ξ‖ ^ 2 = ‖f‖ ^ 2 := by
    have hre : ‖bochnerPlancherelEquiv E ℂ f‖ ^ 2 =
        RCLike.re ⟪bochnerPlancherelEquiv E ℂ f, bochnerPlancherelEquiv E ℂ f⟫_ℂ :=
      (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
    rw [← Lp.norm_bochnerPlancherelEquiv f, hre, L2.inner_def,
      ← integral_re (L2.integrable_inner _ _)]
    exact (integral_congr_ae (.of_forall fun ξ ↦ inner_self_eq_norm_sq (𝕜 := ℂ) _)).symm
  rw [inv_pow, Real.sq_sqrt hc₀.le, ← one_div, hnorm_sq] at hbd
  rw [weightedFourierNativeNormSq_def]
  exact hbd

/-- **Weighted native-space norm bound for band-limited functions**: under
$w(\xi) \ge c_0 > 0$ on $\{\|\xi\| \le \sigma\}$, $\|f\|_w \le c_0^{-1/2} \|f\|_{L^2}$. -/
theorem IsBandLimited.weightedFourierNativeNorm_le {σ c₀ : ℝ} (hc₀ : 0 < c₀)
    {f : Lp (α := E) ℂ 2 volume} (hf : IsBandLimited σ f) {w : E → ℝ} (hw_meas : Measurable w)
    (hw : ∀ ξ : E, ‖ξ‖ ≤ σ → c₀ ≤ w ξ) :
    weightedFourierNativeNorm w f ≤ (1 / Real.sqrt c₀) * ‖f‖ := by
  rw [weightedFourierNativeNorm]
  calc Real.sqrt (weightedFourierNativeNormSq w f)
      ≤ Real.sqrt ((1 / c₀) * ‖f‖ ^ 2) :=
        Real.sqrt_le_sqrt (hf.weightedFourierNativeNormSq_le hc₀ hw_meas hw)
    _ = Real.sqrt (1 / c₀) * Real.sqrt (‖f‖ ^ 2) := Real.sqrt_mul (by positivity) _
    _ = (1 / Real.sqrt c₀) * ‖f‖ := by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq (norm_nonneg f)]

end Lp

/-- Real-valued band-limited bridge to `Lp.MemWeightedFourierNative`. -/
theorem IsRealBandLimited.memWeightedFourierNative {σ c₀ : ℝ} (hc₀ : 0 < c₀) {f : E → ℝ}
    (hf : IsRealBandLimited σ f) {w : E → ℝ} (hw_meas : Measurable w)
    (hw : ∀ ξ : E, ‖ξ‖ ≤ σ → c₀ ≤ w ξ) :
    Lp.MemWeightedFourierNative w (hf.toIsBandLimited.memLp_two.toLp fun x ↦ (f x : ℂ)) :=
  hf.toIsBandLimited.lp_isBandLimited.memWeightedFourierNative hc₀ hw_meas hw

/-- Real-valued band-limited weighted native-space norm bound:
$\|f\|_w \le (1 / \sqrt{c_0}) \|f\|_{L^2}$ for $f$ satisfying `IsRealBandLimited σ f`. -/
theorem IsRealBandLimited.weightedFourierNativeNorm_le {σ c₀ : ℝ} (hc₀ : 0 < c₀) {f : E → ℝ}
    (hf : IsRealBandLimited σ f) {w : E → ℝ} (hw_meas : Measurable w)
    (hw : ∀ ξ : E, ‖ξ‖ ≤ σ → c₀ ≤ w ξ) :
    Lp.weightedFourierNativeNorm w (hf.toIsBandLimited.memLp_two.toLp fun x ↦ (f x : ℂ)) ≤
      (1 / Real.sqrt c₀) * ‖hf.toIsBandLimited.memLp_two.toLp fun x ↦ (f x : ℂ)‖ :=
  hf.toIsBandLimited.lp_isBandLimited.weightedFourierNativeNorm_le hc₀ hw_meas hw

/-- Positive witness: `Real.sinc` belongs to the weighted Fourier native space for $w \equiv 1$. -/
theorem memWeightedFourierNative_sinc_const_one :
    Lp.MemWeightedFourierNative (fun _ : ℝ ↦ (1 : ℝ))
      (isRealBandLimited_sinc.toIsBandLimited.memLp_two.toLp fun x ↦ (Real.sinc x : ℂ)) :=
  isRealBandLimited_sinc.memWeightedFourierNative zero_lt_one measurable_const fun _ _ ↦ le_rfl

/-- Negative witness: `Real.sinc` does not belong to the weighted Fourier native space for
$w \equiv 0$. -/
theorem not_memWeightedFourierNative_sinc_const_zero :
    ¬ Lp.MemWeightedFourierNative (fun _ : ℝ ↦ (0 : ℝ))
      (isRealBandLimited_sinc.toIsBandLimited.memLp_two.toLp fun x ↦ (Real.sinc x : ℂ)) := by
  intro hmem
  set fLp : Lp (α := ℝ) ℂ 2 volume :=
    isRealBandLimited_sinc.toIsBandLimited.memLp_two.toLp fun x ↦ (Real.sinc x : ℂ)
  have hzero : (Lp.bochnerPlancherelEquiv ℝ ℂ fLp : ℝ → ℂ) =ᵐ[volume] 0 := by
    filter_upwards [hmem.1] with ξ hξ
    by_contra hne
    exact lt_irrefl (0 : ℝ) (hξ hne)
  have hfLp_zero : fLp = 0 :=
    (Lp.bochnerPlancherelEquiv ℝ ℂ).injective (by
      simpa using Lp.ext (hzero.trans (Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)).symm))
  have h2 : (fLp : ℝ → ℂ) =ᵐ[volume] 0 := hfLp_zero ▸ Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)
  have hsinc_ae0 : (fun x : ℝ ↦ (Real.sinc x : ℂ)) =ᵐ[volume] 0 :=
    isRealBandLimited_sinc.toIsBandLimited.memLp_two.coeFn_toLp.symm.trans h2
  have hint0 : ∫ x : ℝ, (Real.sinc x) ^ 2 = 0 := by
    have hae : (fun x : ℝ ↦ (Real.sinc x) ^ 2) =ᵐ[volume] (fun _ : ℝ ↦ (0 : ℝ)) :=
      hsinc_ae0.mono fun x hx ↦ by
        have hx' : (Real.sinc x : ℂ) = 0 := hx
        have hrx : Real.sinc x = 0 := by exact_mod_cast hx'
        simp [hrx]
    rw [integral_congr_ae hae, integral_zero]
  rw [integral_sinc_sq] at hint0
  exact Real.pi_ne_zero hint0

end WeightedFourierNative

end MeasureTheory

/-! ### 1D scattered subinterval covers and fill distance -/

namespace Metric

/-- Pointwise $\delta$-net bound for the fill distance on a compact real interval $[a, b]$:
if $a \le b$ and every $y \in [a, b]$ lies within distance $\delta$ of some $x \in X$, then
$h_{X, [a, b]} \le \delta$. -/
theorem fillDistance_Icc_le_of_forall_exists_mem {a b δ : ℝ} (hab : a ≤ b) {X : Set ℝ}
    (hnet : ∀ y ∈ Set.Icc a b, ∃ x ∈ X, |y - x| ≤ δ) :
    fillDistance X (Set.Icc a b) ≤ δ := by
  have hne : (Set.Icc a b).Nonempty := ⟨a, Set.left_mem_Icc.mpr hab⟩
  rw [fillDistance_le_iff hne (Metric.isBounded_Icc a b)]
  intro y hy
  obtain ⟨x, hx, hdist⟩ := hnet y hy
  exact (Metric.infDist_le_dist_of_mem hx).trans (by simpa [Real.dist_eq] using hdist)

private lemma exists_subinterval_index_mem {a b δ y : ℝ} (hδ : 0 < δ) {m : ℕ} (hm : 0 < m)
    (hcov : b - a ≤ (m : ℝ) * δ) (hy : y ∈ Set.Icc a b) :
    ∃ i : Fin m, a + (i : ℝ) * δ ≤ y ∧ y ≤ a + ((i : ℝ) + 1) * δ := by
  let k : ℕ := min (Nat.floor ((y - a) / δ)) (m - 1)
  have hk_lt : k < m := lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hm Nat.zero_lt_one)
  have hk_le : (k : ℝ) ≤ (y - a) / δ :=
    (by exact_mod_cast Nat.min_le_left (Nat.floor ((y - a) / δ)) (m - 1) :
      (k : ℝ) ≤ (Nat.floor ((y - a) / δ) : ℝ)).trans
      (Nat.floor_le (div_nonneg (sub_nonneg.mpr hy.1) hδ.le))
  refine ⟨⟨k, hk_lt⟩, by linarith [(le_div_iff₀ hδ).mp hk_le], ?_⟩
  rcases le_or_gt (Nat.floor ((y - a) / δ)) (m - 1) with hle | hgt
  · have hlt_succ : (y - a) / δ < ((k : ℝ) + 1) := by
      rw [show k = Nat.floor ((y - a) / δ) from Nat.min_eq_left hle]
      exact Nat.lt_floor_add_one ((y - a) / δ)
    change y ≤ a + ((k : ℝ) + 1) * δ
    linarith [(div_lt_iff₀ hδ).mp hlt_succ]
  · have hk1 : (k : ℝ) + 1 = (m : ℝ) := by
      rw [show k = m - 1 from Nat.min_eq_right (Nat.le_of_lt hgt),
        Nat.cast_sub (Nat.succ_le_of_lt hm), Nat.cast_one]
      ring
    change y ≤ a + ((k : ℝ) + 1) * δ
    rw [hk1]; linarith [hy.2]

/-- **Scattered subinterval cover bound**: if $[a, b]$ ($a < b$) is covered by $m$ uniform
subintervals of width $\delta > 0$ ($b - a \le m \delta$) and each subinterval
$[a + i\delta, \min(a + (i + 1)\delta, b)]$ contains a sample point $x_i$, then the fill distance
of $\{x_0, \dots, x_{m-1}\}$ in $[a, b]$ is at most $\delta$. -/
theorem fillDistance_Icc_uniform_subintervals_le {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ)
    {m : ℕ} (hcov : b - a ≤ (m : ℝ) * δ) {x : Fin m → ℝ}
    (hx : ∀ i : Fin m, x i ∈ Set.Icc (a + (i : ℝ) * δ) (min (a + ((i : ℝ) + 1) * δ) b)) :
    fillDistance (Set.range x) (Set.Icc a b) ≤ δ := by
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm' : m = 0 := Nat.eq_zero_of_not_pos hm0
    subst hm'; simp at hcov; linarith
  refine fillDistance_Icc_le_of_forall_exists_mem hab.le fun y hy ↦ ?_
  obtain ⟨i, hy_lo, hy_hi⟩ := exists_subinterval_index_mem hδ hm_pos hcov hy
  exact ⟨x i, ⟨i, rfl⟩, abs_le.mpr ⟨by linarith [(hx i).2.trans (min_le_left _ _)],
    by linarith [(hx i).1]⟩⟩

/-- **Midpoint subinterval cover bound**: for a uniform partition of $[a, b]$ ($a < b$) into
$m \ge 1$ subintervals of width $\delta = (b - a) / m$, the fill distance of the subinterval
midpoints $x_i = a + (i + 1 / 2)\delta$ satisfies $h_{X, [a, b]} \le \delta / 2 < \delta$. -/
theorem fillDistance_Icc_midpoints_le_half {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ) {m : ℕ}
    (hm : 0 < m) (hpart : b - a = (m : ℝ) * δ) :
    fillDistance (Set.range fun i : Fin m ↦ a + ((i : ℝ) + 1 / 2) * δ) (Set.Icc a b) ≤ δ / 2 ∧
      fillDistance (Set.range fun i : Fin m ↦ a + ((i : ℝ) + 1 / 2) * δ) (Set.Icc a b) < δ := by
  have hle :
      fillDistance (Set.range fun i : Fin m ↦ a + ((i : ℝ) + 1 / 2) * δ) (Set.Icc a b) ≤
        δ / 2 := by
    refine fillDistance_Icc_le_of_forall_exists_mem hab.le fun y hy ↦ ?_
    obtain ⟨i, hy_lo, hy_hi⟩ := exists_subinterval_index_mem hδ hm hpart.le hy
    exact ⟨a + ((i : ℝ) + 1 / 2) * δ, ⟨i, rfl⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  exact ⟨hle, lt_of_le_of_lt hle (by linarith)⟩

/-- **Uniform closed grid fill-distance bound**: for $a < b$ and $N \ge 1$, the $(N + 1)$-point
uniform grid $x_k = a + k (b - a) / N$ ($0 \le k \le N$) on $[a, b]$ has fill distance at most
$(b - a) / (2 N)$. -/
theorem fillDistance_Icc_uniformGrid_le {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N) :
    fillDistance (Set.range fun k : Fin (N + 1) ↦ a + (k : ℝ) * (b - a) / (N : ℝ))
        (Set.Icc a b) ≤ (b - a) / (2 * (N : ℝ)) := by
  let h : ℝ := (b - a) / (N : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hab) hN_pos
  have hcov : b - a ≤ (N : ℝ) * h := by dsimp [h]; rw [mul_div_cancel₀ _ hN_pos.ne']
  have hhalf : h / 2 = (b - a) / (2 * (N : ℝ)) := by dsimp [h]; ring
  let x : Fin (N + 1) → ℝ := fun k ↦ a + (k : ℝ) * (b - a) / (N : ℝ)
  refine fillDistance_Icc_le_of_forall_exists_mem hab.le fun y hy ↦ ?_
  obtain ⟨k, hy_lo, hy_hi⟩ := exists_subinterval_index_mem hh_pos hN hcov hy
  rcases le_or_gt y (a + ((k : ℝ) + 1 / 2) * h) with hleft | hright
  · let i : Fin (N + 1) := ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩
    have hxi : x i = a + (k : ℝ) * h := by dsimp [x, i, h]; ring
    exact ⟨x i, ⟨i, rfl⟩,
      abs_le.mpr ⟨by rw [hxi, ← hhalf]; linarith, by rw [hxi, ← hhalf]; linarith⟩⟩
  · let i : Fin (N + 1) := ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩
    have hxi : x i = a + ((k : ℝ) + 1) * h := by dsimp [x, i, h]; push_cast; ring
    exact ⟨x i, ⟨i, rfl⟩,
      abs_le.mpr ⟨by rw [hxi, ← hhalf]; linarith, by rw [hxi, ← hhalf]; linarith⟩⟩

end Metric

end
