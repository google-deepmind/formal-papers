module

public import PaperLib.Analysis.Fourier.BochnerPlancherel

import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Moment-Weighted Fourier–Taylor Expansions and Remainder Estimates

For a function $f \colon E \to H$ on a finite-dimensional real inner product space $E$ valued in
a complex normed space $H$, weighted $L^1$ integrability
$\int_E (1 + \|x\|)^\gamma \|f(x)\|\,\mathrm{d}x < \infty$ with $\gamma \ge 0$ guarantees the
existence of all moments of total degree $k \le \lfloor\gamma\rfloor$ and produces a pointwise
degree-$\lfloor\gamma\rfloor$ Taylor expansion of the angular-frequency Bochner–Fourier transform
`MeasureTheory.bochnerFourier f ξ` around $\xi = 0$:
$$T_N f(\xi) = (2\pi)^{-d/2} \sum_{k=0}^N
  \int_E \frac{(-i\langle x, \xi\rangle)^k}{k!} f(x)\,\mathrm{d}x.$$
Using the one-dimensional complex exponential Taylor remainder bounds
$\|e^{is} - \sum_{k=0}^N (is)^k/k!\| \le \min(2|s|^N / N!, |s|^{N+1} / (N+1)!)$,
we establish quantitative $\|\xi\|^\gamma$ remainder bounds and $o(\|\xi\|^\gamma)$ vanishing at
the origin via Lebesgue's dominated convergence theorem, together with the explicit multi-index
identification on `EuclideanSpace ℝ (Fin n) → ℂ`, a Gaussian example on $\mathbb{R}$, and an
$L^1 \setminus L^{1,1}$ sharpness counterexample.

## Main declarations

* `MeasureTheory.Integrable.one_add_norm_rpow_mul_norm_mono`,
  `MeasureTheory.integrable_of_one_add_norm_rpow_mul_norm`,
  `MeasureTheory.integrable_norm_pow_smul_of_one_add_norm_rpow`,
  `MeasureTheory.integrable_neg_inner_I_pow_div_factorial_smul`,
  `MeasureTheory.integrable_exp_neg_inner_I_smul`,
  `MeasureTheory.integrable_prod_pow_mul_euclidean`: monotonicity of $(1 + \|x\|)^\gamma$-weighted
  $L^1$ integrability and integrability of finite moments and Fourier integrands.
* `MeasureTheory.bochnerFourierTaylorTerm`, `MeasureTheory.bochnerFourierTaylorPoly`:
  homogeneous degree-$k$ Taylor term and degree-$N$ Fourier–Taylor polynomial of `bochnerFourier`,
  with evaluation, zero, linearity, and scaling lemmas.
* `MeasureTheory.multiIndexLe`, `MeasureTheory.bochnerFourierMultiMoment`: finite set of
  multi-indices $\alpha \in \mathbb{N}^n$ with $|\alpha| \le N$ and the normalized Fourier
  multi-moment $M_\alpha(f) = (2\pi)^{-n/2} \frac{(-1)^{|\alpha|}}{\alpha!} \int_{\mathbb{R}^n}
  x^\alpha f(x)\,\mathrm{d}x$.
* `MeasureTheory.bochnerFourierTaylorTerm_euclidean_eq_sum`,
  `MeasureTheory.bochnerFourierTaylorPoly_euclidean_eq_sum`: exact multi-index expansions on
  `EuclideanSpace ℝ (Fin n) → ℂ`.
* `MeasureTheory.norm_exp_mul_I_sub_taylorSum_le_two_mul_pow_div_factorial`,
  `MeasureTheory.norm_exp_mul_I_sub_taylorSum_le_pow_div_factorial`,
  `MeasureTheory.norm_exp_mul_I_sub_taylorSum_le`: one-dimensional complex exponential Taylor
  remainder bounds for integer and arbitrary real orders $\gamma \ge 0$.
* `MeasureTheory.norm_bochnerFourier_sub_bochnerFourierTaylorPoly_le`,
  `MeasureTheory.tendsto_norm_bochnerFourier_sub_bochnerFourierTaylorPoly_div_norm_rpow`,
  `MeasureTheory.norm_bochnerFourier_sub_multiMoment_le`: quantitative $O(\|\xi\|^\gamma)$ and
  $o(\|\xi\|^\gamma)$ Fourier–Taylor remainder estimates in coordinate-free and Euclidean form.
* `MeasureTheory.bochnerFourierTaylorPoly_zero_gaussian_real`,
  `MeasureTheory.gaussian_real_remainder_bound_pos`,
  `MeasureTheory.bochnerFourier_gaussian_real_sub_taylorPoly_zero_ne_zero`,
  `MeasureTheory.exists_integrable_not_integrable_one_add_norm_rpow_one`: nontrivial Gaussian
  example and $L^1 \setminus L^{1,1}$ sharpness counterexample.

## References

* Tomonori Fukushima, Ryo Ikehata, Hironori Michihisa, *Thresholds for low regularity solutions
  to wave equations with structural damping*, arXiv:1907.09299 (2019) (source licensed under CC
  BY 4.0).
-/

public section
noncomputable section

open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace MeasureTheory

section MomentIntegrability

private lemma norm_pow_le_one_add_norm_rpow {E : Type*} [NormedAddCommGroup E]
    (x : E) {k : ℕ} {γ : ℝ} (hk : (k : ℝ) ≤ γ) :
    ‖x‖ ^ k ≤ (1 + ‖x‖) ^ γ := by
  have h1 : ‖x‖ ^ k = ‖x‖ ^ (k : ℝ) := (Real.rpow_natCast ‖x‖ k).symm
  have h2 : ‖x‖ ^ (k : ℝ) ≤ (1 + ‖x‖) ^ (k : ℝ) :=
    Real.rpow_le_rpow (norm_nonneg x) (by linarith [norm_nonneg x]) (Nat.cast_nonneg k)
  have h3 : (1 + ‖x‖) ^ (k : ℝ) ≤ (1 + ‖x‖) ^ γ :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg x]) hk
  exact h1.trans_le (h2.trans h3)

section NormedGroup

variable {E H : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup H] {μ : Measure E}

/-- Monotonicity of polynomial-weight integrability: if `x ↦ (1 + ‖x‖)^γ₂ * ‖f x‖` is integrable
and `γ₁ ≤ γ₂`, then `x ↦ (1 + ‖x‖)^γ₁ * ‖f x‖` is integrable. -/
theorem Integrable.one_add_norm_rpow_mul_norm_mono {f : E → H} {γ₁ γ₂ : ℝ} (hγ : γ₁ ≤ γ₂)
    (hf : Integrable (fun x : E ↦ (1 + ‖x‖) ^ γ₂ * ‖f x‖) μ) :
    Integrable (fun x : E ↦ (1 + ‖x‖) ^ γ₁ * ‖f x‖) μ := by
  have hpos : ∀ x : E, 0 < 1 + ‖x‖ := fun x ↦ by linarith [norm_nonneg x]
  have hfactor : (fun x : E ↦ (1 + ‖x‖) ^ γ₁ * ‖f x‖) =
      fun x : E ↦ (1 + ‖x‖) ^ (γ₁ - γ₂) * ((1 + ‖x‖) ^ γ₂ * ‖f x‖) := by
    ext x
    rw [← mul_assoc, ← Real.rpow_add (hpos x), sub_add_cancel]
  have hcont : Continuous (fun x : E ↦ (1 + ‖x‖) ^ (γ₁ - γ₂)) :=
    (continuous_const.add continuous_norm).rpow_const fun x ↦ Or.inl (hpos x).ne'
  refine hf.mono' ?_ (.of_forall fun x ↦ ?_)
  · rw [hfactor]
    exact hcont.aestronglyMeasurable.mul hf.aestronglyMeasurable
  · rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (hpos x).le _) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg x]) hγ) (norm_nonneg _)

/-- An a.e. strongly measurable function with finite `(1 + ‖x‖)^γ`-moment (`γ ≥ 0`) belongs to
`L¹`. -/
theorem integrable_of_one_add_norm_rpow_mul_norm {f : E → H}
    (hf_meas : AEStronglyMeasurable f μ) {γ : ℝ} (hγ : 0 ≤ γ)
    (hf : Integrable (fun x : E ↦ (1 + ‖x‖) ^ γ * ‖f x‖) μ) :
    Integrable f μ := by
  have h0 : Integrable (fun x : E ↦ (1 + ‖x‖) ^ (0 : ℝ) * ‖f x‖) μ :=
    hf.one_add_norm_rpow_mul_norm_mono hγ
  refine h0.mono' hf_meas (.of_forall fun x ↦ ?_)
  simp [Real.rpow_zero]

end NormedGroup

section ComplexSpace

variable {E H : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup H] [NormedSpace ℂ H] {μ : Measure E}

/-- An a.e. strongly measurable function with finite `(1 + ‖x‖)^γ`-moment has integrable radial
`‖x‖^k`-moment for every integer `k ≤ γ`. -/
theorem integrable_norm_pow_smul_of_one_add_norm_rpow {f : E → H}
    (hf_meas : AEStronglyMeasurable f μ) {γ : ℝ} {k : ℕ} (hk : (k : ℝ) ≤ γ)
    (hf : Integrable (fun x : E ↦ (1 + ‖x‖) ^ γ * ‖f x‖) μ) :
    Integrable (fun x : E ↦ ((‖x‖ ^ k : ℝ) : ℂ) • f x) μ := by
  have hcont : Continuous (fun x : E ↦ ((‖x‖ ^ k : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_norm.pow k)
  refine hf.mono' (hcont.aestronglyMeasurable.smul hf_meas) (.of_forall fun x ↦ ?_)
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (norm_nonneg x) k)]
  exact mul_le_mul_of_nonneg_right (norm_pow_le_one_add_norm_rpow x hk) (norm_nonneg _)

end ComplexSpace

section InnerProductMoments

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [NormedAddCommGroup H] [NormedSpace ℂ H] {μ : Measure E}

/-- An a.e. strongly measurable function with finite `(1 + ‖x‖)^γ`-moment has integrable
directional Taylor integrand `x ↦ ((-i ⟪x, ξ⟫)^k / k!) • f x` for every `k ≤ γ` and `ξ : E`. -/
theorem integrable_neg_inner_I_pow_div_factorial_smul {f : E → H}
    (hf_meas : AEStronglyMeasurable f μ) {γ : ℝ} {k : ℕ} (hk : (k : ℝ) ≤ γ)
    (hf : Integrable (fun x : E ↦ (1 + ‖x‖) ^ γ * ‖f x‖) μ) (ξ : E) :
    Integrable
      (fun x : E ↦ ((-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) ^ k / (Nat.factorial k : ℂ)) • f x) μ := by
  have hcont : Continuous
      (fun x : E ↦ (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) ^ k / (Nat.factorial k : ℂ)) :=
    (((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).neg.mul
      continuous_const).pow k).div_const _
  refine (hf.const_mul (‖ξ‖ ^ k / (Nat.factorial k : ℝ))).mono'
    (hcont.aestronglyMeasurable.smul hf_meas) (.of_forall fun x ↦ ?_)
  rw [norm_smul, norm_div, norm_pow, norm_mul, norm_neg, Complex.norm_real, Complex.norm_I,
    mul_one, Complex.norm_natCast, Real.norm_eq_abs]
  have hcs : |⟪x, ξ⟫_ℝ| ^ k ≤ (‖x‖ * ‖ξ‖) ^ k :=
    pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x ξ) k
  have h1 : |⟪x, ξ⟫_ℝ| ^ k / (Nat.factorial k : ℝ) ≤
      (‖ξ‖ ^ k / (Nat.factorial k : ℝ)) * (1 + ‖x‖) ^ γ := by
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc
      |⟪x, ξ⟫_ℝ| ^ k ≤ (‖x‖ * ‖ξ‖) ^ k := hcs
      _ = ‖ξ‖ ^ k * ‖x‖ ^ k := by rw [mul_pow, mul_comm]
      _ ≤ ‖ξ‖ ^ k * (1 + ‖x‖) ^ γ :=
        mul_le_mul_of_nonneg_left (norm_pow_le_one_add_norm_rpow x hk)
          (pow_nonneg (norm_nonneg ξ) k)
  exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg (f x))).trans_eq (by ring)

/-- An a.e. strongly measurable function with finite `(1 + ‖x‖)^γ`-moment (`γ ≥ 0`) has
integrable Bochner–Fourier integrand `x ↦ exp (-i ⟪x, ξ⟫) • f x` for every `ξ : E`. -/
theorem integrable_exp_neg_inner_I_smul {f : E → H}
    (hf_meas : AEStronglyMeasurable f μ) {γ : ℝ} (hγ : 0 ≤ γ)
    (hf : Integrable (fun x : E ↦ (1 + ‖x‖) ^ γ * ‖f x‖) μ) (ξ : E) :
    Integrable (fun x : E ↦ Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) • f x) μ := by
  have hf1 : Integrable f μ := integrable_of_one_add_norm_rpow_mul_norm hf_meas hγ hf
  have hcont : Continuous (fun x : E ↦ Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I)) :=
    (((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).neg.mul
      continuous_const).cexp)
  refine hf1.mono (hcont.aestronglyMeasurable.smul hf_meas) (.of_forall fun x ↦ ?_)
  rw [norm_smul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul]

end InnerProductMoments

section EuclideanMoments

/-- On `EuclideanSpace ℝ (Fin n)`, an a.e. strongly measurable function with finite
`(1 + ‖x‖)^γ`-moment has integrable monomial moment `x ↦ (∏ i, x_i^{α_i}) * f x` for every
multi-index `α` with `∑ i, α i ≤ γ`. -/
theorem integrable_prod_pow_mul_euclidean {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf_meas : AEStronglyMeasurable f volume) {γ : ℝ} {α : Fin n → ℕ}
    (hα : ((∑ i, α i : ℕ) : ℝ) ≤ γ)
    (hf : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖x‖) ^ γ * ‖f x‖)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ (∏ i, (x i : ℂ) ^ α i) * f x) := by
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ ∏ i, (x i : ℂ) ^ α i) :=
    continuous_finsetProd Finset.univ fun i _ ↦
      (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i)).pow (α i)
  refine hf.mono' (hcont.aestronglyMeasurable.mul hf_meas) (.of_forall fun x ↦ ?_)
  rw [norm_mul, Complex.norm_prod]
  have hprod : ∏ i : Fin n, ‖(x i : ℂ) ^ α i‖ ≤ ‖x‖ ^ (∑ i, α i) := by
    calc
      ∏ i : Fin n, ‖(x i : ℂ) ^ α i‖ = ∏ i : Fin n, ‖x i‖ ^ α i := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [norm_pow, Complex.norm_real]
      _ ≤ ∏ i : Fin n, ‖x‖ ^ α i := by
        gcongr with i
        exact PiLp.norm_apply_le x i
      _ = ‖x‖ ^ (∑ i, α i) := Finset.prod_pow_eq_pow_sum _ _ _
  exact mul_le_mul_of_nonneg_right (hprod.trans (norm_pow_le_one_add_norm_rpow x hα))
    (norm_nonneg (f x))

end EuclideanMoments

end MomentIntegrability

section FourierTaylorPoly

section CoordinateFree

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- The homogeneous degree-`k` Taylor term of the angular-frequency Bochner–Fourier transform:
`bochnerFourierTaylorTerm k f ξ = (2π)^{-d/2} • ∫ x, ((-i ⟪x, ξ⟫)^k / k!) • f x`. -/
@[expose]
def bochnerFourierTaylorTerm (k : ℕ) (f : E → H) (ξ : E) : H :=
  ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) •
    ∫ x : E, ((-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) ^ k / (Nat.factorial k : ℂ)) • f x

/-- Evaluation formula for `bochnerFourierTaylorTerm`. -/
theorem bochnerFourierTaylorTerm_apply (k : ℕ) (f : E → H) (ξ : E) :
    bochnerFourierTaylorTerm k f ξ =
      ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) •
        ∫ x : E, ((-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) ^ k / (Nat.factorial k : ℂ)) • f x :=
  rfl

/-- `bochnerFourierTaylorTerm` vanishes on the zero function. -/
@[simp]
theorem bochnerFourierTaylorTerm_zero (k : ℕ) (ξ : E) :
    bochnerFourierTaylorTerm k (0 : E → H) ξ = 0 := by
  simp [bochnerFourierTaylorTerm_apply]

/-- Complex scalar homogeneity of `bochnerFourierTaylorTerm` in the function argument. -/
theorem bochnerFourierTaylorTerm_smul (k : ℕ) (c : ℂ) (f : E → H) (ξ : E) :
    bochnerFourierTaylorTerm k (fun x ↦ c • f x) ξ = c • bochnerFourierTaylorTerm k f ξ := by
  simp only [bochnerFourierTaylorTerm_apply]
  have hcomm : (fun x : E ↦
      ((-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) ^ k / (Nat.factorial k : ℂ)) • (c • f x)) =
      fun x : E ↦ c • ((-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) ^ k / (Nat.factorial k : ℂ)) • f x := by
    ext x
    rw [smul_comm]
  rw [hcomm, integral_smul, smul_comm]

/-- Degree-`k` homogeneity of `bochnerFourierTaylorTerm` under real scaling of the frequency `ξ`. -/
theorem bochnerFourierTaylorTerm_const_smul_arg (k : ℕ) (f : E → H) (c : ℝ) (ξ : E) :
    bochnerFourierTaylorTerm k f (c • ξ) = (c ^ k : ℝ) • bochnerFourierTaylorTerm k f ξ := by
  simp only [bochnerFourierTaylorTerm_apply]
  have hrew : (fun x : E ↦
      ((-(⟪x, c • ξ⟫_ℝ : ℂ) * Complex.I) ^ k / (Nat.factorial k : ℂ)) • f x) =
      fun x : E ↦ (c ^ k : ℂ) •
        (((-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) ^ k / (Nat.factorial k : ℂ)) • f x) := by
    ext x
    rw [real_inner_smul_right, Complex.ofReal_mul]
    have halg : (-(↑c * (⟪x, ξ⟫_ℝ : ℂ)) * Complex.I) ^ k / (Nat.factorial k : ℂ) =
        (c ^ k : ℂ) * ((-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) ^ k / (Nat.factorial k : ℂ)) := by
      have hm : -(↑c * (⟪x, ξ⟫_ℝ : ℂ)) * Complex.I = ↑c * (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) := by ring
      rw [hm, mul_pow, mul_div_assoc]
    rw [halg, smul_smul]
  rw [hrew, integral_smul, ← Complex.ofReal_pow, Complex.coe_smul, smul_comm]

/-- Additivity of `bochnerFourierTaylorTerm` when both integrands are integrable. -/
theorem bochnerFourierTaylorTerm_add (k : ℕ) {f g : E → H} {ξ : E}
    (hf : Integrable (fun x : E ↦
      ((-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) ^ k / (Nat.factorial k : ℂ)) • f x))
    (hg : Integrable (fun x : E ↦
      ((-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) ^ k / (Nat.factorial k : ℂ)) • g x)) :
    bochnerFourierTaylorTerm k (f + g) ξ =
      bochnerFourierTaylorTerm k f ξ + bochnerFourierTaylorTerm k g ξ := by
  simp only [bochnerFourierTaylorTerm_apply, Pi.add_apply, smul_add]
  rw [integral_add hf hg, smul_add]

/-- Evaluation of `bochnerFourierTaylorTerm` at frequency `0`: equals `bochnerFourier f 0` for
`k = 0` and vanishes for `k ≥ 1`. -/
theorem bochnerFourierTaylorTerm_eval_zero (k : ℕ) (f : E → H) :
    bochnerFourierTaylorTerm k f 0 = if k = 0 then bochnerFourier f 0 else 0 := by
  cases k with
  | zero =>
    simp [bochnerFourierTaylorTerm_apply, bochnerFourier_apply]
  | succ k =>
    simp [bochnerFourierTaylorTerm_apply]

/-- The degree-`N` Taylor polynomial of the angular-frequency Bochner–Fourier transform at `ξ = 0`:
`bochnerFourierTaylorPoly N f ξ = ∑ k ∈ Finset.range (N + 1), bochnerFourierTaylorTerm k f ξ`. -/
@[expose]
def bochnerFourierTaylorPoly (N : ℕ) (f : E → H) (ξ : E) : H :=
  ∑ k ∈ Finset.range (N + 1), bochnerFourierTaylorTerm k f ξ

/-- Evaluation formula for `bochnerFourierTaylorPoly`. -/
theorem bochnerFourierTaylorPoly_apply (N : ℕ) (f : E → H) (ξ : E) :
    bochnerFourierTaylorPoly N f ξ =
      ∑ k ∈ Finset.range (N + 1), bochnerFourierTaylorTerm k f ξ :=
  rfl

/-- `bochnerFourierTaylorPoly` vanishes on the zero function. -/
@[simp]
theorem bochnerFourierTaylorPoly_zero (N : ℕ) (ξ : E) :
    bochnerFourierTaylorPoly N (0 : E → H) ξ = 0 := by
  simp [bochnerFourierTaylorPoly_apply]

/-- The degree-`0` Fourier–Taylor polynomial is the degree-`0` term. -/
@[simp]
theorem bochnerFourierTaylorPoly_zero_deg (f : E → H) (ξ : E) :
    bochnerFourierTaylorPoly 0 f ξ = bochnerFourierTaylorTerm 0 f ξ := by
  simp [bochnerFourierTaylorPoly_apply]

/-- Recurrence relation for `bochnerFourierTaylorPoly` upon incrementing the degree. -/
theorem bochnerFourierTaylorPoly_succ (N : ℕ) (f : E → H) (ξ : E) :
    bochnerFourierTaylorPoly (N + 1) f ξ =
      bochnerFourierTaylorPoly N f ξ + bochnerFourierTaylorTerm (N + 1) f ξ := by
  simp [bochnerFourierTaylorPoly_apply, Finset.sum_range_succ]

/-- Complex scalar homogeneity of `bochnerFourierTaylorPoly`. -/
theorem bochnerFourierTaylorPoly_smul (N : ℕ) (c : ℂ) (f : E → H) (ξ : E) :
    bochnerFourierTaylorPoly N (fun x ↦ c • f x) ξ = c • bochnerFourierTaylorPoly N f ξ := by
  rw [bochnerFourierTaylorPoly_apply, bochnerFourierTaylorPoly_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ bochnerFourierTaylorTerm_smul k c f ξ

/-- At frequency `0`, `bochnerFourierTaylorPoly N f 0` equals `bochnerFourier f 0`. -/
@[simp]
theorem bochnerFourierTaylorPoly_eval_zero (N : ℕ) (f : E → H) :
    bochnerFourierTaylorPoly N f 0 = bochnerFourier f 0 := by
  simp only [bochnerFourierTaylorPoly_apply, bochnerFourierTaylorTerm_eval_zero]
  rw [Finset.sum_ite_eq']
  simp

end CoordinateFree

section EuclideanMultiIndex

/-- The finite set of multi-indices `α : Fin n → ℕ` of total order `∑ i, α i ≤ N`. -/
@[expose]
def multiIndexLe (n N : ℕ) : Finset (Fin n → ℕ) :=
  (Finset.range (N + 1)).biUnion (fun k ↦ Finset.piAntidiag (Finset.univ : Finset (Fin n)) k)

/-- Definitional unfolding of `multiIndexLe`. -/
theorem multiIndexLe_def (n N : ℕ) :
    multiIndexLe n N =
      (Finset.range (N + 1)).biUnion
        (fun k ↦ Finset.piAntidiag (Finset.univ : Finset (Fin n)) k) :=
  rfl

/-- Membership criterion for `multiIndexLe`: `α ∈ multiIndexLe n N ↔ ∑ i, α i ≤ N`. -/
@[simp, grind =]
theorem mem_multiIndexLe {n N : ℕ} {α : Fin n → ℕ} :
    α ∈ multiIndexLe n N ↔ ∑ i, α i ≤ N := by
  rw [multiIndexLe_def, Finset.mem_biUnion]
  constructor
  · rintro ⟨k, hk, hα⟩
    rw [Finset.mem_range, Nat.lt_succ_iff] at hk
    rw [Finset.mem_piAntidiag] at hα
    exact hα.1.symm ▸ hk
  · intro hsum
    refine ⟨∑ i, α i, Finset.mem_range.mpr (Nat.lt_succ_of_le hsum), ?_⟩
    exact Finset.mem_piAntidiag.mpr ⟨rfl, fun _ _ ↦ Finset.mem_univ _⟩

private lemma pairwiseDisjoint_piAntidiag_fin (n N : ℕ) :
    ((Finset.range (N + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun k ↦ Finset.piAntidiag (Finset.univ : Finset (Fin n)) k) := by
  intro i _ j _ hij
  dsimp [Function.onFun]
  rw [Finset.disjoint_left]
  intro α hαi hαj
  rw [Finset.mem_piAntidiag] at hαi hαj
  exact hij (hαi.1.symm.trans hαj.1)

/-- Splitting a sum over `multiIndexLe n N` by homogeneous total degree `k ≤ N`. -/
theorem sum_multiIndexLe {M : Type*} [AddCommMonoid M] (n N : ℕ) (g : (Fin n → ℕ) → M) :
    ∑ α ∈ multiIndexLe n N, g α =
      ∑ k ∈ Finset.range (N + 1),
        ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) k, g α := by
  rw [multiIndexLe_def, Finset.sum_biUnion (pairwiseDisjoint_piAntidiag_fin n N)]

/-- The normalized Euclidean multi-index Fourier moment of order `α : Fin n → ℕ`:
`M_α(f) = (2π)^{-n/2} ((-1)^{|α|} / α!) ∫ x^α f(x) dx`. -/
@[expose]
def bochnerFourierMultiMoment (n : ℕ) (α : Fin n → ℕ)
    (f : EuclideanSpace ℝ (Fin n) → ℂ) : ℂ :=
  ((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) *
    (((-1 : ℂ) ^ (∑ i, α i) / ∏ i, ((α i).factorial : ℂ)) *
      ∫ x : EuclideanSpace ℝ (Fin n), (∏ i, (x i : ℂ) ^ α i) * f x)

/-- Evaluation formula for `bochnerFourierMultiMoment`. -/
theorem bochnerFourierMultiMoment_apply (n : ℕ) (α : Fin n → ℕ)
    (f : EuclideanSpace ℝ (Fin n) → ℂ) :
    bochnerFourierMultiMoment n α f =
      ((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) *
        (((-1 : ℂ) ^ (∑ i, α i) / ∏ i, ((α i).factorial : ℂ)) *
          ∫ x : EuclideanSpace ℝ (Fin n), (∏ i, (x i : ℂ) ^ α i) * f x) :=
  rfl

/-- `bochnerFourierMultiMoment` vanishes on the zero function. -/
@[simp]
theorem bochnerFourierMultiMoment_zero (n : ℕ) (α : Fin n → ℕ) :
    bochnerFourierMultiMoment n α 0 = 0 := by
  simp [bochnerFourierMultiMoment_apply]

/-- Complex scalar homogeneity of `bochnerFourierMultiMoment`. -/
theorem bochnerFourierMultiMoment_smul (n : ℕ) (α : Fin n → ℕ) (c : ℂ)
    (f : EuclideanSpace ℝ (Fin n) → ℂ) :
    bochnerFourierMultiMoment n α (fun x ↦ c * f x) = c * bochnerFourierMultiMoment n α f := by
  simp only [bochnerFourierMultiMoment_apply]
  have hrew : (fun x : EuclideanSpace ℝ (Fin n) ↦ (∏ i, (x i : ℂ) ^ α i) * (c * f x)) =
      fun x : EuclideanSpace ℝ (Fin n) ↦ c * ((∏ i, (x i : ℂ) ^ α i) * f x) := by
    ext x
    ring
  rw [hrew, integral_const_mul]
  ring

private lemma neg_inner_I_pow_div_factorial_eq_sum {n : ℕ} (k : ℕ)
    (x ξ : EuclideanSpace ℝ (Fin n)) :
    (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) ^ k / (Nat.factorial k : ℂ) =
      ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) k,
        ((-1 : ℂ) ^ (∑ i, α i) / ∏ i, ((α i).factorial : ℂ)) *
          (∏ i, (x i : ℂ) ^ α i) * (∏ i, (Complex.I * (ξ i : ℂ)) ^ α i) := by
  have hinner : -(⟪x, ξ⟫_ℝ : ℂ) * Complex.I =
      (-1 : ℂ) * ∑ i : Fin n, (x i : ℂ) * (Complex.I * (ξ i : ℂ)) := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, Complex.ofReal_sum, Complex.ofReal_mul]
    rw [neg_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hinner, mul_pow, Finset.sum_pow_eq_sum_piAntidiag, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hsum : ∑ i, α i = k := (Finset.mem_piAntidiag.mp hα).1
  have hspec : (∏ i : Fin n, ((α i).factorial : ℂ)) *
      (Nat.multinomial (Finset.univ : Finset (Fin n)) α : ℂ) = (Nat.factorial k : ℂ) := by
    exact_mod_cast (Nat.multinomial_spec (Finset.univ : Finset (Fin n)) α).trans
      (congrArg Nat.factorial hsum)
  have hprod_ne : (∏ i : Fin n, ((α i).factorial : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hk_ne : (Nat.factorial k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hmult : (Nat.multinomial (Finset.univ : Finset (Fin n)) α : ℂ) / (Nat.factorial k : ℂ) =
      1 / ∏ i : Fin n, ((α i).factorial : ℂ) := by
    rw [div_eq_div_iff hk_ne hprod_ne, one_mul, ← hspec]
    ring
  have hprod_split : ∏ i : Fin n, ((x i : ℂ) * (Complex.I * (ξ i : ℂ))) ^ α i =
      (∏ i : Fin n, (x i : ℂ) ^ α i) * (∏ i : Fin n, (Complex.I * (ξ i : ℂ)) ^ α i) := by
    simp_rw [mul_pow, Finset.prod_mul_distrib]
  rw [hprod_split]
  calc
    (-1 : ℂ) ^ k *
        ((Nat.multinomial (Finset.univ : Finset (Fin n)) α : ℂ) *
          ((∏ i : Fin n, (x i : ℂ) ^ α i) * (∏ i : Fin n, (Complex.I * (ξ i : ℂ)) ^ α i))) /
        (Nat.factorial k : ℂ)
      = (-1 : ℂ) ^ (∑ i, α i) *
          ((Nat.multinomial (Finset.univ : Finset (Fin n)) α : ℂ) / (Nat.factorial k : ℂ)) *
          (∏ i : Fin n, (x i : ℂ) ^ α i) * (∏ i : Fin n, (Complex.I * (ξ i : ℂ)) ^ α i) := by
        rw [hsum]
        ring
    _ = ((-1 : ℂ) ^ (∑ i, α i) / ∏ i : Fin n, ((α i).factorial : ℂ)) *
          (∏ i : Fin n, (x i : ℂ) ^ α i) * (∏ i : Fin n, (Complex.I * (ξ i : ℂ)) ^ α i) := by
      rw [hmult, mul_one_div]

/-- Multi-index expansion of the degree-`k` Fourier–Taylor term on `EuclideanSpace ℝ (Fin n)`. -/
theorem bochnerFourierTaylorTerm_euclidean_eq_sum {n k : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf_meas : AEStronglyMeasurable f volume)
    (hf : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖x‖) ^ (k : ℝ) * ‖f x‖))
    (ξ : EuclideanSpace ℝ (Fin n)) :
    bochnerFourierTaylorTerm k f ξ =
      ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) k,
        bochnerFourierMultiMoment n α f * ∏ j : Fin n, (Complex.I * (ξ j : ℂ)) ^ α j := by
  rw [bochnerFourierTaylorTerm_apply, finrank_euclideanSpace_fin]
  have hint : ∀ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) k,
      Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
        ((-1 : ℂ) ^ (∑ i, α i) / ∏ i, ((α i).factorial : ℂ)) *
          ((∏ i, (x i : ℂ) ^ α i) * f x) * (∏ i, (Complex.I * (ξ i : ℂ)) ^ α i)) := by
    intro α hα
    have hsum : ((∑ i, α i : ℕ) : ℝ) ≤ (k : ℝ) :=
      Nat.cast_le.mpr (Finset.mem_piAntidiag.mp hα).1.le
    exact ((integrable_prod_pow_mul_euclidean hf_meas hsum hf).const_mul _).mul_const _
  have hfun : (fun x : EuclideanSpace ℝ (Fin n) ↦
      ((-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) ^ k / (Nat.factorial k : ℂ)) • f x) =
      fun x : EuclideanSpace ℝ (Fin n) ↦
        ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) k,
          ((-1 : ℂ) ^ (∑ i, α i) / ∏ i, ((α i).factorial : ℂ)) *
            ((∏ i, (x i : ℂ) ^ α i) * f x) * (∏ i, (Complex.I * (ξ i : ℂ)) ^ α i) := by
    ext x
    rw [smul_eq_mul, neg_inner_I_pow_div_factorial_eq_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    ring
  rw [hfun, integral_finsetSum _ hint, Complex.real_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [integral_mul_const, integral_const_mul, bochnerFourierMultiMoment_apply]
  ring

/-- Multi-index expansion of the degree-`N` Fourier–Taylor polynomial on
`EuclideanSpace ℝ (Fin n)`. -/
theorem bochnerFourierTaylorPoly_euclidean_eq_sum {n N : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf_meas : AEStronglyMeasurable f volume)
    (hf : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖x‖) ^ (N : ℝ) * ‖f x‖))
    (ξ : EuclideanSpace ℝ (Fin n)) :
    bochnerFourierTaylorPoly N f ξ =
      ∑ α ∈ multiIndexLe n N,
        bochnerFourierMultiMoment n α f * ∏ j : Fin n, (Complex.I * (ξ j : ℂ)) ^ α j := by
  rw [bochnerFourierTaylorPoly_apply, sum_multiIndexLe]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : (k : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  exact bochnerFourierTaylorTerm_euclidean_eq_sum hf_meas
    (hf.one_add_norm_rpow_mul_norm_mono hk_le) ξ

end EuclideanMultiIndex

end FourierTaylorPoly

section ExpTaylorRemainder

private def expMulITaylorRem (N : ℕ) (s : ℝ) : ℂ :=
  Complex.exp ((s : ℂ) * Complex.I) -
    ∑ k ∈ Finset.range (N + 1), ((s : ℂ) * Complex.I) ^ k / (Nat.factorial k : ℂ)

private lemma expMulITaylorRem_zero (N : ℕ) : expMulITaylorRem N 0 = 0 := by
  simp [expMulITaylorRem, Finset.sum_range_succ']

private lemma expMulITaylorRem_neg (N : ℕ) (s : ℝ) :
    expMulITaylorRem N (-s) = star (expMulITaylorRem N s) := by
  simp only [expMulITaylorRem, star_sub, Complex.star_def, map_sum]
  congr 1
  · rw [← Complex.exp_conj]
    simp
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [map_div₀]

private lemma hasDerivAt_expMulITaylorRem_succ (N : ℕ) (t : ℝ) :
    HasDerivAt (expMulITaylorRem (N + 1)) (Complex.I * expMulITaylorRem N t) t := by
  have ht : HasDerivAt (fun x : ℝ ↦ (x : ℂ) * Complex.I) Complex.I t := by
    simpa using ((hasDerivAt_id t).ofReal_comp).mul_const Complex.I
  have hexp : HasDerivAt (fun x : ℝ ↦ Complex.exp ((x : ℂ) * Complex.I))
      (Complex.I * Complex.exp ((t : ℂ) * Complex.I)) t := by
    simpa [mul_comm] using ht.cexp
  have hterm : ∀ k : ℕ,
      HasDerivAt (fun x : ℝ ↦ ((x : ℂ) * Complex.I) ^ (k + 1) / (Nat.factorial (k + 1) : ℂ))
        (Complex.I * (((t : ℂ) * Complex.I) ^ k / (Nat.factorial k : ℂ))) t := by
    intro k
    have hpow := (ht.pow (k + 1)).div_const (Nat.factorial (k + 1) : ℂ)
    convert hpow using 1
    have hfac : (Nat.factorial (k + 1) : ℂ) = ((k : ℂ) + 1) * (Nat.factorial k : ℂ) := by
      push_cast [Nat.factorial_succ]
      ring
    have hk1 : (k : ℂ) + 1 ≠ 0 := by
      exact_mod_cast Nat.succ_ne_zero k
    have hfk : (Nat.factorial k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [hfac]
    field_simp [hk1, hfk]
    simp [Nat.cast_add, Nat.cast_one]
    ring
  have hsum : HasDerivAt
      (fun x : ℝ ↦ ∑ k ∈ Finset.range (N + 2), ((x : ℂ) * Complex.I) ^ k / (Nat.factorial k : ℂ))
      (Complex.I * ∑ k ∈ Finset.range (N + 1), ((t : ℂ) * Complex.I) ^ k / (Nat.factorial k : ℂ))
      t := by
    have hrew : (fun x : ℝ ↦ ∑ k ∈ Finset.range (N + 2),
        ((x : ℂ) * Complex.I) ^ k / (Nat.factorial k : ℂ)) =
        fun x : ℝ ↦ 1 + ∑ k ∈ Finset.range (N + 1),
          ((x : ℂ) * Complex.I) ^ (k + 1) / (Nat.factorial (k + 1) : ℂ) := by
      ext x
      rw [Finset.sum_range_succ']
      simp [add_comm]
    rw [hrew]
    have hsum_deriv : HasDerivAt
        (fun x : ℝ ↦ ∑ k ∈ Finset.range (N + 1),
          ((x : ℂ) * Complex.I) ^ (k + 1) / (Nat.factorial (k + 1) : ℂ))
        (∑ k ∈ Finset.range (N + 1),
          Complex.I * (((t : ℂ) * Complex.I) ^ k / (Nat.factorial k : ℂ))) t :=
      HasDerivAt.fun_sum fun k _ ↦ hterm k
    convert (hasDerivAt_const t (1 : ℂ)).add hsum_deriv using 1
    rw [zero_add, Finset.mul_sum]
  change HasDerivAt
    (fun x : ℝ ↦ Complex.exp ((x : ℂ) * Complex.I) -
      ∑ k ∈ Finset.range (N + 2), ((x : ℂ) * Complex.I) ^ k / (Nat.factorial k : ℂ))
    (Complex.I * expMulITaylorRem N t) t
  convert hexp.sub hsum using 1
  simp [expMulITaylorRem, mul_sub]

private lemma continuous_expMulITaylorRem (N : ℕ) : Continuous (expMulITaylorRem N) := by
  unfold expMulITaylorRem
  refine ((Complex.continuous_ofReal.mul continuous_const).cexp).sub ?_
  exact continuous_finsetSum _ fun k _ ↦
    ((Complex.continuous_ofReal.mul continuous_const).pow k).div_const _

private lemma expMulITaylorRem_succ_eq_integral (N : ℕ) (s : ℝ) :
    expMulITaylorRem (N + 1) s = ∫ t in (0 : ℝ)..s, Complex.I * expMulITaylorRem N t := by
  have hint : IntervalIntegrable (fun t : ℝ ↦ Complex.I * expMulITaylorRem N t) volume 0 s :=
    (continuous_const.mul (continuous_expMulITaylorRem N)).intervalIntegrable 0 s
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_expMulITaylorRem_succ N t) hint
  rw [expMulITaylorRem_zero, sub_zero] at hftc
  exact hftc.symm

private lemma norm_expMulITaylorRem_step (N M : ℕ) (C : ℝ)
    (hN : ∀ t : ℝ, 0 ≤ t → ‖expMulITaylorRem N t‖ ≤ C * t ^ M / (Nat.factorial M : ℝ))
    (s : ℝ) (hs : 0 ≤ s) :
    ‖expMulITaylorRem (N + 1) s‖ ≤ C * s ^ (M + 1) / (Nat.factorial (M + 1) : ℝ) := by
  rw [expMulITaylorRem_succ_eq_integral]
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ ‖Complex.I * expMulITaylorRem N t‖) volume 0 s :=
    (continuous_const.mul (continuous_expMulITaylorRem N)).norm.intervalIntegrable 0 s
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ C * t ^ M / (Nat.factorial M : ℝ)) volume 0 s :=
    ((continuous_const.mul (continuous_pow M)).div_const _).intervalIntegrable 0 s
  calc
    ‖∫ t in (0 : ℝ)..s, Complex.I * expMulITaylorRem N t‖
      ≤ ∫ t in (0 : ℝ)..s, ‖Complex.I * expMulITaylorRem N t‖ :=
        intervalIntegral.norm_integral_le_integral_norm hs
    _ ≤ ∫ t in (0 : ℝ)..s, C * t ^ M / (Nat.factorial M : ℝ) := by
        refine intervalIntegral.integral_mono_on hs hint1 hint2 fun t ht ↦ ?_
        rw [norm_mul, Complex.norm_I, one_mul]
        exact hN t ht.1
    _ = C * s ^ (M + 1) / (Nat.factorial (M + 1) : ℝ) := by
        simp_rw [mul_div_assoc]
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_div, integral_pow,
          zero_pow (Nat.succ_ne_zero M), sub_zero]
        have hfac : (Nat.factorial (M + 1) : ℝ) = ((M : ℝ) + 1) * (Nat.factorial M : ℝ) := by
          push_cast [Nat.factorial_succ]
          ring
        rw [hfac]
        simp only [div_eq_mul_inv, mul_inv]
        ring

private lemma norm_expMulITaylorRem_le_two_mul_pow_div_factorial_nonneg (N : ℕ) :
    ∀ s : ℝ, 0 ≤ s → ‖expMulITaylorRem N s‖ ≤ 2 * s ^ N / (Nat.factorial N : ℝ) := by
  induction N with
  | zero =>
    intro s _
    have h1 : ‖Complex.exp ((s : ℂ) * Complex.I) - 1‖ ≤
        ‖Complex.exp ((s : ℂ) * Complex.I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    have h2 : ‖Complex.exp ((s : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I s
    simpa [expMulITaylorRem, h2] using h1.trans_eq (by norm_num)
  | succ N ih =>
    exact norm_expMulITaylorRem_step N N 2 ih

private lemma norm_expMulITaylorRem_le_pow_div_factorial_nonneg (N : ℕ) :
    ∀ s : ℝ, 0 ≤ s → ‖expMulITaylorRem N s‖ ≤ 1 * s ^ (N + 1) / (Nat.factorial (N + 1) : ℝ) := by
  induction N with
  | zero =>
    intro s hs
    have ht : ∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ Complex.exp ((x : ℂ) * Complex.I) - 1)
        (Complex.I * Complex.exp ((t : ℂ) * Complex.I)) t := by
      intro t
      have h0 : HasDerivAt (fun x : ℝ ↦ (x : ℂ) * Complex.I) Complex.I t := by
        simpa using ((hasDerivAt_id t).ofReal_comp).mul_const Complex.I
      simpa [mul_comm] using (h0.cexp).sub_const 1
    have hint : IntervalIntegrable
        (fun t : ℝ ↦ Complex.I * Complex.exp ((t : ℂ) * Complex.I)) volume 0 s :=
      (continuous_const.mul
        ((Complex.continuous_ofReal.mul continuous_const).cexp)).intervalIntegrable 0 s
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ ht t) hint
    have hval : Complex.exp ((s : ℂ) * Complex.I) - 1 =
        ∫ t in (0 : ℝ)..s, Complex.I * Complex.exp ((t : ℂ) * Complex.I) := by
      simpa using hftc.symm
    have hbound : ‖∫ t in (0 : ℝ)..s, Complex.I * Complex.exp ((t : ℂ) * Complex.I)‖ ≤
        (1 : ℝ) * |s - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun t _ ↦ ?_
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_exp_ofReal_mul_I]
    simpa [expMulITaylorRem, hval, abs_of_nonneg hs] using hbound
  | succ N ih =>
    exact norm_expMulITaylorRem_step N (N + 1) 1 ih

private lemma norm_expMulITaylorRem_symm (N : ℕ) (s : ℝ) :
    ‖expMulITaylorRem N s‖ = ‖expMulITaylorRem N (-s)‖ := by
  rw [expMulITaylorRem_neg, norm_star]

/-- First 1D exponential Taylor remainder bound:
`‖exp (i s) - ∑ k ≤ N, (i s)^k / k!‖ ≤ 2 |s|^N / N!`. -/
theorem norm_exp_mul_I_sub_taylorSum_le_two_mul_pow_div_factorial (N : ℕ) (s : ℝ) :
    ‖Complex.exp ((s : ℂ) * Complex.I) -
        ∑ k ∈ Finset.range (N + 1), ((s : ℂ) * Complex.I) ^ k / (Nat.factorial k : ℂ)‖ ≤
      2 * |s| ^ N / (Nat.factorial N : ℝ) := by
  change ‖expMulITaylorRem N s‖ ≤ 2 * |s| ^ N / (Nat.factorial N : ℝ)
  rcases le_total 0 s with hs | hs
  · simpa [abs_of_nonneg hs] using
      norm_expMulITaylorRem_le_two_mul_pow_div_factorial_nonneg N s hs
  · rw [norm_expMulITaylorRem_symm, abs_of_nonpos hs]
    exact norm_expMulITaylorRem_le_two_mul_pow_div_factorial_nonneg N (-s) (neg_nonneg.mpr hs)

/-- Second 1D exponential Taylor remainder bound:
`‖exp (i s) - ∑ k ≤ N, (i s)^k / k!‖ ≤ |s|^{N + 1} / (N + 1)!`. -/
theorem norm_exp_mul_I_sub_taylorSum_le_pow_div_factorial (N : ℕ) (s : ℝ) :
    ‖Complex.exp ((s : ℂ) * Complex.I) -
        ∑ k ∈ Finset.range (N + 1), ((s : ℂ) * Complex.I) ^ k / (Nat.factorial k : ℂ)‖ ≤
      |s| ^ (N + 1) / (Nat.factorial (N + 1) : ℝ) := by
  change ‖expMulITaylorRem N s‖ ≤ |s| ^ (N + 1) / (Nat.factorial (N + 1) : ℝ)
  rcases le_total 0 s with hs | hs
  · simpa [abs_of_nonneg hs] using
      norm_expMulITaylorRem_le_pow_div_factorial_nonneg N s hs
  · rw [norm_expMulITaylorRem_symm, abs_of_nonpos hs]
    simpa using
      norm_expMulITaylorRem_le_pow_div_factorial_nonneg N (-s) (neg_nonneg.mpr hs)

/-- Fractional-order 1D exponential Taylor remainder bound: for every `γ ≥ 0` and `s : ℝ`,
`‖exp (i s) - ∑ k ≤ ⌊γ⌋₊, (i s)^k / k!‖ ≤ 2 |s|^γ`. -/
theorem norm_exp_mul_I_sub_taylorSum_le {γ : ℝ} (hγ : 0 ≤ γ) (s : ℝ) :
    ‖Complex.exp ((s : ℂ) * Complex.I) -
        ∑ k ∈ Finset.range (⌊γ⌋₊ + 1), ((s : ℂ) * Complex.I) ^ k / (Nat.factorial k : ℂ)‖ ≤
      2 * |s| ^ γ := by
  set N : ℕ := ⌊γ⌋₊
  rcases le_total |s| 1 with hs1 | hs1
  · have hrem := norm_exp_mul_I_sub_taylorSum_le_pow_div_factorial N s
    have hfac : (1 : ℝ) ≤ (Nat.factorial (N + 1) : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos (N + 1))
    have hdiv : |s| ^ (N + 1) / (Nat.factorial (N + 1) : ℝ) ≤ |s| ^ (N + 1) :=
      div_le_self (pow_nonneg (abs_nonneg s) _) hfac
    by_cases hs0 : s = 0
    · subst hs0
      have hr0 : expMulITaylorRem N 0 = 0 := expMulITaylorRem_zero N
      change ‖expMulITaylorRem N 0‖ ≤ 2 * |0| ^ γ
      rw [hr0, norm_zero]
      positivity
    · have hs_pos : 0 < |s| := abs_pos.mpr hs0
      have hexp : γ ≤ ((N + 1 : ℕ) : ℝ) := by
        push_cast
        exact (Nat.lt_floor_add_one γ).le
      have hrpow : |s| ^ (N + 1) ≤ |s| ^ γ := by
        rw [← Real.rpow_natCast |s| (N + 1)]
        exact Real.rpow_le_rpow_of_exponent_ge hs_pos hs1 hexp
      have h2 : |s| ^ γ ≤ 2 * |s| ^ γ := le_mul_of_one_le_left (Real.rpow_nonneg (abs_nonneg s) _)
        (by norm_num)
      exact hrem.trans (hdiv.trans (hrpow.trans h2))
  · have hrem := norm_exp_mul_I_sub_taylorSum_le_two_mul_pow_div_factorial N s
    have hfac : (1 : ℝ) ≤ (Nat.factorial N : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos N)
    have hdiv : 2 * |s| ^ N / (Nat.factorial N : ℝ) ≤ 2 * |s| ^ N :=
      div_le_self (by positivity) hfac
    have hexp : (N : ℝ) ≤ γ := Nat.floor_le hγ
    have hrpow : |s| ^ N ≤ |s| ^ γ := by
      rw [← Real.rpow_natCast |s| N]
      exact Real.rpow_le_rpow_of_exponent_le hs1 hexp
    exact hrem.trans (hdiv.trans (mul_le_mul_of_nonneg_left hrpow (by norm_num)))

end ExpTaylorRemainder

section MomentRemainder

private lemma norm_exp_sub_taylorSum_le_two_mul_rpow {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {γ : ℝ} (hγ : 0 ≤ γ) (x ξ : E) :
    ‖Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) -
        ∑ k ∈ Finset.range (⌊γ⌋₊ + 1),
          (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) ^ k / (Nat.factorial k : ℂ)‖ ≤
      2 * (1 + ‖x‖) ^ γ * ‖ξ‖ ^ γ := by
  have hrem := norm_exp_mul_I_sub_taylorSum_le hγ (-⟪x, ξ⟫_ℝ)
  have hcast : ((-⟪x, ξ⟫_ℝ : ℝ) : ℂ) = -(⟪x, ξ⟫_ℝ : ℂ) := Complex.ofReal_neg _
  rw [hcast, abs_neg] at hrem
  have hcs : |⟪x, ξ⟫_ℝ| ^ γ ≤ (1 + ‖x‖) ^ γ * ‖ξ‖ ^ γ := by
    calc
      |⟪x, ξ⟫_ℝ| ^ γ ≤ ((1 + ‖x‖) * ‖ξ‖) ^ γ :=
        Real.rpow_le_rpow (abs_nonneg _)
          ((abs_real_inner_le_norm x ξ).trans
            (mul_le_mul_of_nonneg_right (by linarith [norm_nonneg x]) (norm_nonneg ξ))) hγ
      _ = (1 + ‖x‖) ^ γ * ‖ξ‖ ^ γ :=
        Real.mul_rpow (by linarith [norm_nonneg x]) (norm_nonneg ξ)
  calc
    _ ≤ 2 * |⟪x, ξ⟫_ℝ| ^ γ := hrem
    _ ≤ 2 * ((1 + ‖x‖) ^ γ * ‖ξ‖ ^ γ) := mul_le_mul_of_nonneg_left hcs (by norm_num)
    _ = 2 * (1 + ‖x‖) ^ γ * ‖ξ‖ ^ γ := by ring

section CoordinateFreeRemainder

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup H] [NormedSpace ℂ H]

private lemma integrable_taylorSum_smul {f : E → H}
    (hf_meas : AEStronglyMeasurable f volume) {γ : ℝ} {N : ℕ}
    (hN : (N : ℝ) ≤ γ) (hf : Integrable (fun x : E ↦ (1 + ‖x‖) ^ γ * ‖f x‖)) (ξ : E) :
    Integrable (fun x : E ↦
      (∑ k ∈ Finset.range (N + 1),
        (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) ^ k / (Nat.factorial k : ℂ)) • f x) := by
  have hfun : (fun x : E ↦ (∑ k ∈ Finset.range (N + 1),
      (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) ^ k / (Nat.factorial k : ℂ)) • f x) =
      fun x : E ↦ ∑ k ∈ Finset.range (N + 1),
        ((-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) ^ k / (Nat.factorial k : ℂ)) • f x := by
    ext x
    rw [Finset.sum_smul]
  rw [hfun]
  refine integrable_finsetSum _ fun k hk ↦ ?_
  have hk_le : (k : ℝ) ≤ γ :=
    (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).trans hN
  exact integrable_neg_inner_I_pow_div_factorial_smul hf_meas hk_le hf ξ

/-- Integral representation of the difference `bochnerFourier f ξ - bochnerFourierTaylorPoly N f ξ`
whenever `(1 + ‖x‖)^γ * ‖f x‖` is integrable with `(N : ℝ) ≤ γ`. -/
theorem bochnerFourier_sub_bochnerFourierTaylorPoly_eq {f : E → H}
    (hf_meas : AEStronglyMeasurable f volume) {γ : ℝ} (hγ : 0 ≤ γ) {N : ℕ}
    (hN : (N : ℝ) ≤ γ) (hf : Integrable (fun x : E ↦ (1 + ‖x‖) ^ γ * ‖f x‖)) (ξ : E) :
    bochnerFourier f ξ - bochnerFourierTaylorPoly N f ξ =
      ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) •
        ∫ x : E,
          (Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) -
            ∑ k ∈ Finset.range (N + 1),
              (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) ^ k / (Nat.factorial k : ℂ)) • f x := by
  have hint_exp : Integrable (fun x : E ↦ Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) • f x) :=
    integrable_exp_neg_inner_I_smul hf_meas hγ hf ξ
  have hint_term : ∀ k ∈ Finset.range (N + 1),
      Integrable (fun x : E ↦
        ((-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) ^ k / (Nat.factorial k : ℂ)) • f x) := by
    intro k hk
    have hk_le : (k : ℝ) ≤ γ :=
      (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).trans hN
    exact integrable_neg_inner_I_pow_div_factorial_smul hf_meas hk_le hf ξ
  have hint_sum := integrable_taylorSum_smul hf_meas hN hf ξ
  rw [bochnerFourier_def, bochnerFourierTaylorPoly_apply]
  simp_rw [bochnerFourierTaylorTerm_apply]
  rw [← Finset.smul_sum, ← integral_finsetSum _ hint_term]
  have hsum_eq : (∫ x : E, ∑ k ∈ Finset.range (N + 1),
      ((-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) ^ k / (Nat.factorial k : ℂ)) • f x) =
      ∫ x : E, (∑ k ∈ Finset.range (N + 1),
        (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) ^ k / (Nat.factorial k : ℂ)) • f x := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [Finset.sum_smul]
  rw [hsum_eq, ← smul_sub, ← integral_sub hint_exp hint_sum]
  congr 1
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [sub_smul]

/-- **Coordinate-Free Fourier–Taylor Moment Remainder Estimate**: if `f : E → H` is a.e. strongly
measurable with finite `(1 + ‖x‖)^γ`-moment (`γ ≥ 0`), then for all `ξ : E`,
`‖bochnerFourier f ξ - bochnerFourierTaylorPoly ⌊γ⌋₊ f ξ‖ ≤`
`2 (2π)^{-d/2} ‖ξ‖^γ ∫ (1 + ‖x‖)^γ ‖f x‖`. -/
theorem norm_bochnerFourier_sub_bochnerFourierTaylorPoly_le {f : E → H}
    (hf_meas : AEStronglyMeasurable f volume) {γ : ℝ} (hγ : 0 ≤ γ)
    (hf : Integrable (fun x : E ↦ (1 + ‖x‖) ^ γ * ‖f x‖)) (ξ : E) :
    ‖bochnerFourier f ξ - bochnerFourierTaylorPoly ⌊γ⌋₊ f ξ‖ ≤
      2 * (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) * ‖ξ‖ ^ γ *
        ∫ x : E, (1 + ‖x‖) ^ γ * ‖f x‖ := by
  rw [bochnerFourier_sub_bochnerFourierTaylorPoly_eq hf_meas hγ (Nat.floor_le hγ) hf ξ, norm_smul]
  have hpi_nonneg : 0 ≤ (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) := by positivity
  rw [Real.norm_of_nonneg hpi_nonneg]
  have hint_norm : ‖∫ x : E,
      (Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) -
        ∑ k ∈ Finset.range (⌊γ⌋₊ + 1),
          (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) ^ k / (Nat.factorial k : ℂ)) • f x‖ ≤
      ∫ x : E, 2 * ‖ξ‖ ^ γ * ((1 + ‖x‖) ^ γ * ‖f x‖) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    have hint1 : Integrable (fun x : E ↦
        ‖(Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) -
          ∑ k ∈ Finset.range (⌊γ⌋₊ + 1),
            (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) ^ k / (Nat.factorial k : ℂ)) • f x‖) := by
      have hint_exp := integrable_exp_neg_inner_I_smul hf_meas hγ hf ξ
      have hint_sum := integrable_taylorSum_smul hf_meas (Nat.floor_le hγ) hf ξ
      refine (hint_exp.sub hint_sum).norm.congr (.of_forall fun x ↦ ?_)
      simp only [Pi.sub_apply, sub_smul]
    refine integral_mono hint1 (hf.const_mul (2 * ‖ξ‖ ^ γ)) fun x ↦ ?_
    rw [norm_smul]
    have hprod := norm_exp_sub_taylorSum_le_two_mul_rpow hγ x ξ
    exact (mul_le_mul_of_nonneg_right hprod (norm_nonneg (f x))).trans_eq (by ring)
  rw [integral_const_mul] at hint_norm
  calc
    (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        ‖∫ x : E,
          (Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) -
            ∑ k ∈ Finset.range (⌊γ⌋₊ + 1),
              (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) ^ k / (Nat.factorial k : ℂ)) • f x‖
      ≤ (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          (2 * ‖ξ‖ ^ γ * ∫ x : E, (1 + ‖x‖) ^ γ * ‖f x‖) :=
        mul_le_mul_of_nonneg_left hint_norm hpi_nonneg
    _ = 2 * (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) * ‖ξ‖ ^ γ *
          ∫ x : E, (1 + ‖x‖) ^ γ * ‖f x‖ := by ring

/-- **Little-o Vanishing of the Fourier–Taylor Remainder**: under the same finite-moment
hypothesis, `‖bochnerFourier f ξ - bochnerFourierTaylorPoly ⌊γ⌋₊ f ξ‖ / ‖ξ‖^γ → 0` as
`ξ → 0` (`ξ ≠ 0`). -/
theorem tendsto_norm_bochnerFourier_sub_bochnerFourierTaylorPoly_div_norm_rpow {f : E → H}
    (hf_meas : AEStronglyMeasurable f volume) {γ : ℝ} (hγ : 0 ≤ γ)
    (hf : Integrable (fun x : E ↦ (1 + ‖x‖) ^ γ * ‖f x‖)) :
    Tendsto
      (fun ξ : E ↦ ‖bochnerFourier f ξ - bochnerFourierTaylorPoly ⌊γ⌋₊ f ξ‖ / ‖ξ‖ ^ γ)
      (nhdsWithin 0 {0}ᶜ) (𝓝 0) := by
  set N : ℕ := ⌊γ⌋₊
  let F : E → E → ℝ := fun ξ x ↦
    (‖Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) -
        ∑ k ∈ Finset.range (N + 1),
          (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) ^ k / (Nat.factorial k : ℂ)‖ /
      ‖ξ‖ ^ γ) * ‖f x‖
  have hF_meas_all : ∀ ξ : E, AEStronglyMeasurable (F ξ) volume := by
    intro ξ
    have hcont : Continuous (fun x : E ↦
        ‖Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) -
          ∑ k ∈ Finset.range (N + 1),
            (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) ^ k / (Nat.factorial k : ℂ)‖ / ‖ξ‖ ^ γ) := by
      refine Continuous.div_const (Continuous.norm ?_) _
      have hin : Continuous (fun x : E ↦ -(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) :=
        (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).neg.mul
          continuous_const
      exact hin.cexp.sub (continuous_finsetSum _ fun k _ ↦ (hin.pow k).div_const _)
    exact hcont.aestronglyMeasurable.mul hf_meas.norm
  have hF_bound_all : ∀ ξ : E, ξ ≠ 0 → ∀ x : E, ‖F ξ x‖ ≤ 2 * ((1 + ‖x‖) ^ γ * ‖f x‖) := by
    intro ξ hξ x
    have hξ_pos : 0 < ‖ξ‖ ^ γ := Real.rpow_pos_of_pos (norm_pos_iff.mpr hξ) γ
    have hnn : 0 ≤ F ξ x := by
      dsimp only [F]
      positivity
    rw [Real.norm_of_nonneg hnn]
    have hprod := norm_exp_sub_taylorSum_le_two_mul_rpow hγ x ξ
    have hdiv : ‖Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) -
        ∑ k ∈ Finset.range (N + 1),
          (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) ^ k / (Nat.factorial k : ℂ)‖ / ‖ξ‖ ^ γ ≤
        2 * (1 + ‖x‖) ^ γ := by
      rw [div_le_iff₀ hξ_pos]
      exact hprod
    exact (mul_le_mul_of_nonneg_right hdiv (norm_nonneg (f x))).trans_eq (by ring)
  have hF_lim : ∀ᵐ x ∂volume, Tendsto (fun ξ : E ↦ F ξ x) (nhdsWithin 0 {0}ᶜ) (𝓝 0) := by
    refine .of_forall fun x ↦ ?_
    have hexp_pos : 0 < ((N + 1 : ℕ) : ℝ) - γ := by
      have hlt := Nat.lt_floor_add_one γ
      push_cast
      linarith
    have hrpow_tendsto : Tendsto (fun ξ : E ↦ ‖ξ‖ ^ (((N + 1 : ℕ) : ℝ) - γ))
        (nhdsWithin 0 {0}ᶜ) (𝓝 0) := by
      have hnorm : Tendsto (fun ξ : E ↦ ‖ξ‖) (nhdsWithin 0 {0}ᶜ) (𝓝 0) :=
        (continuous_norm.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans_eq (by simp)
      have hcont_rpow : ContinuousAt (fun r : ℝ ↦ r ^ (((N + 1 : ℕ) : ℝ) - γ)) 0 :=
        continuousAt_rpow_const _ _ (Or.inr hexp_pos.le)
      have h0 : (0 : ℝ) ^ (((N + 1 : ℕ) : ℝ) - γ) = 0 := Real.zero_rpow hexp_pos.ne'
      exact h0 ▸ hcont_rpow.tendsto.comp hnorm
    have hC_tendsto : Tendsto
        (fun ξ : E ↦ (‖x‖ ^ (N + 1) * ‖f x‖ / (Nat.factorial (N + 1) : ℝ)) *
          ‖ξ‖ ^ (((N + 1 : ℕ) : ℝ) - γ))
        (nhdsWithin 0 {0}ᶜ) (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hrpow_tendsto
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hC_tendsto
      (.of_forall fun ξ ↦ by dsimp only [F]; positivity) ?_
    filter_upwards [self_mem_nhdsWithin] with ξ (hξ : ξ ≠ 0)
    have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    have hrem := norm_exp_mul_I_sub_taylorSum_le_pow_div_factorial N (-⟪x, ξ⟫_ℝ)
    have hcast : ((-⟪x, ξ⟫_ℝ : ℝ) : ℂ) = -(⟪x, ξ⟫_ℝ : ℂ) := Complex.ofReal_neg _
    rw [hcast, abs_neg] at hrem
    have hcs : |⟪x, ξ⟫_ℝ| ^ (N + 1) ≤ ‖x‖ ^ (N + 1) * ‖ξ‖ ^ (N + 1) := by
      calc
        |⟪x, ξ⟫_ℝ| ^ (N + 1) ≤ (‖x‖ * ‖ξ‖) ^ (N + 1) :=
          pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x ξ) (N + 1)
        _ = ‖x‖ ^ (N + 1) * ‖ξ‖ ^ (N + 1) := mul_pow _ _ _
    have hrpow_div : ‖ξ‖ ^ (N + 1) / ‖ξ‖ ^ γ = ‖ξ‖ ^ (((N + 1 : ℕ) : ℝ) - γ) := by
      rw [← Real.rpow_natCast ‖ξ‖ (N + 1), Real.rpow_sub hξ_pos]
    calc
      F ξ x ≤ (‖x‖ ^ (N + 1) * ‖ξ‖ ^ (N + 1) / (Nat.factorial (N + 1) : ℝ) / ‖ξ‖ ^ γ) *
          ‖f x‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        refine div_le_div_of_nonneg_right (hrem.trans ?_) (Real.rpow_nonneg (norm_nonneg ξ) _)
        exact div_le_div_of_nonneg_right hcs (by positivity)
      _ = (‖x‖ ^ (N + 1) * ‖f x‖ / (Nat.factorial (N + 1) : ℝ)) *
          (‖ξ‖ ^ (N + 1) / ‖ξ‖ ^ γ) := by ring
      _ = (‖x‖ ^ (N + 1) * ‖f x‖ / (Nat.factorial (N + 1) : ℝ)) *
          ‖ξ‖ ^ (((N + 1 : ℕ) : ℝ) - γ) := by rw [hrpow_div]
  have hdct : Tendsto (fun ξ : E ↦ ∫ x : E, F ξ x) (nhdsWithin 0 {0}ᶜ) (𝓝 0) := by
    have h0 : ∫ _ : E, (0 : ℝ) = 0 := integral_zero E ℝ
    rw [← h0]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x : E ↦ 2 * ((1 + ‖x‖) ^ γ * ‖f x‖)) (.of_forall hF_meas_all) ?_ (hf.const_mul 2)
      hF_lim
    filter_upwards [self_mem_nhdsWithin] with ξ (hξ : ξ ≠ 0)
    exact .of_forall (hF_bound_all ξ hξ)
  have hscaled : Tendsto
      (fun ξ : E ↦ ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2)) * ∫ x : E, F ξ x)
      (nhdsWithin 0 {0}ᶜ) (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hdct
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hscaled
    (.of_forall fun ξ ↦ div_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg ξ) _)) ?_
  filter_upwards [self_mem_nhdsWithin] with ξ (hξ : ξ ≠ 0)
  have hξ_pos : 0 < ‖ξ‖ ^ γ := Real.rpow_pos_of_pos (norm_pos_iff.mpr hξ) γ
  have hpi_nonneg : 0 ≤ (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) := by positivity
  rw [bochnerFourier_sub_bochnerFourierTaylorPoly_eq hf_meas hγ (Nat.floor_le hγ) hf ξ, norm_smul,
    Real.norm_of_nonneg hpi_nonneg, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hpi_nonneg
  rw [div_le_iff₀ hξ_pos]
  calc
    ‖∫ x : E,
        (Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) -
          ∑ k ∈ Finset.range (N + 1),
            (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) ^ k / (Nat.factorial k : ℂ)) • f x‖
      ≤ ∫ x : E,
          ‖(Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) -
            ∑ k ∈ Finset.range (N + 1),
              (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) ^ k / (Nat.factorial k : ℂ)) • f x‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ x : E, F ξ x * ‖ξ‖ ^ γ := by
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        dsimp only [F]
        rw [norm_smul, div_mul_eq_mul_div, div_mul_cancel₀ _ hξ_pos.ne']
    _ = (∫ x : E, F ξ x) * ‖ξ‖ ^ γ := integral_mul_const _ _

end CoordinateFreeRemainder

section EuclideanRemainder

/-- **Euclidean Multi-Index Moment Remainder Estimate**: on `EuclideanSpace ℝ (Fin n)`, for any
a.e. strongly measurable `f` with finite `(1 + ‖x‖)^γ`-moment (`γ ≥ 0`),
`‖bochnerFourier f ξ - ∑ |α| ≤ ⌊γ⌋₊, M_α(f) (iξ)^α‖ ≤ 2 (2π)^{-n/2} ‖ξ‖^γ ∫ (1 + ‖x‖)^γ ‖f x‖`. -/
theorem norm_bochnerFourier_sub_multiMoment_le {n : ℕ} {γ : ℝ} (hγ : 0 ≤ γ)
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf_meas : AEStronglyMeasurable f volume)
    (hf : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖x‖) ^ γ * ‖f x‖))
    (ξ : EuclideanSpace ℝ (Fin n)) :
    ‖bochnerFourier f ξ -
        ∑ α ∈ multiIndexLe n ⌊γ⌋₊,
          bochnerFourierMultiMoment n α f * ∏ j : Fin n, (Complex.I * (ξ j : ℂ)) ^ α j‖ ≤
      2 * (2 * Real.pi) ^ (-(n : ℝ) / 2) * ‖ξ‖ ^ γ *
        ∫ x : EuclideanSpace ℝ (Fin n), (1 + ‖x‖) ^ γ * ‖f x‖ := by
  have hpoly := bochnerFourierTaylorPoly_euclidean_eq_sum hf_meas
    (hf.one_add_norm_rpow_mul_norm_mono (Nat.floor_le hγ)) ξ
  rw [← hpoly]
  simpa [finrank_euclideanSpace_fin] using
    norm_bochnerFourier_sub_bochnerFourierTaylorPoly_le hf_meas hγ hf ξ

end EuclideanRemainder

end MomentRemainder

section Witnesses

section GaussianWitness

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Every Gaussian vector `x ↦ exp (-x^2 / 2) • v` on `ℝ` has finite `(1 + |x|)^γ`-moment for
every `γ ≥ 0`. -/
theorem integrable_one_add_norm_rpow_gaussian_real (v : H) {γ : ℝ} (hγ : 0 ≤ γ) :
    Integrable (fun x : ℝ ↦ (1 + ‖x‖) ^ γ * ‖Real.exp (-(x ^ 2) / 2) • v‖) := by
  have hbase : Integrable (fun x : ℝ ↦
      Real.exp (γ ^ 2) * ‖v‖ * Real.exp (-(1 / 4 : ℝ) * x ^ 2)) :=
    (integrable_exp_neg_mul_sq (by norm_num)).const_mul _
  have hcont : Continuous (fun x : ℝ ↦ (1 + ‖x‖) ^ γ * ‖Real.exp (-(x ^ 2) / 2) • v‖) := by
    have hpos : ∀ x : ℝ, (1 : ℝ) + ‖x‖ ≠ 0 := fun x ↦ by linarith [norm_nonneg x]
    have h1 : Continuous (fun x : ℝ ↦ (1 + ‖x‖) ^ γ) :=
      (continuous_const.add continuous_norm).rpow_const fun x ↦ Or.inl (hpos x)
    have h2 : Continuous (fun x : ℝ ↦ ‖Real.exp (-(x ^ 2) / 2) • v‖) := by
      have hsm : Continuous (fun x : ℝ ↦ Real.exp (-(x ^ 2) / 2) • v) := by fun_prop
      exact hsm.norm
    exact h1.mul h2
  refine hbase.mono' hcont.aestronglyMeasurable (.of_forall fun x ↦ ?_)
  have hnn : 0 ≤ (1 + ‖x‖) ^ γ * ‖Real.exp (-(x ^ 2) / 2) • v‖ :=
    mul_nonneg (Real.rpow_nonneg (by linarith [norm_nonneg x]) _) (norm_nonneg _)
  rw [Real.norm_of_nonneg hnn, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_eq_abs]
  have hexp_bound : (1 + |x|) ^ γ ≤ Real.exp (|x| * γ) := by
    have h1 : 1 + |x| ≤ Real.exp |x| := by linarith [Real.add_one_le_exp |x|]
    have h2 : (1 + |x|) ^ γ ≤ (Real.exp |x|) ^ γ :=
      Real.rpow_le_rpow (by linarith [abs_nonneg x]) h1 hγ
    refine h2.trans_eq ?_
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  have hquad : |x| * γ ≤ x ^ 2 / 4 + γ ^ 2 := by
    have hsq : 0 ≤ (|x| / 2 - γ) ^ 2 := sq_nonneg _
    have hx2 : |x| ^ 2 = x ^ 2 := sq_abs x
    linarith
  calc
    (1 + |x|) ^ γ * (Real.exp (-(x ^ 2) / 2) * ‖v‖)
      ≤ Real.exp (|x| * γ) * (Real.exp (-(x ^ 2) / 2) * ‖v‖) :=
        mul_le_mul_of_nonneg_right hexp_bound (by positivity)
    _ ≤ Real.exp (x ^ 2 / 4 + γ ^ 2) * (Real.exp (-(x ^ 2) / 2) * ‖v‖) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hquad) (by positivity)
    _ = Real.exp (γ ^ 2) * ‖v‖ * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by
        rw [Real.exp_add, mul_assoc, mul_comm (Real.exp (γ ^ 2)) (Real.exp (-(x ^ 2) / 2) * ‖v‖)]
        have hexp_mul : Real.exp (x ^ 2 / 4) * Real.exp (-(x ^ 2) / 2) =
            Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by
          rw [← Real.exp_add]
          congr 1
          ring
        calc
          Real.exp (x ^ 2 / 4) * (Real.exp (-(x ^ 2) / 2) * ‖v‖ * Real.exp (γ ^ 2))
            = Real.exp (γ ^ 2) * ‖v‖ * (Real.exp (x ^ 2 / 4) * Real.exp (-(x ^ 2) / 2)) := by ring
          _ = Real.exp (γ ^ 2) * ‖v‖ * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by rw [hexp_mul]

/-- **Gaussian degree-0 Taylor witness**: for every `v : H` and `ξ : ℝ`, the degree-0
Fourier–Taylor polynomial of `x ↦ exp (-x^2 / 2) • v` equals `v` (`= 1 • v`). -/
theorem bochnerFourierTaylorPoly_zero_gaussian_real [CompleteSpace H] (v : H) (ξ : ℝ) :
    bochnerFourierTaylorPoly 0 (fun x : ℝ ↦ Real.exp (-(x ^ 2) / 2) • v) ξ = v := by
  have hterm : bochnerFourierTaylorPoly 0 (fun x : ℝ ↦ Real.exp (-(x ^ 2) / 2) • v) ξ =
      bochnerFourier (fun x : ℝ ↦ Real.exp (-(x ^ 2) / 2) • v) 0 := by
    rw [bochnerFourierTaylorPoly_zero_deg, bochnerFourierTaylorTerm_apply, bochnerFourier_apply]
    simp
  rw [hterm, bochnerFourier_gaussian_real v 0]
  simp

/-- Positivity of the Gaussian remainder bound whenever `v ≠ 0`, `γ ≥ 0`, and `ξ ≠ 0`. -/
theorem gaussian_real_remainder_bound_pos {v : H} (hv : v ≠ 0) {γ : ℝ} (hγ : 0 ≤ γ)
    {ξ : ℝ} (hξ : ξ ≠ 0) :
    0 < 2 * (2 * Real.pi) ^ (-(Module.finrank ℝ ℝ : ℝ) / 2) * ‖ξ‖ ^ γ *
      ∫ x : ℝ, (1 + ‖x‖) ^ γ * ‖Real.exp (-(x ^ 2) / 2) • v‖ := by
  have hint := integrable_one_add_norm_rpow_gaussian_real v hγ
  have hsupp : Function.support (fun x : ℝ ↦ (1 + ‖x‖) ^ γ * ‖Real.exp (-(x ^ 2) / 2) • v‖) =
      Set.univ := by
    ext x
    simp only [Function.mem_support, ne_eq, Set.mem_univ, iff_true]
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hpos1 : 0 < (1 + ‖x‖) ^ γ := Real.rpow_pos_of_pos (by linarith [norm_nonneg x]) _
    have hpos2 : 0 < ‖Real.exp (-(x ^ 2) / 2) • v‖ := by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact mul_pos (Real.exp_pos _) hv_pos
    exact (mul_pos hpos1 hpos2).ne'
  have hint_pos : 0 < ∫ x : ℝ, (1 + ‖x‖) ^ γ * ‖Real.exp (-(x ^ 2) / 2) • v‖ := by
    rw [integral_pos_iff_support_of_nonneg
      (fun x ↦ mul_nonneg (Real.rpow_nonneg (by linarith [norm_nonneg x]) _) (norm_nonneg _)) hint,
      hsupp]
    simp
  have hξ_pos : 0 < ‖ξ‖ ^ γ := Real.rpow_pos_of_pos (norm_pos_iff.mpr hξ) γ
  have hpi_pos : 0 < (2 * Real.pi) ^ (-(Module.finrank ℝ ℝ : ℝ) / 2) := by positivity
  positivity

/-- For `v ≠ 0` and `ξ ≠ 0`, the degree-0 Gaussian Fourier–Taylor remainder is strictly nonzero. -/
theorem bochnerFourier_gaussian_real_sub_taylorPoly_zero_ne_zero [CompleteSpace H]
    {v : H} (hv : v ≠ 0) {ξ : ℝ} (hξ : ξ ≠ 0) :
    bochnerFourier (fun x : ℝ ↦ Real.exp (-(x ^ 2) / 2) • v) ξ -
      bochnerFourierTaylorPoly 0 (fun x : ℝ ↦ Real.exp (-(x ^ 2) / 2) • v) ξ ≠ 0 := by
  rw [bochnerFourier_gaussian_real, bochnerFourierTaylorPoly_zero_gaussian_real,
    show Real.exp (-(ξ ^ 2) / 2) • v - v = (Real.exp (-(ξ ^ 2) / 2) - 1) • v by
      rw [sub_smul, one_smul]]
  refine smul_ne_zero ?_ hv
  have hlt : -(ξ ^ 2) / 2 < 0 := by
    have hsq : 0 < ξ ^ 2 := sq_pos_of_ne_zero hξ
    linarith
  have hexp : Real.exp (-(ξ ^ 2) / 2) < 1 := Real.exp_lt_one_iff.mpr hlt
  linarith

end GaussianWitness

section Sharpness

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- **Sharpness counterexample**: for every nontrivial real normed space `H`, there exists
`f ∈ L¹(ℝ; H)` (`γ = 0`) that fails `(1 + ‖x‖)^1`-weighted integrability (`γ = 1`), witnessed by
`x ↦ 1_{(1, ∞)}(x) * x^{-3/2} • v`. -/
theorem exists_integrable_not_integrable_one_add_norm_rpow_one [Nontrivial H] :
    ∃ f : ℝ → H, Integrable f volume ∧
      ¬ Integrable (fun x : ℝ ↦ (1 + ‖x‖) ^ (1 : ℝ) * ‖f x‖) volume := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  let s : Set ℝ := Set.Ioi (1 : ℝ)
  let f : ℝ → H := s.indicator fun x : ℝ ↦ (x ^ (-(3 / 2 : ℝ))) • v
  refine ⟨f, ?_, ?_⟩
  · have hint : IntegrableOn (fun x : ℝ ↦ x ^ (-(3 / 2 : ℝ))) s volume :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
    exact IntegrableOn.integrable_indicator (hint.smul_const v) measurableSet_Ioi
  · intro hf1
    have hnorm_v : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hon : IntegrableOn (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) s volume := by
      refine (hf1.integrableOn.const_mul ‖v‖⁻¹).mono' ?_ ?_
      · exact (measurable_id.pow_const _).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hx1 : 1 < x := Set.mem_Ioi.mp hx
        have hx0 : 0 < x := zero_lt_one.trans hx1
        have hfx : f x = (x ^ (-(3 / 2 : ℝ))) • v := Set.indicator_of_mem hx _
        rw [Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _), Real.norm_of_nonneg (by positivity),
          hfx, Real.rpow_one, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)]
        have hrpow : x ^ (-(1 / 2 : ℝ)) = x * x ^ (-(3 / 2 : ℝ)) := by
          rw [show (-(1 / 2 : ℝ)) = 1 + (-(3 / 2 : ℝ)) by norm_num, Real.rpow_add hx0,
            Real.rpow_one]
        calc
          x ^ (-(1 / 2 : ℝ)) = x * x ^ (-(3 / 2 : ℝ)) := hrpow
          _ ≤ (1 + x) * x ^ (-(3 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hx0.le _)
          _ = ‖v‖⁻¹ * ((1 + x) * (x ^ (-(3 / 2 : ℝ)) * ‖v‖)) := by
              field_simp [hnorm_v.ne']
    exact not_integrableOn_Ioi_rpow_of_neg_one_le (by norm_num : (-1 : ℝ) ≤ -(1 / 2 : ℝ)) hon

end Sharpness

end Witnesses

end MeasureTheory
