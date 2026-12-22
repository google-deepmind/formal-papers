module

public import PaperLib.NumericalAnalysis.Approximation.BernsteinEllipse
public import PaperLib.NumericalAnalysis.NeuralNetwork.ReluArithmetic
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

/-!
# Bernstein-Ellipse Analytic Approximation by Deep ReLU Networks

This module connects complex-analytic Chebyshev approximation on scaled open Bernstein ellipses
with deep ReLU neural network architectures (`NeuralNetwork.ANN`) to establish polylogarithmic-depth
uniform approximation rates for real-analytic functions on symmetric intervals `[-M, M]`:

1. **Hidden neuron count (`NeuralNetwork.ANN.neuronCount`)**: total hidden width
   `Φ.hiddenDim.sum = ∑ k ∈ Finset.Ico 1 Φ.length, Φ.dimAt k`, its vanishing on single-layer
   networks, additivity under serial composition, invariance under `prependComp` and `scalarMul`,
   and upper bounds `Φ.hiddenLength * Φ.maxHiddenWidth` and `Φ.length * Φ.maxHiddenWidth`.
2. **Scaled open Bernstein ellipses, Schwarz holomorphic decomposition, and rescaled Chebyshev
   rates**: `Complex.scaledBernsteinEllipse M ρ`, its Cartesian inequality, openness, conjugation
   symmetry, real-interval inclusion, complex-exponential modulus bound, the Schwarz holomorphic
   real/imaginary parts `Complex.schwarzRePart` and `Complex.schwarzImPart`, and rescaled degree-`n`
   Chebyshev polynomial approximation
   `Polynomial.Chebyshev.exists_chebyshev_poly_approx_scaledBernsteinEllipse` on `[-M, M]`.
3. **Clipped Chebyshev recurrence and deep ReLU analytic approximation**: the bounded-width (`≤ 20`)
   clipped Chebyshev series network `NeuralNetwork.ANN.chebyshevSeriesRelu` with `3^k` recurrence
   stability on `[-1, 1]`, yielding polylogarithmic-depth ReLU uniform approximation
   `NeuralNetwork.exists_ann_analytic_scaledBernsteinEllipse` on `[-M, M]`.

## Main declarations

* Hidden neuron count (`NeuralNetwork.ANN`):
  `neuronCount`, `neuronCount_def`, `neuronCount_single`, `neuronCount_eq_sum_Ico`,
  `neuronCount_le_hiddenLength_mul_maxHiddenWidth`, `neuronCount_le_length_mul_maxHiddenWidth`,
  `neuronCount_comp`, `neuronCount_prependComp`, `maxHiddenWidth_prependComp`,
  `neuronCount_scalarMul`, `neuronCount_idRelu`.
* Scaled Bernstein ellipses & Schwarz decomposition (`Complex`, `Polynomial.Chebyshev`):
  `scaledBernsteinEllipse`, `scaledBernsteinEllipse_def`, `scaledBernsteinEllipse_one`,
  `zero_mem_scaledBernsteinEllipse`, `mem_scaledBernsteinEllipse_iff`,
  `isOpen_scaledBernsteinEllipse`, `conj_mem_scaledBernsteinEllipse`,
  `ofReal_Icc_subset_scaledBernsteinEllipse`, `norm_exp_mul_I_le_of_mem_scaledBernsteinEllipse`,
  `schwarzRePart`, `schwarzRePart_def`, `schwarzImPart`, `schwarzImPart_def`,
  `schwarzRePart_ofReal`, `schwarzImPart_ofReal`, `schwarzRePart_add_mul_I_schwarzImPart`,
  `differentiableOn_schwarzRePart_scaledBernsteinEllipse`,
  `differentiableOn_schwarzImPart_scaledBernsteinEllipse`,
  `norm_schwarzRePart_le_of_scaledBernsteinEllipse`,
  `norm_schwarzImPart_le_of_scaledBernsteinEllipse`,
  `exists_chebyshev_poly_approx_scaledBernsteinEllipse`.
* Analytic ReLU approximation (`NeuralNetwork.ANN`, `NeuralNetwork`):
  `chebyshevSeriesRelu`, `inDim_chebyshevSeriesRelu`, `outDim_chebyshevSeriesRelu`,
  `length_chebyshevSeriesRelu_le`, `maxHiddenWidth_chebyshevSeriesRelu_le`,
  `neuronCount_chebyshevSeriesRelu_le`, `abs_realizeAt_chebyshevSeriesRelu_sub_le`,
  `chebyshevSeriesRelu_zero_exact`, `chebyshevSeriesRelu_one_exact`,
  `exists_ann_analytic_scaledBernsteinEllipse`.

## References

* Ido Ben-Shaul, Tomer Galanti, Shai Dekel, *Exploring the Approximation Capabilities of
  Multiplicative Neural Networks for Smooth Functions*, arXiv:2301.04605 (2023) (source licensed
  under CC BY 4.0).
-/

public section

open scoped Polynomial ENNReal Topology RealInnerProductSpace

/-! ### 1. Hidden Neuron Count of Feedforward Networks -/

namespace NeuralNetwork.ANN

/-- Total number of hidden neurons `∑_{k=1}^{L-1} l_k` across all hidden layers of an `ANN`. -/
def neuronCount (Φ : ANN) : ℕ :=
  Φ.hiddenDim.sum

/-- Definitional unfolding of `NeuralNetwork.ANN.neuronCount` as `Φ.hiddenDim.sum`. -/
lemma neuronCount_def (Φ : ANN) : Φ.neuronCount = Φ.hiddenDim.sum := by
  unfold neuronCount; rfl

@[simp, grind =]
lemma neuronCount_single {m n : ℕ} (L : AffineLayer m n) : (single L).neuronCount = 0 := by
  simp [neuronCount_def]

private lemma chain_hiddenDim_sum_eq_sum_Ico :
    ∀ {m n : ℕ} (c : ANNChain m n),
      c.hiddenDim.sum = ∑ k ∈ Finset.Ico 1 c.length, c.dimAt k
  | _, _, ANNChain.single _ => by simp
  | _, _, ANNChain.cons head tail => by
    cases tail with
    | single L' =>
      have hset : Finset.Ico 1 2 = {1} := by decide
      simp [ANNChain.length_cons, hset]
    | cons head' tail' =>
      have ih := chain_hiddenDim_sum_eq_sum_Ico (ANNChain.cons head' tail')
      have hhd :
          (ANNChain.cons head (ANNChain.cons head' tail')).hiddenDim =
            (ANNChain.cons head (ANNChain.cons head' tail')).dimAt 1 ::
              (ANNChain.cons head' tail').hiddenDim := by
        rw [ANNChain.hiddenDim_cons, ANNChain.dims_cons,
          List.dropLast_cons_of_ne_nil (ANNChain.dims_ne_nil _), ← ANNChain.hiddenDim_cons]
        rfl
      rw [hhd, List.sum_cons, ih, ANNChain.length_cons]
      have hsplit :
          ∑ k ∈ Finset.Ico 1 ((ANNChain.cons head' tail').length + 1),
              (ANNChain.cons head (ANNChain.cons head' tail')).dimAt k =
            (ANNChain.cons head (ANNChain.cons head' tail')).dimAt 1 +
              ∑ k ∈ Finset.Ico 1 (ANNChain.cons head' tail').length,
                (ANNChain.cons head' tail').dimAt k := by
        have hlen := (ANNChain.cons head' tail').one_le_length
        rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < (ANNChain.cons head' tail').length + 1)]
        congr 1
        refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_Ico] at hk ⊢; omega
        · intro k₁ hk₁ k₂ hk₂ heq; simp only [Finset.mem_Ico] at hk₁ hk₂; omega
        · intro j hj; simp only [Finset.mem_Ico] at hj
          exact ⟨j + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k hk; simp only [Finset.mem_Ico] at hk
          conv_lhs => rw [show k = (k - 1) + 1 by omega, ANNChain.dimAt_cons_succ]
      exact hsplit.symm

/-- `Φ.neuronCount` equals the sum of interior layer widths
`∑ k ∈ Finset.Ico 1 Φ.length, Φ.dimAt k`. -/
theorem neuronCount_eq_sum_Ico (Φ : ANN) :
    Φ.neuronCount = ∑ k ∈ Finset.Ico 1 Φ.length, Φ.dimAt k :=
  chain_hiddenDim_sum_eq_sum_Ico Φ.chain

/-- Total hidden neuron count is bounded by `Φ.hiddenLength * Φ.maxHiddenWidth`. -/
theorem neuronCount_le_hiddenLength_mul_maxHiddenWidth (Φ : ANN) :
    Φ.neuronCount ≤ Φ.hiddenLength * Φ.maxHiddenWidth := by
  rw [neuronCount_eq_sum_Ico]
  calc ∑ k ∈ Finset.Ico 1 Φ.length, Φ.dimAt k
      ≤ ∑ _k ∈ Finset.Ico 1 Φ.length, Φ.maxHiddenWidth :=
        Finset.sum_le_sum fun k hk ↦
          Φ.dimAt_le_maxHiddenWidth (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2
    _ = Φ.hiddenLength * Φ.maxHiddenWidth := by
        rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul, hiddenLength_def]

/-- Total hidden neuron count is bounded by `Φ.length * Φ.maxHiddenWidth`. -/
theorem neuronCount_le_length_mul_maxHiddenWidth (Φ : ANN) :
    Φ.neuronCount ≤ Φ.length * Φ.maxHiddenWidth :=
  (Φ.neuronCount_le_hiddenLength_mul_maxHiddenWidth).trans
    (Nat.mul_le_mul_right Φ.maxHiddenWidth (by rw [hiddenLength_def]; exact Nat.sub_le _ _))

/-- Hidden neuron count is additive under serial composition `Φ₁.comp Φ₂ h`. -/
theorem neuronCount_comp (Φ₁ Φ₂ : ANN) (h : Φ₁.inDim = Φ₂.outDim) :
    (Φ₁.comp Φ₂ h).neuronCount = Φ₁.neuronCount + Φ₂.neuronCount := by
  rw [neuronCount_def, hiddenDim_comp, List.sum_append, ← neuronCount_def, ← neuronCount_def,
    add_comm]

/-- Prepending an affine input layer via `ANNChain.prependComp` preserves `neuronCount`. -/
theorem neuronCount_prependComp {m k n : ℕ} (c : ANNChain k n) (L : AffineLayer m k) :
    (ANN.mk m n (c.prependComp L)).neuronCount = (ANN.mk k n c).neuronCount := by
  rw [neuronCount_def, neuronCount_def, hiddenDim_mk, hiddenDim_mk, ANNChain.hiddenDim_prependComp]

/-- Prepending an affine input layer via `ANNChain.prependComp` preserves `maxHiddenWidth`. -/
theorem maxHiddenWidth_prependComp {m k n : ℕ} (c : ANNChain k n) (L : AffineLayer m k) :
    (ANN.mk m n (c.prependComp L)).maxHiddenWidth = (ANN.mk k n c).maxHiddenWidth := by
  rw [maxHiddenWidth_def, maxHiddenWidth_def, length_mk, length_mk, ANNChain.length_prependComp]
  refine Finset.sup_congr rfl fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
  rw [dimAt_mk, dimAt_mk, show j = (j - 1) + 1 by omega, ANNChain.dimAt_prependComp_succ]

/-- Scalar multiplication `scalarMul r Φ` preserves `neuronCount`. -/
@[simp, grind =]
theorem neuronCount_scalarMul (r : ℝ) (Φ : ANN) : (scalarMul r Φ).neuronCount = Φ.neuronCount := by
  rw [neuronCount_eq_sum_Ico, neuronCount_eq_sum_Ico, length_scalarMul]
  exact Finset.sum_congr rfl fun k _ ↦ dimAt_scalarMul r Φ k

/-- Exact hidden neuron count `2 * d` of the depth-2 ReLU identity network `idRelu d`. -/
@[simp, grind =]
theorem neuronCount_idRelu (d : ℕ) : (idRelu d).neuronCount = 2 * d := by
  rw [neuronCount_eq_sum_Ico, length_idRelu]
  have hset : Finset.Ico 1 2 = {1} := by decide
  rw [hset, Finset.sum_singleton, dimAt_idRelu_one]

end NeuralNetwork.ANN

/-! ### 2. Scaled Open Bernstein Ellipses, Schwarz Decomposition, and Chebyshev Approximation -/

namespace Complex

/-- The scaled open Bernstein ellipse `M · E_ρ ⊆ ℂ` with foci `±M` and semi-axes
`M * bernsteinSemiMajor ρ` and `M * bernsteinSemiMinor ρ`. -/
noncomputable def scaledBernsteinEllipse (M ρ : ℝ) : Set ℂ :=
  (fun w : ℂ ↦ (M : ℂ) * w) '' Complex.bernsteinEllipse ρ

/-- Explicit set-image formula for `Complex.scaledBernsteinEllipse`. -/
theorem scaledBernsteinEllipse_def (M ρ : ℝ) :
    scaledBernsteinEllipse M ρ = (fun w : ℂ ↦ (M : ℂ) * w) '' Complex.bernsteinEllipse ρ := by
  unfold scaledBernsteinEllipse; rfl

@[simp, grind =]
theorem scaledBernsteinEllipse_one (ρ : ℝ) :
    scaledBernsteinEllipse 1 ρ = Complex.bernsteinEllipse ρ := by
  simp [scaledBernsteinEllipse_def]

/-- For `ρ > 1`, the origin belongs to `scaledBernsteinEllipse M ρ` for every `M : ℝ`. -/
theorem zero_mem_scaledBernsteinEllipse (M : ℝ) {ρ : ℝ} (hρ : 1 < ρ) :
    (0 : ℂ) ∈ scaledBernsteinEllipse M ρ :=
  ⟨0, zero_mem_bernsteinEllipse hρ, mul_zero _⟩

/-- Cartesian inequality characterizing `scaledBernsteinEllipse M ρ` for `0 < M` and `1 < ρ`. -/
theorem mem_scaledBernsteinEllipse_iff {M ρ : ℝ} (hM : 0 < M) (hρ : 1 < ρ) {z : ℂ} :
    z ∈ scaledBernsteinEllipse M ρ ↔
      (z.re / (M * bernsteinSemiMajor ρ)) ^ 2 + (z.im / (M * bernsteinSemiMinor ρ)) ^ 2 < 1 := by
  have hMne : M ≠ 0 := hM.ne'
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [re_ofReal_mul, im_ofReal_mul, mul_div_mul_left _ _ hMne, mul_div_mul_left _ _ hMne]
    exact (mem_bernsteinEllipse_iff hρ).mp hw
  · intro hz
    refine ⟨((M⁻¹ : ℝ) : ℂ) * z, (mem_bernsteinEllipse_iff hρ).mpr ?_, ?_⟩
    · rw [re_ofReal_mul, im_ofReal_mul, inv_mul_eq_div, inv_mul_eq_div, div_div, div_div]
      exact hz
    · dsimp only
      rw [← mul_assoc, ← ofReal_mul, mul_inv_cancel₀ hMne, ofReal_one, one_mul]

/-- For `0 < M` and `1 < ρ`, `scaledBernsteinEllipse M ρ` is an open subset of `ℂ`. -/
theorem isOpen_scaledBernsteinEllipse {M ρ : ℝ} (hM : 0 < M) (hρ : 1 < ρ) :
    IsOpen (scaledBernsteinEllipse M ρ) := by
  have heq : scaledBernsteinEllipse M ρ =
      (fun z : ℂ ↦ (z.re / (M * bernsteinSemiMajor ρ)) ^ 2 +
        (z.im / (M * bernsteinSemiMinor ρ)) ^ 2) ⁻¹' Set.Iio 1 :=
    Set.ext fun _ ↦ mem_scaledBernsteinEllipse_iff hM hρ
  rw [heq]
  exact isOpen_Iio.preimage (((continuous_re.div_const _).pow 2).add
    ((continuous_im.div_const _).pow 2))

/-- `scaledBernsteinEllipse M ρ` is stable under complex conjugation for all `M, ρ : ℝ`. -/
theorem conj_mem_scaledBernsteinEllipse {M ρ : ℝ} {z : ℂ}
    (hz : z ∈ scaledBernsteinEllipse M ρ) :
    starRingEnd ℂ z ∈ scaledBernsteinEllipse M ρ := by
  rcases hz with ⟨w, hw, rfl⟩
  rw [bernsteinEllipse_def] at hw
  rcases hw with ⟨ζ, ⟨h₁, h₂⟩, rfl⟩
  refine ⟨starRingEnd ℂ (joukowsky ζ), ?_, ?_⟩
  · rw [bernsteinEllipse_def]
    refine ⟨starRingEnd ℂ ζ, ?_, joukowsky_conj ζ⟩
    simpa [norm_conj] using And.intro h₁ h₂
  · rw [map_mul, conj_ofReal]

/-- For `0 < M` and `1 < ρ`, the real interval `[-M, M] ⊆ ℂ` lies inside
`scaledBernsteinEllipse M ρ`. -/
theorem ofReal_Icc_subset_scaledBernsteinEllipse {M ρ : ℝ} (hM : 0 < M) (hρ : 1 < ρ) :
    Complex.ofReal '' Set.Icc (-M) M ⊆ scaledBernsteinEllipse M ρ := by
  rintro _ ⟨x, ⟨hx₁, hx₂⟩, rfl⟩
  have hu : x / M ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨(le_div_iff₀ hM).mpr (by linarith), (div_le_iff₀ hM).mpr (by linarith)⟩
  refine ⟨(x / M : ℝ), ofReal_Icc_subset_bernsteinEllipse hρ ⟨x / M, hu, rfl⟩, ?_⟩
  dsimp only
  rw [← ofReal_mul, mul_div_cancel₀ x hM.ne']

/-- Exponential modulus bound `‖exp (z * I)‖ ≤ Real.exp (M * bernsteinSemiMinor ρ)` on
`scaledBernsteinEllipse M ρ` for `0 < M` and `1 < ρ`. -/
theorem norm_exp_mul_I_le_of_mem_scaledBernsteinEllipse {M ρ : ℝ} (hM : 0 < M) (hρ : 1 < ρ)
    {z : ℂ} (hz : z ∈ scaledBernsteinEllipse M ρ) :
    ‖Complex.exp (z * Complex.I)‖ ≤ Real.exp (M * bernsteinSemiMinor ρ) := by
  have hb : 0 < M * bernsteinSemiMinor ρ := mul_pos hM (bernsteinSemiMinor_pos hρ)
  have hmem := (mem_scaledBernsteinEllipse_iff hM hρ).mp hz
  have hsq : (z.im / (M * bernsteinSemiMinor ρ)) ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (z.re / (M * bernsteinSemiMajor ρ))]
  have habs : |z.im / (M * bernsteinSemiMinor ρ)| ≤ 1 := by
    simpa using Real.sqrt_le_sqrt hsq
  have him : -z.im ≤ M * bernsteinSemiMinor ρ := by
    rw [abs_div, abs_of_pos hb, div_le_one hb] at habs
    exact (neg_le_abs z.im).trans habs
  rw [Complex.norm_exp, mul_I_re]
  exact Real.exp_le_exp.mpr him

/-- Schwarz holomorphic real-part reflection `(F z + conj (F (conj z))) / 2`, which is holomorphic
on conjugation-symmetric domains and agrees with `(F t).re` on `ℝ`. -/
noncomputable def schwarzRePart (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  (F z + starRingEnd ℂ (F (starRingEnd ℂ z))) / 2

/-- Explicit formula for `Complex.schwarzRePart`. -/
theorem schwarzRePart_def (F : ℂ → ℂ) (z : ℂ) :
    schwarzRePart F z = (F z + starRingEnd ℂ (F (starRingEnd ℂ z))) / 2 := by
  unfold schwarzRePart; rfl

/-- Schwarz holomorphic imaginary-part reflection `(F z - conj (F (conj z))) / (2 * I)`, which is
holomorphic on conjugation-symmetric domains and agrees with `(F t).im` on `ℝ`. -/
noncomputable def schwarzImPart (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  (F z - starRingEnd ℂ (F (starRingEnd ℂ z))) / (2 * Complex.I)

/-- Explicit formula for `Complex.schwarzImPart`. -/
theorem schwarzImPart_def (F : ℂ → ℂ) (z : ℂ) :
    schwarzImPart F z = (F z - starRingEnd ℂ (F (starRingEnd ℂ z))) / (2 * Complex.I) := by
  unfold schwarzImPart; rfl

@[simp, grind =]
theorem schwarzRePart_ofReal (F : ℂ → ℂ) (t : ℝ) :
    schwarzRePart F (t : ℂ) = ((F (t : ℂ)).re : ℂ) := by
  rw [schwarzRePart_def, conj_ofReal, add_conj, ofReal_mul, ofReal_ofNat,
    mul_div_cancel_left₀ _ two_ne_zero]

@[simp, grind =]
theorem schwarzImPart_ofReal (F : ℂ → ℂ) (t : ℝ) :
    schwarzImPart F (t : ℂ) = ((F (t : ℂ)).im : ℂ) := by
  have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
  rw [schwarzImPart_def, conj_ofReal, sub_conj, ofReal_mul, ofReal_ofNat]
  calc (2 * ((F (t : ℂ)).im : ℂ) * Complex.I) / (2 * Complex.I)
      = ((F (t : ℂ)).im : ℂ) * (2 * Complex.I) / (2 * Complex.I) := by ring
    _ = ((F (t : ℂ)).im : ℂ) := mul_div_cancel_right₀ _ h2I

@[simp, grind =]
theorem schwarzRePart_add_mul_I_schwarzImPart (F : ℂ → ℂ) (z : ℂ) :
    schwarzRePart F z + Complex.I * schwarzImPart F z = F z := by
  have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
  rw [schwarzRePart_def, schwarzImPart_def]
  field_simp [h2I]
  ring

private lemma differentiableOn_conj_comp_conj {s : Set ℂ}
    (hs : ∀ z ∈ s, starRingEnd ℂ z ∈ s) {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F s) :
    DifferentiableOn ℂ (fun z ↦ starRingEnd ℂ (F (starRingEnd ℂ z))) s := by
  intro z hz
  have hf := (hF (starRingEnd ℂ z) (hs z hz)).hasFDerivWithinAt
  set L : ℂ →L[ℂ] ℂ := fderivWithin ℂ F s (starRingEnd ℂ z)
  have hR1 : HasFDerivWithinAt (fun w : ℂ ↦ F (conjCLE w))
      ((L.restrictScalars ℝ).comp conjCLE.toContinuousLinearMap) s z :=
    (hf.restrictScalars ℝ).comp z conjCLE.toContinuousLinearMap.hasFDerivWithinAt hs
  have hR2 : HasFDerivWithinAt (fun w : ℂ ↦ conjCLE (F (conjCLE w)))
      (conjCLE.toContinuousLinearMap.comp
        ((L.restrictScalars ℝ).comp conjCLE.toContinuousLinearMap)) s z :=
    conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasFDerivWithinAt z hR1
  let L' : ℂ →L[ℂ] ℂ := ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (starRingEnd ℂ (L 1))
  have heq : L'.restrictScalars ℝ =
      conjCLE.toContinuousLinearMap.comp
        ((L.restrictScalars ℝ).comp conjCLE.toContinuousLinearMap) := by
    ext w
    simp only [L', ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, conjCLE_apply, ContinuousLinearMap.smulRight_apply,
      one_apply_eq_self, smul_eq_mul]
    have hLw : L (starRingEnd ℂ w) = starRingEnd ℂ w * L 1 := by
      simpa using L.map_smul (starRingEnd ℂ w) (1 : ℂ)
    rw [hLw, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
  exact (hR2.of_restrictScalars ℝ heq).differentiableWithinAt

/-- If `F` is holomorphic on `scaledBernsteinEllipse M ρ`, then `schwarzRePart F` is holomorphic on
`scaledBernsteinEllipse M ρ`. -/
theorem differentiableOn_schwarzRePart_scaledBernsteinEllipse {M ρ : ℝ} {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (scaledBernsteinEllipse M ρ)) :
    DifferentiableOn ℂ (schwarzRePart F) (scaledBernsteinEllipse M ρ) :=
  (hF.add (differentiableOn_conj_comp_conj
    (fun _ hz ↦ conj_mem_scaledBernsteinEllipse hz) hF)).div_const 2

/-- If `F` is holomorphic on `scaledBernsteinEllipse M ρ`, then `schwarzImPart F` is holomorphic on
`scaledBernsteinEllipse M ρ`. -/
theorem differentiableOn_schwarzImPart_scaledBernsteinEllipse {M ρ : ℝ} {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (scaledBernsteinEllipse M ρ)) :
    DifferentiableOn ℂ (schwarzImPart F) (scaledBernsteinEllipse M ρ) :=
  (hF.sub (differentiableOn_conj_comp_conj
    (fun _ hz ↦ conj_mem_scaledBernsteinEllipse hz) hF)).div_const (2 * Complex.I)

/-- Modulus bound `‖schwarzRePart F z‖ ≤ C_K` inherited from `F` on `scaledBernsteinEllipse M ρ`. -/
theorem norm_schwarzRePart_le_of_scaledBernsteinEllipse {M ρ C_K : ℝ} {F : ℂ → ℂ}
    (hF : ∀ z ∈ scaledBernsteinEllipse M ρ, ‖F z‖ ≤ C_K) {z : ℂ}
    (hz : z ∈ scaledBernsteinEllipse M ρ) :
    ‖schwarzRePart F z‖ ≤ C_K := by
  rw [schwarzRePart_def, norm_div, Complex.norm_ofNat]
  have h1 := hF z hz
  have h2 := hF (starRingEnd ℂ z) (conj_mem_scaledBernsteinEllipse hz)
  have htri : ‖F z + starRingEnd ℂ (F (starRingEnd ℂ z))‖ ≤ 2 * C_K := by
    calc ‖F z + starRingEnd ℂ (F (starRingEnd ℂ z))‖
        ≤ ‖F z‖ + ‖starRingEnd ℂ (F (starRingEnd ℂ z))‖ := norm_add_le _ _
      _ = ‖F z‖ + ‖F (starRingEnd ℂ z)‖ := by rw [norm_conj]
      _ ≤ C_K + C_K := add_le_add h1 h2
      _ = 2 * C_K := by ring
  linarith

/-- Modulus bound `‖schwarzImPart F z‖ ≤ C_K` inherited from `F` on `scaledBernsteinEllipse M ρ`. -/
theorem norm_schwarzImPart_le_of_scaledBernsteinEllipse {M ρ C_K : ℝ} {F : ℂ → ℂ}
    (hF : ∀ z ∈ scaledBernsteinEllipse M ρ, ‖F z‖ ≤ C_K) {z : ℂ}
    (hz : z ∈ scaledBernsteinEllipse M ρ) :
    ‖schwarzImPart F z‖ ≤ C_K := by
  rw [schwarzImPart_def, norm_div, norm_mul, Complex.norm_ofNat, norm_I, mul_one]
  have h1 := hF z hz
  have h2 := hF (starRingEnd ℂ z) (conj_mem_scaledBernsteinEllipse hz)
  have htri : ‖F z - starRingEnd ℂ (F (starRingEnd ℂ z))‖ ≤ 2 * C_K := by
    calc ‖F z - starRingEnd ℂ (F (starRingEnd ℂ z))‖
        ≤ ‖F z‖ + ‖starRingEnd ℂ (F (starRingEnd ℂ z))‖ := norm_sub_le _ _
      _ = ‖F z‖ + ‖F (starRingEnd ℂ z)‖ := by rw [norm_conj]
      _ ≤ C_K + C_K := add_le_add h1 h2
      _ = 2 * C_K := by ring
  linarith

end Complex

namespace Polynomial.Chebyshev

/-- **Rescaled Chebyshev polynomial approximation on `[-M, M]`**: if `K : ℝ → ℝ` extends
holomorphically to `F` on `Complex.scaledBernsteinEllipse M ρ` (`0 < M`, `1 < ρ`) with
`‖F z‖ ≤ C_K`, then for every `n : ℕ` the rescaled degree-`n` Chebyshev partial sum `p` satisfies
`p.natDegree ≤ n`, `|a 0| ≤ C_K`, `|a k| ≤ 2 * C_K * ρ ^ (-k)` for `k ≥ 1`, and uniform error
`|p.eval x - K x| ≤ 2 * C_K * ρ ^ (-n) / (ρ - 1)` on `[-M, M]`. -/
theorem exists_chebyshev_poly_approx_scaledBernsteinEllipse {M ρ C_K : ℝ}
    (hM : 0 < M) (hρ : 1 < ρ) {K : ℝ → ℝ} {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F (Complex.scaledBernsteinEllipse M ρ))
    (hF_ext : ∀ x ∈ Set.Icc (-M) M, F (x : ℂ) = (K x : ℂ))
    (hF_bound : ∀ z ∈ Complex.scaledBernsteinEllipse M ρ, ‖F z‖ ≤ C_K) (n : ℕ) :
    ∃ (p : ℝ[X]) (a : Fin (n + 1) → ℝ),
      p.natDegree ≤ n ∧
      (∀ x : ℝ, p.eval x = ∑ k : Fin (n + 1), a k * (T ℝ k.val).eval (x / M)) ∧
      |a 0| ≤ C_K ∧
      (∀ k : Fin (n + 1), 1 ≤ k.val → |a k| ≤ 2 * C_K * ρ ^ (-(k.val : ℤ))) ∧
      ∀ x ∈ Set.Icc (-M) M, |p.eval x - K x| ≤ 2 * C_K * ρ ^ (-(n : ℤ)) / (ρ - 1) := by
  let G : ℂ → ℂ := fun w ↦ F ((M : ℂ) * w)
  have hG_diff : DifferentiableOn ℂ G (Complex.bernsteinEllipse ρ) :=
    hF_diff.comp ((differentiable_id.const_mul (M : ℂ)).differentiableOn) fun w hw ↦ ⟨w, hw, rfl⟩
  have hG_bound : ∀ w ∈ Complex.bernsteinEllipse ρ, ‖G w‖ ≤ C_K := fun w hw ↦
    hF_bound ((M : ℂ) * w) ⟨w, hw, rfl⟩
  have hG_cont : Continuous fun u : Set.Icc (-1 : ℝ) 1 ↦ (G (u.val : ℂ)).re := by
    refine Complex.continuous_re.comp ?_
    refine hG_diff.continuousOn.comp_continuous
      (Complex.continuous_ofReal.comp continuous_subtypeVal)
      fun u ↦ Complex.ofReal_Icc_subset_bernsteinEllipse hρ ⟨u.val, u.property, rfl⟩
  let g : C(Set.Icc (-1 : ℝ) 1, ℝ) := ⟨fun u ↦ (G (u.val : ℂ)).re, hG_cont⟩
  have hMu_mem : ∀ u : Set.Icc (-1 : ℝ) 1, M * u.val ∈ Set.Icc (-M) M := fun u ↦
    ⟨by nlinarith [u.property.1], by nlinarith [u.property.2]⟩
  have hg_apply : ∀ u : Set.Icc (-1 : ℝ) 1, g u = K (M * u.val) := fun u ↦ by
    change (F ((M : ℂ) * (u.val : ℂ))).re = K (M * u.val)
    rw [← Complex.ofReal_mul, hF_ext (M * u.val) (hMu_mem u), Complex.ofReal_re]
  have hG_ext : ∀ u : Set.Icc (-1 : ℝ) 1, G (u.val : ℂ) = (g u : ℂ) := fun u ↦ by
    rw [hg_apply u]
    change F ((M : ℂ) * (u.val : ℂ)) = (K (M * u.val) : ℂ)
    rw [← Complex.ofReal_mul, hF_ext (M * u.val) (hMu_mem u)]
  let q : ℝ[X] := bernsteinChebyshevPartialSum G n
  let p : ℝ[X] := q.comp (Polynomial.C M⁻¹ * Polynomial.X)
  let a : Fin (n + 1) → ℝ := fun k ↦ bernsteinChebyshevCoeff G k.val
  refine ⟨p, a, ?_, ?_, ?_, ?_, ?_⟩
  · have hq_deg : q.natDegree ≤ n :=
      Polynomial.natDegree_le_of_degree_le
        (Polynomial.mem_degreeLE.mp (bernsteinChebyshevPartialSum_mem_degreeLE G n))
    have hlin_deg : (Polynomial.C M⁻¹ * Polynomial.X).natDegree ≤ 1 := by compute_degree!
    calc p.natDegree ≤ q.natDegree * (Polynomial.C M⁻¹ * Polynomial.X).natDegree :=
          Polynomial.natDegree_comp_le
      _ ≤ n * 1 := Nat.mul_le_mul hq_deg hlin_deg
      _ = n := Nat.mul_one n
  · intro x
    simp only [p, q, a, bernsteinChebyshevPartialSum_def, Polynomial.eval_comp,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, inv_mul_eq_div,
      Polynomial.eval_finsetSum, Polynomial.eval_smul, smul_eq_mul]
    exact (Fin.sum_univ_eq_sum_range
      (fun k ↦ bernsteinChebyshevCoeff G k * (T ℝ k).eval (x / M)) (n + 1)).symm
  · exact abs_bernsteinChebyshevCoeff_zero_le hρ g hG_diff hG_ext hG_bound
  · intro k hk
    exact abs_bernsteinChebyshevCoeff_le hρ g hG_diff hG_ext hG_bound hk
  · intro x hx
    have hu_mem : x / M ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨(le_div_iff₀ hM).mpr (by linarith [hx.1]), (div_le_iff₀ hM).mpr (by linarith [hx.2])⟩
    let u : Set.Icc (-1 : ℝ) 1 := ⟨x / M, hu_mem⟩
    have hgu : g u = K x := by
      rw [hg_apply u, mul_div_cancel₀ x hM.ne']
    have hpeval : p.eval x = (q.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) u := by
      simp [p, u, inv_mul_eq_div]
    rw [hpeval, ← hgu, abs_sub_comm]
    have hpt := ContinuousMap.norm_coe_le_norm
      (g - q.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) u
    rw [sub_apply, Real.norm_eq_abs] at hpt
    exact hpt.trans (norm_sub_bernsteinChebyshevPartialSum_le hρ g hG_diff hG_ext hG_bound n)

end Polynomial.Chebyshev

/-! ### 3. Clipped Chebyshev Recurrence and Deep ReLU Analytic Approximation -/

namespace NeuralNetwork

namespace ANN

/-- One clipped Chebyshev recurrence step on state `(u, T_{k-1}, T_k, S_k) ∈ ℝ^4`:
outputs `(u, T_k, clip₁(2 * mulRelu 1 m (u, T_k) - T_{k-1}), S_k + c * clip₁(...))`. -/
private noncomputable def chebyshevStepChain (m : ℕ) (c : ℝ) : ANNChain 4 4 :=
  let prep : AffineLayer 4 6 :=
    ⟨Matrix.of fun (i : Fin 6) (j : Fin 4) ↦
      if i = 0 then (if j = 0 then 1 else 0)
      else if i = 1 then (if j = 2 then 1 else 0)
      else if i = 2 then (if j = 0 then 1 else 0)
      else if i = 3 then (if j = 1 then 1 else 0)
      else if i = 4 then (if j = 2 then 1 else 0)
      else (if j = 3 then 1 else 0),
     0⟩
  let st1 : ANNChain 6 5 :=
    (mulReluChain 1 m).parallel₂ (idReluIterChain 4 (m + 1)) (by
      have h1 : (mulReluChain 1 m).length = m + 2 := length_mulRelu 1 m
      have h2 : (idReluIterChain 4 (m + 1)).length = m + 2 := length_idReluIter 4 (m + 1)
      omega)
  let mid : AffineLayer 5 4 :=
    ⟨Matrix.of fun (i : Fin 4) (j : Fin 5) ↦
      if i = 0 then (if j = 0 then 2 else if j = 2 then -1 else 0)
      else if i = 1 then (if j = 1 then 1 else 0)
      else if i = 2 then (if j = 3 then 1 else 0)
      else (if j = 4 then 1 else 0),
     0⟩
  let st2 : ANNChain 4 4 :=
    (clipReluChain 1).parallel₂ (idReluIterChain 3 1) (by
      have h1 : (clipReluChain 1).length = 2 := rfl
      have h2 : (idReluIterChain 3 1).length = 2 := length_idReluIter 3 1
      omega)
  let post : AffineLayer 4 4 :=
    ⟨Matrix.of fun (i : Fin 4) (j : Fin 4) ↦
      if i = 0 then (if j = 1 then 1 else 0)
      else if i = 1 then (if j = 2 then 1 else 0)
      else if i = 2 then (if j = 0 then 1 else 0)
      else (if j = 0 then c else if j = 3 then 1 else 0),
     0⟩
  ((ANNChain.single post).comp (st2.prependComp mid)).comp (st1.prependComp prep)

private lemma length_chebyshevStepChain (m : ℕ) (c : ℝ) :
    (chebyshevStepChain m c).length = m + 3 := by
  unfold chebyshevStepChain
  simp only [ANNChain.length_comp, ANNChain.length_single, ANNChain.length_prependComp,
    ANNChain.length_parallel₂]
  have h1 : (mulReluChain 1 m).length = m + 2 := length_mulRelu 1 m
  have h2 : (clipReluChain 1).length = 2 := rfl
  omega

private lemma maxHiddenWidth_mk_comp_aux {a b d : ℕ} (c₁ : ANNChain b d) (c₂ : ANNChain a b) :
    (ANN.mk a d (c₁.comp c₂)).maxHiddenWidth =
      max (ANN.mk b d c₁).maxHiddenWidth (ANN.mk a b c₂).maxHiddenWidth :=
  maxHiddenWidth_comp (ANN.mk b d c₁) (ANN.mk a b c₂) rfl

private lemma maxHiddenWidth_chebyshevStepChain_le (m : ℕ) (c : ℝ) :
    (ANN.mk 4 4 (chebyshevStepChain m c)).maxHiddenWidth ≤ 18 := by
  unfold chebyshevStepChain
  dsimp only
  rw [maxHiddenWidth_mk_comp_aux, maxHiddenWidth_mk_comp_aux, maxHiddenWidth_mk_single, zero_max,
    maxHiddenWidth_prependComp, maxHiddenWidth_prependComp]
  refine max_le ?_ ?_
  · have hpar := maxHiddenWidth_parallel₂_le (clipRelu 1) (idReluIter 3 1) (by
      rw [length_clipRelu, length_idReluIter])
    have hc : (clipRelu 1).maxHiddenWidth = 2 := maxHiddenWidth_clipRelu 1
    have hi := maxHiddenWidth_idReluIter_le 3 1
    exact hpar.trans (by omega)
  · have hpar := maxHiddenWidth_parallel₂_le (mulRelu 1 m) (idReluIter 4 (m + 1)) (by
      rw [length_mulRelu, length_idReluIter])
    have hm := maxHiddenWidth_mulRelu_le 1 m
    have hi := maxHiddenWidth_idReluIter_le 4 (m + 1)
    exact hpar.trans (by omega)

private lemma realize_chebyshevStepChain (m : ℕ) (c : ℝ) (v : Fin 4 → ℝ) :
    let u := v 0
    let prev := v 1
    let cur := v 2
    let acc := v 3
    let prod := (mulRelu 1 m).realizeAt relu (inDim_mulRelu 1 m) (outDim_mulRelu 1 m) ![u, cur] 0
    let nxt := max (-1 : ℝ) (min 1 (2 * prod - prev))
    (chebyshevStepChain m c).realize relu v = ![u, cur, nxt, acc + c * nxt] := by
  intro u prev cur acc prod nxt
  have hprep :
      ((⟨Matrix.of fun (i : Fin 6) (j : Fin 4) ↦
        if i = 0 then (if j = 0 then 1 else 0)
        else if i = 1 then (if j = 2 then 1 else 0)
        else if i = 2 then (if j = 0 then 1 else 0)
        else if i = 3 then (if j = 1 then 1 else 0)
        else if i = 4 then (if j = 2 then 1 else 0)
        else (if j = 3 then 1 else 0), 0⟩ : AffineLayer 4 6).eval v) =
        Fin.append ![u, cur] v := by
    ext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, u, cur, Fin.append, Fin.addCases]
  have hid4 : (idReluIterChain 4 (m + 1)).realize relu v = v := realize_idReluIter 4 (m + 1) v
  have hprod_eq : (mulReluChain 1 m).realize relu ![u, cur] 0 = prod := rfl
  have hmid :
      ((⟨Matrix.of fun (i : Fin 4) (j : Fin 5) ↦
        if i = 0 then (if j = 0 then 2 else if j = 2 then -1 else 0)
        else if i = 1 then (if j = 1 then 1 else 0)
        else if i = 2 then (if j = 3 then 1 else 0)
        else (if j = 4 then 1 else 0), 0⟩ : AffineLayer 5 4).eval
        (Fin.append ((mulReluChain 1 m).realize relu ![u, cur]) v)) =
        Fin.append ![2 * prod - prev] ![u, cur, acc] := by
    ext i; fin_cases i <;>
      simp [AffineLayer.eval_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_five,
        Fin.append, Fin.addCases, hprod_eq, u, prev, cur, acc];
      ring
  have hid3 : (idReluIterChain 3 1).realize relu ![u, cur, acc] = ![u, cur, acc] :=
    realize_idReluIter 3 1 ![u, cur, acc]
  have hclip : (clipReluChain 1).realize relu ![2 * prod - prev] 0 = nxt :=
    realizeAt_clipRelu zero_le_one ![2 * prod - prev]
  unfold chebyshevStepChain
  dsimp only
  rw [ANNChain.realize_comp, ANNChain.realize_comp, ANNChain.realize_prependComp,
    ANNChain.realize_prependComp, hprep, ANNChain.realize_parallel₂, hid4, hmid,
    ANNChain.realize_parallel₂, hid3, ANNChain.realize_single]
  ext i; fin_cases i <;>
    simp [AffineLayer.eval_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Fin.append, Fin.addCases, hclip];
    ring

private noncomputable def chebyshevStateChain (m : ℕ) (a : ℕ → ℝ) : ℕ → ANNChain 1 4
  | 0 => ANNChain.single ⟨Matrix.of fun (i : Fin 4) (_ : Fin 1) ↦
      if i = 0 then 1 else if i = 2 then 1 else if i = 3 then a 1 else 0,
      fun i ↦ if i = 1 then 1 else if i = 3 then a 0 else 0⟩
  | k + 1 => (chebyshevStepChain m (a (k + 2))).comp (chebyshevStateChain m a k)

private lemma length_chebyshevStateChain (m : ℕ) (a : ℕ → ℝ) :
    ∀ k, (chebyshevStateChain m a k).length = k * (m + 2) + 1
  | 0 => by simp [chebyshevStateChain]
  | k + 1 => by
    rw [chebyshevStateChain, ANNChain.length_comp, length_chebyshevStepChain,
      length_chebyshevStateChain m a k]
    have hmul : (k + 1) * (m + 2) + 1 = k * (m + 2) + 1 + (m + 2) := by ring
    omega

private lemma maxHiddenWidth_chebyshevStateChain_le (m : ℕ) (a : ℕ → ℝ) :
    ∀ k, (ANN.mk 1 4 (chebyshevStateChain m a k)).maxHiddenWidth ≤ 18
  | 0 => by
    change (single _).maxHiddenWidth ≤ 18
    simp
  | k + 1 => by
    change (ANN.mk 1 4 ((chebyshevStepChain m (a (k + 2))).comp
      (chebyshevStateChain m a k))).maxHiddenWidth ≤ 18
    rw [maxHiddenWidth_mk_comp_aux]
    exact max_le (maxHiddenWidth_chebyshevStepChain_le m (a (k + 2)))
      (maxHiddenWidth_chebyshevStateChain_le m a k)

private lemma realize_chebyshevStateChain_spec (m : ℕ) (a : ℕ → ℝ) {u : ℝ} (hu : |u| ≤ 1) :
    ∀ k : ℕ,
      let v := (chebyshevStateChain m a k).realize relu ![u]
      let δ := 2 * (4⁻¹ : ℝ) ^ (m + 1)
      v 0 = u ∧
      |v 1| ≤ 1 ∧ |v 2| ≤ 1 ∧
      |v 1 - (Polynomial.Chebyshev.T ℝ k).eval u| ≤ (3 : ℝ) ^ k * δ ∧
      |v 2 - (Polynomial.Chebyshev.T ℝ (k + 1)).eval u| ≤ (3 : ℝ) ^ (k + 1) * δ ∧
      |v 3 - ∑ j ∈ Finset.range (k + 2), a j * (Polynomial.Chebyshev.T ℝ j).eval u| ≤
        ∑ j ∈ Finset.range (k + 2), |a j| * (3 : ℝ) ^ j * δ
  | 0 => by
    have hv : (chebyshevStateChain m a 0).realize relu ![u] = ![u, 1, u, a 0 + a 1 * u] := by
      ext i; fin_cases i <;>
        simp [chebyshevStateChain, Matrix.mulVec, dotProduct, add_comm]
    dsimp only
    rw [hv]
    have hδ : 0 ≤ 2 * (4⁻¹ : ℝ) ^ (m + 1) := by positivity
    refine ⟨rfl, by norm_num, hu, ?_, ?_, ?_⟩
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Nat.cast_zero,
        Polynomial.Chebyshev.T_zero, Polynomial.eval_one, sub_self, abs_zero, pow_zero, one_mul]
      exact hδ
    · simp only [Matrix.cons_val, Nat.cast_zero, zero_add, Polynomial.Chebyshev.T_one,
        Polynomial.eval_X, sub_self, abs_zero, pow_one]
      positivity
    · rw [Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Matrix.cons_val, Nat.cast_zero, Polynomial.Chebyshev.T_zero, Polynomial.eval_one,
        mul_one, Nat.cast_one, Polynomial.Chebyshev.T_one, Polynomial.eval_X, sub_self, abs_zero,
        pow_zero, pow_one]
      positivity
  | k + 1 => by
    obtain ⟨ih0, ihB1, ihB2, ihE1, ihE2, ihS⟩ := realize_chebyshevStateChain_spec m a hu k
    set v := (chebyshevStateChain m a k).realize relu ![u]
    set δ : ℝ := 2 * (4⁻¹ : ℝ) ^ (m + 1)
    have hstep := realize_chebyshevStepChain m (a (k + 2)) v
    dsimp only at hstep
    rw [ih0] at hstep
    set prod := (mulRelu 1 m).realizeAt relu (inDim_mulRelu 1 m) (outDim_mulRelu 1 m) ![u, v 2] 0
    set nxt := max (-1 : ℝ) (min 1 (2 * prod - v 1))
    have hv_next : (chebyshevStateChain m a (k + 1)).realize relu ![u] =
        ![u, v 2, nxt, v 3 + a (k + 2) * nxt] := by
      rw [chebyshevStateChain, ANNChain.realize_comp]
      exact hstep
    have hTk2 : (Polynomial.Chebyshev.T ℝ ((k : ℤ) + 2)).eval u =
        2 * u * (Polynomial.Chebyshev.T ℝ ((k : ℤ) + 1)).eval u -
          (Polynomial.Chebyshev.T ℝ k).eval u := by
      rw [Polynomial.Chebyshev.T_add_two ℝ (k : ℤ)]
      simp [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
    have hTk2_le : |(Polynomial.Chebyshev.T ℝ ((k : ℤ) + 2)).eval u| ≤ 1 :=
      Polynomial.Chebyshev.abs_eval_T_real_le_one ((k : ℤ) + 2) hu
    have hclip_bnd : |nxt| ≤ 1 := by
      rw [abs_le]
      exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    have hclip_err : |nxt - (Polynomial.Chebyshev.T ℝ ((k : ℤ) + 2)).eval u| ≤
        |(2 * prod - v 1) - (Polynomial.Chebyshev.T ℝ ((k : ℤ) + 2)).eval u| := by
      have h1 := abs_realizeAt_clipRelu_sub_le zero_le_one ![2 * prod - v 1] hTk2_le
      rwa [realizeAt_clipRelu zero_le_one] at h1
    have hmul_err : |prod - u * v 2| ≤ δ := by
      have hm := abs_realizeAt_mulRelu_sub_le zero_lt_one m hu ihB2
      simpa [prod, δ] using hm
    have h2prod_err :
        |(2 * prod - v 1) - (Polynomial.Chebyshev.T ℝ ((k : ℤ) + 2)).eval u| ≤
          (3 : ℝ) ^ (k + 2) * δ := by
      rw [hTk2]
      have hdecomp :
          (2 * prod - v 1) - (2 * u * (Polynomial.Chebyshev.T ℝ ((k : ℤ) + 1)).eval u -
            (Polynomial.Chebyshev.T ℝ k).eval u) =
            2 * (prod - u * v 2) +
              2 * u * (v 2 - (Polynomial.Chebyshev.T ℝ ((k : ℤ) + 1)).eval u) -
              (v 1 - (Polynomial.Chebyshev.T ℝ k).eval u) := by ring
      rw [hdecomp]
      have h1 : |2 * (prod - u * v 2)| ≤ 2 * δ := by
        rw [abs_mul, abs_of_pos two_pos]
        exact mul_le_mul_of_nonneg_left hmul_err two_pos.le
      have h2 : |2 * u * (v 2 - (Polynomial.Chebyshev.T ℝ ((k : ℤ) + 1)).eval u)| ≤
          2 * ((3 : ℝ) ^ (k + 1) * δ) := by
        rw [abs_mul, abs_mul, abs_of_pos two_pos]
        calc 2 * |u| * |v 2 - (Polynomial.Chebyshev.T ℝ ((k : ℤ) + 1)).eval u|
            ≤ 2 * 1 * ((3 : ℝ) ^ (k + 1) * δ) := by
              gcongr
          _ = 2 * ((3 : ℝ) ^ (k + 1) * δ) := by ring
      have htri := le_trans (abs_sub _ _) (add_le_add (le_trans (abs_add_le _ _)
        (add_le_add h1 h2)) ihE1)
      have hδ : 0 ≤ δ := by positivity
      have h3pow : 2 * δ + 2 * ((3 : ℝ) ^ (k + 1) * δ) + (3 : ℝ) ^ k * δ ≤
          (3 : ℝ) ^ (k + 2) * δ := by
        have h1le : (1 : ℝ) ≤ (3 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        have hpow : (3 : ℝ) ^ (k + 2) = 9 * (3 : ℝ) ^ k := by ring
        have hpow1 : (3 : ℝ) ^ (k + 1) = 3 * (3 : ℝ) ^ k := by ring
        rw [hpow, hpow1]
        nlinarith
      exact htri.trans h3pow
    have hEnxt : |nxt - (Polynomial.Chebyshev.T ℝ ((k : ℤ) + 2)).eval u| ≤
        (3 : ℝ) ^ (k + 2) * δ :=
      hclip_err.trans h2prod_err
    dsimp only
    rw [hv_next]
    refine ⟨rfl, ihB2, hclip_bnd, ihE2, ?_, ?_⟩
    · simpa [Int.natCast_add, add_assoc] using hEnxt
    · rw [show k + 1 + 2 = (k + 2) + 1 by omega,
        Finset.sum_range_succ (fun j ↦ a j * (Polynomial.Chebyshev.T ℝ j).eval u),
        Finset.sum_range_succ (fun j ↦ |a j| * (3 : ℝ) ^ j * δ)]
      have h3 : (![u, v 2, nxt, v 3 + a (k + 2) * nxt] : Fin 4 → ℝ) 3 = v 3 + a (k + 2) * nxt := rfl
      rw [h3]
      have hsplit :
          v 3 + a (k + 2) * nxt -
            ((∑ j ∈ Finset.range (k + 2), a j * (Polynomial.Chebyshev.T ℝ j).eval u) +
              a (k + 2) * (Polynomial.Chebyshev.T ℝ (k + 2 : ℕ)).eval u) =
            (v 3 - ∑ j ∈ Finset.range (k + 2), a j * (Polynomial.Chebyshev.T ℝ j).eval u) +
              a (k + 2) * (nxt - (Polynomial.Chebyshev.T ℝ ((k : ℤ) + 2)).eval u) := by
        have hcast : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 := by omega
        rw [hcast]; ring
      rw [hsplit]
      calc |(v 3 - ∑ j ∈ Finset.range (k + 2), a j * (Polynomial.Chebyshev.T ℝ j).eval u) +
              a (k + 2) * (nxt - (Polynomial.Chebyshev.T ℝ ((k : ℤ) + 2)).eval u)|
          ≤ |v 3 - ∑ j ∈ Finset.range (k + 2), a j * (Polynomial.Chebyshev.T ℝ j).eval u| +
              |a (k + 2) * (nxt - (Polynomial.Chebyshev.T ℝ ((k : ℤ) + 2)).eval u)| :=
            abs_add_le _ _
        _ = |v 3 - ∑ j ∈ Finset.range (k + 2), a j * (Polynomial.Chebyshev.T ℝ j).eval u| +
              |a (k + 2)| * |nxt - (Polynomial.Chebyshev.T ℝ ((k : ℤ) + 2)).eval u| := by
            rw [abs_mul]
        _ ≤ (∑ j ∈ Finset.range (k + 2), |a j| * (3 : ℝ) ^ j * δ) +
              |a (k + 2)| * ((3 : ℝ) ^ (k + 2) * δ) :=
            add_le_add ihS (mul_le_mul_of_nonneg_left hEnxt (abs_nonneg _))
        _ = (∑ j ∈ Finset.range (k + 2), |a j| * (3 : ℝ) ^ j * δ) +
              |a (k + 2)| * (3 : ℝ) ^ (k + 2) * δ := by ring

/-- Underlying `ANNChain 1 1` of `chebyshevSeriesRelu`. -/
private noncomputable def chebyshevSeriesChain : (n : ℕ) → ℕ → (Fin (n + 1) → ℝ) → ANNChain 1 1
  | 0, _, a => ANNChain.single ⟨0, fun _ ↦ a 0⟩
  | 1, _, a => ANNChain.single ⟨Matrix.of fun _ _ ↦ a 1, fun _ ↦ a 0⟩
  | k + 2, m, a =>
    let aExt : ℕ → ℝ := fun j ↦ if hj : j < k + 3 then a ⟨j, hj⟩ else 0
    let readout : AffineLayer 4 1 :=
      ⟨Matrix.of fun _ (j : Fin 4) ↦ if j = 3 then 1 else 0, 0⟩
    (ANNChain.single readout).comp (chebyshevStateChain m aExt (k + 1))

/-- Bounded-width deep ReLU network approximating the Chebyshev series
`u ↦ ∑ k : Fin (n + 1), a k * (T ℝ k).eval u` on `[-1, 1]` using clipped three-term recurrences
and Yarotsky multiplication of precision parameter `m`. -/
noncomputable def chebyshevSeriesRelu (n m : ℕ) (a : Fin (n + 1) → ℝ) : ANN :=
  ANN.mk 1 1 (chebyshevSeriesChain n m a)

@[simp, grind =]
lemma inDim_chebyshevSeriesRelu (n m : ℕ) (a : Fin (n + 1) → ℝ) :
    (chebyshevSeriesRelu n m a).inDim = 1 := by
  unfold chebyshevSeriesRelu; rfl

@[simp, grind =]
lemma outDim_chebyshevSeriesRelu (n m : ℕ) (a : Fin (n + 1) → ℝ) :
    (chebyshevSeriesRelu n m a).outDim = 1 := by
  unfold chebyshevSeriesRelu; rfl

/-- Depth upper bound for `chebyshevSeriesRelu n m a`: at most `(n + 1) * (m + 2)`. -/
theorem length_chebyshevSeriesRelu_le :
    ∀ (n m : ℕ) (a : Fin (n + 1) → ℝ), (chebyshevSeriesRelu n m a).length ≤ (n + 1) * (m + 2)
  | 0, m, _ => by
    change 1 ≤ 1 * (m + 2); omega
  | 1, m, _ => by
    change 1 ≤ 2 * (m + 2); omega
  | k + 2, m, a => by
    change (chebyshevSeriesChain (k + 2) m a).length ≤ (k + 3) * (m + 2)
    rw [chebyshevSeriesChain, ANNChain.length_comp, ANNChain.length_single,
      length_chebyshevStateChain]
    have hmul : (k + 3) * (m + 2) = (k + 1) * (m + 2) + 2 * (m + 2) := by ring
    omega

/-- Width upper bound for `chebyshevSeriesRelu n m a`: at most `18` (hence `≤ 20`). -/
theorem maxHiddenWidth_chebyshevSeriesRelu_le :
    ∀ (n m : ℕ) (a : Fin (n + 1) → ℝ), (chebyshevSeriesRelu n m a).maxHiddenWidth ≤ 20
  | 0, _, _ => by
    change (single _).maxHiddenWidth ≤ 20; simp
  | 1, _, _ => by
    change (single _).maxHiddenWidth ≤ 20; simp
  | k + 2, m, a => by
    change (ANN.mk 1 1 (chebyshevSeriesChain (k + 2) m a)).maxHiddenWidth ≤ 20
    rw [chebyshevSeriesChain, maxHiddenWidth_mk_comp_aux, maxHiddenWidth_mk_single, zero_max]
    exact (maxHiddenWidth_chebyshevStateChain_le m _ (k + 1)).trans (by omega)

/-- Hidden neuron count upper bound for `chebyshevSeriesRelu n m a`: at most `20 * length`. -/
theorem neuronCount_chebyshevSeriesRelu_le (n m : ℕ) (a : Fin (n + 1) → ℝ) :
    (chebyshevSeriesRelu n m a).neuronCount ≤ 20 * (chebyshevSeriesRelu n m a).length := by
  calc (chebyshevSeriesRelu n m a).neuronCount
      ≤ (chebyshevSeriesRelu n m a).length * (chebyshevSeriesRelu n m a).maxHiddenWidth :=
        neuronCount_le_length_mul_maxHiddenWidth _
    _ ≤ (chebyshevSeriesRelu n m a).length * 20 :=
        Nat.mul_le_mul_left _ (maxHiddenWidth_chebyshevSeriesRelu_le n m a)
    _ = 20 * (chebyshevSeriesRelu n m a).length := Nat.mul_comm _ _

/-- Exact evaluation of `chebyshevSeriesRelu 0 m a` (degree `0`, constant function). -/
theorem chebyshevSeriesRelu_zero_exact (m : ℕ) (a : Fin 1 → ℝ) (u : ℝ) :
    (chebyshevSeriesRelu 0 m a).realizeAt relu (inDim_chebyshevSeriesRelu 0 m a)
      (outDim_chebyshevSeriesRelu 0 m a) ![u] 0 = a 0 := by
  change (chebyshevSeriesChain 0 m a).realize relu ![u] 0 = a 0
  simp [chebyshevSeriesChain]

/-- Exact evaluation of `chebyshevSeriesRelu 1 m a` (degree `1`, affine `a 0 + a 1 * u`). -/
theorem chebyshevSeriesRelu_one_exact (m : ℕ) (a : Fin 2 → ℝ) (u : ℝ) :
    (chebyshevSeriesRelu 1 m a).realizeAt relu (inDim_chebyshevSeriesRelu 1 m a)
      (outDim_chebyshevSeriesRelu 1 m a) ![u] 0 = a 0 + a 1 * u := by
  change (chebyshevSeriesChain 1 m a).realize relu ![u] 0 = a 0 + a 1 * u
  simp [chebyshevSeriesChain, Matrix.mulVec, dotProduct, add_comm]

/-- Uniform error bound for `chebyshevSeriesRelu n m a` on `[-1, 1]`. -/
theorem abs_realizeAt_chebyshevSeriesRelu_sub_le :
    ∀ (n m : ℕ) (a : Fin (n + 1) → ℝ) {u : ℝ}, u ∈ Set.Icc (-1 : ℝ) 1 →
      |(chebyshevSeriesRelu n m a).realizeAt relu (inDim_chebyshevSeriesRelu n m a)
          (outDim_chebyshevSeriesRelu n m a) ![u] 0 -
          ∑ k : Fin (n + 1), a k * (Polynomial.Chebyshev.T ℝ k.val).eval u| ≤
        ∑ k : Fin (n + 1), |a k| * (3 : ℝ) ^ k.val * (2 * (4⁻¹ : ℝ) ^ (m + 1))
  | 0, m, a, u, _ => by
    rw [chebyshevSeriesRelu_zero_exact, Fin.sum_univ_one]
    simp only [Fin.val_zero, Nat.cast_zero, Polynomial.Chebyshev.T_zero, Polynomial.eval_one,
      mul_one, sub_self, abs_zero]
    positivity
  | 1, m, a, u, _ => by
    rw [chebyshevSeriesRelu_one_exact, Fin.sum_univ_two]
    simp only [Fin.val_zero, Nat.cast_zero, Polynomial.Chebyshev.T_zero, Polynomial.eval_one,
      mul_one, Fin.val_one, Nat.cast_one, Polynomial.Chebyshev.T_one, Polynomial.eval_X,
      sub_self, abs_zero]
    positivity
  | k + 2, m, a, u, hu => by
    have hu' : |u| ≤ 1 := abs_le.mpr hu
    let aExt : ℕ → ℝ := fun j ↦ if hj : j < k + 3 then a ⟨j, hj⟩ else 0
    have heval :
        (chebyshevSeriesRelu (k + 2) m a).realizeAt relu
            (inDim_chebyshevSeriesRelu (k + 2) m a)
            (outDim_chebyshevSeriesRelu (k + 2) m a) ![u] 0 =
          (chebyshevStateChain m aExt (k + 1)).realize relu ![u] 3 := by
      change (chebyshevSeriesChain (k + 2) m a).realize relu ![u] 0 = _
      rw [chebyshevSeriesChain, ANNChain.realize_comp, ANNChain.realize_single]
      simp [Matrix.mulVec, dotProduct, aExt]
    rw [heval]
    have hspec := (realize_chebyshevStateChain_spec m aExt hu' (k + 1)).2.2.2.2.2
    have hsum1 :
        ∑ j ∈ Finset.range (k + 3), aExt j * (Polynomial.Chebyshev.T ℝ j).eval u =
          ∑ j : Fin (k + 3), a j * (Polynomial.Chebyshev.T ℝ j.val).eval u := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [aExt, j.isLt]
    have hsum2 :
        ∑ j ∈ Finset.range (k + 3), |aExt j| * (3 : ℝ) ^ j * (2 * (4⁻¹ : ℝ) ^ (m + 1)) =
          ∑ j : Fin (k + 3), |a j| * (3 : ℝ) ^ j.val * (2 * (4⁻¹ : ℝ) ^ (m + 1)) := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [aExt, j.isLt]
    rw [← hsum1, ← hsum2]
    exact hspec

end ANN

/-- **Deep ReLU approximation of real-analytic functions on `[-M, M]`**:
if `K : ℝ → ℝ` extends holomorphically to `F` on `Complex.scaledBernsteinEllipse M ρ` with
`0 < M`, `2 < ρ`, `0 < C_K`, and `∀ z ∈ Complex.scaledBernsteinEllipse M ρ, ‖F z‖ ≤ C_K`, then for
every `ε ∈ Set.Ioo (0 : ℝ) 1` there exists a deep ReLU network `Φ : ANN` with `Φ.inDim = 1`,
`Φ.outDim = 1`, uniform error `≤ ε` on `[-M, M]`, hidden width `≤ 20`, depth
`(Φ.length : ℝ) ≤ 64 * (max 1 (Real.logb 2 (C_K / ε))) ^ 2`, and
`(Φ.neuronCount : ℝ) ≤ 20 * (Φ.length : ℝ)`. -/
theorem exists_ann_analytic_scaledBernsteinEllipse {M ρ C_K ε : ℝ}
    (hM : 0 < M) (hρ : 2 < ρ) (hCK : 0 < C_K) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    {K : ℝ → ℝ} {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F (Complex.scaledBernsteinEllipse M ρ))
    (hF_ext : ∀ x ∈ Set.Icc (-M) M, F (x : ℂ) = (K x : ℂ))
    (hF_bound : ∀ z ∈ Complex.scaledBernsteinEllipse M ρ, ‖F z‖ ≤ C_K) :
    ∃ (Φ : ANN) (hin : Φ.inDim = 1) (hout : Φ.outDim = 1),
      (∀ x ∈ Set.Icc (-M) M, |Φ.realizeAt relu hin hout ![x] 0 - K x| ≤ ε) ∧
      Φ.maxHiddenWidth ≤ 20 ∧
      (Φ.length : ℝ) ≤ 64 * (max 1 (Real.logb 2 (C_K / ε))) ^ 2 ∧
      (Φ.neuronCount : ℝ) ≤ 20 * (Φ.length : ℝ) := by
  have hρ1 : 1 < ρ := by linarith
  have hε0 : 0 < ε := hε.1
  let L : ℝ := max 1 (Real.logb 2 (C_K / ε))
  have hL1 : 1 ≤ L := le_max_left 1 _
  have h2pow_base : C_K / ε ≤ (2 : ℝ) ^ (⌈L⌉₊) := by
    have hlog : Real.logb 2 (C_K / ε) ≤ (⌈L⌉₊ : ℝ) := (le_max_right 1 _).trans (Nat.le_ceil L)
    calc C_K / ε = (2 : ℝ) ^ Real.logb 2 (C_K / ε) :=
          (Real.rpow_logb two_pos (by norm_num) (div_pos hCK hε0)).symm
      _ ≤ (2 : ℝ) ^ (⌈L⌉₊ : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog
      _ = (2 : ℝ) ^ ⌈L⌉₊ := Real.rpow_natCast 2 _
  let k₀ : ℕ := ⌈L⌉₊
  have hk₀_le : (k₀ : ℝ) ≤ L + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  let n : ℕ := k₀ + 2
  let m : ℕ := k₀ + n + 3
  obtain ⟨p, a, _, hp_eval, ha0, hak, hp_err⟩ :=
    Polynomial.Chebyshev.exists_chebyshev_poly_approx_scaledBernsteinEllipse
      hM hρ1 hF_diff hF_ext hF_bound n
  let scaleLayer : AffineLayer 1 1 := ⟨Matrix.of fun _ _ ↦ M⁻¹, 0⟩
  let c0 : ANNChain 1 1 := ANN.chebyshevSeriesChain n m a
  let Φ0 : ANN := ANN.chebyshevSeriesRelu n m a
  let Φ : ANN := ANN.mk 1 1 (c0.prependComp scaleLayer)
  have hΦ_width : Φ.maxHiddenWidth ≤ 20 := by
    change (ANN.mk 1 1 (c0.prependComp scaleLayer)).maxHiddenWidth ≤ 20
    rw [ANN.maxHiddenWidth_prependComp]
    exact ANN.maxHiddenWidth_chebyshevSeriesRelu_le n m a
  refine ⟨Φ, rfl, rfl, ?_, hΦ_width, ?_, ?_⟩
  · intro x hx
    have hu : x / M ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨(le_div_iff₀ hM).mpr (by linarith [hx.1]), (div_le_iff₀ hM).mpr (by linarith [hx.2])⟩
    have heval : Φ.realizeAt relu rfl rfl ![x] 0 =
        Φ0.realizeAt relu (ANN.inDim_chebyshevSeriesRelu n m a)
          (ANN.outDim_chebyshevSeriesRelu n m a) ![x / M] 0 := by
      change (c0.prependComp scaleLayer).realize relu ![x] 0 = _
      rw [ANNChain.realize_prependComp]
      have hsc : scaleLayer.eval ![x] = ![x / M] := by
        ext i; fin_cases i
        simp [scaleLayer, Matrix.mulVec, dotProduct, inv_mul_eq_div]
      rw [hsc]; rfl
    have herr_net := ANN.abs_realizeAt_chebyshevSeriesRelu_sub_le n m a hu
    have hpoly_bound : |p.eval x - K x| ≤ ε / 2 := by
      have h2n : 4 * (C_K / ε) ≤ ρ ^ n := by
        have h2pow : (2 : ℝ) ^ n = 4 * (2 : ℝ) ^ k₀ := by
          dsimp only [n]; rw [pow_add]; ring
        have hle : (2 : ℝ) ^ n ≤ ρ ^ n := pow_le_pow_left₀ two_pos.le hρ.le n
        linarith
      have hρpos : 0 < ρ := by linarith
      have hρsub : 1 ≤ ρ - 1 := by linarith
      have htrunc : 2 * C_K * ρ ^ (-(n : ℤ)) / (ρ - 1) ≤ ε / 2 := by
        rw [zpow_neg, zpow_natCast, div_le_iff₀ (by linarith : 0 < ρ - 1)]
        have hinv : 2 * C_K * (ρ ^ n)⁻¹ ≤ ε / 2 := by
          rw [mul_inv_le_iff₀ (pow_pos hρpos n)]
          have h4 : 4 * C_K ≤ ε * ρ ^ n := by
            have := mul_le_mul_of_nonneg_left h2n hε0.le
            rwa [mul_left_comm, mul_div_cancel₀ _ hε0.ne'] at this
          linarith
        nlinarith
      exact (hp_err x hx).trans htrunc
    have hnet_bound :
        ∑ k : Fin (n + 1), |a k| * (3 : ℝ) ^ k.val * (2 * (4⁻¹ : ℝ) ^ (m + 1)) ≤ ε / 2 := by
      have hcoeff_sum :
          ∑ k : Fin (n + 1), |a k| * (3 : ℝ) ^ k.val ≤ 6 * C_K * (2 : ℝ) ^ n := by
        have hterm : ∀ k : Fin (n + 1), |a k| * (3 : ℝ) ^ k.val ≤
            2 * C_K * (3 / 2 : ℝ) ^ k.val := by
          intro k
          rcases Nat.eq_zero_or_pos k.val with hk0 | hkpos
          · have hk' : k = 0 := Fin.ext hk0
            subst hk'
            simp only [Fin.val_zero, pow_zero, mul_one]
            linarith [ha0]
          · have hkbound := hak k hkpos
            have hinv : ρ ^ (-(k.val : ℤ)) ≤ (2⁻¹ : ℝ) ^ k.val := by
              rw [zpow_neg, zpow_natCast, ← inv_pow]
              exact pow_le_pow_left₀ (by positivity)
                ((inv_le_inv₀ (by linarith) two_pos).mpr hρ.le) k.val
            calc |a k| * (3 : ℝ) ^ k.val
                ≤ (2 * C_K * (2⁻¹ : ℝ) ^ k.val) * (3 : ℝ) ^ k.val := by
                  gcongr
                  exact hkbound.trans (mul_le_mul_of_nonneg_left hinv (by positivity))
              _ = 2 * C_K * ((2⁻¹ : ℝ) * 3) ^ k.val := by rw [mul_pow]; ring
              _ = 2 * C_K * (3 / 2 : ℝ) ^ k.val := by norm_num
        have hgeom : ∑ k : Fin (n + 1), (3 / 2 : ℝ) ^ k.val ≤ 2 * (3 / 2 : ℝ) ^ (n + 1) := by
          rw [Fin.sum_univ_eq_sum_range (fun j ↦ (3 / 2 : ℝ) ^ j) (n + 1),
            geom_sum_eq (by norm_num)]
          have hdiv : ((3 / 2 : ℝ) ^ (n + 1) - 1) / (3 / 2 - 1) =
              2 * (3 / 2 : ℝ) ^ (n + 1) - 2 := by ring
          linarith
        have h32_le : (3 / 2 : ℝ) ^ (n + 1) ≤ (3 / 2 : ℝ) * (2 : ℝ) ^ n := by
          rw [pow_succ, mul_comm]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) n)
            (by norm_num)
        calc ∑ k : Fin (n + 1), |a k| * (3 : ℝ) ^ k.val
            ≤ ∑ k : Fin (n + 1), 2 * C_K * (3 / 2 : ℝ) ^ k.val :=
              Finset.sum_le_sum fun k _ ↦ hterm k
          _ = 2 * C_K * ∑ k : Fin (n + 1), (3 / 2 : ℝ) ^ k.val := (Finset.mul_sum _ _ _).symm
          _ ≤ 2 * C_K * (2 * (3 / 2 : ℝ) ^ (n + 1)) :=
              mul_le_mul_of_nonneg_left hgeom (by positivity)
          _ ≤ 2 * C_K * (2 * ((3 / 2 : ℝ) * (2 : ℝ) ^ n)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h32_le two_pos.le)
                (by positivity)
          _ = 6 * C_K * (2 : ℝ) ^ n := by ring
      have h4m : (24 : ℝ) * (2 : ℝ) ^ k₀ * (2 : ℝ) ^ n ≤ (4 : ℝ) ^ (m + 1) := by
        have h1 : (4 : ℝ) ^ (m + 1) = (4 : ℝ) ^ k₀ * (4 : ℝ) ^ n * (4 : ℝ) ^ 4 := by
          dsimp only [m]; rw [show k₀ + n + 3 + 1 = k₀ + n + 4 by omega, pow_add, pow_add]
        have h2k : (2 : ℝ) ^ k₀ ≤ (4 : ℝ) ^ k₀ := pow_le_pow_left₀ two_pos.le (by norm_num) k₀
        have h2n : (2 : ℝ) ^ n ≤ (4 : ℝ) ^ n := pow_le_pow_left₀ two_pos.le (by norm_num) n
        rw [h1]
        have hprod : (2 : ℝ) ^ k₀ * (2 : ℝ) ^ n ≤ (4 : ℝ) ^ k₀ * (4 : ℝ) ^ n :=
          mul_le_mul h2k h2n (by positivity) (by positivity)
        have h44 : (24 : ℝ) ≤ (4 : ℝ) ^ 4 := by norm_num
        nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ k₀ * (2 : ℝ) ^ n by positivity]
      have hCK_le : C_K ≤ ε * (2 : ℝ) ^ k₀ := by
        have := mul_le_mul_of_nonneg_left h2pow_base hε0.le
        rwa [mul_div_cancel₀ _ hε0.ne'] at this
      have hnum : 12 * C_K * (2 : ℝ) ^ n ≤ (ε / 2) * (4 : ℝ) ^ (m + 1) := by
        have h1 : 24 * C_K * (2 : ℝ) ^ n ≤ ε * (24 * (2 : ℝ) ^ k₀ * (2 : ℝ) ^ n) := by
          have : 24 * C_K ≤ 24 * (ε * (2 : ℝ) ^ k₀) := by linarith
          have h2n0 : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
          calc 24 * C_K * (2 : ℝ) ^ n ≤ (24 * (ε * (2 : ℝ) ^ k₀)) * (2 : ℝ) ^ n :=
                mul_le_mul_of_nonneg_right this h2n0
            _ = ε * (24 * (2 : ℝ) ^ k₀ * (2 : ℝ) ^ n) := by ring
        have h2 : ε * (24 * (2 : ℝ) ^ k₀ * (2 : ℝ) ^ n) ≤ ε * (4 : ℝ) ^ (m + 1) :=
          mul_le_mul_of_nonneg_left h4m hε0.le
        linarith
      rw [← Finset.sum_mul]
      calc (∑ k : Fin (n + 1), |a k| * (3 : ℝ) ^ k.val) * (2 * (4⁻¹ : ℝ) ^ (m + 1))
          ≤ (6 * C_K * (2 : ℝ) ^ n) * (2 * (4⁻¹ : ℝ) ^ (m + 1)) :=
            mul_le_mul_of_nonneg_right hcoeff_sum (by positivity)
        _ = (12 * C_K * (2 : ℝ) ^ n) * ((4 : ℝ) ^ (m + 1))⁻¹ := by
            rw [inv_pow]; ring
        _ ≤ ε / 2 := (mul_inv_le_iff₀ (by positivity)).mpr hnum
    rw [heval]
    have htri := abs_sub_le (Φ0.realizeAt relu (ANN.inDim_chebyshevSeriesRelu n m a)
      (ANN.outDim_chebyshevSeriesRelu n m a) ![x / M] 0) (p.eval x) (K x)
    have herr_p : |Φ0.realizeAt relu (ANN.inDim_chebyshevSeriesRelu n m a)
        (ANN.outDim_chebyshevSeriesRelu n m a) ![x / M] 0 - p.eval x| ≤ ε / 2 := by
      rw [hp_eval x]
      exact herr_net.trans hnet_bound
    linarith
  · have hlen_eq : Φ.length = Φ0.length := ANNChain.length_prependComp Φ0.chain scaleLayer
    have hlen_le : Φ0.length ≤ (n + 1) * (m + 2) := ANN.length_chebyshevSeriesRelu_le n m a
    rw [hlen_eq]
    have hnat : (Φ0.length : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) := by
      exact_mod_cast hlen_le
    have hn_le : ((n + 1 : ℕ) : ℝ) ≤ 5 * L := by
      push_cast [n]; linarith
    have hm_le : ((m + 2 : ℕ) : ℝ) ≤ 11 * L := by
      push_cast [m, n]; linarith
    calc (Φ0.length : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) := hnat
      _ ≤ (5 * L) * (11 * L) := mul_le_mul hn_le hm_le (by positivity) (by positivity)
      _ ≤ 64 * L ^ 2 := by nlinarith [sq_nonneg L]
  · have hnc : Φ.neuronCount ≤ 20 * Φ.length := by
      calc Φ.neuronCount ≤ Φ.length * Φ.maxHiddenWidth :=
            ANN.neuronCount_le_length_mul_maxHiddenWidth Φ
        _ ≤ Φ.length * 20 := Nat.mul_le_mul_left _ hΦ_width
        _ = 20 * Φ.length := Nat.mul_comm _ _
    exact_mod_cast hnc

end NeuralNetwork

