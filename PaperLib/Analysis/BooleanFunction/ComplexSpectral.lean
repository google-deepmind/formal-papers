module

public import PaperLib.Analysis.BooleanFunction.NoiseOperator
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Complex Walsh–Fourier Spectral Calculus and Noise Semigroup on the Boolean Hypercube

Complex-valued uniform expectations, uniform probability measure integration, $L^p$ norms and
Hölder log-convexity, Walsh–Fourier expansion, Plancherel and Parseval identities, homogeneous
level projections, homogeneous Walsh polynomials, bounded Fourier degree, and the complex
Beckner–Ornstein–Uhlenbeck noise semigroup $(T_z)_{z \in \mathbb{C}}$ on
$(\iota \to \mathrm{Bool}) \to \mathbb{C}$ over arbitrary finite index types `[Fintype ι]`.

## Main declarations
- `BooleanFunction.uniformCubeMeasure`,
  `BooleanFunction.instIsProbabilityMeasureUniformCubeMeasure`,
  `BooleanFunction.integral_uniformCubeMeasure_eq_sum`,
  `BooleanFunction.integral_uniformCubeMeasure_eq_cubeExpect`,
  `BooleanFunction.integral_uniformCubeMeasure_eq_cubeExpectC`.
- `BooleanFunction.cubeExpectC`, `BooleanFunction.cubeExpectC_re_eq`,
  `BooleanFunction.cubeExpectC_im_eq`, `BooleanFunction.cubeExpectC_ofReal`,
  `BooleanFunction.cubeExpectC_conj`, `BooleanFunction.cubeExpectC_comp_equiv`,
  `BooleanFunction.cubeExpectC_antipodal`, `BooleanFunction.cubeExpectC_eq_avg_sliceBool`,
  `BooleanFunction.norm_cubeExpectC_le`, `BooleanFunction.cubeExpectC_eq_integral`.
- `BooleanFunction.cubeLpNormC`, `BooleanFunction.cubeLpNormC_mono`,
  `BooleanFunction.cubeLpNormC_add_le`, `BooleanFunction.cubeLpNormC_sum_le`,
  `BooleanFunction.cubeLpNormC_le_rpow_mul_rpow`, `BooleanFunction.cubeLpNormC_comp_equiv`,
  `BooleanFunction.cubeLpNormC_antipodal`, `BooleanFunction.cubeLpNormC_eq_norm_of_isEmpty`,
  `BooleanFunction.cubeLpNormC_fin_zero_eq_norm`, `BooleanFunction.cubeLpNormC_affine_singleton`.
- `BooleanFunction.fourierCoeffC`, `BooleanFunction.fourier_inversion_C`,
  `BooleanFunction.eq_of_fourierCoeffC_eq`, `BooleanFunction.plancherel_C`,
  `BooleanFunction.parseval_C`, `BooleanFunction.fourierLevelProjC`,
  `BooleanFunction.fourierCoeffC_fourierLevelProjC`, `BooleanFunction.sum_fourierLevelProjC_eq`.
- `BooleanFunction.IsWalshHomogeneous`,
  `BooleanFunction.isWalshHomogeneous_iff_exists_sum_powersetCard`,
  `BooleanFunction.IsWalshHomogeneous.eq_sum_powersetCard`,
  `BooleanFunction.IsWalshHomogeneous.eq_zero_of_lt`,
  `BooleanFunction.IsWalshHomogeneous.comp_equiv`, `BooleanFunction.HasFourierDegreeLEC`,
  `BooleanFunction.HasFourierDegreeLEC.of_isWalshHomogeneous`,
  `BooleanFunction.HasFourierDegreeLEC.eq_sum_fourierLevelProjC`.
- `BooleanFunction.noiseKernelC`, `BooleanFunction.noiseKernelC_eq_sum_walshChar`,
  `BooleanFunction.complexNoiseOp`, `BooleanFunction.fourierCoeffC_complexNoiseOp`,
  `BooleanFunction.complexNoiseOp_neg`, `BooleanFunction.complexNoiseOp_complexNoiseOp`,
  `BooleanFunction.IsWalshHomogeneous.complexNoiseOp_eq`,
  `BooleanFunction.complexNoiseOp_eq_sum_noiseKernelC`,
  `BooleanFunction.complexNoiseOp_ofReal_eq_noiseOp`,
  `BooleanFunction.norm_complexNoiseOp_real_le`,
  `BooleanFunction.cubeLpNormC_complexNoiseOp_real_le_of_abs_le_one`,
  `BooleanFunction.complexNoiseOp_sliceBool_false`,
  `BooleanFunction.complexNoiseOp_sliceBool_true`.
-/

@[expose] public section
noncomputable section

namespace BooleanFunction

open scoped BigOperators BooleanFunction
open CommunicationComplexity (boolSign_false boolSign_true)

local notation "σ" => CommunicationComplexity.boolSign
local notation "Ω[" ι "]" => (ι → Bool)

private lemma card_boolCube_eq {ι : Type*} [Fintype ι] :
    Fintype.card Ω[ι] = 2 ^ Fintype.card ι := by
  classical
  exact (@Fintype.card_congr Ω[ι] (Finset ι) instFintypeBoolCube _
    (boolSupportOrderIso ι).toEquiv).trans Fintype.card_finset

private lemma fintype_card_eq_of_cube_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : Ω[ι'] ≃ Ω[ι]) : Fintype.card ι' = Fintype.card ι :=
  Nat.pow_right_injective (a := 2) (by norm_num) (by
    change 2 ^ Fintype.card ι' = 2 ^ Fintype.card ι
    rw [← card_boolCube_eq, ← card_boolCube_eq]; exact Fintype.card_congr e)

private def sliceSplitEquivC {ι : Type*} [DecidableEq ι] (i : ι) :
    Bool × ({j : ι // j ≠ i} → Bool) ≃ Ω[ι] where
  toFun p := sliceBool i p.1 p.2
  invFun x := (x i, fun j ↦ x j.val)
  left_inv p := Prod.ext (sliceBool_same i p.1 p.2)
      (funext fun j ↦ sliceBool_of_ne i p.1 p.2 j.property)
  right_inv x := funext fun j ↦ by
    by_cases hj : j = i
    · subst hj; exact sliceBool_same j (x j) _
    · exact sliceBool_of_ne i (x i) _ hj

private lemma card_sub_coord_add_one {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    Fintype.card {j : ι // j ≠ i} + 1 = Fintype.card ι := by
  rw [Fintype.card_subtype_compl, show Fintype.card {j : ι // j = i} = 1 from Fintype.card_unique]
  exact Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨i⟩)

private lemma sum_boolCube_sliceBool_complex {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι)
    (g : Ω[ι] → ℂ) :
    (@Finset.sum Ω[ι] ℂ _ (@Finset.univ Ω[ι] instFintypeBoolCube) g) =
      (@Finset.sum ({j : ι // j ≠ i} → Bool) ℂ _
          (@Finset.univ ({j : ι // j ≠ i} → Bool) instFintypeBoolCube)
          (fun y ↦ g (sliceBool i false y))) +
        @Finset.sum ({j : ι // j ≠ i} → Bool) ℂ _
          (@Finset.univ ({j : ι // j ≠ i} → Bool) instFintypeBoolCube)
          (fun y ↦ g (sliceBool i true y)) := by
  have hu1 : (@Finset.univ Ω[ι] instFintypeBoolCube) = (@Finset.univ Ω[ι] Pi.instFintype) := by
    ext x; simp [@Finset.mem_univ _ Pi.instFintype]
  have hu2 : (@Finset.univ ({j : ι // j ≠ i} → Bool) instFintypeBoolCube) =
      (@Finset.univ ({j : ι // j ≠ i} → Bool) Pi.instFintype) := by
    ext y; simp [@Finset.mem_univ _ Pi.instFintype]
  rw [hu1, hu2, ← (sliceSplitEquivC i).sum_comp, Fintype.sum_prod_type]
  simp [sliceSplitEquivC, add_comm]

/-! ### Uniform Probability Measure on the Boolean Hypercube -/

/-- The uniform probability measure $\mu_\iota := 2^{-|\iota|} \cdot \mathrm{count}$ on
$\iota \to \mathrm{Bool}$. -/
def uniformCubeMeasure (ι : Type*) [Fintype ι] : MeasureTheory.Measure Ω[ι] :=
  ((2 : ENNReal) ^ Fintype.card ι)⁻¹ • MeasureTheory.Measure.count

section UniformMeasure
variable {ι : Type*} [Fintype ι]
lemma uniformCubeMeasure_def :
    uniformCubeMeasure ι = ((2 : ENNReal) ^ Fintype.card ι)⁻¹ • MeasureTheory.Measure.count := rfl

@[simp, grind =] lemma uniformCubeMeasure_singleton (x : Ω[ι]) :
    uniformCubeMeasure ι {x} = ((2 : ENNReal) ^ Fintype.card ι)⁻¹ := by
  rw [uniformCubeMeasure_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    MeasureTheory.Measure.count_singleton, mul_one]

/-- `BooleanFunction.uniformCubeMeasure` is a probability measure on $\iota \to \mathrm{Bool}$. -/
instance instIsProbabilityMeasureUniformCubeMeasure :
    MeasureTheory.IsProbabilityMeasure (uniformCubeMeasure ι) where
  measure_univ := by
    rw [uniformCubeMeasure_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      MeasureTheory.Measure.count_univ, ENat.card_eq_coe_fintype_card, card_boolCube_eq]
    simpa [Nat.cast_pow, Nat.cast_ofNat] using ENNReal.inv_mul_cancel
      (by positivity : (2 : ENNReal) ^ Fintype.card ι ≠ 0) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)

/-- Bochner integral against `BooleanFunction.uniformCubeMeasure` in any Banach space $E$ equals
the uniform average $2^{-|\iota|} \sum_{x \in \{0, 1\}^\iota} f(x)$. -/
theorem integral_uniformCubeMeasure_eq_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Ω[ι] → E) :
    ∫ x : Ω[ι], f x ∂uniformCubeMeasure ι = (2 : ℝ)⁻¹ ^ Fintype.card ι • ∑ x : Ω[ι], f x := by
  rw [uniformCubeMeasure_def, MeasureTheory.integral_smul_measure, MeasureTheory.integral_count]
  congr 1; rw [ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat, inv_pow]

/-- Real-valued Bochner integral against `BooleanFunction.uniformCubeMeasure` coincides with
`BooleanFunction.cubeExpect`. -/
theorem integral_uniformCubeMeasure_eq_cubeExpect (f : Ω[ι] → ℝ) :
    ∫ x : Ω[ι], f x ∂uniformCubeMeasure ι = cubeExpect f := by
  rw [integral_uniformCubeMeasure_eq_sum, smul_eq_mul, inv_pow, ← div_eq_inv_mul, cubeExpect_def]
end UniformMeasure

/-! ### Complex-Valued Uniform Expectation -/

section ComplexExpectation
variable {ι : Type*} [Fintype ι]
/-- Complex-valued uniform expectation
$\mathbb{E}_x[f(x)] := 2^{-|\iota|} \sum_{x \in \{0, 1\}^\iota} f(x)$. -/
def cubeExpectC (f : Ω[ι] → ℂ) : ℂ := (∑ x : Ω[ι], f x) / (2 : ℂ) ^ Fintype.card ι

lemma cubeExpectC_def (f : Ω[ι] → ℂ) :
    cubeExpectC f = (∑ x : Ω[ι], f x) / (2 : ℂ) ^ Fintype.card ι := rfl

@[simp] lemma cubeExpectC_const (c : ℂ) : cubeExpectC (fun _ : Ω[ι] ↦ c) = c := by
  simp only [cubeExpectC_def, Finset.sum_const, Finset.card_univ, card_boolCube_eq,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact mul_div_cancel_left₀ c (pow_ne_zero _ (by norm_num))

@[simp, grind =] lemma cubeExpectC_zero : cubeExpectC (0 : Ω[ι] → ℂ) = 0 := cubeExpectC_const 0

lemma cubeExpectC_add (f g : Ω[ι] → ℂ) :
    cubeExpectC (fun x ↦ f x + g x) = cubeExpectC f + cubeExpectC g := by
  simp [cubeExpectC_def, Finset.sum_add_distrib, add_div]

lemma cubeExpectC_sub (f g : Ω[ι] → ℂ) :
    cubeExpectC (fun x ↦ f x - g x) = cubeExpectC f - cubeExpectC g := by
  simp [cubeExpectC_def, Finset.sum_sub_distrib, sub_div]

lemma cubeExpectC_smul (c : ℂ) (f : Ω[ι] → ℂ) :
    cubeExpectC (fun x ↦ c * f x) = c * cubeExpectC f := by
  simp [cubeExpectC_def, ← Finset.mul_sum, mul_div_assoc]

@[simp] lemma cubeExpectC_neg (f : Ω[ι] → ℂ) : cubeExpectC (fun x ↦ -f x) = -cubeExpectC f := by
  simp only [cubeExpectC_def, Finset.sum_neg_distrib, neg_div]

lemma cubeExpectC_sum {α : Type*} (s : Finset α) (f : α → Ω[ι] → ℂ) :
    cubeExpectC (fun x ↦ ∑ a ∈ s, f a x) = ∑ a ∈ s, cubeExpectC (f a) := by
  simp only [cubeExpectC_def, div_eq_mul_inv, ← Finset.sum_mul]; rw [Finset.sum_comm]

lemma cubeExpectC_re_eq (f : Ω[ι] → ℂ) : (cubeExpectC f).re = cubeExpect (fun x ↦ (f x).re) := by
  rw [cubeExpectC_def, cubeExpect_def,
    show (2 : ℂ) ^ Fintype.card ι = (((2 : ℝ) ^ Fintype.card ι : ℝ) : ℂ) by push_cast; rfl,
    Complex.div_ofReal_re, Complex.re_sum]

lemma cubeExpectC_im_eq (f : Ω[ι] → ℂ) : (cubeExpectC f).im = cubeExpect (fun x ↦ (f x).im) := by
  rw [cubeExpectC_def, cubeExpect_def,
    show (2 : ℂ) ^ Fintype.card ι = (((2 : ℝ) ^ Fintype.card ι : ℝ) : ℂ) by push_cast; rfl,
    Complex.div_ofReal_im, Complex.im_sum]

@[simp] lemma cubeExpectC_ofReal (f : Ω[ι] → ℝ) :
    cubeExpectC (fun x ↦ (f x : ℂ)) = (cubeExpect f : ℂ) := by
  apply Complex.ext <;> simp [cubeExpectC_re_eq, cubeExpectC_im_eq]

lemma cubeExpectC_conj (f : Ω[ι] → ℂ) :
    cubeExpectC (fun x ↦ starRingEnd ℂ (f x)) = starRingEnd ℂ (cubeExpectC f) := by
  apply Complex.ext <;> simp [cubeExpectC_re_eq, cubeExpectC_im_eq]

/-- Invariance of `BooleanFunction.cubeExpectC` under any bijection between Boolean hypercubes. -/
theorem cubeExpectC_comp_equiv {ι' : Type*} [Fintype ι'] (e : Ω[ι'] ≃ Ω[ι]) (f : Ω[ι] → ℂ) :
    cubeExpectC (fun x : Ω[ι'] ↦ f (e x)) = cubeExpectC f := by
  rw [cubeExpectC_def, cubeExpectC_def, fintype_card_eq_of_cube_equiv e, e.sum_comp f]

/-- `BooleanFunction.cubeExpectC` is invariant under the antipodal involution. -/
@[simp] theorem cubeExpectC_antipodal (f : Ω[ι] → ℂ) :
    cubeExpectC (fun x ↦ f (antipodal x)) = cubeExpectC f := cubeExpectC_comp_equiv antipodalEquiv f

/-- Complex uniform expectation splits as the average over the two codimension-one slices. -/
theorem cubeExpectC_eq_avg_sliceBool [DecidableEq ι] (i : ι) (f : Ω[ι] → ℂ) :
    cubeExpectC f = (cubeExpectC (fun y ↦ f (sliceBool i false y)) +
        cubeExpectC (fun y ↦ f (sliceBool i true y))) / 2 := by
  rw [cubeExpectC_def, cubeExpectC_def, cubeExpectC_def, sum_boolCube_sliceBool_complex i f,
    ← card_sub_coord_add_one i, pow_succ]; ring

/-- Triangle inequality $\|\mathbb{E}[f]\| \le \mathbb{E}[\|f\|]$ for complex expectations. -/
theorem norm_cubeExpectC_le (f : Ω[ι] → ℂ) : ‖cubeExpectC f‖ ≤ cubeExpect (fun x ↦ ‖f x‖) := by
  rw [cubeExpectC_def, cubeExpect_def, norm_div, norm_pow, Complex.norm_ofNat]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)

/-- Complex-valued Bochner integral against `BooleanFunction.uniformCubeMeasure` coincides with
`BooleanFunction.cubeExpectC`. -/
theorem integral_uniformCubeMeasure_eq_cubeExpectC (f : Ω[ι] → ℂ) :
    ∫ x : Ω[ι], f x ∂uniformCubeMeasure ι = cubeExpectC f := by
  rw [integral_uniformCubeMeasure_eq_sum, Complex.real_smul, inv_pow, cubeExpectC_def,
    div_eq_inv_mul]; push_cast; rfl

/-- Integral representation of `BooleanFunction.cubeExpectC`. -/
theorem cubeExpectC_eq_integral (f : Ω[ι] → ℂ) :
    cubeExpectC f = ∫ x : Ω[ι], f x ∂uniformCubeMeasure ι :=
  (integral_uniformCubeMeasure_eq_cubeExpectC f).symm
end ComplexExpectation

/-! ### Complex $L^p$ Norms, Minkowski Inequality, and Hölder Log-Convexity -/

section ComplexLpNorm
variable {ι : Type*} [Fintype ι]
/-- Uniform complex $L^p$ functional $\|f\|_p := (\mathbb{E}_x[\|f(x)\|^p])^{1/p}$. -/
def cubeLpNormC (p : ℝ) (f : Ω[ι] → ℂ) : ℝ := (cubeExpect (fun x ↦ ‖f x‖ ^ p)) ^ (1 / p)

lemma cubeLpNormC_def (p : ℝ) (f : Ω[ι] → ℂ) :
    cubeLpNormC p f = (cubeExpect (fun x ↦ ‖f x‖ ^ p)) ^ (1 / p) := rfl

lemma cubeLpNormC_eq_cubeLpNorm_norm (p : ℝ) (f : Ω[ι] → ℂ) :
    cubeLpNormC p f = cubeLpNorm p (fun x ↦ ‖f x‖) := by
  simp only [cubeLpNormC_def, cubeLpNorm_def, abs_norm]

lemma cubeLpNormC_nonneg (p : ℝ) (f : Ω[ι] → ℂ) : 0 ≤ cubeLpNormC p f := by
  rw [cubeLpNormC_eq_cubeLpNorm_norm]; exact cubeLpNorm_nonneg p _

@[simp] lemma cubeLpNormC_zero {p : ℝ} (hp : 0 < p) : cubeLpNormC p (0 : Ω[ι] → ℂ) = 0 := by
  rw [cubeLpNormC_def]; simp only [Pi.zero_apply, norm_zero, Real.zero_rpow hp.ne',
    cubeExpect_const, Real.zero_rpow (one_div_ne_zero hp.ne')]

@[simp] lemma cubeLpNormC_const {p : ℝ} (hp : 0 < p) (c : ℂ) :
    cubeLpNormC p (fun _ : Ω[ι] ↦ c) = ‖c‖ := by
  rw [cubeLpNormC_def, cubeExpect_const, ← Real.rpow_mul (norm_nonneg c),
    mul_one_div_cancel hp.ne', Real.rpow_one]

lemma cubeLpNormC_smul {p : ℝ} (hp : 0 < p) (c : ℂ) (f : Ω[ι] → ℂ) :
    cubeLpNormC p (fun x ↦ c * f x) = ‖c‖ * cubeLpNormC p f := by
  simp_rw [cubeLpNormC_eq_cubeLpNorm_norm, norm_mul]
  simpa only [abs_norm] using cubeLpNorm_smul hp ‖c‖ (fun x ↦ ‖f x‖)

@[simp] lemma cubeLpNormC_neg (p : ℝ) (f : Ω[ι] → ℂ) :
    cubeLpNormC p (fun x ↦ -f x) = cubeLpNormC p f := by simp [cubeLpNormC_def]

lemma cubeLpNormC_rpow {p : ℝ} (hp : 0 < p) (f : Ω[ι] → ℂ) :
    cubeLpNormC p f ^ p = cubeExpect (fun x ↦ ‖f x‖ ^ p) := by
  rw [cubeLpNormC_eq_cubeLpNorm_norm, cubeLpNorm_rpow hp]; simp only [abs_norm]

@[simp, grind =] lemma cubeLpNormC_one (f : Ω[ι] → ℂ) :
    cubeLpNormC 1 f = cubeExpect (fun x ↦ ‖f x‖) := by simp [cubeLpNormC_def]

lemma cubeLpNormC_two_sq (f : Ω[ι] → ℂ) :
    cubeLpNormC 2 f ^ 2 = cubeExpect (fun x ↦ ‖f x‖ ^ 2) := by
  rw [cubeLpNormC_eq_cubeLpNorm_norm, cubeLpNorm_two_sq]

@[simp] lemma cubeLpNormC_eq_zero_iff {p : ℝ} (hp : 0 < p) {f : Ω[ι] → ℂ} :
    cubeLpNormC p f = 0 ↔ f = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ cubeLpNormC_zero hp⟩
  have hpow : cubeExpect (fun x ↦ ‖f x‖ ^ p) = 0 := by
    rw [← cubeLpNormC_rpow hp, h, Real.zero_rpow hp.ne']
  rw [cubeExpect_eq_zero_iff_of_nonneg (fun x ↦ Real.rpow_nonneg (norm_nonneg (f x)) p)] at hpow
  ext x; exact norm_eq_zero.mp ((Real.rpow_eq_zero (norm_nonneg (f x)) hp.ne').mp (hpow x))

lemma cubeLpNormC_pos_iff {p : ℝ} (hp : 0 < p) {f : Ω[ι] → ℂ} : 0 < cubeLpNormC p f ↔ f ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (cubeLpNormC_nonneg p f), ne_comm]
  exact not_congr (cubeLpNormC_eq_zero_iff hp)

lemma cubeLpNormC_ofReal_eq_cubeLpNorm (p : ℝ) (f : Ω[ι] → ℝ) :
    cubeLpNormC p (fun x ↦ (f x : ℂ)) = cubeLpNorm p f := by
  simp only [cubeLpNormC_def, cubeLpNorm_def, Complex.norm_real, Real.norm_eq_abs]

lemma cubeLpNormC_eq_sum (p : ℝ) (f : Ω[ι] → ℂ) :
    cubeLpNormC p f = ((∑ x : Ω[ι], ‖f x‖ ^ p) / (2 : ℝ) ^ Fintype.card ι) ^ (1 / p) := by
  rw [cubeLpNormC_def, cubeExpect_def]

lemma cubeLpNormC_eq_integral_rpow (p : ℝ) (f : Ω[ι] → ℂ) :
    cubeLpNormC p f = (∫ x : Ω[ι], ‖f x‖ ^ p ∂uniformCubeMeasure ι) ^ (1 / p) := by
  rw [cubeLpNormC_def, integral_uniformCubeMeasure_eq_cubeExpect]

/-- Monotonicity of complex $L^p$ norms on the uniform Boolean hypercube:
$\|f\|_p \le \|f\|_q$ for $0 < p \le q$. -/
theorem cubeLpNormC_mono {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (f : Ω[ι] → ℂ) :
    cubeLpNormC p f ≤ cubeLpNormC q f := by
  rw [cubeLpNormC_eq_cubeLpNorm_norm, cubeLpNormC_eq_cubeLpNorm_norm]
  exact cubeLpNorm_mono hp hpq (fun x ↦ ‖f x‖)

/-- Minkowski triangle inequality for `BooleanFunction.cubeLpNormC` when $1 \le p$. -/
theorem cubeLpNormC_add_le {p : ℝ} (hp : 1 ≤ p) (f g : Ω[ι] → ℂ) :
    cubeLpNormC p (f + g) ≤ cubeLpNormC p f + cubeLpNormC p g := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have h1 : cubeLpNormC p (f + g) ≤ cubeLpNorm p ((fun x ↦ ‖f x‖) + fun x ↦ ‖g x‖) := by
    rw [cubeLpNormC_def, cubeLpNorm_def]
    refine Real.rpow_le_rpow
      (cubeExpect_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg _) p) ?_ (by positivity)
    refine cubeExpect_mono fun x ↦
      (Real.rpow_le_rpow (norm_nonneg _) (norm_add_le (f x) (g x)) hp0.le).trans_eq ?_
    simp only [Pi.add_apply, abs_of_nonneg (add_nonneg (norm_nonneg (f x)) (norm_nonneg (g x)))]
  exact h1.trans ((cubeLpNorm_add_le hp (fun x ↦ ‖f x‖) (fun x ↦ ‖g x‖)).trans_eq (by
    rw [cubeLpNormC_eq_cubeLpNorm_norm, cubeLpNormC_eq_cubeLpNorm_norm]))

/-- Finite-sum Minkowski inequality for `BooleanFunction.cubeLpNormC` when $1 \le p$. -/
theorem cubeLpNormC_sum_le {α : Type*} {p : ℝ} (hp : 1 ≤ p) (s : Finset α) (f : α → Ω[ι] → ℂ) :
    cubeLpNormC p (fun x ↦ ∑ a ∈ s, f a x) ≤ ∑ a ∈ s, cubeLpNormC p (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact (cubeLpNormC_zero (zero_lt_one.trans_le hp)).le
  | @insert a s ha ih =>
    rw [show (fun x ↦ ∑ b ∈ insert a s, f b x) = f a + fun x ↦ ∑ b ∈ s, f b x from
      funext fun x ↦ Finset.sum_insert ha, Finset.sum_insert ha]
    exact (cubeLpNormC_add_le hp (f a) _).trans (add_le_add le_rfl ih)

private lemma cubeLpNorm_rpow_eq {p c : ℝ} (hp : 0 < p) (hc : 0 < c) (f : Ω[ι] → ℂ) :
    cubeLpNorm (p / c) (fun x ↦ ‖f x‖ ^ c) = cubeLpNormC p f ^ c := by
  have hinner : (fun x : Ω[ι] ↦ |‖f x‖ ^ c| ^ (p / c)) = fun x ↦ ‖f x‖ ^ p := funext fun x ↦ by
    rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      ← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ p hc.ne']
  rw [cubeLpNorm_def, hinner, ← cubeLpNormC_rpow hp f, ← Real.rpow_mul (cubeLpNormC_nonneg p f)]
  congr 1; field_simp [hp.ne', hc.ne']

/-- **Hölder log-convexity (Lyapunov interpolation)** for `BooleanFunction.cubeLpNormC`:
if $1/r = (1 - \theta)/p + \theta/q$ with $p, q > 0$ and $\theta \in [0, 1]$, then
$\|f\|_r \le \|f\|_p^{1 - \theta}\,\|f\|_q^\theta$. -/
theorem cubeLpNormC_le_rpow_mul_rpow {p q r θ : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hr : 1 / r = (1 - θ) / p + θ / q) (f : Ω[ι] → ℂ) :
    cubeLpNormC r f ≤ cubeLpNormC p f ^ (1 - θ) * cubeLpNormC q f ^ θ := by
  rcases hθ0.eq_or_lt with rfl | hθpos
  · have : r = p := inv_inj.mp (by simpa [one_div] using hr); subst this; simp
  rcases hθ1.eq_or_lt with rfl | hθlt
  · have : r = q := inv_inj.mp (by simpa [one_div] using hr); subst this; simp
  have h1mθ : 0 < 1 - θ := sub_pos.mpr hθlt
  have hr_pos : 0 < r := one_div_pos.mp (hr ▸ add_pos (div_pos h1mθ hp) (div_pos hθpos hq))
  set a : ℝ := p / ((1 - θ) * r); set b : ℝ := q / (θ * r)
  have h1a : 1 / a = (1 - θ) * r / p := by dsimp [a]; field_simp [hp.ne', h1mθ.ne', hr_pos.ne']
  have h1b : 1 / b = θ * r / q := by dsimp [b]; field_simp [hq.ne', hθpos.ne', hr_pos.ne']
  have hab : 1 / a + 1 / b = 1 := by
    rw [h1a, h1b]
    have h' : ((1 - θ) / p + θ / q) * r = 1 := by rw [← hr, one_div_mul_cancel hr_pos.ne']
    linarith [show (1 - θ) * r / p + θ * r / q = ((1 - θ) / p + θ / q) * r by ring]
  have ha : 1 < a := (div_lt_one (show 0 < a by dsimp [a]; positivity)).mp
    (by linarith [show 0 < 1 / b by rw [h1b]; positivity])
  have hb : 1 < b := (div_lt_one (show 0 < b by dsimp [b]; positivity)).mp
    (by linarith [show 0 < 1 / a by rw [h1a]; positivity])
  have hmul : (fun x : Ω[ι] ↦ ‖f x‖ ^ r) =
      fun x ↦ ‖f x‖ ^ ((1 - θ) * r) * ‖f x‖ ^ (θ * r) := funext fun x ↦ by
    rcases eq_or_lt_of_le (norm_nonneg (f x)) with h0 | hpos
    · rw [← h0, Real.zero_rpow hr_pos.ne', Real.zero_rpow (mul_pos h1mθ hr_pos).ne', zero_mul]
    · rw [← Real.rpow_add hpos]; congr 1; ring
  have hhold := abs_cubeInner_le_cubeLpNorm_mul ha hb hab
    (fun x ↦ ‖f x‖ ^ ((1 - θ) * r)) (fun x ↦ ‖f x‖ ^ (θ * r))
  rw [cubeInner_def, abs_of_nonneg (cubeExpect_nonneg fun x ↦ mul_nonneg
    (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)), ← hmul] at hhold
  dsimp only [a, b] at hhold
  rw [cubeLpNorm_rpow_eq hp (mul_pos h1mθ hr_pos) f,
    cubeLpNorm_rpow_eq hq (mul_pos hθpos hr_pos) f] at hhold
  have hrhs := Real.rpow_le_rpow
    (cubeExpect_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg _) _) hhold (by positivity : 0 ≤ 1 / r)
  rw [← cubeLpNormC_def, Real.mul_rpow (Real.rpow_nonneg (cubeLpNormC_nonneg p f) _)
      (Real.rpow_nonneg (cubeLpNormC_nonneg q f) _),
    ← Real.rpow_mul (cubeLpNormC_nonneg p f), ← Real.rpow_mul (cubeLpNormC_nonneg q f)] at hrhs
  simpa only [mul_assoc, mul_one_div_cancel hr_pos.ne', mul_one] using hrhs

/-- Invariance of `BooleanFunction.cubeLpNormC` under any bijection between Boolean hypercubes. -/
theorem cubeLpNormC_comp_equiv {ι' : Type*} [Fintype ι'] (e : Ω[ι'] ≃ Ω[ι]) (p : ℝ)
    (f : Ω[ι] → ℂ) : cubeLpNormC p (fun x : Ω[ι'] ↦ f (e x)) = cubeLpNormC p f := by
  rw [cubeLpNormC_def, cubeLpNormC_def, cubeExpect_def, cubeExpect_def,
    fintype_card_eq_of_cube_equiv e, e.sum_comp (fun y ↦ ‖f y‖ ^ p)]

/-- `BooleanFunction.cubeLpNormC` is invariant under the antipodal involution. -/
@[simp] theorem cubeLpNormC_antipodal (p : ℝ) (f : Ω[ι] → ℂ) :
    cubeLpNormC p (fun x ↦ f (antipodal x)) = cubeLpNormC p f :=
  cubeLpNormC_comp_equiv antipodalEquiv p f

/-- On an empty index type, the $L^p$ norm of $f$ equals $\|f(x)\|$ at the unique point $x$. -/
theorem cubeLpNormC_eq_norm_of_isEmpty [IsEmpty ι] {p : ℝ} (hp : 0 < p) (f : Ω[ι] → ℂ)
    (x : Ω[ι]) : cubeLpNormC p f = ‖f x‖ := by
  rw [show f = fun _ : Ω[ι] ↦ f x from funext fun y ↦ congr_arg f (Subsingleton.elim y x),
    cubeLpNormC_const hp]

/-- On `Fin 0 → Bool`, the $L^p$ norm equals $\|f(\mathrm{Fin.elim0})\|$. -/
theorem cubeLpNormC_fin_zero_eq_norm {p : ℝ} (hp : 0 < p) (f : Ω[Fin 0] → ℂ) :
    cubeLpNormC p f = ‖f Fin.elim0‖ := cubeLpNormC_eq_norm_of_isEmpty hp f Fin.elim0

/-- Exact $L^p$ norm of a single-coordinate complex affine function
$x \mapsto a + b\,\chi_{\{i_0\}}(x)$. -/
theorem cubeLpNormC_affine_singleton (p : ℝ) (i₀ : ι) (a b : ℂ) :
    cubeLpNormC p (fun x ↦ a + b * (walshChar {i₀} x : ℂ)) =
      ((‖a + b‖ ^ p + ‖a - b‖ ^ p) / 2) ^ (1 / p) := by
  classical
  rw [cubeLpNormC_def, cubeExpect_eq_avg_sliceBool i₀]
  have hf : (fun y : {j : ι // j ≠ i₀} → Bool ↦
      ‖a + b * (walshChar {i₀} (sliceBool i₀ false y) : ℂ)‖ ^ p) =
      fun _ ↦ ‖a + b‖ ^ p := funext fun y ↦ by
    simp [walshChar_singleton, sliceBool_same, boolSign_false]
  have ht : (fun y : {j : ι // j ≠ i₀} → Bool ↦
      ‖a + b * (walshChar {i₀} (sliceBool i₀ true y) : ℂ)‖ ^ p) =
      fun _ ↦ ‖a - b‖ ^ p := funext fun y ↦ by
    simp [walshChar_singleton, sliceBool_same, boolSign_true, sub_eq_add_neg]
  rw [hf, ht, cubeExpect_const, cubeExpect_const]
end ComplexLpNorm

/-! ### Complex Walsh–Fourier Coefficients, Inversion, Plancherel, and Parseval -/

section ComplexFourier
variable {ι : Type*} [Fintype ι]
/-- Complex Walsh–Fourier coefficient $\widehat{f}(S) := \mathbb{E}_x[f(x)\,\chi_S(x)]$. -/
def fourierCoeffC (f : Ω[ι] → ℂ) (S : Finset ι) : ℂ :=
  cubeExpectC (fun x ↦ f x * (walshChar S x : ℂ))

lemma fourierCoeffC_def (f : Ω[ι] → ℂ) (S : Finset ι) :
    fourierCoeffC f S = cubeExpectC (fun x ↦ f x * (walshChar S x : ℂ)) := rfl

@[simp, grind =] lemma fourierCoeffC_zero (S : Finset ι) :
    fourierCoeffC (0 : Ω[ι] → ℂ) S = 0 := by simp [fourierCoeffC_def]

lemma fourierCoeffC_const (c : ℂ) (S : Finset ι) :
    fourierCoeffC (fun _ : Ω[ι] ↦ c) S = if S.Nonempty then 0 else c := by
  rw [fourierCoeffC_def, cubeExpectC_smul, cubeExpectC_ofReal, cubeExpect_walshChar]
  split_ifs <;> simp

lemma fourierCoeffC_add (f g : Ω[ι] → ℂ) (S : Finset ι) :
    fourierCoeffC (fun x ↦ f x + g x) S = fourierCoeffC f S + fourierCoeffC g S := by
  simp_rw [fourierCoeffC_def, add_mul, cubeExpectC_add]

lemma fourierCoeffC_sub (f g : Ω[ι] → ℂ) (S : Finset ι) :
    fourierCoeffC (fun x ↦ f x - g x) S = fourierCoeffC f S - fourierCoeffC g S := by
  simp_rw [fourierCoeffC_def, sub_mul, cubeExpectC_sub]

@[simp] lemma fourierCoeffC_neg (f : Ω[ι] → ℂ) (S : Finset ι) :
    fourierCoeffC (fun x ↦ -f x) S = -fourierCoeffC f S := by
  simp only [fourierCoeffC_def, neg_mul, cubeExpectC_neg]

lemma fourierCoeffC_smul (c : ℂ) (f : Ω[ι] → ℂ) (S : Finset ι) :
    fourierCoeffC (fun x ↦ c * f x) S = c * fourierCoeffC f S := by
  simp_rw [fourierCoeffC_def, mul_assoc, cubeExpectC_smul]

lemma fourierCoeffC_sum {α : Type*} (s : Finset α) (f : α → Ω[ι] → ℂ) (S : Finset ι) :
    fourierCoeffC (fun x ↦ ∑ a ∈ s, f a x) S = ∑ a ∈ s, fourierCoeffC (f a) S := by
  simp_rw [fourierCoeffC_def, Finset.sum_mul, cubeExpectC_sum]

@[simp, grind =] lemma fourierCoeffC_empty (f : Ω[ι] → ℂ) :
    fourierCoeffC f ∅ = cubeExpectC f := by simp [fourierCoeffC_def]

lemma fourierCoeffC_re_eq (f : Ω[ι] → ℂ) (S : Finset ι) :
    (fourierCoeffC f S).re = fourierCoeff (fun x ↦ (f x).re) S := by
  rw [fourierCoeffC_def, cubeExpectC_re_eq, fourierCoeff_def, cubeInner_def]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

lemma fourierCoeffC_im_eq (f : Ω[ι] → ℂ) (S : Finset ι) :
    (fourierCoeffC f S).im = fourierCoeff (fun x ↦ (f x).im) S := by
  rw [fourierCoeffC_def, cubeExpectC_im_eq, fourierCoeff_def, cubeInner_def]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]

lemma fourierCoeffC_conj (f : Ω[ι] → ℂ) (S : Finset ι) :
    fourierCoeffC (fun x ↦ starRingEnd ℂ (f x)) S = starRingEnd ℂ (fourierCoeffC f S) := by
  apply Complex.ext <;> simp [fourierCoeffC_re_eq, fourierCoeffC_im_eq]

lemma fourierCoeffC_ofReal (f : Ω[ι] → ℝ) (S : Finset ι) :
    fourierCoeffC (fun x ↦ (f x : ℂ)) S = (fourierCoeff f S : ℂ) := by
  rw [fourierCoeffC_def, fourierCoeff_def, cubeInner_def, ← cubeExpectC_ofReal]
  simp only [Complex.ofReal_mul]

lemma fourierCoeffC_walshChar [DecidableEq ι] (S T : Finset ι) :
    fourierCoeffC (fun x ↦ (walshChar S x : ℂ)) T = if S = T then 1 else 0 := by
  rw [fourierCoeffC_ofReal, fourierCoeff_walshChar]; split_ifs <;> simp

lemma fourierCoeffC_eq_integral (f : Ω[ι] → ℂ) (S : Finset ι) :
    fourierCoeffC f S = ∫ x : Ω[ι], f x * (walshChar S x : ℂ) ∂uniformCubeMeasure ι := by
  rw [fourierCoeffC_def, cubeExpectC_eq_integral]

lemma fourierCoeffC_antipodal (f : Ω[ι] → ℂ) (S : Finset ι) :
    fourierCoeffC (fun x ↦ f (antipodal x)) S = (-1 : ℂ) ^ S.card * fourierCoeffC f S := by
  rw [fourierCoeffC_def, ← cubeExpectC_antipodal]
  simp only [antipodal_antipodal, walshChar_antipodal, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_neg, Complex.ofReal_one]
  simp_rw [mul_left_comm _ ((-1 : ℂ) ^ S.card) _, cubeExpectC_smul, ← fourierCoeffC_def]

/-- Coordinate-reindexing law for complex Walsh–Fourier coefficients. -/
theorem fourierCoeffC_comp_equiv {ι' : Type*} [Fintype ι'] (e : ι' ≃ ι) (f : Ω[ι'] → ℂ)
    (S : Finset ι) :
    fourierCoeffC (fun x : Ω[ι] ↦ f (x ∘ e)) S = fourierCoeffC f (S.map e.symm.toEmbedding) := by
  let eΩ : Ω[ι] ≃ Ω[ι'] :=
    ⟨fun x ↦ x ∘ e, fun y ↦ y ∘ e.symm, fun x ↦ funext fun i ↦ by simp,
      fun y ↦ funext fun j ↦ by simp⟩
  have hwalsh : ∀ x : Ω[ι], walshChar S x = walshChar (S.map e.symm.toEmbedding) (eΩ x) :=
    fun x ↦ by rw [walshChar_def, walshChar_def, Finset.prod_map]
               exact Finset.prod_congr rfl fun i _ ↦ by simp [eΩ]
  rw [fourierCoeffC_def, fourierCoeffC_def]; simp_rw [hwalsh]
  exact cubeExpectC_comp_equiv eΩ (fun y ↦ f y * (walshChar (S.map e.symm.toEmbedding) y : ℂ))

/-- **Complex Walsh–Fourier inversion formula**:
$f(x) = \sum_{S \subseteq \iota} \widehat{f}(S)\,\chi_S(x)$. -/
theorem fourier_inversion_C (f : Ω[ι] → ℂ) (x : Ω[ι]) :
    f x = ∑ S : Finset ι, fourierCoeffC f S * (walshChar S x : ℂ) := by
  apply Complex.ext
  · rw [Complex.re_sum]
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      fourierCoeffC_re_eq] using fourier_inversion (fun y ↦ (f y).re) x
  · rw [Complex.im_sum]
    simpa only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
      fourierCoeffC_im_eq] using fourier_inversion (fun y ↦ (f y).im) x

/-- Uniqueness of complex functions with identical Walsh–Fourier coefficients. -/
theorem eq_of_fourierCoeffC_eq {f g : Ω[ι] → ℂ}
    (h : ∀ S : Finset ι, fourierCoeffC f S = fourierCoeffC g S) : f = g := by
  ext x; rw [fourier_inversion_C f x, fourier_inversion_C g x]
  exact Finset.sum_congr rfl fun S _ ↦ by rw [h S]

/-- **Complex Plancherel identity**:
$\mathbb{E}_x[f(x)\,\overline{g(x)}] = \sum_S \widehat{f}(S)\,\overline{\widehat{g}(S)}$. -/
theorem plancherel_C (f g : Ω[ι] → ℂ) :
    cubeExpectC (fun x ↦ f x * starRingEnd ℂ (g x)) =
      ∑ S : Finset ι, fourierCoeffC f S * starRingEnd ℂ (fourierCoeffC g S) := by
  conv_lhs => arg 1; ext x; rw [fourier_inversion_C f x, Finset.sum_mul]
  rw [cubeExpectC_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [show (fun x : Ω[ι] ↦ fourierCoeffC f S * (walshChar S x : ℂ) * starRingEnd ℂ (g x)) =
      fun x ↦ fourierCoeffC f S * (starRingEnd ℂ (g x) * (walshChar S x : ℂ)) from
      funext fun x ↦ by ring,
    cubeExpectC_smul, ← fourierCoeffC_def, fourierCoeffC_conj]

/-- **Complex Parseval identity**: $\|f\|_2^2 = \sum_{S \subseteq \iota} \|\widehat{f}(S)\|^2$. -/
theorem parseval_C (f : Ω[ι] → ℂ) :
    cubeLpNormC 2 f ^ 2 = ∑ S : Finset ι, ‖fourierCoeffC f S‖ ^ 2 := by
  have hre := congr_arg Complex.re (plancherel_C f f)
  rw [cubeExpectC_re_eq, Complex.re_sum] at hre
  have hnorm : ∀ z : ℂ, (z * starRingEnd ℂ z).re = ‖z‖ ^ 2 := fun z ↦ by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  simpa only [hnorm, ← cubeLpNormC_two_sq] using hre
end ComplexFourier

/-! ### Homogeneous Level Projections, Homogeneous Polynomials, and Bounded Degree -/

section LevelAndDegree
variable {ι : Type*} [Fintype ι]
/-- Complex homogeneous degree-$k$ Walsh–Fourier projection $f^{=k}$. -/
def fourierLevelProjC (k : ℕ) (f : Ω[ι] → ℂ) (x : Ω[ι]) : ℂ :=
  ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset ι), fourierCoeffC f S * (walshChar S x : ℂ)

lemma fourierLevelProjC_def (k : ℕ) (f : Ω[ι] → ℂ) (x : Ω[ι]) :
    fourierLevelProjC k f x = ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset ι),
      fourierCoeffC f S * (walshChar S x : ℂ) := rfl

/-- Walsh–Fourier coefficients of `BooleanFunction.fourierLevelProjC`. -/
@[simp, grind =] theorem fourierCoeffC_fourierLevelProjC (k : ℕ) (f : Ω[ι] → ℂ) (S : Finset ι) :
    fourierCoeffC (fourierLevelProjC k f) S = if S.card = k then fourierCoeffC f S else 0 := by
  classical
  change fourierCoeffC (fun x ↦ ∑ T ∈ Finset.powersetCard k (Finset.univ : Finset ι),
    fourierCoeffC f T * (walshChar T x : ℂ)) S = _
  rw [fourierCoeffC_sum]; simp_rw [fourierCoeffC_smul, fourierCoeffC_walshChar]
  split_ifs with hS
  · rw [Finset.sum_eq_single S (fun T _ hTS ↦ by simp [hTS])
      (fun hm ↦ absurd (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS⟩) hm)]; simp
  · exact Finset.sum_eq_zero fun T hT ↦ by
      simp [show T ≠ S from fun h ↦ hS (h ▸ (Finset.mem_powersetCard.mp hT).2)]

/-- Resolution of the identity: $\sum_{k = 0}^{|\iota|} f^{=k}(x) = f(x)$. -/
theorem sum_fourierLevelProjC_eq (f : Ω[ι] → ℂ) (x : Ω[ι]) :
    (∑ k ∈ Finset.range (Fintype.card ι + 1), fourierLevelProjC k f x) = f x := by
  rw [fourier_inversion_C f x]; simp_rw [fourierLevelProjC_def, ← Finset.univ_filter_card_eq]
  exact Finset.sum_fiberwise_of_maps_to
    (fun S _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le S.card_le_univ)) _

/-- Predicate asserting that $f$ is a homogeneous Walsh polynomial of degree $d$. -/
def IsWalshHomogeneous (d : ℕ) (f : Ω[ι] → ℂ) : Prop :=
  ∀ S : Finset ι, S.card ≠ d → fourierCoeffC f S = 0

lemma isWalshHomogeneous_def (d : ℕ) (f : Ω[ι] → ℂ) :
    IsWalshHomogeneous d f = (∀ S : Finset ι, S.card ≠ d → fourierCoeffC f S = 0) := rfl

@[simp, grind =] lemma isWalshHomogeneous_iff {d : ℕ} {f : Ω[ι] → ℂ} :
    IsWalshHomogeneous d f ↔ ∀ S : Finset ι, S.card ≠ d → fourierCoeffC f S = 0 := Iff.rfl

/-- A homogeneous degree-$d$ Walsh polynomial equals its level-$d$ expansion. -/
theorem IsWalshHomogeneous.eq_sum_powersetCard {d : ℕ} {f : Ω[ι] → ℂ}
    (hf : IsWalshHomogeneous d f) (x : Ω[ι]) :
    f x = ∑ S ∈ Finset.powersetCard d (Finset.univ : Finset ι),
      fourierCoeffC f S * (walshChar S x : ℂ) := by
  rw [fourier_inversion_C f x]; symm
  refine Finset.sum_subset (Finset.subset_univ _) fun S _ hnot ↦ ?_
  rw [hf S (fun heq ↦ hnot (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, heq⟩)), zero_mul]

/-- Characterization of homogeneous degree-$d$ Walsh polynomials as linear combinations of
degree-$d$ characters. -/
theorem isWalshHomogeneous_iff_exists_sum_powersetCard {d : ℕ} {f : Ω[ι] → ℂ} :
    IsWalshHomogeneous d f ↔ ∃ c : Finset ι → ℂ, ∀ x : Ω[ι],
      f x = ∑ S ∈ Finset.powersetCard d (Finset.univ : Finset ι), c S * (walshChar S x : ℂ) := by
  refine ⟨fun hf ↦ ⟨fourierCoeffC f, hf.eq_sum_powersetCard⟩, ?_⟩
  rintro ⟨c, hc⟩ S hS; classical
  rw [show f = fun x ↦ ∑ T ∈ Finset.powersetCard d (Finset.univ : Finset ι),
      c T * (walshChar T x : ℂ) from funext hc, fourierCoeffC_sum]
  exact Finset.sum_eq_zero fun T hT ↦ by
    rw [fourierCoeffC_smul, fourierCoeffC_walshChar]
    simp [show T ≠ S from fun h ↦ hS (h ▸ (Finset.mem_powersetCard.mp hT).2)]

lemma isWalshHomogeneous_zero (d : ℕ) : IsWalshHomogeneous d (0 : Ω[ι] → ℂ) :=
  fun S _ ↦ fourierCoeffC_zero S

lemma IsWalshHomogeneous.add {d : ℕ} {f g : Ω[ι] → ℂ}
    (hf : IsWalshHomogeneous d f) (hg : IsWalshHomogeneous d g) :
    IsWalshHomogeneous d (fun x ↦ f x + g x) :=
  fun S hS ↦ by rw [fourierCoeffC_add, hf S hS, hg S hS, add_zero]

lemma IsWalshHomogeneous.sub {d : ℕ} {f g : Ω[ι] → ℂ}
    (hf : IsWalshHomogeneous d f) (hg : IsWalshHomogeneous d g) :
    IsWalshHomogeneous d (fun x ↦ f x - g x) :=
  fun S hS ↦ by rw [fourierCoeffC_sub, hf S hS, hg S hS, sub_zero]

lemma IsWalshHomogeneous.smul {d : ℕ} (c : ℂ) {f : Ω[ι] → ℂ}
    (hf : IsWalshHomogeneous d f) : IsWalshHomogeneous d (fun x ↦ c * f x) :=
  fun S hS ↦ by rw [fourierCoeffC_smul, hf S hS, mul_zero]

lemma isWalshHomogeneous_sum {α : Type*} {d : ℕ} (s : Finset α) (f : α → Ω[ι] → ℂ)
    (hf : ∀ a ∈ s, IsWalshHomogeneous d (f a)) :
    IsWalshHomogeneous d (fun x ↦ ∑ a ∈ s, f a x) := fun S hS ↦ by
  rw [fourierCoeffC_sum]; exact Finset.sum_eq_zero fun a ha ↦ hf a ha S hS

lemma isWalshHomogeneous_walshChar {d : ℕ} {S : Finset ι} (hS : S.card = d) :
    IsWalshHomogeneous d (fun x ↦ (walshChar S x : ℂ)) := fun T hT ↦ by
  classical
  rw [fourierCoeffC_walshChar]; simp [show S ≠ T from fun h ↦ hT (h ▸ hS)]

lemma isWalshHomogeneous_fourierLevelProjC (k : ℕ) (f : Ω[ι] → ℂ) :
    IsWalshHomogeneous k (fourierLevelProjC k f) := fun S hS ↦ by simp [hS]

/-- Any homogeneous Walsh polynomial of degree strictly exceeding $|\iota|$ vanishes identically. -/
theorem IsWalshHomogeneous.eq_zero_of_lt {d : ℕ} {f : Ω[ι] → ℂ}
    (hf : IsWalshHomogeneous d f) (hd : Fintype.card ι < d) : f = 0 :=
  eq_of_fourierCoeffC_eq fun S ↦ by
    rw [fourierCoeffC_zero]; exact hf S (Nat.ne_of_lt (lt_of_le_of_lt S.card_le_univ hd))

/-- Coordinate reindexing preserves homogeneity of degree $d$. -/
theorem IsWalshHomogeneous.comp_equiv {ι' : Type*} [Fintype ι'] {d : ℕ} {f : Ω[ι'] → ℂ}
    (hf : IsWalshHomogeneous d f) (e : ι' ≃ ι) :
    IsWalshHomogeneous d (fun x : Ω[ι] ↦ f (x ∘ e)) := fun S hS ↦ by
  rw [fourierCoeffC_comp_equiv]; exact hf (S.map e.symm.toEmbedding) (by simpa using hS)

/-- Predicate asserting that $f$ has complex Walsh–Fourier degree at most $d$. -/
def HasFourierDegreeLEC (d : ℕ) (f : Ω[ι] → ℂ) : Prop :=
  ∀ S : Finset ι, d < S.card → fourierCoeffC f S = 0

lemma hasFourierDegreeLEC_def (d : ℕ) (f : Ω[ι] → ℂ) :
    HasFourierDegreeLEC d f = (∀ S : Finset ι, d < S.card → fourierCoeffC f S = 0) := rfl

@[simp, grind =] lemma hasFourierDegreeLEC_iff {d : ℕ} {f : Ω[ι] → ℂ} :
    HasFourierDegreeLEC d f ↔ ∀ S : Finset ι, d < S.card → fourierCoeffC f S = 0 := Iff.rfl

lemma HasFourierDegreeLEC.mono {d₁ d₂ : ℕ} {f : Ω[ι] → ℂ}
    (hf : HasFourierDegreeLEC d₁ f) (hd : d₁ ≤ d₂) : HasFourierDegreeLEC d₂ f :=
  fun S hS ↦ hf S (hd.trans_lt hS)

lemma HasFourierDegreeLEC.of_isWalshHomogeneous {d : ℕ} {f : Ω[ι] → ℂ}
    (hf : IsWalshHomogeneous d f) : HasFourierDegreeLEC d f := fun S hS ↦ hf S (ne_of_gt hS)

/-- A complex function of Fourier degree at most $d$ expands as $\sum_{k=0}^d f^{=k}$. -/
theorem HasFourierDegreeLEC.eq_sum_fourierLevelProjC {d : ℕ} {f : Ω[ι] → ℂ}
    (hf : HasFourierDegreeLEC d f) (x : Ω[ι]) :
    f x = ∑ k ∈ Finset.range (d + 1), fourierLevelProjC k f x := by
  rw [fourier_inversion_C f x]
  have hsub : (∑ S : Finset ι, fourierCoeffC f S * (walshChar S x : ℂ)) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ d),
        fourierCoeffC f S * (walshChar S x : ℂ) := by
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun S _ hnot ↦ ?_
    rw [hf S (lt_of_not_ge fun hle ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hle⟩)),
      zero_mul]
  rw [hsub, ← Finset.sum_fiberwise_of_maps_to (g := fun S : Finset ι ↦ S.card)
    (fun S hS ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hS).2))]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [fourierLevelProjC_def]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext S
  have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
    Finset.subset_univ]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.symm ▸ hkd, h⟩⟩

lemma hasFourierDegreeLEC_zero (d : ℕ) : HasFourierDegreeLEC d (0 : Ω[ι] → ℂ) :=
  fun S _ ↦ fourierCoeffC_zero S

lemma hasFourierDegreeLEC_const (d : ℕ) (c : ℂ) : HasFourierDegreeLEC d (fun _ : Ω[ι] ↦ c) :=
  fun S hS ↦ by simp [fourierCoeffC_const, Finset.card_pos.mp ((Nat.zero_le d).trans_lt hS)]

lemma HasFourierDegreeLEC.add {d : ℕ} {f g : Ω[ι] → ℂ}
    (hf : HasFourierDegreeLEC d f) (hg : HasFourierDegreeLEC d g) :
    HasFourierDegreeLEC d (fun x ↦ f x + g x) :=
  fun S hS ↦ by rw [fourierCoeffC_add, hf S hS, hg S hS, add_zero]

lemma HasFourierDegreeLEC.sub {d : ℕ} {f g : Ω[ι] → ℂ}
    (hf : HasFourierDegreeLEC d f) (hg : HasFourierDegreeLEC d g) :
    HasFourierDegreeLEC d (fun x ↦ f x - g x) :=
  fun S hS ↦ by rw [fourierCoeffC_sub, hf S hS, hg S hS, sub_zero]

lemma HasFourierDegreeLEC.neg {d : ℕ} {f : Ω[ι] → ℂ} (hf : HasFourierDegreeLEC d f) :
    HasFourierDegreeLEC d (fun x ↦ -f x) := fun S hS ↦ by rw [fourierCoeffC_neg, hf S hS, neg_zero]

lemma HasFourierDegreeLEC.smul {d : ℕ} (c : ℂ) {f : Ω[ι] → ℂ}
    (hf : HasFourierDegreeLEC d f) : HasFourierDegreeLEC d (fun x ↦ c * f x) :=
  fun S hS ↦ by rw [fourierCoeffC_smul, hf S hS, mul_zero]

lemma hasFourierDegreeLEC_walshChar {d : ℕ} {S : Finset ι} (hS : S.card ≤ d) :
    HasFourierDegreeLEC d (fun x ↦ (walshChar S x : ℂ)) := fun T hT ↦ by
  classical
  rw [fourierCoeffC_walshChar]; simp [show S ≠ T from fun h ↦ not_lt_of_ge hS (h ▸ hT)]
end LevelAndDegree

/-! ### Complex Noise Kernel and Complex Beckner–Ornstein–Uhlenbeck Noise Semigroup -/

section ComplexNoise
variable {ι : Type*} [Fintype ι]
/-- Complex product noise kernel
$K_z(x, y) := \prod_{i \in \iota} \frac{1 + z\,\sigma(x_i)\,\sigma(y_i)}{2}$. -/
def noiseKernelC (z : ℂ) (x y : Ω[ι]) : ℂ :=
  ∏ i : ι, (1 + z * (σ (x i) : ℂ) * (σ (y i) : ℂ)) / 2

lemma noiseKernelC_def (z : ℂ) (x y : Ω[ι]) :
    noiseKernelC z x y = ∏ i : ι, (1 + z * (σ (x i) : ℂ) * (σ (y i) : ℂ)) / 2 := rfl

/-- Walsh–Fourier expansion:
$K_z(x, y) = 2^{-|\iota|} \sum_{S \subseteq \iota} z^{|S|}\,\chi_S(x)\,\chi_S(y)$. -/
theorem noiseKernelC_eq_sum_walshChar (z : ℂ) (x y : Ω[ι]) :
    noiseKernelC z x y =
      (∑ S : Finset ι, z ^ S.card * (walshChar S x : ℂ) * (walshChar S y : ℂ)) /
        (2 : ℂ) ^ Fintype.card ι := by
  classical
  rw [noiseKernelC_def, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
    Finset.prod_one_add, Finset.powerset_univ]
  congr 1; refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [walshChar_def, walshChar_def, Complex.ofReal_prod, Complex.ofReal_prod,
    Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const]

@[simp] lemma noiseKernelC_ofReal (r : ℝ) (x y : Ω[ι]) :
    noiseKernelC (r : ℂ) x y = (noiseKernel r x y : ℂ) := by
  rw [noiseKernelC_def, noiseKernel_def, Complex.ofReal_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by push_cast; rfl

/-- Symmetry of the complex product noise kernel: $K_z(x, y) = K_z(y, x)$. -/
theorem noiseKernelC_symm (z : ℂ) (x y : Ω[ι]) : noiseKernelC z x y = noiseKernelC z y x := by
  rw [noiseKernelC_def, noiseKernelC_def]; exact Finset.prod_congr rfl fun i _ ↦ by ring

/-- The complex Beckner–Ornstein–Uhlenbeck noise operator
$T_z f(x) := \sum_{S \subseteq \iota} z^{|S|}\,\widehat{f}(S)\,\chi_S(x)$. -/
def complexNoiseOp (z : ℂ) (f : Ω[ι] → ℂ) (x : Ω[ι]) : ℂ :=
  ∑ S : Finset ι, z ^ S.card * fourierCoeffC f S * (walshChar S x : ℂ)

lemma complexNoiseOp_def (z : ℂ) (f : Ω[ι] → ℂ) (x : Ω[ι]) :
    complexNoiseOp z f x = ∑ S : Finset ι, z ^ S.card * fourierCoeffC f S * (walshChar S x : ℂ) :=
  rfl

/-- Spectral multiplier formula $\widehat{T_z f}(S) = z^{|S|}\,\widehat{f}(S)$. -/
@[simp, grind =] theorem fourierCoeffC_complexNoiseOp (z : ℂ) (f : Ω[ι] → ℂ) (S : Finset ι) :
    fourierCoeffC (complexNoiseOp z f) S = z ^ S.card * fourierCoeffC f S := by
  classical
  change fourierCoeffC
    (fun x ↦ ∑ T : Finset ι, (z ^ T.card * fourierCoeffC f T) * (walshChar T x : ℂ)) S = _
  rw [fourierCoeffC_sum]; simp_rw [fourierCoeffC_smul, fourierCoeffC_walshChar]
  rw [Finset.sum_eq_single S (fun T _ hTS ↦ by simp [hTS])
    (fun hS ↦ absurd (Finset.mem_univ S) hS)]; simp

/-- Walsh–Fourier characters are eigenfunctions of $T_z$ with eigenvalue $z^{|S|}$. -/
@[simp] theorem complexNoiseOp_walshChar (z : ℂ) (S : Finset ι) :
    complexNoiseOp z (fun x ↦ (walshChar S x : ℂ)) = fun x ↦ z ^ S.card * (walshChar S x : ℂ) := by
  classical
  ext x; rw [complexNoiseOp_def]; simp_rw [fourierCoeffC_walshChar]
  rw [Finset.sum_eq_single S (fun T _ hTS ↦ by simp [Ne.symm hTS])
    (fun hS ↦ absurd (Finset.mem_univ S) hS)]; simp

@[simp] lemma complexNoiseOp_const (z c : ℂ) : complexNoiseOp z (fun _ : Ω[ι] ↦ c) = fun _ ↦ c := by
  ext x; rw [complexNoiseOp_def, Finset.sum_eq_single ∅]
  · simp
  · intro S _ hS; simp [fourierCoeffC_const, Finset.ne_empty_iff_nonempty.mp hS]
  · exact fun h ↦ absurd (Finset.mem_univ ∅) h

@[simp, grind =] lemma complexNoiseOp_zero (z : ℂ) : complexNoiseOp z (0 : Ω[ι] → ℂ) = 0 := by
  ext x; simp [complexNoiseOp_def]

lemma complexNoiseOp_add (z : ℂ) (f g : Ω[ι] → ℂ) :
    complexNoiseOp z (fun x ↦ f x + g x) =
      fun x ↦ complexNoiseOp z f x + complexNoiseOp z g x := by
  ext x; simp only [complexNoiseOp_def, fourierCoeffC_add, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

lemma complexNoiseOp_sub (z : ℂ) (f g : Ω[ι] → ℂ) :
    complexNoiseOp z (fun x ↦ f x - g x) =
      fun x ↦ complexNoiseOp z f x - complexNoiseOp z g x := by
  ext x; simp only [complexNoiseOp_def, fourierCoeffC_sub, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

lemma complexNoiseOp_smul (z c : ℂ) (f : Ω[ι] → ℂ) :
    complexNoiseOp z (fun x ↦ c * f x) = fun x ↦ c * complexNoiseOp z f x := by
  ext x; simp only [complexNoiseOp_def, fourierCoeffC_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

lemma complexNoiseOp_sum {α : Type*} (z : ℂ) (s : Finset α) (f : α → Ω[ι] → ℂ) :
    complexNoiseOp z (fun x ↦ ∑ a ∈ s, f a x) = fun x ↦ ∑ a ∈ s, complexNoiseOp z (f a) x := by
  ext x; simp_rw [complexNoiseOp_def, fourierCoeffC_sum, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- At parameter $z = 1$, $T_1$ is the identity operator. -/
@[simp, grind =] theorem complexNoiseOp_one (f : Ω[ι] → ℂ) : complexNoiseOp 1 f = f := by
  ext x; simpa [complexNoiseOp_def] using (fourier_inversion_C f x).symm

/-- At parameter $z = 0$, $T_0 f$ is the constant function $\mathbb{E}[f]$. -/
@[simp, grind =] theorem complexNoiseOp_zero_param (f : Ω[ι] → ℂ) :
    complexNoiseOp 0 f = fun _ ↦ cubeExpectC f := by
  ext x; rw [complexNoiseOp_def, Finset.sum_eq_single ∅]
  · simp
  · intro S _ hS; simp [zero_pow (Finset.card_ne_zero.mpr (Finset.ne_empty_iff_nonempty.mp hS))]
  · exact fun h ↦ absurd (Finset.mem_univ ∅) h

/-- At parameter $z = -1$, $T_{-1} f(x) = f(\bar{x})$ evaluates $f$ at the antipodal point. -/
theorem complexNoiseOp_neg_one (f : Ω[ι] → ℂ) (x : Ω[ι]) :
    complexNoiseOp (-1) f x = f (antipodal x) := by
  rw [fourier_inversion_C f (antipodal x), complexNoiseOp_def]
  exact Finset.sum_congr rfl fun S _ ↦ by rw [walshChar_antipodal]; push_cast; ring

/-- Negating the complex parameter reflects evaluation: $T_{-z} f(x) = T_z f(\bar{x})$. -/
theorem complexNoiseOp_neg (z : ℂ) (f : Ω[ι] → ℂ) (x : Ω[ι]) :
    complexNoiseOp (-z) f x = complexNoiseOp z f (antipodal x) := by
  rw [complexNoiseOp_def, complexNoiseOp_def]
  exact Finset.sum_congr rfl fun S _ ↦ by
    rw [walshChar_antipodal, neg_eq_neg_one_mul z, mul_pow]; push_cast; ring

/-- **Complex semigroup composition law**: $T_{z_1}(T_{z_2} f) = T_{z_1 z_2} f$. -/
@[simp, grind =] theorem complexNoiseOp_complexNoiseOp (z₁ z₂ : ℂ) (f : Ω[ι] → ℂ) :
    complexNoiseOp z₁ (complexNoiseOp z₂ f) = complexNoiseOp (z₁ * z₂) f := by
  ext x; simp only [complexNoiseOp_def, fourierCoeffC_complexNoiseOp]
  exact Finset.sum_congr rfl fun S _ ↦ by rw [mul_pow]; ring

/-- On an empty index type, $T_z$ is the identity operator for every $z \in \mathbb{C}$. -/
theorem complexNoiseOp_of_isEmpty [IsEmpty ι] (z : ℂ) (f : Ω[ι] → ℂ) : complexNoiseOp z f = f :=
  eq_of_fourierCoeffC_eq fun S ↦ by
    rw [Finset.eq_empty_of_isEmpty S, fourierCoeffC_complexNoiseOp, Finset.card_empty, pow_zero,
      one_mul]

/-- A homogeneous degree-$d$ Walsh polynomial $h$ satisfies $T_z h = z^d \cdot h$. -/
theorem IsWalshHomogeneous.complexNoiseOp_eq {d : ℕ} {h : Ω[ι] → ℂ}
    (hh : IsWalshHomogeneous d h) (z : ℂ) : complexNoiseOp z h = z ^ d • h := by
  refine eq_of_fourierCoeffC_eq fun S ↦ ?_
  rw [fourierCoeffC_complexNoiseOp]
  change z ^ S.card * fourierCoeffC h S = fourierCoeffC (fun x ↦ z ^ d * h x) S
  rw [fourierCoeffC_smul]
  by_cases hcard : S.card = d
  · rw [hcard]
  · rw [hh S hcard, mul_zero, mul_zero]

/-- The complex noise operator preserves bounded Walsh–Fourier degree. -/
theorem HasFourierDegreeLEC.complexNoiseOp {d : ℕ} {f : Ω[ι] → ℂ}
    (hf : HasFourierDegreeLEC d f) (z : ℂ) : HasFourierDegreeLEC d (complexNoiseOp z f) :=
  fun S hS ↦ by rw [fourierCoeffC_complexNoiseOp, hf S hS, mul_zero]

/-- **Equivalence of spectral and product-kernel representations** over $\mathbb{C}$:
$T_z f(x) = \sum_{y \in \{0, 1\}^\iota} K_z(x, y)\,f(y)$. -/
theorem complexNoiseOp_eq_sum_noiseKernelC (z : ℂ) (f : Ω[ι] → ℂ) (x : Ω[ι]) :
    complexNoiseOp z f x = ∑ y : Ω[ι], noiseKernelC z x y * f y := by
  have hexp : ∀ y : Ω[ι], noiseKernelC z x y * f y =
      ∑ S : Finset ι, (z ^ S.card * (walshChar S x : ℂ)) * (f y * (walshChar S y : ℂ)) *
        ((2 : ℂ) ^ Fintype.card ι)⁻¹ := fun y ↦ by
    rw [noiseKernelC_eq_sum_walshChar, div_eq_mul_inv, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun S _ ↦ by ring
  simp_rw [hexp]; rw [Finset.sum_comm, complexNoiseOp_def]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum, ← div_eq_mul_inv, fourierCoeffC_def, cubeExpectC_def]
  ring

/-- Restriction of `complexNoiseOp` to real parameters and real functions equals `noiseOp`. -/
theorem complexNoiseOp_ofReal_eq_noiseOp (r : ℝ) (f : Ω[ι] → ℝ) (x : Ω[ι]) :
    complexNoiseOp (r : ℂ) (fun y ↦ (f y : ℂ)) x = (noiseOp r f x : ℂ) := by
  rw [complexNoiseOp_def, noiseOp_def, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun S _ ↦ by rw [fourierCoeffC_ofReal]; push_cast; rfl

/-- Pointwise triangle inequality $\|T_r f(x)\| \le T_r(\|f\|)(x)$ for $|r| \le 1$. -/
theorem norm_complexNoiseOp_real_le {r : ℝ} (hr : |r| ≤ 1) (f : Ω[ι] → ℂ) (x : Ω[ι]) :
    ‖complexNoiseOp (r : ℂ) f x‖ ≤ noiseOp r (fun y ↦ ‖f y‖) x := by
  rw [complexNoiseOp_eq_sum_noiseKernelC, noiseOp_eq_sum_noiseKernel]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ ↦ ?_)
  rw [noiseKernelC_ofReal, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (noiseKernel_nonneg hr x y)]

/-- **$L^p$ contractivity of $T_r$ on complex functions**: $\|T_r f\|_p \le \|f\|_p$ for
$1 \le p$ and $|r| \le 1$. -/
theorem cubeLpNormC_complexNoiseOp_real_le_of_abs_le_one {p r : ℝ} (hp : 1 ≤ p) (hr : |r| ≤ 1)
    (f : Ω[ι] → ℂ) : cubeLpNormC p (complexNoiseOp (r : ℂ) f) ≤ cubeLpNormC p f := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have h1 : cubeLpNormC p (complexNoiseOp (r : ℂ) f) ≤
      cubeLpNorm p (noiseOp r (fun y ↦ ‖f y‖)) := by
    rw [cubeLpNormC_def, cubeLpNorm_def]
    refine Real.rpow_le_rpow
      (cubeExpect_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg _) p) ?_ (by positivity)
    refine cubeExpect_mono fun x ↦ ?_
    rw [abs_of_nonneg (noiseOp_nonneg hr (f := fun y ↦ ‖f y‖) (fun y ↦ norm_nonneg (f y)) x)]
    exact Real.rpow_le_rpow (norm_nonneg _) (norm_complexNoiseOp_real_le hr f x) hp0.le
  exact h1.trans ((cubeLpNorm_noiseOp_le hp hr (fun y ↦ ‖f y‖)).trans_eq
    (cubeLpNormC_eq_cubeLpNorm_norm p f).symm)

/-! #### Coordinate-Slice Decompositions of the Complex Noise Operator -/

section SliceNoise
variable [DecidableEq ι]
private lemma noiseKernelC_sliceBool (i : ι) (z : ℂ) (b c : Bool)
    (y w : {j : ι // j ≠ i} → Bool) :
    noiseKernelC z (sliceBool i b y) (sliceBool i c w) =
      ((1 + z * (σ b : ℂ) * (σ c : ℂ)) / 2) * noiseKernelC z y w := by
  rw [noiseKernelC_def, noiseKernelC_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  congr 1
  · simp
  · refine Finset.prod_bij (fun j hj ↦ ⟨j, Finset.ne_of_mem_erase hj⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congr_arg Subtype.val h)
      (fun j _ ↦ ⟨j.val, Finset.mem_erase.mpr ⟨j.property, Finset.mem_univ j.val⟩, Subtype.ext rfl⟩)
      (fun j hj ↦ by simp [Finset.ne_of_mem_erase hj])

private lemma complexNoiseOp_sliceBool_eq (i : ι) (z : ℂ) (b : Bool) (f : Ω[ι] → ℂ)
    (y : {j : ι // j ≠ i} → Bool) :
    complexNoiseOp z f (sliceBool i b y) =
      ((1 + z * (σ b : ℂ)) / 2) * complexNoiseOp z (fun w ↦ f (sliceBool i false w)) y +
        ((1 - z * (σ b : ℂ)) / 2) * complexNoiseOp z (fun w ↦ f (sliceBool i true w)) y := by
  rw [complexNoiseOp_eq_sum_noiseKernelC, complexNoiseOp_eq_sum_noiseKernelC,
    complexNoiseOp_eq_sum_noiseKernelC,
    sum_boolCube_sliceBool_complex i (fun x ↦ noiseKernelC z (sliceBool i b y) x * f x)]
  simp only [noiseKernelC_sliceBool, boolSign_false, boolSign_true, Complex.ofReal_one,
    Complex.ofReal_neg, mul_one, mul_neg_one]
  rw [Finset.mul_sum, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun w _ ↦ by ring

/-- Coordinate-slice recursion for `BooleanFunction.complexNoiseOp` on $x_i = \mathrm{false}$. -/
theorem complexNoiseOp_sliceBool_false (i : ι) (z : ℂ) (f : Ω[ι] → ℂ)
    (y : {j : ι // j ≠ i} → Bool) :
    complexNoiseOp z f (sliceBool i false y) =
      (complexNoiseOp z (fun w ↦ f (sliceBool i false w)) y +
        complexNoiseOp z (fun w ↦ f (sliceBool i true w)) y) / 2 +
      z * ((complexNoiseOp z (fun w ↦ f (sliceBool i false w)) y -
        complexNoiseOp z (fun w ↦ f (sliceBool i true w)) y) / 2) := by
  rw [complexNoiseOp_sliceBool_eq, boolSign_false, Complex.ofReal_one]; ring

/-- Coordinate-slice recursion for `BooleanFunction.complexNoiseOp` on $x_i = \mathrm{true}$. -/
theorem complexNoiseOp_sliceBool_true (i : ι) (z : ℂ) (f : Ω[ι] → ℂ)
    (y : {j : ι // j ≠ i} → Bool) :
    complexNoiseOp z f (sliceBool i true y) =
      (complexNoiseOp z (fun w ↦ f (sliceBool i false w)) y +
        complexNoiseOp z (fun w ↦ f (sliceBool i true w)) y) / 2 -
      z * ((complexNoiseOp z (fun w ↦ f (sliceBool i false w)) y -
        complexNoiseOp z (fun w ↦ f (sliceBool i true w)) y) / 2) := by
  rw [complexNoiseOp_sliceBool_eq, boolSign_true, Complex.ofReal_neg, Complex.ofReal_one]; ring
end SliceNoise
end ComplexNoise

/-! ### Non-Vacuity and Sharpness Witnesses on `Fin 2 → Bool` -/

section Witnesses
/-- Positive witness for `BooleanFunction.IsWalshHomogeneous` on `Fin 2 → Bool`. -/
lemma exists_isWalshHomogeneous_one_fin_two :
    ∃ f : Ω[Fin 2] → ℂ, f ≠ 0 ∧ IsWalshHomogeneous 1 f := by
  refine ⟨fun x ↦ (walshChar ({0} : Finset (Fin 2)) x : ℂ), ?_,
    isWalshHomogeneous_walshChar (by simp)⟩
  intro h; have h0 := congr_fun h (fun _ ↦ false)
  simp [walshChar_singleton, boolSign_false] at h0

/-- Negative witness for `BooleanFunction.IsWalshHomogeneous` on `Fin 2 → Bool`. -/
lemma exists_not_isWalshHomogeneous_one_fin_two :
    ∃ f : Ω[Fin 2] → ℂ, ¬ IsWalshHomogeneous 1 f := by
  refine ⟨fun _ ↦ (1 : ℂ), fun h ↦ ?_⟩
  have h0 := h (∅ : Finset (Fin 2)) (by simp); simp at h0

/-- Positive witness for `BooleanFunction.HasFourierDegreeLEC` on `Fin 2 → Bool`. -/
lemma exists_hasFourierDegreeLEC_one_fin_two :
    ∃ f : Ω[Fin 2] → ℂ, f ≠ 0 ∧ HasFourierDegreeLEC 1 f := by
  refine ⟨fun x ↦ Complex.I * (walshChar ({0} : Finset (Fin 2)) x : ℂ), ?_,
    (hasFourierDegreeLEC_walshChar (by simp)).smul Complex.I⟩
  intro h; have h0 := congr_fun h (fun _ ↦ false)
  simp [walshChar_singleton, boolSign_false, Complex.I_ne_zero] at h0

/-- Negative witness for `BooleanFunction.HasFourierDegreeLEC` on `Fin 2 → Bool`. -/
lemma exists_not_hasFourierDegreeLEC_one_fin_two :
    ∃ f : Ω[Fin 2] → ℂ, ¬ HasFourierDegreeLEC 1 f := by
  refine ⟨fun x ↦ (walshChar (Finset.univ : Finset (Fin 2)) x : ℂ), fun h ↦ ?_⟩
  simpa [fourierCoeffC_walshChar] using h (Finset.univ : Finset (Fin 2)) (by simp)

/-- Sharpness witness for `BooleanFunction.cubeLpNormC_complexNoiseOp_real_le_of_abs_le_one`: at
$r = 2$, $T_2$ strictly expands the $L^2$ norm of $\chi_{\{0\}}$ on `Fin 2 → Bool`. -/
theorem exists_cubeLpNormC_two_lt_complexNoiseOp_two_fin_two :
    ∃ f : Ω[Fin 2] → ℂ, cubeLpNormC 2 f < cubeLpNormC 2 (complexNoiseOp (2 : ℂ) f) := by
  let f : Ω[Fin 2] → ℂ := fun x ↦ (walshChar ({0} : Finset (Fin 2)) x : ℂ)
  refine ⟨f, ?_⟩
  have h1 : cubeLpNormC 2 f ^ 2 = 1 := by
    rw [cubeLpNormC_two_sq]; simp [f, Complex.norm_real, Real.norm_eq_abs]
  have h2 : cubeLpNormC 2 (complexNoiseOp (2 : ℂ) f) ^ 2 = 4 := by
    rw [cubeLpNormC_two_sq, show complexNoiseOp (2 : ℂ) f =
      fun x ↦ (2 : ℂ) ^ ({0} : Finset (Fin 2)).card * (walshChar ({0} : Finset (Fin 2)) x : ℂ)
      from complexNoiseOp_walshChar (2 : ℂ) {0}]
    simp only [Finset.card_singleton, pow_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_walshChar, mul_one, cubeExpect_const]
    norm_num
  nlinarith [cubeLpNormC_nonneg 2 f, cubeLpNormC_nonneg 2 (complexNoiseOp (2 : ℂ) f)]
end Witnesses
end BooleanFunction
