module

public import PaperLib.Analysis.LaplaceTransform.WienerIkehara.Kernel
public import PaperLib.NumberTheory.Sieve.FejerSpacing

import Mathlib.MeasureTheory.Integral.Pi

/-!
# The Four-Dimensional Bombieri–Iwaniec Double Large Sieve and Huxley's Rescaled Variants

Fourier and overlap bounds for shifted 1D Fejér tent weights and rescaled bandlimited Schwartz
weights (`LaplaceTransform.bandlimitedWeight1D` and `LargeSieve.unitBandlimitedWeight1D`), the 4D
double exponential sum `LargeSieve.doubleExpSum`, spacing sum
`LargeSieve.doubleLargeSieveSpacingSum`, constant `LargeSieve.doubleLargeSieveConst`, auxiliary sums
`LargeSieve.fejerTentSum` and `LargeSieve.fejerDivSum`, and the 4D Bombieri–Iwaniec–Huxley Double
Large Sieve.

## Main declarations

- `LargeSieve.continuous_fejerWeight1D`, `LargeSieve.integral_fejerWeight1D_shift_stdExp`,
  `LargeSieve.integral_fejerWeight1D_shift_mul_le`, `LargeSieve.unitBandlimitedWeight1D`,
  `LargeSieve.one_le_unitBandlimitedWeight1D`.
- `LargeSieve.doubleExpSum`, `LargeSieve.doubleLargeSieveSpacingSum`,
  `LargeSieve.doubleLargeSieveConst`, `LargeSieve.fejerTentSum`, `LargeSieve.fejerDivSum`.
- `LargeSieve.norm_doubleExpSum_sq_le_doubleLargeSieve`,
  `LargeSieve.norm_doubleExpSum_sq_le_doubleLargeSieve_card`,
  `LargeSieve.norm_doubleExpSum_sq_le_doubleLargeSieve_rescaled`,
  `LargeSieve.norm_doubleExpSum_sq_le_doubleLargeSieve_secondSpacingScale`,
  `LargeSieve.norm_doubleExpSum_sq_le_doubleLargeSieve_secondSpacingCount`.

## References

* Shigeki Akiyama, *Asymptotic formula for balanced words*, arXiv:2103.13619 (2021) (source
  licensed under CC BY 4.0).
-/

public section

open scoped ComplexConjugate Finset
open MeasureTheory Set Filter CircleMethod LaplaceTransform
namespace LargeSieve

/-! ### Shifted 1D Fejér tent weights and rescaled bandlimited Schwartz weights -/
/-- Continuity of `LargeSieve.fejerWeight1D` on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_fejerWeight1D : Continuous fejerWeight1D := by
  rw [funext fejerWeight1D_eq_euclideanBartlettWeight]
  exact PaperLib.Real.continuous_euclideanBartlettWeight 1

/-- `LargeSieve.fejerWeight1D` vanishes when $1 \le |t|$. -/
theorem fejerWeight1D_eq_zero_of_le_abs {t : ℝ} (ht : 1 ≤ |t|) : fejerWeight1D t = 0 := by
  rw [fejerWeight1D_eq_euclideanBartlettWeight, PaperLib.Real.euclideanBartlettWeight_of_le_abs ht]

/-- For $\delta > 0$, `LargeSieve.fejerWeight1D (u / δ)` vanishes when $\delta \le |u|$. -/
theorem fejerWeight1D_div_eq_zero_of_le_abs {δ u : ℝ} (hδ : 0 < δ) (hu : δ ≤ |u|) :
    fejerWeight1D (u / δ) = 0 := by
  rw [fejerWeight1D_div_eq_euclideanBartlettWeight hδ,
    PaperLib.Real.euclideanBartlettWeight_of_le_abs hu]

/-- Nonnegativity $0 \le w_{\mathrm{Fej}}(t)$ on $\mathbb{R}$. -/
theorem fejerWeight1D_nonneg (t : ℝ) : 0 ≤ fejerWeight1D t :=
  (fejerWeight1D_eq_euclideanBartlettWeight t).symm ▸
    PaperLib.Real.euclideanBartlettWeight_nonneg 1 t

/-- Upper bound $w_{\mathrm{Fej}}(t) \le 1$ on $\mathbb{R}$. -/
theorem fejerWeight1D_le_one (t : ℝ) : fejerWeight1D t ≤ 1 :=
  (fejerWeight1D_eq_euclideanBartlettWeight t).symm ▸
    PaperLib.Real.euclideanBartlettWeight_le_one 1 t

/-- Evenness $K_R(-u) = K_R(u)$ of `LargeSieve.fejerKernelRescaled1D` for $R > 0$. -/
theorem fejerKernelRescaled1D_neg {R : ℝ} (hR : 0 < R) (u : ℝ) :
    fejerKernelRescaled1D R (-u) = fejerKernelRescaled1D R u := by
  rw [fejerKernelRescaled1D_eq_euclideanFejerKernel hR,
    fejerKernelRescaled1D_eq_euclideanFejerKernel hR, PaperLib.Real.euclideanFejerKernel_neg]

/-- Integrability of $\alpha \mapsto w_{\mathrm{Fej}}((\alpha - x)/\delta)$ for $\delta > 0$. -/
theorem integrable_fejerWeight1D_shift {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    Integrable (fun α : ℝ ↦ fejerWeight1D ((α - x) / δ)) volume := by
  simp_rw [fejerWeight1D_div_eq_euclideanBartlettWeight hδ]
  exact (PaperLib.Real.integrable_euclideanBartlettWeight δ).comp_sub_right x

/-- Integrability of $\alpha \mapsto w_{\mathrm{Fej}}((\alpha - x)/\delta)\,e(y\alpha)$ for
$\delta > 0$. -/
theorem integrable_fejerWeight1D_shift_stdExp {δ : ℝ} (hδ : 0 < δ) (x y : ℝ) :
    Integrable (fun α : ℝ ↦ (fejerWeight1D ((α - x) / δ) : ℂ) * stdExp (y * α)) volume := by
  refine (integrable_fejerWeight1D_shift hδ x).mono'
    (by fun_prop : Continuous _).aestronglyMeasurable (Eventually.of_forall fun α ↦ ?_)
  rw [norm_mul, Complex.norm_of_nonneg (fejerWeight1D_nonneg _), norm_stdExp, mul_one]

/-- Full-line Fourier transform $\int_{\mathbb{R}} w_{\mathrm{Fej}}((\alpha - x)/\delta)\,e(y\alpha)
\,d\alpha = e(x y)\,K_\delta(y)$ for $\delta > 0$. -/
theorem integral_fejerWeight1D_shift_stdExp {δ : ℝ} (hδ : 0 < δ) (x y : ℝ) :
    (∫ α : ℝ, (fejerWeight1D ((α - x) / δ) : ℂ) * stdExp (y * α)) =
      stdExp (x * y) * (fejerKernelRescaled1D δ y : ℂ) := by
  have h_shift : (∫ α : ℝ, (fejerWeight1D ((α - x) / δ) : ℂ) * stdExp (y * α)) =
      ∫ u : ℝ, (fejerWeight1D (u / δ) : ℂ) * stdExp (y * (u + x)) := by
    simpa only [add_sub_cancel_right] using
      (MeasureTheory.integral_add_right_eq_self
        (fun α : ℝ ↦ (fejerWeight1D ((α - x) / δ) : ℂ) * stdExp (y * α)) x).symm
  have h_pull : (∫ u : ℝ, (fejerWeight1D (u / δ) : ℂ) * stdExp (y * (u + x))) =
      stdExp (x * y) * ∫ u : ℝ, (PaperLib.Real.euclideanBartlettWeight δ u : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * u * y) := by
    rw [← MeasureTheory.integral_const_mul]
    refine congr_arg _ (funext fun u ↦ ?_)
    rw [fejerWeight1D_div_eq_euclideanBartlettWeight hδ,
      show y * (u + x) = x * y + y * u by ring, stdExp_add, stdExp_def (y * u)]
    have h_arg : 2 * Real.pi * Complex.I * ((y * u : ℝ) : ℂ) =
        2 * Real.pi * Complex.I * (u : ℂ) * (y : ℂ) := by push_cast; ring
    rw [h_arg]; ring
  rw [h_shift, h_pull, PaperLib.Real.integral_euclideanBartlettWeight_mul_cexp hδ y,
    fejerKernelRescaled1D_eq_euclideanFejerKernel hδ]

/-- Integrability of the product of two shifted Fejér tent weights for $\delta > 0$. -/
theorem integrable_fejerWeight1D_shift_mul {δ : ℝ} (hδ : 0 < δ) (x x' : ℝ) : Integrable (fun α : ℝ ↦
      fejerWeight1D ((α - x) / δ) * fejerWeight1D ((α - x') / δ)) volume := by
  refine (integrable_fejerWeight1D_shift hδ x).mono'
    (by fun_prop : Continuous _).aestronglyMeasurable (Eventually.of_forall fun α ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (fejerWeight1D_nonneg _) (fejerWeight1D_nonneg _))]
  exact mul_le_of_le_one_right (fejerWeight1D_nonneg _) (fejerWeight1D_le_one _)

/-- Disjointness of shifted Fejér tent weights when $2\delta \le |x - x'|$. -/
theorem fejerWeight1D_shift_mul_eq_zero_of_lt_dist {δ x x' : ℝ}
    (hδ : 0 < δ) (h_far : 2 * δ ≤ |x - x'|) (α : ℝ) :
    fejerWeight1D ((α - x) / δ) * fejerWeight1D ((α - x') / δ) = 0 := by
  by_cases h1 : δ ≤ |α - x|
  · rw [fejerWeight1D_div_eq_zero_of_le_abs hδ h1, zero_mul]
  · push Not at h1
    have h2 : δ ≤ |α - x'| := by
      have h_tri : |x - x'| ≤ |α - x| + |α - x'| := by
        rw [show x - x' = (α - x') - (α - x) by ring]; exact (abs_sub _ _).trans (by rw [add_comm])
      linarith
    rw [fejerWeight1D_div_eq_zero_of_le_abs hδ h2, mul_zero]

/-- Overlap integral bound $\int_{\mathbb{R}} w_{\mathrm{Fej}}((\alpha - x)/\delta)
w_{\mathrm{Fej}}((\alpha - x')/\delta)\,d\alpha \le 2\delta$ for $\delta > 0$. -/
theorem integral_fejerWeight1D_shift_mul_le {δ : ℝ} (hδ : 0 < δ) (x x' : ℝ) :
    (∫ α : ℝ, fejerWeight1D ((α - x) / δ) * fejerWeight1D ((α - x') / δ)) ≤ 2 * δ := by
  have h_le : (∫ α : ℝ, fejerWeight1D ((α - x) / δ) * fejerWeight1D ((α - x') / δ)) ≤
      ∫ α : ℝ, fejerWeight1D ((α - x) / δ) :=
    integral_mono (integrable_fejerWeight1D_shift_mul hδ x x')
      (integrable_fejerWeight1D_shift hδ x) fun α ↦
      mul_le_of_le_one_right (fejerWeight1D_nonneg _) (fejerWeight1D_le_one _)
  have h_int : (∫ α : ℝ, fejerWeight1D ((α - x) / δ)) = δ := by
    have h0 := congr_arg Complex.re (integral_fejerWeight1D_shift_stdExp hδ x 0)
    simp only [mul_zero, zero_mul, stdExp_zero, mul_one, one_mul, integral_complex_ofReal,
      Complex.ofReal_re, fejerKernelRescaled1D_eq_euclideanFejerKernel hδ,
      PaperLib.Real.euclideanFejerKernel_zero_right hδ] at h0
    exact h0
  linarith

private lemma norm_fourierIntegral_div_le_of_nonneg {w : ℝ → ℝ} (hw : ∀ t, 0 ≤ w t)
    {T : ℝ} (hT : 0 < T) (u : ℝ) :
    ‖∫ α : ℝ, (w (α / T) : ℂ) * stdExp (u * α)‖ ≤ T * ∫ t : ℝ, w t := by
  have h1 := norm_integral_le_integral_norm
    (f := fun α : ℝ ↦ (w (α / T) : ℂ) * stdExp (u * α)) (μ := volume)
  have h2 : (∫ α : ℝ, ‖(w (α / T) : ℂ) * stdExp (u * α)‖) = ∫ α : ℝ, w (α / T) :=
    integral_congr_ae (Eventually.of_forall fun α ↦ by
      dsimp only; rw [norm_mul, Complex.norm_of_nonneg (hw _), norm_stdExp, mul_one])
  have h3 := Measure.integral_comp_div w T
  rw [abs_of_pos hT, smul_eq_mul] at h3
  exact h1.trans_eq (h2.trans h3)

private lemma integrable_div_stdExp_of_nonneg {w : ℝ → ℝ} (hw_nn : ∀ t, 0 ≤ w t)
    (hw_cont : Continuous w) (hw_int : Integrable w volume) {T : ℝ} (hT : 0 < T) (u : ℝ) :
    Integrable (fun α : ℝ ↦ (w (α / T) : ℂ) * stdExp (u * α)) volume := by
  refine (hw_int.comp_div hT.ne').mono'
    ((Complex.continuous_ofReal.comp (hw_cont.comp (continuous_id.div_const T))).mul
      (continuous_stdExp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
    (Eventually.of_forall fun α ↦ ?_)
  rw [norm_mul, Complex.norm_of_nonneg (hw_nn _), norm_stdExp, mul_one]

private lemma fourierIntegral_bandlimitedWeight1D_stdExp_eq_zero {u : ℝ} (hu : 1 ≤ |u|) :
    (∫ v : ℝ, (bandlimitedWeight1D v : ℂ) * stdExp (u * v)) = 0 := by
  have hneg : 1 ≤ |-u| := by rwa [abs_neg]
  refine (integral_congr_ae (Eventually.of_forall fun v ↦ ?_)).trans
    (fourierIntegral_bandlimitedWeight1D_eq_zero hneg)
  rw [stdExp_def]; congr 2; push_cast; ring

/-- For $T > 0$ and $T^{-1} \le |u|$, $\int_{\mathbb{R}} w_1(\alpha / T)\,e(u\alpha)\,d\alpha = 0$
for `LaplaceTransform.bandlimitedWeight1D`. -/
theorem fourierIntegral_bandlimitedWeight1D_div_eq_zero {T u : ℝ} (hT : 0 < T) (hu : T⁻¹ ≤ |u|) :
    (∫ α : ℝ, (bandlimitedWeight1D (α / T) : ℂ) * stdExp (u * α)) = 0 := by
  have h_sub := Measure.integral_comp_div
    (fun v : ℝ ↦ (bandlimitedWeight1D v : ℂ) * stdExp ((T * u) * v)) T
  have h_congr : (∫ α : ℝ, (bandlimitedWeight1D (α / T) : ℂ) * stdExp (u * α)) =
      ∫ α : ℝ, (bandlimitedWeight1D (α / T) : ℂ) * stdExp ((T * u) * (α / T)) :=
    integral_congr_ae (Eventually.of_forall fun α ↦ by
      dsimp only; congr 2; field_simp [hT.ne'])
  have hTu : 1 ≤ |T * u| := calc
    (1 : ℝ) = T * T⁻¹ := (mul_inv_cancel₀ hT.ne').symm
    _ ≤ T * |u| := mul_le_mul_of_nonneg_left hu hT.le
    _ = |T * u| := by rw [abs_mul, abs_of_pos hT]
  rw [h_congr, h_sub, fourierIntegral_bandlimitedWeight1D_stdExp_eq_zero hTu, smul_zero]

/-- Norm bound on the rescaled Fourier integral of `LaplaceTransform.bandlimitedWeight1D`. -/
theorem norm_fourierIntegral_bandlimitedWeight1D_div_le {T : ℝ} (hT : 0 < T) (u : ℝ) :
    ‖∫ α : ℝ, (bandlimitedWeight1D (α / T) : ℂ) * stdExp (u * α)‖ ≤
      T * ∫ t : ℝ, bandlimitedWeight1D t :=
  norm_fourierIntegral_div_le_of_nonneg bandlimitedWeight1D_nonneg hT u

/-- Integrability of $\alpha \mapsto w_1(\alpha / T)\,e(u\alpha)$ for $T > 0$. -/
theorem integrable_bandlimitedWeight1D_div_stdExp {T : ℝ} (hT : 0 < T) (u : ℝ) :
    Integrable (fun α : ℝ ↦ (bandlimitedWeight1D (α / T) : ℂ) * stdExp (u * α)) volume :=
  integrable_div_stdExp_of_nonneg bandlimitedWeight1D_nonneg continuous_bandlimitedWeight1D
    integrable_bandlimitedWeight1D hT u

/-- Four-dimensional inner-product factorization $e(u \cdot v) = \prod_{i=0}^3 e(u_i v_i)$. -/
theorem stdExp_dotProduct_four (u v : Fin 4 → ℝ) :
    stdExp (u ⬝ᵥ v) = ∏ i : Fin 4, stdExp (u i * v i) := by
  simp only [dotProduct, Fin.sum_univ_four, Fin.prod_univ_four]
  rw [stdExp_add, stdExp_add, stdExp_add]

/-! ### Unit-majorant bandlimited weight constructed from `LaplaceTransform.bandlimitedWeight1D` -/
private lemma exists_pos_bandlimitedWeight1D : ∃ x₀ : ℝ, 0 < bandlimitedWeight1D x₀ := by
  by_contra! h_le
  have h_zero : ∀ t : ℝ, bandlimitedWeight1D t = 0 := fun t ↦
    le_antisymm (h_le t) (bandlimitedWeight1D_nonneg t)
  exact integral_bandlimitedWeight1D_pos.ne' (by simp [h_zero])

/-- Point $x_0 \in \mathbb{R}$ where `LaplaceTransform.bandlimitedWeight1D` is strictly positive. -/
noncomputable def bwCenter : ℝ := Classical.choose exists_pos_bandlimitedWeight1D

/-- Strict positivity of `LaplaceTransform.bandlimitedWeight1D` at `LargeSieve.bwCenter`. -/
theorem bwCenter_pos : 0 < bandlimitedWeight1D bwCenter :=
  Classical.choose_spec exists_pos_bandlimitedWeight1D

private lemma exists_radius_bandlimitedWeight1D : ∃ η : ℝ, 0 < η ∧ ∀ y : ℝ, |y - bwCenter| < η →
      bandlimitedWeight1D bwCenter / 2 ≤ bandlimitedWeight1D y := by
  obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp continuous_bandlimitedWeight1D.continuousAt
    (bandlimitedWeight1D bwCenter / 2) (half_pos bwCenter_pos)
  refine ⟨η, hη_pos, fun y hy ↦ ?_⟩
  have hd := hη (by simpa [Real.dist_eq] using hy)
  linarith [(abs_lt.mp (by simpa [Real.dist_eq] using hd)).1]

/-- Continuity radius $\eta > 0$ around `LargeSieve.bwCenter` where $w_1(y) \ge w_1(x_0)/2$. -/
noncomputable def bwRadius : ℝ := Classical.choose exists_radius_bandlimitedWeight1D

/-- Specification of `LargeSieve.bwRadius`: strict positivity and half-maximum lower bound on the
ball around `LargeSieve.bwCenter`. -/
theorem bwRadius_spec : 0 < bwRadius ∧ ∀ y : ℝ, |y - bwCenter| < bwRadius →
    bandlimitedWeight1D bwCenter / 2 ≤ bandlimitedWeight1D y :=
  Classical.choose_spec exists_radius_bandlimitedWeight1D

/-- Net subdivision count $M = \lceil 2 / \eta \rceil_+ + 1$ for `unitBandlimitedWeight1D`. -/
noncomputable def bwGridCount : ℕ := ⌈2 / bwRadius⌉₊ + 1

/-- Definitional unfolding of `LargeSieve.bwGridCount`. -/
theorem bwGridCount_def : bwGridCount = ⌈2 / bwRadius⌉₊ + 1 := by rfl

/-- Grid node $t_j = -1 + 2 j / M$ for `LargeSieve.unitBandlimitedWeight1D`. -/
noncomputable def bwGridPt (j : ℕ) : ℝ := -1 + 2 * (j : ℝ) / (bwGridCount : ℝ)

/-- Definitional unfolding of `LargeSieve.bwGridPt`. -/
theorem bwGridPt_def (j : ℕ) : bwGridPt j = -1 + 2 * (j : ℝ) / (bwGridCount : ℝ) := by rfl

/-- Nonnegative bandlimited Schwartz weight $w_{\mathrm{BL}}$ normalized from translates of
`LaplaceTransform.bandlimitedWeight1D` so that $w_{\mathrm{BL}}(v) \ge 1$ on $[-1, 1]$. -/
noncomputable def unitBandlimitedWeight1D (v : ℝ) : ℝ :=
  (2 / bandlimitedWeight1D bwCenter) *
    ∑ j ∈ Finset.Icc 0 bwGridCount, bandlimitedWeight1D (v - bwGridPt j + bwCenter)

/-- Definitional unfolding of `LargeSieve.unitBandlimitedWeight1D`. -/
theorem unitBandlimitedWeight1D_def (v : ℝ) : unitBandlimitedWeight1D v =
    (2 / bandlimitedWeight1D bwCenter) *
      ∑ j ∈ Finset.Icc 0 bwGridCount, bandlimitedWeight1D (v - bwGridPt j + bwCenter) := by rfl

/-- Nonnegativity of `LargeSieve.unitBandlimitedWeight1D` on $\mathbb{R}$. -/
theorem unitBandlimitedWeight1D_nonneg (v : ℝ) : 0 ≤ unitBandlimitedWeight1D v :=
  mul_nonneg (div_nonneg zero_le_two bwCenter_pos.le)
    (Finset.sum_nonneg fun _ _ ↦ bandlimitedWeight1D_nonneg _)

/-- Continuity of `LargeSieve.unitBandlimitedWeight1D` on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_unitBandlimitedWeight1D : Continuous unitBandlimitedWeight1D := by
  rw [funext unitBandlimitedWeight1D_def]; fun_prop

/-- Integrability of `LargeSieve.unitBandlimitedWeight1D` on $\mathbb{R}$. -/
theorem integrable_unitBandlimitedWeight1D : Integrable unitBandlimitedWeight1D volume := by
  rw [funext unitBandlimitedWeight1D_def]
  refine (MeasureTheory.integrable_finsetSum _ fun j _ ↦ ?_).const_mul _
  exact (integrable_bandlimitedWeight1D.comp_add_right bwCenter).comp_sub_right (bwGridPt j)

/-- Lower bound $1 \le w_{\mathrm{sieve}}(v)$ on $[-1, 1]$. -/
theorem one_le_unitBandlimitedWeight1D {v : ℝ} (hv : |v| ≤ 1) : 1 ≤ unitBandlimitedWeight1D v := by
  obtain ⟨hv1, hv2⟩ := abs_le.mp hv
  have hM_pos : (0 : ℝ) < bwGridCount := Nat.cast_pos.mpr (Nat.succ_pos _)
  set t : ℝ := (v + 1) * (bwGridCount : ℝ) / 2
  have ht0 : 0 ≤ t := div_nonneg (mul_nonneg (by linarith) hM_pos.le) zero_le_two
  have htM : t ≤ bwGridCount := by dsimp [t]; nlinarith
  let j₀ : ℕ := ⌊t⌋₊
  have hj₀_mem : j₀ ∈ Finset.Icc 0 bwGridCount :=
    Finset.mem_Icc.mpr ⟨Nat.zero_le j₀, Nat.floor_le_of_le htM⟩
  have hj₀_le : (j₀ : ℝ) ≤ t := Nat.floor_le ht0
  have ht_lt : t < (j₀ : ℝ) + 1 := Nat.lt_floor_add_one t
  have h_step : 2 / (bwGridCount : ℝ) < bwRadius := by
    have hη : 0 < bwRadius := bwRadius_spec.1
    have hgt : 2 / bwRadius < bwGridCount := by
      dsimp [bwGridCount]; push_cast; exact lt_of_le_of_lt (Nat.le_ceil _) (lt_add_one _)
    exact (div_lt_iff₀ hM_pos).mpr (((div_lt_iff₀ hη).mp hgt).trans_eq (mul_comm _ _))
  have hv_eq : v = -1 + 2 * t / (bwGridCount : ℝ) := by dsimp [t]; field_simp [hM_pos.ne']; ring
  have h_diff_nn : 0 ≤ v - bwGridPt j₀ := by
    dsimp [bwGridPt]; rw [hv_eq]
    linarith [div_le_div_of_nonneg_right (by linarith : 2 * (j₀ : ℝ) ≤ 2 * t) hM_pos.le]
  have h_diff_lt : v - bwGridPt j₀ < bwRadius := by
    have hlt2 : v - bwGridPt j₀ < 2 / (bwGridCount : ℝ) := by
      dsimp [bwGridPt]; rw [hv_eq]
      have hdiv : 2 * (t - (j₀ : ℝ)) / bwGridCount < 2 / bwGridCount :=
        (div_lt_div_iff_of_pos_right hM_pos).mpr (by linarith)
      linarith [show (-1 + 2 * t / bwGridCount) - (-1 + 2 * (j₀ : ℝ) / bwGridCount) =
        2 * (t - (j₀ : ℝ)) / bwGridCount by ring]
    exact hlt2.trans h_step
  have h_near : |(v - bwGridPt j₀ + bwCenter) - bwCenter| < bwRadius := by
    rw [add_sub_cancel_right, abs_of_nonneg h_diff_nn]; exact h_diff_lt
  have h_sum : bandlimitedWeight1D bwCenter / 2 ≤
      ∑ j ∈ Finset.Icc 0 bwGridCount, bandlimitedWeight1D (v - bwGridPt j + bwCenter) :=
    (bwRadius_spec.2 _ h_near).trans
      (Finset.single_le_sum (f := fun j ↦ bandlimitedWeight1D (v - bwGridPt j + bwCenter))
        (fun _ _ ↦ bandlimitedWeight1D_nonneg _) hj₀_mem)
  rw [unitBandlimitedWeight1D_def]
  calc (1 : ℝ) = (2 / bandlimitedWeight1D bwCenter) * (bandlimitedWeight1D bwCenter / 2) := by
        field_simp [bwCenter_pos.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left h_sum (div_nonneg zero_le_two bwCenter_pos.le)

/-- Total mass lower bound $2 \le \int_{\mathbb{R}} w_{\mathrm{sieve}}(t)\,dt$. -/
theorem two_le_integral_unitBandlimitedWeight1D : 2 ≤ ∫ t : ℝ, unitBandlimitedWeight1D t := by
  have h1 : (2 : ℝ) = ∫ _ in Icc (-1 : ℝ) 1, (1 : ℝ) := by
    rw [MeasureTheory.setIntegral_const, Real.volume_real_Icc_of_le (by norm_num), smul_eq_mul]
    ring
  have h2 : (∫ _ in Icc (-1 : ℝ) 1, (1 : ℝ)) ≤ ∫ t in Icc (-1 : ℝ) 1, unitBandlimitedWeight1D t :=
    MeasureTheory.setIntegral_mono_on (integrableOn_const (by simp))
      integrable_unitBandlimitedWeight1D.integrableOn measurableSet_Icc
      fun t ht ↦ one_le_unitBandlimitedWeight1D (abs_le.mpr ht)
  have h3 : (∫ t in Icc (-1 : ℝ) 1, unitBandlimitedWeight1D t) ≤
      ∫ t : ℝ, unitBandlimitedWeight1D t :=
    MeasureTheory.setIntegral_le_integral integrable_unitBandlimitedWeight1D
      (Eventually.of_forall unitBandlimitedWeight1D_nonneg)
  exact h1.trans_le (h2.trans h3)

/-- Strict positivity of $\int_{\mathbb{R}} w_{\mathrm{sieve}}(t)\,dt$. -/
theorem integral_unitBandlimitedWeight1D_pos : 0 < ∫ t : ℝ, unitBandlimitedWeight1D t :=
  lt_of_lt_of_le zero_lt_two two_le_integral_unitBandlimitedWeight1D

/-- For $T > 0$ and $T^{-1} \le |u|$, the rescaled Fourier integral of
`LargeSieve.unitBandlimitedWeight1D` vanishes. -/
theorem fourierIntegral_unitBandlimitedWeight1D_div_eq_zero {T u : ℝ}
    (hT : 0 < T) (hu : T⁻¹ ≤ |u|) :
    (∫ α : ℝ, (unitBandlimitedWeight1D (α / T) : ℂ) * stdExp (u * α)) = 0 := by
  have h_pt : ∀ α : ℝ, (unitBandlimitedWeight1D (α / T) : ℂ) * stdExp (u * α) =
      ((2 / bandlimitedWeight1D bwCenter : ℝ) : ℂ) *
        ∑ j ∈ Finset.Icc 0 bwGridCount,
          (bandlimitedWeight1D ((α - T * (bwGridPt j - bwCenter)) / T) : ℂ) * stdExp (u * α) :=
    fun α ↦ by
      rw [unitBandlimitedWeight1D_def]
      rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [show α / T - bwGridPt j + bwCenter = (α - T * (bwGridPt j - bwCenter)) / T by
          field_simp [hT.ne']; ring]
        ring
  simp_rw [h_pt]
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_finsetSum _ fun j _ ↦ ?_]
  · rw [Finset.sum_eq_zero fun j _ ↦ ?_, mul_zero]
    set s := T * (bwGridPt j - bwCenter)
    have h_sh := MeasureTheory.integral_sub_right_eq_self (μ := volume)
      (fun α : ℝ ↦ (bandlimitedWeight1D (α / T) : ℂ) * stdExp (u * (α + s))) s
    simp only [sub_add_cancel] at h_sh
    rw [h_sh]; have h_fac : ∀ α : ℝ, (bandlimitedWeight1D (α / T) : ℂ) * stdExp (u * (α + s)) =
        stdExp (u * s) * ((bandlimitedWeight1D (α / T) : ℂ) * stdExp (u * α)) := fun α ↦ by
      rw [mul_add, stdExp_add]; ring
    simp_rw [h_fac]
    rw [MeasureTheory.integral_const_mul, fourierIntegral_bandlimitedWeight1D_div_eq_zero hT hu,
      mul_zero]
  · set s := T * (bwGridPt j - bwCenter)
    have h_int : Integrable (fun α : ℝ ↦ bandlimitedWeight1D ((α - s) / T)) volume :=
      (integrable_bandlimitedWeight1D.comp_div hT.ne').comp_sub_right s
    refine h_int.mono' (by fun_prop : Continuous _).aestronglyMeasurable
      (Eventually.of_forall fun α ↦ ?_)
    rw [norm_mul, Complex.norm_of_nonneg (bandlimitedWeight1D_nonneg _), norm_stdExp, mul_one]

/-- Norm bound on the rescaled Fourier integral of `LargeSieve.unitBandlimitedWeight1D` ($T > 0$).
-/
theorem norm_fourierIntegral_unitBandlimitedWeight1D_div_le {T : ℝ} (hT : 0 < T) (u : ℝ) :
    ‖∫ α : ℝ, (unitBandlimitedWeight1D (α / T) : ℂ) * stdExp (u * α)‖ ≤
      T * ∫ t : ℝ, unitBandlimitedWeight1D t :=
  norm_fourierIntegral_div_le_of_nonneg unitBandlimitedWeight1D_nonneg hT u

/-- Integrability of $\alpha \mapsto w_{\mathrm{sieve}}(\alpha / T)\,e(u\alpha)$ for $T > 0$. -/
theorem integrable_unitBandlimitedWeight1D_div_stdExp {T : ℝ} (hT : 0 < T) (u : ℝ) :
    Integrable (fun α : ℝ ↦ (unitBandlimitedWeight1D (α / T) : ℂ) * stdExp (u * α)) volume :=
  integrable_div_stdExp_of_nonneg unitBandlimitedWeight1D_nonneg continuous_unitBandlimitedWeight1D
    integrable_unitBandlimitedWeight1D hT u

/-! ### Double exponential sum, spacing sum, and auxiliary Fejér sums -/
/-- The 4D double exponential sum
$\sum_{h \in \mathcal{H}} \sum_{k \in \mathcal{I}} \Omega(h)\,\omega(k)\,e(x(k) \cdot y(h))$. -/
noncomputable def doubleExpSum {ι₁ ι₂ : Type*} (ℋ : Finset ι₁) (ℐ : Finset ι₂)
    (Ω : ι₁ → ℂ) (ω : ι₂ → ℂ) (y : ι₁ → Fin 4 → ℝ) (x : ι₂ → Fin 4 → ℝ) : ℂ :=
  ∑ h ∈ ℋ, ∑ k ∈ ℐ, Ω h * ω k * stdExp (x k ⬝ᵥ y h)

/-- Definitional unfolding of `LargeSieve.doubleExpSum`. -/
theorem doubleExpSum_def {ι₁ ι₂ : Type*} (ℋ : Finset ι₁) (ℐ : Finset ι₂) (Ω : ι₁ → ℂ) (ω : ι₂ → ℂ)
    (y : ι₁ → Fin 4 → ℝ) (x : ι₂ → Fin 4 → ℝ) :
    doubleExpSum ℋ ℐ Ω ω y x = ∑ h ∈ ℋ, ∑ k ∈ ℐ, Ω h * ω k * stdExp (x k ⬝ᵥ y h) := by rfl
section DoubleExpSimp
variable {ι₁ ι₂ : Type*} (ℋ : Finset ι₁) (ℐ : Finset ι₂) (Ω : ι₁ → ℂ) (ω : ι₂ → ℂ)
  (y : ι₁ → Fin 4 → ℝ) (x : ι₂ → Fin 4 → ℝ)
/-- Vanishing of `LargeSieve.doubleExpSum` on an empty first index set. -/
@[simp, grind =] theorem doubleExpSum_empty_left : doubleExpSum ∅ ℐ Ω ω y x = 0 := by
  simp [doubleExpSum_def]

/-- Vanishing of `LargeSieve.doubleExpSum` on an empty second index set. -/
@[simp, grind =] theorem doubleExpSum_empty_right : doubleExpSum ℋ ∅ Ω ω y x = 0 := by
  simp [doubleExpSum_def]

/-- Vanishing of `LargeSieve.doubleExpSum` when the first weight is identically zero. -/
@[simp, grind =] theorem doubleExpSum_zero_left : doubleExpSum ℋ ℐ 0 ω y x = 0 := by
  simp [doubleExpSum_def]

/-- Vanishing of `LargeSieve.doubleExpSum` when the second weight is identically zero. -/
@[simp, grind =] theorem doubleExpSum_zero_right : doubleExpSum ℋ ℐ Ω 0 y x = 0 := by
  simp [doubleExpSum_def]
end DoubleExpSimp
/-- Weighted spacing sum $\Sigma(S, w, v, B)$ over `LargeSieve.generalFirstSpacingPairs`. -/
noncomputable def doubleLargeSieveSpacingSum {ι : Type*}
    (S : Finset ι) (w : ι → ℂ) (v : ι → Fin 4 → ℝ) (B : Fin 4 → ℝ) : ℝ :=
  ∑ p ∈ generalFirstSpacingPairs S v B, ‖w p.1‖ * ‖w p.2‖

/-- Definitional unfolding of `LargeSieve.doubleLargeSieveSpacingSum`. -/
theorem doubleLargeSieveSpacingSum_def {ι : Type*}
    (S : Finset ι) (w : ι → ℂ) (v : ι → Fin 4 → ℝ) (B : Fin 4 → ℝ) :
    doubleLargeSieveSpacingSum S w v B =
      ∑ p ∈ generalFirstSpacingPairs S v B, ‖w p.1‖ * ‖w p.2‖ := by rfl

/-- Vanishing of `LargeSieve.doubleLargeSieveSpacingSum` on an empty index set. -/
@[simp, grind =] theorem doubleLargeSieveSpacingSum_empty {ι : Type*}
    (w : ι → ℂ) (v : ι → Fin 4 → ℝ) (B : Fin 4 → ℝ) :
    doubleLargeSieveSpacingSum ∅ w v B = 0 := by simp [doubleLargeSieveSpacingSum_def]

/-- Vanishing of `LargeSieve.doubleLargeSieveSpacingSum` for zero weights. -/
@[simp, grind =] theorem doubleLargeSieveSpacingSum_zero {ι : Type*}
    (S : Finset ι) (v : ι → Fin 4 → ℝ) (B : Fin 4 → ℝ) :
    doubleLargeSieveSpacingSum S 0 v B = 0 := by simp [doubleLargeSieveSpacingSum_def]

/-- Nonnegativity of `LargeSieve.doubleLargeSieveSpacingSum`. -/
theorem doubleLargeSieveSpacingSum_nonneg {ι : Type*}
    (S : Finset ι) (w : ι → ℂ) (v : ι → Fin 4 → ℝ) (B : Fin 4 → ℝ) :
    0 ≤ doubleLargeSieveSpacingSum S w v B := by
  rw [doubleLargeSieveSpacingSum_def]
  exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Unit-weight cardinality bound $\Sigma(S, w, v, B) \le A(S, v, B)$ when $\|w(s)\| \le 1$. -/
theorem doubleLargeSieveSpacingSum_le_card_of_norm_le_one {ι : Type*}
    (S : Finset ι) (w : ι → ℂ) (v : ι → Fin 4 → ℝ) (B : Fin 4 → ℝ)
    (hw : ∀ s ∈ S, ‖w s‖ ≤ 1) :
    doubleLargeSieveSpacingSum S w v B ≤ (generalFirstSpacingCount S v B : ℝ) := by
  rw [doubleLargeSieveSpacingSum_def, generalFirstSpacingCount_def]
  have h_card : (#(generalFirstSpacingPairs S v B) : ℝ) =
      ∑ _ ∈ generalFirstSpacingPairs S v B, (1 : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [h_card]
  refine Finset.sum_le_sum fun p hp ↦ ?_
  have hp' := (mem_generalFirstSpacingPairs.mp hp).1
  exact (mul_le_of_le_one_right (norm_nonneg _) (hw p.2 hp'.2)).trans (hw p.1 hp'.1)

/-- Absolute positive constant $C_{\mathrm{DLS}} = (\pi^4 \int_{\mathbb{R}} w_{\mathrm{sieve}}(t)
\,dt)^4$ in the 4D Bombieri–Iwaniec Double Large Sieve. -/
noncomputable def doubleLargeSieveConst : ℝ :=
  (Real.pi ^ 4 * ∫ t : ℝ, unitBandlimitedWeight1D t) ^ 4

/-- Definitional unfolding of `LargeSieve.doubleLargeSieveConst`. -/
theorem doubleLargeSieveConst_def :
    doubleLargeSieveConst = (Real.pi ^ 4 * ∫ t : ℝ, unitBandlimitedWeight1D t) ^ 4 := by rfl

/-- Strict positivity of `LargeSieve.doubleLargeSieveConst`. -/
theorem doubleLargeSieveConst_pos : 0 < doubleLargeSieveConst := by
  rw [doubleLargeSieveConst_def]; have := integral_unitBandlimitedWeight1D_pos; positivity

/-- Auxiliary 4D sum of shifted Fejér tent weights weighted by $\omega(k)$. -/
noncomputable def fejerTentSum {ι₂ : Type*} (ℐ : Finset ι₂) (ω : ι₂ → ℂ)
    (x : ι₂ → Fin 4 → ℝ) (δ : Fin 4 → ℝ) (α : Fin 4 → ℝ) : ℂ :=
  ∑ k ∈ ℐ, ω k * ∏ i : Fin 4, (fejerWeight1D ((α i - x k i) / δ i) : ℂ)

/-- Definitional unfolding of `LargeSieve.fejerTentSum`. -/
theorem fejerTentSum_def {ι₂ : Type*} (ℐ : Finset ι₂) (ω : ι₂ → ℂ)
    (x : ι₂ → Fin 4 → ℝ) (δ : Fin 4 → ℝ) (α : Fin 4 → ℝ) :
    fejerTentSum ℐ ω x δ α =
      ∑ k ∈ ℐ, ω k * ∏ i : Fin 4, (fejerWeight1D ((α i - x k i) / δ i) : ℂ) := by rfl

/-- Vanishing of `LargeSieve.fejerTentSum` on an empty index set. -/
@[simp, grind =] theorem fejerTentSum_empty {ι₂ : Type*} (ω : ι₂ → ℂ)
    (x : ι₂ → Fin 4 → ℝ) (δ : Fin 4 → ℝ) (α : Fin 4 → ℝ) :
    fejerTentSum ∅ ω x δ α = 0 := by simp [fejerTentSum_def]

/-- Vanishing of `LargeSieve.fejerTentSum` for zero weights. -/
@[simp, grind =] theorem fejerTentSum_zero {ι₂ : Type*} (ℐ : Finset ι₂)
    (x : ι₂ → Fin 4 → ℝ) (δ : Fin 4 → ℝ) (α : Fin 4 → ℝ) :
    fejerTentSum ℐ 0 x δ α = 0 := by simp [fejerTentSum_def]

/-- Auxiliary 4D Fejér-divided exponential sum weighted by $\Omega(h)$. -/
noncomputable def fejerDivSum {ι₁ : Type*} (ℋ : Finset ι₁) (Ω : ι₁ → ℂ)
    (y : ι₁ → Fin 4 → ℝ) (δ : Fin 4 → ℝ) (α : Fin 4 → ℝ) : ℂ :=
  ∑ h ∈ ℋ, (Ω h * (((∏ i : Fin 4, fejerKernelRescaled1D (δ i) (y h i))⁻¹ : ℝ) : ℂ)) *
    stdExp (y h ⬝ᵥ α)

/-- Definitional unfolding of `LargeSieve.fejerDivSum`. -/
theorem fejerDivSum_def {ι₁ : Type*} (ℋ : Finset ι₁) (Ω : ι₁ → ℂ)
    (y : ι₁ → Fin 4 → ℝ) (δ : Fin 4 → ℝ) (α : Fin 4 → ℝ) :
    fejerDivSum ℋ Ω y δ α =
      ∑ h ∈ ℋ, (Ω h * (((∏ i : Fin 4, fejerKernelRescaled1D (δ i) (y h i))⁻¹ : ℝ) : ℂ)) *
        stdExp (y h ⬝ᵥ α) := by rfl

/-- Vanishing of `LargeSieve.fejerDivSum` on an empty index set. -/
@[simp, grind =] theorem fejerDivSum_empty {ι₁ : Type*} (Ω : ι₁ → ℂ)
    (y : ι₁ → Fin 4 → ℝ) (δ : Fin 4 → ℝ) (α : Fin 4 → ℝ) :
    fejerDivSum ∅ Ω y δ α = 0 := by simp [fejerDivSum_def]

/-- Vanishing of `LargeSieve.fejerDivSum` for zero weights. -/
@[simp, grind =] theorem fejerDivSum_zero {ι₁ : Type*} (ℋ : Finset ι₁)
    (y : ι₁ → Fin 4 → ℝ) (δ : Fin 4 → ℝ) (α : Fin 4 → ℝ) :
    fejerDivSum ℋ 0 y δ α = 0 := by simp [fejerDivSum_def]

/-- Evaluation of `LargeSieve.fejerDivSum` at $\alpha = 0$. -/
@[simp, grind =] theorem fejerDivSum_zero_right {ι₁ : Type*} (ℋ : Finset ι₁) (Ω : ι₁ → ℂ)
    (y : ι₁ → Fin 4 → ℝ) (δ : Fin 4 → ℝ) :
    fejerDivSum ℋ Ω y δ 0 =
      ∑ h ∈ ℋ, Ω h * (((∏ i : Fin 4, fejerKernelRescaled1D (δ i) (y h i))⁻¹ : ℝ) : ℂ) := by
  simp [fejerDivSum_def]

/-! ### Fourier integral representation and weighted $L^2(\mathbb{R}^4)$ bounds -/
/-- Exact Fourier integral representation of `LargeSieve.doubleExpSum` as
$\int_{\mathbb{R}^4} F_{\mathrm{tent}}(\alpha)\,F_{\mathrm{div}}(\alpha)\,d\alpha$. -/
theorem integral_fejerTentSum_mul_fejerDivSum {ι₁ ι₂ : Type*}
    (ℋ : Finset ι₁) (ℐ : Finset ι₂) (Ω : ι₁ → ℂ) (ω : ι₂ → ℂ)
    (y : ι₁ → Fin 4 → ℝ) (x : ι₂ → Fin 4 → ℝ) {δ : Fin 4 → ℝ}
    (hδ : ∀ i, 0 < δ i) (hy_δ : ∀ h ∈ ℋ, ∀ i, |y h i| ≤ 1 / (2 * δ i)) :
    (∫ α : Fin 4 → ℝ, fejerTentSum ℐ ω x δ α * fejerDivSum ℋ Ω y δ α) =
      doubleExpSum ℋ ℐ Ω ω y x := by
  have h_pt : ∀ α : Fin 4 → ℝ, fejerTentSum ℐ ω x δ α * fejerDivSum ℋ Ω y δ α =
      ∑ h ∈ ℋ, ∑ k ∈ ℐ,
        ((Ω h * (((∏ i : Fin 4, fejerKernelRescaled1D (δ i) (y h i))⁻¹ : ℝ) : ℂ)) * ω k) *
          ∏ i : Fin 4, ((fejerWeight1D ((α i - x k i) / δ i) : ℂ) * stdExp (y h i * α i)) := by
    intro α; rw [fejerTentSum_def, fejerDivSum_def, Finset.sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.prod_mul_distrib, ← stdExp_dotProduct_four]; ring
  simp_rw [h_pt]
  have h_int_prod : ∀ (h : ι₁) (k : ι₂), Integrable (fun α : Fin 4 → ℝ ↦
      ∏ i : Fin 4, ((fejerWeight1D ((α i - x k i) / δ i) : ℂ) * stdExp (y h i * α i))) volume :=
    fun h k ↦ Integrable.fintype_prod fun i ↦
      integrable_fejerWeight1D_shift_stdExp (hδ i) (x k i) (y h i)
  rw [MeasureTheory.integral_finsetSum _ fun h _ ↦
    MeasureTheory.integrable_finsetSum _ fun k _ ↦ (h_int_prod h k).const_mul _, doubleExpSum_def]
  refine Finset.sum_congr rfl fun h hh ↦ ?_
  rw [MeasureTheory.integral_finsetSum _ fun k _ ↦ (h_int_prod h k).const_mul _]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [MeasureTheory.integral_const_mul, integral_fintype_prod_volume_eq_prod
    (fun i (t : ℝ) ↦ (fejerWeight1D ((t - x k i) / δ i) : ℂ) * stdExp (y h i * t))]
  have h_eval : (∏ i : Fin 4, ∫ t : ℝ,
      (fejerWeight1D ((t - x k i) / δ i) : ℂ) * stdExp (y h i * t)) =
      stdExp (x k ⬝ᵥ y h) * ((∏ i : Fin 4, fejerKernelRescaled1D (δ i) (y h i) : ℝ) : ℂ) := by
    simp_rw [integral_fejerWeight1D_shift_stdExp (hδ _) (x k _) (y h _)]
    rw [Finset.prod_mul_distrib, ← stdExp_dotProduct_four, Complex.ofReal_prod]
  rw [h_eval]
  have hK_pos : 0 < ∏ i : Fin 4, fejerKernelRescaled1D (δ i) (y h i) :=
    Finset.prod_pos fun i _ ↦ lt_of_lt_of_le (mul_pos (by positivity) (hδ i))
      (four_div_pi_sq_mul_le_fejerKernelRescaled1D (hδ i) (hy_δ h hh i))
  have hK_ne : ((∏ i : Fin 4, fejerKernelRescaled1D (δ i) (y h i) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hK_pos.ne'
  calc (Ω h * (((∏ i : Fin 4, fejerKernelRescaled1D (δ i) (y h i))⁻¹ : ℝ) : ℂ) * ω k) *
        (stdExp (x k ⬝ᵥ y h) * ((∏ i : Fin 4, fejerKernelRescaled1D (δ i) (y h i) : ℝ) : ℂ))
      = Ω h * ω k * stdExp (x k ⬝ᵥ y h) *
          ((((∏ i : Fin 4, fejerKernelRescaled1D (δ i) (y h i))⁻¹ : ℝ) : ℂ) *
            ((∏ i : Fin 4, fejerKernelRescaled1D (δ i) (y h i) : ℝ) : ℂ)) := by ring
    _ = Ω h * ω k * stdExp (x k ⬝ᵥ y h) := by
        rw [Complex.ofReal_inv, inv_mul_cancel₀ hK_ne, mul_one]

private noncomputable def fejerTentPairOverlap {ι₂ : Type*}
    (x : ι₂ → Fin 4 → ℝ) (δ : Fin 4 → ℝ) (p : ι₂ × ι₂) (α : Fin 4 → ℝ) : ℝ :=
  ∏ i : Fin 4, (fejerWeight1D ((α i - x p.1 i) / δ i) * fejerWeight1D ((α i - x p.2 i) / δ i))

private theorem norm_fejerTentSum_sq_le_sum {ι₂ : Type*} (ℐ : Finset ι₂) (ω : ι₂ → ℂ)
    (x : ι₂ → Fin 4 → ℝ) (δ α : Fin 4 → ℝ) :
    ‖fejerTentSum ℐ ω x δ α‖ ^ 2 ≤
      ∑ p ∈ ℐ ×ˢ ℐ, (‖ω p.1‖ * ‖ω p.2‖) * fejerTentPairOverlap x δ p α := by
  have h_tri : ‖fejerTentSum ℐ ω x δ α‖ ≤
      ∑ k ∈ ℐ, ‖ω k‖ * ∏ i : Fin 4, fejerWeight1D ((α i - x k i) / δ i) := by
    rw [fejerTentSum_def]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [norm_mul, Complex.norm_prod]
    exact le_of_eq (congr_arg (‖ω k‖ * ·) (Finset.prod_congr rfl fun i _ ↦
      Complex.norm_of_nonneg (fejerWeight1D_nonneg _)))
  refine (pow_le_pow_left₀ (norm_nonneg _) h_tri 2).trans_eq ?_
  rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [← Finset.sum_product']
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  dsimp only [fejerTentPairOverlap]; rw [Finset.prod_mul_distrib]; ring

private theorem integrable_fejerTentPairOverlap {ι₂ : Type*}
    (x : ι₂ → Fin 4 → ℝ) {δ : Fin 4 → ℝ} (hδ : ∀ i, 0 < δ i) (p : ι₂ × ι₂) :
    Integrable (fejerTentPairOverlap x δ p) volume :=
  Integrable.fintype_prod fun i ↦ integrable_fejerWeight1D_shift_mul (hδ i) (x p.1 i) (x p.2 i)

/-- Integrability of $\|F_{\mathrm{tent}}(\alpha)\|^2$ on $\mathbb{R}^4$ for $\delta_i > 0$. -/
theorem integrable_norm_fejerTentSum_sq {ι₂ : Type*} (ℐ : Finset ι₂) (ω : ι₂ → ℂ)
    (x : ι₂ → Fin 4 → ℝ) {δ : Fin 4 → ℝ} (hδ : ∀ i, 0 < δ i) :
    Integrable (fun α : Fin 4 → ℝ ↦ ‖fejerTentSum ℐ ω x δ α‖ ^ 2) volume := by
  refine (MeasureTheory.integrable_finsetSum (ℐ ×ˢ ℐ) fun p _ ↦
    (integrable_fejerTentPairOverlap x hδ p).const_mul (‖ω p.1‖ * ‖ω p.2‖)).mono'
    (by simp_rw [fejerTentSum_def]; fun_prop : Continuous _).aestronglyMeasurable
    (Eventually.of_forall fun α ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact norm_fejerTentSum_sq_le_sum ℐ ω x δ α

/-- $L^2(\mathbb{R}^4)$ bound $\int_{\mathbb{R}^4} \|F_{\mathrm{tent}}(\alpha)\|^2\,d\alpha \le
(\prod_i 2\delta_i)\,\Sigma(\mathcal{I}, \omega, x, Y)$ when $2\delta_i = (2 Y_i)^{-1}$. -/
theorem integral_norm_fejerTentSum_sq_le {ι₂ : Type*}
    (ℐ : Finset ι₂) (ω : ι₂ → ℂ) (x : ι₂ → Fin 4 → ℝ) {Y δ : Fin 4 → ℝ}
    (hδ : ∀ i, 0 < δ i) (hδY : ∀ i, 2 * δ i = (2 * Y i)⁻¹) :
    (∫ α : Fin 4 → ℝ, ‖fejerTentSum ℐ ω x δ α‖ ^ 2) ≤
      (∏ i : Fin 4, (2 * δ i)) * doubleLargeSieveSpacingSum ℐ ω x Y := by
  classical
  have h_int_term : ∀ p ∈ ℐ ×ˢ ℐ,
      Integrable (fun α ↦ (‖ω p.1‖ * ‖ω p.2‖) * fejerTentPairOverlap x δ p α) volume :=
    fun p _ ↦ (integrable_fejerTentPairOverlap x hδ p).const_mul _
  refine (MeasureTheory.integral_mono (integrable_norm_fejerTentSum_sq ℐ ω x hδ)
    (MeasureTheory.integrable_finsetSum _ h_int_term) (norm_fejerTentSum_sq_le_sum ℐ ω x δ)).trans
    ?_
  rw [MeasureTheory.integral_finsetSum _ h_int_term, doubleLargeSieveSpacingSum_def,
    generalFirstSpacingPairs_def, Finset.sum_filter, Finset.mul_sum]
  simp_rw [mul_ite, mul_zero]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  rw [MeasureTheory.integral_const_mul]; dsimp only [fejerTentPairOverlap]
  rw [integral_fintype_prod_volume_eq_prod fun i (t : ℝ) ↦
    fejerWeight1D ((t - x p.1 i) / δ i) * fejerWeight1D ((t - x p.2 i) / δ i)]
  set I_prod := ∏ i : Fin 4, ∫ t : ℝ,
    fejerWeight1D ((t - x p.1 i) / δ i) * fejerWeight1D ((t - x p.2 i) / δ i)
  split_ifs with hp
  · have h_prod_le : I_prod ≤ ∏ i : Fin 4, (2 * δ i) :=
      Finset.prod_le_prod₀ (fun i _ ↦ MeasureTheory.integral_nonneg fun _ ↦
        mul_nonneg (fejerWeight1D_nonneg _) (fejerWeight1D_nonneg _)) fun i _ ↦
        integral_fejerWeight1D_shift_mul_le (hδ i) (x p.1 i) (x p.2 i)
    exact (mul_le_mul_of_nonneg_left h_prod_le (by positivity)).trans_eq (mul_comm _ _)
  · push Not at hp; rcases hp with ⟨i₀, hi₀⟩; rw [← hδY i₀] at hi₀
    have h_zero_i₀ : (∫ t : ℝ,
        fejerWeight1D ((t - x p.1 i₀) / δ i₀) * fejerWeight1D ((t - x p.2 i₀) / δ i₀)) = 0 := by
      simp_rw [fejerWeight1D_shift_mul_eq_zero_of_lt_dist (hδ i₀) hi₀]
      exact integral_zero ℝ ℝ
    have h_prod_zero : I_prod = 0 := Finset.prod_eq_zero (Finset.mem_univ i₀) h_zero_i₀
    rw [h_prod_zero, mul_zero]

private noncomputable def fejerDivCoeff {ι₁ : Type*}
    (Ω : ι₁ → ℂ) (y : ι₁ → Fin 4 → ℝ) (δ : Fin 4 → ℝ) (h : ι₁) : ℂ :=
  Ω h * (((∏ i : Fin 4, fejerKernelRescaled1D (δ i) (y h i))⁻¹ : ℝ) : ℂ)

private noncomputable def bandlimitedPairProd {ι₁ : Type*}
    (y : ι₁ → Fin 4 → ℝ) (T : Fin 4 → ℝ) (p : ι₁ × ι₁) (α : Fin 4 → ℝ) : ℂ :=
  ∏ i : Fin 4, ((unitBandlimitedWeight1D (α i / T i) : ℂ) * stdExp ((y p.1 i - y p.2 i) * α i))

private theorem ofReal_bandlimited_mul_norm_fejerDivSum_sq {ι₁ : Type*}
    (ℋ : Finset ι₁) (Ω : ι₁ → ℂ) (y : ι₁ → Fin 4 → ℝ) (δ T α : Fin 4 → ℝ) :
    (((∏ i : Fin 4, unitBandlimitedWeight1D (α i / T i)) *
      ‖fejerDivSum ℋ Ω y δ α‖ ^ 2 : ℝ) : ℂ) =
      ∑ p ∈ ℋ ×ˢ ℋ, (fejerDivCoeff Ω y δ p.1 * conj (fejerDivCoeff Ω y δ p.2)) *
        bandlimitedPairProd y T p α := by
  have h_sum_eq : fejerDivSum ℋ Ω y δ α =
      ∑ h ∈ ℋ, fejerDivCoeff Ω y δ h * stdExp (-(α ⬝ᵥ (-y h))) := by
    rw [fejerDivSum_def]; dsimp only [fejerDivCoeff]
    exact Finset.sum_congr rfl fun h _ ↦ by rw [dotProduct_neg, neg_neg, dotProduct_comm]
  rw [h_sum_eq, ofReal_weight_mul_norm_sum_stdExp_sq ℋ (fejerDivCoeff Ω y δ) (fun h ↦ -y h)
    (fun i t ↦ unitBandlimitedWeight1D (t / T i)) α]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  congr 1; dsimp only [bandlimitedPairProd]
  exact Finset.prod_congr rfl fun i _ ↦ by congr 2; simp only [Pi.neg_apply]; ring

private theorem integrable_bandlimitedPairProd {ι₁ : Type*}
    (y : ι₁ → Fin 4 → ℝ) {T : Fin 4 → ℝ} (hT : ∀ i, 0 < T i) (p : ι₁ × ι₁) :
    Integrable (bandlimitedPairProd y T p) volume :=
  Integrable.fintype_prod fun i ↦
    integrable_unitBandlimitedWeight1D_div_stdExp (hT i) (y p.1 i - y p.2 i)

/-- Integrability of $(\prod_i w_{\mathrm{sieve}}(\alpha_i / T_i)) \|F_{\mathrm{div}}(\alpha)\|^2$
on $\mathbb{R}^4$ for $T_i > 0$. -/
theorem integrable_bandlimited_norm_fejerDivSum_sq {ι₁ : Type*}
    (ℋ : Finset ι₁) (Ω : ι₁ → ℂ) (y : ι₁ → Fin 4 → ℝ) (δ : Fin 4 → ℝ)
    {T : Fin 4 → ℝ} (hT : ∀ i, 0 < T i) :
    Integrable (fun α : Fin 4 → ℝ ↦
      (∏ i : Fin 4, unitBandlimitedWeight1D (α i / T i)) * ‖fejerDivSum ℋ Ω y δ α‖ ^ 2) volume := by
  have h_int_c : Integrable (fun α : Fin 4 → ℝ ↦
      (((∏ i : Fin 4, unitBandlimitedWeight1D (α i / T i)) *
        ‖fejerDivSum ℋ Ω y δ α‖ ^ 2 : ℝ) : ℂ)) volume := by
    simp_rw [ofReal_bandlimited_mul_norm_fejerDivSum_sq]
    exact MeasureTheory.integrable_finsetSum _ fun p _ ↦
      (integrable_bandlimitedPairProd y hT p).const_mul _
  exact h_int_c.re.congr (Eventually.of_forall fun _ ↦ Complex.ofReal_re _)

/-- Bandlimited weighted $L^2(\mathbb{R}^4)$ bound on `LargeSieve.fejerDivSum` in terms of
`LargeSieve.doubleLargeSieveSpacingSum`. -/
theorem integral_bandlimited_norm_fejerDivSum_sq_le {ι₁ : Type*}
    (ℋ : Finset ι₁) (Ω : ι₁ → ℂ) (y : ι₁ → Fin 4 → ℝ) {X δ T : Fin 4 → ℝ}
    (hδ : ∀ i, 0 < δ i) (hT : ∀ i, 0 < T i) (hTX : ∀ i, (T i)⁻¹ ≤ (2 * X i)⁻¹)
    (hy_δ : ∀ h ∈ ℋ, ∀ i, |y h i| ≤ 1 / (2 * δ i)) :
    (∫ α : Fin 4 → ℝ,
      (∏ i : Fin 4, unitBandlimitedWeight1D (α i / T i)) * ‖fejerDivSum ℋ Ω y δ α‖ ^ 2) ≤
      (∏ i : Fin 4, ((Real.pi ^ 2 / 4) ^ 2 * (δ i)⁻¹ ^ 2 *
        (T i * ∫ t : ℝ, unitBandlimitedWeight1D t))) *
        doubleLargeSieveSpacingSum ℋ Ω y X := by
  classical
  let a := fejerDivCoeff Ω y δ
  have h_int_eq : (((∫ α : Fin 4 → ℝ, (∏ i : Fin 4, unitBandlimitedWeight1D (α i / T i)) *
      ‖fejerDivSum ℋ Ω y δ α‖ ^ 2) : ℝ) : ℂ) =
      ∑ p ∈ ℋ ×ˢ ℋ, (a p.1 * conj (a p.2)) *
        ∏ i : Fin 4, ∫ t : ℝ, (unitBandlimitedWeight1D (t / T i) : ℂ) *
          stdExp ((y p.1 i - y p.2 i) * t) := by
    rw [← integral_complex_ofReal]; simp_rw [ofReal_bandlimited_mul_norm_fejerDivSum_sq]
    rw [MeasureTheory.integral_finsetSum _ fun p _ ↦
      (integrable_bandlimitedPairProd y hT p).const_mul _]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [MeasureTheory.integral_const_mul]; dsimp only [bandlimitedPairProd]
    rw [integral_fintype_prod_volume_eq_prod fun i (t : ℝ) ↦
      (unitBandlimitedWeight1D (t / T i) : ℂ) * stdExp ((y p.1 i - y p.2 i) * t)]
  have h_nonneg : 0 ≤ ∫ α : Fin 4 → ℝ,
      (∏ i : Fin 4, unitBandlimitedWeight1D (α i / T i)) * ‖fejerDivSum ℋ Ω y δ α‖ ^ 2 :=
    MeasureTheory.integral_nonneg fun _ ↦
      mul_nonneg (Finset.prod_nonneg fun _ _ ↦ unitBandlimitedWeight1D_nonneg _) (sq_nonneg _)
  have h_norm_int : (∫ α : Fin 4 → ℝ,
      (∏ i : Fin 4, unitBandlimitedWeight1D (α i / T i)) * ‖fejerDivSum ℋ Ω y δ α‖ ^ 2) ≤
      ∑ p ∈ ℋ ×ˢ ℋ, ‖(a p.1 * conj (a p.2)) *
        ∏ i : Fin 4, ∫ t : ℝ, (unitBandlimitedWeight1D (t / T i) : ℂ) *
          stdExp ((y p.1 i - y p.2 i) * t)‖ := by
    have h1 := congr_arg norm h_int_eq
    rw [Complex.norm_of_nonneg h_nonneg] at h1; exact h1.le.trans (norm_sum_le _ _)
  refine h_norm_int.trans ?_
  rw [doubleLargeSieveSpacingSum_def, generalFirstSpacingPairs_def, Finset.sum_filter,
    Finset.mul_sum]
  simp_rw [mul_ite, mul_zero]
  refine Finset.sum_le_sum fun p hp ↦ ?_
  rw [Finset.mem_product] at hp
  set J_prod := ∏ i : Fin 4,
    ∫ t : ℝ, (unitBandlimitedWeight1D (t / T i) : ℂ) * stdExp ((y p.1 i - y p.2 i) * t)
  split_ifs with hp_near
  · rw [norm_mul, norm_mul, Complex.norm_conj]
    have ha_le : ∀ h ∈ ℋ, ‖a h‖ ≤ ‖Ω h‖ * ∏ i : Fin 4, (Real.pi ^ 2 / 4 * (δ i)⁻¹) := by
      intro h hh; dsimp only [a, fejerDivCoeff]
      rw [norm_mul, Complex.norm_of_nonneg (inv_nonneg.mpr (Finset.prod_nonneg fun i _ ↦
        fejerKernelRescaled1D_nonneg (hδ i) _)), ← Finset.prod_inv_distrib]
      refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
        (fun i _ ↦ inv_nonneg.mpr (fejerKernelRescaled1D_nonneg (hδ i) _)) fun i _ ↦ ?_)
        (norm_nonneg _)
      have h_low := four_div_pi_sq_mul_le_fejerKernelRescaled1D (hδ i) (hy_δ h hh i)
      refine (inv_anti₀ (mul_pos (by positivity) (hδ i)) h_low).trans_eq ?_
      field_simp [Real.pi_ne_zero, (hδ i).ne']
    have h_prod_int : ‖J_prod‖ ≤ ∏ i : Fin 4, (T i * ∫ t : ℝ, unitBandlimitedWeight1D t) := by
      rw [Complex.norm_prod]; exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦
        norm_fourierIntegral_unitBandlimitedWeight1D_div_le (hT i) _
    have h_prod_δ_nn : 0 ≤ ∏ i : Fin 4, (Real.pi ^ 2 / 4 * (δ i)⁻¹) :=
      Finset.prod_nonneg fun i _ ↦ mul_nonneg (by positivity) (inv_nonneg.mpr (hδ i).le)
    have h_a_prod : ‖a p.1‖ * ‖a p.2‖ ≤
        (‖Ω p.1‖ * ∏ i : Fin 4, (Real.pi ^ 2 / 4 * (δ i)⁻¹)) *
          (‖Ω p.2‖ * ∏ i : Fin 4, (Real.pi ^ 2 / 4 * (δ i)⁻¹)) :=
      mul_le_mul (ha_le p.1 hp.1) (ha_le p.2 hp.2) (norm_nonneg _)
        (mul_nonneg (norm_nonneg _) h_prod_δ_nn)
    refine (mul_le_mul h_a_prod h_prod_int (norm_nonneg _)
      (mul_nonneg (mul_nonneg (norm_nonneg _) h_prod_δ_nn)
        (mul_nonneg (norm_nonneg _) h_prod_δ_nn))).trans_eq ?_
    simp only [Fin.prod_univ_four]; ring
  · push Not at hp_near; rcases hp_near with ⟨i₀, hi₀⟩
    have h_zero_i₀ : (∫ t : ℝ, (unitBandlimitedWeight1D (t / T i₀) : ℂ) *
        stdExp ((y p.1 i₀ - y p.2 i₀) * t)) = 0 :=
      fourierIntegral_unitBandlimitedWeight1D_div_eq_zero (hT i₀) ((hTX i₀).trans hi₀)
    have h_prod_zero : J_prod = 0 := Finset.prod_eq_zero (Finset.mem_univ i₀) h_zero_i₀
    rw [h_prod_zero, mul_zero, norm_zero]

/-! ### Weighted AM–GM optimization and the 4D Bombieri–Iwaniec–Huxley Double Large Sieve -/
/-- Weighted AM–GM inequality $2 a b \le \lambda a^2 + \lambda^{-1} w b^2$ when $a = 0$ or
$1 \le w$ ($w \ge 0$, $\lambda > 0$). -/
theorem two_mul_le_add_of_zero_or_one_le {a b w lam : ℝ}
    (hw : 0 ≤ w) (hlam : 0 < lam) (h_or : a = 0 ∨ 1 ≤ w) :
    2 * a * b ≤ lam * a ^ 2 + lam⁻¹ * (w * b ^ 2) := by
  rcases h_or with rfl | hw1
  · simp only [mul_zero, zero_mul, zero_pow two_ne_zero, zero_add]; positivity
  · have h1 : 2 * lam * a * b ≤ lam ^ 2 * a ^ 2 + b ^ 2 := by nlinarith [sq_nonneg (lam * a - b)]
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hlam.le)
    have h_lhs : lam⁻¹ * (2 * lam * a * b) = 2 * a * b := by field_simp [hlam.ne']
    have h_rhs : lam⁻¹ * (lam ^ 2 * a ^ 2 + b ^ 2) = lam * a ^ 2 + lam⁻¹ * b ^ 2 := by
      field_simp [hlam.ne']
    have h_wb : lam⁻¹ * b ^ 2 ≤ lam⁻¹ * (w * b ^ 2) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (sq_nonneg b) hw1) (inv_nonneg.mpr hlam.le)
    linarith

/-- Optimization over $\lambda > 0$: if $2 S \le \lambda A + \lambda^{-1} B$ for all $\lambda > 0$
with $S, A, B \ge 0$, then $S^2 \le A B$. -/
theorem sq_le_mul_of_forall_pos_le {S A B : ℝ} (hS : 0 ≤ S) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ lam : ℝ, 0 < lam → 2 * S ≤ lam * A + lam⁻¹ * B) : S ^ 2 ≤ A * B := by
  rcases eq_or_lt_of_le hS with rfl | hS_pos
  · simpa using mul_nonneg hA hB
  · rcases eq_or_lt_of_le hA with rfl | hA_pos
    · have h_lam := h (B / S + 1) (by positivity)
      have h_lt : (B / S + 1)⁻¹ * B < S := by
        rw [inv_mul_lt_iff₀ (by positivity)]
        linarith [show (B / S + 1) * S = B + S by field_simp [hS_pos.ne']]
      linarith
    · rcases eq_or_lt_of_le hB with rfl | hB_pos
      · linarith [h (S / A) (by positivity), div_mul_cancel₀ S hA_pos.ne']
      · set lam := Real.sqrt (B / A)
        have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (div_pos hB_pos hA_pos)
        have h_sq_lam : lam ^ 2 = B / A := Real.sq_sqrt (div_pos hB_pos hA_pos).le
        have h_mul := mul_le_mul_of_nonneg_right (h lam hlam_pos) hlam_pos.le
        have h_rhs : (lam * A + lam⁻¹ * B) * lam = 2 * B := by
          calc (lam * A + lam⁻¹ * B) * lam = lam ^ 2 * A + lam⁻¹ * B * lam := by ring
            _ = (B / A) * A + B := by rw [h_sq_lam, show lam⁻¹ * B * lam = B by
                field_simp [hlam_pos.ne']]
            _ = 2 * B := by field_simp [hA_pos.ne']; ring
        rw [h_rhs] at h_mul; have h_sq_le : (S * lam) ^ 2 ≤ B ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg hS hlam_pos.le) (by linarith) 2
        rw [mul_pow, h_sq_lam] at h_sq_le; refine le_of_mul_le_mul_right ?_ hB_pos
        calc S ^ 2 * B = S ^ 2 * (B / A) * A := by rw [mul_assoc, div_mul_cancel₀ B hA_pos.ne']
          _ ≤ B ^ 2 * A := mul_le_mul_of_nonneg_right h_sq_le hA_pos.le
          _ = A * B * B := by ring

/-- Bandlimited support dichotomy for `LargeSieve.fejerTentSum`: at every $\alpha \in \mathbb{R}^4$,
either $\|F_{\mathrm{tent}}(\alpha)\| = 0$ or $\prod_i w_{\mathrm{sieve}}(\alpha_i / T_i) \ge 1$. -/
theorem norm_fejerTentSum_eq_zero_or_one_le_bandlimited {ι₂ : Type*}
    (ℐ : Finset ι₂) (ω : ι₂ → ℂ) (x : ι₂ → Fin 4 → ℝ) {X δ T : Fin 4 → ℝ}
    (hδ : ∀ i, 0 < δ i) (hT : ∀ i, 0 < T i)
    (hx : ∀ k ∈ ℐ, ∀ i, |x k i| ≤ X i) (hXT : ∀ i, X i + δ i ≤ T i) (α : Fin 4 → ℝ) :
    ‖fejerTentSum ℐ ω x δ α‖ = 0 ∨ 1 ≤ ∏ i : Fin 4, unitBandlimitedWeight1D (α i / T i) := by
  by_cases h_in : ∀ i : Fin 4, |α i| ≤ T i
  · right
    refine Finset.one_le_prod₀ fun i _ ↦ one_le_unitBandlimitedWeight1D ?_
    rw [abs_div, abs_of_pos (hT i)]; exact (div_le_one (hT i)).mpr (h_in i)
  · left; push Not at h_in; rcases h_in with ⟨i₀, hi₀⟩
    rw [norm_eq_zero, fejerTentSum_def]; refine Finset.sum_eq_zero fun k hk ↦ ?_
    have h_far : δ i₀ ≤ |α i₀ - x k i₀| := by
      linarith [abs_sub_abs_le_abs_sub (α i₀) (x k i₀), hx k hk i₀, hXT i₀]
    have h_z : (fejerWeight1D ((α i₀ - x k i₀) / δ i₀) : ℂ) = 0 := by
      rw [fejerWeight1D_div_eq_zero_of_le_abs (hδ i₀) h_far, Complex.ofReal_zero]
    rw [Finset.prod_eq_zero (Finset.mem_univ i₀) h_z, mul_zero]

/-- **Four-dimensional Bombieri–Iwaniec Double Large Sieve (weighted form)**. -/
theorem norm_doubleExpSum_sq_le_doubleLargeSieve {ι₁ ι₂ : Type*}
    (ℋ : Finset ι₁) (ℐ : Finset ι₂) (Ω : ι₁ → ℂ) (ω : ι₂ → ℂ)
    (y : ι₁ → Fin 4 → ℝ) (x : ι₂ → Fin 4 → ℝ) {X Y : Fin 4 → ℝ}
    (hX : ∀ i, 0 < X i) (hY : ∀ i, 0 < Y i)
    (hy : ∀ h ∈ ℋ, ∀ i, |y h i| ≤ Y i) (hx : ∀ k ∈ ℐ, ∀ i, |x k i| ≤ X i) :
    ‖doubleExpSum ℋ ℐ Ω ω y x‖ ^ 2 ≤
      doubleLargeSieveConst * (∏ i : Fin 4, (X i * Y i + 1)) *
        doubleLargeSieveSpacingSum ℋ Ω y X *
        doubleLargeSieveSpacingSum ℐ ω x Y := by
  let δ : Fin 4 → ℝ := fun i ↦ (4 * Y i)⁻¹
  let T : Fin 4 → ℝ := fun i ↦ 2 * X i + 2 * δ i
  have hδ : ∀ i, 0 < δ i := fun i ↦ inv_pos.mpr (mul_pos (by norm_num) (hY i))
  have hT : ∀ i, 0 < T i := fun i ↦ add_pos (mul_pos zero_lt_two (hX i))
    (mul_pos zero_lt_two (hδ i))
  have hδY : ∀ i, 2 * δ i = (2 * Y i)⁻¹ := fun i ↦ by dsimp [δ]; field_simp [(hY i).ne']; ring
  have hy_δ : ∀ h ∈ ℋ, ∀ i, |y h i| ≤ 1 / (2 * δ i) := fun h hh i ↦ by
    rw [hδY i, one_div, inv_inv]; linarith [hy h hh i, hY i]
  have hXT : ∀ i, X i + δ i ≤ T i := fun i ↦ by dsimp [T]; linarith [hX i, hδ i]
  have hTX : ∀ i, (T i)⁻¹ ≤ (2 * X i)⁻¹ := fun i ↦
    inv_anti₀ (mul_pos zero_lt_two (hX i)) (by dsimp [T]; linarith [hδ i])
  let A := ∫ α : Fin 4 → ℝ, ‖fejerTentSum ℐ ω x δ α‖ ^ 2
  let B := ∫ α : Fin 4 → ℝ,
    (∏ i : Fin 4, unitBandlimitedWeight1D (α i / T i)) * ‖fejerDivSum ℋ Ω y δ α‖ ^ 2
  have hA_nn : 0 ≤ A := MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _
  have hB_nn : 0 ≤ B := MeasureTheory.integral_nonneg fun _ ↦
    mul_nonneg (Finset.prod_nonneg fun _ _ ↦ unitBandlimitedWeight1D_nonneg _) (sq_nonneg _)
  have h_int_A := integrable_norm_fejerTentSum_sq ℐ ω x hδ
  have h_int_B := integrable_bandlimited_norm_fejerDivSum_sq ℋ Ω y δ hT
  have h_amgm : ∀ lam : ℝ, 0 < lam → 2 * ‖doubleExpSum ℋ ℐ Ω ω y x‖ ≤ lam * A + lam⁻¹ * B := by
    intro lam hlam
    rw [← integral_fejerTentSum_mul_fejerDivSum ℋ ℐ Ω ω y x hδ hy_δ]
    have h_norm_int := norm_integral_le_integral_norm
      (f := fun α : Fin 4 → ℝ ↦ fejerTentSum ℐ ω x δ α * fejerDivSum ℋ Ω y δ α) (μ := volume)
    let g : (Fin 4 → ℝ) → ℝ := fun α ↦ lam * ‖fejerTentSum ℐ ω x δ α‖ ^ 2 +
      lam⁻¹ * ((∏ i : Fin 4, unitBandlimitedWeight1D (α i / T i)) * ‖fejerDivSum ℋ Ω y δ α‖ ^ 2)
    have h_pt_amgm : ∀ α : Fin 4 → ℝ,
        2 * ‖fejerTentSum ℐ ω x δ α * fejerDivSum ℋ Ω y δ α‖ ≤ g α := fun α ↦ by
      rw [norm_mul, ← mul_assoc]; exact two_mul_le_add_of_zero_or_one_le
        (Finset.prod_nonneg fun _ _ ↦ unitBandlimitedWeight1D_nonneg _) hlam
        (norm_fejerTentSum_eq_zero_or_one_le_bandlimited ℐ ω x hδ hT hx hXT α)
    have h_int_rhs : Integrable g volume := (h_int_A.const_mul lam).add (h_int_B.const_mul lam⁻¹)
    have h_cont_lhs : Continuous fun α : Fin 4 → ℝ ↦
        2 * ‖fejerTentSum ℐ ω x δ α * fejerDivSum ℋ Ω y δ α‖ := by
      simp_rw [fejerTentSum_def, fejerDivSum_def]; fun_prop
    have h_int_lhs : Integrable (fun α : Fin 4 → ℝ ↦
        2 * ‖fejerTentSum ℐ ω x δ α * fejerDivSum ℋ Ω y δ α‖) volume := by
      refine h_int_rhs.mono' h_cont_lhs.aestronglyMeasurable (Eventually.of_forall fun α ↦ ?_)
      rw [Real.norm_of_nonneg (by positivity)]; exact h_pt_amgm α
    have h_mono := MeasureTheory.integral_mono h_int_lhs h_int_rhs h_pt_amgm
    dsimp only [g] at h_mono; rw [MeasureTheory.integral_const_mul,
      MeasureTheory.integral_add (h_int_A.const_mul lam) (h_int_B.const_mul lam⁻¹),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at h_mono
    exact (mul_le_mul_of_nonneg_left h_norm_int zero_le_two).trans h_mono
  have h_cs : ‖doubleExpSum ℋ ℐ Ω ω y x‖ ^ 2 ≤ A * B :=
    sq_le_mul_of_forall_pos_le (norm_nonneg _) hA_nn hB_nn h_amgm
  let FA := ∏ i : Fin 4, (2 * δ i)
  let FB := ∏ i : Fin 4, ((Real.pi ^ 2 / 4) ^ 2 * (δ i)⁻¹ ^ 2 *
    (T i * ∫ t : ℝ, unitBandlimitedWeight1D t))
  have hAB_bound : A * B ≤
      (FA * doubleLargeSieveSpacingSum ℐ ω x Y) * (FB * doubleLargeSieveSpacingSum ℋ Ω y X) :=
    mul_le_mul (integral_norm_fejerTentSum_sq_le ℐ ω x hδ hδY)
      (integral_bandlimited_norm_fejerDivSum_sq_le ℋ Ω y hδ hT hTX hy_δ) hB_nn
      (mul_nonneg (Finset.prod_nonneg fun i _ ↦ (mul_pos zero_lt_two (hδ i)).le)
        (doubleLargeSieveSpacingSum_nonneg ℐ ω x Y))
  have h_factor_le : FA * FB ≤ doubleLargeSieveConst * ∏ i : Fin 4, (X i * Y i + 1) := by
    dsimp only [FA, FB]; rw [← Finset.prod_mul_distrib, doubleLargeSieveConst_def]
    have h_const_pow : (Real.pi ^ 4 * ∫ t : ℝ, unitBandlimitedWeight1D t) ^ 4 =
        ∏ _ : Fin 4, (Real.pi ^ 4 * ∫ t : ℝ, unitBandlimitedWeight1D t) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [h_const_pow, ← Finset.prod_mul_distrib]
    have h_Iw_nn : 0 ≤ ∫ t : ℝ, unitBandlimitedWeight1D t := integral_unitBandlimitedWeight1D_pos.le
    refine Finset.prod_le_prod₀
      (fun i _ ↦ mul_nonneg (mul_pos zero_lt_two (hδ i)).le
        (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (mul_nonneg (hT i).le h_Iw_nn)))
      fun i _ ↦ ?_
    have h_2δT : 2 * (δ i)⁻¹ * T i ≤ 16 * (X i * Y i + 1) := by
      have h_eq : 2 * (δ i)⁻¹ * T i = 16 * X i * Y i + 4 := by
        dsimp [δ, T]; field_simp [(hY i).ne']; ring
      linarith
    have h_id : 2 * δ i * ((Real.pi ^ 2 / 4) ^ 2 * (δ i)⁻¹ ^ 2 *
        (T i * ∫ t : ℝ, unitBandlimitedWeight1D t)) =
        (Real.pi ^ 4 / 16 * ∫ t : ℝ, unitBandlimitedWeight1D t) * (2 * (δ i)⁻¹ * T i) := by
      field_simp [(hδ i).ne']; ring
    rw [h_id]
    exact (mul_le_mul_of_nonneg_left h_2δT (mul_nonneg (by positivity) h_Iw_nn)).trans_eq (by ring)
  refine h_cs.trans (hAB_bound.trans ?_)
  rw [show (FA * doubleLargeSieveSpacingSum ℐ ω x Y) * (FB * doubleLargeSieveSpacingSum ℋ Ω y X) =
    (FA * FB) * (doubleLargeSieveSpacingSum ℋ Ω y X * doubleLargeSieveSpacingSum ℐ ω x Y) by ring]
  exact (mul_le_mul_of_nonneg_right h_factor_le
    (mul_nonneg (doubleLargeSieveSpacingSum_nonneg ℋ Ω y X)
      (doubleLargeSieveSpacingSum_nonneg ℐ ω x Y))).trans_eq (by ring)

/-- **Four-dimensional Bombieri–Iwaniec Double Large Sieve (unit-weight cardinality form)**. -/
theorem norm_doubleExpSum_sq_le_doubleLargeSieve_card {ι₁ ι₂ : Type*}
    (ℋ : Finset ι₁) (ℐ : Finset ι₂) (Ω : ι₁ → ℂ) (ω : ι₂ → ℂ)
    (y : ι₁ → Fin 4 → ℝ) (x : ι₂ → Fin 4 → ℝ) {X Y : Fin 4 → ℝ}
    (hX : ∀ i, 0 < X i) (hY : ∀ i, 0 < Y i)
    (hy : ∀ h ∈ ℋ, ∀ i, |y h i| ≤ Y i) (hx : ∀ k ∈ ℐ, ∀ i, |x k i| ≤ X i)
    (hΩ : ∀ h ∈ ℋ, ‖Ω h‖ ≤ 1) (hω : ∀ k ∈ ℐ, ‖ω k‖ ≤ 1) :
    ‖doubleExpSum ℋ ℐ Ω ω y x‖ ^ 2 ≤
      doubleLargeSieveConst * (generalFirstSpacingCount ℋ y X : ℝ) *
        (secondSpacingCount ℐ x Y 1 : ℝ) * ∏ i : Fin 4, (X i * Y i + 1) := by
  have h_main := norm_doubleExpSum_sq_le_doubleLargeSieve ℋ ℐ Ω ω y x hX hY hy hx
  have h1 := doubleLargeSieveSpacingSum_le_card_of_norm_le_one ℋ Ω y X hΩ
  have h2 := doubleLargeSieveSpacingSum_le_card_of_norm_le_one ℐ ω x Y hω
  rw [← secondSpacingCount_one ℐ x Y] at h2
  have h_fac_nn : 0 ≤ doubleLargeSieveConst * ∏ i : Fin 4, (X i * Y i + 1) :=
    mul_nonneg doubleLargeSieveConst_pos.le
      (Finset.prod_nonneg fun i _ ↦ by linarith [mul_pos (hX i) (hY i)])
  have h_mul := mul_le_mul h1 h2 (doubleLargeSieveSpacingSum_nonneg ℐ ω x Y) (Nat.cast_nonneg _)
  refine h_main.trans ?_
  calc doubleLargeSieveConst * (∏ i : Fin 4, (X i * Y i + 1)) *
        doubleLargeSieveSpacingSum ℋ Ω y X * doubleLargeSieveSpacingSum ℐ ω x Y
      = (doubleLargeSieveConst * ∏ i : Fin 4, (X i * Y i + 1)) *
          (doubleLargeSieveSpacingSum ℋ Ω y X * doubleLargeSieveSpacingSum ℐ ω x Y) := by ring
    _ ≤ (doubleLargeSieveConst * ∏ i : Fin 4, (X i * Y i + 1)) *
          ((generalFirstSpacingCount ℋ y X : ℝ) * (secondSpacingCount ℐ x Y 1 : ℝ)) :=
        mul_le_mul_of_nonneg_left h_mul h_fac_nn
    _ = _ := by ring

/-- **Huxley's $V$-rescaled 4D Double Large Sieve (all-coordinate weighted form)** for $V \ge 1$. -/
theorem norm_doubleExpSum_sq_le_doubleLargeSieve_rescaled {ι₁ ι₂ : Type*}
    (ℋ : Finset ι₁) (ℐ : Finset ι₂) (Ω : ι₁ → ℂ) (ω : ι₂ → ℂ)
    (y : ι₁ → Fin 4 → ℝ) (x : ι₂ → Fin 4 → ℝ) {X Y : Fin 4 → ℝ} {V : ℝ}
    (hX : ∀ i, 0 < X i) (hY : ∀ i, 0 < Y i) (hV : 1 ≤ V)
    (hy : ∀ h ∈ ℋ, ∀ i, |y h i| ≤ Y i) (hx : ∀ k ∈ ℐ, ∀ i, |x k i| ≤ X i) :
    ‖doubleExpSum ℋ ℐ Ω ω y x‖ ^ 2 ≤
      doubleLargeSieveConst * V ^ 4 * (∏ i : Fin 4, (X i * Y i + 1)) *
        doubleLargeSieveSpacingSum ℋ Ω y X *
        doubleLargeSieveSpacingSum ℐ ω x (fun i ↦ V * Y i) := by
  have hV_pos : 0 < V := lt_of_lt_of_le zero_lt_one hV
  have hVY : ∀ i : Fin 4, 0 < V * Y i := fun i ↦ mul_pos hV_pos (hY i)
  have hy_V : ∀ h ∈ ℋ, ∀ i, |y h i| ≤ V * Y i := fun h hh i ↦
    (hy h hh i).trans (le_mul_of_one_le_left (hY i).le hV)
  have h_base := norm_doubleExpSum_sq_le_doubleLargeSieve ℋ ℐ Ω ω y x hX hVY hy_V hx
  have h_prod_V : (∏ i : Fin 4, (X i * (V * Y i) + 1)) ≤ V ^ 4 * ∏ i : Fin 4, (X i * Y i + 1) := by
    rw [show V ^ 4 = ∏ _ : Fin 4, V by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin],
      ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun i _ ↦ by linarith [mul_pos (hX i) (hVY i)]) fun i _ ↦ by
      nlinarith [mul_pos (hX i) (hY i)]
  have h_nn : 0 ≤ doubleLargeSieveSpacingSum ℋ Ω y X *
      doubleLargeSieveSpacingSum ℐ ω x (fun i ↦ V * Y i) :=
    mul_nonneg (doubleLargeSieveSpacingSum_nonneg _ _ _ _)
      (doubleLargeSieveSpacingSum_nonneg _ _ _ _)
  refine h_base.trans ?_
  calc doubleLargeSieveConst * (∏ i : Fin 4, (X i * (V * Y i) + 1)) *
        doubleLargeSieveSpacingSum ℋ Ω y X * doubleLargeSieveSpacingSum ℐ ω x (fun i ↦ V * Y i)
      = doubleLargeSieveConst * (∏ i : Fin 4, (X i * (V * Y i) + 1)) *
          (doubleLargeSieveSpacingSum ℋ Ω y X *
            doubleLargeSieveSpacingSum ℐ ω x (fun i ↦ V * Y i)) := by ring
    _ ≤ doubleLargeSieveConst * (V ^ 4 * ∏ i : Fin 4, (X i * Y i + 1)) *
          (doubleLargeSieveSpacingSum ℋ Ω y X *
            doubleLargeSieveSpacingSum ℐ ω x (fun i ↦ V * Y i)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h_prod_V doubleLargeSieveConst_pos.le) h_nn
    _ = _ := by ring

/-- **Huxley's $V$-rescaled 4D Double Large Sieve (`secondSpacingScale` factor form)**. -/
theorem norm_doubleExpSum_sq_le_doubleLargeSieve_secondSpacingScale {ι₁ ι₂ : Type*}
    (ℋ : Finset ι₁) (ℐ : Finset ι₂) (Ω : ι₁ → ℂ) (ω : ι₂ → ℂ)
    (y : ι₁ → Fin 4 → ℝ) (x : ι₂ → Fin 4 → ℝ) {X Y : Fin 4 → ℝ} {V : ℝ}
    (hX : ∀ i, 0 < X i) (hY : ∀ i, 0 < Y i) (hV : 1 ≤ V)
    (hy : ∀ h ∈ ℋ, ∀ i, |y h i| ≤ Y i) (hx : ∀ k ∈ ℐ, ∀ i, |x k i| ≤ X i)
    (hΩ : ∀ h ∈ ℋ, ‖Ω h‖ ≤ 1) (hω : ∀ k ∈ ℐ, ‖ω k‖ ≤ 1) :
    ‖doubleExpSum ℋ ℐ Ω ω y x‖ ^ 2 ≤
      doubleLargeSieveConst * (generalFirstSpacingCount ℋ y X : ℝ) *
        (secondSpacingCount ℐ x Y V : ℝ) *
        ((X 0 * Y 0 + 1) * (X 1 * Y 1 * V + 1) * (X 2 * Y 2 + 1) * (X 3 * Y 3 + 1)) := by
  have hV_pos : 0 < V := lt_of_lt_of_le zero_lt_one hV
  have hYV_pos : ∀ i : Fin 4, 0 < secondSpacingScale Y V i := by
    intro i; fin_cases i
    · simpa only [Fin.zero_eta, secondSpacingScale_apply_zero] using hY 0
    · simpa only [Fin.mk_one, secondSpacingScale_apply_one] using mul_pos hV_pos (hY 1)
    · simpa only [Fin.reduceFinMk, secondSpacingScale_apply_two] using hY 2
    · simpa only [Fin.reduceFinMk, secondSpacingScale_apply_three] using hY 3
  have hy_V : ∀ h ∈ ℋ, ∀ i, |y h i| ≤ secondSpacingScale Y V i := by
    intro h hh i; have h_base := hy h hh i; fin_cases i
    · simpa only [Fin.zero_eta, secondSpacingScale_apply_zero] using h_base
    · simp only [Fin.mk_one, secondSpacingScale_apply_one]
      exact h_base.trans (le_mul_of_one_le_left (hY 1).le hV)
    · simpa only [Fin.reduceFinMk, secondSpacingScale_apply_two] using h_base
    · simpa only [Fin.reduceFinMk, secondSpacingScale_apply_three] using h_base
  have h_card := norm_doubleExpSum_sq_le_doubleLargeSieve_card ℋ ℐ Ω ω y x hX hYV_pos hy_V hx hΩ hω
  rw [secondSpacingCount_one, ← secondSpacingCount_eq_generalFirstSpacingCount] at h_card
  have h_prod_eq : (∏ i : Fin 4, (X i * secondSpacingScale Y V i + 1)) =
      (X 0 * Y 0 + 1) * (X 1 * Y 1 * V + 1) * (X 2 * Y 2 + 1) * (X 3 * Y 3 + 1) := by
    simp only [Fin.prod_univ_four, secondSpacingScale_apply_zero, secondSpacingScale_apply_one,
      secondSpacingScale_apply_two, secondSpacingScale_apply_three]; ring
  rwa [h_prod_eq] at h_card

/-- **Huxley's $V$-rescaled 4D Double Large Sieve (outer $V$-linear form)**. -/
theorem norm_doubleExpSum_sq_le_doubleLargeSieve_secondSpacingCount {ι₁ ι₂ : Type*}
    (ℋ : Finset ι₁) (ℐ : Finset ι₂) (Ω : ι₁ → ℂ) (ω : ι₂ → ℂ)
    (y : ι₁ → Fin 4 → ℝ) (x : ι₂ → Fin 4 → ℝ) {X Y : Fin 4 → ℝ} {V : ℝ}
    (hX : ∀ i, 0 < X i) (hY : ∀ i, 0 < Y i) (hV : 1 ≤ V)
    (hy : ∀ h ∈ ℋ, ∀ i, |y h i| ≤ Y i) (hx : ∀ k ∈ ℐ, ∀ i, |x k i| ≤ X i)
    (hΩ : ∀ h ∈ ℋ, ‖Ω h‖ ≤ 1) (hω : ∀ k ∈ ℐ, ‖ω k‖ ≤ 1) :
    ‖doubleExpSum ℋ ℐ Ω ω y x‖ ^ 2 ≤
      doubleLargeSieveConst * V * (generalFirstSpacingCount ℋ y X : ℝ) *
        (secondSpacingCount ℐ x Y V : ℝ) * ∏ i : Fin 4, (X i * Y i + 1) := by
  have h_scale := norm_doubleExpSum_sq_le_doubleLargeSieve_secondSpacingScale ℋ ℐ Ω ω y x
    hX hY hV hy hx hΩ hω
  have h_prod_V : (X 0 * Y 0 + 1) * (X 1 * Y 1 * V + 1) * (X 2 * Y 2 + 1) * (X 3 * Y 3 + 1) ≤
      V * ∏ i : Fin 4, (X i * Y i + 1) := by
    simp only [Fin.prod_univ_four]
    have h0 : 0 ≤ X 0 * Y 0 + 1 := by linarith [mul_pos (hX 0) (hY 0)]
    have h2 : 0 ≤ X 2 * Y 2 + 1 := by linarith [mul_pos (hX 2) (hY 2)]
    have h3 : 0 ≤ X 3 * Y 3 + 1 := by linarith [mul_pos (hX 3) (hY 3)]
    have h1 : X 1 * Y 1 * V + 1 ≤ V * (X 1 * Y 1 + 1) := by nlinarith [mul_pos (hX 1) (hY 1)]
    calc (X 0 * Y 0 + 1) * (X 1 * Y 1 * V + 1) * (X 2 * Y 2 + 1) * (X 3 * Y 3 + 1)
        = ((X 0 * Y 0 + 1) * (X 2 * Y 2 + 1) * (X 3 * Y 3 + 1)) * (X 1 * Y 1 * V + 1) := by ring
      _ ≤ ((X 0 * Y 0 + 1) * (X 2 * Y 2 + 1) * (X 3 * Y 3 + 1)) * (V * (X 1 * Y 1 + 1)) :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg (mul_nonneg h0 h2) h3)
      _ = V * ((X 0 * Y 0 + 1) * (X 1 * Y 1 + 1) * (X 2 * Y 2 + 1) * (X 3 * Y 3 + 1)) := by ring
  have h_pref_nn : 0 ≤ doubleLargeSieveConst * (generalFirstSpacingCount ℋ y X : ℝ) *
      (secondSpacingCount ℐ x Y V : ℝ) :=
    mul_nonneg (mul_nonneg doubleLargeSieveConst_pos.le (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  exact h_scale.trans ((mul_le_mul_of_nonneg_left h_prod_V h_pref_nn).trans_eq (by ring))

end LargeSieve
