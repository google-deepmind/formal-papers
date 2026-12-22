module

public import PaperLib.NumericalAnalysis.Approximation.Trapezoidal
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Explicit One-Dimensional `H¹(a, b) ↪ C([a, b])` Embeddings and Discrete Sobolev Norms

Explicit-constant Sobolev embedding $H^1(a, b) \hookrightarrow C([a, b])$ on bounded intervals
$(a, b) \subset \mathbb{R}$ (scalar and finite-dimensional vector forms, weak `TauCeti.W1p` and
classical $C^1$), uniform-grid discrete $H^1$ norm $\mathcal{H}_K$, $O(h^2)$ convergence, and
sharpness witnesses.

## Main declarations

* `TauCeti.sobolevIntervalConst`, `TauCeti.sobolevIntervalConst_sq`,
  `TauCeti.one_lt_sobolevIntervalConst`, `TauCeti.sobolevIntervalConst_anti`
* `TauCeti.W1p.norm_sq_eq_setIntegral_Ioo`, `TauCeti.W1p.norm_sq_eq_intervalIntegral`,
  `TauCeti.W1p.norm_sq_eq_intervalIntegral_intervalRepresentativeL`, `TauCeti.W1p.norm_const_Ioo`
* `TauCeti.W1p.abs_intervalRepresentativeL_le_sobolevIntervalConst`,
  `TauCeti.W1p.norm_intervalRepresentativeL_le_sobolevIntervalConst`, `TauCeti.W1p.vecH1Norm`,
  `TauCeti.W1p.norm_intervalRepresentativeL_pi_le_sobolevIntervalConst`
* `TauCeti.abs_le_sobolevIntervalConst_of_hasDerivAt`,
  `TauCeti.abs_le_sobolevIntervalConst_of_contDiffOn`,
  `TauCeti.norm_le_sobolevIntervalConst_of_hasDerivAt`,
  `TauCeti.norm_le_sobolevIntervalConst_of_contDiffOn`
* `TauCeti.discreteH1NormSq`, `TauCeti.discreteH1Norm`, `TauCeti.discreteH1NormSq_eq_weighted_sum`,
  `TauCeti.vecDiscreteH1Norm`, `TauCeti.discreteH1DerivSq_le_integral_deriv_sq`,
  `TauCeti.abs_integral_sub_discreteH1NormSq_le`, `TauCeti.tendsto_discreteH1Norm`,
  `TauCeti.tendsto_vecDiscreteH1Norm`
* `TauCeti.not_exists_uniform_bound_independent_of_length`, `TauCeti.one_lt_exp_neg_sobolev_ratio`,
  `TauCeti.exists_w1p_norm_lt_abs_intervalRepresentativeL`

## References

* Milena Ispiryan, Vahagn Makaryan, Lusine Poghosyan, Tigran Bakaryan, *Beyond periodicity:
  Fourier methods for optimal control*, arXiv:2610.17386 (2026) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Interval Topology

namespace TauCeti

/-! ### 1. Explicit One-Dimensional Sobolev Embedding Constant -/

section SobolevConst

/-- The explicit constant `√(1 + 1 / L)` governing `H¹(a, b) ↪ C([a, b])` on `L = b - a > 0`. -/
@[expose] def sobolevIntervalConst (L : ℝ) : ℝ := Real.sqrt (1 + 1 / L)

/-- Unfolding identity for `TauCeti.sobolevIntervalConst`. -/
theorem sobolevIntervalConst_def (L : ℝ) : sobolevIntervalConst L = Real.sqrt (1 + 1 / L) := rfl

/-- `TauCeti.sobolevIntervalConst L` is nonnegative for every `L : ℝ`. -/
theorem sobolevIntervalConst_nonneg (L : ℝ) : 0 ≤ sobolevIntervalConst L := Real.sqrt_nonneg _

/-- `TauCeti.sobolevIntervalConst L` is strictly positive for `0 < L`. -/
theorem sobolevIntervalConst_pos {L : ℝ} (hL : 0 < L) : 0 < sobolevIntervalConst L :=
  Real.sqrt_pos.mpr (by positivity)

/-- For `0 < L`, `sobolevIntervalConst L ^ 2 = 1 + 1 / L`. -/
theorem sobolevIntervalConst_sq {L : ℝ} (hL : 0 < L) : sobolevIntervalConst L ^ 2 = 1 + 1 / L :=
  Real.sq_sqrt (by positivity)

/-- For `0 < L`, `1 < sobolevIntervalConst L`. -/
theorem one_lt_sobolevIntervalConst {L : ℝ} (hL : 0 < L) : 1 < sobolevIntervalConst L := by
  rw [sobolevIntervalConst_def, Real.lt_sqrt zero_le_one, one_pow]
  linarith [div_pos zero_lt_one hL]

/-- `TauCeti.sobolevIntervalConst` is antitone on `(0, ∞)`. -/
theorem sobolevIntervalConst_anti : AntitoneOn sobolevIntervalConst (Ioi 0) :=
  fun _ hL₁ _ _ hle ↦ Real.sqrt_le_sqrt (add_le_add_right (one_div_le_one_div_of_le hL₁ hle) 1)

/-- Pointwise antitonicity of `TauCeti.sobolevIntervalConst` on `(0, ∞)`. -/
theorem sobolevIntervalConst_le_of_le {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hle : L₁ ≤ L₂) :
    sobolevIntervalConst L₂ ≤ sobolevIntervalConst L₁ :=
  sobolevIntervalConst_anti hL₁ (lt_of_lt_of_le hL₁ hle) hle

@[simp] theorem sobolevIntervalConst_one : sobolevIntervalConst 1 = Real.sqrt 2 := by
  rw [sobolevIntervalConst_def]; norm_num

private lemma sq_le_sobolevIntervalConst_sq_of_sub_sq_eq {a b : ℝ} (hab : a < b) {w g : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Icc a b))
    (hg_sq_int : IntegrableOn (fun τ ↦ g τ ^ 2) (Ioo a b) volume)
    (hgm : AEStronglyMeasurable g (volume.restrict (Ioc a b))) {t : ℝ} (ht : t ∈ Icc a b)
    (hdiff : ∀ s ∈ Icc a b, w t ^ 2 - w s ^ 2 = 2 * ∫ τ in s..t, w τ * g τ) :
    w t ^ 2 ≤ sobolevIntervalConst (b - a) ^ 2 * ∫ τ in Ioo a b, (w τ ^ 2 + g τ ^ 2) := by
  have hw_sq_int : IntegrableOn (fun τ ↦ w τ ^ 2) (Ioo a b) volume :=
    (hw_cont.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hsum_Ioo : IntegrableOn (fun τ ↦ w τ ^ 2 + g τ ^ 2) (Ioo a b) volume :=
    hw_sq_int.add hg_sq_int
  have hsum_Ioc : IntegrableOn (fun τ ↦ w τ ^ 2 + g τ ^ 2) (Ioc a b) volume := by
    rwa [integrableOn_Ioc_iff_integrableOn_Ioo]
  set E := ∫ τ in Ioo a b, (w τ ^ 2 + g τ ^ 2)
  have hpt : ∀ s ∈ Icc a b, w t ^ 2 ≤ w s ^ 2 + E := by
    intro s hs
    have hsub_Ioc : uIoc s t ⊆ Ioc a b := fun τ hτ ↦
      ⟨lt_of_le_of_lt (le_min hs.1 ht.1) hτ.1, le_trans hτ.2 (max_le hs.2 ht.2)⟩
    have hwm : AEStronglyMeasurable w (volume.restrict (uIoc s t)) :=
      (hw_cont.mono (uIoc_subset_uIcc.trans (uIcc_subset_Icc hs ht))).aestronglyMeasurable
        measurableSet_uIoc
    have hprod_int : IntegrableOn (fun τ ↦ ‖w τ * g τ‖) (uIoc s t) volume :=
      (hsum_Ioc.mono_set hsub_Ioc).mono'
        (hwm.mul (hgm.mono_measure (Measure.restrict_mono hsub_Ioc le_rfl))).norm
        (Eventually.of_forall fun τ ↦ by
          rw [Real.norm_eq_abs, abs_norm, Real.norm_eq_abs, abs_mul]
          nlinarith [sq_nonneg (|w τ| - |g τ|), sq_abs (w τ), sq_abs (g τ)])
    have h2 : 2 * |∫ τ in s..t, w τ * g τ| ≤ E := calc
      2 * |∫ τ in s..t, w τ * g τ| = 2 * ‖∫ τ in s..t, w τ * g τ‖ := by rw [Real.norm_eq_abs]
      _ ≤ 2 * ∫ τ in uIoc s t, ‖w τ * g τ‖ :=
            mul_le_mul_of_nonneg_left intervalIntegral.norm_integral_le_integral_norm_uIoc
              zero_le_two
      _ = ∫ τ in uIoc s t, (2 * ‖w τ * g τ‖) := (integral_const_mul 2 _).symm
      _ ≤ ∫ τ in uIoc s t, (w τ ^ 2 + g τ ^ 2) :=
            setIntegral_mono_on (hprod_int.const_mul 2) (hsum_Ioc.mono_set hsub_Ioc)
              measurableSet_uIoc fun τ _ ↦ by
                rw [Real.norm_eq_abs, abs_mul]
                nlinarith [sq_nonneg (|w τ| - |g τ|), sq_abs (w τ), sq_abs (g τ)]
      _ ≤ ∫ τ in Ioc a b, (w τ ^ 2 + g τ ^ 2) :=
            setIntegral_mono_set hsum_Ioc (Eventually.of_forall fun _ ↦ by positivity)
              (Eventually.of_forall fun _ hτ ↦ hsub_Ioc hτ)
      _ = E := integral_Ioc_eq_integral_Ioo
    linarith [hdiff s hs, le_abs_self (∫ τ in s..t, w τ * g τ)]
  have hfin : volume (Ioo a b) ≠ ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  have hconst_E : IntegrableOn (fun _ : ℝ ↦ E) (Ioo a b) volume := integrableOn_const hfin
  have hsum_wE : IntegrableOn (fun s ↦ w s ^ 2 + E) (Ioo a b) volume := hw_sq_int.add hconst_E
  have hint_avg := setIntegral_mono_on (integrableOn_const hfin) hsum_wE measurableSet_Ioo
    (fun s hs ↦ hpt s (Ioo_subset_Icc_self hs))
  rw [setIntegral_const, smul_eq_mul, integral_add hw_sq_int hconst_E, setIntegral_const,
    smul_eq_mul, measureReal_def, Real.volume_Ioo,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)] at hint_avg
  have hw2_le_E : ∫ s in Ioo a b, w s ^ 2 ≤ E := setIntegral_mono_on hw_sq_int hsum_Ioo
    measurableSet_Ioo fun _ _ ↦ le_add_of_nonneg_right (sq_nonneg _)
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [sobolevIntervalConst_sq hba]; refine le_of_mul_le_mul_left ?_ hba
  have hid : (b - a) * ((1 + 1 / (b - a)) * E) = E + (b - a) * E := by field_simp; ring
  linarith

end SobolevConst

/-! ### 2. Exact Hilbert `H¹` Norm Identities on Bounded Intervals -/

namespace W1p

section HilbertNorm

local instance instIsFiniteMeasureIntervalEmbeddingIoo {a b : ℝ} :
    IsFiniteMeasure (volume.restrict ((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) :=
  ⟨by simp⟩

/-- Exact squared Hilbert `H¹(a, b)` norm as a set integral over `(a, b)`. -/
theorem norm_sq_eq_setIntegral_Ioo {a b : ℝ} (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    ‖u‖ ^ 2 = ∫ t in Ioo a b, (value u t ^ 2 + gradient u t ^ 2) := by
  have hv_int : Integrable (fun t ↦ value u t ^ 2) (volume.restrict (Ioo a b)) := by
    simpa only [Opens.coe_mk, Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm (Lp.memLp (value u)).aestronglyMeasurable).mp
        (Lp.memLp (value u))
  have hg_int : Integrable (fun t ↦ gradient u t ^ 2) (volume.restrict (Ioo a b)) := by
    simpa only [Opens.coe_mk, Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm (Lp.memLp (gradient u)).aestronglyMeasurable).mp
        (Lp.memLp (gradient u))
  rw [norm_sq_eq_norm_value_sq_add_norm_gradient_sq, ← integral_value_sq_eq_norm_value_sq,
    ← integral_norm_gradient_sq_eq_norm_gradient_sq]
  simp only [Opens.coe_mk, Real.norm_eq_abs, sq_abs]; exact (integral_add hv_int hg_int).symm

/-- Exact squared Hilbert `H¹(a, b)` norm as an interval integral on `a..b` for `a ≤ b`. -/
theorem norm_sq_eq_intervalIntegral {a b : ℝ} (hab : a ≤ b)
    (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    ‖u‖ ^ 2 = ∫ t in a..b, (value u t ^ 2 + gradient u t ^ 2) := by
  rw [norm_sq_eq_setIntegral_Ioo u, intervalIntegral.integral_of_le hab,
    integral_Ioc_eq_integral_Ioo]

/-- Exact squared Hilbert `H¹(a, b)` norm expressed with `W1p.intervalRepresentativeL` (`a < b`). -/
theorem norm_sq_eq_intervalIntegral_intervalRepresentativeL {a b : ℝ} (hab : a < b)
    (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    ‖u‖ ^ 2 = ∫ t in a..b,
      (intervalRepresentativeL hab u (projIcc a b hab.le t) ^ 2 + gradient u t ^ 2) := by
  rw [norm_sq_eq_setIntegral_Ioo u, intervalIntegral.integral_of_le hab.le,
    integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [value_ae_eq_intervalRepresentativeL hab u] with t ht; rw [ht]

/-- Exact `H¹(a, b)` norm of a constant Sobolev function `W1p.const c` for `a ≤ b`. -/
theorem norm_const_Ioo {a b : ℝ} (hab : a ≤ b) (c : ℝ) :
    ‖(const c : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)‖ = |c| * Real.sqrt (b - a) := by
  have hsq : ‖(const c : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)‖ ^ 2 =
      (|c| * Real.sqrt (b - a)) ^ 2 := by
    rw [norm_sq_eq_norm_value_sq_add_norm_gradient_sq, gradient_const, norm_zero,
      zero_pow (by norm_num : (2 : ℕ) ≠ 0), add_zero, ← integral_value_sq_eq_norm_value_sq,
      value_const]; simp only [Opens.coe_mk]
    have hval : ∫ t in Ioo a b,
        (Lp.const 2 (volume.restrict (Ioo a b)) c : ℝ → ℝ) t ^ 2 = ∫ _t in Ioo a b, c ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_const 2 (volume.restrict (Ioo a b)) c] with t ht
      rw [ht, Function.const_apply]
    rw [hval, setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab), mul_pow, sq_abs,
      Real.sq_sqrt (sub_nonneg.mpr hab), mul_comm]
  nlinarith [norm_nonneg (const c : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2),
    mul_nonneg (abs_nonneg c) (Real.sqrt_nonneg (b - a))]

end HilbertNorm

/-! ### 3. Explicit-Constant `H¹(a, b) ↪ C([a, b])` Embedding (Weak Scalar and Vector Forms) -/

section WeakEmbedding

/-- **Explicit one-dimensional `H¹(a, b) ↪ C([a, b])` pointwise bound**: for `a < b`,
`u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2`, and `t ∈ Icc a b`,
`|W1p.intervalRepresentativeL hab u t| ≤ sobolevIntervalConst (b - a) * ‖u‖`. -/
theorem abs_intervalRepresentativeL_le_sobolevIntervalConst {a b : ℝ} (hab : a < b)
    (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) (t : Icc a b) :
    |intervalRepresentativeL hab u t| ≤ sobolevIntervalConst (b - a) * ‖u‖ := by
  let w : ℝ → ℝ := fun x ↦ intervalRepresentativeL hab u (projIcc a b hab.le x)
  have hw_ac := absolutelyContinuousOnInterval_intervalRepresentativeL hab u
  have hw_der := ae_hasDerivAt_intervalRepresentativeL hab u
  have hw_cont : ContinuousOn w (Icc a b) :=
    ((intervalRepresentativeL hab u).continuous.comp continuous_projIcc).continuousOn
  have hg_sq_int : IntegrableOn (fun x ↦ gradient u x ^ 2) (Ioo a b) volume := by
    change Integrable (fun x ↦ gradient u x ^ 2) (volume.restrict (Ioo a b))
    simpa only [Opens.coe_mk, Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm (Lp.memLp (gradient u)).aestronglyMeasurable).mp
        (Lp.memLp (gradient u))
  have hgm : AEStronglyMeasurable (gradient u) (volume.restrict (Ioc a b)) := by
    rw [← restrict_Ioo_eq_restrict_Ioc]; exact (Lp.memLp (gradient u)).aestronglyMeasurable
  have hdiff : ∀ s ∈ Icc a b, w t.val ^ 2 - w s ^ 2 = 2 * ∫ τ in s..t.val, w τ * gradient u τ := by
    intro s hs
    have hsub_uIcc : uIcc s t.val ⊆ uIcc a b := by
      rw [uIcc_of_le hab.le]; exact uIcc_subset_Icc hs t.property
    have hsub_uIoc : uIoc s t.val ⊆ uIoc a b := by
      rw [uIoc_of_le hab.le]; exact fun τ hτ ↦
        ⟨lt_of_le_of_lt (le_min hs.1 t.property.1) hτ.1, le_trans hτ.2 (max_le hs.2 t.property.2)⟩
    have hw_der_st : ∀ᵐ τ, τ ∈ uIoc s t.val → HasDerivAt w (gradient u τ) τ :=
      hw_der.mono fun τ hτ hmem ↦ hτ (hsub_uIoc hmem)
    have hibp := AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
      (hw_ac.mono hsub_uIcc) (hw_ac.mono hsub_uIcc) hw_der_st hw_der_st
    rw [intervalIntegral.integral_congr (fun τ _ ↦ mul_comm (gradient u τ) (w τ))] at hibp
    linarith [sq (w t.val), sq (w s)]
  have hsq := sq_le_sobolevIntervalConst_sq_of_sub_sq_eq hab hw_cont hg_sq_int hgm t.property hdiff
  have hsum_eq : ∫ τ in Ioo a b, (w τ ^ 2 + gradient u τ ^ 2) = ‖u‖ ^ 2 := by
    rw [norm_sq_eq_setIntegral_Ioo u]; refine integral_congr_ae ?_
    filter_upwards [value_ae_eq_intervalRepresentativeL hab u] with τ hτ; rw [hτ]
  rw [hsum_eq, ← mul_pow, show w t.val = intervalRepresentativeL hab u t from by
    simp only [w, projIcc_of_mem hab.le t.property] ] at hsq
  exact abs_le_of_sq_le_sq hsq (mul_nonneg (sobolevIntervalConst_nonneg _) (norm_nonneg u))

/-- **Explicit one-dimensional `H¹(a, b) ↪ C([a, b])` supremum-norm bound** (`a < b`). -/
theorem norm_intervalRepresentativeL_le_sobolevIntervalConst {a b : ℝ} (hab : a < b)
    (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    ‖intervalRepresentativeL hab u‖ ≤ sobolevIntervalConst (b - a) * ‖u‖ :=
  (ContinuousMap.norm_le _ (mul_nonneg (sobolevIntervalConst_nonneg _) (norm_nonneg u))).mpr
    fun t ↦ (Real.norm_eq_abs _).trans_le
      (abs_intervalRepresentativeL_le_sobolevIntervalConst hab u t)

section VectorW1p

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [OpensMeasurableSpace E] {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E}
  {ι : Type*} [Fintype ι]

/-- Squared Euclidean `H¹` norm `∑ i, ‖r i‖ ^ 2` of a finite family `r : ι → W1p mu Omega 2`. -/
@[expose] def vecH1NormSq (r : ι → W1p mu Omega 2) : ℝ := ∑ i, ‖r i‖ ^ 2

/-- Euclidean `H¹` norm `√(∑ i, ‖r i‖ ^ 2)` of a finite family `r : ι → W1p mu Omega 2`. -/
@[expose] def vecH1Norm (r : ι → W1p mu Omega 2) : ℝ := Real.sqrt (vecH1NormSq r)

/-- Unfolding identity for `TauCeti.W1p.vecH1NormSq`. -/
theorem vecH1NormSq_def (r : ι → W1p mu Omega 2) : vecH1NormSq r = ∑ i, ‖r i‖ ^ 2 := rfl

/-- Unfolding identity for `TauCeti.W1p.vecH1Norm`. -/
theorem vecH1Norm_def (r : ι → W1p mu Omega 2) : vecH1Norm r = Real.sqrt (vecH1NormSq r) := rfl

/-- Nonnegativity of `TauCeti.W1p.vecH1NormSq`. -/
theorem vecH1NormSq_nonneg (r : ι → W1p mu Omega 2) : 0 ≤ vecH1NormSq r :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Nonnegativity of `TauCeti.W1p.vecH1Norm`. -/
theorem vecH1Norm_nonneg (r : ι → W1p mu Omega 2) : 0 ≤ vecH1Norm r := Real.sqrt_nonneg _

/-- Squaring `TauCeti.W1p.vecH1Norm` recovers `TauCeti.W1p.vecH1NormSq`. -/
theorem vecH1Norm_sq (r : ι → W1p mu Omega 2) : vecH1Norm r ^ 2 = vecH1NormSq r :=
  Real.sq_sqrt (vecH1NormSq_nonneg r)

@[simp] theorem vecH1NormSq_zero : vecH1NormSq (0 : ι → W1p mu Omega 2) = 0 := by simp [vecH1NormSq]

@[simp] theorem vecH1Norm_zero : vecH1Norm (0 : ι → W1p mu Omega 2) = 0 := by simp [vecH1Norm]

/-- Positive homogeneity of `TauCeti.W1p.vecH1NormSq`. -/
theorem vecH1NormSq_smul (c : ℝ) (r : ι → W1p mu Omega 2) :
    vecH1NormSq (c • r) = c ^ 2 * vecH1NormSq r := by
  rw [vecH1NormSq_def, vecH1NormSq_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

/-- Positive homogeneity of `TauCeti.W1p.vecH1Norm`. -/
theorem vecH1Norm_smul (c : ℝ) (r : ι → W1p mu Omega 2) :
    vecH1Norm (c • r) = |c| * vecH1Norm r := by
  rw [vecH1Norm_def, vecH1NormSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs,
    ← vecH1Norm_def]

/-- Each component norm `‖r i‖` is bounded by `TauCeti.W1p.vecH1Norm r`. -/
theorem norm_apply_le_vecH1Norm (r : ι → W1p mu Omega 2) (i : ι) : ‖r i‖ ≤ vecH1Norm r :=
  (Real.le_sqrt (norm_nonneg _) (vecH1NormSq_nonneg r)).mpr
    (Finset.single_le_sum (f := fun j ↦ ‖r j‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))

end VectorW1p

/-- **Vector-valued Euclidean `ℓ²` Sobolev embedding on `(a, b)`**. -/
theorem sum_intervalRepresentativeL_sq_le_sobolevIntervalConst_sq {a b : ℝ} (hab : a < b)
    {ι : Type*} [Fintype ι] (r : ι → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) (t : Icc a b) :
    ∑ i, intervalRepresentativeL hab (r i) t ^ 2 ≤
      sobolevIntervalConst (b - a) ^ 2 * vecH1NormSq r := by
  rw [vecH1NormSq_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simpa only [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _)
    (abs_intervalRepresentativeL_le_sobolevIntervalConst hab (r i) t) 2

/-- **Componentwise vector-valued Sobolev embedding on `(a, b)`**. -/
theorem abs_intervalRepresentativeL_apply_le_sobolevIntervalConst {a b : ℝ} (hab : a < b)
    {ι : Type*} [Fintype ι] (r : ι → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) (i : ι) (t : Icc a b) :
    |intervalRepresentativeL hab (r i) t| ≤ sobolevIntervalConst (b - a) * vecH1Norm r :=
  (abs_intervalRepresentativeL_le_sobolevIntervalConst hab (r i) t).trans
    (mul_le_mul_of_nonneg_left (norm_apply_le_vecH1Norm r i) (sobolevIntervalConst_nonneg _))

/-- **Supremum (`ℓ∞`) vector-valued Sobolev embedding on `(a, b)`**. -/
theorem norm_intervalRepresentativeL_pi_le_sobolevIntervalConst {a b : ℝ} (hab : a < b)
    {ι : Type*} [Fintype ι] (r : ι → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) (t : Icc a b) :
    ‖fun i ↦ intervalRepresentativeL hab (r i) t‖ ≤ sobolevIntervalConst (b - a) * vecH1Norm r :=
  (pi_norm_le_iff_of_nonneg
    (mul_nonneg (sobolevIntervalConst_nonneg _) (vecH1Norm_nonneg r))).mpr fun i ↦ by
    rw [Real.norm_eq_abs]; exact abs_intervalRepresentativeL_apply_le_sobolevIntervalConst hab r i t

end WeakEmbedding

end W1p

/-! ### 4. Classical `HasDerivAt` and `C¹` Scalar and Vector Sobolev Embeddings -/

section ClassicalEmbedding

private lemma sq_le_sobolevIntervalConst_sq_of_continuousOn_hasDerivAt {a b : ℝ} (hab : a < b)
    {f g : ℝ → ℝ} (hf_cont : ContinuousOn f (Icc a b)) (hf : ∀ x ∈ Ioo a b, HasDerivAt f (g x) x)
    (hg : ContinuousOn g (Icc a b)) {t : ℝ} (ht : t ∈ Icc a b) :
    f t ^ 2 ≤ sobolevIntervalConst (b - a) ^ 2 * ∫ s in a..b, (f s ^ 2 + g s ^ 2) := by
  have hg_sq_int : IntegrableOn (fun τ ↦ g τ ^ 2) (Ioo a b) volume :=
    (hg.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hgm : AEStronglyMeasurable g (volume.restrict (Ioc a b)) :=
    (hg.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hfg_cont : ContinuousOn (fun τ ↦ 2 * (f τ * g τ)) (Icc a b) :=
    continuousOn_const.mul (hf_cont.mul hg)
  have hder_sq : ∀ τ ∈ Ioo a b, HasDerivAt (fun x ↦ f x ^ 2) (2 * (f τ * g τ)) τ := fun τ hτ ↦ by
    convert (hf τ hτ).mul (hf τ hτ) using 1
    · ext x; simp [sq]
    · ring
  have hdiff : ∀ s ∈ Icc a b, f t ^ 2 - f s ^ 2 = 2 * ∫ τ in s..t, f τ * g τ := by
    intro s hs; rw [← intervalIntegral.integral_const_mul]
    rcases le_total s t with hst | hts
    · have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst ((hf_cont.pow 2).mono hsub)
        (fun τ hτ ↦ hder_sq τ ⟨lt_of_le_of_lt hs.1 hτ.1, lt_of_lt_of_le hτ.2 ht.2⟩)
        ((hfg_cont.mono hsub).intervalIntegrable_of_Icc hst)).symm
    · have hsub : Icc t s ⊆ Icc a b := Icc_subset_Icc ht.1 hs.2
      have hts_eq : ∫ τ in t..s, (2 * (f τ * g τ)) = f s ^ 2 - f t ^ 2 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hts ((hf_cont.pow 2).mono hsub)
          (fun τ hτ ↦ hder_sq τ ⟨lt_of_le_of_lt ht.1 hτ.1, lt_of_lt_of_le hτ.2 hs.2⟩)
          ((hfg_cont.mono hsub).intervalIntegrable_of_Icc hts)
      rw [intervalIntegral.integral_symm, hts_eq]; ring
  rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
  exact sq_le_sobolevIntervalConst_sq_of_sub_sq_eq hab hf_cont hg_sq_int hgm ht hdiff

/-- **Classical scalar `H¹(a, b) ↪ C([a, b])` Sobolev embedding (`HasDerivAt` form)**. -/
theorem abs_le_sobolevIntervalConst_of_hasDerivAt {a b : ℝ} (hab : a < b) {f g : ℝ → ℝ}
    (hf : ∀ s ∈ Icc a b, HasDerivAt f (g s) s) (hg : ContinuousOn g (Icc a b))
    {t : ℝ} (ht : t ∈ Icc a b) :
    |f t| ≤ sobolevIntervalConst (b - a) * Real.sqrt (∫ s in a..b, (f s ^ 2 + g s ^ 2)) := by
  have hsq := sq_le_sobolevIntervalConst_sq_of_continuousOn_hasDerivAt hab
    (fun s hs ↦ (hf s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ hf s (Ioo_subset_Icc_self hs)) hg ht
  have hint_nn : 0 ≤ ∫ s in a..b, (f s ^ 2 + g s ^ 2) :=
    intervalIntegral.integral_nonneg hab.le fun _ _ ↦ by positivity
  rw [← Real.sq_sqrt hint_nn, ← mul_pow] at hsq
  exact abs_le_of_sq_le_sq hsq (mul_nonneg (sobolevIntervalConst_nonneg _) (Real.sqrt_nonneg _))

/-- **Classical scalar `H¹(a, b) ↪ C([a, b])` Sobolev embedding (`C¹` form)**. -/
theorem abs_le_sobolevIntervalConst_of_contDiffOn {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc a b)) {t : ℝ} (ht : t ∈ Icc a b) :
    |f t| ≤ sobolevIntervalConst (b - a) *
      Real.sqrt (∫ s in a..b, (f s ^ 2 + deriv f s ^ 2)) := by
  let g : ℝ → ℝ := derivWithin f (Icc a b)
  have hg_cont : ContinuousOn g (Icc a b) :=
    hf.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  have hf_der : ∀ x ∈ Ioo a b, HasDerivAt f (g x) x := fun x hx ↦ by
    have hnhds : Icc a b ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
    rw [show g x = deriv f x from derivWithin_of_mem_nhds hnhds]
    exact (((hf x (Ioo_subset_Icc_self hx)).contDiffAt hnhds).differentiableAt
      one_ne_zero).hasDerivAt
  have hsq := sq_le_sobolevIntervalConst_sq_of_continuousOn_hasDerivAt hab hf.continuousOn
    hf_der hg_cont ht
  have hint_eq : ∫ s in a..b, (f s ^ 2 + g s ^ 2) = ∫ s in a..b, (f s ^ 2 + deriv f s ^ 2) := by
    rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
      rw [show g s = deriv f s from derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)]
  rw [hint_eq, ← Real.sq_sqrt (intervalIntegral.integral_nonneg hab.le fun _ _ ↦ by positivity),
    ← mul_pow] at hsq
  exact abs_le_of_sq_le_sq hsq (mul_nonneg (sobolevIntervalConst_nonneg _) (Real.sqrt_nonneg _))

/-- **Classical vector-valued Euclidean `ℓ²` Sobolev embedding (`HasDerivAt` form)** on `[a, b]`. -/
theorem sum_sq_le_sobolevIntervalConst_sq_of_hasDerivAt {a b : ℝ} (hab : a < b)
    {ι : Type*} [Fintype ι] {r dr : ℝ → ι → ℝ}
    (hr : ∀ s ∈ Icc a b, HasDerivAt r (dr s) s) (hdr : ContinuousOn dr (Icc a b))
    {t : ℝ} (ht : t ∈ Icc a b) :
    ∑ i, r t i ^ 2 ≤ sobolevIntervalConst (b - a) ^ 2 *
      ∑ i, ∫ s in a..b, (r s i ^ 2 + dr s i ^ 2) := by
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
  have h := abs_le_sobolevIntervalConst_of_hasDerivAt hab
    (fun s hs ↦ hasDerivAt_pi.mp (hr s hs) i) ((continuous_apply i).comp_continuousOn hdr) ht
  have hint_nn : 0 ≤ ∫ s in a..b, (r s i ^ 2 + dr s i ^ 2) :=
    intervalIntegral.integral_nonneg hab.le fun _ _ ↦ by positivity
  simpa only [sq_abs, mul_pow, Real.sq_sqrt hint_nn] using pow_le_pow_left₀ (abs_nonneg _) h 2

/-- **Classical vector-valued componentwise Sobolev embedding (`HasDerivAt` form)** on `[a, b]`. -/
theorem abs_apply_le_sobolevIntervalConst_of_hasDerivAt {a b : ℝ} (hab : a < b)
    {ι : Type*} [Fintype ι] {r dr : ℝ → ι → ℝ}
    (hr : ∀ s ∈ Icc a b, HasDerivAt r (dr s) s) (hdr : ContinuousOn dr (Icc a b))
    (i : ι) {t : ℝ} (ht : t ∈ Icc a b) :
    |r t i| ≤ sobolevIntervalConst (b - a) *
      Real.sqrt (∑ j, ∫ s in a..b, (r s j ^ 2 + dr s j ^ 2)) := by
  have hsum := sum_sq_le_sobolevIntervalConst_sq_of_hasDerivAt hab hr hdr ht
  have hle : r t i ^ 2 ≤ ∑ j, r t j ^ 2 :=
    Finset.single_le_sum (f := fun j ↦ r t j ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have hS_nn : 0 ≤ ∑ j, ∫ s in a..b, (r s j ^ 2 + dr s j ^ 2) :=
    Finset.sum_nonneg fun _ _ ↦ intervalIntegral.integral_nonneg hab.le fun _ _ ↦ by positivity
  have hsq : r t i ^ 2 ≤ (sobolevIntervalConst (b - a) *
      Real.sqrt (∑ j, ∫ s in a..b, (r s j ^ 2 + dr s j ^ 2))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hS_nn]; exact hle.trans hsum
  exact abs_le_of_sq_le_sq hsq (mul_nonneg (sobolevIntervalConst_nonneg _) (Real.sqrt_nonneg _))

/-- **Classical vector-valued supremum (`ℓ∞`) Sobolev embedding (`HasDerivAt` form)**. -/
theorem norm_le_sobolevIntervalConst_of_hasDerivAt {a b : ℝ} (hab : a < b)
    {ι : Type*} [Fintype ι] {r dr : ℝ → ι → ℝ}
    (hr : ∀ s ∈ Icc a b, HasDerivAt r (dr s) s) (hdr : ContinuousOn dr (Icc a b))
    {t : ℝ} (ht : t ∈ Icc a b) :
    ‖r t‖ ≤ sobolevIntervalConst (b - a) *
      Real.sqrt (∑ i, ∫ s in a..b, (r s i ^ 2 + dr s i ^ 2)) :=
  (pi_norm_le_iff_of_nonneg
    (mul_nonneg (sobolevIntervalConst_nonneg _) (Real.sqrt_nonneg _))).mpr fun i ↦ by
    rw [Real.norm_eq_abs]; exact abs_apply_le_sobolevIntervalConst_of_hasDerivAt hab hr hdr i ht

/-- **Classical vector-valued supremum (`ℓ∞`) Sobolev embedding (`C¹` form)** on `[a, b]`. -/
theorem norm_le_sobolevIntervalConst_of_contDiffOn {a b : ℝ} (hab : a < b)
    {ι : Type*} [Fintype ι] {r : ℝ → ι → ℝ} (hr : ContDiffOn ℝ 1 r (Icc a b))
    {t : ℝ} (ht : t ∈ Icc a b) :
    ‖r t‖ ≤ sobolevIntervalConst (b - a) *
      Real.sqrt (∑ i, ∫ s in a..b, (r s i ^ 2 + deriv (fun u ↦ r u i) s ^ 2)) := by
  refine (pi_norm_le_iff_of_nonneg
    (mul_nonneg (sobolevIntervalConst_nonneg _) (Real.sqrt_nonneg _))).mpr fun i ↦ ?_
  rw [Real.norm_eq_abs]
  have hri : ContDiffOn ℝ 1 (fun u ↦ r u i) (Icc a b) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).contDiff.comp_contDiffOn hr
  refine (abs_le_sobolevIntervalConst_of_contDiffOn hab hri ht).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (sobolevIntervalConst_nonneg _))
  exact Finset.single_le_sum (f := fun j ↦ ∫ s in a..b, (r s j ^ 2 + deriv (fun u ↦ r u j) s ^ 2))
    (fun _ _ ↦ intervalIntegral.integral_nonneg hab.le fun _ _ ↦ by positivity) (Finset.mem_univ i)

end ClassicalEmbedding

/-! ### 5. Uniform-Grid Discrete `H¹` Norm `ℋ_K` and Convergence -/

section DiscreteH1

/-- Squared uniform-grid discrete `H¹` norm on `[a, b]` with `m` subintervals (`K = m + 1` nodes),
combining the composite trapezoidal rule for `v ^ 2` with the finite-difference Dirichlet energy. -/
@[expose] def discreteH1NormSq (a b : ℝ) (m : ℕ) (v : ℝ → ℝ) : ℝ :=
  intervalIntegral.compositeTrapezoidal (fun t ↦ v t ^ 2) a b m +
    ((m : ℝ) / (b - a)) * ∑ k ∈ Finset.range m,
      (v (intervalIntegral.trapezoidalNode a b m (k + 1)) -
        v (intervalIntegral.trapezoidalNode a b m k)) ^ 2

/-- Uniform-grid discrete `H¹` norm `ℋ_{m+1}(v) = √(discreteH1NormSq a b m v)` on `[a, b]`. -/
@[expose] def discreteH1Norm (a b : ℝ) (m : ℕ) (v : ℝ → ℝ) : ℝ :=
  Real.sqrt (discreteH1NormSq a b m v)

/-- Unfolding identity for `TauCeti.discreteH1NormSq`. -/
theorem discreteH1NormSq_def (a b : ℝ) (m : ℕ) (v : ℝ → ℝ) :
    discreteH1NormSq a b m v = intervalIntegral.compositeTrapezoidal (fun t ↦ v t ^ 2) a b m +
      ((m : ℝ) / (b - a)) * ∑ k ∈ Finset.range m,
        (v (intervalIntegral.trapezoidalNode a b m (k + 1)) -
          v (intervalIntegral.trapezoidalNode a b m k)) ^ 2 := rfl

/-- Unfolding identity for `TauCeti.discreteH1Norm`. -/
theorem discreteH1Norm_def (a b : ℝ) (m : ℕ) (v : ℝ → ℝ) :
    discreteH1Norm a b m v = Real.sqrt (discreteH1NormSq a b m v) := rfl

@[simp, grind =] theorem discreteH1NormSq_zero_steps (a b : ℝ) (v : ℝ → ℝ) :
    discreteH1NormSq a b 0 v = 0 := by simp [discreteH1NormSq]

@[simp, grind =] theorem discreteH1Norm_zero_steps (a b : ℝ) (v : ℝ → ℝ) :
    discreteH1Norm a b 0 v = 0 := by simp [discreteH1Norm]

@[simp, grind =] theorem discreteH1NormSq_zero (a b : ℝ) (m : ℕ) :
    discreteH1NormSq a b m 0 = 0 := by
  simp [discreteH1NormSq, intervalIntegral.compositeTrapezoidal_def,
    intervalIntegral.trapezoidalRule_def]

@[simp, grind =] theorem discreteH1Norm_zero (a b : ℝ) (m : ℕ) :
    discreteH1Norm a b m 0 = 0 := by simp [discreteH1Norm]

/-- Nonnegativity of `TauCeti.discreteH1NormSq` when `a ≤ b`. -/
theorem discreteH1NormSq_nonneg {a b : ℝ} (hab : a ≤ b) (m : ℕ) (v : ℝ → ℝ) :
    0 ≤ discreteH1NormSq a b m v := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · exact add_nonneg (intervalIntegral.compositeTrapezoidal_nonneg hab hm fun _ _ ↦ sq_nonneg _)
      (mul_nonneg (div_nonneg (Nat.cast_nonneg m) (sub_nonneg.mpr hab))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- Nonnegativity of `TauCeti.discreteH1Norm`. -/
theorem discreteH1Norm_nonneg (a b : ℝ) (m : ℕ) (v : ℝ → ℝ) : 0 ≤ discreteH1Norm a b m v :=
  Real.sqrt_nonneg _

/-- Squaring `TauCeti.discreteH1Norm` recovers `TauCeti.discreteH1NormSq` when `a ≤ b`. -/
theorem discreteH1Norm_sq {a b : ℝ} (hab : a ≤ b) (m : ℕ) (v : ℝ → ℝ) :
    discreteH1Norm a b m v ^ 2 = discreteH1NormSq a b m v :=
  Real.sq_sqrt (discreteH1NormSq_nonneg hab m v)

/-- Scaling `v` by `c` scales `TauCeti.discreteH1NormSq` by `c ^ 2`. -/
theorem discreteH1NormSq_smul (a b : ℝ) (m : ℕ) (c : ℝ) (v : ℝ → ℝ) :
    discreteH1NormSq a b m (c • v) = c ^ 2 * discreteH1NormSq a b m v := by
  rw [discreteH1NormSq_def, discreteH1NormSq_def]
  have h1 : intervalIntegral.compositeTrapezoidal (fun t ↦ (c • v) t ^ 2) a b m =
      c ^ 2 * intervalIntegral.compositeTrapezoidal (fun t ↦ v t ^ 2) a b m := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, intervalIntegral.compositeTrapezoidal_smul]
  have h2 : ∑ k ∈ Finset.range m, ((c • v) (intervalIntegral.trapezoidalNode a b m (k + 1)) -
        (c • v) (intervalIntegral.trapezoidalNode a b m k)) ^ 2 =
      c ^ 2 * ∑ k ∈ Finset.range m, (v (intervalIntegral.trapezoidalNode a b m (k + 1)) -
        v (intervalIntegral.trapezoidalNode a b m k)) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [h1, h2]; ring

/-- Positive homogeneity of `TauCeti.discreteH1Norm`. -/
theorem discreteH1Norm_smul (a b : ℝ) (m : ℕ) (c : ℝ) (v : ℝ → ℝ) :
    discreteH1Norm a b m (c • v) = |c| * discreteH1Norm a b m v := by
  rw [discreteH1Norm_def, discreteH1NormSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs,
    ← discreteH1Norm_def]

/-- **Weighted-sum identity** for `TauCeti.discreteH1NormSq` when `1 ≤ m` (`w_0 = w_m = Δt / 2`,
`w_k = Δt` for `1 ≤ k ≤ m - 1`). -/
theorem discreteH1NormSq_eq_weighted_sum (a b : ℝ) {m : ℕ} (hm : 1 ≤ m) (v : ℝ → ℝ) :
    discreteH1NormSq a b m v =
      (∑ k ∈ Finset.range (m + 1),
        (if k = 0 ∨ k = m then intervalIntegral.trapezoidalStep a b m / 2
         else intervalIntegral.trapezoidalStep a b m) *
          v (intervalIntegral.trapezoidalNode a b m k) ^ 2) +
      (intervalIntegral.trapezoidalStep a b m)⁻¹ * ∑ k ∈ Finset.range m,
        (v (intervalIntegral.trapezoidalNode a b m (k + 1)) -
          v (intervalIntegral.trapezoidalNode a b m k)) ^ 2 := by
  have hm0 : m ≠ 0 := Nat.one_le_iff_ne_zero.mp hm
  rw [discreteH1NormSq_def, intervalIntegral.compositeTrapezoidal_eq_step_mul_sum_Ico _ a b hm0,
    intervalIntegral.trapezoidalStep_def, inv_div, ← intervalIntegral.trapezoidalStep_def]
  congr 1
  set h := intervalIntegral.trapezoidalStep a b m
  set x := intervalIntegral.trapezoidalNode a b m
  have hrange : Finset.range m = insert 0 (Finset.Ico 1 m) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [Finset.sum_range_succ, ite_eq_left_iff.mpr fun hne ↦ False.elim (hne (Or.inr rfl)),
    hrange, Finset.sum_insert (by simp),
    ite_eq_left_iff.mpr fun hne ↦ False.elim (hne (Or.inl rfl))]
  have hmid : ∑ k ∈ Finset.Ico 1 m, (if k = 0 ∨ k = m then h / 2 else h) * v (x k) ^ 2 =
      ∑ k ∈ Finset.Ico 1 m, h * v (x k) ^ 2 :=
    Finset.sum_congr rfl fun k hk ↦ by
      rcases Finset.mem_Ico.mp hk with ⟨_, _⟩
      rw [ite_eq_right_iff.mpr fun _ ↦ False.elim (by omega)]
  rw [hmid, show x 0 = a from intervalIntegral.trapezoidalNode_zero a b m,
    show x m = b from intervalIntegral.trapezoidalNode_self a b hm0, ← Finset.mul_sum]
  ring

section VectorDiscreteH1

variable {ι : Type*} [Fintype ι]

/-- Squared uniform-grid discrete `H¹` norm of `r : ℝ → ι → ℝ`. -/
@[expose] def vecDiscreteH1NormSq (a b : ℝ) (m : ℕ) (r : ℝ → ι → ℝ) : ℝ :=
  ∑ i, discreteH1NormSq a b m (fun t ↦ r t i)

/-- Uniform-grid discrete `H¹` norm of `r : ℝ → ι → ℝ`. -/
@[expose] def vecDiscreteH1Norm (a b : ℝ) (m : ℕ) (r : ℝ → ι → ℝ) : ℝ :=
  Real.sqrt (vecDiscreteH1NormSq a b m r)

/-- Unfolding identity for `TauCeti.vecDiscreteH1NormSq`. -/
theorem vecDiscreteH1NormSq_def (a b : ℝ) (m : ℕ) (r : ℝ → ι → ℝ) :
    vecDiscreteH1NormSq a b m r = ∑ i, discreteH1NormSq a b m (fun t ↦ r t i) := rfl

/-- Unfolding identity for `TauCeti.vecDiscreteH1Norm`. -/
theorem vecDiscreteH1Norm_def (a b : ℝ) (m : ℕ) (r : ℝ → ι → ℝ) :
    vecDiscreteH1Norm a b m r = Real.sqrt (vecDiscreteH1NormSq a b m r) := rfl

@[simp, grind =] theorem vecDiscreteH1NormSq_zero_steps (a b : ℝ) (r : ℝ → ι → ℝ) :
    vecDiscreteH1NormSq a b 0 r = 0 := by simp [vecDiscreteH1NormSq]

@[simp, grind =] theorem vecDiscreteH1Norm_zero_steps (a b : ℝ) (r : ℝ → ι → ℝ) :
    vecDiscreteH1Norm a b 0 r = 0 := by simp [vecDiscreteH1Norm]

@[simp, grind =] theorem vecDiscreteH1NormSq_zero (a b : ℝ) (m : ℕ) :
    vecDiscreteH1NormSq a b m (0 : ℝ → ι → ℝ) = 0 :=
  Finset.sum_eq_zero fun _ _ ↦ discreteH1NormSq_zero a b m

@[simp, grind =] theorem vecDiscreteH1Norm_zero (a b : ℝ) (m : ℕ) :
    vecDiscreteH1Norm a b m (0 : ℝ → ι → ℝ) = 0 := by
  rw [vecDiscreteH1Norm_def, vecDiscreteH1NormSq_zero, Real.sqrt_zero]

/-- Nonnegativity of `TauCeti.vecDiscreteH1NormSq` when `a ≤ b`. -/
theorem vecDiscreteH1NormSq_nonneg {a b : ℝ} (hab : a ≤ b) (m : ℕ) (r : ℝ → ι → ℝ) :
    0 ≤ vecDiscreteH1NormSq a b m r :=
  Finset.sum_nonneg fun _ _ ↦ discreteH1NormSq_nonneg hab m _

/-- Nonnegativity of `TauCeti.vecDiscreteH1Norm`. -/
theorem vecDiscreteH1Norm_nonneg (a b : ℝ) (m : ℕ) (r : ℝ → ι → ℝ) :
    0 ≤ vecDiscreteH1Norm a b m r := Real.sqrt_nonneg _

/-- Squaring `TauCeti.vecDiscreteH1Norm` recovers `TauCeti.vecDiscreteH1NormSq` when `a ≤ b`. -/
theorem vecDiscreteH1Norm_sq {a b : ℝ} (hab : a ≤ b) (m : ℕ) (r : ℝ → ι → ℝ) :
    vecDiscreteH1Norm a b m r ^ 2 = vecDiscreteH1NormSq a b m r :=
  Real.sq_sqrt (vecDiscreteH1NormSq_nonneg hab m r)

/-- Positive homogeneity of `TauCeti.vecDiscreteH1NormSq`. -/
theorem vecDiscreteH1NormSq_smul (a b : ℝ) (m : ℕ) (c : ℝ) (r : ℝ → ι → ℝ) :
    vecDiscreteH1NormSq a b m (c • r) = c ^ 2 * vecDiscreteH1NormSq a b m r := by
  rw [vecDiscreteH1NormSq_def, vecDiscreteH1NormSq_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ discreteH1NormSq_smul a b m c (fun t ↦ r t i)

/-- Positive homogeneity of `TauCeti.vecDiscreteH1Norm`. -/
theorem vecDiscreteH1Norm_smul (a b : ℝ) (m : ℕ) (c : ℝ) (r : ℝ → ι → ℝ) :
    vecDiscreteH1Norm a b m (c • r) = |c| * vecDiscreteH1Norm a b m r := by
  rw [vecDiscreteH1Norm_def, vecDiscreteH1NormSq_smul, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq_eq_abs, ← vecDiscreteH1Norm_def]

end VectorDiscreteH1

private lemma panel_deriv_sq_sub_diff_sq {a b : ℝ} (hab : a < b) {m k : ℕ} (hm : 1 ≤ m)
    (hk : k < m) {v v' : ℝ → ℝ} (hv : ∀ t ∈ Icc a b, HasDerivAt v (v' t) t)
    (hv' : ContinuousOn v' (Icc a b)) :
    (∫ t in intervalIntegral.trapezoidalNode a b m k..
        intervalIntegral.trapezoidalNode a b m (k + 1), v' t ^ 2) -
      ((m : ℝ) / (b - a)) * (v (intervalIntegral.trapezoidalNode a b m (k + 1)) -
        v (intervalIntegral.trapezoidalNode a b m k)) ^ 2 =
      ∫ t in intervalIntegral.trapezoidalNode a b m k..
        intervalIntegral.trapezoidalNode a b m (k + 1),
        (v' t - (∫ τ in intervalIntegral.trapezoidalNode a b m k..
          intervalIntegral.trapezoidalNode a b m (k + 1), v' τ) /
          intervalIntegral.trapezoidalStep a b m) ^ 2 := by
  have hm0 : m ≠ 0 := Nat.one_le_iff_ne_zero.mp hm
  set h := intervalIntegral.trapezoidalStep a b m; set x := intervalIntegral.trapezoidalNode a b m
  have hh_pos : 0 < h := intervalIntegral.trapezoidalStep_pos hab (Nat.succ_le_iff.mp hm)
  have hdx : x (k + 1) - x k = h := intervalIntegral.trapezoidalNode_succ_sub a b m k
  have hlt : x k < x (k + 1) := by linarith
  have hsub : Icc (x k) (x (k + 1)) ⊆ Icc a b := Icc_subset_Icc
    (intervalIntegral.trapezoidalNode_mem_Icc hab.le hm0 hk.le).1
    (intervalIntegral.trapezoidalNode_mem_Icc hab.le hm0 hk).2
  have hg1 : IntervalIntegrable v' volume (x k) (x (k + 1)) :=
    (hv'.mono hsub).intervalIntegrable_of_Icc hlt.le
  have hg2 : IntervalIntegrable (fun t ↦ v' t ^ 2) volume (x k) (x (k + 1)) :=
    ((hv'.pow 2).mono hsub).intervalIntegrable_of_Icc hlt.le
  have hftc : ∫ t in x k..x (k + 1), v' t = v (x (k + 1)) - v (x k) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ hv t (hsub (uIcc_of_le hlt.le ▸ ht))) hg1
  set I := ∫ τ in x k..x (k + 1), v' τ; set c := I / h
  simp_rw [show ∀ t, (v' t - c) ^ 2 = v' t ^ 2 - 2 * c * v' t + c ^ 2 from fun _ ↦ by ring]
  rw [intervalIntegral.integral_add (hg2.sub (hg1.const_mul (2 * c))) intervalIntegrable_const,
    intervalIntegral.integral_sub hg2 (hg1.const_mul (2 * c)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, hdx]
  have hinv : ((m : ℝ) / (b - a)) * (v (x (k + 1)) - v (x k)) ^ 2 = I ^ 2 / h := by
    rw [← hftc, show h = (b - a) / (m : ℝ) from intervalIntegral.trapezoidalStep_def a b m]
    field_simp
  rw [hinv]; change (∫ t in x k..x (k + 1), v' t ^ 2) - I ^ 2 / h =
    (∫ t in x k..x (k + 1), v' t ^ 2) - 2 * c * I + h * c ^ 2
  have hh0 : h ≠ 0 := hh_pos.ne'; dsimp only [c]; field_simp; ring

private lemma sum_panel_integral_deriv_sq {a b : ℝ} (hab : a ≤ b) {m : ℕ} (hm0 : m ≠ 0)
    {v' : ℝ → ℝ} (hv' : ContinuousOn v' (Icc a b)) :
    ∫ t in a..b, v' t ^ 2 = ∑ k ∈ Finset.range m,
      ∫ t in intervalIntegral.trapezoidalNode a b m k..
        intervalIntegral.trapezoidalNode a b m (k + 1), v' t ^ 2 := by
  have hsum := intervalIntegral.sum_integral_adjacent_intervals
    (a := intervalIntegral.trapezoidalNode a b m) (n := m) (f := fun t ↦ v' t ^ 2) fun k hk ↦
      ((hv'.pow 2).mono (Icc_subset_Icc
        (intervalIntegral.trapezoidalNode_mem_Icc hab hm0 hk.le).1
        (intervalIntegral.trapezoidalNode_mem_Icc hab hm0 hk).2)).intervalIntegrable_of_Icc
        (μ := volume) (intervalIntegral.trapezoidalNode_mono hab m (Nat.le_succ k))
  rw [intervalIntegral.trapezoidalNode_zero, intervalIntegral.trapezoidalNode_self a b hm0] at hsum
  exact hsum.symm

/-- **Jensen's inequality for the discrete Dirichlet energy** on `[a, b]` (`a < b`, `1 ≤ m`). -/
theorem discreteH1DerivSq_le_integral_deriv_sq {a b : ℝ} (hab : a < b) {m : ℕ} (hm : 1 ≤ m)
    {v v' : ℝ → ℝ} (hv : ∀ t ∈ Icc a b, HasDerivAt v (v' t) t)
    (hv' : ContinuousOn v' (Icc a b)) :
    ((m : ℝ) / (b - a)) * ∑ k ∈ Finset.range m,
      (v (intervalIntegral.trapezoidalNode a b m (k + 1)) -
        v (intervalIntegral.trapezoidalNode a b m k)) ^ 2 ≤ ∫ t in a..b, v' t ^ 2 := by
  rw [sum_panel_integral_deriv_sq hab.le (Nat.one_le_iff_ne_zero.mp hm) hv', Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk ↦ sub_nonneg.mp ?_
  rw [panel_deriv_sq_sub_diff_sq hab hm (Finset.mem_range.mp hk) hv hv']
  exact intervalIntegral.integral_nonneg
    (intervalIntegral.trapezoidalNode_mono hab.le m (Nat.le_succ k)) fun _ _ ↦ sq_nonneg _

/-- **Quantitative $O(m^{-2})$ error bound for the discrete Dirichlet energy**. -/
theorem integral_deriv_sq_sub_discreteH1DerivSq_le {a b M₂ : ℝ} (hab : a < b) {m : ℕ}
    (hm : 1 ≤ m) {v v' v'' : ℝ → ℝ}
    (hv : ∀ t ∈ Icc a b, HasDerivAt v (v' t) t) (hv' : ∀ t ∈ Icc a b, HasDerivAt v' (v'' t) t)
    (hv'' : ContinuousOn v'' (Icc a b)) (hM₂_nn : 0 ≤ M₂) (hM₂ : ∀ t ∈ Icc a b, |v'' t| ≤ M₂) :
    (∫ t in a..b, v' t ^ 2) - ((m : ℝ) / (b - a)) * ∑ k ∈ Finset.range m,
      (v (intervalIntegral.trapezoidalNode a b m (k + 1)) -
        v (intervalIntegral.trapezoidalNode a b m k)) ^ 2 ≤
      M₂ ^ 2 * (b - a) ^ 3 / (m : ℝ) ^ 2 := by
  have hm0 : m ≠ 0 := Nat.one_le_iff_ne_zero.mp hm
  have hm_pos : 0 < m := Nat.succ_le_iff.mp hm
  have hv'_cont : ContinuousOn v' (Icc a b) := fun t ht ↦ (hv' t ht).continuousAt.continuousWithinAt
  set h := intervalIntegral.trapezoidalStep a b m; set x := intervalIntegral.trapezoidalNode a b m
  have hh_pos : 0 < h := intervalIntegral.trapezoidalStep_pos hab hm_pos
  rw [sum_panel_integral_deriv_sq hab.le hm0 hv'_cont, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hpanel : ∀ k ∈ Finset.range m,
      (∫ t in x k..x (k + 1), v' t ^ 2) - ((m : ℝ) / (b - a)) * (v (x (k + 1)) - v (x k)) ^ 2 ≤
        M₂ ^ 2 * h ^ 3 := by
    intro k hk
    have hk_lt : k < m := Finset.mem_range.mp hk
    have hsub : Icc (x k) (x (k + 1)) ⊆ Icc a b := Icc_subset_Icc
      (intervalIntegral.trapezoidalNode_mem_Icc hab.le hm0 hk_lt.le).1
      (intervalIntegral.trapezoidalNode_mem_Icc hab.le hm0 hk_lt).2
    have hdx : x (k + 1) - x k = h := intervalIntegral.trapezoidalNode_succ_sub a b m k
    have hlt : x k < x (k + 1) := by linarith
    rw [panel_deriv_sq_sub_diff_sq hab hm hk_lt hv hv'_cont]
    set c := (∫ τ in x k..x (k + 1), v' τ) / h
    have hdev : ∀ t ∈ Icc (x k) (x (k + 1)), |v' t - c| ≤ M₂ * h := by
      intro t ht
      have hdiff_eq : v' t - c = (∫ τ in x k..x (k + 1), (v' t - v' τ)) / h := by
        rw [intervalIntegral.integral_sub intervalIntegrable_const
          ((hv'_cont.mono hsub).intervalIntegrable_of_Icc hlt.le),
          intervalIntegral.integral_const, smul_eq_mul, hdx]; dsimp only [c]; field_simp
      rw [hdiff_eq, abs_div, abs_of_pos hh_pos, div_le_iff₀ hh_pos]
      have hpt_osc : ∀ τ ∈ Icc (x k) (x (k + 1)), |v' t - v' τ| ≤ M₂ * h := by
        intro τ hτ
        have hsub_τt : uIcc τ t ⊆ Icc a b := (uIcc_subset_Icc hτ ht).trans hsub
        rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ hv' s (hsub_τt hs))
          ((hv''.mono hsub_τt).intervalIntegrable), ← Real.norm_eq_abs]
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M₂) fun s hs ↦ ?_).trans
          (mul_le_mul_of_nonneg_left ?_ hM₂_nn)
        · rw [Real.norm_eq_abs]; exact hM₂ s (hsub_τt (uIoc_subset_uIcc hs))
        · rw [abs_le]; constructor <;> linarith [ht.1, ht.2, hτ.1, hτ.2]
      calc |∫ τ in x k..x (k + 1), (v' t - v' τ)|
          = ‖∫ τ in x k..x (k + 1), (v' t - v' τ)‖ := (Real.norm_eq_abs _).symm
        _ ≤ (M₂ * h) * |x (k + 1) - x k| := intervalIntegral.norm_integral_le_of_norm_le_const
              fun τ hτ ↦ (Real.norm_eq_abs _).trans_le
                (hpt_osc τ (uIcc_of_le hlt.le ▸ uIoc_subset_uIcc hτ))
        _ = M₂ * h * h := by rw [hdx, abs_of_pos hh_pos]
    have hpanel_int : ∫ t in x k..x (k + 1), (v' t - c) ^ 2 ≤
        ∫ _t in x k..x (k + 1), (M₂ * h) ^ 2 :=
      intervalIntegral.integral_mono_on hlt.le
        ((((hv'_cont.mono hsub).sub continuousOn_const).pow 2).intervalIntegrable_of_Icc hlt.le)
        intervalIntegrable_const fun t ht ↦ by
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hdev t ht) 2
    rw [intervalIntegral.integral_const, smul_eq_mul, hdx] at hpanel_int
    linarith [show h * (M₂ * h) ^ 2 = M₂ ^ 2 * h ^ 3 by ring]
  have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  calc ∑ k ∈ Finset.range m, ((∫ t in x k..x (k + 1), v' t ^ 2) -
        ((m : ℝ) / (b - a)) * (v (x (k + 1)) - v (x k)) ^ 2)
      ≤ ∑ _k ∈ Finset.range m, (M₂ ^ 2 * h ^ 3) := Finset.sum_le_sum hpanel
    _ = (m : ℝ) * (M₂ ^ 2 * ((b - a) / (m : ℝ)) ^ 3) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, h,
            intervalIntegral.trapezoidalStep_def]
    _ = M₂ ^ 2 * (b - a) ^ 3 / (m : ℝ) ^ 2 := by field_simp

/-- **Quantitative $O(m^{-2})$ error bound for `TauCeti.discreteH1NormSq`**. -/
theorem abs_integral_sub_discreteH1NormSq_le {a b M₁ M₂ : ℝ} (hab : a < b) {m : ℕ} (hm : 1 ≤ m)
    {v v' v'' : ℝ → ℝ}
    (hv : ∀ t ∈ Icc a b, HasDerivAt v (v' t) t) (hv' : ∀ t ∈ Icc a b, HasDerivAt v' (v'' t) t)
    (hv'' : ContinuousOn v'' (Icc a b))
    (hM₁ : ∀ t ∈ Icc a b, |2 * (v' t ^ 2 + v t * v'' t)| ≤ M₁)
    (hM₂_nn : 0 ≤ M₂) (hM₂ : ∀ t ∈ Icc a b, |v'' t| ≤ M₂) :
    |(∫ t in a..b, (v t ^ 2 + v' t ^ 2)) - discreteH1NormSq a b m v| ≤
      (M₁ / 12 + M₂ ^ 2) * (b - a) ^ 3 / (m : ℝ) ^ 2 := by
  have hv_cont : ContinuousOn v (Icc a b) := fun t ht ↦ (hv t ht).continuousAt.continuousWithinAt
  have hv'_cont : ContinuousOn v' (Icc a b) := fun t ht ↦ (hv' t ht).continuousAt.continuousWithinAt
  have h1 : ∀ t ∈ Icc a b, HasDerivAt (fun s ↦ v s ^ 2) (2 * v t * v' t) t := fun t ht ↦ by
    convert (hv t ht).mul (hv t ht) using 1
    · ext s; simp [sq]
    · ring
  have h2 : ∀ t ∈ Icc a b, HasDerivAt (fun s ↦ 2 * v s * v' s)
      (2 * (v' t ^ 2 + v t * v'' t)) t := fun t ht ↦
    (((hv t ht).const_mul 2).mul (hv' t ht)).congr_deriv (by ring)
  have h2_cont : ContinuousOn (fun t ↦ 2 * (v' t ^ 2 + v t * v'' t)) (Icc a b) :=
    continuousOn_const.mul ((hv'_cont.pow 2).add (hv_cont.mul hv''))
  have htrap := intervalIntegral.abs_integral_sub_compositeTrapezoidal_le hab.le
    (Nat.succ_le_iff.mp hm) h1 h2 (h2_cont.intervalIntegrable_of_Icc hab.le) hM₁
  have hjen := discreteH1DerivSq_le_integral_deriv_sq hab hm hv hv'_cont
  have hder := integral_deriv_sq_sub_discreteH1DerivSq_le hab hm hv hv' hv'' hM₂_nn hM₂
  have hv2_int : IntervalIntegrable (fun t ↦ v t ^ 2) volume a b :=
    (hv_cont.pow 2).intervalIntegrable_of_Icc hab.le
  have hv'2_int : IntervalIntegrable (fun t ↦ v' t ^ 2) volume a b :=
    (hv'_cont.pow 2).intervalIntegrable_of_Icc hab.le
  rw [intervalIntegral.integral_add hv2_int hv'2_int, discreteH1NormSq_def]
  set E₁ := (∫ t in a..b, v t ^ 2) - intervalIntegral.compositeTrapezoidal (fun t ↦ v t ^ 2) a b m
  set E₂ := (∫ t in a..b, v' t ^ 2) - ((m : ℝ) / (b - a)) * ∑ k ∈ Finset.range m,
    (v (intervalIntegral.trapezoidalNode a b m (k + 1)) -
      v (intervalIntegral.trapezoidalNode a b m k)) ^ 2
  have hE₂ : |E₂| ≤ M₂ ^ 2 * (b - a) ^ 3 / (m : ℝ) ^ 2 := by
    rwa [abs_of_nonneg (sub_nonneg.mpr hjen)]
  calc |((∫ t in a..b, v t ^ 2) + ∫ t in a..b, v' t ^ 2) -
        (intervalIntegral.compositeTrapezoidal (fun t ↦ v t ^ 2) a b m +
          ((m : ℝ) / (b - a)) * ∑ k ∈ Finset.range m,
            (v (intervalIntegral.trapezoidalNode a b m (k + 1)) -
              v (intervalIntegral.trapezoidalNode a b m k)) ^ 2)|
      = |E₁ + E₂| := by dsimp only [E₁, E₂]; ring_nf
    _ ≤ |E₁| + |E₂| := abs_add_le _ _
    _ ≤ M₁ * (b - a) ^ 3 / (12 * (m : ℝ) ^ 2) + M₂ ^ 2 * (b - a) ^ 3 / (m : ℝ) ^ 2 :=
          add_le_add htrap hE₂
    _ = (M₁ / 12 + M₂ ^ 2) * (b - a) ^ 3 / (m : ℝ) ^ 2 := by ring

/-- **Convergence of `TauCeti.discreteH1NormSq`** as `m → ∞` for `v ∈ C²([a, b])` (`a < b`). -/
theorem tendsto_discreteH1NormSq {a b : ℝ} (hab : a < b) {v v' v'' : ℝ → ℝ}
    (hv : ∀ t ∈ Icc a b, HasDerivAt v (v' t) t) (hv' : ∀ t ∈ Icc a b, HasDerivAt v' (v'' t) t)
    (hv'' : ContinuousOn v'' (Icc a b)) :
    Tendsto (fun m ↦ discreteH1NormSq a b m v) atTop
      (nhds (∫ t in a..b, (v t ^ 2 + v' t ^ 2))) := by
  have hne : (Icc a b).Nonempty := nonempty_Icc.mpr hab.le
  have hv_cont : ContinuousOn v (Icc a b) := fun t ht ↦ (hv t ht).continuousAt.continuousWithinAt
  have hv'_cont : ContinuousOn v' (Icc a b) := fun t ht ↦ (hv' t ht).continuousAt.continuousWithinAt
  have h2_cont : ContinuousOn (fun t ↦ 2 * (v' t ^ 2 + v t * v'' t)) (Icc a b) :=
    continuousOn_const.mul ((hv'_cont.pow 2).add (hv_cont.mul hv''))
  obtain ⟨x₁, _, hx₁⟩ := isCompact_Icc.exists_isMaxOn hne h2_cont.abs
  obtain ⟨x₂, _, hx₂⟩ := isCompact_Icc.exists_isMaxOn hne hv''.abs
  let M₁ : ℝ := |2 * (v' x₁ ^ 2 + v x₁ * v'' x₁)|; let M₂ : ℝ := |v'' x₂|
  have hzero : Tendsto (fun m : ℕ ↦ (M₁ / 12 + M₂ ^ 2) * (b - a) ^ 3 / (m : ℝ) ^ 2)
      atTop (nhds 0) := by
    have hmul := (tendsto_inv_atTop_zero.comp
      ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp
        tendsto_natCast_atTop_atTop)).const_mul ((M₁ / 12 + M₂ ^ 2) * (b - a) ^ 3)
    rw [mul_zero] at hmul; exact hmul.congr fun _ ↦ (div_eq_mul_inv _ _).symm
  rw [Metric.tendsto_atTop] at hzero ⊢; intro ε hε; obtain ⟨N, hN⟩ := hzero ε hε
  refine ⟨max N 1, fun m hm ↦ ?_⟩
  have hle := abs_integral_sub_discreteH1NormSq_le hab (le_trans (le_max_right N 1) hm)
    hv hv' hv'' (fun _ ht ↦ hx₁ ht) (abs_nonneg _) (fun _ ht ↦ hx₂ ht)
  have hbound_nn : 0 ≤ (M₁ / 12 + M₂ ^ 2) * (b - a) ^ 3 / (m : ℝ) ^ 2 := by
    have hba : 0 ≤ b - a := sub_nonneg.mpr hab.le; have h1 : 0 ≤ M₁ := abs_nonneg _; positivity
  have hNm := hN m (le_trans (le_max_left N 1) hm)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hbound_nn] at hNm
  rw [Real.dist_eq, abs_sub_comm]; exact lt_of_le_of_lt hle hNm

/-- **Convergence of `TauCeti.discreteH1Norm`** as `m → ∞` for `v ∈ C²([a, b])` (`a < b`). -/
theorem tendsto_discreteH1Norm {a b : ℝ} (hab : a < b) {v v' v'' : ℝ → ℝ}
    (hv : ∀ t ∈ Icc a b, HasDerivAt v (v' t) t) (hv' : ∀ t ∈ Icc a b, HasDerivAt v' (v'' t) t)
    (hv'' : ContinuousOn v'' (Icc a b)) :
    Tendsto (fun m ↦ discreteH1Norm a b m v) atTop
      (nhds (Real.sqrt (∫ t in a..b, (v t ^ 2 + v' t ^ 2)))) :=
  (Real.continuous_sqrt.tendsto _).comp (tendsto_discreteH1NormSq hab hv hv' hv'')

/-- **Convergence of `TauCeti.vecDiscreteH1NormSq`** for `C²` vector functions on `[a, b]`. -/
theorem tendsto_vecDiscreteH1NormSq {a b : ℝ} (hab : a < b) {ι : Type*} [Fintype ι]
    {r dr ddr : ℝ → ι → ℝ}
    (hr : ∀ t ∈ Icc a b, HasDerivAt r (dr t) t) (hdr : ∀ t ∈ Icc a b, HasDerivAt dr (ddr t) t)
    (hddr : ContinuousOn ddr (Icc a b)) :
    Tendsto (fun m ↦ vecDiscreteH1NormSq a b m r) atTop
      (nhds (∑ i, ∫ t in a..b, (r t i ^ 2 + dr t i ^ 2))) :=
  tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_discreteH1NormSq hab
    (fun t ht ↦ hasDerivAt_pi.mp (hr t ht) i) (fun t ht ↦ hasDerivAt_pi.mp (hdr t ht) i)
    ((continuous_apply i).comp_continuousOn hddr)

/-- **Convergence of `TauCeti.vecDiscreteH1Norm`** for `C²` vector functions on `[a, b]`. -/
theorem tendsto_vecDiscreteH1Norm {a b : ℝ} (hab : a < b) {ι : Type*} [Fintype ι]
    {r dr ddr : ℝ → ι → ℝ}
    (hr : ∀ t ∈ Icc a b, HasDerivAt r (dr t) t) (hdr : ∀ t ∈ Icc a b, HasDerivAt dr (ddr t) t)
    (hddr : ContinuousOn ddr (Icc a b)) :
    Tendsto (fun m ↦ vecDiscreteH1Norm a b m r) atTop
      (nhds (Real.sqrt (∑ i, ∫ t in a..b, (r t i ^ 2 + dr t i ^ 2)))) :=
  (Real.continuous_sqrt.tendsto _).comp (tendsto_vecDiscreteH1NormSq hab hr hdr hddr)

end DiscreteH1

/-! ### 6. Nontrivial Witnesses and Sharpness -/

section Sharpness

local instance instIsFiniteMeasureIntervalEmbeddingIooZero {T : ℝ} :
    IsFiniteMeasure (volume.restrict ((⟨Ioo 0 T, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) :=
  ⟨by simp⟩

/-- **Necessity of length dependence as `T → 0⁺`**: no constant `C : ℝ` independent of `T > 0`
satisfies `|u(t)| ≤ C * ‖u‖` for all `u ∈ H¹(0, T)` and `t ∈ [0, T]`. -/
theorem not_exists_uniform_bound_independent_of_length :
    ¬ ∃ C : ℝ, ∀ (T : ℝ) (hT : 0 < T) (u : W1p volume ⟨Ioo 0 T, isOpen_Ioo⟩ 2)
      (t : Icc (0 : ℝ) T), |W1p.intervalRepresentativeL hT u t| ≤ C * ‖u‖ := by
  rintro ⟨C, hC⟩
  let M : ℝ := max C 0 + 1; have hM_pos : 0 < M := by positivity
  let T : ℝ := (1 / M) ^ 2; have hT : 0 < T := by positivity
  have hbound := hC T hT (W1p.const 1) ⟨0, left_mem_Icc.mpr hT.le⟩
  rw [W1p.intervalRepresentativeL_const, ContinuousMap.const_apply, abs_one,
    W1p.norm_const_Ioo hT.le 1, abs_one, one_mul, sub_zero,
    Real.sqrt_sq (div_nonneg zero_le_one hM_pos.le)] at hbound
  have hCM : C * (1 / M) ≤ max C 0 / M := by
    rw [mul_one_div]; exact div_le_div_of_nonneg_right (le_max_left C 0) hM_pos.le
  have hlt : max C 0 / M < 1 := (div_lt_one hM_pos).mpr (by dsimp only [M]; linarith)
  linarith

/-- Exact `H¹(0, T)` squared norm of `t ↦ Real.exp (-t)` equals `1 - Real.exp (-2 * T)`. -/
theorem integral_exp_neg_sq_add_deriv_sq (T : ℝ) :
    ∫ s in (0 : ℝ)..T, (Real.exp (-s) ^ 2 + (-Real.exp (-s)) ^ 2) = 1 - Real.exp (-2 * T) := by
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) T, HasDerivAt (fun t ↦ -Real.exp (-2 * t))
      (Real.exp (-s) ^ 2 + (-Real.exp (-s)) ^ 2) s := fun s _ ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ -2 * t) (-2) s :=
      ((hasDerivAt_id' s).const_mul (-2 : ℝ)).congr_deriv (by ring)
    refine hlin.exp.neg.congr_deriv ?_
    rw [neg_sq, ← two_mul, sq, ← Real.exp_add]; ring_nf
  have hc : Continuous (fun s : ℝ ↦ Real.exp (-s)) := Real.continuous_exp.comp continuous_neg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (((hc.pow 2).add (hc.neg.pow 2)).intervalIntegrable 0 T)]
  simp only [mul_zero, Real.exp_zero]; ring

/-- Exact Sobolev ratio `1 / (1 - Real.exp (-2 * T))` for `f(t) = Real.exp (-t)` on `(0, T)`. -/
theorem exp_neg_sobolev_ratio (T : ℝ) :
    |Real.exp (-(0 : ℝ))| ^ 2 /
        (∫ s in (0 : ℝ)..T, (Real.exp (-s) ^ 2 + (-Real.exp (-s)) ^ 2)) =
      1 / (1 - Real.exp (-2 * T)) := by
  rw [integral_exp_neg_sq_add_deriv_sq T]; norm_num

/-- For every `0 < T`, the Sobolev ratio of `t ↦ Real.exp (-t)` on `(0, T)` strictly exceeds `1`. -/
theorem one_lt_exp_neg_sobolev_ratio {T : ℝ} (hT : 0 < T) :
    1 < |Real.exp (-(0 : ℝ))| ^ 2 /
      (∫ s in (0 : ℝ)..T, (Real.exp (-s) ^ 2 + (-Real.exp (-s)) ^ 2)) := by
  rw [exp_neg_sobolev_ratio T]
  have hexp_lt : Real.exp (-2 * T) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  rw [one_lt_div (by linarith)]; linarith [Real.exp_pos (-2 * T)]

/-- **Sharpness of the asymptotic constant `1` on every `(0, T)`** (`0 < T`). -/
theorem exists_w1p_norm_lt_abs_intervalRepresentativeL {T : ℝ} (hT : 0 < T) :
    ∃ u : W1p volume ⟨Ioo 0 T, isOpen_Ioo⟩ 2,
      ‖u‖ < |W1p.intervalRepresentativeL hT u ⟨0, left_mem_Icc.mpr hT.le⟩| := by
  let f : ℝ → ℝ := fun t ↦ Real.exp (-t)
  have hf_cd : ContDiff ℝ 1 f := Real.contDiff_exp.comp contDiff_neg
  have hf_der : ∀ t, deriv f t = -Real.exp (-t) := fun t ↦
    ((hasDerivAt_neg t).exp.congr_deriv (by ring)).deriv
  have hdf_mem : MemLp (deriv f) 2 (volume.restrict (Ioo 0 T)) :=
    ((Real.continuous_exp.comp continuous_neg).neg.continuousOn.congr fun t _ ↦
      hf_der t).memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  obtain ⟨u, hu_val, hu_grad⟩ :=
    hf_cd.contDiffOn.absolutelyContinuousOnInterval.exists_w1p_value_gradient_ae_eq hdf_mem
  have hrep : W1p.intervalRepresentativeL hT u =
      ⟨fun t : Icc (0 : ℝ) T ↦ f t.val, hf_cd.continuous.comp continuous_subtypeVal⟩ := by
    refine (W1p.intervalRepresentativeL_eq_iff hT u _).mpr ?_
    filter_upwards [hu_val, ae_restrict_mem measurableSet_Ioo] with t ht hmem
    simpa only [ContinuousMap.coe_mk, projIcc_of_mem hT.le (Ioo_subset_Icc_self hmem)] using ht
  have hval0 : |W1p.intervalRepresentativeL hT u ⟨0, left_mem_Icc.mpr hT.le⟩| = 1 := by
    rw [hrep]; simp [f]
  have hnorm_sq : ‖u‖ ^ 2 = 1 - Real.exp (-2 * T) := by
    rw [W1p.norm_sq_eq_setIntegral_Ioo u, ← integral_exp_neg_sq_add_deriv_sq T,
      intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [hu_val, hu_grad] with t htv htg; rw [htv, htg, hf_der t]
  exact ⟨u, by rw [hval0]; nlinarith [norm_nonneg u, Real.exp_pos (-2 * T)]⟩

end Sharpness

end TauCeti
