module

public import Mathlib.Analysis.Fourier.LpSpace
public import TauCeti.Analysis.Fourier.LpSpace
public import TauCeti.Analysis.Sobolev.W1p.Basic

import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.ExpNegAbs
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Fourier $L^1$ Inversion Estimate on $H^1(\mathbb{R})$

On the real line, every function $f \in H^1(\mathbb{R}) = W^{1,2}(\mathbb{R})$ has an integrable
inverse Fourier transform satisfying the sharp Cauchy--Schwarz bound
$$\|\mathcal{F}^{-1} f\|_{L^1(\mathbb{R})}
  \le \frac{1}{\sqrt{\pi}} \bigl(\|f\|_{L^2(\mathbb{R})} + \|f'\|_{L^2(\mathbb{R})}\bigr),$$
with Mathlib's frequency normalization
$(\mathcal{F}^{-1} g)(x) = \int_{\mathbb{R}} e^{2\pi i t x} g(t)\,\mathrm{d}t$.
Splitting frequency space at $r = (2\pi)^{-1}$ into $[-r, r]$ and $\mathbb{R} \setminus [-r, r]$,
applying Cauchy--Schwarz and Plancherel on each piece, and passing from $C^1_c(\mathbb{R})$ to
$H^1(\mathbb{R}; \mathbb{C})$ and `TauCeti.W1p` via density and Fatou's lemma gives the estimate.

## Main declarations

* `MeasureTheory.Integrable.eLpNorm_fourierInv_two_eq`,
  `MeasureTheory.Integrable.memLp_fourierInv_two`: Plancherel identity and $L^2$ membership for
  `𝓕⁻ f` on $L^1 \cap L^2$ (using `TauCeti`'s `MeasureTheory.Integrable.coeFn_fourierInv_toLp`).
* `MeasureTheory.integral_norm_fourierInv_le_of_differentiable`,
  `MeasureTheory.integral_norm_fourierInv_le_of_testFunction`: Hilbert-space-valued $L^1$ Fourier
  inversion estimate for differentiable functions and $C^1_c$ test functions on $\mathbb{R}$.
* `MeasureTheory.integral_norm_fourierInv_le_of_hasWeakLineDerivOn`,
  `MeasureTheory.integral_norm_fourierInv_le_of_w1p`,
  `MeasureTheory.integral_norm_fourierInv_le_of_memLp_two`,
  `MeasureTheory.integral_norm_fourierInv_le_of_contDiff`: Sobolev $H^1(\mathbb{R})$ extensions.
* `MeasureTheory.exists_memLp_w1p_fourierInv_sharpness`: nontrivial $e^{-|x|}$ Sobolev witness
  and $1_{[-1, 1]} \in L^1 \cap L^2$ counterexample with non-integrable inverse Fourier transform.

## References

* Yifei Xiong, Nianqiao Phyllis Ju, Vinayak Rao, *Statistical Properties of Nonparametric MLE
  under Laplace Noise*, arXiv:2608.25997 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal FourierTransform Real InnerProductSpace Distributions Topology

namespace MeasureTheory

section LpFourierInv

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

namespace Integrable

variable {f : E → F}

/-- Plancherel's theorem on `L¹ ∩ L²` for the inverse Fourier integral:
`eLpNorm (𝓕⁻ f) 2 volume = eLpNorm f 2 volume`. -/
theorem eLpNorm_fourierInv_two_eq (hf : Integrable f) (hf₂ : MemLp f 2) :
    eLpNorm (𝓕⁻ f) 2 volume = eLpNorm f 2 volume := by
  rw [← eLpNorm_congr_ae (hf.coeFn_fourierInv_toLp hf₂), ← eLpNorm_congr_ae hf₂.coeFn_toLp,
    ← ENNReal.toReal_eq_toReal_iff' (Lp.eLpNorm_ne_top _) (Lp.eLpNorm_ne_top _), ← Lp.norm_def,
    ← Lp.norm_def]
  exact (Lp.fourierTransformₗᵢ E F).symm.norm_map (hf₂.toLp f)

/-- The inverse Fourier integral of an integrable, square-integrable function belongs to `L²`. -/
theorem memLp_fourierInv_two (hf : Integrable f) (hf₂ : MemLp f 2) : MemLp (𝓕⁻ f) 2 :=
  (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2
    ((hf.eLpNorm_fourierInv_two_eq hf₂).trans_lt hf₂.eLpNorm_lt_top)

end Integrable

end LpFourierInv

private lemma continuous_deriv_of_contDiff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} (hf : ContDiff ℝ 1 f) : Continuous (deriv f) := by
  have hd : deriv f = fun x ↦ fderiv ℝ f x 1 := funext fun _ ↦ (fderiv_apply_one_eq_deriv).symm
  rw [hd]; exact (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma norm_fourierInv_deriv_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : ℝ → F} (hf1 : Integrable f volume) (hfd : Differentiable ℝ f)
    (hf'1 : Integrable (deriv f) volume) (x : ℝ) :
    ‖𝓕⁻ (deriv f) x‖ = 2 * Real.pi * |x| * ‖𝓕⁻ f x‖ := by
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_deriv hf1 hfd hf'1]
  dsimp only; rw [← Real.fourierInv_eq_fourier_neg, norm_smul]
  congr 1; simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_assoc]

private lemma weight_memLp_compl :
    let r : ℝ := (2 * Real.pi)⁻¹; let A : Set ℝ := Icc (-r) r
    MemLp (fun x : ℝ ↦ (2 * Real.pi * |x|)⁻¹) 2 (volume.restrict Aᶜ) ∧
      (eLpNorm (fun x : ℝ ↦ (2 * Real.pi * |x|)⁻¹) 2 (volume.restrict Aᶜ)).toReal =
        (Real.sqrt Real.pi)⁻¹ := by
  intro r A; have hr : 0 < r := by positivity
  let w : ℝ → ℝ := fun x ↦ (2 * Real.pi * |x|)⁻¹
  have hint_eq : EqOn (fun x : ℝ ↦ (2 * Real.pi) ^ (-2 : ℝ) * x ^ (-2 : ℝ))
      (fun x : ℝ ↦ ‖w x‖ ^ 2) (Ioi r) := fun x hx ↦ by
    have hxp : 0 < x := hr.trans hx; dsimp only [w]
    rw [Real.norm_eq_abs, abs_inv, abs_mul, abs_mul, abs_two, abs_of_pos Real.pi_pos,
      abs_of_pos hxp, abs_of_pos hxp, inv_pow, mul_pow, mul_inv, Real.rpow_neg (by positivity),
      Real.rpow_neg hxp.le]; norm_cast
  have hint_Ioi : IntegrableOn (fun x : ℝ ↦ ‖w x‖ ^ 2) (Ioi r) volume := IntegrableOn.congr_fun
    ((integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num) hr).const_mul _) hint_eq
    measurableSet_Ioi
  have heq_Ioi : ∫ x in Ioi r, ‖w x‖ ^ 2 = (2 * Real.pi)⁻¹ := by
    rw [← setIntegral_congr_fun measurableSet_Ioi hint_eq, integral_const_mul,
      integral_Ioi_rpow_of_lt (by norm_num) hr, show (-2 + 1 : ℝ) = -1 by norm_num,
      Real.rpow_neg_one, inv_inv, Real.rpow_neg (by positivity),
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    dsimp [r]; field_simp [Real.pi_ne_zero]
  have hcompl : Aᶜ = Iio (-r) ∪ Ioi r := by
    ext x; rw [mem_compl_iff, mem_Icc, mem_union, mem_Iio, mem_Ioi, not_and_or, not_le, not_le]
  have hneg := Measure.measurePreserving_neg (volume : Measure ℝ)
  have heven : ∀ x : ℝ, ‖w (-x)‖ ^ 2 = ‖w x‖ ^ 2 := fun x ↦ by simp [w, abs_neg]
  have hpre : (fun x : ℝ ↦ -x) ⁻¹' Iio (-r) = Ioi r := by ext x; simp
  have hint_Iio : IntegrableOn (fun x : ℝ ↦ ‖w x‖ ^ 2) (Iio (-r)) volume :=
    (hneg.integrableOn_comp_preimage (MeasurableEquiv.neg ℝ).measurableEmbedding).1 <| by
      rw [hpre]; exact hint_Ioi.congr_fun (fun x _ ↦ (heven x).symm) measurableSet_Ioi
  have heq_Iio : ∫ x in Iio (-r), ‖w x‖ ^ 2 = (2 * Real.pi)⁻¹ := by
    rw [← hneg.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
      (fun x ↦ ‖w x‖ ^ 2) (Iio (-r)), hpre]; simp_rw [heven]; exact heq_Ioi
  have hmem : MemLp w 2 (volume.restrict Aᶜ) := (memLp_two_iff_integrable_sq_norm
    (continuous_const.mul continuous_abs).measurable.inv.aestronglyMeasurable).2
    (hcompl ▸ hint_Iio.union hint_Ioi)
  have hsq : (eLpNorm w 2 (volume.restrict Aᶜ)).toReal ^ 2 = Real.pi⁻¹ := by
    rw [← Lp.norm_toLp _ hmem, MemLp.norm_toLp_sq, hcompl, setIntegral_union
      (Set.disjoint_left.2 fun _ h1 h2 ↦ by linarith [mem_Iio.1 h1, mem_Ioi.1 h2])
      measurableSet_Ioi hint_Iio hint_Ioi, heq_Iio, heq_Ioi]; field_simp [Real.pi_ne_zero]; ring
  exact ⟨hmem, by rw [← Real.sqrt_sq ENNReal.toReal_nonneg, hsq, Real.sqrt_inv]⟩

/-- **Fourier $L^1$ inversion estimate on differentiable $H^1(\mathbb{R}; F)$ functions.**
For any differentiable $f : \mathbb{R} \to F$ valued in a complex Hilbert space $F$ such that
$f, f' \in L^1(\mathbb{R}; F) \cap L^2(\mathbb{R}; F)$, the inverse Fourier transform `𝓕⁻ f`
is integrable and satisfies
`∫ x, ‖𝓕⁻ f x‖ ≤ (Real.sqrt Real.pi)⁻¹ * ((eLpNorm f 2).toReal + (eLpNorm (deriv f) 2).toReal)`.
-/
theorem integral_norm_fourierInv_le_of_differentiable {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] {f : ℝ → F}
    (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume) (hfd : Differentiable ℝ f)
    (hf'1 : Integrable (deriv f) volume) (hf'2 : MemLp (deriv f) 2 volume) :
    Integrable (𝓕⁻ f) volume ∧
      ∫ x : ℝ, ‖𝓕⁻ f x‖ ≤
        (Real.sqrt Real.pi)⁻¹ *
          ((eLpNorm f 2 volume).toReal + (eLpNorm (deriv f) 2 volume).toReal) := by
  let r : ℝ := (2 * Real.pi)⁻¹; let A : Set ℝ := Icc (-r) r; have hr : 0 < r := by positivity
  have hu2 : MemLp (𝓕⁻ f) 2 volume := hf1.memLp_fourierInv_two hf2
  have huA := hu2.restrict A
  have : IsFiniteMeasure (volume.restrict A) := ⟨by simp [A]⟩
  have hint_A : IntegrableOn (fun x : ℝ ↦ ‖𝓕⁻ f x‖) A volume := (huA.integrable (by norm_num)).norm
  have hbd_A : ∫ x in A, ‖𝓕⁻ f x‖ ≤ (Real.sqrt Real.pi)⁻¹ * (eLpNorm f 2 volume).toReal := by
    have hcoeff : ((volume.restrict A) Set.univ ^ (1 - 1 / (2 : ℝ≥0∞).toReal)).toReal =
        (Real.sqrt Real.pi)⁻¹ := by
      rw [Measure.restrict_apply_univ, Real.volume_Icc, show r - -r = Real.pi⁻¹ by
          dsimp [r]; field_simp [Real.pi_ne_zero]; ring, ENNReal.toReal_ofNat,
        show (1 - 1 / (2 : ℝ) : ℝ) = 1 / 2 by norm_num, ← ENNReal.toReal_rpow,
        ENNReal.toReal_ofReal (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_inv]
    exact (huA.integral_norm_le_mul_eLpNorm (by norm_num)).trans <| hcoeff ▸
      mul_le_mul_of_nonneg_left (hf1.eLpNorm_fourierInv_two_eq hf2 ▸ ENNReal.toReal_mono
        hu2.eLpNorm_ne_top (eLpNorm_mono_measure _ Measure.restrict_le_self)) (by positivity)
  obtain ⟨hg_mem, hg_norm⟩ := weight_memLp_compl
  let g : ℝ → ℝ := fun x ↦ (2 * Real.pi * |x|)⁻¹; let h : ℝ → ℝ := fun x ↦ ‖𝓕⁻ (deriv f) x‖
  have hh_mem_full : MemLp h 2 volume := (hf'1.memLp_fourierInv_two hf'2).norm
  have hh_mem := hh_mem_full.restrict Aᶜ
  have hprod_int : Integrable (fun x ↦ g x * h x) (volume.restrict Aᶜ) :=
    hg_mem.integrable_mul hh_mem
  have hprod_eq : EqOn (fun x : ℝ ↦ g x * h x) (fun x : ℝ ↦ ‖𝓕⁻ f x‖) Aᶜ := fun x hx ↦ by
    rw [mem_compl_iff, mem_Icc, not_and_or, not_le, not_le] at hx
    have hxr : r < |x| := hx.elim (fun h1 ↦ lt_of_lt_of_le (by linarith) (neg_le_abs x))
      (fun h2 ↦ lt_of_lt_of_le h2 (le_abs_self x))
    dsimp [g, h]; rw [norm_fourierInv_deriv_eq hf1 hfd hf'1 x, ← mul_assoc,
      inv_mul_cancel₀ (mul_pos (by positivity) (hr.trans hxr)).ne', one_mul]
  have hint_norm : Integrable (fun x : ℝ ↦ ‖𝓕⁻ f x‖) volume := integrableOn_univ.1 <|
    Set.union_compl_self A ▸ hint_A.union
      (IntegrableOn.congr_fun hprod_int hprod_eq measurableSet_Icc.compl)
  have hbd_Ac : ∫ x in Aᶜ, ‖𝓕⁻ f x‖ ≤
      (Real.sqrt Real.pi)⁻¹ * (eLpNorm (deriv f) 2 volume).toReal := by
    have hprod_eLp : ∫ x in Aᶜ, ‖𝓕⁻ f x‖ = (eLpNorm (g • h) 1 (volume.restrict Aᶜ)).toReal := by
      rw [show g • h = fun x ↦ g x * h x from rfl,
        eLpNorm_one_eq_lintegral_eNorm hprod_int.aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm hprod_int,
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _),
        ← setIntegral_congr_fun measurableSet_Icc.compl hprod_eq,
        ← setIntegral_congr_fun measurableSet_Icc.compl fun x _ ↦
          Real.norm_of_nonneg (mul_nonneg (inv_nonneg.2 (by positivity)) (norm_nonneg _))]
    have hh_le : (eLpNorm h 2 (volume.restrict Aᶜ)).toReal ≤ (eLpNorm (deriv f) 2 volume).toReal :=
      (hf'1.eLpNorm_fourierInv_two_eq hf'2 ▸ eLpNorm_norm _
        (hf'1.memLp_fourierInv_two hf'2).aestronglyMeasurable) ▸ ENNReal.toReal_mono
        hh_mem_full.eLpNorm_ne_top (eLpNorm_mono_measure _ Measure.restrict_le_self)
    rw [hprod_eLp, ← hg_norm]
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top hg_mem.eLpNorm_ne_top hh_mem.eLpNorm_ne_top)
      (eLpNorm_smul_le_mul_eLpNorm hg_mem.aestronglyMeasurable hh_mem.aestronglyMeasurable)).trans
      (by rw [ENNReal.toReal_mul]; gcongr)
  refine ⟨(integrable_norm_iff hf1.continuous_fourierInv.aestronglyMeasurable).1 hint_norm, ?_⟩
  rw [← integral_add_compl measurableSet_Icc hint_norm, mul_add]; exact add_le_add hbd_A hbd_Ac

/-- **Fourier $L^1$ estimate on compactly supported $C^1$ functions.** Every compactly supported
$C^1$ function $\varphi : \mathbb{R} \to F$ valued in a complex Hilbert space $F$ satisfies
$\mathcal{F}^{-1}\varphi \in L^1(\mathbb{R}; F)$ and
`∫ x, ‖𝓕⁻ φ x‖ ≤ (Real.sqrt Real.pi)⁻¹ * ((eLpNorm φ 2).toReal + (eLpNorm (deriv φ) 2).toReal)`.
-/
theorem integral_norm_fourierInv_le_of_testFunction {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] {φ : ℝ → F}
    (hφc : ContDiff ℝ 1 φ) (hφs : HasCompactSupport φ) :
    Integrable (𝓕⁻ φ) volume ∧
      ∫ x : ℝ, ‖𝓕⁻ φ x‖ ≤
        (Real.sqrt Real.pi)⁻¹ *
          ((eLpNorm φ 2 volume).toReal + (eLpNorm (deriv φ) 2 volume).toReal) :=
  let hd := continuous_deriv_of_contDiff hφc
  integral_norm_fourierInv_le_of_differentiable
    (hφc.continuous.integrable_of_hasCompactSupport hφs)
    (hφc.continuous.memLp_of_hasCompactSupport hφs) (hφc.differentiable one_ne_zero)
    (hd.integrable_of_hasCompactSupport hφs.deriv) (hd.memLp_of_hasCompactSupport hφs.deriv)

private lemma ae_restrict_top_to_univ {α : Type*} [MeasurableSpace α] [TopologicalSpace α]
    {μ : Measure α} {p q : α → ℝ} (h : p =ᵐ[μ.restrict ((⊤ : Opens α) : Set α)] q) :
    p =ᵐ[μ] q := h.filter_mono (le_of_eq (by rw [Opens.coe_top, Measure.restrict_univ]))

private lemma eLpNorm_restrict_top (g : ℝ → ℝ) :
    eLpNorm g 2 ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)) = eLpNorm g 2 volume := by
  rw [Opens.coe_top, Measure.restrict_univ]

private lemma exists_w1p_ae_eq_of_hasWeakLineDerivOn {g g' : ℝ → ℝ}
    (hg : MemLp g 2 volume) (hg' : MemLp g' 2 volume)
    (hw : TauCeti.HasWeakLineDerivOn volume (⊤ : Opens ℝ) g g' 1) :
    ∃ u : TauCeti.W1p (volume : Measure ℝ) (⊤ : Opens ℝ) 2,
      (TauCeti.W1p.value u : ℝ → ℝ) =ᵐ[volume] g ∧
        (TauCeti.W1p.gradient u : ℝ → ℝ) =ᵐ[volume] g' := by
  have hvol : (volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ) = volume := by
    rw [Opens.coe_top, Measure.restrict_univ]
  let D : ℝ → ℝ →L[ℝ] ℝ := fun x ↦ innerSL ℝ (g' x)
  have hD_weak : TauCeti.HasWeakFDerivOn volume (⊤ : Opens ℝ) g D :=
    TauCeti.hasWeakFDerivOn_iff.2 fun v ↦ by
      have hv := hw.smul_direction v; rw [smul_eq_mul, mul_one] at hv
      exact hv.congr_ae_deriv (Eventually.of_forall fun x ↦ by dsimp [D]; rw [conj_trivial])
  have hD_mem : MemLp D 2 ((volume : Measure ℝ).restrict (⊤ : Opens ℝ)) := by
    rw [hvol]
    exact (InnerProductSpace.toDual ℝ ℝ).toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp'
      hg'
  obtain ⟨u, hu, hgu⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
    (by rwa [hvol]) hD_mem hD_weak
  exact ⟨u, ae_restrict_top_to_univ hu, (ae_restrict_top_to_univ hgu).mono fun x hx ↦ by
    rw [hx]; exact (InnerProductSpace.toDual ℝ ℝ).symm_apply_apply (g' x)⟩

private lemma exists_seq_tendsto_of_denseRange {α : Type*} [PseudoMetricSpace α] {ι : Type*}
    (f : ι → α) (hf : DenseRange f) (x : α) :
    ∃ s : ℕ → ι, Tendsto (fun n ↦ f (s n)) atTop (𝓝 x) := by
  choose s hs using fun n : ℕ ↦ Metric.denseRange_iff.1 hf x (1 / ((n : ℝ) + 1)) (by positivity)
  exact ⟨s, tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ ↦ dist_nonneg)
    (fun n ↦ by rw [dist_comm]; exact (hs n).le) tendsto_one_div_add_atTop_nhds_zero_nat⟩

private lemma tendsto_eLpNorm_complex_of_Lp {f1 f2 : ℕ → ℝ → ℝ} {g : ℝ → ℂ}
    {u1 u2 : ℕ → Lp ℝ 2 ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ))}
    {v1 v2 : Lp ℝ 2 ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ))}
    (hg : MemLp g 2 volume) (hv1 : (v1 : ℝ → ℝ) =ᵐ[volume] fun x ↦ (g x).re)
    (hv2 : (v2 : ℝ → ℝ) =ᵐ[volume] fun x ↦ (g x).im)
    (hu1 : ∀ n, (u1 n : ℝ → ℝ) =ᵐ[volume] f1 n) (hu2 : ∀ n, (u2 n : ℝ → ℝ) =ᵐ[volume] f2 n)
    (ht1 : Tendsto u1 atTop (𝓝 v1)) (ht2 : Tendsto u2 atTop (𝓝 v2)) :
    Tendsto (fun n ↦ eLpNorm (fun x ↦ ((f1 n x : ℂ) + Complex.I * (f2 n x : ℂ)) - g x) 2 volume)
      atTop (𝓝 0) := by
  have hreal : ∀ {f : ℕ → ℝ → ℝ} {h : ℝ → ℝ}
      {u : ℕ → Lp ℝ 2 ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ))}
      {v : Lp ℝ 2 ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ))},
      (v : ℝ → ℝ) =ᵐ[volume] h → (∀ n, (u n : ℝ → ℝ) =ᵐ[volume] f n) → Tendsto u atTop (𝓝 v) →
      Tendsto (fun n ↦ eLpNorm (fun x ↦ f n x - h x) 2 volume) atTop (𝓝 0) := fun hv hu ht ↦ by
    simpa [ENNReal.ofReal_zero] using ((ENNReal.continuous_ofReal.tendsto 0).comp
      (tendsto_iff_norm_sub_tendsto_zero.1 ht)).congr fun n ↦ by
      rw [Function.comp_apply, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _),
        eLpNorm_restrict_top]
      exact eLpNorm_congr_ae <| by
        filter_upwards [ae_restrict_top_to_univ (Lp.coeFn_sub _ _), hu n, hv] with x hx h1 h2
        rw [hx, Pi.sub_apply, h1, h2]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [add_zero] using (hreal hv1 hu1 ht1).add (hreal hv2 hu2 ht2))
    (fun _ ↦ bot_le) fun n ↦ ?_
  have htop : (volume : Measure ℝ) ≤ (volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ) :=
    le_of_eq (by rw [Opens.coe_top, Measure.restrict_univ])
  have hscale : ∀ (c : ℂ) (_ : ‖c‖ = 1) (p q : ℝ → ℝ), AEStronglyMeasurable p volume →
      AEStronglyMeasurable q volume → eLpNorm (fun x ↦ c * ((p x : ℂ) - (q x : ℂ))) 2 volume =
        eLpNorm (fun x ↦ p x - q x) 2 volume := fun c hc p q hp hq ↦
    eLpNorm_congr_norm_ae (aestronglyMeasurable_const.mul
      ((Complex.ofRealCLM.continuous.comp_aestronglyMeasurable hp).sub
        (Complex.ofRealCLM.continuous.comp_aestronglyMeasurable hq))) (hp.sub hq)
      (Eventually.of_forall fun x ↦ by
        rw [norm_mul, hc, one_mul, ← Complex.ofReal_sub, Complex.norm_real])
  rw [show (fun x ↦ ((f1 n x : ℂ) + Complex.I * (f2 n x : ℂ)) - g x) =
      (fun x ↦ (1 : ℂ) * ((f1 n x : ℂ) - ((g x).re : ℂ))) +
        (fun x ↦ Complex.I * ((f2 n x : ℂ) - ((g x).im : ℂ))) from by
    ext x; (conv_lhs => rw [← Complex.re_add_im (g x)]); dsimp only [Pi.add_apply]; ring]
  refine (eLpNorm_add_le one_le_two).trans_eq ?_
  have hg1 : AEStronglyMeasurable (fun x ↦ (g x).re) volume :=
    (Complex.reCLM.comp_memLp' hg).aestronglyMeasurable
  have hg2 : AEStronglyMeasurable (fun x ↦ (g x).im) volume :=
    (Complex.imCLM.comp_memLp' hg).aestronglyMeasurable
  rw [hscale 1 norm_one _ _ (((Lp.aestronglyMeasurable (u1 n)).mono_measure htop).congr (hu1 n))
      hg1,
    hscale Complex.I Complex.norm_I _ _
      (((Lp.aestronglyMeasurable (u2 n)).mono_measure htop).congr (hu2 n)) hg2]

private lemma tendsto_toLp_of_eLpNorm_sub {g : ℕ → ℝ → ℂ} {g0 : ℝ → ℂ}
    (hm : ∀ n, MemLp (g n) 2 volume) (hg0 : MemLp g0 2 volume)
    (heLp : Tendsto (fun n ↦ eLpNorm (g n - g0) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (hm n).toLp (g n)) atTop (𝓝 (hg0.toLp g0)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h0 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp heLp; rw [ENNReal.toReal_zero] at h0
  exact h0.congr fun n ↦ by
    rw [Function.comp_apply, show (hm n).toLp (g n) - hg0.toLp g0 = ((hm n).sub hg0).toLp (g n - g0)
      from Lp.ext ((Lp.coeFn_sub _ _).trans
        (((hm n).coeFn_toLp.sub hg0.coeFn_toLp).trans ((hm n).sub hg0).coeFn_toLp.symm)),
      Lp.norm_toLp]

/-- **Fourier $L^1$ inversion estimate on $H^1(\mathbb{R}; \mathbb{C})$.** If `f, f' : ℝ → ℂ`
lie in `L²(ℝ; ℂ)` and `f'` is the weak derivative of `f` on `ℝ`, then the `L²` inverse Fourier
transform `v := (Lp.fourierTransformₗᵢ ℝ ℂ).symm (hf.toLp f)` is integrable on `ℝ` and satisfies
`∫ x, ‖v x‖ ≤ (Real.sqrt Real.pi)⁻¹ * ((eLpNorm f 2).toReal + (eLpNorm f' 2).toReal)`. -/
theorem integral_norm_fourierInv_le_of_hasWeakLineDerivOn {f f' : ℝ → ℂ}
    (hf : MemLp f 2 volume) (hf' : MemLp f' 2 volume)
    (hw : TauCeti.HasWeakLineDerivOn volume (⊤ : Opens ℝ) f f' 1) :
    let v : Lp ℂ 2 volume := (Lp.fourierTransformₗᵢ ℝ ℂ).symm (hf.toLp f)
    Integrable (v : ℝ → ℂ) volume ∧
      ∫ x : ℝ, ‖v x‖ ≤
        (Real.sqrt Real.pi)⁻¹ * ((eLpNorm f 2 volume).toReal + (eLpNorm f' 2 volume).toReal) := by
  intro v
  obtain ⟨u1, hu1v, hu1g⟩ := exists_w1p_ae_eq_of_hasWeakLineDerivOn
    (Complex.reCLM.comp_memLp' hf) (Complex.reCLM.comp_memLp' hf') (hw.clm_comp Complex.reCLM)
  obtain ⟨u2, hu2v, hu2g⟩ := exists_w1p_ae_eq_of_hasWeakLineDerivOn
    (Complex.imCLM.comp_memLp' hf) (Complex.imCLM.comp_memLp' hf') (hw.clm_comp Complex.imCLM)
  have hdense := TauCeti.W1p.denseRange_ofTestFunctionₗ_top (mu := (volume : Measure ℝ))
    (p := 2) (by norm_num)
  obtain ⟨φ1, hφ1⟩ := exists_seq_tendsto_of_denseRange _ hdense u1
  obtain ⟨φ2, hφ2⟩ := exists_seq_tendsto_of_denseRange _ hdense u2
  let ψ : ℕ → ℝ → ℂ := fun n x ↦ ((φ1 n x : ℝ) : ℂ) + Complex.I * ((φ2 n x : ℝ) : ℂ)
  have hψ_cont : ∀ n, ContDiff ℝ 1 (ψ n) := fun n ↦
    (Complex.ofRealCLM.contDiff.comp ((φ1 n).contDiff.of_le (by simp))).add
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp ((φ2 n).contDiff.of_le (by simp))))
  have hψ_supp : ∀ n, HasCompactSupport (ψ n) := fun n ↦
    ((φ1 n).hasCompactSupport.comp_left Complex.ofReal_zero).add
      (((φ2 n).hasCompactSupport.comp_left Complex.ofReal_zero).mul_left)
  have hψ_deriv : ∀ n x, deriv (ψ n) x = ((deriv (φ1 n : ℝ → ℝ) x : ℝ) : ℂ) +
      Complex.I * ((deriv (φ2 n : ℝ → ℝ) x : ℝ) : ℂ) := fun n x ↦
    (((φ1 n).contDiff.differentiable (by simp) x).hasDerivAt.ofReal_comp.add
      ((((φ2 n).contDiff.differentiable (by simp) x).hasDerivAt.ofReal_comp).const_mul
        Complex.I)).deriv
  have hψ_mem : ∀ n, MemLp (ψ n) 2 volume := fun n ↦
    (hψ_cont n).continuous.memLp_of_hasCompactSupport (hψ_supp n)
  have hψ'_mem : ∀ n, MemLp (deriv (ψ n)) 2 volume := fun n ↦
    (continuous_deriv_of_contDiff (hψ_cont n)).memLp_of_hasCompactSupport (hψ_supp n).deriv
  have hgrad_ae : ∀ (φ : ℕ → 𝓓((⊤ : Opens ℝ), ℝ)) (n : ℕ),
      (TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 (φ n)) : ℝ → ℝ) =ᵐ[volume]
        deriv (φ n : ℝ → ℝ) := fun φ n ↦
    (TauCeti.W1p.gradient_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) (φ n)).trans
      (Eventually.of_forall fun x ↦ by
        apply (InnerProductSpace.toDual ℝ ℝ).injective; ext
        simp [toDual_gradient, InnerProductSpace.toDual_apply_apply])
  have hΨ_tend := tendsto_toLp_of_eLpNorm_sub hψ_mem hf <|
    tendsto_eLpNorm_complex_of_Lp hf hu1v hu2v
      (fun n ↦ TauCeti.W1p.value_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) (φ1 n))
      (fun n ↦ TauCeti.W1p.value_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) (φ2 n))
      (TauCeti.W1p.tendsto_iff_value_gradient.1 hφ1).1
      (TauCeti.W1p.tendsto_iff_value_gradient.1 hφ2).1
  have hΨ'_tend := tendsto_toLp_of_eLpNorm_sub hψ'_mem hf' <|
    (tendsto_eLpNorm_complex_of_Lp hf' hu1g hu2g (hgrad_ae φ1) (hgrad_ae φ2)
      (TauCeti.W1p.tendsto_iff_value_gradient.1 hφ1).2
      (TauCeti.W1p.tendsto_iff_value_gradient.1 hφ2).2).congr fun n ↦
        eLpNorm_congr_ae (Eventually.of_forall fun x ↦ by dsimp; rw [hψ_deriv n x])
  obtain ⟨ns, hns_mono, hns_ae⟩ := (tendstoInMeasure_of_tendsto_Lp
    (((Lp.fourierTransformₗᵢ ℝ ℂ).symm.continuous.tendsto _).comp hΨ_tend)).exists_seq_tendsto_ae
  have hk := fun k ↦ integral_norm_fourierInv_le_of_testFunction (hψ_cont (ns k)) (hψ_supp (ns k))
  have hlim_ae : ∀ᵐ x ∂volume, Tendsto (fun k ↦ ‖𝓕⁻ (ψ (ns k)) x‖ₑ) atTop (𝓝 ‖v x‖ₑ) := by
    filter_upwards [hns_ae, ae_all_iff.2 fun k ↦
      ((hψ_cont (ns k)).continuous.integrable_of_hasCompactSupport
        (hψ_supp (ns k))).coeFn_fourierInv_toLp (hψ_mem (ns k))] with x hx_t hx_eq
    exact (continuous_eNorm.tendsto (v x)).comp (hx_t.congr fun k ↦ hx_eq k)
  have hfatou : ∫⁻ x : ℝ, ‖v x‖ₑ ≤ liminf (fun k ↦ ∫⁻ x : ℝ, ‖𝓕⁻ (ψ (ns k)) x‖ₑ) atTop :=
    (lintegral_congr_ae (hlim_ae.mono fun x hx ↦ hx.liminf_eq.symm)).trans_le <|
      lintegral_liminf_le' fun k ↦ (hk k).1.aestronglyMeasurable.eNorm
  let Blim := (Real.sqrt Real.pi)⁻¹ * ((eLpNorm f 2 volume).toReal + (eLpNorm f' 2 volume).toReal)
  have hB_tend : Tendsto (fun n ↦ (Real.sqrt Real.pi)⁻¹ * ((eLpNorm (ψ n) 2 volume).toReal +
      (eLpNorm (deriv (ψ n)) 2 volume).toReal)) atTop (𝓝 Blim) := by
    have h1 := hΨ_tend.norm; have h2 := hΨ'_tend.norm; simp_rw [Lp.norm_toLp] at h1 h2
    exact tendsto_const_nhds.mul (h1.add h2)
  have hle : ∫⁻ x : ℝ, ‖v x‖ₑ ≤ ENNReal.ofReal Blim := hfatou.trans <|
    (liminf_le_liminf (Eventually.of_forall fun k ↦ by
      rw [← ofReal_integral_norm_eq_lintegral_eNorm (hk k).1]
      exact ENNReal.ofReal_le_ofReal (hk k).2)).trans_eq
      ((ENNReal.continuous_ofReal.tendsto Blim).comp
        (hB_tend.comp hns_mono.tendsto_atTop)).liminf_eq
  have hv_int : Integrable (v : ℝ → ℂ) volume := ⟨Lp.aestronglyMeasurable v,
    (hasFiniteIntegral_iff_eNorm).2 (hle.trans_lt ENNReal.ofReal_lt_top)⟩
  exact ⟨hv_int, (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 <|
    (ofReal_integral_norm_eq_lintegral_eNorm hv_int).symm ▸ hle⟩

/-- **Fourier $L^1$ inversion estimate on `TauCeti.W1p`.** Every Sobolev function
`u : TauCeti.W1p (volume : Measure ℝ) (⊤ : Opens ℝ) 2` has complexification
`uC := Complex.ofRealCLM.compLpL 2 volume ((TauCeti.W1p.memLp_value u).toLp (TauCeti.W1p.value u))`
whose $L^2$ inverse Fourier transform `v := (Lp.fourierTransformₗᵢ ℝ ℂ).symm uC` is integrable
on $\mathbb{R}$ and satisfies
`∫ x, ‖v x‖ ≤ (Real.sqrt Real.pi)⁻¹ * (‖TauCeti.W1p.value u‖ + ‖TauCeti.W1p.gradient u‖)`. -/
theorem integral_norm_fourierInv_le_of_w1p
    (u : TauCeti.W1p (volume : Measure ℝ) (⊤ : Opens ℝ) 2) :
    let uC : Lp ℂ 2 (volume : Measure ℝ) :=
      Complex.ofRealCLM.compLpL 2 volume
        ((TauCeti.W1p.memLp_value u).toLp (TauCeti.W1p.value u))
    let v : Lp ℂ 2 (volume : Measure ℝ) := (Lp.fourierTransformₗᵢ ℝ ℂ).symm uC
    Integrable (v : ℝ → ℂ) volume ∧
      ∫ x : ℝ, ‖v x‖ ≤
        (Real.sqrt Real.pi)⁻¹ * (‖TauCeti.W1p.value u‖ + ‖TauCeti.W1p.gradient u‖) := by
  intro uC v
  let f : ℝ → ℂ := fun x ↦ (TauCeti.W1p.value u x : ℂ)
  let f' : ℝ → ℂ := fun x ↦ (TauCeti.W1p.gradient u x : ℂ)
  have hf_real := TauCeti.W1p.memLp_value u
  have hf'_real : MemLp (TauCeti.W1p.gradient u : ℝ → ℝ) 2 volume := (Lp.memLp _).mono_measure
    (le_of_eq (by rw [Opens.coe_top, Measure.restrict_univ]))
  have hf : MemLp f 2 volume := Complex.ofRealCLM.comp_memLp' hf_real
  have hf' : MemLp f' 2 volume := Complex.ofRealCLM.comp_memLp' hf'_real
  have hw_real : TauCeti.HasWeakLineDerivOn volume (⊤ : Opens ℝ) (TauCeti.W1p.value u : ℝ → ℝ)
      (TauCeti.W1p.gradient u : ℝ → ℝ) 1 :=
    ((TauCeti.W1p.hasWeakFDerivOn u).hasWeakLineDerivOn 1).congr_ae_deriv
      (Eventually.of_forall fun x ↦ by simp [innerSL_apply_apply, RCLike.inner_apply])
  have huC_eq : uC = hf.toLp f := Lp.ext <| by
    filter_upwards [Complex.ofRealCLM.coeFn_compLpL (_ : Lp ℝ 2 volume),
      hf_real.coeFn_toLp, hf.coeFn_toLp] with x hx1 hx2 hx3
    dsimp only [uC]; rw [hx1, Complex.ofRealCLM_apply, hx2, hx3]
  have heLp_eq : ∀ (r : Lp ℝ 2 ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)))
      (c : ℝ → ℂ), MemLp (r : ℝ → ℝ) 2 volume → (∀ x, c x = (r x : ℂ)) → MemLp c 2 volume →
      (eLpNorm c 2 volume).toReal = ‖r‖ := fun r c hr hc hcm ↦ by
    rw [eLpNorm_congr_norm_ae hcm.aestronglyMeasurable hr.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by rw [hc x, Complex.norm_real]),
      ← eLpNorm_restrict_top (r : ℝ → ℝ), Lp.norm_def]
  have hmain := integral_norm_fourierInv_le_of_hasWeakLineDerivOn hf hf'
    (hw_real.clm_comp Complex.ofRealCLM)
  rwa [← huC_eq, heLp_eq _ f hf_real (fun _ ↦ rfl) hf,
    heLp_eq _ f' hf'_real (fun _ ↦ rfl) hf'] at hmain

/-- **Pointwise Fourier $L^1$ inversion estimate on
$L^1(\mathbb{R}; \mathbb{C}) \cap H^1(\mathbb{R}; \mathbb{C})$.**
If `f, f' : ℝ → ℂ` satisfy `Integrable f`, `MemLp f 2`, `MemLp f' 2`, and `f'` is the weak
derivative of `f` on $\mathbb{R}$, then the pointwise inverse Fourier integral `𝓕⁻ f` is integrable
and satisfies
`∫ x, ‖𝓕⁻ f x‖ ≤ (Real.sqrt Real.pi)⁻¹ * ((eLpNorm f 2).toReal + (eLpNorm f' 2).toReal)`. -/
theorem integral_norm_fourierInv_le_of_memLp_two {f f' : ℝ → ℂ}
    (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume) (hf' : MemLp f' 2 volume)
    (hw : TauCeti.HasWeakLineDerivOn volume (⊤ : Opens ℝ) f f' 1) :
    Integrable (𝓕⁻ f) volume ∧
      ∫ x : ℝ, ‖𝓕⁻ f x‖ ≤
        (Real.sqrt Real.pi)⁻¹ * ((eLpNorm f 2 volume).toReal + (eLpNorm f' 2 volume).toReal) := by
  obtain ⟨hv_int, hv_bd⟩ := integral_norm_fourierInv_le_of_hasWeakLineDerivOn hf2 hf' hw
  have hae := hf1.coeFn_fourierInv_toLp hf2
  exact ⟨hv_int.congr hae,
    by rw [integral_congr_ae (hae.symm.mono fun x hx ↦ congrArg norm hx)]; exact hv_bd⟩

/-- **Fourier $L^1$ inversion estimate for $C^1$ functions in
$L^1(\mathbb{R}; \mathbb{C}) \cap H^1(\mathbb{R}; \mathbb{C})$**
without an $L^1$ hypothesis on the derivative. -/
theorem integral_norm_fourierInv_le_of_contDiff {f : ℝ → ℂ}
    (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume) (hfc : ContDiff ℝ 1 f)
    (hf'2 : MemLp (deriv f) 2 volume) :
    Integrable (𝓕⁻ f) volume ∧
      ∫ x : ℝ, ‖𝓕⁻ f x‖ ≤
        (Real.sqrt Real.pi)⁻¹ *
          ((eLpNorm f 2 volume).toReal + (eLpNorm (deriv f) 2 volume).toReal) :=
  integral_norm_fourierInv_le_of_memLp_two hf1 hf2 hf'2
    (TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt (hf1.locallyIntegrable.locallyIntegrableOn _)
      ((continuous_deriv_of_contDiff hfc).locallyIntegrable.locallyIntegrableOn _) fun x _ ↦ by
        rw [← fderiv_apply_one_eq_deriv]
        exact ((hfc.differentiable one_ne_zero x).hasFDerivAt).hasLineDerivAt 1)

private lemma integrable_exp_neg_abs_real : Integrable (fun x : ℝ ↦ Real.exp (-|x|)) volume := by
  simpa only [one_mul] using TauCeti.integrable_exp_neg_mul_abs zero_lt_one

private lemma integral_exp_neg_abs_sq_real :
    Integrable (fun x : ℝ ↦ Real.exp (-|x|) ^ 2) volume ∧ ∫ x : ℝ, Real.exp (-|x|) ^ 2 = 1 := by
  have hpow : (fun x : ℝ ↦ Real.exp (-|x|) ^ 2) = fun x : ℝ ↦ Real.exp (-(2 * |x|)) := by
    ext x; rw [← Real.exp_natCast_mul]; ring_nf
  rw [hpow]; exact ⟨TauCeti.integrable_exp_neg_mul_abs two_pos,
    by rw [TauCeti.integral_exp_neg_mul_abs two_pos]; norm_num⟩

private lemma abs_exp_neg_deriv (x : ℝ) :
    |if x < 0 then Real.exp x else -Real.exp (-x)| = Real.exp (-|x|) := by
  split_ifs with hx
  · rw [abs_of_pos (Real.exp_pos _), abs_of_neg hx, neg_neg]
  · rw [abs_neg, abs_of_pos (Real.exp_pos _), abs_of_nonneg (not_lt.1 hx)]

private lemma fourierInv_indicator_neg_one_one (x : ℝ) :
    𝓕⁻ (Set.indicator (Icc (-1 : ℝ) 1) (fun _ ↦ (1 : ℂ))) x =
      ((2 * Real.sinc (2 * Real.pi * x) : ℝ) : ℂ) := by
  have hind : (fun ξ : ℝ ↦ Complex.exp (↑(2 * Real.pi * ⟪ξ, x⟫_ℝ) * Complex.I) •
      (Icc (-1 : ℝ) 1).indicator (fun _ ↦ (1 : ℂ)) ξ) = (Icc (-1 : ℝ) 1).indicator (fun ξ : ℝ ↦
      Complex.exp ((((2 * Real.pi * x) * ξ : ℝ) : ℂ) * Complex.I)) := by
    ext ξ; by_cases hξ : ξ ∈ Icc (-1 : ℝ) 1 <;> simp [hξ, RCLike.inner_apply]
    congr 2; ring
  rw [Real.fourierInv_eq', hind, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  by_cases hx : x = 0
  · subst hx; simp [Real.sinc_zero]; norm_num
  · have hcomp : ∫ ξ in (-1 : ℝ)..1, Complex.exp ((((2 * Real.pi * x) * ξ : ℝ) : ℂ) * Complex.I) =
        (2 * Real.pi * x)⁻¹ • ∫ t in (-(2 * Real.pi * x))..(2 * Real.pi * x),
          Complex.exp ((t : ℂ) * Complex.I) := by
      simpa only [Complex.ofReal_mul, mul_neg, mul_one] using
        intervalIntegral.integral_comp_mul_left (fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I))
          (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hx) (a := -1) (b := 1)
    rw [hcomp, integral_exp_mul_I_eq_sinc, Complex.real_smul, Complex.ofReal_inv]; push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hx, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

/-- **Nontriviality and regularity sharpness for the
$H^1(\mathbb{R}) \to \mathcal{F}^{-1} L^1(\mathbb{R})$ embedding.**
1. The two-sided exponential $x \mapsto e^{-|x|}$ defines a nonzero $u \in W^{1,2}(\mathbb{R})$
   with $\|u\|_{L^2} = \|u'\|_{L^2} = 1$ and $\|\mathcal{F}^{-1} u\|_{L^1} = 1 > 0$.
2. The indicator $1_{[-1, 1]}$ belongs to $L^1(\mathbb{R}) \cap L^2(\mathbb{R})$ while its inverse
   Fourier transform $x \mapsto 2\,\mathrm{sinc}(2\pi x)$ is not integrable on $\mathbb{R}$, showing
   that the weak-derivative hypothesis cannot be omitted. -/
theorem exists_memLp_w1p_fourierInv_sharpness :
    (∃ u : TauCeti.W1p (volume : Measure ℝ) (⊤ : Opens ℝ) 2,
      u ≠ 0 ∧ ‖TauCeti.W1p.value u‖ = 1 ∧ ‖TauCeti.W1p.gradient u‖ = 1 ∧
      let uC : Lp ℂ 2 (volume : Measure ℝ) :=
        Complex.ofRealCLM.compLpL 2 volume
          ((TauCeti.W1p.memLp_value u).toLp (TauCeti.W1p.value u))
      let v : Lp ℂ 2 (volume : Measure ℝ) := (Lp.fourierTransformₗᵢ ℝ ℂ).symm uC
      Integrable (v : ℝ → ℂ) volume ∧ 0 < ∫ x : ℝ, ‖v x‖ ∧ ∫ x : ℝ, ‖v x‖ = 1) ∧
    (∃ g : ℝ → ℂ, Integrable g volume ∧ MemLp g 2 volume ∧ ¬ Integrable (𝓕⁻ g) volume) := by
  refine ⟨?_, ?_⟩
  · let f : ℝ → ℝ := fun x ↦ Real.exp (-|x|)
    let f' : ℝ → ℝ := fun x ↦ if x < 0 then Real.exp x else -Real.exp (-x)
    obtain ⟨hsq_int, hsq_val⟩ := integral_exp_neg_abs_sq_real
    have hf_meas : AEStronglyMeasurable f volume :=
      (Real.continuous_exp.comp continuous_abs.neg).aestronglyMeasurable
    have hf_mem : MemLp f 2 volume := (memLp_two_iff_integrable_sq_norm hf_meas).2 (hsq_int.congr
      (Eventually.of_forall fun x ↦ by dsimp only [f]; rw [Real.norm_eq_abs, sq_abs]))
    have hf'_meas : AEStronglyMeasurable f' volume := (Measurable.ite measurableSet_Iio
      Real.continuous_exp.measurable
      (Real.continuous_exp.comp continuous_neg).neg.measurable).aestronglyMeasurable
    have hf'_mem : MemLp f' 2 volume := (memLp_two_iff_integrable_sq_norm hf'_meas).2 (hsq_int.congr
      (Eventually.of_forall fun x ↦ by dsimp only [f']; rw [Real.norm_eq_abs, abs_exp_neg_deriv]))
    have hf'_int : Integrable f' volume := integrable_exp_neg_abs_real.mono' hf'_meas
      (Eventually.of_forall fun x ↦ (abs_exp_neg_deriv x).le)
    have hw : TauCeti.HasWeakLineDerivOn volume (⊤ : Opens ℝ) f f' 1 := by
      rw [TauCeti.hasWeakLineDerivOn_iff
        (integrable_exp_neg_abs_real.locallyIntegrable.locallyIntegrableOn _)
        (hf'_int.locallyIntegrable.locallyIntegrableOn _)]
      intro φ hφ hφc _
      obtain ⟨r, hr⟩ := hφc.isCompact.isBounded.subset_ball (0 : ℝ); let R : ℝ := max r 1
      have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right r 1)
      have hzero_out : ∀ x, x ∉ Ioo (-R) R → φ x = 0 ∧ deriv φ x = 0 := fun x hx ↦ by
        have hx' : x ∉ tsupport φ := fun ht ↦ hx <| abs_lt.1 <| lt_of_lt_of_le
          (by simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hr ht)
          (le_max_left r 1)
        exact ⟨image_eq_zero_of_notMem_tsupport hx',
          by rw [← fderiv_apply_one_eq_deriv, fderiv_of_notMem_tsupport ℝ hx', zero_apply]⟩
      have hd_cont := continuous_deriv_of_contDiff (hφ.of_le (by simp))
      rw [show (fun x ↦ lineDeriv ℝ φ x 1 • f x) = fun x ↦ deriv φ x * f x from funext fun x ↦ by
          rw [((hφ.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt 1).lineDeriv,
            fderiv_apply_one_eq_deriv, smul_eq_mul],
        show (fun x ↦ φ x • f' x) = fun x ↦ φ x * f' x from funext fun x ↦ smul_eq_mul _ _]
      have h1_int : Integrable (fun x : ℝ ↦ deriv φ x * f x) volume :=
        (hd_cont.mul (Real.continuous_exp.comp continuous_abs.neg)).integrable_of_hasCompactSupport
          hφc.deriv.mul_right
      have h2_int : Integrable (fun x : ℝ ↦ φ x * f' x) volume := by
        obtain ⟨C, hC⟩ := hφ.continuous.bounded_above_of_compact_support hφc
        refine (hf'_int.norm.const_mul C).mono' (hφ.continuous.aestronglyMeasurable.mul hf'_meas)
          (Eventually.of_forall fun x ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (by rw [← Real.norm_eq_abs]; exact hC x) (abs_nonneg _)
      have hsum_int : Integrable (fun x : ℝ ↦ deriv φ x * f x + φ x * f' x) volume :=
        h1_int.add h2_int
      have hleft : ∫ x in (-R)..0, (deriv φ x * f x + φ x * f' x) = φ 0 := by
        have hae : ∀ᵐ x ∂volume, x ∈ uIoc (-R) 0 →
            deriv φ x * f x + φ x * f' x = deriv φ x * Real.exp x + φ x * Real.exp x := by
          filter_upwards [compl_mem_ae_iff.2 Real.volume_singleton] with x hx0 hmem
          rw [uIoc_of_le (by linarith)] at hmem; have hxlt : x < 0 := lt_of_le_of_ne hmem.2 hx0
          dsimp only [f, f']; rw [abs_of_neg hxlt, neg_neg, ite_eq_left hxlt]
        rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun x _ ↦ ((hφ.differentiable (by simp) x).hasDerivAt).mul (Real.hasDerivAt_exp x))
          (((hd_cont.mul Real.continuous_exp).add (hφ.continuous.mul
            Real.continuous_exp)).intervalIntegrable (-R) 0)]
        simp [Pi.mul_apply, (hzero_out (-R) fun h ↦ lt_irrefl (-R) h.1).1]
      have hright : ∫ x in 0..R, (deriv φ x * f x + φ x * f' x) = -φ 0 := by
        have hcongr : EqOn (fun x ↦ deriv φ x * f x + φ x * f' x)
            (fun x ↦ deriv φ x * Real.exp (-x) + φ x * (-Real.exp (-x))) (uIcc 0 R) :=
          fun x hx ↦ by
            rw [uIcc_of_le hR_pos.le] at hx
            dsimp only [f, f']; rw [abs_of_nonneg hx.1, ite_eq_right (not_lt.2 hx.1)]
        have hderiv_R : ∀ x ∈ uIcc 0 R, HasDerivAt (fun t : ℝ ↦ φ t * Real.exp (-t))
            (deriv φ x * Real.exp (-x) + φ x * (-Real.exp (-x))) x := fun x _ ↦ by
          convert ((hφ.differentiable (by simp) x).hasDerivAt).mul (hasDerivAt_neg x).exp using 1
          ring
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt
          hderiv_R (((hd_cont.mul (Real.continuous_exp.comp continuous_neg)).add
            (hφ.continuous.mul (Real.continuous_exp.comp continuous_neg).neg)).intervalIntegrable
            0 R)]
        simp [(hzero_out R fun h ↦ lt_irrefl R h.2).1]
      refine eq_neg_of_add_eq_zero_left ?_
      rw [← integral_add h1_int h2_int, show ∫ x : ℝ, (deriv φ x * f x + φ x * f' x) =
          ∫ x in (-R)..R, (deriv φ x * f x + φ x * f' x) by
          rw [intervalIntegral.integral_of_le (by linarith)]
          exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
            obtain ⟨hφ0, hd0⟩ := hzero_out x fun h ↦ hx (Ioo_subset_Ioc_self h)
            simp [hφ0, hd0]).symm,
        ← intervalIntegral.integral_add_adjacent_intervals
          hsum_int.intervalIntegrable hsum_int.intervalIntegrable, hleft, hright, add_neg_cancel]
    obtain ⟨u, huv, hug⟩ := exists_w1p_ae_eq_of_hasWeakLineDerivOn hf_mem hf'_mem hw
    have hnorm1 : ∀ r : Lp ℝ 2 ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)),
        (∫ x : ℝ, ‖r x‖ ^ 2) = 1 → ‖r‖ = 1 := fun r hr ↦ by
      have hsq : ‖r‖ ^ 2 = 1 := (Lp.integral_norm_sq_eq_norm_sq r).symm.trans <| (congrArg
        (fun μ ↦ ∫ x, ‖r x‖ ^ 2 ∂μ) (by rw [Opens.coe_top, Measure.restrict_univ])).trans hr
      nlinarith [norm_nonneg r]
    have hu_val_norm : ‖TauCeti.W1p.value u‖ = 1 := hnorm1 _ <| Eq.trans (integral_congr_ae
      (huv.mono fun x hx ↦ by dsimp only [f]; rw [hx, Real.norm_eq_abs, sq_abs])) hsq_val
    have hu_grad_norm : ‖TauCeti.W1p.gradient u‖ = 1 := hnorm1 _ <| Eq.trans (integral_congr_ae
      (hug.mono fun x hx ↦ by dsimp only [f']; rw [hx, Real.norm_eq_abs, abs_exp_neg_deriv]))
      hsq_val
    have hu_ne : u ≠ 0 := fun hu0 ↦ by
      rw [hu0, map_zero, norm_zero] at hu_val_norm; simp at hu_val_norm
    let uC : Lp ℂ 2 (volume : Measure ℝ) :=
      Complex.ofRealCLM.compLpL 2 volume ((TauCeti.W1p.memLp_value u).toLp (TauCeti.W1p.value u))
    let v : Lp ℂ 2 (volume : Measure ℝ) := (Lp.fourierTransformₗᵢ ℝ ℂ).symm uC
    have hv_int := (integral_norm_fourierInv_le_of_w1p u).1
    let fC : ℝ → ℂ := fun x ↦ (f x : ℂ)
    have hfC1 : Integrable fC := Complex.ofRealCLM.integrable_comp integrable_exp_neg_abs_real
    have hfC2 : MemLp fC 2 volume := Complex.ofRealCLM.comp_memLp' hf_mem
    have huC_eq : uC = hfC2.toLp fC := Lp.ext <| by
      filter_upwards [Complex.ofRealCLM.coeFn_compLpL (_ : Lp ℝ 2 volume),
        (TauCeti.W1p.memLp_value u).coeFn_toLp, huv, hfC2.coeFn_toLp] with x h1 h2 h3 h4
      dsimp only [uC]; rw [h1, Complex.ofRealCLM_apply, h2, h3, h4]
    have hv_ae : (v : ℝ → ℂ) =ᵐ[volume] 𝓕⁻ fC :=
      show ⇑(𝓕⁻ uC : Lp ℂ 2 volume) =ᵐ[volume] 𝓕⁻ fC from huC_eq ▸ hfC1.coeFn_fourierInv_toLp hfC2
    have hF_int : Integrable (𝓕⁻ fC) volume := hv_int.congr hv_ae
    have hFf_int : Integrable (𝓕 fC) volume := hF_int.comp_neg.congr <| Eventually.of_forall
      fun ξ ↦ by dsimp only; rw [Real.fourierInv_eq_fourier_neg, neg_neg]
    have hint_v : ∫ x : ℝ, ‖v x‖ = 1 := by
      have hinv0 : 𝓕 (𝓕⁻ fC) 0 = fC 0 := congrFun ((Complex.ofRealCLM.continuous.comp
        (Real.continuous_exp.comp continuous_abs.neg)).fourier_fourierInv_eq hfC1 hFf_int) 0
      have hre_eq : (fun ξ : ℝ ↦ ‖𝓕⁻ fC ξ‖) = fun ξ : ℝ ↦ Complex.reCLM (𝓕⁻ fC ξ) :=
        funext fun ξ ↦ by
          have hFe : 𝓕⁻ fC ξ = ((2 / (1 + (2 * Real.pi * ξ) ^ 2) : ℝ) : ℂ) := by
            simpa [Real.fourierInv_eq_fourier_neg, fC, f] using
              TauCeti.fourier_exp_neg_mul_abs zero_lt_one (-ξ)
          rw [hFe, Complex.norm_real, Complex.reCLM_apply, Complex.ofReal_re,
            Real.norm_of_nonneg (by positivity)]
      rw [integral_congr_ae (hv_ae.mono fun x hx ↦ congrArg norm hx), hre_eq,
        Complex.reCLM.integral_comp_comm hF_int, Complex.reCLM_apply,
        show ∫ ξ : ℝ, 𝓕⁻ fC ξ = 1 from by
          have h0 : 𝓕 (𝓕⁻ fC) 0 = ∫ ξ : ℝ, 𝓕⁻ fC ξ := by simp [Real.fourier_eq]
          rw [← h0, hinv0]; simp [fC, f],
        Complex.one_re]
    exact ⟨u, hu_ne, hu_val_norm, hu_grad_norm, hv_int, by linarith, hint_v⟩
  · let g : ℝ → ℂ := Set.indicator (Icc (-1 : ℝ) 1) (fun _ ↦ (1 : ℂ))
    have hg_int : Integrable g volume := (integrableOn_const (C := (1 : ℂ))
      (hs := isCompact_Icc.measure_lt_top.ne)).integrable_indicator measurableSet_Icc
    refine ⟨g, hg_int, (memLp_two_iff_integrable_sq_norm hg_int.aestronglyMeasurable).2
      (hg_int.norm.congr (Eventually.of_forall fun x ↦ by
        dsimp [g]; by_cases hx : x ∈ Icc (-1 : ℝ) 1 <;> simp [hx])), fun hF_int ↦ ?_⟩
    have hsinc_int : Integrable (fun y : ℝ ↦ |Real.sinc y|) volume :=
      (integrable_comp_mul_left_iff (fun y : ℝ ↦ |Real.sinc y|)
        (mul_ne_zero two_ne_zero Real.pi_ne_zero)).1 <|
        ((hF_int.norm.const_mul (2⁻¹ : ℝ)).congr (Eventually.of_forall fun x ↦ by
          dsimp only [g]
          rw [fourierInv_indicator_neg_one_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
            abs_two, inv_mul_cancel_left₀ (by norm_num : (2 : ℝ) ≠ 0)]) :
          Integrable (fun x ↦ |Real.sinc (2 * Real.pi * x)|) volume)
    let I : ℕ → Set ℝ := fun k ↦ Icc (Real.pi / 4 + 2 * Real.pi * k) (Real.pi / 2 + 2 * Real.pi * k)
    have hI_disj : ∀ i j : ℕ, i ≠ j → Disjoint (I i) (I j) := by
      intro j k hjk; wlog hlt : j < k generalizing j k
      · exact (this k j hjk.symm (lt_of_le_of_ne (not_lt.1 hlt) hjk.symm)).symm
      refine Set.disjoint_left.2 fun y hyj hyk ↦ ?_; dsimp [I] at hyj hyk
      have : (j : ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt hlt
      nlinarith [hyj.2, hyk.1, Real.pi_pos]
    have hI_bd : ∀ k : ℕ, (Real.sqrt 2 / 16) * (1 / ((k : ℝ) + 1)) ≤ ∫ y in I k, |Real.sinc y| := by
      intro k
      have h_low : ∀ y ∈ I k, (Real.sqrt 2 / 2) / (2 * Real.pi * ((k : ℝ) + 1)) ≤ |Real.sinc y| :=
        fun y hy ↦ by
          dsimp [I] at hy; let θ : ℝ := y - 2 * Real.pi * k
          have hθ : θ ∈ Icc (Real.pi / 4) (Real.pi / 2) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
          have hsin : Real.sqrt 2 / 2 ≤ Real.sin θ := Real.sin_pi_div_four ▸
            Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
              ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩ hθ.1
          have hy_pos : 0 < y := by
            linarith [hy.1, show 0 ≤ 2 * Real.pi * (k : ℝ) by positivity, Real.pi_pos]
          rw [Real.sinc_of_ne_zero hy_pos.ne', abs_div, abs_of_pos hy_pos,
            show Real.sin y = Real.sin θ from (by
              rw [show y = θ + k * (2 * Real.pi) by dsimp [θ]; ring]
              exact Real.sin_add_nat_mul_two_pi θ k),
            abs_of_nonneg (le_trans (by positivity) hsin)]
          exact div_le_div₀ (le_trans (by positivity) hsin) hsin hy_pos
            (by linarith [hy.2, Real.pi_pos])
      have hmono := setIntegral_mono_on (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne))
        hsinc_int.integrableOn measurableSet_Icc h_low
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith [Real.pi_pos]),
        show (Real.pi / 2 + 2 * Real.pi * k) - (Real.pi / 4 + 2 * Real.pi * k) = Real.pi / 4 by
          ring] at hmono
      refine le_trans (le_of_eq ?_) hmono; field_simp [Real.pi_ne_zero]; ring
    obtain ⟨N, hN⟩ := (tendsto_atTop.1 (Tendsto.const_mul_atTop
      (show (0 : ℝ) < Real.sqrt 2 / 16 by positivity)
      Real.tendsto_sum_range_one_div_nat_succ_atTop) ((∫ y : ℝ, |Real.sinc y|) + 1)).exists
    linarith [show (Real.sqrt 2 / 16) * ∑ k ∈ Finset.range N, (1 / ((k : ℝ) + 1)) ≤
        ∫ y : ℝ, |Real.sinc y| from by
      rw [Finset.mul_sum]; refine (Finset.sum_le_sum fun k _ ↦ hI_bd k).trans ?_
      rw [← integral_biUnion_finset (Finset.range N) (fun _ _ ↦ measurableSet_Icc)
        (fun i _ j _ hij ↦ hI_disj i j hij) (fun _ _ ↦ hsinc_int.integrableOn)]
      exact setIntegral_le_integral hsinc_int (Eventually.of_forall fun _ ↦ abs_nonneg _)]

end MeasureTheory
