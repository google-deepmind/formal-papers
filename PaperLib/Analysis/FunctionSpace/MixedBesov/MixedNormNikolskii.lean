module

public import PaperLib.Analysis.Fourier.TorusGaussianWindow
public import PaperLib.Analysis.FunctionalSpaces.MixedBesov.Basic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

import Mathlib.Analysis.Convolution
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import TauCeti.Analysis.Convolution.Young
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.MeasurableSpace.Pi.Basic

/-!
# Mixed-Norm Nikolskii and Multivariate Hölder Inequalities on `UnitAddTorus`

Provides the uniform $L^r$ bound `UnitAddTorus.eLpNorm_unitVPKernel_le` for the canonical
de la Vallée Poussin kernel `UnitAddTorus.unitVPKernel` on `UnitAddCircle`, the 1D Banach-valued
Nikolskii inequality via Young's convolution inequality, and recursive anisotropic mixed-$L^u$ norms
on `UnitAddTorus (Fin d)` with $d$-dimensional Nikolskii and multivariate Hölder inequalities under
standard Lean axioms.

## Main declarations

* `UnitAddTorus.eLpNorm_unitVPKernel_le`: $L^r$ norm bound for `UnitAddTorus.unitVPKernel`
  ($1 \le r \le \infty$).
* `UnitAddTorus.eLpNorm_unitAddCircle_nikolskii_le`: 1D Banach-valued Nikolskii inequality on
  `UnitAddCircle`.
* `UnitAddTorus.mixedELpNorm`, `UnitAddTorus.mixedELpNorm_const_eq_eLpNorm`: recursive
  anisotropic mixed-$L^u$ seminorm on `UnitAddTorus (Fin d)`.
* `UnitAddTorus.mixedELpNorm_trigPoly_nikolskii_le`: $d$-dimensional anisotropic mixed-norm
  Nikolskii inequality for trigonometric polynomials.
* `UnitAddTorus.integral_prod_rpow_le_mixedELpNorm`: multivariate anisotropic mixed-norm Hölder
  inequality on `UnitAddTorus (Fin d)`.

## References

* Moritz Moeller, *Gelfand and sampling numbers of weighted Wiener spaces*, arXiv:2611.12558
  (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Complex Filter Topology Set
open scoped Convolution ENNReal NNReal ComplexConjugate

namespace UnitAddTorus

private lemma cont_int {X E : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    [NormedAddCommGroup E] {f : X → E} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

private lemma continuous_prod {α β ι : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [CommMonoid β] [ContinuousMul β] (s : Finset ι) (f : ι → α → β)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
      simp only [Finset.prod_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).mul
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma volume_unitAddCircle_eq_haar :
    (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
  simp [AddCircle.volume_eq_smul_haarAddCircle]

private lemma eLpNorm_toReal_rpow_eq_integral {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] {f : X → E} (hf : AEStronglyMeasurable f μ) {r : ℝ} (hr : 0 < r)
    (hint : Integrable (fun x ↦ ‖f x‖ ^ r) μ) :
    (eLpNorm f (ENNReal.ofReal r) μ).toReal ^ r = ∫ x, ‖f x‖ ^ r ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hr).ne' ENNReal.ofReal_ne_top
    hf, ENNReal.toReal_ofReal hr.le]
  have hlin : ∫⁻ x, ‖f x‖ₑ ^ r ∂μ = ENNReal.ofReal (∫ x, ‖f x‖ ^ r ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    exact lintegral_congr fun x ↦ by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr.le]
  have hI0 : 0 ≤ ∫ x, ‖f x‖ ^ r ∂μ := integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [hlin, ENNReal.ofReal_rpow_of_nonneg hI0 (one_div_pos.2 hr).le,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hI0 _), one_div, Real.rpow_inv_rpow hI0 hr.ne']

/-! ### 1. $L^r$ Bound for the de la Vallée Poussin Kernel on `UnitAddCircle` -/

section Kernels

/-- Uniform $L^r$ bound for `UnitAddTorus.unitVPKernel` on `UnitAddCircle` for
$1 \le r \le \infty$. -/
theorem eLpNorm_unitVPKernel_le {r : ℝ≥0∞} (hr : 1 ≤ r) (N : ℕ) :
    eLpNorm (fun t : UnitAddCircle ↦ (unitVPKernel N t : ℂ)) r AddCircle.haarAddCircle ≤
      ENNReal.ofReal (5 * ((N : ℝ) + 1) ^ (1 - 1 / r.toReal)) := by
  let f : UnitAddCircle → ℂ := fun t ↦ (unitVPKernel N t : ℂ)
  have hf_cont : Continuous f := Complex.continuous_ofReal.comp (continuous_unitVPKernel N)
  have hf_l1 : eLpNorm f 1 AddCircle.haarAddCircle ≤ ENNReal.ofReal 3 := by
    rw [eLpNorm_one_eq_lintegral_eNorm hf_cont.aestronglyMeasurable]
    have hlin : ∫⁻ t : UnitAddCircle, ‖f t‖ₑ ∂AddCircle.haarAddCircle =
        ENNReal.ofReal (∫ t : UnitAddCircle, |unitVPKernel N t|) := by
      rw [← volume_unitAddCircle_eq_haar,
        ofReal_integral_eq_lintegral_ofReal (cont_int (continuous_unitVPKernel N).abs)
          (Eventually.of_forall fun _ ↦ abs_nonneg _)]
      exact lintegral_congr fun t ↦ by
        rw [← ofReal_norm]; dsimp only [f]; rw [Complex.norm_real, Real.norm_eq_abs]
    rw [hlin]; exact ENNReal.ofReal_le_ofReal (integral_abs_unitVPKernel_le N)
  have hf_linf : eLpNorm f ∞ AddCircle.haarAddCircle ≤ ENNReal.ofReal (5 * ((N : ℝ) + 1)) := by
    rw [eLpNorm_exponent_top hf_cont.aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_eNorm_bound (Eventually.of_forall fun t ↦ ?_)
    rw [← ofReal_norm]; refine ENNReal.ofReal_le_ofReal ?_
    dsimp only [f]; rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_unitVPKernel_le N t
  set θ : ℝ := 1 - 1 / r.toReal
  have hθ_mem : θ ∈ Set.Icc (0 : ℝ) 1 := by
    rcases eq_or_ne r ∞ with rfl | hr_top
    · simp [θ]
    · have hr1 : 1 ≤ r.toReal := by simpa using ENNReal.toReal_mono hr_top hr
      exact ⟨by linarith [div_le_one_of_le₀ hr1 (by positivity)],
        by linarith [show 0 ≤ 1 / r.toReal by positivity]⟩
  have hr_eq : r⁻¹ = ENNReal.ofReal (1 - θ) * (1 : ℝ≥0∞)⁻¹ + ENNReal.ofReal θ * (∞ : ℝ≥0∞)⁻¹ := by
    simp only [inv_one, mul_one, ENNReal.inv_top, mul_zero, add_zero, θ, sub_sub_cancel]
    rcases eq_or_ne r ∞ with rfl | hr_top
    · simp
    · rw [ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos (zero_lt_one.trans_le hr).ne' hr_top),
        ENNReal.ofReal_one, one_div, ENNReal.ofReal_toReal hr_top]
  have h1θ : 0 ≤ 1 - θ := sub_nonneg.2 hθ_mem.2
  have hθ0 : 0 ≤ θ := hθ_mem.1
  calc eLpNorm f r AddCircle.haarAddCircle
      ≤ eLpNorm f 1 AddCircle.haarAddCircle ^ (1 - θ) *
          eLpNorm f ∞ AddCircle.haarAddCircle ^ θ :=
        MeasureTheory.eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow (μ := AddCircle.haarAddCircle)
          hθ_mem hr_eq
    _ ≤ ENNReal.ofReal 3 ^ (1 - θ) * ENNReal.ofReal (5 * ((N : ℝ) + 1)) ^ θ := by gcongr
    _ = ENNReal.ofReal ((3 : ℝ) ^ (1 - θ) * (5 * ((N : ℝ) + 1)) ^ θ) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by norm_num) h1θ,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) hθ0, ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (5 * ((N : ℝ) + 1) ^ θ) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h35 : (3 : ℝ) ^ (1 - θ) ≤ (5 : ℝ) ^ (1 - θ) :=
          Real.rpow_le_rpow (by norm_num) (by norm_num) h1θ
        calc (3 : ℝ) ^ (1 - θ) * (5 * ((N : ℝ) + 1)) ^ θ
            ≤ (5 : ℝ) ^ (1 - θ) * (5 * ((N : ℝ) + 1)) ^ θ := by gcongr
          _ = ((5 : ℝ) ^ (1 - θ) * (5 : ℝ) ^ θ) * ((N : ℝ) + 1) ^ θ := by
              rw [Real.mul_rpow (by norm_num) (by positivity), mul_assoc]
          _ = 5 * ((N : ℝ) + 1) ^ θ := by
              rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 5), sub_add_cancel, Real.rpow_one]

end Kernels

/-! ### 2. 1D Banach-Valued Nikolskii Inequality -/

section Nikolskii1D

private lemma trigPoly1D_eq_convolution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (a : ℤ) (N : ℕ) (c : ℤ → E) (x : UnitAddCircle) :
    ((fun t : UnitAddCircle ↦ AddCircle.fourier a t * (unitVPKernel N t : ℂ)) ⋆[
      ContinuousLinearMap.lsmul ℂ ℂ, AddCircle.haarAddCircle]
      (fun t : UnitAddCircle ↦
        ∑ k ∈ Finset.Icc (a - (N : ℤ)) (a + (N : ℤ)), AddCircle.fourier k t • c k)) x =
      ∑ k ∈ Finset.Icc (a - (N : ℤ)) (a + (N : ℤ)), AddCircle.fourier k x • c k := by
  let W : UnitAddCircle → ℂ := fun t ↦ AddCircle.fourier a t * (unitVPKernel N t : ℂ)
  let s : Finset ℤ := Finset.Icc (a - (N : ℤ)) (a + (N : ℤ))
  have hW_cont : Continuous W :=
    (AddCircle.fourier a).continuous.mul
      (Complex.continuous_ofReal.comp (continuous_unitVPKernel N))
  have hterm_int (k : ℤ) : Integrable
      (fun t : UnitAddCircle ↦ (W t * AddCircle.fourier k (x - t)) • c k)
      AddCircle.haarAddCircle :=
    cont_int (((hW_cont.mul ((AddCircle.fourier k).continuous.comp
      (continuous_const.sub continuous_id))).smul continuous_const))
  rw [MeasureTheory.convolution_lsmul]
  have hrew (t : UnitAddCircle) :
      W t • (∑ k ∈ s, AddCircle.fourier k (x - t) • c k) =
        ∑ k ∈ s, (W t * AddCircle.fourier k (x - t)) • c k := by
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul]
  change ∫ t : UnitAddCircle,
      W t • (∑ k ∈ s, AddCircle.fourier k (x - t) • c k) ∂AddCircle.haarAddCircle = _
  simp_rw [hrew]; rw [integral_finsetSum s fun k _ ↦ hterm_int k]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [integral_smul_const _ (c k)]; refine congrArg (· • c k) ?_
  have hpt (t : UnitAddCircle) : W t * AddCircle.fourier k (x - t) =
      AddCircle.fourier k x * (AddCircle.fourier (-(k - a)) t • (unitVPKernel N t : ℂ)) := by
    have hfk : AddCircle.fourier k (x - t) = AddCircle.fourier k x * AddCircle.fourier (-k) t := by
      rw [AddCircle.fourier_apply, sub_eq_add_neg, zsmul_add, zsmul_neg, AddCircle.toCircle_add,
        ← neg_zsmul, Circle.coe_mul, ← AddCircle.fourier_apply, ← AddCircle.fourier_apply]
    have hfa : AddCircle.fourier a t * AddCircle.fourier (-k) t =
        AddCircle.fourier (-(k - a)) t := by
      rw [← AddCircle.fourier_add, show a + -k = -(k - a) by ring]
    simp only [W, smul_eq_mul, hfk, hfa.symm]; ring
  simp_rw [hpt, integral_const_mul]
  change AddCircle.fourier k x *
      AddCircle.fourierCoeff (fun t : UnitAddCircle ↦ (unitVPKernel N t : ℂ)) (k - a) =
    AddCircle.fourier k x
  have hmem := Finset.mem_Icc.mp hk
  have hka : |((k - a : ℤ) : ℝ)| ≤ (N : ℝ) + 1 := by
    push_cast; rw [abs_le]
    have h1 : -(N : ℝ) ≤ (k : ℝ) - (a : ℝ) := by exact_mod_cast (show -(N : ℤ) ≤ k - a by omega)
    have h2 : (k : ℝ) - (a : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show k - a ≤ (N : ℤ) by omega)
    exact ⟨by linarith, by linarith⟩
  rw [fourierCoeff_unitVPKernel_eq_one hka, mul_one]

private lemma nikolskii_exists_conv_exp {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q) :
    ∃ r : ℝ≥0∞, 1 ≤ r ∧ r⁻¹ + p⁻¹ = 1 + q⁻¹ ∧
      1 - 1 / r.toReal = 1 / p.toReal - 1 / q.toReal := by
  rcases eq_or_ne q ∞ with rfl | hq_top
  · rcases eq_or_ne p ∞ with rfl | hp_top
    · exact ⟨1, le_rfl, by simp, by simp⟩
    · rcases eq_or_ne p 1 with rfl | hp1
      · exact ⟨∞, le_top, by simp, by simp⟩
      · have hp_gt1 : 1 < p := lt_of_le_of_ne hp (Ne.symm hp1)
        have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp_gt1).ne' hp_top
        let α : ℝ := 1 - 1 / p.toReal
        have hα_pos : 0 < α := sub_pos.2 ((div_lt_one hp_pos).2
          ((ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).2 hp_gt1))
        refine ⟨ENNReal.ofReal α⁻¹, ?_, ?_, ?_⟩
        · rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal ((one_le_inv₀ hα_pos).2
            (by dsimp [α]; linarith [div_nonneg zero_le_one hp_pos.le]))
        · have hp_inv : p⁻¹ = ENNReal.ofReal (1 / p.toReal) := by
            rw [ENNReal.ofReal_div_of_pos hp_pos, ENNReal.ofReal_one, one_div,
              ENNReal.ofReal_toReal hp_top]
          rw [ENNReal.ofReal_inv_of_pos hα_pos, inv_inv, hp_inv,
            ← ENNReal.ofReal_add hα_pos.le (div_nonneg zero_le_one hp_pos.le)]; simp [α]
        · rw [ENNReal.toReal_ofReal (inv_nonneg.2 hα_pos.le), one_div, inv_inv]
          simp only [ENNReal.toReal_top, _root_.div_zero, sub_zero, α]; ring
  · have hp_top : p ≠ ∞ := (hpq.trans_lt (lt_top_iff_ne_top.2 hq_top)).ne
    have hq_pos : 0 < q.toReal :=
      ENNReal.toReal_pos (zero_lt_one.trans_le (hp.trans hpq)).ne' hq_top
    have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp_top
    have hinv_le : 1 / q.toReal ≤ 1 / p.toReal :=
      one_div_le_one_div_of_le hp_pos (ENNReal.toReal_mono hq_top hpq)
    have hp_inv_le : 1 / p.toReal ≤ 1 :=
      div_le_one_of_le₀ (by simpa using ENNReal.toReal_mono hp_top hp) hp_pos.le
    let α : ℝ := 1 + 1 / q.toReal - 1 / p.toReal
    have hα_pos : 0 < α := by dsimp [α]; linarith [show 0 < 1 / q.toReal by positivity]
    refine ⟨ENNReal.ofReal α⁻¹, ?_, ?_, ?_⟩
    · rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal ((one_le_inv₀ hα_pos).2 (by dsimp [α]; linarith))
    · have hp_inv : p⁻¹ = ENNReal.ofReal (1 / p.toReal) := by
        rw [ENNReal.ofReal_div_of_pos hp_pos, ENNReal.ofReal_one, one_div,
          ENNReal.ofReal_toReal hp_top]
      have hq_inv : q⁻¹ = ENNReal.ofReal (1 / q.toReal) := by
        rw [ENNReal.ofReal_div_of_pos hq_pos, ENNReal.ofReal_one, one_div,
          ENNReal.ofReal_toReal hq_top]
      rw [ENNReal.ofReal_inv_of_pos hα_pos, inv_inv, hp_inv, hq_inv,
        ← ENNReal.ofReal_add hα_pos.le (by positivity),
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]
      congr 1; dsimp [α]; ring
    · rw [ENNReal.toReal_ofReal (inv_nonneg.2 hα_pos.le), one_div, inv_inv]; dsimp [α]; ring

/-- **1D Banach-valued Nikolskii inequality** on `UnitAddCircle`: for $1 \le p \le q \le \infty$
and any Banach-valued trigonometric polynomial $g(x) = \sum_{k = a - N}^{a + N} e_k(x) c_k$,
$$\|g\|_{L^q(\mathbb{T})} \le 15 (N + 1)^{1/p - 1/q} \|g\|_{L^p(\mathbb{T})}.$$ -/
theorem eLpNorm_unitAddCircle_nikolskii_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q) (a : ℤ) (N : ℕ) (c : ℤ → E) :
    eLpNorm (fun x : UnitAddCircle ↦
      ∑ k ∈ Finset.Icc (a - (N : ℤ)) (a + (N : ℤ)), AddCircle.fourier k x • c k)
      q AddCircle.haarAddCircle ≤
      ENNReal.ofReal (15 * ((N : ℝ) + 1) ^ (1 / p.toReal - 1 / q.toReal)) *
        eLpNorm (fun x : UnitAddCircle ↦
          ∑ k ∈ Finset.Icc (a - (N : ℤ)) (a + (N : ℤ)), AddCircle.fourier k x • c k) p
          AddCircle.haarAddCircle := by
  let g : UnitAddCircle → E := fun x ↦
    ∑ k ∈ Finset.Icc (a - (N : ℤ)) (a + (N : ℤ)), AddCircle.fourier k x • c k
  let W : UnitAddCircle → ℂ := fun t ↦ AddCircle.fourier a t * (unitVPKernel N t : ℂ)
  have hV_cont : Continuous (fun t : UnitAddCircle ↦ (unitVPKernel N t : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_unitVPKernel N)
  have hW_cont : Continuous W := (AddCircle.fourier a).continuous.mul hV_cont
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  have hconv : W ⋆[ContinuousLinearMap.lsmul ℂ ℂ, AddCircle.haarAddCircle] g = g :=
    funext (trigPoly1D_eq_convolution a N c)
  have hW_norm (r : ℝ≥0∞) (hr : 1 ≤ r) :
      eLpNorm W r AddCircle.haarAddCircle ≤
        ENNReal.ofReal (5 * ((N : ℝ) + 1) ^ (1 - 1 / r.toReal)) := by
    have hfun : (fun t ↦ ‖W t‖ₑ) = fun t ↦ ‖(unitVPKernel N t : ℂ)‖ₑ := funext fun t ↦ by
      rw [← ofReal_norm, ← ofReal_norm]
      exact congrArg ENNReal.ofReal (by simp [W, AddCircle.fourier_apply])
    rw [← eLpNorm_eNorm W hW_cont.aestronglyMeasurable, hfun,
      eLpNorm_eNorm _ hV_cont.aestronglyMeasurable]
    exact eLpNorm_unitVPKernel_le hr N
  obtain ⟨r, hr1, hrpq, hrexp⟩ := nikolskii_exists_conv_exp hp hpq
  have hyoung := MeasureTheory.eLpNorm_convolution_le_of_inv_add_inv_eq
    (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] E →L[ℂ] E) (μ := AddCircle.haarAddCircle)
    hr1 hp hrpq hW_cont.aestronglyMeasurable hg_cont.aestronglyMeasurable
  rw [hconv] at hyoung
  have hL : ‖(ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] E →L[ℂ] E)‖ₑ ≤ 1 :=
    ContinuousLinearMap.opENorm_lsmul_le
  have hC : ENNReal.ofReal (5 * ((N : ℝ) + 1) ^ (1 - 1 / r.toReal)) ≤
      ENNReal.ofReal (15 * ((N : ℝ) + 1) ^ (1 / p.toReal - 1 / q.toReal)) := by
    rw [hrexp]; refine ENNReal.ofReal_le_ofReal ?_; gcongr; norm_num
  calc eLpNorm g q AddCircle.haarAddCircle
      ≤ ‖(ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] E →L[ℂ] E)‖ₑ *
          eLpNorm W r AddCircle.haarAddCircle * eLpNorm g p AddCircle.haarAddCircle := hyoung
    _ ≤ 1 * ENNReal.ofReal (5 * ((N : ℝ) + 1) ^ (1 - 1 / r.toReal)) *
          eLpNorm g p AddCircle.haarAddCircle := by gcongr; exact hW_norm r hr1
    _ ≤ ENNReal.ofReal (15 * ((N : ℝ) + 1) ^ (1 / p.toReal - 1 / q.toReal)) *
          eLpNorm g p AddCircle.haarAddCircle := by rw [one_mul]; gcongr

end Nikolskii1D

/-! ### 3. Recursive Anisotropic Mixed-Norm, Multivariate Nikolskii, and Hölder -/

section MixedNorm

/-- **Recursive anisotropic mixed-$L^u$ seminorm** on `UnitAddTorus (Fin d)`. -/
def mixedELpNorm {E : Type*} [NormedAddCommGroup E] :
    ∀ {d : ℕ}, (Fin d → ℝ≥0∞) → (UnitAddTorus (Fin d) → E) → ℝ≥0∞
  | 0, _, f => ‖f 0‖ₑ
  | _ + 1, u, f =>
      eLpNorm (fun x : UnitAddCircle ↦
        mixedELpNorm (Fin.tail u) (fun y ↦ f (Fin.cons x y))) (u 0) AddCircle.haarAddCircle

/-- Base case (`d = 0`) of `mixedELpNorm`. -/
@[simp] theorem mixedELpNorm_zero {E : Type*} [NormedAddCommGroup E]
    (u : Fin 0 → ℝ≥0∞) (f : UnitAddTorus (Fin 0) → E) : mixedELpNorm u f = ‖f 0‖ₑ := by rfl

/-- Recursive step (`d + 1`) of `mixedELpNorm`. -/
@[simp] theorem mixedELpNorm_succ {E : Type*} [NormedAddCommGroup E] {d : ℕ}
    (u : Fin (d + 1) → ℝ≥0∞) (f : UnitAddTorus (Fin (d + 1)) → E) :
    mixedELpNorm u f =
      eLpNorm (fun x : UnitAddCircle ↦
        mixedELpNorm (Fin.tail u) (fun y ↦ f (Fin.cons x y))) (u 0) AddCircle.haarAddCircle := by
  rfl

private lemma continuous_finCons {d : ℕ} :
    Continuous (fun p : UnitAddCircle × UnitAddTorus (Fin d) ↦
      Fin.cons (α := fun _ ↦ UnitAddCircle) p.1 p.2) := by
  rw [continuous_pi_iff]; intro i; induction i using Fin.cases with
  | zero => simpa using continuous_fst
  | succ j => simpa only [Fin.cons_succ, Function.comp_def] using
      (continuous_apply j).comp continuous_snd

private lemma torus_measurePreserving_finCons (d : ℕ) :
    MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ UnitAddCircle) 0).symm
      (AddCircle.haarAddCircle.prod volume) volume := by
  simpa [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle] using
    (measurePreserving_piFinSuccAbove
      (fun _ : Fin (d + 1) ↦ (AddCircle.haarAddCircle : Measure UnitAddCircle)) 0).symm

private lemma measurable_mixedELpNorm_comp {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] :
    ∀ {d : ℕ} (u : Fin d → ℝ≥0∞) {f : α × UnitAddTorus (Fin d) → E},
      Measurable (fun p ↦ ‖f p‖ₑ) →
      Measurable (fun x : α ↦ mixedELpNorm u (fun y ↦ f (x, y)))
  | 0, _, _, hf => by
      simp only [mixedELpNorm_zero]; exact hf.comp (measurable_id.prodMk measurable_const)
  | _ + 1, u, f, hf => by
      simp only [mixedELpNorm_succ]
      have hf' : Measurable (fun q : (α × UnitAddCircle) × UnitAddTorus (Fin _) ↦
          ‖f (q.1.1, Fin.cons q.1.2 q.2)‖ₑ) :=
        hf.comp ((measurable_fst.comp measurable_fst).prodMk (continuous_finCons.measurable.comp
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
      exact (measurable_mixedELpNorm_comp (Fin.tail u) hf').eLpNorm_prod_right

private lemma mixedELpNorm_le_const_of_norm_le {E : Type*} [NormedAddCommGroup E] :
    ∀ {d : ℕ} (u : Fin d → ℝ≥0∞) {f : UnitAddTorus (Fin d) → E} {B : ℝ},
      0 ≤ B → Measurable (fun x ↦ ‖f x‖ₑ) → (∀ x, ‖f x‖ ≤ B) →
      mixedELpNorm u f ≤ ENNReal.ofReal B
  | 0, _, _, _, _, _, hB => by
      rw [mixedELpNorm_zero, ← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hB 0)
  | _ + 1, u, f, B, hB0, hf_m, hB => by
      rw [mixedELpNorm_succ]
      have hm_g : AEStronglyMeasurable (fun x : UnitAddCircle ↦
          mixedELpNorm (Fin.tail u) (fun y ↦ f (Fin.cons x y))) AddCircle.haarAddCircle :=
        (measurable_mixedELpNorm_comp (Fin.tail u)
          (hf_m.comp continuous_finCons.measurable)).aestronglyMeasurable
      rcases eq_or_ne (u 0) 0 with hu0 | hu0
      · rw [hu0, eLpNorm_exponent_zero hm_g]; exact bot_le
      · have hpt (x : UnitAddCircle) :
            mixedELpNorm (Fin.tail u) (fun y ↦ f (Fin.cons x y)) ≤ ENNReal.ofReal B :=
          mixedELpNorm_le_const_of_norm_le (Fin.tail u) hB0
            (hf_m.comp (continuous_finCons.measurable.comp (measurable_const.prodMk measurable_id)))
            fun y ↦ hB (Fin.cons x y)
        calc eLpNorm (fun x : UnitAddCircle ↦
                mixedELpNorm (Fin.tail u) (fun y ↦ f (Fin.cons x y))) (u 0) AddCircle.haarAddCircle
            ≤ eLpNorm (fun _ : UnitAddCircle ↦ ENNReal.ofReal B) (u 0) AddCircle.haarAddCircle :=
                eLpNorm_mono_eNorm hm_g fun x ↦ by rw [eNorm_eq_self, eNorm_eq_self]; exact hpt x
          _ = ENNReal.ofReal B := by
                rw [eLpNorm_const (ENNReal.ofReal B) hu0
                  (IsProbabilityMeasure.ne_zero AddCircle.haarAddCircle)]; simp

/-- For constant exponent `p ∉ {0, ∞}`, `mixedELpNorm (fun _ ↦ p) f` equals `eLpNorm f p volume`. -/
theorem mixedELpNorm_const_eq_eLpNorm {d : ℕ} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ∞)
    {f : UnitAddTorus (Fin d) → ℂ} (hf : AEStronglyMeasurable f volume) :
    mixedELpNorm (fun _ : Fin d ↦ p) f = eLpNorm f p volume := by
  induction d with
  | zero =>
      rw [mixedELpNorm_zero, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hf,
        show (fun y : UnitAddTorus (Fin 0) ↦ ‖f y‖ₑ ^ p.toReal) =
          fun _ ↦ ‖f 0‖ₑ ^ p.toReal from funext fun y ↦ by rw [Subsingleton.elim y 0],
        lintegral_const, TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle,
        Measure.pi_univ, Fintype.prod_empty, mul_one, one_div]
      exact (ENNReal.rpow_rpow_inv (ENNReal.toReal_pos hp0 hp_top).ne' _).symm
  | succ d ih =>
      rw [mixedELpNorm_succ]
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ UnitAddCircle) 0
      have hmp := torus_measurePreserving_finCons d
      have heq_f : f ∘ e.symm = fun q : UnitAddCircle × UnitAddTorus (Fin d) ↦
          f (Fin.cons q.1 q.2) :=
        funext fun ⟨q₁, q₂⟩ ↦ congrArg f
          (MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons
            (α := fun _ : Fin (d + 1) ↦ UnitAddCircle) q₁ q₂)
      have hmeas_q : AEStronglyMeasurable
          (fun q : UnitAddCircle × UnitAddTorus (Fin d) ↦ f (Fin.cons q.1 q.2))
          (AddCircle.haarAddCircle.prod volume) := by
        rw [← heq_f]; exact hf.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving
      have hae : (fun x : UnitAddCircle ↦
          mixedELpNorm (Fin.tail fun _ : Fin (d + 1) ↦ p) (fun y ↦ f (Fin.cons x y))) =ᵐ[
          AddCircle.haarAddCircle] fun x ↦ eLpNorm (fun y ↦ f (Fin.cons x y)) p volume := by
        filter_upwards [hmeas_q.prodMk_left] with x hx; exact ih hx
      rw [eLpNorm_congr_ae hae, ← TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm hmeas_q, ← heq_f,
        eLpNorm_comp_measurePreserving hf hmp]

/-- **$d$-dimensional anisotropic mixed-norm Nikolskii inequality** for trigonometric polynomials
on `UnitAddTorus (Fin d)`. -/
theorem mixedELpNorm_trigPoly_nikolskii_le {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    {u : Fin d → ℝ≥0∞} (hpu : ∀ i, p ≤ u i) (a : Fin d → ℤ) (N : Fin d → ℕ)
    (s : Finset (Fin d → ℤ))
    (hs : ∀ k ∈ s, ∀ i, k i ∈ Finset.Icc (a i - (N i : ℤ)) (a i + (N i : ℤ)))
    (c : (Fin d → ℤ) → ℂ) :
    mixedELpNorm u (torusTrigPoly s c) ≤
      (∏ i : Fin d, ENNReal.ofReal (15 * ((N i : ℝ) + 1) ^ (1 / p.toReal - 1 / (u i).toReal))) *
        eLpNorm (torusTrigPoly s c) p volume := by
  classical
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  induction d with
  | zero =>
      have hconst := mixedELpNorm_const_eq_eLpNorm (d := 0) hp0 hp_top
        (continuous_torusTrigPoly s c).aestronglyMeasurable
      rw [Fintype.prod_empty, one_mul, ← hconst]; simp
  | succ d ih =>
      rw [mixedELpNorm_succ]
      let s' : Finset (Fin d → ℤ) := s.image Fin.tail
      let c' : UnitAddCircle → (Fin d → ℤ) → ℂ := fun x₀ k' ↦
        ∑ k ∈ s.filter (fun k ↦ Fin.tail k = k'), c k * AddCircle.fourier (k 0) x₀
      have hcons_eq (x₀ : UnitAddCircle) :
          (fun y : UnitAddTorus (Fin d) ↦ torusTrigPoly s c (Fin.cons x₀ y)) =
            torusTrigPoly s' (c' x₀) := by
        ext y; simp only [torusTrigPoly_apply]
        rw [← Finset.sum_fiberwise_of_maps_to (s := s) (t := s') (g := Fin.tail)
          (f := fun k ↦ c k * mFourier k (Fin.cons x₀ y)) (fun k hk ↦ Finset.mem_image_of_mem _ hk)]
        refine Finset.sum_congr rfl fun k' _ ↦ ?_; dsimp only [c']; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hmf : mFourier k (Fin.cons x₀ y) =
            AddCircle.fourier (k 0) x₀ * mFourier (Fin.tail k) y := by
          simp only [mFourier, ContinuousMap.coe_mk, Fin.prod_univ_succ]; rfl
        rw [hmf, ← (Finset.mem_filter.mp hk).2]; ring
      have hs' : ∀ k' ∈ s', ∀ j : Fin d,
          k' j ∈ Finset.Icc (Fin.tail a j - (Fin.tail N j : ℤ))
            (Fin.tail a j + (Fin.tail N j : ℤ)) := fun k' hk' j ↦ by
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hk'; exact hs k hk j.succ
      let P_tail : ℝ≥0∞ := ∏ j : Fin d,
        ENNReal.ofReal (15 * ((N j.succ : ℝ) + 1) ^ (1 / p.toReal - 1 / (u j.succ).toReal))
      have hih (x₀ : UnitAddCircle) :
          mixedELpNorm (Fin.tail u) (fun y ↦ torusTrigPoly s c (Fin.cons x₀ y)) ≤
            P_tail * eLpNorm (fun y ↦ torusTrigPoly s c (Fin.cons x₀ y)) p volume := by
        rw [hcons_eq x₀]; exact ih (fun j ↦ hpu j.succ) (Fin.tail a) (Fin.tail N) s' hs' (c' x₀)
      have hstep1 :
          eLpNorm (fun x₀ : UnitAddCircle ↦
              mixedELpNorm (Fin.tail u) (fun y ↦ torusTrigPoly s c (Fin.cons x₀ y)))
            (u 0) AddCircle.haarAddCircle ≤
          P_tail * eLpNorm (fun x₀ : UnitAddCircle ↦
              eLpNorm (fun y ↦ torusTrigPoly s c (Fin.cons x₀ y)) p volume)
            (u 0) AddCircle.haarAddCircle :=
        eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' (u 0)
          (measurable_mixedELpNorm_comp (Fin.tail u)
            ((continuous_torusTrigPoly s c).comp
              continuous_finCons).eNorm.measurable).aestronglyMeasurable
          (Eventually.of_forall fun x₀ ↦ by simpa only [eNorm_eq_self] using hih x₀)
      let _inst_hp : Fact (1 ≤ p) := ⟨hp⟩
      let E := Lp ℂ p (volume : Measure (UnitAddTorus (Fin d)))
      let ψ : ℤ → C(UnitAddTorus (Fin d), ℂ) := fun k₀ ↦
        ⟨fun y ↦ ∑ k ∈ s.filter (fun k ↦ k 0 = k₀), c k * mFourier (Fin.tail k) y, by fun_prop⟩
      let coeff : ℤ → E := fun k₀ ↦ ContinuousMap.toLp p volume ℂ (ψ k₀)
      let g : UnitAddCircle → E := fun x₀ ↦
        ∑ k₀ ∈ Finset.Icc (a 0 - (N 0 : ℤ)) (a 0 + (N 0 : ℤ)), AddCircle.fourier k₀ x₀ • coeff k₀
      have hslice_cont (x₀ : UnitAddCircle) :
          Continuous (fun y : UnitAddTorus (Fin d) ↦ torusTrigPoly s c (Fin.cons x₀ y)) :=
        (continuous_torusTrigPoly s c).comp
          (continuous_finCons.comp (continuous_const.prodMk continuous_id))
      have hg_eq (x₀ : UnitAddCircle) :
          g x₀ = ContinuousMap.toLp p volume ℂ
            ⟨fun y ↦ torusTrigPoly s c (Fin.cons x₀ y), hslice_cont x₀⟩ := by
        dsimp only [g, coeff]
        simp_rw [← map_smul (ContinuousMap.toLp p (volume : Measure (UnitAddTorus (Fin d))) ℂ)]
        rw [← map_sum (ContinuousMap.toLp p (volume : Measure (UnitAddTorus (Fin d))) ℂ)]
        congr 1; ext y
        simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, ContinuousMap.coe_mk, ψ, torusTrigPoly_apply]
        rw [← Finset.sum_fiberwise_of_maps_to (s := s)
          (t := Finset.Icc (a 0 - (N 0 : ℤ)) (a 0 + (N 0 : ℤ))) (g := fun k ↦ k 0)
          (f := fun k ↦ c k * mFourier k (Fin.cons x₀ y)) (fun k hk ↦ hs k hk 0)]
        refine Finset.sum_congr rfl fun k₀ _ ↦ ?_; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hmf : mFourier k (Fin.cons x₀ y) =
            AddCircle.fourier (k 0) x₀ * mFourier (Fin.tail k) y := by
          simp only [mFourier, ContinuousMap.coe_mk, Fin.prod_univ_succ]; rfl
        rw [hmf, (Finset.mem_filter.mp hk).2]; ring
      have hg_norm (x₀ : UnitAddCircle) :
          ‖g x₀‖ₑ = eLpNorm (fun y ↦ torusTrigPoly s c (Fin.cons x₀ y)) p volume := by
        let F : C(UnitAddTorus (Fin d), ℂ) :=
          ⟨fun y ↦ torusTrigPoly s c (Fin.cons x₀ y), hslice_cont x₀⟩
        rw [hg_eq x₀, ← ofReal_norm, Lp.norm_def,
          eLpNorm_congr_ae (ContinuousMap.coeFn_toLp volume F)]
        exact ENNReal.ofReal_toReal (F.memLp volume ℂ).eLpNorm_ne_top
      have h1d := eLpNorm_unitAddCircle_nikolskii_le (E := E) hp (hpu 0) (a 0) (N 0) coeff
      have hg_cont : Continuous g := by dsimp [g]; fun_prop
      have hg_u0 : eLpNorm (fun x₀ : UnitAddCircle ↦
            eLpNorm (fun y ↦ torusTrigPoly s c (Fin.cons x₀ y)) p volume)
            (u 0) AddCircle.haarAddCircle = eLpNorm g (u 0) AddCircle.haarAddCircle := by
        rw [← eLpNorm_eNorm g hg_cont.aestronglyMeasurable]
        exact congrArg (eLpNorm · (u 0) AddCircle.haarAddCircle) (funext fun x₀ ↦ (hg_norm x₀).symm)
      have hg_p : eLpNorm g p AddCircle.haarAddCircle = eLpNorm (torusTrigPoly s c) p volume := by
        have hleft : eLpNorm g p AddCircle.haarAddCircle =
            eLpNorm (fun x₀ ↦ eLpNorm (fun y ↦ torusTrigPoly s c (Fin.cons x₀ y)) p volume) p
              AddCircle.haarAddCircle := by
          rw [← eLpNorm_eNorm g hg_cont.aestronglyMeasurable]
          exact congrArg (eLpNorm · p AddCircle.haarAddCircle) (funext hg_norm)
        rw [hleft]
        let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ UnitAddCircle) 0
        have hmp := torus_measurePreserving_finCons d
        have heq_f : torusTrigPoly s c ∘ e.symm =
            fun q : UnitAddCircle × UnitAddTorus (Fin d) ↦ torusTrigPoly s c (Fin.cons q.1 q.2) :=
          funext fun ⟨q₁, q₂⟩ ↦ congrArg (torusTrigPoly s c)
            (MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons
              (α := fun _ : Fin (d + 1) ↦ UnitAddCircle) q₁ q₂)
        have hmeas_q : AEStronglyMeasurable
            (fun q : UnitAddCircle × UnitAddTorus (Fin d) ↦ torusTrigPoly s c (Fin.cons q.1 q.2))
            (AddCircle.haarAddCircle.prod volume) := by
          rw [← heq_f]
          exact (continuous_torusTrigPoly s c).aestronglyMeasurable.comp_quasiMeasurePreserving
            hmp.quasiMeasurePreserving
        rw [← TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm hmeas_q, ← heq_f,
          eLpNorm_comp_measurePreserving (continuous_torusTrigPoly s c).aestronglyMeasurable hmp]
      calc eLpNorm (fun x₀ : UnitAddCircle ↦
              mixedELpNorm (Fin.tail u) (fun y ↦ torusTrigPoly s c (Fin.cons x₀ y)))
            (u 0) AddCircle.haarAddCircle
          ≤ P_tail * eLpNorm g (u 0) AddCircle.haarAddCircle := by
            refine hstep1.trans_eq ?_; rw [hg_u0]
        _ ≤ P_tail * (ENNReal.ofReal (15 * ((N 0 : ℝ) + 1) ^ (1 / p.toReal - 1 / (u 0).toReal)) *
              eLpNorm g p AddCircle.haarAddCircle) := by gcongr
        _ = (ENNReal.ofReal (15 * ((N 0 : ℝ) + 1) ^ (1 / p.toReal - 1 / (u 0).toReal)) * P_tail) *
              eLpNorm (torusTrigPoly s c) p volume := by rw [hg_p]; ring
        _ = (∏ i : Fin (d + 1),
              ENNReal.ofReal (15 * ((N i : ℝ) + 1) ^ (1 / p.toReal - 1 / (u i).toReal))) *
              eLpNorm (torusTrigPoly s c) p volume := by rw [Fin.prod_univ_succ]

/-- **Multivariate anisotropic mixed-norm Hölder inequality** on `UnitAddTorus (Fin d)`. -/
theorem integral_prod_rpow_le_mixedELpNorm {d M : ℕ} {s : Fin M → ℝ}
    (hs : ∀ m, 0 < s m) {u : Fin M → Fin d → ℝ≥0∞} (hu_pos : ∀ m i, 0 < u m i)
    (hu_top : ∀ m i, u m i ≠ ∞)
    (hholder : ∀ i : Fin d, ∑ m : Fin M, s m / (u m i).toReal = 1)
    (f : Fin M → UnitAddTorus (Fin d) → ℂ) (hf : ∀ m, Continuous (f m)) :
    ∫ x : UnitAddTorus (Fin d), ∏ m : Fin M, ‖f m x‖ ^ s m ≤
      ∏ m : Fin M, (mixedELpNorm (u m) (f m)).toReal ^ s m := by
  induction d with
  | zero =>
      rw [show (fun x : UnitAddTorus (Fin 0) ↦ ∏ m : Fin M, ‖f m x‖ ^ s m) =
          fun _ ↦ ∏ m : Fin M, ‖f m 0‖ ^ s m from funext fun x ↦ by rw [Subsingleton.elim x 0],
        MeasureTheory.integral_const, Measure.real_def,
        TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle, Measure.pi_univ, Fintype.prod_empty,
        ENNReal.toReal_one, one_smul]
      exact le_of_eq (Finset.prod_congr rfl fun m _ ↦ by
        rw [mixedELpNorm_zero, ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)])
  | succ d ih =>
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ UnitAddCircle) 0
      have hmp := torus_measurePreserving_finCons d
      have hF_cont : Continuous (fun x : UnitAddTorus (Fin (d + 1)) ↦
          ∏ m : Fin M, ‖f m x‖ ^ s m) :=
        continuous_prod Finset.univ _ fun m _ ↦ (hf m).norm.rpow_const fun _ ↦ Or.inr (hs m).le
      have hsplit : (∫ x : UnitAddTorus (Fin (d + 1)), ∏ m : Fin M, ‖f m x‖ ^ s m) =
          ∫ x₀ : UnitAddCircle, (∫ y : UnitAddTorus (Fin d),
            ∏ m : Fin M, ‖f m (Fin.cons x₀ y)‖ ^ s m) ∂AddCircle.haarAddCircle := by
        have h1 : (∫ x : UnitAddTorus (Fin (d + 1)), ∏ m : Fin M, ‖f m x‖ ^ s m) =
            ∫ q : UnitAddCircle × UnitAddTorus (Fin d),
              ∏ m : Fin M, ‖f m (Fin.cons q.1 q.2)‖ ^ s m ∂(AddCircle.haarAddCircle.prod volume)
                := by
          rw [← hmp.integral_comp']
          exact integral_congr_ae (Eventually.of_forall fun ⟨q₁, q₂⟩ ↦ congrArg
            (fun z ↦ ∏ m : Fin M, ‖f m z‖ ^ s m)
            (MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons
              (α := fun _ : Fin (d + 1) ↦ UnitAddCircle) q₁ q₂))
        rw [h1, integral_prod (fun q : UnitAddCircle × UnitAddTorus (Fin d) ↦
          ∏ m : Fin M, ‖f m (Fin.cons q.1 q.2)‖ ^ s m)
          (cont_int (μ := AddCircle.haarAddCircle.prod volume) (hF_cont.comp continuous_finCons))]
      let g : Fin M → UnitAddCircle → ℝ := fun m x₀ ↦
        (mixedELpNorm (Fin.tail (u m)) (fun y ↦ f m (Fin.cons x₀ y))).toReal
      have hg_nn (m : Fin M) (x₀ : UnitAddCircle) : 0 ≤ g m x₀ := ENNReal.toReal_nonneg
      have hg_bd (m : Fin M) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x₀,
          mixedELpNorm (Fin.tail (u m)) (fun y ↦ f m (Fin.cons x₀ y)) ≤ ENNReal.ofReal B := by
        obtain ⟨B, hB⟩ := IsCompact.bddAbove (isCompact_univ.image (hf m).norm)
        refine ⟨max B 0, le_max_right _ _, fun x₀ ↦ mixedELpNorm_le_const_of_norm_le
          (Fin.tail (u m)) (le_max_right _ _) ((hf m).comp (continuous_finCons.comp
            (continuous_const.prodMk continuous_id))).eNorm.measurable
          fun y ↦ (hB ⟨Fin.cons x₀ y, Set.mem_univ _, rfl⟩).trans (le_max_left _ _)⟩
      have hg_fin (m : Fin M) (x₀ : UnitAddCircle) :
          mixedELpNorm (Fin.tail (u m)) (fun y ↦ f m (Fin.cons x₀ y)) ≠ ∞ := by
        obtain ⟨B, _, hB⟩ := hg_bd m; exact (lt_of_le_of_lt (hB x₀) ENNReal.ofReal_lt_top).ne
      have hg_meas (m : Fin M) : Measurable (g m) :=
        (measurable_mixedELpNorm_comp (Fin.tail (u m))
          ((hf m).comp continuous_finCons).eNorm.measurable).ennreal_toReal
      have hg_int_step :
          ∫ x₀ : UnitAddCircle, (∫ y : UnitAddTorus (Fin d),
            ∏ m : Fin M, ‖f m (Fin.cons x₀ y)‖ ^ s m) ∂AddCircle.haarAddCircle ≤
          ∫ x₀ : UnitAddCircle, ∏ m : Fin M, (g m x₀) ^ s m ∂AddCircle.haarAddCircle := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun x₀ ↦ integral_nonneg fun y ↦
          Finset.prod_nonneg fun m _ ↦ Real.rpow_nonneg (norm_nonneg _) _) ?_
          (Eventually.of_forall fun x₀ ↦ ih (fun m j ↦ hu_pos m j.succ)
            (fun m j ↦ hu_top m j.succ) (fun j ↦ hholder j.succ) (fun m y ↦ f m (Fin.cons x₀ y))
            (fun m ↦ (hf m).comp (continuous_finCons.comp (continuous_const.prodMk continuous_id))))
        refine (integrable_const (∏ m : Fin M, (Classical.choose (hg_bd m)) ^ s m)).mono'
          (Finset.measurable_prod _ fun m _ ↦
            (hg_meas m).pow_const (s m)).aestronglyMeasurable (Eventually.of_forall fun x₀ ↦ ?_)
        rw [Real.norm_of_nonneg (Finset.prod_nonneg fun m _ ↦ Real.rpow_nonneg (hg_nn m x₀) _)]
        refine Finset.prod_le_prod₀ (fun m _ ↦ Real.rpow_nonneg (hg_nn m x₀) _) fun m _ ↦ ?_
        have hBm := Classical.choose_spec (hg_bd m)
        exact Real.rpow_le_rpow (hg_nn m x₀) ((ENNReal.toReal_mono ENNReal.ofReal_ne_top
          (hBm.2 x₀)).trans_eq (ENNReal.toReal_ofReal hBm.1)) (hs m).le
      have heLp_eq (m : Fin M) :
          eLpNorm (g m) (u m 0) AddCircle.haarAddCircle = mixedELpNorm (u m) (f m) := by
        rw [mixedELpNorm_succ, ← eLpNorm_eNorm (g m) (hg_meas m).aestronglyMeasurable]
        congr 1; ext x₀
        rw [← ofReal_norm, Real.norm_of_nonneg (hg_nn m x₀), ENNReal.ofReal_toReal (hg_fin m x₀)]
      let r : Fin M → ℝ := fun m ↦ (u m 0).toReal
      have hr_pos (m : Fin M) : 0 < r m := ENNReal.toReal_pos (hu_pos m 0).ne' (hu_top m 0)
      let A : Fin M → ℝ := fun m ↦ (mixedELpNorm (u m) (f m)).toReal
      have hA_nn (m : Fin M) : 0 ≤ A m := ENNReal.toReal_nonneg
      have hrpow_int (m : Fin M) :
          Integrable (fun x₀ : UnitAddCircle ↦ (g m x₀) ^ r m) AddCircle.haarAddCircle := by
        obtain ⟨B, hB0, hB⟩ := hg_bd m
        refine (integrable_const (B ^ r m)).mono'
          ((hg_meas m).pow_const (r m)).aestronglyMeasurable (Eventually.of_forall fun x₀ ↦ ?_)
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hg_nn m x₀) _)]
        exact Real.rpow_le_rpow (hg_nn m x₀)
          ((ENNReal.toReal_mono ENNReal.ofReal_ne_top (hB x₀)).trans_eq (ENNReal.toReal_ofReal hB0))
          (hr_pos m).le
      have hA_pow (m : Fin M) :
          ∫ x₀ : UnitAddCircle, (g m x₀) ^ r m ∂AddCircle.haarAddCircle = A m ^ r m := by
        have hrew := eLpNorm_toReal_rpow_eq_integral (hg_meas m).aestronglyMeasurable (hr_pos m)
          (by simpa [Real.norm_of_nonneg (hg_nn m _)] using hrpow_int m)
        rw [ENNReal.ofReal_toReal (hu_top m 0), heLp_eq m] at hrew
        simpa [A, Real.norm_of_nonneg (hg_nn m _)] using hrew.symm
      rw [hsplit]; refine hg_int_step.trans ?_
      by_cases hzero : ∃ m₀ : Fin M, A m₀ = 0
      · obtain ⟨m₀, hm₀⟩ := hzero
        have hint0 : ∫ x₀ : UnitAddCircle, (g m₀ x₀) ^ r m₀ ∂AddCircle.haarAddCircle = 0 := by
          rw [hA_pow m₀, hm₀, Real.zero_rpow (hr_pos m₀).ne']
        have hae0 := (integral_eq_zero_iff_of_nonneg_ae
          (Eventually.of_forall fun x₀ ↦ Real.rpow_nonneg (hg_nn m₀ x₀) _) (hrpow_int m₀)).1 hint0
        have hae_prod : (fun x₀ : UnitAddCircle ↦ ∏ m : Fin M, (g m x₀) ^ s m) =ᵐ[
            AddCircle.haarAddCircle] 0 := by
          filter_upwards [hae0] with x₀ hx₀
          have hgm0 : g m₀ x₀ = 0 := by
            by_contra hne
            exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (hg_nn m₀ x₀) (Ne.symm hne))
              (r m₀)).ne' hx₀
          rw [Pi.zero_apply]
          exact Finset.prod_eq_zero (Finset.mem_univ m₀) (by rw [hgm0, Real.zero_rpow (hs m₀).ne'])
        simp only [integral_congr_ae hae_prod, Pi.zero_apply, integral_zero]
        exact le_of_eq (Finset.prod_eq_zero (Finset.mem_univ m₀)
          (by dsimp [A] at hm₀; rw [hm₀, Real.zero_rpow (hs m₀).ne'])).symm
      · push Not at hzero
        have hA_pos (m : Fin M) : 0 < A m := lt_of_le_of_ne (hA_nn m) (Ne.symm (hzero m))
        have hprod_pos : 0 < ∏ m : Fin M, A m ^ s m :=
          Finset.prod_pos fun m _ ↦ Real.rpow_pos_of_pos (hA_pos m) (s m)
        have hpt (x₀ : UnitAddCircle) :
            ∏ m : Fin M, (g m x₀) ^ s m ≤
              (∏ m : Fin M, A m ^ s m) * ∑ m : Fin M, (s m / r m) * (g m x₀ / A m) ^ r m := by
          have hgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
            (fun m ↦ s m / r m) (fun m ↦ (g m x₀ / A m) ^ r m)
            (fun m _ ↦ div_nonneg (hs m).le (hr_pos m).le) (hholder 0)
            (fun m _ ↦ Real.rpow_nonneg (div_nonneg (hg_nn m x₀) (hA_nn m)) _)
          have hrew_prod : (∏ m : Fin M, ((g m x₀ / A m) ^ r m) ^ (s m / r m)) =
              (∏ m : Fin M, (g m x₀) ^ s m) / ∏ m : Fin M, A m ^ s m := by
            rw [← Finset.prod_div_distrib]
            exact Finset.prod_congr rfl fun m _ ↦ by
              rw [← Real.rpow_mul (div_nonneg (hg_nn m x₀) (hA_nn m)),
                mul_div_cancel₀ _ (hr_pos m).ne', Real.div_rpow (hg_nn m x₀) (hA_nn m)]
          rw [hrew_prod] at hgm; exact (div_le_iff₀ hprod_pos).mp hgm |>.trans_eq (mul_comm _ _)
        have hdiv_rpow (m : Fin M) :
            (fun x₀ : UnitAddCircle ↦ (s m / r m) * (g m x₀ / A m) ^ r m) =
              fun x₀ ↦ ((s m / r m) / A m ^ r m) * (g m x₀) ^ r m := funext fun x₀ ↦ by
          rw [Real.div_rpow (hg_nn m x₀) (hA_nn m)]; ring
        have hrhs_int (m : Fin M) :
            Integrable (fun x₀ : UnitAddCircle ↦ (s m / r m) * (g m x₀ / A m) ^ r m)
              AddCircle.haarAddCircle := by rw [hdiv_rpow m]; exact (hrpow_int m).const_mul _
        have hLHS_int :
            Integrable (fun x₀ : UnitAddCircle ↦ ∏ m : Fin M, (g m x₀) ^ s m)
              AddCircle.haarAddCircle := by
          refine (integrable_finsetSum Finset.univ fun m _ ↦ hrhs_int m).const_mul
            (∏ m : Fin M, A m ^ s m) |>.mono'
            (Finset.measurable_prod _ fun m _ ↦ (hg_meas m).pow_const (s m)).aestronglyMeasurable
            (Eventually.of_forall fun x₀ ↦ ?_)
          rw [Real.norm_of_nonneg (Finset.prod_nonneg fun m _ ↦ Real.rpow_nonneg (hg_nn m x₀) _)]
          exact (hpt x₀).trans_eq (by simp [Finset.mul_sum])
        calc ∫ x₀ : UnitAddCircle, ∏ m : Fin M, (g m x₀) ^ s m ∂AddCircle.haarAddCircle
            ≤ ∫ x₀ : UnitAddCircle, (∏ m : Fin M, A m ^ s m) *
                ∑ m : Fin M, (s m / r m) * (g m x₀ / A m) ^ r m ∂AddCircle.haarAddCircle :=
              integral_mono hLHS_int
                ((integrable_finsetSum Finset.univ fun m _ ↦ hrhs_int m).const_mul _) hpt
          _ = (∏ m : Fin M, A m ^ s m) * ∑ m : Fin M, ∫ x₀ : UnitAddCircle,
                (s m / r m) * (g m x₀ / A m) ^ r m ∂AddCircle.haarAddCircle := by
              rw [integral_const_mul]; congr 1
              exact integral_finsetSum Finset.univ fun m _ ↦ hrhs_int m
          _ = (∏ m : Fin M, A m ^ s m) * ∑ m : Fin M, (s m / r m) * 1 := by
              congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
              rw [hdiv_rpow m, integral_const_mul, hA_pow m,
                div_mul_cancel₀ _ (Real.rpow_pos_of_pos (hA_pos m) _).ne', mul_one]
          _ = ∏ m : Fin M, A m ^ s m := by rw [← Finset.sum_mul, hholder 0, one_mul, mul_one]

end MixedNorm

end UnitAddTorus
