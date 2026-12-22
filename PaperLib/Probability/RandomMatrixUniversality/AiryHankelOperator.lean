module

public import PaperLib.Analysis.IntegralEquation.HilbertSchmidt
public import PaperLib.Probability.RandomMatrixUniversality.AiryTransformIsometry
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Columns
import TauCeti.Analysis.InnerProductSpace.Schmidt
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.Lp.Product

/-!
# Airy Hankel and Shifted Airy Integral Operators on $L^2((0, \infty))$

This module develops the Hilbert-space operator theory for the Hankel Airy operator
$(B_s f)(x) = \int_0^\infty \mathrm{Ai}(x + y + s)\,f(y)\,dy$ and the shifted Airy operator
$(\widetilde{K}_s f)(x) = \int_0^\infty K_{\mathrm{Ai}}(x + s, y + s)\,f(y)\,dy$ on the fixed real
Hilbert space $H_+ = L^2((0, \infty); \mathbb{R})$:

1. Compactness of every real Hilbert--Schmidt integral operator and norm attainment for compact
   operators on a Hilbert space.
2. Factorization $\widetilde{K}_s = B_s^2$, self-adjointness, compactness, and strict contraction
   $0 < \|B_s\| < 1$ via the $L^2$ Airy transform isometry and entire-function uniqueness.
3. Strict antitonicity, exponential right-tail bound, and boundary limits $\nu(+\infty) = 0$,
   $\nu(-\infty) = 1$ for $\nu(s) = \|\widetilde{K}_s\| = \|B_s\|^2$.
-/

public section
noncomputable section

open MeasureTheory Filter Topology Real Complex InnerProductSpace
open scoped ENNReal NNReal InnerProductSpace

namespace ProbabilityTheory

/-! ### General compactness and norm attainment for Hilbert--Schmidt operators -/

/-- Every real Hilbert--Schmidt integral operator on an `SFinite` measure space is compact. -/
theorem isCompactOperator_hilbertSchmidtIntegralCLM {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [SFinite μ] (K : Lp ℝ 2 (μ.prod μ)) :
    IsCompactOperator (hilbertSchmidtIntegralCLM K) := by
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis ℝ (Lp ℝ 2 μ)
  have hsum : Summable fun i : ι ↦ ‖hilbertSchmidtIntegralCLM K (b i)‖ ^ 2 := by
    refine summable_of_sum_le (fun _ ↦ sq_nonneg _) (c := ‖K‖ ^ 2) fun S ↦ ?_
    have hnorm_sq (i : ι) :
        ‖hilbertSchmidtIntegralCLM K (b i)‖ ^ 2 =
          ∫ x, (∫ y, K (x, y) * b i y ∂μ) ^ 2 ∂μ := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_hilbertSchmidtIntegralCLM K (b i)] with x hx
      rw [hx, RCLike.inner_apply, conj_trivial, sq]
    have hint_i (i : ι) : Integrable (fun x ↦ (∫ y, K (x, y) * b i y ∂μ) ^ 2) μ := by
      have hm := memLp_integral_kernel_mul K (b i)
      exact (hm.integrable_mul hm).congr (.of_forall fun _ ↦ by simp [sq])
    have hK_sq_int : Integrable (fun p : α × α ↦ K p ^ 2) (μ.prod μ) :=
      ((Lp.memLp K).integrable_mul (Lp.memLp K)).congr (.of_forall fun _ ↦ by simp [sq])
    have hK_norm_sq : ‖K‖ ^ 2 = ∫ x, (∫ y, K (x, y) ^ 2 ∂μ) ∂μ := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_prod _ hK_sq_int]
      refine integral_congr_ae (.of_forall fun p ↦ ?_)
      dsimp only
      rw [RCLike.inner_apply, conj_trivial, sq]
    rw [Finset.sum_congr rfl fun i _ ↦ hnorm_sq i, ← integral_finsetSum S fun i _ ↦ hint_i i,
      hK_norm_sq]
    refine integral_mono_ae (integrable_finsetSum S fun i _ ↦ hint_i i)
      hK_sq_int.integral_prod_left ?_
    filter_upwards [MemLp.ae_memLp_prod_right (Lp.memLp K)] with x hx
    let kx : Lp ℝ 2 μ := hx.toLp (fun y ↦ K (x, y))
    have hinner (i : ι) : ∫ y, K (x, y) * b i y ∂μ = ⟪b i, kx⟫_ℝ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hx.coeFn_toLp] with y hy
      rw [hy, RCLike.inner_apply, conj_trivial]
    have hkx_norm : ‖kx‖ ^ 2 = ∫ y, K (x, y) ^ 2 ∂μ := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hx.coeFn_toLp] with y hy
      rw [hy, RCLike.inner_apply, conj_trivial, sq]
    calc ∑ i ∈ S, (∫ y, K (x, y) * b i y ∂μ) ^ 2
        = ∑ i ∈ S, ‖⟪b i, kx⟫_ℝ‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hinner i, Real.norm_eq_abs, sq_abs]
      _ ≤ ‖kx‖ ^ 2 := b.orthonormal.sum_inner_products_le kx
      _ = ∫ y, K (x, y) ^ 2 ∂μ := hkx_norm
  exact ContinuousLinearMap.isCompactOperator_of_hilbertSchmidtEnergy_ne_top
    ((ContinuousLinearMap.hilbertSchmidtEnergy_ne_top_iff_summable _ b).2 hsum)

/-- Every compact operator from a nontrivial real Hilbert space attains its operator norm on a unit
vector. -/
theorem exists_norm_eq_one_apply_eq_opNorm {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [Nontrivial E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {T : E →L[ℝ] F} (hT : IsCompactOperator T) :
    ∃ v : E, ‖v‖ = 1 ∧ ‖T v‖ = ‖T‖ := by
  by_cases hzero : T = 0
  · obtain ⟨x, hx⟩ := exists_ne (0 : E)
    refine ⟨‖x‖⁻¹ • x, ?_, by simp [hzero]⟩
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have hpos : 0 < ‖T‖ := norm_pos_iff.mpr hzero
  obtain ⟨s, b, -, hpair⟩ := hT.exists_hilbertBasis_pairwise_inner_eq_zero
  let A : Set s := {i | ‖T‖ / 2 ≤ ‖T (b i)‖}
  have hAfin : A.Finite := b.orthonormal.finite_setOf_le_norm_apply hT (half_pos hpos)
  have hAne : A.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have hle : ∀ i : s, ‖T (b i)‖ ≤ ‖T‖ / 2 := fun i ↦ by
      have hi : i ∉ A := by simp [h]
      exact le_of_not_ge hi
    have hbound : ‖T‖ ≤ ‖T‖ / 2 := ContinuousLinearMap.opNorm_le_bound T (by positivity) fun x ↦
      b.norm_apply_le_of_forall_inner_eq_zero hpair (s := ∅) (fun i _ ↦ hle i) (by simp)
    linarith
  have hFne : hAfin.toFinset.Nonempty := by
    obtain ⟨i, hi⟩ := hAne
    exact ⟨i, hAfin.mem_toFinset.mpr hi⟩
  obtain ⟨i₀, hi₀_mem, hi₀_max⟩ := hAfin.toFinset.exists_max_image (fun i ↦ ‖T (b i)‖) hFne
  have hi₀_ge : ‖T‖ / 2 ≤ ‖T (b i₀)‖ := hAfin.mem_toFinset.mp hi₀_mem
  have hall : ∀ i : s, ‖T (b i)‖ ≤ ‖T (b i₀)‖ := fun i ↦ by
    by_cases hi : i ∈ A
    · exact hi₀_max i (hAfin.mem_toFinset.mpr hi)
    · exact (le_of_not_ge hi).trans hi₀_ge
  have hge : ‖T‖ ≤ ‖T (b i₀)‖ :=
    ContinuousLinearMap.opNorm_le_bound T (norm_nonneg _) fun x ↦
      b.norm_apply_le_of_forall_inner_eq_zero hpair (s := ∅) (fun i _ ↦ hall i) (by simp)
  have hle : ‖T (b i₀)‖ ≤ ‖T‖ := by
    simpa [b.orthonormal.1 i₀] using T.le_opNorm (b i₀)
  exact ⟨b i₀, b.orthonormal.1 i₀, le_antisymm hle hge⟩

/-! ### Fixed Hilbert space $H_+ = L^2((0, \infty); \mathbb{R})$ and exponential `MemLp` helpers -/

/-- Lebesgue measure restricted to `(0, ∞)`. -/
abbrev airyPosMeasure : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))

/-- The fixed real Hilbert space $H_+ = L^2((0, \infty); \mathbb{R})$. -/
abbrev AirySpace : Type := Lp ℝ 2 airyPosMeasure

theorem memLp_exp_neg_Ioi {c : ℝ} (hc : 0 < c) :
    MemLp (fun x : ℝ ↦ Real.exp (-c * x)) 2 airyPosMeasure := by
  have hint : Integrable (fun x : ℝ ↦ Real.exp (-(2 * c) * x)) airyPosMeasure :=
    integrableOn_exp_mul_Ioi (by linarith : -(2 * c) < 0) 0
  refine (memLp_two_iff_integrable_sq (by fun_prop)).2 ?_
  refine hint.congr (.of_forall fun x ↦ ?_)
  dsimp only
  rw [sq, ← Real.exp_add]; congr 1; ring

theorem memLp_of_abs_le_exp_Ioi {f : ℝ → ℝ} (hf : AEStronglyMeasurable f airyPosMeasure)
    {C c : ℝ} (hc : 0 < c) (hb : ∀ x ∈ Set.Ioi (0 : ℝ), |f x| ≤ C * Real.exp (-c * x)) :
    MemLp f 2 airyPosMeasure := by
  refine ((memLp_exp_neg_Ioi hc).const_mul C).mono' hf ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [Real.norm_eq_abs]
  exact hb x hx

theorem memLp_exp_neg_prod_Ioi {c : ℝ} (hc : 0 < c) :
    MemLp (fun p : ℝ × ℝ ↦ Real.exp (-c * (p.1 + p.2))) 2
      (airyPosMeasure.prod airyPosMeasure) := by
  have h1 : MemLp (fun x : ℝ ↦ Real.exp (-c * x)) 2 airyPosMeasure := memLp_exp_neg_Ioi hc
  refine (MemLp.mul_prod h1 h1).ae_eq (.of_forall fun p ↦ ?_)
  dsimp only
  rw [← Real.exp_add]; congr 1; ring

theorem memLp_of_abs_le_exp_prod_Ioi {K : ℝ × ℝ → ℝ}
    (hK : AEStronglyMeasurable K (airyPosMeasure.prod airyPosMeasure))
    {C c : ℝ} (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioi (0 : ℝ), ∀ y ∈ Set.Ioi (0 : ℝ), |K (x, y)| ≤ C * Real.exp (-c * (x + y))) :
    MemLp K 2 (airyPosMeasure.prod airyPosMeasure) := by
  refine ((memLp_exp_neg_prod_Ioi hc).const_mul C).mono' hK ?_
  have hprod : ∀ᵐ p : ℝ × ℝ ∂(airyPosMeasure.prod airyPosMeasure),
      p.1 ∈ Set.Ioi (0 : ℝ) ∧ p.2 ∈ Set.Ioi (0 : ℝ) := by
    have h1 := (Measure.quasiMeasurePreserving_fst (μ := airyPosMeasure)
      (ν := airyPosMeasure)).tendsto_ae.eventually (ae_restrict_mem measurableSet_Ioi)
    have h2 := (Measure.quasiMeasurePreserving_snd (μ := airyPosMeasure)
      (ν := airyPosMeasure)).tendsto_ae.eventually (ae_restrict_mem measurableSet_Ioi)
    exact h1.and h2
  filter_upwards [hprod] with p ⟨hx, hy⟩
  rw [Real.norm_eq_abs]
  exact hb p.1 hx p.2 hy


/-! ### Airy Hankel kernel $B_s$ and shifted Airy kernel $\widetilde{K}_s = B_s^2$ -/

/-- The shifted Hankel Airy kernel `(x, y) ↦ Ai(x + y + s)` on `ℝ × ℝ`. -/
@[expose] def airyHankelKernelFun (s : ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.airyAi (p.1 + p.2 + s)

/-- Definitional unfolding of `airyHankelKernelFun`. -/
theorem airyHankelKernelFun_def (s : ℝ) (p : ℝ × ℝ) :
    airyHankelKernelFun s p = Real.airyAi (p.1 + p.2 + s) := rfl

/-- Symmetry of `airyHankelKernelFun`. -/
@[simp]
theorem airyHankelKernelFun_swap (s : ℝ) (p : ℝ × ℝ) :
    airyHankelKernelFun s p.swap = airyHankelKernelFun s p := by
  simp only [airyHankelKernelFun_def, Prod.fst_swap, Prod.snd_swap, add_comm p.2 p.1]

/-- The shifted Airy kernel `(x, y) ↦ Re(K_{Ai}(x + s, y + s))` on `ℝ × ℝ`. -/
@[expose] def airyShiftedKernelFun (s : ℝ) (p : ℝ × ℝ) : ℝ :=
  (airyKernel ((p.1 + s : ℝ) : ℂ) ((p.2 + s : ℝ) : ℂ)).re

/-- Definitional unfolding of `airyShiftedKernelFun`. -/
theorem airyShiftedKernelFun_def (s : ℝ) (p : ℝ × ℝ) :
    airyShiftedKernelFun s p = (airyKernel ((p.1 + s : ℝ) : ℂ) ((p.2 + s : ℝ) : ℂ)).re := rfl

/-- Symmetry of `airyShiftedKernelFun`. -/
@[simp]
theorem airyShiftedKernelFun_swap (s : ℝ) (p : ℝ × ℝ) :
    airyShiftedKernelFun s p.swap = airyShiftedKernelFun s p := by
  simp only [airyShiftedKernelFun_def, Prod.fst_swap, Prod.snd_swap, airyKernel_symm]

/-- Square-integrability of `airyHankelKernelFun s` on `(0, ∞) × (0, ∞)`. -/
theorem memLp_airyHankelKernelFun (s : ℝ) :
    MemLp (airyHankelKernelFun s) 2 (airyPosMeasure.prod airyPosMeasure) := by
  obtain ⟨C, hC, hAi⟩ := exists_abs_real_airyAi_le_exp zero_lt_one
  refine memLp_of_abs_le_exp_prod_Ioi ?_ zero_lt_one (C := C * Real.exp (-s)) fun x _ y _ ↦ ?_
  · exact (Real.continuous_airyAi.comp
      ((continuous_fst.add continuous_snd).add continuous_const)).aestronglyMeasurable
  · rw [airyHankelKernelFun_def]
    calc |Real.airyAi (x + y + s)|
        ≤ C * Real.exp (-1 * (x + y + s)) := hAi (x + y + s)
      _ = C * Real.exp (-s) * Real.exp (-1 * (x + y)) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- Square-integrability of `airyShiftedKernelFun s` on `(0, ∞) × (0, ∞)`. -/
theorem memLp_airyShiftedKernelFun (s : ℝ) :
    MemLp (airyShiftedKernelFun s) 2 (airyPosMeasure.prod airyPosMeasure) := by
  obtain ⟨C, hC, hK⟩ := exists_abs_re_airyKernel_le_exp zero_lt_one
  refine memLp_of_abs_le_exp_prod_Ioi ?_ zero_lt_one (C := C * Real.exp (-2 * s)) fun x _ y _ ↦ ?_
  · have hcont : Continuous (airyShiftedKernelFun s) := by
      have h1 : Continuous fun p : ℝ × ℝ ↦
          (((p.1 + s : ℝ) : ℂ), ((p.2 + s : ℝ) : ℂ)) :=
        (Complex.continuous_ofReal.comp (continuous_fst.add continuous_const)).prodMk
          (Complex.continuous_ofReal.comp (continuous_snd.add continuous_const))
      exact Complex.continuous_re.comp (continuous_uncurry_airyKernel.comp h1)
    exact hcont.aestronglyMeasurable
  · rw [airyShiftedKernelFun_def]
    calc |(airyKernel ((x + s : ℝ) : ℂ) ((y + s : ℝ) : ℂ)).re|
        ≤ C * Real.exp (-1 * ((x + s) + (y + s))) := hK (x + s) (y + s)
      _ = C * Real.exp (-2 * s) * Real.exp (-1 * (x + y)) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- The Hankel Airy kernel as an element of $L^2((0, \infty)^2)$. -/
@[expose] def airyHankelKernelL2 (s : ℝ) : Lp ℝ 2 (airyPosMeasure.prod airyPosMeasure) :=
  (memLp_airyHankelKernelFun s).toLp (airyHankelKernelFun s)

/-- Definitional unfolding of `airyHankelKernelL2`. -/
theorem airyHankelKernelL2_def (s : ℝ) :
    airyHankelKernelL2 s = (memLp_airyHankelKernelFun s).toLp (airyHankelKernelFun s) := rfl

/-- The shifted Airy kernel as an element of $L^2((0, \infty)^2)$. -/
@[expose] def airyShiftedKernelL2 (s : ℝ) : Lp ℝ 2 (airyPosMeasure.prod airyPosMeasure) :=
  (memLp_airyShiftedKernelFun s).toLp (airyShiftedKernelFun s)

/-- Definitional unfolding of `airyShiftedKernelL2`. -/
theorem airyShiftedKernelL2_def (s : ℝ) :
    airyShiftedKernelL2 s = (memLp_airyShiftedKernelFun s).toLp (airyShiftedKernelFun s) := rfl

/-- The Hankel Airy integral operator $B_s \in \mathcal{L}(H_+)$. -/
@[expose] def airyHankelOp (s : ℝ) : AirySpace →L[ℝ] AirySpace :=
  hilbertSchmidtIntegralCLM (airyHankelKernelL2 s)

/-- Definitional unfolding of `airyHankelOp`. -/
theorem airyHankelOp_def (s : ℝ) :
    airyHankelOp s = hilbertSchmidtIntegralCLM (airyHankelKernelL2 s) := rfl

/-- The shifted Airy integral operator $\widetilde{K}_s \in \mathcal{L}(H_+)$. -/
@[expose] def airyShiftedOp (s : ℝ) : AirySpace →L[ℝ] AirySpace :=
  hilbertSchmidtIntegralCLM (airyShiftedKernelL2 s)

/-- Definitional unfolding of `airyShiftedOp`. -/
theorem airyShiftedOp_def (s : ℝ) :
    airyShiftedOp s = hilbertSchmidtIntegralCLM (airyShiftedKernelL2 s) := rfl

/-- Almost-everywhere integral action of `airyHankelOp s`. -/
theorem coeFn_airyHankelOp (s : ℝ) (f : AirySpace) :
    airyHankelOp s f =ᵐ[airyPosMeasure]
      fun x ↦ ∫ y in Set.Ioi (0 : ℝ), Real.airyAi (x + y + s) * f y := by
  filter_upwards [coeFn_hilbertSchmidtIntegralCLM (airyHankelKernelL2 s) f,
    Measure.ae_ae_of_ae_prod (memLp_airyHankelKernelFun s).coeFn_toLp] with x hx hkx
  rw [airyHankelOp_def]
  refine hx.trans (integral_congr_ae ?_)
  filter_upwards [hkx] with y hy
  rw [airyHankelKernelL2_def, hy, airyHankelKernelFun_def]

/-- Almost-everywhere integral action of `airyShiftedOp s`. -/
theorem coeFn_airyShiftedOp (s : ℝ) (f : AirySpace) :
    airyShiftedOp s f =ᵐ[airyPosMeasure]
      fun x ↦ ∫ y in Set.Ioi (0 : ℝ), airyShiftedKernelFun s (x, y) * f y := by
  filter_upwards [coeFn_hilbertSchmidtIntegralCLM (airyShiftedKernelL2 s) f,
    Measure.ae_ae_of_ae_prod (memLp_airyShiftedKernelFun s).coeFn_toLp] with x hx hkx
  rw [airyShiftedOp_def]
  refine hx.trans (integral_congr_ae ?_)
  filter_upwards [hkx] with y hy
  rw [airyShiftedKernelL2_def, hy]

/-- Symmetry of the $L^2$ Hankel kernel under `adjointKernelL2`. -/
@[simp]
theorem adjointKernelL2_airyHankelKernelL2 (s : ℝ) :
    adjointKernelL2 (airyHankelKernelL2 s) = airyHankelKernelL2 s := by
  rw [adjointKernelL2_eq_iff]
  filter_upwards [(Measure.measurePreserving_swap (μ := airyPosMeasure)
      (ν := airyPosMeasure)).quasiMeasurePreserving.ae_eq_comp
      (memLp_airyHankelKernelFun s).coeFn_toLp,
    (memLp_airyHankelKernelFun s).coeFn_toLp] with p hp1 hp2
  change starRingEnd ℝ (airyHankelKernelL2 s p.swap) = airyHankelKernelL2 s p
  have hp1' : (memLp_airyHankelKernelFun s).toLp (airyHankelKernelFun s) p.swap =
      airyHankelKernelFun s p.swap := hp1
  rw [conj_trivial, airyHankelKernelL2_def, hp1', hp2, airyHankelKernelFun_swap]

/-- Symmetry of the $L^2$ shifted Airy kernel under `adjointKernelL2`. -/
@[simp]
theorem adjointKernelL2_airyShiftedKernelL2 (s : ℝ) :
    adjointKernelL2 (airyShiftedKernelL2 s) = airyShiftedKernelL2 s := by
  rw [adjointKernelL2_eq_iff]
  filter_upwards [(Measure.measurePreserving_swap (μ := airyPosMeasure)
      (ν := airyPosMeasure)).quasiMeasurePreserving.ae_eq_comp
      (memLp_airyShiftedKernelFun s).coeFn_toLp,
    (memLp_airyShiftedKernelFun s).coeFn_toLp] with p hp1 hp2
  change starRingEnd ℝ (airyShiftedKernelL2 s p.swap) = airyShiftedKernelL2 s p
  have hp1' : (memLp_airyShiftedKernelFun s).toLp (airyShiftedKernelFun s) p.swap =
      airyShiftedKernelFun s p.swap := hp1
  rw [conj_trivial, airyShiftedKernelL2_def, hp1', hp2, airyShiftedKernelFun_swap]

/-- `airyHankelOp s` is self-adjoint on `AirySpace`. -/
theorem isSelfAdjoint_airyHankelOp (s : ℝ) : IsSelfAdjoint (airyHankelOp s) :=
  isSelfAdjoint_hilbertSchmidtIntegralCLM_of_adjointKernelL2_eq
    (adjointKernelL2_airyHankelKernelL2 s)

/-- `airyShiftedOp s` is self-adjoint on `AirySpace`. -/
theorem isSelfAdjoint_airyShiftedOp (s : ℝ) : IsSelfAdjoint (airyShiftedOp s) :=
  isSelfAdjoint_hilbertSchmidtIntegralCLM_of_adjointKernelL2_eq
    (adjointKernelL2_airyShiftedKernelL2 s)

/-- `airyHankelOp s` is a compact operator. -/
theorem isCompactOperator_airyHankelOp (s : ℝ) : IsCompactOperator (airyHankelOp s) :=
  isCompactOperator_hilbertSchmidtIntegralCLM (airyHankelKernelL2 s)

/-- `airyShiftedOp s` is a compact operator. -/
theorem isCompactOperator_airyShiftedOp (s : ℝ) : IsCompactOperator (airyShiftedOp s) :=
  isCompactOperator_hilbertSchmidtIntegralCLM (airyShiftedKernelL2 s)

/-- Kernel factorization `K_{Ai}(x + s, y + s) = (B_s ⋄ B_s)(x, y)` in $L^2((0, \infty)^2)$. -/
theorem airyShiftedKernelL2_eq_comp (s : ℝ) :
    airyShiftedKernelL2 s = compKernelL2 (airyHankelKernelL2 s) (airyHankelKernelL2 s) := by
  refine Lp.ext ?_
  have h1 := (Measure.quasiMeasurePreserving_fst (μ := airyPosMeasure)
      (ν := airyPosMeasure)).tendsto_ae.eventually
      (Measure.ae_ae_of_ae_prod (memLp_airyHankelKernelFun s).coeFn_toLp)
  have h2 := (Measure.quasiMeasurePreserving_snd (μ := airyPosMeasure)
      (ν := airyPosMeasure)).tendsto_ae.eventually
      (Measure.ae_ae_of_ae_prod <|
        (Measure.measurePreserving_swap (μ := airyPosMeasure)
          (ν := airyPosMeasure)).quasiMeasurePreserving.ae_eq_comp
          (memLp_airyHankelKernelFun s).coeFn_toLp)
  filter_upwards [(memLp_airyShiftedKernelFun s).coeFn_toLp,
    coeFn_compKernelL2 (airyHankelKernelL2 s) (airyHankelKernelL2 s), h1, h2]
    with p hp hcomp hfst hsnd
  rw [airyShiftedKernelL2_def, hp, hcomp, airyShiftedKernelFun_def,
    re_airyKernel_eq_integral_Ioi]
  refine integral_congr_ae ?_
  filter_upwards [hfst, hsnd] with t ht1 ht2
  have ht1' : airyHankelKernelL2 s (p.1, t) = Real.airyAi (p.1 + t + s) := ht1
  have ht2' : airyHankelKernelL2 s (t, p.2) = Real.airyAi (t + p.2 + s) := ht2
  rw [ht1', ht2']
  congr 1 <;> congr 1 <;> ring

/-- Operator factorization $\widetilde{K}_s = B_s \circ B_s$. -/
theorem airyShiftedOp_eq_comp (s : ℝ) :
    airyShiftedOp s = (airyHankelOp s).comp (airyHankelOp s) := by
  rw [airyShiftedOp_def, airyHankelOp_def, airyShiftedKernelL2_eq_comp,
    hilbertSchmidtIntegralCLM_compKernelL2]

/-- `airyHankelOp s` commutes with `airyShiftedOp s`. -/
theorem airyHankelOp_comp_airyShiftedOp (s : ℝ) :
    (airyHankelOp s).comp (airyShiftedOp s) = (airyShiftedOp s).comp (airyHankelOp s) := by
  rw [airyShiftedOp_eq_comp, ContinuousLinearMap.comp_assoc]

/-- Norm identity $\|\widetilde{K}_s\| = \|B_s\|^2$. -/
theorem norm_airyShiftedOp_eq_sq (s : ℝ) :
    ‖airyShiftedOp s‖ = ‖airyHankelOp s‖ ^ 2 := by
  have hadj : ContinuousLinearMap.adjoint (airyHankelOp s) = airyHankelOp s :=
    ContinuousLinearMap.isSelfAdjoint_iff'.mp (isSelfAdjoint_airyHankelOp s)
  rw [airyShiftedOp_eq_comp]
  nth_rw 1 [← hadj]
  rw [ContinuousLinearMap.norm_adjoint_comp_self, sq]

/-! ### Strict contraction, strict antitonicity, and blowup threshold $\nu^{-1}(1/\lambda)$ -/

/-- Operator norm $\nu(s) = \|\widetilde{K}_s\| = \|B_s\|^2$ of the shifted Airy operator. -/
@[expose] def airyOpNorm (s : ℝ) : ℝ := ‖airyShiftedOp s‖

/-- Definitional unfolding of `airyOpNorm`. -/
theorem airyOpNorm_def (s : ℝ) : airyOpNorm s = ‖airyShiftedOp s‖ := rfl

private lemma airyTransform_entire (f : AirySpace) :
    Differentiable ℂ fun z : ℂ ↦
      ∫ y in Set.Ioi (0 : ℝ), TauCeti.airyAi (z + y) * (f y : ℂ) := by
  intro z₀
  obtain ⟨C₁, hC₁, hdAi⟩ := exists_norm_deriv_airyAi_le_exp zero_lt_one
    (R := |z₀.im| + 1) (by positivity)
  obtain ⟨C₀, hC₀, hAi⟩ := exists_norm_airyAi_le_exp zero_lt_one
    (R := |z₀.im| + 1) (by positivity)
  have hf_L2 : MemLp (fun y : ℝ ↦ |f y|) 2 airyPosMeasure :=
    (Lp.memLp f).norm
  have hbound_int : Integrable
      (fun y : ℝ ↦ (C₁ * Real.exp (-(z₀.re - 1))) * Real.exp (-1 * y) * |f y|)
      airyPosMeasure := by
    have h1 := ((memLp_exp_neg_Ioi zero_lt_one).const_mul (C₁ * Real.exp (-(z₀.re - 1))))
    exact h1.integrable_mul hf_L2
  have hF_meas : ∀ᶠ z in 𝓝 z₀,
      AEStronglyMeasurable (fun y : ℝ ↦ TauCeti.airyAi (z + y) * (f y : ℂ)) airyPosMeasure :=
    .of_forall fun z ↦
      (TauCeti.differentiable_airyAi.continuous.comp
        (continuous_const.add Complex.continuous_ofReal)).aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f))
  have hF_int : Integrable (fun y : ℝ ↦ TauCeti.airyAi (z₀ + y) * (f y : ℂ)) airyPosMeasure := by
    have hdom : Integrable
        (fun y : ℝ ↦ (C₀ * Real.exp (-z₀.re)) * Real.exp (-1 * y) * |f y|) airyPosMeasure :=
      ((memLp_exp_neg_Ioi zero_lt_one).const_mul (C₀ * Real.exp (-z₀.re))).integrable_mul hf_L2
    refine hdom.mono' (hF_meas.self_of_nhds) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have him : |(z₀ + (y : ℂ)).im| ≤ |z₀.im| + 1 := by simp
    have h1 := hAi (z₀ + (y : ℂ)) him
    rw [Complex.add_re, Complex.ofReal_re] at h1
    calc ‖TauCeti.airyAi (z₀ + (y : ℂ))‖ * |f y|
        ≤ (C₀ * Real.exp (-1 * (z₀.re + y))) * |f y| :=
          mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ = C₀ * Real.exp (-z₀.re) * Real.exp (-1 * y) * |f y| := by
          rw [show Real.exp (-1 * (z₀.re + y)) = Real.exp (-z₀.re) * Real.exp (-1 * y) by
            rw [← Real.exp_add]; congr 1; ring]
          ring
  have hF'_meas : AEStronglyMeasurable
      (fun y : ℝ ↦ deriv TauCeti.airyAi (z₀ + (y : ℂ)) * (f y : ℂ)) airyPosMeasure :=
    ((TauCeti.contDiff_airyAi.continuous_deriv (by simp)).comp
      (continuous_const.add Complex.continuous_ofReal)).aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f))
  have hF_bound : ∀ᵐ y : ℝ ∂airyPosMeasure, ∀ z ∈ Metric.ball z₀ 1,
      ‖deriv TauCeti.airyAi (z + (y : ℂ)) * (f y : ℂ)‖ ≤
        (C₁ * Real.exp (-(z₀.re - 1))) * Real.exp (-1 * y) * |f y| := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y _ z hz
    rw [Metric.mem_ball, Complex.dist_eq] at hz
    have hre_diff : |z.re - z₀.re| < 1 :=
      (Complex.abs_re_le_norm (z - z₀)).trans_lt hz
    have him_diff : |z.im - z₀.im| < 1 :=
      (Complex.abs_im_le_norm (z - z₀)).trans_lt hz
    have him : |(z + (y : ℂ)).im| ≤ |z₀.im| + 1 := by
      simp only [Complex.add_im, Complex.ofReal_im, add_zero]
      have := abs_sub_abs_le_abs_sub z.im z₀.im
      linarith
    have hre : z₀.re - 1 ≤ z.re := by linarith [(abs_lt.mp hre_diff).1]
    have h1 := hdAi (z + (y : ℂ)) him
    rw [Complex.add_re, Complex.ofReal_re] at h1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc ‖deriv TauCeti.airyAi (z + (y : ℂ))‖ * |f y|
        ≤ (C₁ * Real.exp (-1 * (z.re + y))) * |f y| :=
          mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ ≤ (C₁ * Real.exp (-1 * ((z₀.re - 1) + y))) * |f y| := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hC₁.le) (abs_nonneg _)
      _ = C₁ * Real.exp (-(z₀.re - 1)) * Real.exp (-1 * y) * |f y| := by
          rw [show Real.exp (-1 * ((z₀.re - 1) + y)) =
              Real.exp (-(z₀.re - 1)) * Real.exp (-1 * y) by
            rw [← Real.exp_add]; congr 1; ring]
          ring
  have hF_deriv : ∀ᵐ y : ℝ ∂airyPosMeasure, ∀ z ∈ Metric.ball z₀ 1,
      HasDerivAt (fun w : ℂ ↦ TauCeti.airyAi (w + (y : ℂ)) * (f y : ℂ))
        (deriv TauCeti.airyAi (z + (y : ℂ)) * (f y : ℂ)) z :=
    .of_forall fun y z _ ↦ by
      have hd : HasDerivAt (fun w : ℂ ↦ TauCeti.airyAi (w + (y : ℂ)))
          (deriv TauCeti.airyAi (z + (y : ℂ))) z :=
        ((TauCeti.differentiable_airyAi (z + (y : ℂ))).hasDerivAt.comp z
          ((hasDerivAt_id z).add_const (y : ℂ))).congr_deriv (mul_one _)
      exact hd.mul_const (f y : ℂ)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ zero_lt_one)
    hF_meas hF_int hF'_meas hF_bound hbound_int hF_deriv).2.differentiableAt

private lemma airyTransform_eq_zero_of_ae_zero_Ioo (f : AirySpace) {a b : ℝ} (hab : a < b)
    (hzero : ∀ᵐ x ∂(volume.restrict (Set.Ioo a b)),
      (∫ y in Set.Ioi (0 : ℝ), Real.airyAi (x + y) * f y) = 0) :
    f = 0 := by
  let g : ℂ → ℂ := fun z ↦ ∫ y in Set.Ioi (0 : ℝ), TauCeti.airyAi (z + y) * (f y : ℂ)
  have hg_diff : Differentiable ℂ g := airyTransform_entire f
  have hg_real (x : ℝ) :
      g (x : ℂ) = ((∫ y in Set.Ioi (0 : ℝ), Real.airyAi (x + y) * f y : ℝ) : ℂ) := by
    have hint : Integrable (fun y : ℝ ↦ Real.airyAi (x + y) * f y) airyPosMeasure := by
      obtain ⟨C, _, hAi⟩ := exists_abs_real_airyAi_le_exp zero_lt_one
      have hAi_L2 : MemLp (fun y : ℝ ↦ Real.airyAi (x + y)) 2 airyPosMeasure :=
        memLp_of_abs_le_exp_Ioi
          (Real.continuous_airyAi.comp (continuous_const.add continuous_id)).aestronglyMeasurable
          zero_lt_one (C := C * Real.exp (-x)) fun y _ ↦ by
            calc |Real.airyAi (x + y)| ≤ C * Real.exp (-1 * (x + y)) := hAi (x + y)
              _ = C * Real.exp (-x) * Real.exp (-1 * y) := by
                  rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      exact hAi_L2.integrable_mul (Lp.memLp f)
    conv_rhs => rw [← Complex.ofRealCLM_apply, ← Complex.ofRealCLM.integral_comp_comm hint]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp [Complex.ofRealCLM_apply, ← Complex.ofReal_add, TauCeti.airyAi_ofReal]
  have hT_cont : Continuous fun x : ℝ ↦ ∫ y in Set.Ioi (0 : ℝ), Real.airyAi (x + y) * f y := by
    have h1 : Continuous fun x : ℝ ↦ (g (x : ℂ)).re :=
      Complex.continuous_re.comp (hg_diff.continuous.comp Complex.continuous_ofReal)
    exact h1.congr fun x ↦ by rw [hg_real x, Complex.ofReal_re]
  have hIoo_zero : ∀ x ∈ Set.Ioo a b,
      (∫ y in Set.Ioi (0 : ℝ), Real.airyAi (x + y) * f y) = 0 := by
    intro x hx
    by_contra hne
    have hopen : IsOpen {u : ℝ | (∫ y in Set.Ioi (0 : ℝ), Real.airyAi (u + y) * f y) ≠ 0} :=
      isOpen_ne_fun hT_cont continuous_const
    have hsub_open : IsOpen (Set.Ioo a b ∩
        {u : ℝ | (∫ y in Set.Ioi (0 : ℝ), Real.airyAi (u + y) * f y) ≠ 0}) :=
      isOpen_Ioo.inter hopen
    have hpos_vol : 0 < volume (Set.Ioo a b ∩
        {u : ℝ | (∫ y in Set.Ioi (0 : ℝ), Real.airyAi (u + y) * f y) ≠ 0}) :=
      hsub_open.measure_pos volume ⟨x, hx, hne⟩
    have hmeas_zero : volume (Set.Ioo a b ∩
        {u : ℝ | (∫ y in Set.Ioi (0 : ℝ), Real.airyAi (u + y) * f y) ≠ 0}) = 0 := by
      rw [ae_iff, Measure.restrict_apply'] at hzero
      · simpa only [Set.inter_comm] using hzero
      · exact measurableSet_Ioo
    exact hpos_vol.ne' hmeas_zero
  have hg_an : AnalyticOnNhd ℂ g Set.univ := analyticOnNhd_univ_iff_differentiable.mpr hg_diff
  let x₀ : ℝ := (a + b) / 2
  have hfreq : ∃ᶠ z in 𝓝[≠] (x₀ : ℂ), g z = 0 := by
    rw [Filter.frequently_iff]
    intro U hU
    rw [mem_nhdsWithin] at hU
    obtain ⟨V, hVopen, hx₀V, hVU⟩ := hU
    obtain ⟨r, hr_pos, hrV⟩ := Metric.isOpen_iff.mp hVopen (x₀ : ℂ) hx₀V
    let δ : ℝ := min (r / 2) ((b - a) / 4)
    have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (by linarith)
    refine ⟨((x₀ + δ : ℝ) : ℂ), hVU ⟨hrV ?_, ?_⟩, ?_⟩
    · rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos hδ_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hr_pos)
    · simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      intro heq
      have := Complex.ofReal_injective heq
      linarith
    · have hδ_le : δ ≤ (b - a) / 4 := min_le_right _ _
      have hmem : x₀ + δ ∈ Set.Ioo a b := ⟨by dsimp [x₀]; linarith, by dsimp [x₀]; linarith⟩
      rw [hg_real (x₀ + δ), hIoo_zero (x₀ + δ) hmem, Complex.ofReal_zero]
  have hg_all : ∀ z : ℂ, g z = 0 := fun z ↦
    hg_an.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
      (Set.mem_univ (x₀ : ℂ)) hfreq (Set.mem_univ z)
  have hT_all : ∀ x : ℝ, (∫ y in Set.Ioi (0 : ℝ), Real.airyAi (x + y) * f y) = 0 := fun x ↦ by
    have h := hg_all (x : ℂ)
    rw [hg_real x, Complex.ofReal_eq_zero] at h
    exact h
  have hisom := eLpNorm_airyTransform_Ioi 0 (Lp.memLp f)
  have heLp0 : eLpNorm f 2 airyPosMeasure = 0 := by
    rw [← hisom]
    have hfun : (fun x : ℝ ↦ ∫ y in Set.Ioi (0 : ℝ), Real.airyAi (x + y + 0) * f y) = 0 := by
      ext x; simpa only [add_zero, Pi.zero_apply] using hT_all x
    rw [hfun, eLpNorm_zero]
  have hnorm0 : ‖f‖ = 0 := by rw [Lp.norm_def, heLp0, ENNReal.toReal_zero]
  exact norm_eq_zero.mp hnorm0

private lemma integral_sq_airyTransform_eq_norm_sq (f : AirySpace) :
    ∫ x : ℝ, (∫ y in Set.Ioi (0 : ℝ), Real.airyAi (x + y) * f y) ^ 2 = ‖f‖ ^ 2 := by
  let T : ℝ → ℝ := fun x ↦ ∫ y in Set.Ioi (0 : ℝ), Real.airyAi (x + y) * f y
  have hT_mem : MemLp T 2 volume := by
    simpa only [add_zero] using memLp_airyTransform_Ioi 0 (Lp.memLp f)
  have hT_norm : eLpNorm T 2 volume = eLpNorm f 2 airyPosMeasure := by
    simpa only [add_zero] using eLpNorm_airyTransform_Ioi 0 (Lp.memLp f)
  have h1 : ‖hT_mem.toLp T‖ ^ 2 = ∫ x : ℝ, T x ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hT_mem.coeFn_toLp] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, sq]
  rw [← h1, Lp.norm_toLp, hT_norm, Lp.norm_def]

private lemma norm_airyHankelOp_apply_sq_eq (s : ℝ) (f : AirySpace) :
    ‖airyHankelOp s f‖ ^ 2 =
      ∫ x in Set.Ioi s, (∫ y in Set.Ioi (0 : ℝ), Real.airyAi (x + y) * f y) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have h1 : (∫ x in Set.Ioi (0 : ℝ), ⟪airyHankelOp s f x, airyHankelOp s f x⟫_ℝ) =
      ∫ x in Set.Ioi (0 : ℝ), (∫ y in Set.Ioi (0 : ℝ), Real.airyAi (x + y + s) * f y) ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_airyHankelOp s f] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, sq]
  rw [h1]
  have h2 := integral_add_right_eq_self (μ := volume)
    (fun x : ℝ ↦ (Set.Ioi s).indicator
      (fun u ↦ (∫ y in Set.Ioi (0 : ℝ), Real.airyAi (u + y) * f y) ^ 2) x) s
  rw [integral_indicator measurableSet_Ioi] at h2
  rw [← h2]
  have hpre : (fun x : ℝ ↦ (Set.Ioi s).indicator
      (fun u ↦ (∫ y in Set.Ioi (0 : ℝ), Real.airyAi (u + y) * f y) ^ 2) (x + s)) =
      (Set.Ioi (0 : ℝ)).indicator
        (fun x ↦ (∫ y in Set.Ioi (0 : ℝ), Real.airyAi (x + y + s) * f y) ^ 2) := by
    ext x
    by_cases hx : 0 < x
    · have hxs : s < x + s := by linarith
      simp only [Set.indicator_of_mem (Set.mem_Ioi.mpr hxs),
        Set.indicator_of_mem (Set.mem_Ioi.mpr hx)]
      congr 2; ext y; congr 2; ring
    · have hxs : ¬ s < x + s := by linarith
      simp [Set.mem_Ioi, hx, hxs]
  rw [hpre, integral_indicator measurableSet_Ioi]

private lemma norm_airyHankelOp_apply_sq_add_Iic (s : ℝ) (f : AirySpace) :
    (∫ x in Set.Iic s, (∫ y in Set.Ioi (0 : ℝ), Real.airyAi (x + y) * f y) ^ 2) +
      ‖airyHankelOp s f‖ ^ 2 = ‖f‖ ^ 2 := by
  let g : ℝ → ℝ := fun x ↦ (∫ y in Set.Ioi (0 : ℝ), Real.airyAi (x + y) * f y) ^ 2
  have hg_int : Integrable g volume := by
    have hm : MemLp (fun x ↦ ∫ y in Set.Ioi (0 : ℝ), Real.airyAi (x + y) * f y) 2 volume := by
      simpa only [add_zero] using memLp_airyTransform_Ioi 0 (Lp.memLp f)
    exact (hm.integrable_mul hm).congr (.of_forall fun _ ↦ by simp [g, sq])
  rw [norm_airyHankelOp_apply_sq_eq s f, ← integral_sq_airyTransform_eq_norm_sq f]
  have hcomp : (Set.Iic s)ᶜ = Set.Ioi s := Set.compl_Iic
  rw [← hcomp]
  exact integral_add_compl measurableSet_Iic hg_int

private lemma memLp_indicator_Ioo_one :
    MemLp ((Set.Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))) 2 airyPosMeasure := by
  have hsub : Set.Ioo (0 : ℝ) 1 ⊆ Set.Ioi 0 := fun _ hx ↦ hx.1
  refine memLp_indicator_const 2 measurableSet_Ioo.nullMeasurableSet (1 : ℝ) (Or.inr ?_)
  rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr hsub]
  simp

private lemma airySpace_nontrivial : Nontrivial AirySpace := by
  let f₀ : ℝ → ℝ := (Set.Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))
  have hf₀ : MemLp f₀ 2 airyPosMeasure := memLp_indicator_Ioo_one
  refine ⟨⟨hf₀.toLp f₀, 0, fun h ↦ ?_⟩⟩
  have hnorm : ‖hf₀.toLp f₀‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have heq : (∫ x in Set.Ioi (0 : ℝ), ⟪hf₀.toLp f₀ x, hf₀.toLp f₀ x⟫_ℝ) =
        ∫ x in Set.Ioi (0 : ℝ), (Set.Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) x := by
      refine integral_congr_ae ?_
      filter_upwards [hf₀.coeFn_toLp] with x hx
      rw [hx, RCLike.inner_apply, conj_trivial]
      by_cases hmem : x ∈ Set.Ioo (0 : ℝ) 1 <;> simp [f₀, hmem]
    have hsub : Set.Ioo (0 : ℝ) 1 ⊆ Set.Ioi 0 := fun _ hx ↦ hx.1
    rw [heq, setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr hsub]
    simp
  rw [h, norm_zero, zero_pow two_ne_zero] at hnorm
  norm_num at hnorm

/-- Strict positivity `0 < ‖airyHankelOp s‖`. -/
theorem norm_airyHankelOp_pos (s : ℝ) : 0 < ‖airyHankelOp s‖ := by
  refine norm_pos_iff.mpr fun hzero ↦ ?_
  obtain ⟨f, g, hfg⟩ := airySpace_nontrivial.exists_pair_ne
  have hf_ne : f - g ≠ 0 := sub_ne_zero.mpr hfg
  set u : AirySpace := f - g
  have hBu : airyHankelOp s u = 0 := by rw [hzero]; rfl
  have hnorm0 : ‖airyHankelOp s u‖ ^ 2 = 0 := by rw [hBu, norm_zero, zero_pow two_ne_zero]
  rw [norm_airyHankelOp_apply_sq_eq s u] at hnorm0
  have hint_Ioi : IntegrableOn
      (fun x : ℝ ↦ (∫ y in Set.Ioi (0 : ℝ), Real.airyAi (x + y) * u y) ^ 2) (Set.Ioi s) := by
    have hm : MemLp (fun x ↦ ∫ y in Set.Ioi (0 : ℝ), Real.airyAi (x + y) * u y) 2 volume := by
      simpa only [add_zero] using memLp_airyTransform_Ioi 0 (Lp.memLp u)
    exact ((hm.integrable_mul hm).congr (.of_forall fun _ ↦ by simp [sq])).integrableOn
  have hae : (fun x : ℝ ↦ (∫ y in Set.Ioi (0 : ℝ), Real.airyAi (x + y) * u y) ^ 2)
      =ᵐ[volume.restrict (Set.Ioi s)] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint_Ioi).mp hnorm0
  have hae_sub : ∀ᵐ x ∂(volume.restrict (Set.Ioo s (s + 1))),
      (∫ y in Set.Ioi (0 : ℝ), Real.airyAi (x + y) * u y) = 0 := by
    have hsub : Set.Ioo s (s + 1) ⊆ Set.Ioi s := fun _ hx ↦ hx.1
    have h1 := ae_restrict_of_ae_restrict_of_subset hsub hae
    filter_upwards [h1] with x hx
    exact sq_eq_zero_iff.mp hx
  exact hf_ne (airyTransform_eq_zero_of_ae_zero_Ioo u (by linarith : s < s + 1) hae_sub)

/-- Strict contraction `‖airyHankelOp s‖ < 1`. -/
theorem norm_airyHankelOp_lt_one (s : ℝ) : ‖airyHankelOp s‖ < 1 := by
  obtain ⟨v, hv1, hvnorm⟩ := @exists_norm_eq_one_apply_eq_opNorm AirySpace AirySpace _ _ _
    airySpace_nontrivial _ _ (airyHankelOp s) (isCompactOperator_airyHankelOp s)
  have hsplit := norm_airyHankelOp_apply_sq_add_Iic s v
  rw [hv1, one_pow, hvnorm] at hsplit
  have hIic_nonneg : 0 ≤ ∫ x in Set.Iic s,
      (∫ y in Set.Ioi (0 : ℝ), Real.airyAi (x + y) * v y) ^ 2 :=
    setIntegral_nonneg measurableSet_Iic fun _ _ ↦ sq_nonneg _
  have hIic_pos : 0 < ∫ x in Set.Iic s,
      (∫ y in Set.Ioi (0 : ℝ), Real.airyAi (x + y) * v y) ^ 2 := by
    refine lt_of_le_of_ne hIic_nonneg fun hzero ↦ ?_
    have hint_Iic : IntegrableOn
        (fun x : ℝ ↦ (∫ y in Set.Ioi (0 : ℝ), Real.airyAi (x + y) * v y) ^ 2) (Set.Iic s) := by
      have hm : MemLp (fun x ↦ ∫ y in Set.Ioi (0 : ℝ), Real.airyAi (x + y) * v y) 2 volume := by
        simpa only [add_zero] using memLp_airyTransform_Ioi 0 (Lp.memLp v)
      exact ((hm.integrable_mul hm).congr (.of_forall fun _ ↦ by simp [sq])).integrableOn
    have hae : (fun x : ℝ ↦ (∫ y in Set.Ioi (0 : ℝ), Real.airyAi (x + y) * v y) ^ 2)
        =ᵐ[volume.restrict (Set.Iic s)] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint_Iic).mp hzero.symm
    have hae_sub : ∀ᵐ x ∂(volume.restrict (Set.Ioo (s - 1) s)),
        (∫ y in Set.Ioi (0 : ℝ), Real.airyAi (x + y) * v y) = 0 := by
      have h1 := ae_restrict_of_ae_restrict_of_subset
        (show Set.Ioo (s - 1) s ⊆ Set.Iic s from fun _ hx ↦ hx.2.le) hae
      filter_upwards [h1] with x hx
      exact sq_eq_zero_iff.mp hx
    have hv0 := airyTransform_eq_zero_of_ae_zero_Ioo v (by linarith : s - 1 < s) hae_sub
    rw [hv0, norm_zero] at hv1
    norm_num at hv1
  have hsq : ‖airyHankelOp s‖ ^ 2 < 1 := by linarith
  nlinarith [norm_nonneg (airyHankelOp s)]

/-- Strict positivity `0 < airyOpNorm s`. -/
theorem airyOpNorm_pos (s : ℝ) : 0 < airyOpNorm s := by
  rw [airyOpNorm_def, norm_airyShiftedOp_eq_sq]
  exact sq_pos_of_pos (norm_airyHankelOp_pos s)

/-- Strict contraction `airyOpNorm s < 1`. -/
theorem airyOpNorm_lt_one (s : ℝ) : airyOpNorm s < 1 := by
  rw [airyOpNorm_def, norm_airyShiftedOp_eq_sq]
  nlinarith [norm_nonneg (airyHankelOp s), norm_airyHankelOp_lt_one s]

/-- Strict antitonicity of `airyOpNorm`. -/
theorem strictAnti_airyOpNorm : StrictAnti airyOpNorm := by
  intro s₁ s₂ hlt
  obtain ⟨v, hv1, hvnorm⟩ := @exists_norm_eq_one_apply_eq_opNorm AirySpace AirySpace _ _ _
    airySpace_nontrivial _ _ (airyHankelOp s₂) (isCompactOperator_airyHankelOp s₂)
  let g : ℝ → ℝ := fun x ↦ (∫ y in Set.Ioi (0 : ℝ), Real.airyAi (x + y) * v y) ^ 2
  have hg_int : Integrable g volume := by
    have hm : MemLp (fun x ↦ ∫ y in Set.Ioi (0 : ℝ), Real.airyAi (x + y) * v y) 2 volume := by
      simpa only [add_zero] using memLp_airyTransform_Ioi 0 (Lp.memLp v)
    exact (hm.integrable_mul hm).congr (.of_forall fun _ ↦ by simp [g, sq])
  have hunion : Set.Ioi s₁ = Set.Ioc s₁ s₂ ∪ Set.Ioi s₂ := (Set.Ioc_union_Ioi_eq_Ioi hlt.le).symm
  have hdisj : Disjoint (Set.Ioc s₁ s₂) (Set.Ioi s₂) := Set.Ioc_disjoint_Ioi_same
  have hsplit : ‖airyHankelOp s₁ v‖ ^ 2 =
      (∫ x in Set.Ioc s₁ s₂, g x) + ‖airyHankelOp s₂ v‖ ^ 2 := by
    rw [norm_airyHankelOp_apply_sq_eq s₁ v, norm_airyHankelOp_apply_sq_eq s₂ v, hunion]
    exact setIntegral_union hdisj measurableSet_Ioi hg_int.integrableOn hg_int.integrableOn
  have hIoc_pos : 0 < ∫ x in Set.Ioc s₁ s₂, g x := by
    refine lt_of_le_of_ne (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _) fun hz ↦ ?_
    have hae : g =ᵐ[volume.restrict (Set.Ioc s₁ s₂)] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hg_int.integrableOn).mp hz.symm
    have hae_sub : ∀ᵐ x ∂(volume.restrict (Set.Ioo s₁ s₂)),
        (∫ y in Set.Ioi (0 : ℝ), Real.airyAi (x + y) * v y) = 0 := by
      have h1 := ae_restrict_of_ae_restrict_of_subset Set.Ioo_subset_Ioc_self hae
      filter_upwards [h1] with x hx
      exact sq_eq_zero_iff.mp hx
    have hv0 := airyTransform_eq_zero_of_ae_zero_Ioo v hlt hae_sub
    rw [hv0, norm_zero] at hv1
    norm_num at hv1
  have hle1 : ‖airyHankelOp s₁ v‖ ≤ ‖airyHankelOp s₁‖ := by
    simpa [hv1] using (airyHankelOp s₁).le_opNorm v
  rw [airyOpNorm_def, airyOpNorm_def, norm_airyShiftedOp_eq_sq, norm_airyShiftedOp_eq_sq]
  have hle1_sq : ‖airyHankelOp s₁ v‖ ^ 2 ≤ ‖airyHankelOp s₁‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hle1 2
  linarith [hvnorm ▸ hsplit]

/-- Exponential upper bound on `airyOpNorm s` as `s → +∞`. -/
theorem exists_airyOpNorm_le_exp {c : ℝ} (hc : 0 < c) :
    ∃ C > 0, ∀ s : ℝ, airyOpNorm s ≤ C * Real.exp (-2 * c * s) := by
  obtain ⟨C₀, hC₀, hAi⟩ := exists_abs_real_airyAi_le_exp hc
  have hKnorm (s : ℝ) :
      ‖airyHankelKernelL2 s‖ ^ 2 ≤ C₀ ^ 2 / (2 * c) ^ 2 * Real.exp (-2 * c * s) := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hsq_int : Integrable (fun p : ℝ × ℝ ↦ (airyHankelKernelFun s p) ^ 2)
        (airyPosMeasure.prod airyPosMeasure) :=
      ((memLp_airyHankelKernelFun s).integrable_mul (memLp_airyHankelKernelFun s)).congr
        (.of_forall fun _ ↦ by simp [sq])
    have hdom_x : Integrable (fun x : ℝ ↦ Real.exp (-(2 * c) * x)) airyPosMeasure :=
      integrableOn_exp_mul_Ioi (by linarith : -(2 * c) < 0) 0
    have hdom_int : Integrable
        (fun p : ℝ × ℝ ↦ C₀ ^ 2 * Real.exp (-2 * c * s) *
          (Real.exp (-(2 * c) * p.1) * Real.exp (-(2 * c) * p.2)))
        (airyPosMeasure.prod airyPosMeasure) :=
      (hdom_x.mul_prod hdom_x).const_mul _
    have h1 : (∫ p, ⟪airyHankelKernelL2 s p, airyHankelKernelL2 s p⟫_ℝ
        ∂(airyPosMeasure.prod airyPosMeasure)) =
        ∫ p, (airyHankelKernelFun s p) ^ 2 ∂(airyPosMeasure.prod airyPosMeasure) := by
      refine integral_congr_ae ?_
      filter_upwards [(memLp_airyHankelKernelFun s).coeFn_toLp] with p hp
      rw [airyHankelKernelL2_def, hp, RCLike.inner_apply, conj_trivial, sq]
    rw [h1]
    have hle := integral_mono hsq_int hdom_int fun p ↦ by
      rw [airyHankelKernelFun_def]
      have hAi_p := hAi (p.1 + p.2 + s)
      have hsq : Real.airyAi (p.1 + p.2 + s) ^ 2 ≤ (C₀ * Real.exp (-c * (p.1 + p.2 + s))) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hAi_p 2
      refine hsq.trans_eq ?_
      rw [mul_pow, ← Real.exp_natCast_mul, mul_assoc (C₀ ^ 2), ← Real.exp_add, ← Real.exp_add]
      congr 2; push_cast; ring
    refine hle.trans_eq ?_
    rw [integral_const_mul,
      integral_prod_mul (f := fun x : ℝ ↦ Real.exp (-(2 * c) * x))
        (g := fun y : ℝ ↦ Real.exp (-(2 * c) * y))]
    have hval : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(2 * c) * x) = (2 * c)⁻¹ := by
      simpa [mul_zero, Real.exp_zero] using
        integral_exp_mul_Ioi (a := -(2 * c)) (by linarith) 0
    rw [hval]; ring
  refine ⟨C₀ ^ 2 / (2 * c) ^ 2, by positivity, fun s ↦ ?_⟩
  rw [airyOpNorm_def, norm_airyShiftedOp_eq_sq]
  have hop := norm_hilbertSchmidtIntegralCLM_apply_le (airyHankelKernelL2 s)
  rw [← airyHankelOp_def] at hop
  exact (pow_le_pow_left₀ (norm_nonneg _) hop 2).trans (hKnorm s)

/-- Right-tail limit `airyOpNorm s → 0` as `s → +∞`. -/
theorem tendsto_airyOpNorm_atTop : Tendsto airyOpNorm atTop (𝓝 0) := by
  obtain ⟨C, hC, hb⟩ := exists_airyOpNorm_le_exp zero_lt_one
  refine squeeze_zero (fun s ↦ (airyOpNorm_pos s).le) hb ?_
  have hexp : Tendsto (fun s : ℝ ↦ Real.exp (-2 * 1 * s)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 * 1 : ℝ) < 0))
  simpa using hexp.const_mul C

/-- Left-tail limit `airyOpNorm s → 1` as `s → -∞`. -/
theorem tendsto_airyOpNorm_atBot : Tendsto airyOpNorm atBot (𝓝 1) := by
  let f₀ : ℝ → ℝ := (Set.Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))
  have hf₀_mem : MemLp f₀ 2 airyPosMeasure := memLp_indicator_Ioo_one
  let v₀ : AirySpace := hf₀_mem.toLp f₀
  have hv₀_norm : ‖v₀‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have heq : (∫ x in Set.Ioi (0 : ℝ), ⟪v₀ x, v₀ x⟫_ℝ) =
        ∫ x in Set.Ioi (0 : ℝ), (Set.Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) x := by
      refine integral_congr_ae ?_
      filter_upwards [hf₀_mem.coeFn_toLp] with x hx
      rw [hx, RCLike.inner_apply, conj_trivial]
      by_cases hmem : x ∈ Set.Ioo (0 : ℝ) 1 <;> simp [f₀, hmem]
    rw [heq, setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_right.mpr Set.Ioo_subset_Ioi_self]
    simp
  let g : ℝ → ℝ := fun x ↦ (∫ y in Set.Ioi (0 : ℝ), Real.airyAi (x + y) * v₀ y) ^ 2
  have hg_int : Integrable g volume := by
    have hm : MemLp (fun x ↦ ∫ y in Set.Ioi (0 : ℝ), Real.airyAi (x + y) * v₀ y) 2 volume := by
      simpa only [add_zero] using memLp_airyTransform_Ioi 0 (Lp.memLp v₀)
    exact (hm.integrable_mul hm).congr (.of_forall fun _ ↦ by simp [g, sq])
  have hIic_zero : Tendsto (fun s : ℝ ↦ ∫ x in Set.Iic s, g x) atBot (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ ↦ ∫ x : ℝ, (Set.Iic s).indicator g x)
        atBot (𝓝 (∫ _ : ℝ, (0 : ℝ))) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ g x) ?_ ?_ hg_int ?_
      · exact .of_forall fun s ↦ hg_int.aestronglyMeasurable.indicator measurableSet_Iic
      · exact .of_forall fun s ↦ .of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) x)]
          exact Set.indicator_le_self' (fun _ _ ↦ sq_nonneg _) x
      · exact .of_forall fun x ↦ tendsto_const_nhds.congr' (by
          filter_upwards [eventually_lt_atBot x] with s hs
          simp [Set.indicator_of_notMem (show x ∉ Set.Iic s from not_le.mpr hs)])
    simpa only [integral_indicator measurableSet_Iic, integral_zero] using h1
  have hlow : Tendsto (fun s : ℝ ↦ 1 - ∫ x in Set.Iic s, g x) atBot (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hIic_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun s ↦ ?_)
    (fun s ↦ (airyOpNorm_lt_one s).le)
  have hsplit := norm_airyHankelOp_apply_sq_add_Iic s v₀
  rw [hv₀_norm] at hsplit
  have hle : ‖airyHankelOp s v₀‖ ^ 2 ≤ airyOpNorm s := by
    rw [airyOpNorm_def, norm_airyShiftedOp_eq_sq]
    have h1 := (airyHankelOp s).le_opNorm v₀
    have hv1 : ‖v₀‖ = 1 := by nlinarith [norm_nonneg v₀]
    rw [hv1, mul_one] at h1
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  linarith


end ProbabilityTheory
