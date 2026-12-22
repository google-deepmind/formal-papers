module

public import PaperLib.Analysis.MagneticSchrodinger.ComplexSobolev
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Tactic.Module
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.Analysis.Sobolev.W1p.InteriorMorrey
import TauCeti.Analysis.Sobolev.W1p.LevelSet
import TauCeti.Analysis.Sobolev.W1p.LocalCompactness
import TauCeti.Analysis.Sobolev.W1p.PreciseRepresentative
import TauCeti.Analysis.Sobolev.WeakDeriv.Classical
import TauCeti.MeasureTheory.Function.Lp.ExtendByZero
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Diamagnetic Inequality, Radial-Orthogonality Rigidity, and Confined Compactness

Establishes weak differentiability of the modulus `|u|` for `u : ComplexW12 μ ⊤`, the pointwise
and integrated diamagnetic inequalities with phase-factorization rigidity under radial
orthogonality `⟪x, A x⟫_ℝ = 0`, and the confined Hilbert Sobolev space
`ConfinedW12 E = W^{1,2}(E; ℂ) ∩ L²(E, ‖x‖² dx; ℂ)` with its compact dense `L²` embedding.

## Main declarations

- `MagneticSchrodinger.absW12`, `MagneticSchrodinger.W1p_value_absW12_ae`,
  `MagneticSchrodinger.diamagnetic_ae`, `MagneticSchrodinger.diamagnetic_integral`,
  `MagneticSchrodinger.eq_zero_of_diamagnetic_eq_of_radial_orth`: modulus in `W^{1,2}`, pointwise
  and integrated diamagnetic inequalities, and phase-factorization rigidity under radial
  orthogonality `⟪x, A x⟫_ℝ = 0`.
- `MagneticSchrodinger.confinedW12Submodule`, `MagneticSchrodinger.ConfinedW12`,
  `MagneticSchrodinger.ConfinedW12.toComplexW12`, `MagneticSchrodinger.ConfinedW12.weightMul`,
  `MagneticSchrodinger.ConfinedW12.toLp`, `MagneticSchrodinger.ConfinedW12.ofTestFunction`,
  `MagneticSchrodinger.ConfinedW12.denseRange_toLp`,
  `MagneticSchrodinger.ConfinedW12.isCompactOperator_toLp`: confined Sobolev space and compactness
  of its dense `L²` embedding.
- `MagneticSchrodinger.exists_nonzero_confinedW12_plane`,
  `MagneticSchrodinger.exists_not_mem_confinedW12Submodule_plane`: positive and negative
  non-vacuity witnesses on `ℝ²`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace Topology

namespace MagneticSchrodinger

private theorem ae_of_ae_restrict_top {E : Type*} [MeasurableSpace E] [TopologicalSpace E]
    {μ : Measure E} {p : E → Prop} (h : ∀ᵐ x ∂μ.restrict (⊤ : Opens E), p x) :
    ∀ᵐ x ∂μ, p x := by rwa [Opens.coe_top, Measure.restrict_univ] at h

private theorem aeEq_of_aeEq_restrict_top {E F : Type*} [MeasurableSpace E] [TopologicalSpace E]
    {μ : Measure E} {f g : E → F} (h : f =ᵐ[μ.restrict (⊤ : Opens E)] g) : f =ᵐ[μ] g := by
  rwa [Opens.coe_top, Measure.restrict_univ] at h

private theorem memLp_of_restrict_top {E F : Type*} [MeasurableSpace E] [TopologicalSpace E]
    [NormedAddCommGroup F] {μ : Measure E} {g : E → F}
    (h : MemLp g 2 (μ.restrict (⊤ : Opens E))) : MemLp g 2 μ := by
  rwa [Opens.coe_top, Measure.restrict_univ] at h

private theorem setIntegral_top_eq {E F : Type*} [MeasurableSpace E] [TopologicalSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure E} {f : E → F} :
    ∫ x in ((⊤ : Opens E) : Set E), f x ∂μ = ∫ x, f x ∂μ := by
  rw [Opens.coe_top, setIntegral_univ]

private theorem rotation_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {α β : ℝ} (h : α ^ 2 + β ^ 2 = 1) (P Q : E) :
    ‖α • P + β • Q‖ ^ 2 + ‖(-β) • P + α • Q‖ ^ 2 = ‖P‖ ^ 2 + ‖Q‖ ^ 2 := by
  rw [norm_add_sq_real, norm_add_sq_real]
  simp only [norm_smul, Real.norm_eq_abs, real_inner_smul_left, real_inner_smul_right,
    mul_pow, sq_abs]
  linear_combination (‖P‖ ^ 2 + ‖Q‖ ^ 2) * h

/-! ### Diamagnetic inequality and radial-orthogonality rigidity -/

section Diamagnetic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem aesm_div_real {ν : Measure E} {f g : E → ℝ}
    (hf : AEStronglyMeasurable f ν) (hg : AEStronglyMeasurable g ν) :
    AEStronglyMeasurable (fun x ↦ f x / g x) ν :=
  (continuous_mul.comp_aestronglyMeasurable
    (hf.prodMk (measurable_inv.comp_aemeasurable hg.aemeasurable).aestronglyMeasurable)).congr
    (ae_of_all _ fun x ↦ by simp [div_eq_mul_inv])

omit [MeasurableSpace E] [BorelSpace E] in
private theorem innerSL_gradient_eq_fderiv (f : E → ℝ) (x : E) :
    innerSL ℝ (∇ f x) = fderiv ℝ f x := by ext v; simp [innerSL_apply_apply]

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
private theorem memLp_smul_of_abs_le {c : E → ℝ} {g : E → E} {C : ℝ} (hC : 0 ≤ C)
    (hc : AEStronglyMeasurable c μ) (hcb : ∀ x, |c x| ≤ C) (hg : MemLp g 2 μ) :
    MemLp (fun x ↦ c x • g x) 2 μ :=
  MemLp.of_le (hg.norm.const_mul C) (hc.smul hg.aestronglyMeasurable) (ae_of_all _ fun x ↦ by
    rw [norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (hcb x) (norm_nonneg _))

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [μ.IsAddHaarMeasure] in
private theorem tendsto_toLp_of_tendsto_integral_sq {F : Type*} [NormedAddCommGroup F]
    {f : ℕ → E → F} {f₀ : E → F}
    (hf : ∀ k, MemLp (f k) 2 μ) (hf₀ : MemLp f₀ 2 μ)
    (hlim : Tendsto (fun k ↦ ∫ x, ‖f k x - f₀ x‖ ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun k ↦ (hf k).toLp (f k)) atTop (𝓝 (hf₀.toLp f₀)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm (k : ℕ) : ‖(hf k).toLp (f k) - hf₀.toLp f₀‖ = √(∫ x, ‖f k x - f₀ x‖ ^ 2 ∂μ) := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Lp.integral_norm_sq_eq_norm_sq]
    congr 1; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub ((hf k).toLp (f k)) (hf₀.toLp f₀), (hf k).coeFn_toLp,
      hf₀.coeFn_toLp] with x hs h1 h2; rw [hs, Pi.sub_apply, h1, h2]
  simp_rw [hnorm]; simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hlim

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
private theorem tendsto_integral_sq_of_tendsto_Lp {F : Type*} [NormedAddCommGroup F]
    {wk : ℕ → Lp F 2 (μ.restrict (⊤ : Opens E))}
    {w : Lp F 2 (μ.restrict (⊤ : Opens E))} {fk : ℕ → E → F}
    (hw : Tendsto wk atTop (𝓝 w)) (hfk : ∀ k, (wk k : E → F) =ᵐ[μ] fk k) :
    Tendsto (fun k ↦ ∫ x, ‖fk k x - w x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  have heq (k : ℕ) : ∫ x, ‖fk k x - w x‖ ^ 2 ∂μ = ‖wk k - w‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq, setIntegral_top_eq]
    refine integral_congr_ae ?_
    filter_upwards [aeEq_of_aeEq_restrict_top (Lp.coeFn_sub (wk k) w), hfk k] with x h1 h2
    rw [h1, Pi.sub_apply, h2]
  simp_rw [heq]; simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hw).pow 2

private theorem hasWeakFDerivOn_of_tendsto_L2 {u : ℕ → E → ℝ} {g : ℕ → E → E} {w : E → ℝ}
    {G : E → E} (hw : MemLp w 2 μ) (hG : MemLp G 2 μ)
    (hu : ∀ k, MemLp (u k) 2 μ) (hg : ∀ k, MemLp (g k) 2 μ)
    (h : ∀ k, TauCeti.HasWeakFDerivOn μ ⊤ (u k) (fun x ↦ innerSL ℝ (g k x)))
    (hu_lim : Tendsto (fun k ↦ (hu k).toLp (u k)) atTop (𝓝 (hw.toLp w)))
    (hg_lim : Tendsto (fun k ↦ (hg k).toLp (g k)) atTop (𝓝 (hG.toLp G))) :
    TauCeti.HasWeakFDerivOn μ ⊤ w (fun x ↦ innerSL ℝ (G x)) := by
  rw [TauCeti.hasWeakFDerivOn_iff]; intro v
  rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
  refine ⟨inferInstance, (hw.locallyIntegrable (by norm_num)).locallyIntegrableOn _,
    (((hG.const_inner (𝕜 := ℝ) v).ae_eq (ae_of_all _ fun x ↦ by
      simp [innerSL_apply_apply, real_inner_comm])).locallyIntegrable
      (by norm_num)).locallyIntegrableOn _, fun η ↦ ?_⟩
  let dη : 𝓓((⊤ : Opens E), ℝ) := TestFunction.lineDerivCLM ℝ v η
  have hdη : MemLp (fun x ↦ lineDeriv ℝ (η : E → ℝ) x v) 2 μ :=
    (dη.continuous.memLp_of_hasCompactSupport dη.hasCompactSupport (μ := μ) (p := 2)).ae_eq
      (ae_of_all _ fun _ ↦ TestFunction.lineDerivCLM_apply_of_le (k := ⊤) le_top)
  have hηv : MemLp (fun x ↦ (η : E → ℝ) x • v) 2 μ :=
    (η.continuous.smul continuous_const).memLp_of_hasCompactSupport η.hasCompactSupport.smul_right
  have hL (f : E → ℝ) (hf : MemLp f 2 μ) :
      ⟪hdη.toLp _, hf.toLp f⟫_ℝ = ∫ x, lineDeriv ℝ (η : E → ℝ) x v • f x ∂μ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hdη.coeFn_toLp, hf.coeFn_toLp] with x h1 h2
    rw [h1, h2, RCLike.inner_apply, conj_trivial, smul_eq_mul, mul_comm]
  have hR (k : E → E) (hk : MemLp k 2 μ) :
      ⟪hηv.toLp _, hk.toLp k⟫_ℝ = ∫ x, (η : E → ℝ) x • innerSL ℝ (k x) v ∂μ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hηv.coeFn_toLp, hk.coeFn_toLp] with x h1 h2
    rw [h1, h2, real_inner_smul_left, real_inner_comm, innerSL_apply_apply, smul_eq_mul]
  have h1 : Tendsto (fun k ↦ ∫ x, lineDeriv ℝ (η : E → ℝ) x v • u k x ∂μ) atTop
      (𝓝 (∫ x, lineDeriv ℝ (η : E → ℝ) x v • w x ∂μ)) := by
    rw [← hL w hw]
    exact ((continuous_const.inner continuous_id).continuousAt.tendsto.comp hu_lim).congr
      fun k ↦ hL (u k) (hu k)
  have h2 : Tendsto (fun k ↦ -(∫ x, (η : E → ℝ) x • innerSL ℝ (g k x) v ∂μ)) atTop
      (𝓝 (-(∫ x, (η : E → ℝ) x • innerSL ℝ (G x) v ∂μ))) := by
    rw [← hR G hG]
    exact (((continuous_const.inner continuous_id).continuousAt.tendsto.comp hg_lim).neg).congr
      fun k ↦ congrArg Neg.neg (hR (g k) (hg k))
  exact tendsto_nhds_unique h1 (h2.congr fun k ↦
    ((h k).hasWeakLineDerivOn v).integral_lineDeriv_smul_eq_neg_integral_smul η |>.symm)

private theorem abs_sqrt_sq_add_sq_add_sub_le (ε a₁ b₁ a₂ b₂ : ℝ) :
    |√(a₁ ^ 2 + b₁ ^ 2 + ε ^ 2) - √(a₂ ^ 2 + b₂ ^ 2 + ε ^ 2)| ≤ |a₁ - a₂| + |b₁ - b₂| := by
  have h1 : 0 ≤ a₁ ^ 2 + b₁ ^ 2 + ε ^ 2 := by positivity
  have h2 : 0 ≤ a₂ ^ 2 + b₂ ^ 2 + ε ^ 2 := by positivity
  have hcs : a₁ * a₂ + b₁ * b₂ + ε ^ 2 ≤
      √(a₁ ^ 2 + b₁ ^ 2 + ε ^ 2) * √(a₂ ^ 2 + b₂ ^ 2 + ε ^ 2) := by
    rw [← Real.sqrt_mul h1]; refine Real.le_sqrt_of_sq_le ?_
    nlinarith [sq_nonneg (a₁ * b₂ - a₂ * b₁), sq_nonneg ((a₁ - a₂) * ε),
      sq_nonneg ((b₁ - b₂) * ε)]
  rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs]
  have hs1 := Real.sq_sqrt h1; have hs2 := Real.sq_sqrt h2
  nlinarith [sq_abs (a₁ - a₂), sq_abs (b₁ - b₂),
    mul_nonneg (abs_nonneg (a₁ - a₂)) (abs_nonneg (b₁ - b₂))]

private theorem abs_div_sqrt_sq_add_le_one {ε : ℝ} (p q : ℝ) :
    |p / √(p ^ 2 + q ^ 2 + ε ^ 2)| ≤ 1 := by
  by_cases hr : √(p ^ 2 + q ^ 2 + ε ^ 2) = 0
  · simp [hr]
  · have hrp : 0 < √(p ^ 2 + q ^ 2 + ε ^ 2) := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr)
    rw [abs_div, abs_of_pos hrp, div_le_one hrp]
    exact (Real.sqrt_sq_eq_abs p).symm.le.trans
      (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg q, sq_nonneg ε]))

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [μ.IsAddHaarMeasure] in
private theorem memLp_sqrt_sq_add_sq_add_sub {f g : E → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    MemLp (fun x ↦ √(f x ^ 2 + g x ^ 2 + ε ^ 2) - ε) 2 μ := by
  have hm : AEStronglyMeasurable (fun x ↦ √(f x ^ 2 + g x ^ 2 + ε ^ 2) - ε) μ :=
    ((Real.continuous_sqrt.comp (((continuous_fst.pow 2).add (continuous_snd.pow 2)).add
      continuous_const)).sub continuous_const).comp_aestronglyMeasurable
      (hf.aestronglyMeasurable.prodMk hg.aestronglyMeasurable)
  refine MemLp.of_le (hf.norm.add hg.norm) hm (ae_of_all _ fun x ↦ ?_)
  have h0 := abs_sqrt_sq_add_sq_add_sub_le ε (f x) (g x) 0 0
  simp only [zero_pow two_ne_zero, add_zero, zero_add, Real.sqrt_sq hε, sub_zero] at h0
  rw [Real.norm_eq_abs, Pi.add_apply, Real.norm_of_nonneg (by positivity)]
  simpa only [Real.norm_eq_abs] using h0

private def absGradFun (u : ComplexW12 μ ⊤) (x : E) : E :=
  let r := √(TauCeti.W1p.value u.re x ^ 2 + TauCeti.W1p.value u.im x ^ 2)
  if r = 0 then 0
  else (TauCeti.W1p.value u.re x / r) • ComplexW12.reGrad u x +
    (TauCeti.W1p.value u.im x / r) • ComplexW12.imGrad u x

private def absGradOrthFun (A : E → E) (u : ComplexW12 μ ⊤) (x : E) : E :=
  let r := √(TauCeti.W1p.value u.re x ^ 2 + TauCeti.W1p.value u.im x ^ 2)
  if r = 0 then 0
  else (-(TauCeti.W1p.value u.im x / r)) • magGradRe A u x +
    (TauCeti.W1p.value u.re x / r) • magGradIm A u x

omit [FiniteDimensional ℝ E] in
private theorem magneticGradNormSq_eq_absGrad_add_orth (A : E → E) (u : ComplexW12 μ ⊤)
    {x : E} (hr : √(TauCeti.W1p.value u.re x ^ 2 + TauCeti.W1p.value u.im x ^ 2) ≠ 0) :
    ‖absGradFun u x‖ ^ 2 + ‖absGradOrthFun A u x‖ ^ 2 = magneticGradNormSq A u x := by
  set a := TauCeti.W1p.value u.re x; set b := TauCeti.W1p.value u.im x; set r := √(a ^ 2 + b ^ 2)
  have hr2 : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  have hunit : (a / r) ^ 2 + (b / r) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div, ← hr2, div_self (pow_ne_zero 2 hr)]
  have hrad : absGradFun u x = (a / r) • magGradRe A u x + (b / r) • magGradIm A u x := by
    change (if r = 0 then 0 else
      (a / r) • ComplexW12.reGrad u x + (b / r) • ComplexW12.imGrad u x) = _
    simp only [hr, ↓reduceIte, magGradRe_def, magGradIm_def, ComplexW12.rePart_apply,
      ComplexW12.imPart_apply, smul_add, smul_sub, smul_smul]
    rw [show a / r * b = b / r * a by ring]; abel
  have horth : absGradOrthFun A u x = (-(b / r)) • magGradRe A u x + (a / r) • magGradIm A u x := by
    change (if r = 0 then 0 else (-(b / r)) • magGradRe A u x + (a / r) • magGradIm A u x) = _
    simp only [hr, ↓reduceIte]
  rw [hrad, horth, magneticGradNormSq_def]
  exact rotation_norm_sq hunit (magGradRe A u x) (magGradIm A u x)

omit [FiniteDimensional ℝ E] in
private theorem norm_absGradFun_sq_le (A : E → E) (u : ComplexW12 μ ⊤) (x : E) :
    ‖absGradFun u x‖ ^ 2 ≤ magneticGradNormSq A u x := by
  by_cases hr : √(TauCeti.W1p.value u.re x ^ 2 + TauCeti.W1p.value u.im x ^ 2) = 0
  · simp [absGradFun, hr]
  · linarith [magneticGradNormSq_eq_absGrad_add_orth A u hr, sq_nonneg ‖absGradOrthFun A u x‖]

omit [FiniteDimensional ℝ E] in
private theorem memLp_absVal (u : ComplexW12 μ ⊤) :
    MemLp (fun x ↦ √(TauCeti.W1p.value u.re x ^ 2 + TauCeti.W1p.value u.im x ^ 2)) 2 μ := by
  simpa using memLp_sqrt_sq_add_sq_add_sub (le_refl (0 : ℝ))
    (TauCeti.W1p.memLp_value u.re) (TauCeti.W1p.memLp_value u.im)

omit [FiniteDimensional ℝ E] in
private theorem memLp_absGradFun (u : ComplexW12 μ ⊤) : MemLp (absGradFun u) 2 μ := by
  have ha := TauCeti.W1p.memLp_value u.re; have hb := TauCeti.W1p.memLp_value u.im
  have hg₁ := memLp_of_restrict_top (Lp.memLp (ComplexW12.reGrad u))
  have hg₂ := memLp_of_restrict_top (Lp.memLp (ComplexW12.imGrad u))
  have hrm := (memLp_absVal u).aestronglyMeasurable
  have hGm : AEStronglyMeasurable (absGradFun u) μ := by
    refine ((aesm_div_real ha.aestronglyMeasurable hrm |>.smul hg₁.aestronglyMeasurable).add
      (aesm_div_real hb.aestronglyMeasurable hrm |>.smul hg₂.aestronglyMeasurable)).congr
      (ae_of_all _ fun x ↦ ?_)
    by_cases hr : √(TauCeti.W1p.value u.re x ^ 2 + TauCeti.W1p.value u.im x ^ 2) = 0 <;>
      simp [absGradFun, hr]
  refine MemLp.of_le (hg₁.norm.add hg₂.norm) hGm (ae_of_all _ fun x ↦ ?_)
  have hle := norm_absGradFun_sq_le (0 : E → E) u x
  rw [magneticGradNormSq_def, magGradRe_def, magGradIm_def] at hle
  simp only [Pi.zero_apply, smul_zero, add_zero, sub_zero] at hle
  rw [Pi.add_apply, Real.norm_of_nonneg (by positivity),
    ← sq_le_sq₀ (norm_nonneg _) (by positivity)]
  nlinarith [norm_nonneg (ComplexW12.reGrad u x), norm_nonneg (ComplexW12.imGrad u x)]

private theorem hasWeakFDerivOn_sqrt_eps_testFunction {ε : ℝ} (hε : 0 < ε)
    (φ ψ : 𝓓((⊤ : Opens E), ℝ)) :
    TauCeti.HasWeakFDerivOn μ ⊤ (fun x ↦ √(φ x ^ 2 + ψ x ^ 2 + ε ^ 2) - ε)
      (fun x ↦ innerSL ℝ ((φ x / √(φ x ^ 2 + ψ x ^ 2 + ε ^ 2)) • ∇ (φ : E → ℝ) x +
        (ψ x / √(φ x ^ 2 + ψ x ^ 2 + ε ^ 2)) • ∇ (ψ : E → ℝ) x)) := by
  let g : E → ℝ := fun x ↦ √(φ x ^ 2 + ψ x ^ 2 + ε ^ 2) - ε
  have hpos (x : E) : 0 < φ x ^ 2 + ψ x ^ 2 + ε ^ 2 := by positivity
  have hderiv (x : E) : HasFDerivAt g (innerSL ℝ ((φ x / √(φ x ^ 2 + ψ x ^ 2 + ε ^ 2)) •
      ∇ (φ : E → ℝ) x + (ψ x / √(φ x ^ 2 + ψ x ^ 2 + ε ^ 2)) • ∇ (ψ : E → ℝ) x)) x := by
    have hsq (χ : 𝓓((⊤ : Opens E), ℝ)) :
        HasFDerivAt (fun y ↦ χ y ^ 2) ((2 * χ x) • innerSL ℝ (∇ (χ : E → ℝ) x)) x := by
      have hχ : HasFDerivAt (χ : E → ℝ) (innerSL ℝ (∇ (χ : E → ℝ) x)) x := by
        rw [innerSL_gradient_eq_fderiv]; exact ((χ.contDiff.differentiable (by simp)) x).hasFDerivAt
      simpa [two_mul, add_smul] using hχ.pow 2
    refine ((Real.hasDerivAt_sqrt (hpos x).ne').comp_hasFDerivAt x
      (((hsq φ).add (hsq ψ)).add_const (ε ^ 2)) |>.sub_const ε).congr_fderiv ?_
    ext v; simp only [smul_apply, add_apply, innerSL_apply_apply, map_add, map_smul, smul_eq_mul]
    ring
  have hfderiv : fderiv ℝ g = fun x ↦ innerSL ℝ
      ((φ x / √(φ x ^ 2 + ψ x ^ 2 + ε ^ 2)) • ∇ (φ : E → ℝ) x +
        (ψ x / √(φ x ^ 2 + ψ x ^ 2 + ε ^ 2)) • ∇ (ψ : E → ℝ) x) :=
    funext fun x ↦ (hderiv x).fderiv
  have hcont : Continuous (fderiv ℝ g) := by
    rw [hfderiv]
    have hcr : Continuous (fun x ↦ √(φ x ^ 2 + ψ x ^ 2 + ε ^ 2)) :=
      Real.continuous_sqrt.comp (((φ.continuous.pow 2).add (ψ.continuous.pow 2)).add
        continuous_const)
    exact (innerSL ℝ (E := E)).continuous.comp
      (((φ.continuous.div hcr fun x ↦ (Real.sqrt_pos.2 (hpos x)).ne').smul
        (ContDiff.continuous_gradient (n := 1) (φ.contDiff.of_le (by simp)) one_ne_zero)).add
        ((ψ.continuous.div hcr fun x ↦ (Real.sqrt_pos.2 (hpos x)).ne').smul
          (ContDiff.continuous_gradient (n := 1) (ψ.contDiff.of_le (by simp)) one_ne_zero)))
  rw [← hfderiv]
  exact TauCeti.hasWeakFDerivOn_of_differentiableOn (hcont.locallyIntegrable.locallyIntegrableOn _)
    (fun x _ ↦ (hderiv x).differentiableAt)

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
private theorem tendsto_smul_toLp_of_dominated {r : E → ℝ} {ck : ℕ → E → ℝ} {c : E → ℝ}
    {wk : ℕ → Lp E 2 (μ.restrict (⊤ : Opens E))} {w : Lp E 2 (μ.restrict (⊤ : Opens E))}
    {fk : ℕ → E → E} (hcm : ∀ k, AEStronglyMeasurable (ck k) μ)
    (hcm0 : AEStronglyMeasurable c μ) (hcb : ∀ k x, |ck k x| ≤ 1) (hcb0 : ∀ x, |c x| ≤ 1)
    (hcae : ∀ᵐ x ∂μ, r x ≠ 0 → Tendsto (fun k ↦ ck k x) atTop (𝓝 (c x)))
    (hzero_w : ∀ᵐ x ∂μ, r x = 0 → w x = 0)
    (hwl : Tendsto wk atTop (𝓝 w)) (hfk : ∀ k, (wk k : E → E) =ᵐ[μ] fk k)
    (hfkm : ∀ k, MemLp (fk k) 2 μ) (hAm : ∀ k, MemLp (fun x ↦ ck k x • fk k x) 2 μ)
    (hBm : MemLp (fun x ↦ c x • w x) 2 μ) :
    Tendsto (fun k ↦ (hAm k).toLp _) atTop (𝓝 (hBm.toLp _)) := by
  have hwm := memLp_of_restrict_top (Lp.memLp w)
  refine tendsto_toLp_of_tendsto_integral_sq hAm hBm ?_
  have h1 : Tendsto (fun k ↦ ∫ x, ‖(ck k x - c x) • w x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero E ℝ (μ := μ)]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ 4 * ‖w x‖ ^ 2)
      (fun k ↦ (((hcm k).sub hcm0).smul hwm.aestronglyMeasurable).norm.pow 2)
      (hwm.norm.integrable_sq.const_mul 4) (fun k ↦ ae_of_all _ fun x ↦ ?_) ?_
    · rw [Real.norm_of_nonneg (sq_nonneg _), norm_smul, Real.norm_eq_abs, mul_pow]
      have hle : |ck k x - c x| ≤ 2 := (abs_sub _ _).trans (by linarith [hcb k x, hcb0 x])
      nlinarith [pow_le_pow_left₀ (abs_nonneg _) hle 2, sq_nonneg ‖w x‖]
    · filter_upwards [hcae, hzero_w] with x hx hz
      by_cases hrx : r x = 0
      · simp [hz hrx]
      · simpa [sub_self] using (((hx hrx).sub_const (c x)).smul_const (w x)).norm.pow 2
  refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
    (by simpa using ((tendsto_integral_sq_of_tendsto_Lp hwl hfk).add h1).const_mul 2)
  have hmi1 : Integrable (fun x ↦ ‖fk k x - w x‖ ^ 2) μ := ((hfkm k).sub hwm).norm.integrable_sq
  have hmi2 : Integrable (fun x ↦ ‖(ck k x - c x) • w x‖ ^ 2) μ :=
    (memLp_smul_of_abs_le zero_le_two ((hcm k).sub hcm0)
      (fun x ↦ (abs_sub _ _).trans (by linarith [hcb k x, hcb0 x])) hwm).norm.integrable_sq
  have hle : ∫ x, ‖ck k x • fk k x - c x • w x‖ ^ 2 ∂μ ≤
      ∫ x, 2 * (‖fk k x - w x‖ ^ 2 + ‖(ck k x - c x) • w x‖ ^ 2) ∂μ := by
    refine integral_mono ((hAm k).sub hBm).norm.integrable_sq
      ((hmi1.add hmi2).const_mul 2) fun x ↦ ?_
    have hle' : ‖ck k x • fk k x - c x • w x‖ ≤ ‖fk k x - w x‖ + ‖(ck k x - c x) • w x‖ := by
      rw [show ck k x • fk k x - c x • w x = ck k x • (fk k x - w x) + (ck k x - c x) • w x by
        module]
      refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
      rw [norm_smul, Real.norm_eq_abs]; exact mul_le_of_le_one_left (norm_nonneg _) (hcb k x)
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hle' 2,
      sq_nonneg (‖fk k x - w x‖ - ‖(ck k x - c x) • w x‖)]
  rwa [integral_const_mul, integral_add hmi1 hmi2] at hle

/-- Diagonal smooth-regularization proof of weak differentiability of `|u|` on `⊤`, using
Stampacchia's level-set vanishing (`TauCeti.W1p.gradient_ae_eq_zero_on_level_set`) at `0`. -/
private theorem hasWeakFDerivOn_abs (u : ComplexW12 μ ⊤) :
    TauCeti.HasWeakFDerivOn μ ⊤
      (fun x ↦ √(TauCeti.W1p.value u.re x ^ 2 + TauCeti.W1p.value u.im x ^ 2))
      (fun x ↦ innerSL ℝ (absGradFun u x)) := by
  set a := (TauCeti.W1p.value u.re : E → ℝ); set b := (TauCeti.W1p.value u.im : E → ℝ)
  set r := fun x ↦ √(a x ^ 2 + b x ^ 2)
  have ha_mem : MemLp a 2 μ := TauCeti.W1p.memLp_value u.re
  have hb_mem : MemLp b 2 μ := TauCeti.W1p.memLp_value u.im
  have hg₁_mem := memLp_of_restrict_top (Lp.memLp (ComplexW12.reGrad u))
  have hg₂_mem := memLp_of_restrict_top (Lp.memLp (ComplexW12.imGrad u))
  have hr_mem : MemLp r 2 μ := memLp_absVal u
  have hG_mem : MemLp (absGradFun u) 2 μ := memLp_absGradFun u
  obtain ⟨an, han_mem, han⟩ := mem_closure_iff_seq_limit.1
    (TauCeti.W1p.denseRange_ofTestFunctionₗ_top (mu := μ) (p := 2) ENNReal.ofNat_ne_top u.re)
  obtain ⟨bn, hbn_mem, hbn⟩ := mem_closure_iff_seq_limit.1
    (TauCeti.W1p.denseRange_ofTestFunctionₗ_top (mu := μ) (p := 2) ENNReal.ofNat_ne_top u.im)
  choose φn hφn using han_mem; choose ψn hψn using hbn_mem
  have hva : Tendsto (fun n ↦ TauCeti.W1p.value (an n)) atTop (𝓝 (TauCeti.W1p.value u.re)) :=
    (TauCeti.W1p.value.continuous.tendsto u.re).comp han
  have hvb : Tendsto (fun n ↦ TauCeti.W1p.value (bn n)) atTop (𝓝 (TauCeti.W1p.value u.im)) :=
    (TauCeti.W1p.value.continuous.tendsto u.im).comp hbn
  have hga : Tendsto (fun n ↦ TauCeti.W1p.gradient (an n)) atTop (𝓝 (ComplexW12.reGrad u)) := by
    rw [ComplexW12.reGrad_apply]
    exact (TauCeti.W1p.gradient.continuous.tendsto u.re).comp han
  have hgb : Tendsto (fun n ↦ TauCeti.W1p.gradient (bn n)) atTop (𝓝 (ComplexW12.imGrad u)) := by
    rw [ComplexW12.imGrad_apply]
    exact (TauCeti.W1p.gradient.continuous.tendsto u.im).comp hbn
  obtain ⟨ns, hns, hns_a⟩ := (tendstoInMeasure_of_tendsto_Lp hva).exists_seq_tendsto_ae
  obtain ⟨ms, hms, hms_b⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hvb.comp hns.tendsto_atTop)).exists_seq_tendsto_ae
  set idx : ℕ → ℕ := ns ∘ ms
  have hidx : Tendsto idx atTop atTop := hns.tendsto_atTop.comp hms.tendsto_atTop
  let ε : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have hε_pos (k : ℕ) : 0 < ε k := by positivity
  have hε_lim : Tendsto ε atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hφ_ae (k : ℕ) : (TauCeti.W1p.value (an (idx k)) : E → ℝ) =ᵐ[μ] φn (idx k) := by
    rw [← hφn (idx k)]; exact TauCeti.W1p.value_ofTestFunctionₗ_top_ae (mu := μ) (p := 2) _
  have hψ_ae (k : ℕ) : (TauCeti.W1p.value (bn (idx k)) : E → ℝ) =ᵐ[μ] ψn (idx k) := by
    rw [← hψn (idx k)]; exact TauCeti.W1p.value_ofTestFunctionₗ_top_ae (mu := μ) (p := 2) _
  have hgφ_ae (k : ℕ) :
      (TauCeti.W1p.gradient (an (idx k)) : E → E) =ᵐ[μ] ∇ (φn (idx k) : E → ℝ) := by
    rw [← hφn (idx k)]; exact TauCeti.W1p.gradient_ofTestFunctionₗ_top_ae (mu := μ) (p := 2) _
  have hgψ_ae (k : ℕ) :
      (TauCeti.W1p.gradient (bn (idx k)) : E → E) =ᵐ[μ] ∇ (ψn (idx k) : E → ℝ) := by
    rw [← hψn (idx k)]; exact TauCeti.W1p.gradient_ofTestFunctionₗ_top_ae (mu := μ) (p := 2) _
  have ha_ae : ∀ᵐ x ∂μ, Tendsto (fun k ↦ φn (idx k) x) atTop (𝓝 (a x)) := by
    filter_upwards [(ae_of_ae_restrict_top hns_a).mono fun x hx ↦ hx.comp hms.tendsto_atTop,
      ae_all_iff.2 hφ_ae] with x hx heq; exact hx.congr fun k ↦ heq k
  have hb_ae : ∀ᵐ x ∂μ, Tendsto (fun k ↦ ψn (idx k) x) atTop (𝓝 (b x)) := by
    filter_upwards [ae_of_ae_restrict_top hms_b, ae_all_iff.2 hψ_ae] with x hx heq
    exact hx.congr fun k ↦ heq k
  have htf_mem (χ : 𝓓((⊤ : Opens E), ℝ)) : MemLp (χ : E → ℝ) 2 μ :=
    χ.continuous.memLp_of_hasCompactSupport χ.hasCompactSupport
  have hgtf_mem (χ : 𝓓((⊤ : Opens E), ℝ)) : MemLp (∇ (χ : E → ℝ)) 2 μ :=
    (ContDiff.continuous_gradient (n := 1) (χ.contDiff.of_le (by simp))
      one_ne_zero).memLp_of_hasCompactSupport χ.hasCompactSupport.gradient
  have hφ_mem (k : ℕ) := htf_mem (φn (idx k)); have hψ_mem (k : ℕ) := htf_mem (ψn (idx k))
  have hgφ_mem (k : ℕ) := hgtf_mem (φn (idx k)); have hgψ_mem (k : ℕ) := hgtf_mem (ψn (idx k))
  have hrk_m (k : ℕ) : AEStronglyMeasurable
      (fun x ↦ √(φn (idx k) x ^ 2 + ψn (idx k) x ^ 2 + ε k ^ 2)) μ :=
    (Real.continuous_sqrt.comp (((continuous_fst.pow 2).add (continuous_snd.pow 2)).add
      continuous_const)).comp_aestronglyMeasurable
      ((hφ_mem k).aestronglyMeasurable.prodMk (hψ_mem k).aestronglyMeasurable)
  have hFk_mem (k : ℕ) := memLp_sqrt_sq_add_sq_add_sub (hε_pos k).le (hφ_mem k) (hψ_mem k)
  have hA1 (k : ℕ) := memLp_smul_of_abs_le zero_le_one
    (aesm_div_real (hφ_mem k).aestronglyMeasurable (hrk_m k))
    (fun x ↦ abs_div_sqrt_sq_add_le_one _ _) (hgφ_mem k)
  have hA2 (k : ℕ) := memLp_smul_of_abs_le zero_le_one
    (aesm_div_real (hψ_mem k).aestronglyMeasurable (hrk_m k))
    (fun x ↦ by simpa [add_comm (φn (idx k) x ^ 2)] using
      abs_div_sqrt_sq_add_le_one (ε := ε k) (ψn (idx k) x) (φn (idx k) x)) (hgψ_mem k)
  have hGk_mem (k : ℕ) := (hA1 k).add (hA2 k)
  have hu_lim : Tendsto (fun k ↦ (hFk_mem k).toLp _) atTop (𝓝 (hr_mem.toLp _)) := by
    refine tendsto_toLp_of_tendsto_integral_sq hFk_mem hr_mem ?_
    have hrem_mem (k : ℕ) := (memLp_sqrt_sq_add_sq_add_sub (hε_pos k).le ha_mem hb_mem).sub hr_mem
    have hrem_lim : Tendsto (fun k ↦ ∫ x, ‖(√(a x ^ 2 + b x ^ 2 + ε k ^ 2) - ε k) - r x‖ ^ 2 ∂μ)
        atTop (𝓝 0) := by
      rw [← integral_zero E ℝ (μ := μ)]
      refine tendsto_integral_of_dominated_convergence (fun x ↦ 4 * r x ^ 2)
        (fun k ↦ (hrem_mem k).norm.aestronglyMeasurable.pow 2)
        ((hr_mem.norm.integrable_sq.const_mul 4).congr (ae_of_all _ fun x ↦ by
          simp [Real.norm_eq_abs, sq_abs])) (fun k ↦ ae_of_all _ fun x ↦ ?_)
        (ae_of_all _ fun x ↦ ?_)
      · have h0 : ε k ≤ √(a x ^ 2 + b x ^ 2 + ε k ^ 2) :=
          (Real.sqrt_sq (hε_pos k).le).symm.le.trans
            (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (a x), sq_nonneg (b x)]))
        have hle : √(a x ^ 2 + b x ^ 2 + ε k ^ 2) ≤ r x + ε k :=
          Real.sqrt_le_iff.2 ⟨by positivity, by
            have := Real.sq_sqrt (by positivity : 0 ≤ a x ^ 2 + b x ^ 2)
            nlinarith [Real.sqrt_nonneg (a x ^ 2 + b x ^ 2), hε_pos k]⟩
        rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, sq_abs]
        nlinarith [Real.sqrt_nonneg (a x ^ 2 + b x ^ 2)]
      · have hsq : Tendsto (fun k ↦ √(a x ^ 2 + b x ^ 2 + ε k ^ 2) - ε k) atTop (𝓝 (r x)) := by
          simpa [r] using ((Real.continuous_sqrt.tendsto _).comp
            (by simpa using tendsto_const_nhds.add (hε_lim.pow 2))).sub hε_lim
        simpa [sub_self] using (hsq.sub_const (r x)).norm.pow 2
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
      (by simpa using (((tendsto_integral_sq_of_tendsto_Lp (hva.comp hidx) hφ_ae).add
        (tendsto_integral_sq_of_tendsto_Lp (hvb.comp hidx) hψ_ae)).add hrem_lim).const_mul 3)
    have hI1 : Integrable (fun x ↦ ‖φn (idx k) x - a x‖ ^ 2) μ :=
      ((hφ_mem k).sub ha_mem).norm.integrable_sq
    have hI2 : Integrable (fun x ↦ ‖ψn (idx k) x - b x‖ ^ 2) μ :=
      ((hψ_mem k).sub hb_mem).norm.integrable_sq
    have hI3 : Integrable (fun x ↦ ‖(√(a x ^ 2 + b x ^ 2 + ε k ^ 2) - ε k) - r x‖ ^ 2) μ :=
      (hrem_mem k).norm.integrable_sq
    have hle : ∫ x, ‖(√(φn (idx k) x ^ 2 + ψn (idx k) x ^ 2 + ε k ^ 2) - ε k) - r x‖ ^ 2 ∂μ ≤
        ∫ x, 3 * ((‖φn (idx k) x - a x‖ ^ 2 + ‖ψn (idx k) x - b x‖ ^ 2) +
          ‖(√(a x ^ 2 + b x ^ 2 + ε k ^ 2) - ε k) - r x‖ ^ 2) ∂μ := by
      refine integral_mono ((hFk_mem k).sub hr_mem).norm.integrable_sq
        (((hI1.add hI2).add hI3).const_mul 3) fun x ↦ ?_
      have hlip := abs_sqrt_sq_add_sq_add_sub_le (ε k) (φn (idx k) x) (ψn (idx k) x) (a x) (b x)
      have htri : |√(φn (idx k) x ^ 2 + ψn (idx k) x ^ 2 + ε k ^ 2) - ε k - r x| ≤
          |φn (idx k) x - a x| + |ψn (idx k) x - b x| +
            |√(a x ^ 2 + b x ^ 2 + ε k ^ 2) - ε k - r x| := by
        have h1 := abs_add_le
          (√(φn (idx k) x ^ 2 + ψn (idx k) x ^ 2 + ε k ^ 2) - √(a x ^ 2 + b x ^ 2 + ε k ^ 2))
          (√(a x ^ 2 + b x ^ 2 + ε k ^ 2) - ε k - r x)
        rw [show (√(φn (idx k) x ^ 2 + ψn (idx k) x ^ 2 + ε k ^ 2) - √(a x ^ 2 + b x ^ 2 + ε k ^ 2))
          + (√(a x ^ 2 + b x ^ 2 + ε k ^ 2) - ε k - r x) =
          √(φn (idx k) x ^ 2 + ψn (idx k) x ^ 2 + ε k ^ 2) - ε k - r x by ring] at h1; linarith
      have hsq := pow_le_pow_left₀ (abs_nonneg _) htri 2
      simp only [Real.norm_eq_abs] at hsq ⊢
      nlinarith [sq_nonneg (|φn (idx k) x - a x| - |ψn (idx k) x - b x|),
        sq_nonneg (|φn (idx k) x - a x| - |√(a x ^ 2 + b x ^ 2 + ε k ^ 2) - ε k - r x|),
        sq_nonneg (|ψn (idx k) x - b x| - |√(a x ^ 2 + b x ^ 2 + ε k ^ 2) - ε k - r x|)]
    have hsum : ∫ x, (‖φn (idx k) x - a x‖ ^ 2 + ‖ψn (idx k) x - b x‖ ^ 2) +
        ‖(√(a x ^ 2 + b x ^ 2 + ε k ^ 2) - ε k) - r x‖ ^ 2 ∂μ =
        (∫ x, ‖φn (idx k) x - a x‖ ^ 2 ∂μ + ∫ x, ‖ψn (idx k) x - b x‖ ^ 2 ∂μ) +
        ∫ x, ‖(√(a x ^ 2 + b x ^ 2 + ε k ^ 2) - ε k) - r x‖ ^ 2 ∂μ := by
      have h12 := integral_add hI1 hI2
      have h123 := integral_add (hI1.add hI2) hI3
      simpa only [Pi.add_apply, h12] using h123
    rw [integral_const_mul, hsum] at hle
    simpa only [Real.norm_eq_abs, sq_abs] using hle
  have hr_lim : ∀ᵐ x ∂μ, Tendsto (fun k ↦ √(φn (idx k) x ^ 2 + ψn (idx k) x ^ 2 + ε k ^ 2))
      atTop (𝓝 (r x)) := by
    filter_upwards [ha_ae, hb_ae] with x hx hy
    exact (Real.continuous_sqrt.tendsto _).comp
      (by simpa using ((hx.pow 2).add (hy.pow 2)).add (hε_lim.pow 2))
  have hB1 := memLp_smul_of_abs_le zero_le_one
    (aesm_div_real ha_mem.aestronglyMeasurable hr_mem.aestronglyMeasurable)
    (fun x ↦ by simpa [r] using abs_div_sqrt_sq_add_le_one (ε := 0) (a x) (b x)) hg₁_mem
  have hB2 := memLp_smul_of_abs_le zero_le_one
    (aesm_div_real hb_mem.aestronglyMeasurable hr_mem.aestronglyMeasurable)
    (fun x ↦ by simpa [r, add_comm (a x ^ 2)] using
      abs_div_sqrt_sq_add_le_one (ε := 0) (b x) (a x)) hg₂_mem
  have hg₁_zero : ∀ᵐ x ∂μ, r x = 0 → ComplexW12.reGrad u x = 0 := by
    filter_upwards [ae_of_ae_restrict_top
      (TauCeti.W1p.gradient_ae_eq_zero_on_level_set ENNReal.ofNat_ne_top u.re 0)] with x hx hrx
    have hab0 := (Real.sqrt_eq_zero (by positivity : 0 ≤ a x ^ 2 + b x ^ 2)).1 hrx
    rw [ComplexW12.reGrad_apply]; exact hx (by nlinarith [sq_nonneg (a x), sq_nonneg (b x)])
  have hg₂_zero : ∀ᵐ x ∂μ, r x = 0 → ComplexW12.imGrad u x = 0 := by
    filter_upwards [ae_of_ae_restrict_top
      (TauCeti.W1p.gradient_ae_eq_zero_on_level_set ENNReal.ofNat_ne_top u.im 0)] with x hx hrx
    have hab0 := (Real.sqrt_eq_zero (by positivity : 0 ≤ a x ^ 2 + b x ^ 2)).1 hrx
    rw [ComplexW12.imGrad_apply]; exact hx (by nlinarith [sq_nonneg (a x), sq_nonneg (b x)])
  have hL1 := tendsto_smul_toLp_of_dominated (r := r)
    (fun k ↦ aesm_div_real (hφ_mem k).aestronglyMeasurable (hrk_m k))
    (aesm_div_real ha_mem.aestronglyMeasurable hr_mem.aestronglyMeasurable)
    (fun k x ↦ abs_div_sqrt_sq_add_le_one _ _)
    (fun x ↦ by simpa [r] using abs_div_sqrt_sq_add_le_one (ε := 0) (a x) (b x))
    (by filter_upwards [ha_ae, hr_lim] with x hx hr hrx; exact hx.div hr hrx)
    hg₁_zero (hga.comp hidx) hgφ_ae hgφ_mem hA1 hB1
  have hL2 := tendsto_smul_toLp_of_dominated (r := r)
    (fun k ↦ aesm_div_real (hψ_mem k).aestronglyMeasurable (hrk_m k))
    (aesm_div_real hb_mem.aestronglyMeasurable hr_mem.aestronglyMeasurable)
    (fun k x ↦ by simpa [add_comm (φn (idx k) x ^ 2)] using
      abs_div_sqrt_sq_add_le_one (ε := ε k) (ψn (idx k) x) (φn (idx k) x))
    (fun x ↦ by simpa [r, add_comm (a x ^ 2)] using
      abs_div_sqrt_sq_add_le_one (ε := 0) (b x) (a x))
    (by filter_upwards [hb_ae, hr_lim] with x hx hr hrx; exact hx.div hr hrx)
    hg₂_zero (hgb.comp hidx) hgψ_ae hgψ_mem hA2 hB2
  have hg_lim : Tendsto (fun k ↦ (hGk_mem k).toLp _) atTop (𝓝 (hG_mem.toLp _)) := by
    have h1 (k : ℕ) : (hA1 k).toLp _ + (hA2 k).toLp _ = (hGk_mem k).toLp _ :=
      (MemLp.toLp_add (hA1 k) (hA2 k)).symm
    have h2 : hB1.toLp _ + hB2.toLp _ = hG_mem.toLp _ := by
      rw [← MemLp.toLp_add hB1 hB2]
      refine MemLp.toLp_congr _ _ (ae_of_all _ fun x ↦ ?_)
      by_cases hrx : r x = 0 <;> simp [absGradFun, r, a, b, hrx]
    simpa only [h1, h2] using hL1.add hL2
  exact hasWeakFDerivOn_of_tendsto_L2 hr_mem hG_mem hFk_mem hGk_mem
    (fun k ↦ hasWeakFDerivOn_sqrt_eps_testFunction (hε_pos k) (φn (idx k)) (ψn (idx k)))
    hu_lim hg_lim

/-- The modulus `|u|` of `u : ComplexW12 μ ⊤`, as an element of `TauCeti.W1p μ ⊤ 2`. -/
def absW12 (u : ComplexW12 μ ⊤) : TauCeti.W1p μ ⊤ 2 :=
  have hr : MemLp (fun x ↦ √(TauCeti.W1p.value u.re x ^ 2 + TauCeti.W1p.value u.im x ^ 2)) 2
      (μ.restrict (⊤ : Opens E)) := by simpa using memLp_absVal u
  have hG : MemLp (absGradFun u) 2 (μ.restrict (⊤ : Opens E)) := by simpa using memLp_absGradFun u
  TauCeti.W1p.mk (hr.toLp _) (hG.toLp _)
    (((hasWeakFDerivOn_abs u).congr_ae hr.coeFn_toLp.symm).congr_ae_deriv
      (hG.coeFn_toLp.symm.mono fun x hx ↦ by dsimp only; rw [hx]))

/-- Almost-everywhere evaluation of the `W^{1,2}` modulus `absW12 u`. -/
theorem W1p_value_absW12_ae (u : ComplexW12 μ ⊤) :
    (TauCeti.W1p.value (absW12 u) : E → ℝ) =ᵐ[μ.restrict (⊤ : Opens E)]
      fun x ↦ ‖ComplexW12.toLp u x‖ := by
  have hv : (TauCeti.W1p.value (absW12 u) : E → ℝ) =ᵐ[μ.restrict (⊤ : Opens E)]
      fun x ↦ √(TauCeti.W1p.value u.re x ^ 2 + TauCeti.W1p.value u.im x ^ 2) := by
    rw [absW12, TauCeti.W1p.value_mk]; exact MemLp.coeFn_toLp _
  filter_upwards [hv, ComplexW12.toLp_apply_ae u] with x h1 h2
  rw [h1, h2, ComplexW12.rePart_apply, ComplexW12.imPart_apply, Complex.norm_def,
    Complex.normSq_apply]; simp [pow_two]

@[simp] theorem absW12_zero : absW12 (0 : ComplexW12 μ ⊤) = 0 := by
  refine TauCeti.W1p.ext_value (Lp.ext ?_)
  have h0 : TauCeti.W1p.value (0 : TauCeti.W1p μ ⊤ 2) = 0 := map_zero _
  filter_upwards [W1p_value_absW12_ae (0 : ComplexW12 μ ⊤),
    Lp.coeFn_zero ℂ 2 (μ.restrict (⊤ : Opens E)),
    Lp.coeFn_zero ℝ 2 (μ.restrict (⊤ : Opens E))] with x hx hzc hzr
  rw [hx, h0, map_zero, hzc, hzr, Pi.zero_apply, Pi.zero_apply, norm_zero]

private theorem W1p_gradient_absW12_ae (u : ComplexW12 μ ⊤) :
    (TauCeti.W1p.gradient (absW12 u) : E → E) =ᵐ[μ.restrict (⊤ : Opens E)] absGradFun u := by
  rw [absW12, TauCeti.W1p.gradient_mk]; exact MemLp.coeFn_toLp _

/-- **Pointwise diamagnetic inequality**: `‖∇ |u|‖² ≤ ‖(∇ - i A) u‖²` almost everywhere. -/
theorem diamagnetic_ae (A : E → E) (u : ComplexW12 μ ⊤) :
    ∀ᵐ x ∂μ.restrict (⊤ : Opens E),
      ‖TauCeti.W1p.gradient (absW12 u) x‖ ^ 2 ≤ magneticGradNormSq A u x := by
  filter_upwards [W1p_gradient_absW12_ae u] with x hx; rw [hx]; exact norm_absGradFun_sq_le A u x

/-- **Integrated diamagnetic inequality**: `∫ ‖∇ |u|‖² dμ ≤ magneticEnergy A u`. -/
theorem diamagnetic_integral (A : E → E) (u : ComplexW12 μ ⊤)
    (hA : Integrable (magneticGradNormSq A u) (μ.restrict (⊤ : Opens E))) :
    ∫ x, ‖TauCeti.W1p.gradient (absW12 u) x‖ ^ 2 ∂(μ.restrict (⊤ : Opens E)) ≤
      magneticEnergy A u := by
  rw [magneticEnergy_def]
  exact integral_mono_ae ((Lp.memLp (TauCeti.W1p.gradient (absW12 u))).norm.integrable_sq) hA
    (diamagnetic_ae A u)

/-- **Phase-factorization rigidity under radial orthogonality**: if `u : ComplexW12 μ ⊤` has
almost-everywhere modulus equal to a strictly positive `C¹` function `ρ : E → ℝ`, and a
continuous, bounded, radially orthogonal vector potential `A : E → E` (`⟪x, A x⟫_ℝ = 0`)
achieves diamagnetic equality `magneticEnergy A u = ∫ ‖∇ ρ‖² dμ`, then `A = 0`. -/
theorem eq_zero_of_diamagnetic_eq_of_radial_orth
    (u : ComplexW12 μ ⊤) {ρ : E → ℝ} (hρ_diff : ContDiff ℝ 1 ρ) (hρ_pos : ∀ x, 0 < ρ x)
    (hu_abs : ∀ᵐ x ∂μ.restrict (⊤ : Opens E), ‖ComplexW12.toLp u x‖ = ρ x)
    {A : E → E} (hA_cont : Continuous A) {M : ℝ} (hA_bdd : ∀ x, ‖A x‖ ≤ M)
    (hA_rad : ∀ x, ⟪x, A x⟫_ℝ = 0)
    (heq : magneticEnergy A u = ∫ x, ‖∇ ρ x‖ ^ 2 ∂(μ.restrict (⊤ : Opens E))) :
    A = 0 := by
  set a := (TauCeti.W1p.value u.re : E → ℝ); set b := (TauCeti.W1p.value u.im : E → ℝ)
  set g₁ := (ComplexW12.reGrad u : E → E); set g₂ := (ComplexW12.imGrad u : E → E)
  have hμ : μ.restrict ((⊤ : Opens E) : Set E) = μ := by simp
  have hr_eq : ∀ᵐ x ∂μ.restrict (⊤ : Opens E), √(a x ^ 2 + b x ^ 2) = ρ x := by
    filter_upwards [hu_abs, ComplexW12.toLp_apply_ae u] with x h1 h2
    rw [← h1, h2, ComplexW12.rePart_apply, ComplexW12.imPart_apply, Complex.norm_def,
      Complex.normSq_apply]; simp [a, b, pow_two]
  have hgrad_abs_eq :
      (TauCeti.W1p.gradient (absW12 u) : E → E) =ᵐ[μ.restrict (⊤ : Opens E)] ∇ ρ := by
    have h2 : TauCeti.HasWeakFDerivOn μ ⊤ (TauCeti.W1p.value (absW12 u))
        (fun x ↦ innerSL ℝ (∇ ρ x)) :=
      (TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn (μ := μ) hρ_diff.contDiffOn).congr_ae
        ((W1p_value_absW12_ae u).trans hu_abs).symm
    exact ((TauCeti.W1p.hasWeakFDerivOn (absW12 u)).ae_eq h2).mono fun _ hx ↦ innerSL_inj.1 hx
  have hA_int := integrable_magneticGradNormSq hA_cont.aestronglyMeasurable hA_bdd u
  have hpt_eq : ∀ᵐ x ∂μ.restrict (⊤ : Opens E),
      magneticGradNormSq A u x = ‖TauCeti.W1p.gradient (absW12 u) x‖ ^ 2 := by
    have hint_eq : ∫ x, ‖TauCeti.W1p.gradient (absW12 u) x‖ ^ 2 ∂(μ.restrict (⊤ : Opens E)) =
        ∫ x, ‖∇ ρ x‖ ^ 2 ∂(μ.restrict (⊤ : Opens E)) :=
      integral_congr_ae (hgrad_abs_eq.mono fun _ hx ↦ by dsimp only; rw [hx])
    have hdiff_zero : ∫ x, (magneticGradNormSq A u x -
        ‖TauCeti.W1p.gradient (absW12 u) x‖ ^ 2) ∂(μ.restrict (⊤ : Opens E)) = 0 := by
      rw [integral_sub hA_int ((Lp.memLp (TauCeti.W1p.gradient (absW12 u))).norm.integrable_sq),
        ← magneticEnergy_def, heq, hint_eq, sub_self]
    exact ((integral_eq_zero_iff_of_nonneg_ae
      ((diamagnetic_ae A u).mono fun x hx ↦ sub_nonneg.2 hx)
      (hA_int.sub ((Lp.memLp (TauCeti.W1p.gradient (absW12 u))).norm.integrable_sq))).1
      hdiff_zero).mono fun _ hx ↦ sub_eq_zero.1 hx
  have hg_sol : ∀ᵐ x ∂μ.restrict (⊤ : Opens E),
      TauCeti.W1p.gradient u.re x = (a x / ρ x) • ∇ ρ x - b x • A x ∧
      TauCeti.W1p.gradient u.im x = (b x / ρ x) • ∇ ρ x + a x • A x := by
    filter_upwards [hr_eq, (W1p_gradient_absW12_ae u).symm.trans hgrad_abs_eq,
      W1p_gradient_absW12_ae u, hpt_eq] with x hr hG hgabs hpeq
    have hρne : ρ x ≠ 0 := (hρ_pos x).ne'
    have hr_pos : 0 < √(a x ^ 2 + b x ^ 2) := by rw [hr]; exact hρ_pos x
    have hr2 : a x ^ 2 + b x ^ 2 = ρ x ^ 2 := by
      have := Real.sq_sqrt (by positivity : 0 ≤ a x ^ 2 + b x ^ 2); rw [hr] at this; exact this.symm
    have horth0 : absGradOrthFun A u x = 0 := by
      have hpyth := magneticGradNormSq_eq_absGrad_add_orth A u hr_pos.ne'
      rw [hgabs] at hpeq; exact norm_eq_zero.1 (sq_eq_zero_iff.1 (by linarith))
    have h1' : a x • g₁ x + b x • g₂ x = ρ x • ∇ ρ x := by
      have h1 : (a x / ρ x) • g₁ x + (b x / ρ x) • g₂ x = ∇ ρ x := by
        simpa [absGradFun, hr, hρne, a, b, g₁, g₂] using hG
      simpa only [smul_add, smul_smul, mul_div_cancel₀ _ hρne] using congrArg (fun z ↦ ρ x • z) h1
    have h2' : (-b x) • g₁ x + a x • g₂ x = (ρ x ^ 2) • A x := by
      have h2 : (-(b x / ρ x)) • (g₁ x + b x • A x) + (a x / ρ x) • (g₂ x - a x • A x) = 0 := by
        dsimp only [absGradOrthFun] at horth0
        rw [magGradRe_def, magGradIm_def, ComplexW12.rePart_apply,
          ComplexW12.imPart_apply] at horth0
        simpa [hr, hρne, a, b, g₁, g₂] using horth0
      have h3 := congrArg (fun z ↦ ρ x • z) h2
      simp only [smul_add, smul_sub, smul_smul, smul_zero, mul_neg, mul_div_cancel₀ _ hρne] at h3
      have hc1 : ρ x * (-(b x / ρ x) * b x) = -(b x ^ 2) := by field_simp [hρne]
      have hc2 : ρ x * (a x / ρ x * a x) = a x ^ 2 := by field_simp [hρne]
      rw [hc1, hc2] at h3
      have hsub : (-b x) • g₁ x + a x • g₂ x - (a x ^ 2 + b x ^ 2) • A x = 0 := by rw [← h3]; module
      rw [hr2] at hsub; exact sub_eq_zero.1 hsub
    have hA' := congrArg (fun z ↦ a x • z) h1'; have hB' := congrArg (fun z ↦ b x • z) h2'
    have hC' := congrArg (fun z ↦ b x • z) h1'; have hD' := congrArg (fun z ↦ a x • z) h2'
    simp only [smul_add, smul_smul] at hA' hB' hC' hD'
    have hinv {v P Q : E} {p q : ℝ} (h : (ρ x ^ 2) • v = (p * ρ x) • P + (q * ρ x ^ 2) • Q) :
        v = (p / ρ x) • P + q • Q := by
      have := congrArg (fun z ↦ (ρ x ^ 2)⁻¹ • z) h
      simp only [smul_add, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hρne), one_smul] at this
      rw [this]; congr 1 <;> (congr 1; field_simp [hρne])
    have hg1 : g₁ x = (a x / ρ x) • ∇ ρ x - b x • A x := by
      simpa [sub_eq_add_neg, neg_smul] using hinv (p := a x) (q := -b x)
        (by rw [← hA', show (-b x * ρ x ^ 2) • A x = -((b x * ρ x ^ 2) • A x) by
          rw [neg_mul, neg_smul], ← hB', ← hr2]; module)
    have hg2 : g₂ x = (b x / ρ x) • ∇ ρ x + a x • A x :=
      hinv (p := b x) (q := a x) (by rw [← hC', ← hD', ← hr2]; module)
    exact ⟨by rwa [← ComplexW12.reGrad_apply], by rwa [← ComplexW12.imGrad_apply]⟩
  let ψ : E → ℝ := fun x ↦ (ρ x)⁻¹
  have hψ_diff : ContDiffOn ℝ 1 ψ (⊤ : Opens E) :=
    hρ_diff.contDiffOn.inv fun x _ ↦ (hρ_pos x).ne'
  have hfderiv_ψ (x : E) : fderiv ℝ ψ x = (-(ρ x ^ 2)⁻¹) • innerSL ℝ (∇ ρ x) := by
    have hρx : HasFDerivAt ρ (innerSL ℝ (∇ ρ x)) x := by
      rw [innerSL_gradient_eq_fderiv]; exact (hρ_diff.differentiable one_ne_zero x).hasFDerivAt
    exact ((hasDerivAt_inv (hρ_pos x).ne').comp_hasFDerivAt x hρx).fderiv
  let w₁ : E → ℝ := fun x ↦ ψ x • a x; let w₂ : E → ℝ := fun x ↦ ψ x • b x
  have hw₁_weak : TauCeti.HasWeakFDerivOn μ ⊤ w₁ (fun x ↦ innerSL ℝ (-w₂ x • A x)) := by
    refine ((TauCeti.W1p.hasWeakFDerivOn u.re).contDiffOn_smul_of_ne_zero hψ_diff
      one_ne_zero).congr_ae_deriv ?_
    filter_upwards [hg_sol] with x ⟨hg1, _⟩; ext v
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, hfderiv_ψ,
      innerSL_apply_apply, smul_eq_mul, hg1, inner_sub_left, real_inner_smul_left, w₂, ψ, a]
    have hρne : ρ x ≠ 0 := (hρ_pos x).ne'; field_simp [hρne]; ring
  have hw₂_weak : TauCeti.HasWeakFDerivOn μ ⊤ w₂ (fun x ↦ innerSL ℝ (w₁ x • A x)) := by
    refine ((TauCeti.W1p.hasWeakFDerivOn u.im).contDiffOn_smul_of_ne_zero hψ_diff
      one_ne_zero).congr_ae_deriv ?_
    filter_upwards [hg_sol] with x ⟨_, hg2⟩; ext v
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, hfderiv_ψ,
      innerSL_apply_apply, smul_eq_mul, hg2, inner_add_left, real_inner_smul_left, w₁, ψ, b]
    have hρne : ρ x ≠ 0 := (hρ_pos x).ne'; field_simp [hρne]; ring
  have hw_unit : ∀ᵐ x ∂μ.restrict (⊤ : Opens E), w₁ x ^ 2 + w₂ x ^ 2 = 1 := by
    filter_upwards [hr_eq] with x hr
    have hρne : ρ x ≠ 0 := (hρ_pos x).ne'
    have hr2 : a x ^ 2 + b x ^ 2 = ρ x ^ 2 := by
      have := Real.sq_sqrt (by positivity : 0 ≤ a x ^ 2 + b x ^ 2); rw [hr] at this; exact this.symm
    simp only [w₁, w₂, ψ, smul_eq_mul, mul_pow, ← mul_add, hr2, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero 2 hρne)]
  have hψ_cont : Continuous ψ := continuousOn_univ.1 hψ_diff.continuousOn
  have hw_to_cont (f c : E → ℝ) (hfm : AEStronglyMeasurable f (μ.restrict (⊤ : Opens E)))
      (hcm : AEStronglyMeasurable c (μ.restrict (⊤ : Opens E)))
      (hf1 : ∀ᵐ x ∂μ.restrict (⊤ : Opens E), |f x| ≤ 1)
      (hc1 : ∀ᵐ x ∂μ.restrict (⊤ : Opens E), |c x| ≤ 1)
      (hfw : TauCeti.HasWeakFDerivOn μ ⊤ f (fun x ↦ innerSL ℝ (c x • A x))) :
      ∃ f₀ : E → ℝ, Continuous f₀ ∧ f =ᵐ[μ.restrict (⊤ : Opens E)] f₀ := by
    have hfL : MemLp f ∞ (μ.restrict (⊤ : Opens E)) :=
      memLp_top_of_bound hfm 1 (hf1.mono fun x hx ↦ by rwa [Real.norm_eq_abs])
    have hcL : MemLp (fun x ↦ innerSL ℝ (c x • A x)) ∞ (μ.restrict (⊤ : Opens E)) :=
      memLp_top_of_bound ((innerSL ℝ (E := E)).continuous.comp_aestronglyMeasurable
        (hcm.smul hA_cont.aestronglyMeasurable)) M (hc1.mono fun x hx ↦ by
          rw [innerSL_apply_norm, norm_smul, Real.norm_eq_abs]
          exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans (hA_bdd x))
    obtain ⟨W, hWv, _⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hfL hcL hfw
    exact ⟨TauCeti.MeasureTheory.preciseRepresentative μ (TauCeti.W1p.value W),
      continuousOn_univ.1
        (TauCeti.W1p.continuousOn_preciseRepresentative (ENNReal.natCast_lt_top _) W),
      hWv.symm.trans (TauCeti.W1p.ae_eq_preciseRepresentative W)⟩
  have hw₁_abs : ∀ᵐ x ∂μ.restrict (⊤ : Opens E), |w₁ x| ≤ 1 := hw_unit.mono fun x hx ↦ by
    rw [← sq_le_sq₀ (abs_nonneg _) zero_le_one, sq_abs, one_pow]; nlinarith [sq_nonneg (w₂ x)]
  have hw₂_abs : ∀ᵐ x ∂μ.restrict (⊤ : Opens E), |w₂ x| ≤ 1 := hw_unit.mono fun x hx ↦ by
    rw [← sq_le_sq₀ (abs_nonneg _) zero_le_one, sq_abs, one_pow]; nlinarith [sq_nonneg (w₁ x)]
  obtain ⟨w₁₀, hw₁₀_cont, hw₁_ae⟩ := hw_to_cont w₁ (-w₂)
    (hψ_cont.aestronglyMeasurable.smul (Lp.aestronglyMeasurable _))
    (hψ_cont.aestronglyMeasurable.smul (Lp.aestronglyMeasurable _)).neg
    hw₁_abs (hw₂_abs.mono fun x hx ↦ by simpa using hx) hw₁_weak
  obtain ⟨w₂₀, hw₂₀_cont, hw₂_ae⟩ := hw_to_cont w₂ w₁
    (hψ_cont.aestronglyMeasurable.smul (Lp.aestronglyMeasurable _))
    (hψ_cont.aestronglyMeasurable.smul (Lp.aestronglyMeasurable _))
    hw₂_abs hw₁_abs hw₂_weak
  have hw₀_unit : ∀ x : E, w₁₀ x ^ 2 + w₂₀ x ^ 2 = 1 := by
    have hae : (fun x ↦ w₁₀ x ^ 2 + w₂₀ x ^ 2) =ᵐ[μ] fun _ ↦ (1 : ℝ) := by
      rw [← hμ]; filter_upwards [hw₁_ae, hw₂_ae, hw_unit] with x h1 h2 hu; rw [← h1, ← h2, hu]
    exact fun x ↦ congrFun
      ((((hw₁₀_cont.pow 2).add (hw₂₀_cont.pow 2)).ae_eq_iff_eq μ continuous_const).1 hae) x
  have hw_fderiv {f f₀ c c₀ : E → ℝ} (hf₀ : Continuous f₀) (hc₀ : Continuous c₀)
      (hf_ae : f =ᵐ[μ.restrict (⊤ : Opens E)] f₀) (hc_ae : c =ᵐ[μ.restrict (⊤ : Opens E)] c₀)
      (hw : TauCeti.HasWeakFDerivOn μ ⊤ f (fun x ↦ innerSL ℝ (c x • A x))) (x : E) :
      HasFDerivAt f₀ (innerSL ℝ (c₀ x • A x)) x :=
    ((hw.congr_ae hf_ae).congr_ae_deriv
      (hc_ae.mono fun _ hx ↦ by dsimp only; rw [hx]; rfl)).hasFDerivAt_of_continuousOn
      hf₀.continuousOn ((innerSL ℝ (E := E)).continuous.comp (hc₀.smul hA_cont)).continuousOn
      (mem_univ x)
  have hw₁₀_fderiv := hw_fderiv hw₁₀_cont hw₂₀_cont.neg hw₁_ae
    (hw₂_ae.mono fun _ h ↦ congrArg Neg.neg h) hw₁_weak
  have hw₂₀_fderiv := hw_fderiv hw₂₀_cont hw₁₀_cont hw₂_ae hw₁_ae hw₂_weak
  have hrad_all (x : E) (t : ℝ) : ⟪x, A (t • x)⟫_ℝ = 0 := by
    by_cases ht : t = 0
    · subst ht
      have hcont : Continuous (fun s : ℝ ↦ ⟪x, A (s • x)⟫_ℝ) :=
        continuous_const.inner (hA_cont.comp (continuous_id.smul continuous_const))
      have hne : ∀ᶠ s in 𝓝[≠] (0 : ℝ), ⟪x, A (s • x)⟫_ℝ = 0 := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        have h0 := hA_rad (s • x); rw [real_inner_smul_left] at h0
        exact (mul_eq_zero.1 h0).resolve_left hs
      exact tendsto_nhds_unique (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (tendsto_const_nhds.congr' (hne.mono fun _ h ↦ h.symm))
    · have h0 := hA_rad (t • x); rw [real_inner_smul_left] at h0
      exact (mul_eq_zero.1 h0).resolve_left ht
  have hconst_of_ray {f c : E → ℝ}
      (hf : ∀ x, HasFDerivAt f (innerSL ℝ (c x • A x)) x) (x : E) : f x = f 0 := by
    have hray (t : ℝ) : HasDerivAt (fun s : ℝ ↦ f (s • x)) 0 t := by
      have h1 := (hf (t • x)).comp_hasDerivAt t ((hasDerivAt_id t).smul_const x)
      have h0 : innerSL ℝ (c (t • x) • A (t • x)) ((1 : ℝ) • x) = 0 := by
        rw [one_smul, innerSL_apply_apply, real_inner_smul_left,
          real_inner_comm x (A (t • x)), hrad_all x t, mul_zero]
      rwa [h0] at h1
    have hc := is_const_of_deriv_eq_zero (f := fun s : ℝ ↦ f (s • x))
      (fun t ↦ (hray t).differentiableAt) (fun t ↦ (hray t).deriv) (1 : ℝ) (0 : ℝ)
    simpa only [one_smul, zero_smul] using hc
  funext x
  have h1 : innerSL ℝ (-w₂₀ x • A x) = 0 := (hw₁₀_fderiv x).unique
    ((hasFDerivAt_const (w₁₀ 0) x).congr_of_eventuallyEq
      (Eventually.of_forall (hconst_of_ray hw₁₀_fderiv)))
  have h2 : innerSL ℝ (w₁₀ x • A x) = 0 := (hw₂₀_fderiv x).unique
    ((hasFDerivAt_const (w₂₀ 0) x).congr_of_eventuallyEq
      (Eventually.of_forall (hconst_of_ray hw₂₀_fderiv)))
  rcases smul_eq_zero.1 (innerSL_inj.1 (h2.trans (map_zero _).symm)) with h1z | hAz
  · rcases smul_eq_zero.1 (innerSL_inj.1 (h1.trans (map_zero _).symm)) with h2z | hAz
    · have hunit := hw₀_unit x; rw [h1z, neg_eq_zero.1 h2z] at hunit; norm_num at hunit
    · exact hAz
  · exact hAz

end Diamagnetic

/-! ### Confined Sobolev space `ConfinedW12 E` and compact `L²` embedding -/

/-- The closed complex subspace of `WithLp 2 (ComplexW12 volume ⊤ × Lp ℂ 2 volume)` where the
second component equals `x ↦ ‖x‖ · u(x)` almost everywhere. -/
def confinedW12Submodule (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    Submodule ℂ (WithLp 2 (ComplexW12 (volume : Measure E) ⊤ × Lp ℂ 2 (volume : Measure E))) where
  carrier := {p | ((WithLp.snd p : Lp ℂ 2 (volume : Measure E)) : E → ℂ) =ᵐ[volume]
    fun x ↦ (‖x‖ : ℂ) * ComplexW12.toLp (WithLp.fst p) x}
  zero_mem' := by
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure E),
      aeEq_of_aeEq_restrict_top (Lp.coeFn_zero ℂ 2 ((volume : Measure E).restrict (⊤ : Opens E)))]
      with x h1 h2
    change ((0 : Lp ℂ 2 (volume : Measure E)) : E → ℂ) x =
      (‖x‖ : ℂ) * ComplexW12.toLp (0 : ComplexW12 (volume : Measure E) ⊤) x
    rw [map_zero, h1, h2, Pi.zero_apply, mul_zero]
  add_mem' {p q} hp hq := by
    filter_upwards [hp, hq, Lp.coeFn_add (WithLp.snd p) (WithLp.snd q),
      aeEq_of_aeEq_restrict_top
        (Lp.coeFn_add (ComplexW12.toLp (WithLp.fst p)) (ComplexW12.toLp (WithLp.fst q)))]
      with x hpx hqx ha1 ha2
    change (WithLp.snd p + WithLp.snd q : Lp ℂ 2 (volume : Measure E)) x =
      (‖x‖ : ℂ) * ComplexW12.toLp (WithLp.fst p + WithLp.fst q) x
    rw [map_add, ha1, ha2, Pi.add_apply, Pi.add_apply, hpx, hqx, mul_add]
  smul_mem' c {p} hp := by
    filter_upwards [hp, Lp.coeFn_smul c (WithLp.snd p),
      aeEq_of_aeEq_restrict_top (Lp.coeFn_smul c (ComplexW12.toLp (WithLp.fst p)))]
      with x hpx hs1 hs2
    change (c • WithLp.snd p : Lp ℂ 2 (volume : Measure E)) x =
      (‖x‖ : ℂ) * ComplexW12.toLp (c • WithLp.fst p) x
    rw [map_smul, hs1, hs2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hpx]; ring

/-- The confined complex Hilbert Sobolev space `W^{1,2}(E; ℂ) ∩ L²(E, ‖x‖² dx; ℂ)`. -/
abbrev ConfinedW12 (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :=
  confinedW12Submodule E

section ConfinedW12Section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private def lpTopₗᵢ :
    Lp ℂ 2 ((volume : Measure E).restrict (⊤ : Opens E)) →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure E) where
  toFun f := (memLp_of_restrict_top (Lp.memLp f)).toLp (f : E → ℂ)
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(memLp_of_restrict_top (Lp.memLp (f + g))).coeFn_toLp,
      (memLp_of_restrict_top (Lp.memLp f)).coeFn_toLp,
      (memLp_of_restrict_top (Lp.memLp g)).coeFn_toLp,
      Lp.coeFn_add ((memLp_of_restrict_top (Lp.memLp f)).toLp _)
        ((memLp_of_restrict_top (Lp.memLp g)).toLp _),
      aeEq_of_aeEq_restrict_top (Lp.coeFn_add f g)] with x hfg hf hg ha1 ha2
    rw [hfg, ha1, Pi.add_apply, hf, hg, ha2, Pi.add_apply]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(memLp_of_restrict_top (Lp.memLp (c • f))).coeFn_toLp,
      (memLp_of_restrict_top (Lp.memLp f)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_of_restrict_top (Lp.memLp f)).toLp _),
      aeEq_of_aeEq_restrict_top (Lp.coeFn_smul c f)] with x hcf hf hs1 hs2
    rw [RingHom.id_apply, hcf, hs1, Pi.smul_apply, hf, hs2, Pi.smul_apply]
  norm_map' f := by
    change ‖(memLp_of_restrict_top (Lp.memLp f)).toLp (f : E → ℂ)‖ = ‖f‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Lp.integral_norm_sq_eq_norm_sq,
      ← Lp.integral_norm_sq_eq_norm_sq, setIntegral_top_eq]
    exact integral_congr_ae ((memLp_of_restrict_top (Lp.memLp f)).coeFn_toLp.mono fun x hx ↦ by
      dsimp only; rw [hx])

private theorem coeFn_lpTopₗᵢ (f : Lp ℂ 2 ((volume : Measure E).restrict (⊤ : Opens E))) :
    (lpTopₗᵢ f : E → ℂ) =ᵐ[volume] (f : E → ℂ) :=
  (memLp_of_restrict_top (Lp.memLp f)).coeFn_toLp

@[simp] theorem mem_confinedW12Submodule_iff
    {p : WithLp 2 (ComplexW12 (volume : Measure E) ⊤ × Lp ℂ 2 (volume : Measure E))} :
    p ∈ confinedW12Submodule E ↔
      ((WithLp.snd p : Lp ℂ 2 (volume : Measure E)) : E → ℂ) =ᵐ[volume]
        fun x ↦ (‖x‖ : ℂ) * ComplexW12.toLp (WithLp.fst p) x := Iff.rfl

/-- `confinedW12Submodule E` is closed in `WithLp 2 (ComplexW12 volume ⊤ × Lp ℂ 2 volume)`. -/
theorem isClosed_confinedW12Submodule :
    IsClosed (confinedW12Submodule E :
      Set (WithLp 2 (ComplexW12 (volume : Measure E) ⊤ × Lp ℂ 2 (volume : Measure E)))) := by
  rw [← isSeqClosed_iff_isClosed]; intro pn p hmem hlim
  rw [SetLike.mem_coe, mem_confinedW12Submodule_iff]
  have h1 : Tendsto (fun n ↦ ComplexW12.toLp (WithLp.fst (pn n))) atTop
      (𝓝 (ComplexW12.toLp (WithLp.fst p))) :=
    (ComplexW12.toLp.continuous.comp
      (WithLp.prodContinuousLinearEquiv 2 ℂ _ _).continuous.fst).continuousAt.tendsto.comp hlim
  have h2 : Tendsto (fun n ↦ WithLp.snd (pn n)) atTop (𝓝 (WithLp.snd p)) :=
    (WithLp.prodContinuousLinearEquiv 2 ℂ _ _).continuous.snd.continuousAt.tendsto.comp hlim
  obtain ⟨ns, hns, hns1⟩ := (tendstoInMeasure_of_tendsto_Lp h1).exists_seq_tendsto_ae
  obtain ⟨ms, hms, hms2⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (h2.comp hns.tendsto_atTop)).exists_seq_tendsto_ae
  have hall : ∀ᵐ x ∂(volume : Measure E), ∀ k,
      WithLp.snd (pn (ns (ms k))) x = (‖x‖ : ℂ) * ComplexW12.toLp (WithLp.fst (pn (ns (ms k)))) x :=
    ae_all_iff.2 fun k ↦ mem_confinedW12Submodule_iff.1 (hmem (ns (ms k)))
  filter_upwards [(ae_of_ae_restrict_top hns1).mono fun x hx ↦ hx.comp hms.tendsto_atTop,
    hms2, hall] with x hx1 hx2 hxk
  exact tendsto_nhds_unique hx2 ((hx1.const_mul (‖x‖ : ℂ)).congr fun k ↦ (hxk k).symm)

namespace ConfinedW12

instance : CompleteSpace (ConfinedW12 E) := isClosed_confinedW12Submodule.completeSpace_coe

instance : SecondCountableTopology (ConfinedW12 E) := by
  have _ : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  have _ : SecondCountableTopology
      (WithLp 2 (ComplexW12 (volume : Measure E) ⊤ × Lp ℂ 2 (volume : Measure E))) :=
    (WithLp.prodContinuousLinearEquiv 2 ℂ (ComplexW12 (volume : Measure E) ⊤)
      (Lp ℂ 2 (volume : Measure E))).toHomeomorph.isInducing.secondCountableTopology
  exact Topology.IsInducing.subtypeVal.secondCountableTopology

instance : SeparableSpace (ConfinedW12 E) := inferInstance

/-- Projection `ConfinedW12 E →L[ℂ] ComplexW12 volume ⊤`. -/
def toComplexW12 : ConfinedW12 E →L[ℂ] ComplexW12 (volume : Measure E) ⊤ :=
  (ContinuousLinearMap.fst ℂ _ _).comp
    ((WithLp.prodContinuousLinearEquiv 2 ℂ _ _).toContinuousLinearMap.comp
      (confinedW12Submodule E).subtypeL)

/-- Projection `ConfinedW12 E →L[ℂ] Lp ℂ 2 volume` extracting `x ↦ ‖x‖ · u(x)`. -/
def weightMul : ConfinedW12 E →L[ℂ] Lp ℂ 2 (volume : Measure E) :=
  (ContinuousLinearMap.snd ℂ _ _).comp
    ((WithLp.prodContinuousLinearEquiv 2 ℂ _ _).toContinuousLinearMap.comp
      (confinedW12Submodule E).subtypeL)

/-- The canonical embedding `ConfinedW12 E →L[ℂ] Lp ℂ 2 volume`. -/
def toLp : ConfinedW12 E →L[ℂ] Lp ℂ 2 (volume : Measure E) :=
  lpTopₗᵢ.toContinuousLinearMap.comp (ComplexW12.toLp.comp toComplexW12)

theorem toComplexW12_apply (u : ConfinedW12 E) : toComplexW12 u = WithLp.fst u.val := (rfl)

theorem weightMul_apply (u : ConfinedW12 E) : weightMul u = WithLp.snd u.val := (rfl)

/-- Almost-everywhere identification of `ConfinedW12.toLp u` with
`ComplexW12.toLp (toComplexW12 u)`. -/
theorem toLp_apply_ae (u : ConfinedW12 E) :
    (toLp u : E → ℂ) =ᵐ[volume] (ComplexW12.toLp (toComplexW12 u) : E → ℂ) := coeFn_lpTopₗᵢ _

/-- Almost-everywhere identity `(weightMul u)(x) = ‖x‖ · (toLp u)(x)`. -/
theorem weightMul_ae (u : ConfinedW12 E) :
    (weightMul u : E → ℂ) =ᵐ[volume] fun x ↦ (‖x‖ : ℂ) * toLp u x := by
  filter_upwards [mem_confinedW12Submodule_iff.1 u.property, toLp_apply_ae u] with x h1 h2
  rw [weightMul_apply, h1, h2, toComplexW12_apply]

/-- The squared norm on `ConfinedW12 E` is `‖toComplexW12 u‖² + ‖weightMul u‖²`. -/
theorem norm_sq_eq (u : ConfinedW12 E) : ‖u‖ ^ 2 = ‖toComplexW12 u‖ ^ 2 + ‖weightMul u‖ ^ 2 := by
  simpa [toComplexW12_apply, weightMul_apply] using WithLp.prod_norm_sq_eq_of_L2 u.val

/-- The canonical embedding `ConfinedW12.toLp` is injective. -/
theorem toLp_injective : Function.Injective (toLp (E := E)) := by
  intro u v h
  have h1 : toComplexW12 u = toComplexW12 v := ComplexW12.toLp_injective (lpTopₗᵢ.injective h)
  have h2 : weightMul u = weightMul v := by
    apply Lp.ext; filter_upwards [weightMul_ae u, weightMul_ae v] with x hu hv; rw [hu, hv, h]
  exact Subtype.ext ((WithLp.ext_iff _).2 (Prod.ext h1 h2))

/-- Embed a real test function `φ : 𝓓(⊤, ℝ)` into `ConfinedW12 E`. -/
def ofTestFunction (φ : 𝓓((⊤ : Opens E), ℝ)) : ConfinedW12 E :=
  have hmem : MemLp (fun x ↦ (‖x‖ : ℂ) * (φ x : ℂ)) 2 (volume : Measure E) :=
    ((Complex.continuous_ofReal.comp continuous_norm).mul
      (Complex.continuous_ofReal.comp φ.continuous)).memLp_of_hasCompactSupport
      (φ.hasCompactSupport.comp_left Complex.ofReal_zero |>.mul_left)
  ⟨WithLp.toLp 2 (ComplexW12.ofTestFunction volume ⊤ φ, hmem.toLp _), by
    rw [mem_confinedW12Submodule_iff]
    filter_upwards [hmem.coeFn_toLp, ComplexW12.toLp_ofTestFunction_top_ae (μ := volume) φ]
      with x hm hx; simp only [WithLp.toLp_fst, WithLp.toLp_snd, hm, hx]⟩

@[simp] theorem toComplexW12_ofTestFunction (φ : 𝓓((⊤ : Opens E), ℝ)) :
    toComplexW12 (ofTestFunction φ) = ComplexW12.ofTestFunction volume ⊤ φ := (rfl)

/-- The canonical embedding `ConfinedW12.toLp` has dense range in `Lp ℂ 2 volume`. -/
theorem denseRange_toLp : DenseRange (toLp (E := E)) := by
  change Dense (Set.range (toLp (E := E)))
  rw [← ContinuousLinearMap.coe_coe, ← LinearMap.coe_range,
    Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro f hf
  have hf_top : MemLp (f : E → ℂ) 2 ((volume : Measure E).restrict (⊤ : Opens E)) := by
    simpa [Opens.coe_top, Measure.restrict_univ] using Lp.memLp f
  have hzero := ComplexW12.ae_eq_zero_of_forall_testFunction_inner_eq_zero (f := hf_top.toLp f)
    fun φ ↦ by
      have h0 : ⟪toLp (ofTestFunction φ), f⟫_ℂ = 0 := hf _ ⟨ofTestFunction φ, rfl⟩
      rw [← h0, L2.inner_def, L2.inner_def, setIntegral_top_eq]
      refine integral_congr_ae ?_
      filter_upwards [aeEq_of_aeEq_restrict_top hf_top.coeFn_toLp, toLp_apply_ae (ofTestFunction φ)]
        with x hx1 hx2
      rw [hx1, hx2, toComplexW12_apply, ofTestFunction]; rfl
  apply Lp.ext
  filter_upwards [ae_of_ae_restrict_top hzero, aeEq_of_aeEq_restrict_top hf_top.coeFn_toLp,
    Lp.coeFn_zero ℂ 2 (volume : Measure E)] with x h1 h2 h3
  rw [← h2, h1, h3]; rfl

private def confinedBallOp (n : ℕ) :
    TauCeti.W1p (volume : Measure E) ⊤ 2 →L[ℝ] Lp ℂ 2 (volume : Measure E) :=
  let B : Opens E := ⟨Metric.ball 0 ((n : ℝ) + 1), Metric.isOpen_ball⟩
  let ofRealTop : Lp ℝ 2 ((volume : Measure E).restrict (⊤ : Opens E)) →L[ℝ]
      Lp ℂ 2 (volume : Measure E) :=
    (lpTopₗᵢ.toContinuousLinearMap.restrictScalars ℝ).comp
      (Complex.ofRealCLM.compLpL 2 ((volume : Measure E).restrict (⊤ : Opens E)))
  let ext : Lp ℝ 2 ((volume : Measure E).restrict B) →L[ℝ]
      Lp ℝ 2 ((volume : Measure E).restrict (⊤ : Opens E)) :=
    (TauCeti.extendByZeroLpₗᵢ ℝ (volume : Measure E)
      Metric.isOpen_ball.measurableSet.nullMeasurableSet (subset_univ _)).toContinuousLinearMap
  let valRes : TauCeti.W1p (volume : Measure E) ⊤ 2 →L[ℝ]
      Lp ℝ 2 ((volume : Measure E).restrict B) :=
    (TauCeti.W1p.value (mu := (volume : Measure E)) (Omega := B) (p := 2)).comp
      (TauCeti.W1p.restrictL (le_top : B ≤ ⊤))
  ofRealTop.comp (ext.comp valRes)

private def confinedApprox (n : ℕ) : ConfinedW12 E →L[ℝ] Lp ℂ 2 (volume : Measure E) :=
  let mulI : Lp ℂ 2 (volume : Measure E) →L[ℝ] Lp ℂ 2 (volume : Measure E) :=
    (Complex.I • ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume : Measure E))).restrictScalars ℝ
  let P_re := ComplexW12.rePart.comp ((toComplexW12 (E := E)).restrictScalars ℝ)
  let P_im := ComplexW12.imPart.comp ((toComplexW12 (E := E)).restrictScalars ℝ)
  (confinedBallOp n).comp P_re + mulI.comp ((confinedBallOp n).comp P_im)

private theorem isCompactOperator_confinedBallOp (n : ℕ) :
    IsCompactOperator (confinedBallOp (E := E) n) := by
  let B : Opens E := ⟨Metric.ball 0 ((n : ℝ) + 1), Metric.isOpen_ball⟩
  let ofRealTop : Lp ℝ 2 ((volume : Measure E).restrict (⊤ : Opens E)) →L[ℝ]
      Lp ℂ 2 (volume : Measure E) :=
    (lpTopₗᵢ.toContinuousLinearMap.restrictScalars ℝ).comp
      (Complex.ofRealCLM.compLpL 2 ((volume : Measure E).restrict (⊤ : Opens E)))
  let ext : Lp ℝ 2 ((volume : Measure E).restrict B) →L[ℝ]
      Lp ℝ 2 ((volume : Measure E).restrict (⊤ : Opens E)) :=
    (TauCeti.extendByZeroLpₗᵢ ℝ (volume : Measure E)
      Metric.isOpen_ball.measurableSet.nullMeasurableSet (subset_univ _)).toContinuousLinearMap
  let valRes : TauCeti.W1p (volume : Measure E) ⊤ 2 →L[ℝ]
      Lp ℝ 2 ((volume : Measure E).restrict B) :=
    (TauCeti.W1p.value (mu := (volume : Measure E)) (Omega := B) (p := 2)).comp
      (TauCeti.W1p.restrictL (le_top : B ≤ ⊤))
  have hVc : IsCompact (closure ((B : Opens E) : Set E)) :=
    (isCompact_closedBall (0 : E) ((n : ℝ) + 1)).of_isClosed_subset isClosed_closure
      closure_ball_subset_closedBall
  have hcore : IsCompactOperator valRes :=
    TauCeti.W1p.isCompactOperator_value_restrictL (mu := (volume : Measure E))
      (Omega := ⊤) (V := B) (p := 2) hVc (subset_univ _)
  have h1 : IsCompactOperator (ext.comp valRes) := by
    rw [ContinuousLinearMap.coe_comp]
    exact hcore.clm_comp ext
  have h2 : IsCompactOperator (ofRealTop.comp (ext.comp valRes)) := by
    rw [ContinuousLinearMap.coe_comp]
    exact h1.clm_comp ofRealTop
  exact h2

private theorem confinedBallOp_ae (n : ℕ) (w : TauCeti.W1p (volume : Measure E) ⊤ 2) :
    (confinedBallOp (E := E) n w : E → ℂ) =ᵐ[volume] fun x ↦
      (((Metric.ball (0 : E) ((n : ℝ) + 1)).indicator
        (TauCeti.W1p.value w : E → ℝ) x : ℝ) : ℂ) := by
  let B : Opens E := ⟨Metric.ball 0 ((n : ℝ) + 1), Metric.isOpen_ball⟩
  let valRes : TauCeti.W1p (volume : Measure E) ⊤ 2 →L[ℝ]
      Lp ℝ 2 ((volume : Measure E).restrict B) :=
    (TauCeti.W1p.value (mu := (volume : Measure E)) (Omega := B) (p := 2)).comp
      (TauCeti.W1p.restrictL (le_top : B ≤ ⊤))
  let ext : Lp ℝ 2 ((volume : Measure E).restrict B) →L[ℝ]
      Lp ℝ 2 ((volume : Measure E).restrict (⊤ : Opens E)) :=
    (TauCeti.extendByZeroLpₗᵢ ℝ (volume : Measure E)
      Metric.isOpen_ball.measurableSet.nullMeasurableSet (subset_univ _)).toContinuousLinearMap
  have hres : (valRes w : E → ℝ) =ᵐ[(volume : Measure E).restrict B]
      (TauCeti.W1p.value w : E → ℝ) := by
    simpa [valRes] using TauCeti.W1p.value_restrictL_ae (le_top : B ≤ ⊤) w
  have hind : (ext (valRes w) : E → ℝ) =ᵐ[volume]
      (Metric.ball (0 : E) ((n : ℝ) + 1)).indicator (TauCeti.W1p.value w : E → ℝ) :=
    (aeEq_of_aeEq_restrict_top (TauCeti.coeFn_extendByZeroLpₗᵢ ℝ
      Metric.isOpen_ball.measurableSet.nullMeasurableSet (subset_univ _) (valRes w))).trans
      ((ae_eq_restrict_iff_indicator_ae_eq Metric.isOpen_ball.measurableSet).1 hres)
  have heval : confinedBallOp (E := E) n w =
      lpTopₗᵢ (Complex.ofRealCLM.compLpL 2 _ (ext (valRes w))) := by
    simp only [confinedBallOp, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, valRes, ext, B]
    rfl
  filter_upwards [coeFn_lpTopₗᵢ (Complex.ofRealCLM.compLpL 2 _ (ext (valRes w))),
    aeEq_of_aeEq_restrict_top (Complex.ofRealCLM.coeFn_compLpL (ext (valRes w))), hind]
    with x h1 h2 h3
  rw [heval, h1, h2, h3, Complex.ofRealCLM_apply]

private lemma isCompactOperator_confinedApprox (n : ℕ) :
    IsCompactOperator (confinedApprox (E := E) n) := by
  let mulI : Lp ℂ 2 (volume : Measure E) →L[ℝ] Lp ℂ 2 (volume : Measure E) :=
    (Complex.I • ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume : Measure E))).restrictScalars ℝ
  let P_re := ComplexW12.rePart.comp ((toComplexW12 (E := E)).restrictScalars ℝ)
  let P_im := ComplexW12.imPart.comp ((toComplexW12 (E := E)).restrictScalars ℝ)
  have hre : IsCompactOperator ((confinedBallOp (E := E) n).comp P_re) := by
    rw [ContinuousLinearMap.coe_comp]
    exact (isCompactOperator_confinedBallOp n).comp_clm P_re
  have him1 : IsCompactOperator ((confinedBallOp (E := E) n).comp P_im) := by
    rw [ContinuousLinearMap.coe_comp]
    exact (isCompactOperator_confinedBallOp n).comp_clm P_im
  have him : IsCompactOperator (mulI.comp ((confinedBallOp (E := E) n).comp P_im)) := by
    rw [ContinuousLinearMap.coe_comp]
    exact him1.clm_comp mulI
  rw [show (⇑(confinedApprox (E := E) n) : ConfinedW12 E → Lp ℂ 2 (volume : Measure E)) =
      ⇑((confinedBallOp (E := E) n).comp P_re) +
        ⇑(mulI.comp ((confinedBallOp (E := E) n).comp P_im)) from funext fun _ ↦ rfl]
  exact hre.add him

private lemma confinedApprox_ae (n : ℕ) (u : ConfinedW12 E) :
    (confinedApprox (E := E) n u : E → ℂ) =ᵐ[volume]
      (Metric.ball (0 : E) ((n : ℝ) + 1)).indicator (toLp u : E → ℂ) := by
  have happrox : confinedApprox (E := E) n u =
      confinedBallOp n (toComplexW12 u).re +
        Complex.I • confinedBallOp n (toComplexW12 u).im := by
    simp only [confinedApprox, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', smul_apply,
      ContinuousLinearMap.id_apply, ComplexW12.rePart_apply, ComplexW12.imPart_apply]
  filter_upwards [Lp.coeFn_add (confinedBallOp n (toComplexW12 u).re)
      (Complex.I • confinedBallOp n (toComplexW12 u).im),
    Lp.coeFn_smul Complex.I (confinedBallOp n (toComplexW12 u).im),
    confinedBallOp_ae n (toComplexW12 u).re, confinedBallOp_ae n (toComplexW12 u).im,
    toLp_apply_ae u, ae_of_ae_restrict_top (ComplexW12.toLp_apply_ae (toComplexW12 u))]
    with x hadd hsmul hr hi htl htl2
  rw [happrox, hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hr, hi]
  rw [ComplexW12.rePart_apply, ComplexW12.imPart_apply] at htl2
  by_cases hx : x ∈ Metric.ball (0 : E) ((n : ℝ) + 1) <;> simp [hx, htl, htl2]

private lemma norm_toLp_sub_confinedApprox_le (n : ℕ) :
    ‖(toLp (E := E)).restrictScalars ℝ - confinedApprox (E := E) n‖ ≤ ((n : ℝ) + 1)⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  have hRn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.coe_restrictScalars']
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, inv_pow]
  have hmul : ((n : ℝ) + 1) ^ 2 * ‖toLp u - confinedApprox n u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    have hle : ((n : ℝ) + 1) ^ 2 * ‖toLp u - confinedApprox n u‖ ^ 2 ≤ ‖weightMul u‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq,
        ← integral_const_mul]
      refine integral_mono_ae ((Lp.memLp _).norm.integrable_sq.const_mul _)
        (Lp.memLp _).norm.integrable_sq ?_
      filter_upwards [Lp.coeFn_sub (toLp u) (confinedApprox n u), confinedApprox_ae n u,
        weightMul_ae u] with x hsub hT hw
      rw [hsub, Pi.sub_apply, hT, hw]
      by_cases hx : x ∈ Metric.ball (0 : E) ((n : ℝ) + 1)
      · simp only [indicator_of_mem hx, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero]
        positivity
      · rw [indicator_of_notMem hx, sub_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (norm_nonneg x), mul_pow]
        have hge : (n : ℝ) + 1 ≤ ‖x‖ := by simpa [Metric.mem_ball, dist_zero_right] using hx
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hRn.le hge 2) (sq_nonneg _)
    rw [norm_sq_eq]; linarith [sq_nonneg ‖toComplexW12 u‖]
  have hdiv := div_le_div_of_nonneg_right hmul (pow_nonneg hRn.le 2)
  rw [mul_div_cancel_left₀ _ (pow_ne_zero 2 hRn.ne'), div_eq_inv_mul] at hdiv
  exact hdiv

/-- **Confined Rellich compactness**: `ConfinedW12.toLp : ConfinedW12 E →L[ℂ] L²(E; ℂ)` is a
compact operator. -/
theorem isCompactOperator_toLp : IsCompactOperator (toLp (E := E)) := by
  have htend : Tendsto (confinedApprox (E := E)) atTop (𝓝 ((toLp (E := E)).restrictScalars ℝ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ (norm_sub_rev (confinedApprox (E := E) n) _).le.trans
        (norm_toLp_sub_confinedApprox_le n))
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have hres : IsCompactOperator ((toLp (E := E)).restrictScalars ℝ) :=
    isCompactOperator_of_tendsto htend
      (Eventually.of_forall (isCompactOperator_confinedApprox (E := E)))
  exact hres

end ConfinedW12

end ConfinedW12Section

/-! ### Non-vacuity and sharpness witnesses on `ℝ²` -/

section ConfinedW12Witnesses

/-- Positive witness: there exists a nonzero element `u : ConfinedW12 (EuclideanSpace ℝ (Fin 2))`
with nonzero `L²` image, constructed from a smooth compactly supported bump function on `ℝ²`. -/
theorem exists_nonzero_confinedW12_plane :
    ∃ u : ConfinedW12 (EuclideanSpace ℝ (Fin 2)), u ≠ 0 ∧ ConfinedW12.toLp u ≠ 0 := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ) :=
    ⟨b, b.contDiff, b.hasCompactSupport, subset_univ _⟩
  have hlp : ConfinedW12.toLp (ConfinedW12.ofTestFunction φ) ≠ 0 := by
    intro h0
    have hzero : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))), φ x = 0 := by
      filter_upwards [ConfinedW12.toLp_apply_ae (ConfinedW12.ofTestFunction φ),
        Lp.coeFn_zero ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))),
        ComplexW12.toLp_ofTestFunction_top_ae (μ := volume) φ] with x h1 h2 h3
      rw [h0] at h1
      have hcx : (φ x : ℂ) = 0 := by
        have hx := h2.symm.trans (h1.trans h3)
        simpa [ConfinedW12.toComplexW12_apply, ConfinedW12.ofTestFunction] using hx.symm
      exact Complex.ofReal_eq_zero.1 hcx
    have hall := (φ.continuous.ae_eq_iff_eq volume continuous_const).1 hzero
    have h1 : φ 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
    linarith [congrFun hall 0]
  exact ⟨ConfinedW12.ofTestFunction φ,
    fun h ↦ hlp (by rw [h, ContinuousLinearMap.map_zero]), hlp⟩

instance : Nontrivial (ConfinedW12 (EuclideanSpace ℝ (Fin 2))) :=
  let ⟨u, hu, _⟩ := exists_nonzero_confinedW12_plane; ⟨⟨u, 0, hu⟩⟩

/-- Negative witness: there exists a pair `(u, 0)` outside `confinedW12Submodule` on `ℝ²`,
confirming that the confinement weight constraint is non-vacuous. -/
theorem exists_not_mem_confinedW12Submodule_plane :
    ∃ p : WithLp 2 (ComplexW12 (volume : Measure (EuclideanSpace ℝ (Fin 2))) ⊤ ×
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))),
      p ∉ confinedW12Submodule (EuclideanSpace ℝ (Fin 2)) := by
  obtain ⟨u, _, hlp⟩ := exists_nonzero_confinedW12_plane
  refine ⟨WithLp.toLp 2 (ConfinedW12.toComplexW12 u, 0), fun hmem ↦ hlp ?_⟩
  apply Lp.ext
  have hne0 : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))), x ≠ 0 :=
    ae_iff.2 (by simp)
  filter_upwards [mem_confinedW12Submodule_iff.1 hmem,
    Lp.coeFn_zero ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))),
    ConfinedW12.toLp_apply_ae u, hne0] with x hx h0 htl hne
  rw [WithLp.toLp_snd, h0, Pi.zero_apply, WithLp.toLp_fst] at hx
  have hnorm : ((‖x‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hne)
  rw [htl, h0, Pi.zero_apply]
  exact (mul_eq_zero.1 hx.symm).resolve_left hnorm

end ConfinedW12Witnesses

end MagneticSchrodinger

end

end
