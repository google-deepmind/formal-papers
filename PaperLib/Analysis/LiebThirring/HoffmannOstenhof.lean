module

public import PaperLib.Analysis.LiebThirring.DensityMatrix

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.Analysis.Sobolev.WeakDeriv.Classical
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Hoffmann–Ostenhof Inequality for One-Body Density Matrices

Establishes the two-function Euclidean norm `√(u² + v²)` in `TauCeti.W1p (volume : Measure E) ⊤ 2`,
the Hoffmann–Ostenhof inequality `‖∇ √ρ_γ‖₂² ≤ kineticEnergy γ` for positive trace-class density
matrices `γ : L²(E; ℂ) →L[ℂ] L²(E; ℂ)` with finite kinetic energy, and exact equality attainment
on rank-one projections onto real nonnegative states.

## Main declarations

* `LiebThirring.sqrtSumSqW1p`, `LiebThirring.value_sqrtSumSqW1p_ae`,
  `LiebThirring.gradient_sqrtSumSqW1p_ae`, `LiebThirring.norm_sq_gradient_sqrtSumSqW1p_le_ae`,
  `LiebThirring.norm_gradient_sqrtSumSqW1p_sq_le`: two-function Euclidean norm `√(u² + v²)` in
  `W^{1,2}(E; ℝ)` and its pointwise and `L²` gradient bounds.
* `LiebThirring.finite_sum_hoffmannOstenhof`, `LiebThirring.finite_sum_hoffmannOstenhof_integral`:
  finite-rank complex Hoffmann–Ostenhof inequality.
* `LiebThirring.sqrtOneBodyDensity`, `LiebThirring.value_sqrtOneBodyDensity_ae`,
  `LiebThirring.hoffmannOstenhof`, `LiebThirring.hoffmannOstenhof_integral`,
  `LiebThirring.sq_norm_gradient_sqrtOneBodyDensity_eq_integral`: the Hoffmann–Ostenhof inequality
  `‖∇ √ρ_γ‖₂² ≤ Tr(-Δ γ)`.
* `LiebThirring.hoffmannOstenhof_rankOne`, `LiebThirring.exists_hoffmannOstenhof_eq_pos`:
  rank-one equality attainment for arbitrary nonnegative `u ∈ W^{1,2}(E; ℝ)` and non-vacuity
  witness with `0 ≤ γ ≤ 1` and strictly positive kinetic energy.

## References

* Robert Seiringer, Jan Philip Solovej, *A simple approach to Lieb--Thirring type inequalities*,
  arXiv:2303.04504 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace Topology InnerProductSpace
open scoped ENNReal NNReal InnerProductSpace Distributions Gradient Real

namespace LiebThirring

section Euclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### Measure restriction and `L²` convergence helpers -/

private lemma volume_restrict_top :
    (volume : Measure E).restrict ((⊤ : Opens E) : Set E) = volume := by
  rw [Opens.coe_top, Measure.restrict_univ]

private lemma memLp_of_restrict_top {F : Type*} [NormedAddCommGroup F] {g : E → F}
    (hg : MemLp g 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))) :
    MemLp g 2 (volume : Measure E) := by rwa [volume_restrict_top] at hg

private lemma memLp_restrict_top_of {F : Type*} [NormedAddCommGroup F] {g : E → F}
    (hg : MemLp g 2 (volume : Measure E)) :
    MemLp g 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) := by
  rwa [volume_restrict_top]

private lemma ae_of_restrict_top {P : E → Prop}
    (h : ∀ᵐ x ∂(volume : Measure E).restrict ((⊤ : Opens E) : Set E), P x) :
    ∀ᵐ x ∂(volume : Measure E), P x := by rwa [volume_restrict_top] at h

private lemma ae_restrict_top_of {P : E → Prop} (h : ∀ᵐ x ∂(volume : Measure E), P x) :
    ∀ᵐ x ∂(volume : Measure E).restrict ((⊤ : Opens E) : Set E), P x := by
  rwa [volume_restrict_top]

private lemma setIntegral_top_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} :
    ∫ x in ((⊤ : Opens E) : Set E), f x ∂(volume : Measure E) = ∫ x, f x := by
  rw [Opens.coe_top, setIntegral_univ]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem rotation_norm_sq {α β : ℝ} (h : α ^ 2 + β ^ 2 = 1) (P Q : E) :
    ‖α • P + β • Q‖ ^ 2 + ‖(-β) • P + α • Q‖ ^ 2 = ‖P‖ ^ 2 + ‖Q‖ ^ 2 := by
  rw [norm_add_sq_real, norm_add_sq_real]
  simp only [norm_smul, Real.norm_eq_abs, real_inner_smul_left, real_inner_smul_right,
    mul_pow, sq_abs]
  linear_combination (‖P‖ ^ 2 + ‖Q‖ ^ 2) * h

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

private theorem memLp_smul_of_abs_le {c : E → ℝ} {g : E → E} {C : ℝ} (hC : 0 ≤ C)
    (hc : AEStronglyMeasurable c (volume : Measure E)) (hcb : ∀ x, |c x| ≤ C)
    (hg : MemLp g 2 (volume : Measure E)) :
    MemLp (fun x ↦ c x • g x) 2 (volume : Measure E) :=
  MemLp.of_le (hg.norm.const_mul C) (hc.smul hg.aestronglyMeasurable) (ae_of_all _ fun x ↦ by
    rw [norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (hcb x) (norm_nonneg _))

private theorem tendsto_toLp_of_tendsto_integral_sq {F : Type*} [NormedAddCommGroup F]
    {f : ℕ → E → F} {f₀ : E → F}
    (hf : ∀ k, MemLp (f k) 2 (volume : Measure E)) (hf₀ : MemLp f₀ 2 (volume : Measure E))
    (hlim : Tendsto (fun k ↦ ∫ x, ‖f k x - f₀ x‖ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun k ↦ (hf k).toLp (f k)) atTop (𝓝 (hf₀.toLp f₀)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm (k : ℕ) : ‖(hf k).toLp (f k) - hf₀.toLp f₀‖ = √(∫ x, ‖f k x - f₀ x‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Lp.integral_norm_sq_eq_norm_sq]
    congr 1; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub ((hf k).toLp (f k)) (hf₀.toLp f₀), (hf k).coeFn_toLp,
      hf₀.coeFn_toLp] with x hs h1 h2; rw [hs, Pi.sub_apply, h1, h2]
  simp_rw [hnorm]; simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hlim

private theorem tendsto_integral_sq_of_tendsto_Lp {F : Type*} [NormedAddCommGroup F]
    {wk : ℕ → Lp F 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))}
    {w : Lp F 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))} {fk : ℕ → E → F}
    (hw : Tendsto wk atTop (𝓝 w)) (hfk : ∀ k, (wk k : E → F) =ᵐ[volume] fk k) :
    Tendsto (fun k ↦ ∫ x, ‖fk k x - w x‖ ^ 2) atTop (𝓝 0) := by
  have heq (k : ℕ) : ∫ x, ‖fk k x - w x‖ ^ 2 = ‖wk k - w‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq, setIntegral_top_eq]
    refine integral_congr_ae ?_
    filter_upwards [ae_of_restrict_top (Lp.coeFn_sub (wk k) w), hfk k] with x h1 h2
    rw [h1, Pi.sub_apply, h2]
  simp_rw [heq]; simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hw).pow 2

private theorem hasWeakFDerivOn_of_tendsto_L2_weak {u : ℕ → E → ℝ} {g : ℕ → E → E} {w : E → ℝ}
    {G : E → E} (hw : MemLp w 2 (volume : Measure E)) (hG : MemLp G 2 (volume : Measure E))
    (hu : ∀ k, MemLp (u k) 2 (volume : Measure E))
    (hg : ∀ k, MemLp (g k) 2 (volume : Measure E))
    (h : ∀ k, TauCeti.HasWeakFDerivOn (volume : Measure E) ⊤ (u k) (fun x ↦ innerSL ℝ (g k x)))
    (hu_lim : Tendsto (fun k ↦ (hu k).toLp (u k)) atTop (𝓝 (hw.toLp w)))
    (hg_lim : ∀ htest : Lp E 2 (volume : Measure E),
      Tendsto (fun k ↦ ⟪(hg k).toLp (g k), htest⟫_ℝ) atTop (𝓝 ⟪hG.toLp G, htest⟫_ℝ)) :
    TauCeti.HasWeakFDerivOn (volume : Measure E) ⊤ w (fun x ↦ innerSL ℝ (G x)) := by
  rw [TauCeti.hasWeakFDerivOn_iff]; intro v
  rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
  refine ⟨inferInstance, (hw.locallyIntegrable (by norm_num)).locallyIntegrableOn _,
    (((hG.const_inner (𝕜 := ℝ) v).ae_eq (ae_of_all _ fun x ↦ by
      simp [innerSL_apply_apply, real_inner_comm])).locallyIntegrable
      (by norm_num)).locallyIntegrableOn _, fun η ↦ ?_⟩
  let dη : 𝓓((⊤ : Opens E), ℝ) := TestFunction.lineDerivCLM ℝ v η
  have hdη : MemLp (fun x ↦ lineDeriv ℝ (η : E → ℝ) x v) 2 (volume : Measure E) :=
    (dη.continuous.memLp_of_hasCompactSupport dη.hasCompactSupport
      (μ := (volume : Measure E)) (p := 2)).ae_eq
      (ae_of_all _ fun _ ↦ TestFunction.lineDerivCLM_apply_of_le (k := ⊤) le_top)
  have hηv : MemLp (fun x ↦ (η : E → ℝ) x • v) 2 (volume : Measure E) :=
    (η.continuous.smul continuous_const).memLp_of_hasCompactSupport η.hasCompactSupport.smul_right
  have hL (f : E → ℝ) (hf : MemLp f 2 (volume : Measure E)) :
      ⟪hdη.toLp _, hf.toLp f⟫_ℝ = ∫ x, lineDeriv ℝ (η : E → ℝ) x v • f x := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hdη.coeFn_toLp, hf.coeFn_toLp] with x h1 h2
    rw [h1, h2, RCLike.inner_apply, conj_trivial, smul_eq_mul, mul_comm]
  have hR (k : E → E) (hk : MemLp k 2 (volume : Measure E)) :
      ⟪hk.toLp k, hηv.toLp _⟫_ℝ = ∫ x, (η : E → ℝ) x • innerSL ℝ (k x) v := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hk.coeFn_toLp, hηv.coeFn_toLp] with x h1 h2
    rw [h1, h2, real_inner_smul_right, innerSL_apply_apply, smul_eq_mul]
  have h1 : Tendsto (fun k ↦ ∫ x, lineDeriv ℝ (η : E → ℝ) x v • u k x) atTop
      (𝓝 (∫ x, lineDeriv ℝ (η : E → ℝ) x v • w x)) := by
    rw [← hL w hw]
    exact ((continuous_const.inner continuous_id).continuousAt.tendsto.comp hu_lim).congr
      fun k ↦ hL (u k) (hu k)
  have h2 : Tendsto (fun k ↦ -(∫ x, (η : E → ℝ) x • innerSL ℝ (g k x) v)) atTop
      (𝓝 (-(∫ x, (η : E → ℝ) x • innerSL ℝ (G x) v))) := by
    rw [← hR G hG]
    exact (hg_lim (hηv.toLp _)).neg.congr fun k ↦ congrArg Neg.neg (hR (g k) (hg k))
  exact tendsto_nhds_unique h1 (h2.congr fun k ↦
    ((h k).hasWeakLineDerivOn v).integral_lineDeriv_smul_eq_neg_integral_smul η |>.symm)

/-! ### Two-function Euclidean norm `√(u² + v²)` in `W^{1,2}(E; ℝ)` -/

section SqrtSumSq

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

private theorem memLp_sqrt_sq_add_sq_add_sub {f g : E → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hf : MemLp f 2 (volume : Measure E)) (hg : MemLp g 2 (volume : Measure E)) :
    MemLp (fun x ↦ √(f x ^ 2 + g x ^ 2 + ε ^ 2) - ε) 2 (volume : Measure E) := by
  have hm : AEStronglyMeasurable (fun x ↦ √(f x ^ 2 + g x ^ 2 + ε ^ 2) - ε) volume :=
    ((Real.continuous_sqrt.comp (((continuous_fst.pow 2).add (continuous_snd.pow 2)).add
      continuous_const)).sub continuous_const).comp_aestronglyMeasurable
      (hf.aestronglyMeasurable.prodMk hg.aestronglyMeasurable)
  refine MemLp.of_le (hf.norm.add hg.norm) hm (ae_of_all _ fun x ↦ ?_)
  have h0 := abs_sqrt_sq_add_sq_add_sub_le ε (f x) (g x) 0 0
  simp only [zero_pow two_ne_zero, add_zero, zero_add, Real.sqrt_sq hε, sub_zero] at h0
  rw [Real.norm_eq_abs, Pi.add_apply, Real.norm_of_nonneg (by positivity)]
  simpa only [Real.norm_eq_abs] using h0

private def sqrtSumSqGradFun (u v : TauCeti.W1p (volume : Measure E) ⊤ 2) (x : E) : E :=
  let r := √(TauCeti.W1p.value u x ^ 2 + TauCeti.W1p.value v x ^ 2)
  if r = 0 then 0
  else (TauCeti.W1p.value u x / r) • TauCeti.W1p.gradient u x +
    (TauCeti.W1p.value v x / r) • TauCeti.W1p.gradient v x

private theorem norm_sqrtSumSqGradFun_sq_le (u v : TauCeti.W1p (volume : Measure E) ⊤ 2) (x : E) :
    ‖sqrtSumSqGradFun u v x‖ ^ 2 ≤
      ‖TauCeti.W1p.gradient u x‖ ^ 2 + ‖TauCeti.W1p.gradient v x‖ ^ 2 := by
  set a := TauCeti.W1p.value u x; set b := TauCeti.W1p.value v x; set r := √(a ^ 2 + b ^ 2)
  by_cases hr : r = 0
  · simp only [sqrtSumSqGradFun, a, b, r, hr, ↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    positivity
  · have hr2 : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
    have hunit : (a / r) ^ 2 + (b / r) ^ 2 = 1 := by
      rw [div_pow, div_pow, ← add_div, ← hr2, div_self (pow_ne_zero 2 hr)]
    have hrot := rotation_norm_sq hunit (TauCeti.W1p.gradient u x) (TauCeti.W1p.gradient v x)
    have hgrad : sqrtSumSqGradFun u v x =
        (a / r) • TauCeti.W1p.gradient u x + (b / r) • TauCeti.W1p.gradient v x := by
      simp [sqrtSumSqGradFun, a, b, r, hr]
    rw [hgrad]
    linarith [sq_nonneg ‖(-(b / r)) • TauCeti.W1p.gradient u x +
      (a / r) • TauCeti.W1p.gradient v x‖]

private theorem memLp_sqrtSumSq (u v : TauCeti.W1p (volume : Measure E) ⊤ 2) :
    MemLp (fun x ↦ √(TauCeti.W1p.value u x ^ 2 + TauCeti.W1p.value v x ^ 2)) 2
      (volume : Measure E) := by
  simpa using memLp_sqrt_sq_add_sq_add_sub (le_refl (0 : ℝ))
    (TauCeti.W1p.memLp_value u) (TauCeti.W1p.memLp_value v)

private theorem memLp_sqrtSumSqGradFun (u v : TauCeti.W1p (volume : Measure E) ⊤ 2) :
    MemLp (sqrtSumSqGradFun u v) 2 (volume : Measure E) := by
  have ha := TauCeti.W1p.memLp_value u; have hb := TauCeti.W1p.memLp_value v
  have hg₁ := memLp_of_restrict_top (Lp.memLp (TauCeti.W1p.gradient u))
  have hg₂ := memLp_of_restrict_top (Lp.memLp (TauCeti.W1p.gradient v))
  have hrm := (memLp_sqrtSumSq u v).aestronglyMeasurable
  have hGm : AEStronglyMeasurable (sqrtSumSqGradFun u v) volume := by
    refine ((aesm_div_real ha.aestronglyMeasurable hrm |>.smul hg₁.aestronglyMeasurable).add
      (aesm_div_real hb.aestronglyMeasurable hrm |>.smul hg₂.aestronglyMeasurable)).congr
      (ae_of_all _ fun x ↦ ?_)
    by_cases hr : √(TauCeti.W1p.value u x ^ 2 + TauCeti.W1p.value v x ^ 2) = 0 <;>
      simp [sqrtSumSqGradFun, hr]
  refine MemLp.of_le (hg₁.norm.add hg₂.norm) hGm (ae_of_all _ fun x ↦ ?_)
  have hle := norm_sqrtSumSqGradFun_sq_le u v x
  rw [Pi.add_apply, Real.norm_of_nonneg (by positivity),
    ← sq_le_sq₀ (norm_nonneg _) (by positivity)]
  nlinarith [norm_nonneg (TauCeti.W1p.gradient u x), norm_nonneg (TauCeti.W1p.gradient v x)]

private theorem hasWeakFDerivOn_sqrt_eps_testFunction {ε : ℝ} (hε : 0 < ε)
    (φ ψ : 𝓓((⊤ : Opens E), ℝ)) :
    TauCeti.HasWeakFDerivOn (volume : Measure E) ⊤
      (fun x ↦ √(φ x ^ 2 + ψ x ^ 2 + ε ^ 2) - ε)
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
    ext w; simp only [smul_apply, add_apply, innerSL_apply_apply, map_add, map_smul, smul_eq_mul]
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

private theorem tendsto_smul_toLp_of_dominated {r : E → ℝ} {ck : ℕ → E → ℝ} {c : E → ℝ}
    {wk : ℕ → Lp E 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))}
    {w : Lp E 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))}
    {fk : ℕ → E → E} (hcm : ∀ k, AEStronglyMeasurable (ck k) volume)
    (hcm0 : AEStronglyMeasurable c volume) (hcb : ∀ k x, |ck k x| ≤ 1) (hcb0 : ∀ x, |c x| ≤ 1)
    (hcae : ∀ᵐ x ∂(volume : Measure E), r x ≠ 0 → Tendsto (fun k ↦ ck k x) atTop (𝓝 (c x)))
    (hzero_w : ∀ᵐ x ∂(volume : Measure E), r x = 0 → w x = 0)
    (hwl : Tendsto wk atTop (𝓝 w)) (hfk : ∀ k, (wk k : E → E) =ᵐ[volume] fk k)
    (hfkm : ∀ k, MemLp (fk k) 2 (volume : Measure E))
    (hAm : ∀ k, MemLp (fun x ↦ ck k x • fk k x) 2 (volume : Measure E))
    (hBm : MemLp (fun x ↦ c x • w x) 2 (volume : Measure E)) :
    Tendsto (fun k ↦ (hAm k).toLp _) atTop (𝓝 (hBm.toLp _)) := by
  have hwm := memLp_of_restrict_top (Lp.memLp w)
  refine tendsto_toLp_of_tendsto_integral_sq hAm hBm ?_
  have h1 : Tendsto (fun k ↦ ∫ x, ‖(ck k x - c x) • w x‖ ^ 2) atTop (𝓝 0) := by
    rw [← integral_zero E ℝ (μ := (volume : Measure E))]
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
  have hmi1 : Integrable (fun x ↦ ‖fk k x - w x‖ ^ 2) volume :=
    ((hfkm k).sub hwm).norm.integrable_sq
  have hmi2 : Integrable (fun x ↦ ‖(ck k x - c x) • w x‖ ^ 2) volume :=
    (memLp_smul_of_abs_le zero_le_two ((hcm k).sub hcm0)
      (fun x ↦ (abs_sub _ _).trans (by linarith [hcb k x, hcb0 x])) hwm).norm.integrable_sq
  have hle : ∫ x, ‖ck k x • fk k x - c x • w x‖ ^ 2 ≤
      ∫ x, 2 * (‖fk k x - w x‖ ^ 2 + ‖(ck k x - c x) • w x‖ ^ 2) := by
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

private theorem hasWeakFDerivOn_sqrtSumSq_val_tendsto
    (u v : TauCeti.W1p (volume : Measure E) ⊤ 2) {an bn : ℕ → TauCeti.W1p (volume : Measure E) ⊤ 2}
    {φn ψn : ℕ → 𝓓((⊤ : Opens E), ℝ)} {idx : ℕ → ℕ} {ε : ℕ → ℝ}
    (hφn : ∀ k, TauCeti.W1p.ofTestFunctionₗ (volume : Measure E) ⊤ 2 (φn k) = an k)
    (hψn : ∀ k, TauCeti.W1p.ofTestFunctionₗ (volume : Measure E) ⊤ 2 (ψn k) = bn k)
    (hva : Tendsto (fun n ↦ TauCeti.W1p.value (an n)) atTop (𝓝 (TauCeti.W1p.value u)))
    (hvb : Tendsto (fun n ↦ TauCeti.W1p.value (bn n)) atTop (𝓝 (TauCeti.W1p.value v)))
    (hidx : Tendsto idx atTop atTop) (hε_pos : ∀ k, 0 < ε k) (hε_lim : Tendsto ε atTop (𝓝 0))
    (hr_mem : MemLp (fun x ↦ √(TauCeti.W1p.value u x ^ 2 + TauCeti.W1p.value v x ^ 2)) 2
      (volume : Measure E))
    (hFk_mem : ∀ k, MemLp
      (fun x ↦ √(φn (idx k) x ^ 2 + ψn (idx k) x ^ 2 + ε k ^ 2) - ε k) 2
      (volume : Measure E)) :
    Tendsto (fun k ↦ (hFk_mem k).toLp _) atTop (𝓝 (hr_mem.toLp _)) := by
  set a := (TauCeti.W1p.value u : E → ℝ); set b := (TauCeti.W1p.value v : E → ℝ)
  set r := fun x ↦ √(a x ^ 2 + b x ^ 2)
  have ha_mem : MemLp a 2 (volume : Measure E) := TauCeti.W1p.memLp_value u
  have hb_mem : MemLp b 2 (volume : Measure E) := TauCeti.W1p.memLp_value v
  have hφ_ae (k : ℕ) : (TauCeti.W1p.value (an (idx k)) : E → ℝ) =ᵐ[volume] φn (idx k) := by
    rw [← hφn (idx k)]
    exact TauCeti.W1p.value_ofTestFunctionₗ_top_ae (mu := (volume : Measure E)) (p := 2) _
  have hψ_ae (k : ℕ) : (TauCeti.W1p.value (bn (idx k)) : E → ℝ) =ᵐ[volume] ψn (idx k) := by
    rw [← hψn (idx k)]
    exact TauCeti.W1p.value_ofTestFunctionₗ_top_ae (mu := (volume : Measure E)) (p := 2) _
  have htf_mem (χ : 𝓓((⊤ : Opens E), ℝ)) : MemLp (χ : E → ℝ) 2 (volume : Measure E) :=
    χ.continuous.memLp_of_hasCompactSupport χ.hasCompactSupport
  have hφ_mem (k : ℕ) := htf_mem (φn (idx k)); have hψ_mem (k : ℕ) := htf_mem (ψn (idx k))
  refine tendsto_toLp_of_tendsto_integral_sq hFk_mem hr_mem ?_
  have hrem_mem (k : ℕ) := (memLp_sqrt_sq_add_sq_add_sub (hε_pos k).le ha_mem hb_mem).sub hr_mem
  have hrem_lim : Tendsto (fun k ↦ ∫ x, ‖(√(a x ^ 2 + b x ^ 2 + ε k ^ 2) - ε k) - r x‖ ^ 2)
      atTop (𝓝 0) := by
    rw [← integral_zero E ℝ (μ := (volume : Measure E))]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ 4 * r x ^ 2)
      (fun k ↦ (hrem_mem k).norm.aestronglyMeasurable.pow 2)
      ((hr_mem.norm.integrable_sq.const_mul 4).congr (ae_of_all _ fun x ↦ by
        simp [Real.norm_eq_abs, sq_abs])) (fun k ↦ ae_of_all _ fun x ↦ ?_)
      (ae_of_all _ fun x ↦ ?_)
    · have h0 : ε k ≤ √(a x ^ 2 + b x ^ 2 + ε k ^ 2) :=
        (Real.sqrt_sq (hε_pos k).le).symm.le.trans
          (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (a x), sq_nonneg (b x)]))
      have hle : √(a x ^ 2 + b x ^ 2 + ε k ^ 2) ≤ r x + ε k :=
        Real.sqrt_le_iff.2 ⟨add_nonneg (Real.sqrt_nonneg _) (hε_pos k).le, by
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
  have hI1 : Integrable (fun x ↦ ‖φn (idx k) x - a x‖ ^ 2) volume :=
    ((hφ_mem k).sub ha_mem).norm.integrable_sq
  have hI2 : Integrable (fun x ↦ ‖ψn (idx k) x - b x‖ ^ 2) volume :=
    ((hψ_mem k).sub hb_mem).norm.integrable_sq
  have hI3 : Integrable (fun x ↦ ‖(√(a x ^ 2 + b x ^ 2 + ε k ^ 2) - ε k) - r x‖ ^ 2) volume :=
    (hrem_mem k).norm.integrable_sq
  have hle : ∫ x, ‖(√(φn (idx k) x ^ 2 + ψn (idx k) x ^ 2 + ε k ^ 2) - ε k) - r x‖ ^ 2 ≤
      ∫ x, 3 * ((‖φn (idx k) x - a x‖ ^ 2 + ‖ψn (idx k) x - b x‖ ^ 2) +
        ‖(√(a x ^ 2 + b x ^ 2 + ε k ^ 2) - ε k) - r x‖ ^ 2) := by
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
      ‖(√(a x ^ 2 + b x ^ 2 + ε k ^ 2) - ε k) - r x‖ ^ 2 =
      ((∫ x, ‖φn (idx k) x - a x‖ ^ 2) + ∫ x, ‖ψn (idx k) x - b x‖ ^ 2) +
      ∫ x, ‖(√(a x ^ 2 + b x ^ 2 + ε k ^ 2) - ε k) - r x‖ ^ 2 := by
    have h12 := integral_add hI1 hI2
    have h123 := integral_add (hI1.add hI2) hI3
    simpa only [Pi.add_apply, h12] using h123
  rw [integral_const_mul, hsum] at hle
  simpa only [Real.norm_eq_abs, sq_abs, a, b] using hle

private theorem hasWeakFDerivOn_sqrtSumSq (u v : TauCeti.W1p (volume : Measure E) ⊤ 2) :
    TauCeti.HasWeakFDerivOn (volume : Measure E) ⊤
      (fun x ↦ √(TauCeti.W1p.value u x ^ 2 + TauCeti.W1p.value v x ^ 2))
      (fun x ↦ innerSL ℝ (sqrtSumSqGradFun u v x)) := by
  set a := (TauCeti.W1p.value u : E → ℝ); set b := (TauCeti.W1p.value v : E → ℝ)
  set r := fun x ↦ √(a x ^ 2 + b x ^ 2)
  have ha_mem : MemLp a 2 (volume : Measure E) := TauCeti.W1p.memLp_value u
  have hb_mem : MemLp b 2 (volume : Measure E) := TauCeti.W1p.memLp_value v
  have hg₁_mem := memLp_of_restrict_top (Lp.memLp (TauCeti.W1p.gradient u))
  have hg₂_mem := memLp_of_restrict_top (Lp.memLp (TauCeti.W1p.gradient v))
  have hr_mem : MemLp r 2 (volume : Measure E) := memLp_sqrtSumSq u v
  have hG_mem : MemLp (sqrtSumSqGradFun u v) 2 (volume : Measure E) := memLp_sqrtSumSqGradFun u v
  obtain ⟨an, han_mem, han⟩ := mem_closure_iff_seq_limit.1
    (TauCeti.W1p.denseRange_ofTestFunctionₗ_top (mu := (volume : Measure E)) (p := 2)
      ENNReal.ofNat_ne_top u)
  obtain ⟨bn, hbn_mem, hbn⟩ := mem_closure_iff_seq_limit.1
    (TauCeti.W1p.denseRange_ofTestFunctionₗ_top (mu := (volume : Measure E)) (p := 2)
      ENNReal.ofNat_ne_top v)
  choose φn hφn using han_mem; choose ψn hψn using hbn_mem
  have hva : Tendsto (fun n ↦ TauCeti.W1p.value (an n)) atTop (𝓝 (TauCeti.W1p.value u)) :=
    (TauCeti.W1p.value.continuous.tendsto u).comp han
  have hvb : Tendsto (fun n ↦ TauCeti.W1p.value (bn n)) atTop (𝓝 (TauCeti.W1p.value v)) :=
    (TauCeti.W1p.value.continuous.tendsto v).comp hbn
  have hga : Tendsto (fun n ↦ TauCeti.W1p.gradient (an n)) atTop (𝓝 (TauCeti.W1p.gradient u)) :=
    (TauCeti.W1p.gradient.continuous.tendsto u).comp han
  have hgb : Tendsto (fun n ↦ TauCeti.W1p.gradient (bn n)) atTop (𝓝 (TauCeti.W1p.gradient v)) :=
    (TauCeti.W1p.gradient.continuous.tendsto v).comp hbn
  obtain ⟨ns, hns, hns_a⟩ := (tendstoInMeasure_of_tendsto_Lp hva).exists_seq_tendsto_ae
  obtain ⟨ms, hms, hms_b⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hvb.comp hns.tendsto_atTop)).exists_seq_tendsto_ae
  set idx : ℕ → ℕ := ns ∘ ms
  have hidx : Tendsto idx atTop atTop := hns.tendsto_atTop.comp hms.tendsto_atTop
  let ε : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have hε_pos (k : ℕ) : 0 < ε k := by positivity
  have hε_lim : Tendsto ε atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hφ_ae (k : ℕ) : (TauCeti.W1p.value (an (idx k)) : E → ℝ) =ᵐ[volume] φn (idx k) := by
    rw [← hφn (idx k)]
    exact TauCeti.W1p.value_ofTestFunctionₗ_top_ae (mu := (volume : Measure E)) (p := 2) _
  have hψ_ae (k : ℕ) : (TauCeti.W1p.value (bn (idx k)) : E → ℝ) =ᵐ[volume] ψn (idx k) := by
    rw [← hψn (idx k)]
    exact TauCeti.W1p.value_ofTestFunctionₗ_top_ae (mu := (volume : Measure E)) (p := 2) _
  have hgφ_ae (k : ℕ) :
      (TauCeti.W1p.gradient (an (idx k)) : E → E) =ᵐ[volume] ∇ (φn (idx k) : E → ℝ) := by
    rw [← hφn (idx k)]
    exact TauCeti.W1p.gradient_ofTestFunctionₗ_top_ae (mu := (volume : Measure E)) (p := 2) _
  have hgψ_ae (k : ℕ) :
      (TauCeti.W1p.gradient (bn (idx k)) : E → E) =ᵐ[volume] ∇ (ψn (idx k) : E → ℝ) := by
    rw [← hψn (idx k)]
    exact TauCeti.W1p.gradient_ofTestFunctionₗ_top_ae (mu := (volume : Measure E)) (p := 2) _
  have ha_ae : ∀ᵐ x ∂(volume : Measure E), Tendsto (fun k ↦ φn (idx k) x) atTop (𝓝 (a x)) := by
    filter_upwards [(ae_of_restrict_top hns_a).mono fun x hx ↦ hx.comp hms.tendsto_atTop,
      ae_all_iff.2 hφ_ae] with x hx heq; exact hx.congr fun k ↦ heq k
  have hb_ae : ∀ᵐ x ∂(volume : Measure E), Tendsto (fun k ↦ ψn (idx k) x) atTop (𝓝 (b x)) := by
    filter_upwards [ae_of_restrict_top hms_b, ae_all_iff.2 hψ_ae] with x hx heq
    exact hx.congr fun k ↦ heq k
  have htf_mem (χ : 𝓓((⊤ : Opens E), ℝ)) : MemLp (χ : E → ℝ) 2 (volume : Measure E) :=
    χ.continuous.memLp_of_hasCompactSupport χ.hasCompactSupport
  have hgtf_mem (χ : 𝓓((⊤ : Opens E), ℝ)) : MemLp (∇ (χ : E → ℝ)) 2 (volume : Measure E) :=
    (ContDiff.continuous_gradient (n := 1) (χ.contDiff.of_le (by simp))
      one_ne_zero).memLp_of_hasCompactSupport χ.hasCompactSupport.gradient
  have hφ_mem (k : ℕ) := htf_mem (φn (idx k)); have hψ_mem (k : ℕ) := htf_mem (ψn (idx k))
  have hgφ_mem (k : ℕ) := hgtf_mem (φn (idx k)); have hgψ_mem (k : ℕ) := hgtf_mem (ψn (idx k))
  have hrk_m (k : ℕ) : AEStronglyMeasurable
      (fun x ↦ √(φn (idx k) x ^ 2 + ψn (idx k) x ^ 2 + ε k ^ 2)) volume :=
    (Real.continuous_sqrt.comp (((continuous_fst.pow 2).add (continuous_snd.pow 2)).add
      continuous_const)).comp_aestronglyMeasurable
      ((hφ_mem k).aestronglyMeasurable.prodMk (hψ_mem k).aestronglyMeasurable)
  have hFk_mem (k : ℕ) :
      MemLp (fun x ↦ √(φn (idx k) x ^ 2 + ψn (idx k) x ^ 2 + ε k ^ 2) - ε k) 2
        (volume : Measure E) :=
    memLp_sqrt_sq_add_sq_add_sub (hε_pos k).le (hφ_mem k) (hψ_mem k)
  have hA1 (k : ℕ) := memLp_smul_of_abs_le zero_le_one
    (aesm_div_real (hφ_mem k).aestronglyMeasurable (hrk_m k))
    (fun x ↦ abs_div_sqrt_sq_add_le_one _ _) (hgφ_mem k)
  have hA2 (k : ℕ) := memLp_smul_of_abs_le zero_le_one
    (aesm_div_real (hψ_mem k).aestronglyMeasurable (hrk_m k))
    (fun x ↦ by simpa [add_comm (φn (idx k) x ^ 2)] using
      abs_div_sqrt_sq_add_le_one (ε := ε k) (ψn (idx k) x) (φn (idx k) x)) (hgψ_mem k)
  have hGk_mem (k : ℕ) := (hA1 k).add (hA2 k)
  have hu_lim := hasWeakFDerivOn_sqrtSumSq_val_tendsto u v hφn hψn hva hvb hidx hε_pos hε_lim
    hr_mem hFk_mem
  have hr_lim : ∀ᵐ x ∂(volume : Measure E),
      Tendsto (fun k ↦ √(φn (idx k) x ^ 2 + ψn (idx k) x ^ 2 + ε k ^ 2)) atTop (𝓝 (r x)) := by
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
  have hg₁_zero : ∀ᵐ x ∂(volume : Measure E), r x = 0 → TauCeti.W1p.gradient u x = 0 := by
    filter_upwards [ae_of_restrict_top
      (TauCeti.W1p.gradient_ae_eq_zero_on_level_set ENNReal.ofNat_ne_top u 0)] with x hx hrx
    have hab0 := (Real.sqrt_eq_zero (by positivity : 0 ≤ a x ^ 2 + b x ^ 2)).1 hrx
    exact hx (by nlinarith [sq_nonneg (a x), sq_nonneg (b x)])
  have hg₂_zero : ∀ᵐ x ∂(volume : Measure E), r x = 0 → TauCeti.W1p.gradient v x = 0 := by
    filter_upwards [ae_of_restrict_top
      (TauCeti.W1p.gradient_ae_eq_zero_on_level_set ENNReal.ofNat_ne_top v 0)] with x hx hrx
    have hab0 := (Real.sqrt_eq_zero (by positivity : 0 ≤ a x ^ 2 + b x ^ 2)).1 hrx
    exact hx (by nlinarith [sq_nonneg (a x), sq_nonneg (b x)])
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
      by_cases hrx : r x = 0 <;> simp [sqrtSumSqGradFun, r, a, b, hrx]
    simpa only [h1, h2] using hL1.add hL2
  exact hasWeakFDerivOn_of_tendsto_L2_weak hr_mem hG_mem hFk_mem hGk_mem
    (fun k ↦ hasWeakFDerivOn_sqrt_eps_testFunction (hε_pos k) (φn (idx k)) (ψn (idx k)))
    hu_lim fun htest ↦ (continuous_id.inner continuous_const).continuousAt.tendsto.comp hg_lim

/-- The two-function Euclidean norm `x ↦ √(u(x)² + v(x)²)` of `u, v ∈ W^{1,2}(E; ℝ)`, as an
element of `TauCeti.W1p (volume : Measure E) ⊤ 2`. -/
def sqrtSumSqW1p (u v : TauCeti.W1p (volume : Measure E) ⊤ 2) :
    TauCeti.W1p (volume : Measure E) ⊤ 2 :=
  have hr : MemLp (fun x ↦ √(TauCeti.W1p.value u x ^ 2 + TauCeti.W1p.value v x ^ 2)) 2
      ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) :=
    memLp_restrict_top_of (memLp_sqrtSumSq u v)
  have hG : MemLp (sqrtSumSqGradFun u v) 2
      ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) :=
    memLp_restrict_top_of (memLp_sqrtSumSqGradFun u v)
  TauCeti.W1p.mk (hr.toLp _) (hG.toLp _)
    (((hasWeakFDerivOn_sqrtSumSq u v).congr_ae hr.coeFn_toLp.symm).congr_ae_deriv
      (hG.coeFn_toLp.symm.mono fun x hx ↦
        show innerSL ℝ (sqrtSumSqGradFun u v x) = innerSL ℝ (hG.toLp _ x) by rw [hx]))

/-- Almost-everywhere evaluation of `sqrtSumSqW1p u v`. -/
theorem value_sqrtSumSqW1p_ae (u v : TauCeti.W1p (volume : Measure E) ⊤ 2) :
    (TauCeti.W1p.value (sqrtSumSqW1p u v) : E → ℝ) =ᵐ[volume]
      fun x ↦ Real.sqrt (TauCeti.W1p.value u x ^ 2 + TauCeti.W1p.value v x ^ 2) := by
  rw [sqrtSumSqW1p, TauCeti.W1p.value_mk]
  exact ae_of_restrict_top (MemLp.coeFn_toLp _)

/-- Almost-everywhere weak-gradient formula for `sqrtSumSqW1p u v`. -/
theorem gradient_sqrtSumSqW1p_ae (u v : TauCeti.W1p (volume : Measure E) ⊤ 2) :
    ∀ᵐ x ∂(volume : Measure E),
      TauCeti.W1p.gradient (sqrtSumSqW1p u v) x =
        let r := Real.sqrt (TauCeti.W1p.value u x ^ 2 + TauCeti.W1p.value v x ^ 2)
        if r = 0 then 0
        else (TauCeti.W1p.value u x / r) • TauCeti.W1p.gradient u x +
          (TauCeti.W1p.value v x / r) • TauCeti.W1p.gradient v x := by
  rw [sqrtSumSqW1p, TauCeti.W1p.gradient_mk]
  exact ae_of_restrict_top (MemLp.coeFn_toLp _)

/-- Pointwise gradient bound `‖∇ √(u² + v²)‖² ≤ ‖∇u‖² + ‖∇v‖²` almost everywhere. -/
theorem norm_sq_gradient_sqrtSumSqW1p_le_ae (u v : TauCeti.W1p (volume : Measure E) ⊤ 2) :
    ∀ᵐ x ∂(volume : Measure E),
      ‖TauCeti.W1p.gradient (sqrtSumSqW1p u v) x‖ ^ 2 ≤
        ‖TauCeti.W1p.gradient u x‖ ^ 2 + ‖TauCeti.W1p.gradient v x‖ ^ 2 := by
  filter_upwards [gradient_sqrtSumSqW1p_ae u v] with x hx
  rw [hx]
  exact norm_sqrtSumSqGradFun_sq_le u v x

/-- Global `L²` gradient bound `‖∇ √(u² + v²)‖₂² ≤ ‖∇u‖₂² + ‖∇v‖₂²`. -/
theorem norm_gradient_sqrtSumSqW1p_sq_le (u v : TauCeti.W1p (volume : Measure E) ⊤ 2) :
    ‖TauCeti.W1p.gradient (sqrtSumSqW1p u v)‖ ^ 2 ≤
      ‖TauCeti.W1p.gradient u‖ ^ 2 + ‖TauCeti.W1p.gradient v‖ ^ 2 := by
  have hint (w : TauCeti.W1p (volume : Measure E) ⊤ 2) :
      Integrable (fun x : E ↦ ‖TauCeti.W1p.gradient w x‖ ^ 2) volume := by
    simpa only [volume_restrict_top] using
      (memLp_two_iff_integrable_sq_norm (Lp.memLp (TauCeti.W1p.gradient w)).aestronglyMeasurable).mp
        (Lp.memLp (TauCeti.W1p.gradient w))
  have heq (w : TauCeti.W1p (volume : Measure E) ⊤ 2) :
      ∫ x : E, ‖TauCeti.W1p.gradient w x‖ ^ 2 = ‖TauCeti.W1p.gradient w‖ ^ 2 := by
    rw [← setIntegral_top_eq]; exact TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq w
  rw [← heq (sqrtSumSqW1p u v), ← heq u, ← heq v, ← integral_add (hint u) (hint v)]
  exact integral_mono_ae (hint (sqrtSumSqW1p u v)) ((hint u).add (hint v))
    (norm_sq_gradient_sqrtSumSqW1p_le_ae u v)

/-- `sqrtSumSqW1p 0 0 = 0`. -/
@[simp]
theorem sqrtSumSqW1p_zero_zero :
    sqrtSumSqW1p (0 : TauCeti.W1p (volume : Measure E) ⊤ 2) 0 = 0 := by
  refine TauCeti.W1p.ext_value (Lp.ext (ae_restrict_top_of ?_))
  have h0 : (TauCeti.W1p.value (0 : TauCeti.W1p (volume : Measure E) ⊤ 2) : E → ℝ)
      =ᵐ[volume] 0 := by
    rw [map_zero]
    exact ae_of_restrict_top (Lp.coeFn_zero ℝ 2 _)
  filter_upwards [value_sqrtSumSqW1p_ae (0 : TauCeti.W1p (volume : Measure E) ⊤ 2) 0, h0]
    with x hx hzr
  rw [hx, hzr, Pi.zero_apply]; simp

/-- Symmetry of `sqrtSumSqW1p`. -/
theorem sqrtSumSqW1p_comm (u v : TauCeti.W1p (volume : Measure E) ⊤ 2) :
    sqrtSumSqW1p u v = sqrtSumSqW1p v u := by
  refine TauCeti.W1p.ext_value (Lp.ext (ae_restrict_top_of ?_))
  filter_upwards [value_sqrtSumSqW1p_ae u v, value_sqrtSumSqW1p_ae v u] with x h1 h2
  rw [h1, h2, add_comm]

/-- **Finite-rank complex Hoffmann–Ostenhof inequality.** For any `u₀, …, u_{N-1} ∈ W^{1,2}(E; ℂ)`
and weights `lam 0, …, lam (N-1) ≥ 0`, `r_N = (∑ n < N, lam n * |u n|²)^{1/2}` lies in
`W^{1,2}(E; ℝ)` and satisfies `‖∇ r_N‖₂² ≤ ∑ n < N, lam n * dirichletEnergy (u n)`. -/
theorem finite_sum_hoffmannOstenhof
    (u : ℕ → TauCeti.W12Complex (volume : Measure E) ⊤) {lam : ℕ → ℝ}
    (hlam_nonneg : ∀ n, 0 ≤ lam n) (N : ℕ) :
    ∃ r : TauCeti.W1p (volume : Measure E) ⊤ 2,
      (TauCeti.W1p.value r : E → ℝ) =ᵐ[volume]
        (fun x ↦ Real.sqrt (∑ n ∈ Finset.range N, lam n * ‖w12ToL2 (u n) x‖ ^ 2)) ∧
      ‖TauCeti.W1p.gradient r‖ ^ 2 ≤ ∑ n ∈ Finset.range N, lam n * dirichletEnergy (u n) := by
  let q : ℕ → TauCeti.W1p (volume : Measure E) ⊤ 2 := fun n ↦
    sqrtSumSqW1p (Real.sqrt (lam n) • (u n).re) (Real.sqrt (lam n) • (u n).im)
  have hq_val (n : ℕ) :
      (TauCeti.W1p.value (q n) : E → ℝ) =ᵐ[volume]
        fun x ↦ Real.sqrt (lam n * ‖w12ToL2 (u n) x‖ ^ 2) := by
    have hu_ae : (w12ToL2 (u n) : E → ℂ) =ᵐ[volume]
        fun x ↦ (TauCeti.W1p.value (u n).re x : ℂ) +
          Complex.I * (TauCeti.W1p.value (u n).im x : ℂ) := by
      filter_upwards [w12ToL2_apply_ae (u n),
        ae_of_restrict_top (TauCeti.W12Complex.value_apply_ae (u n))] with x h1 h2
      exact h1.trans h2
    filter_upwards [value_sqrtSumSqW1p_ae (Real.sqrt (lam n) • (u n).re)
        (Real.sqrt (lam n) • (u n).im),
      ae_of_restrict_top (TauCeti.W1p.value_smul_ae (Real.sqrt (lam n)) (u n).re),
      ae_of_restrict_top (TauCeti.W1p.value_smul_ae (Real.sqrt (lam n)) (u n).im),
      hu_ae] with x hq hsm1 hsm2 hux
    rw [hq, hsm1, hsm2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hux,
      Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero, Complex.add_im,
      Complex.mul_im, one_mul, zero_add]
    congr 1
    calc (Real.sqrt (lam n) * TauCeti.W1p.value (u n).re x) ^ 2 +
          (Real.sqrt (lam n) * TauCeti.W1p.value (u n).im x) ^ 2
        = (Real.sqrt (lam n)) ^ 2 *
            (TauCeti.W1p.value (u n).re x ^ 2 + TauCeti.W1p.value (u n).im x ^ 2) := by ring
      _ = lam n * (TauCeti.W1p.value (u n).re x * TauCeti.W1p.value (u n).re x +
            TauCeti.W1p.value (u n).im x * TauCeti.W1p.value (u n).im x) := by
          rw [Real.sq_sqrt (hlam_nonneg n)]; ring
  have hq_grad (n : ℕ) : ‖TauCeti.W1p.gradient (q n)‖ ^ 2 ≤ lam n * dirichletEnergy (u n) := by
    have hsm (w : TauCeti.W1p (volume : Measure E) ⊤ 2) :
        ‖TauCeti.W1p.gradient (Real.sqrt (lam n) • w)‖ ^ 2 =
          lam n * ‖TauCeti.W1p.gradient w‖ ^ 2 := by
      rw [map_smul, norm_smul,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hlam_nonneg n)]
    calc ‖TauCeti.W1p.gradient (q n)‖ ^ 2
        ≤ ‖TauCeti.W1p.gradient (Real.sqrt (lam n) • (u n).re)‖ ^ 2 +
            ‖TauCeti.W1p.gradient (Real.sqrt (lam n) • (u n).im)‖ ^ 2 :=
          norm_gradient_sqrtSumSqW1p_sq_le _ _
      _ = lam n * ‖TauCeti.W1p.gradient (u n).re‖ ^ 2 +
            lam n * ‖TauCeti.W1p.gradient (u n).im‖ ^ 2 := by rw [hsm, hsm]
      _ = lam n * dirichletEnergy (u n) := by
        rw [dirichletEnergy_def, TauCeti.W12Complex.gradRe_def, TauCeti.W12Complex.gradIm_def]
        ring
  let w : ℕ → TauCeti.W1p (volume : Measure E) ⊤ 2 := Nat.rec 0 (fun n acc ↦ sqrtSumSqW1p acc (q n))
  refine ⟨w N, ?_, ?_⟩
  · induction N with
    | zero =>
      have h0 : (TauCeti.W1p.value (0 : TauCeti.W1p (volume : Measure E) ⊤ 2) : E → ℝ)
          =ᵐ[volume] 0 := by
        rw [map_zero]
        exact ae_of_restrict_top (Lp.coeFn_zero ℝ 2 _)
      filter_upwards [h0] with x _; simp [w]
    | succ N ih =>
      filter_upwards [value_sqrtSumSqW1p_ae (w N) (q N), ih, hq_val N] with x hx1 hx2 hx3
      change TauCeti.W1p.value (sqrtSumSqW1p (w N) (q N)) x = _ at hx1
      rw [hx1, hx2, hx3, Finset.sum_range_succ]
      have hnn1 : 0 ≤ ∑ n ∈ Finset.range N, lam n * ‖w12ToL2 (u n) x‖ ^ 2 :=
        Finset.sum_nonneg fun n _ ↦ mul_nonneg (hlam_nonneg n) (sq_nonneg _)
      have hnn2 : 0 ≤ lam N * ‖w12ToL2 (u N) x‖ ^ 2 := mul_nonneg (hlam_nonneg N) (sq_nonneg _)
      rw [Real.sq_sqrt hnn1, Real.sq_sqrt hnn2]
  · induction N with
    | zero =>
      have h0 : TauCeti.W1p.gradient (0 : TauCeti.W1p (volume : Measure E) ⊤ 2) = 0 := map_zero _
      simp [w, h0]
    | succ N ih =>
      calc ‖TauCeti.W1p.gradient (w (N + 1))‖ ^ 2
          ≤ ‖TauCeti.W1p.gradient (w N)‖ ^ 2 + ‖TauCeti.W1p.gradient (q N)‖ ^ 2 :=
            norm_gradient_sqrtSumSqW1p_sq_le (w N) (q N)
        _ ≤ (∑ n ∈ Finset.range N, lam n * dirichletEnergy (u n)) +
              lam N * dirichletEnergy (u N) := add_le_add ih (hq_grad N)
        _ = ∑ n ∈ Finset.range (N + 1), lam n * dirichletEnergy (u n) :=
          (Finset.sum_range_succ _ _).symm

/-- **Finite-rank complex Hoffmann–Ostenhof inequality in integral form.** -/
theorem finite_sum_hoffmannOstenhof_integral
    (u : ℕ → TauCeti.W12Complex (volume : Measure E) ⊤) {lam : ℕ → ℝ}
    (hlam_nonneg : ∀ n, 0 ≤ lam n) (N : ℕ) :
    ∃ r : TauCeti.W1p (volume : Measure E) ⊤ 2,
      (TauCeti.W1p.value r : E → ℝ) =ᵐ[volume]
        (fun x ↦ Real.sqrt (∑ n ∈ Finset.range N, lam n * ‖w12ToL2 (u n) x‖ ^ 2)) ∧
      ∫ x : E, ‖TauCeti.W1p.gradient r x‖ ^ 2 ≤
        ∑ n ∈ Finset.range N, lam n *
          ((∫ x : E, ‖TauCeti.W12Complex.gradRe (u n) x‖ ^ 2) +
            ∫ x : E, ‖TauCeti.W12Complex.gradIm (u n) x‖ ^ 2) := by
  obtain ⟨r, hr_val, hr_grad⟩ := finite_sum_hoffmannOstenhof u hlam_nonneg N
  refine ⟨r, hr_val, ?_⟩
  have heq (w : TauCeti.W1p (volume : Measure E) ⊤ 2) :
      ∫ x : E, ‖TauCeti.W1p.gradient w x‖ ^ 2 = ‖TauCeti.W1p.gradient w‖ ^ 2 := by
    rw [← setIntegral_top_eq]; exact TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq w
  rw [heq r]
  refine hr_grad.trans_eq (Finset.sum_congr rfl fun n _ ↦ ?_)
  rw [dirichletEnergy_def, TauCeti.W12Complex.gradRe_def, TauCeti.W12Complex.gradIm_def,
    heq (u n).re, heq (u n).im]

end SqrtSumSq

/-! ### Hoffmann–Ostenhof inequality -/

section HoffmannOstenhof

private theorem ae_summable_mul_norm_sq {φ : ℕ → Lp ℂ 2 (volume : Measure E)} {lam : ℕ → ℝ}
    (hlam_nonneg : ∀ n, 0 ≤ lam n) (hφ_norm : ∀ n, lam n ≠ 0 → ‖φ n‖ = 1)
    (hlam_sum : Summable lam) :
    ∀ᵐ x ∂(volume : Measure E), Summable fun n : ℕ ↦ lam n * ‖φ n x‖ ^ 2 := by
  have hm : AEMeasurable (fun x : E ↦ ∑' n : ℕ, ENNReal.ofReal (lam n) * ‖φ n x‖ₑ ^ 2) volume :=
    AEMeasurable.tsum fun n ↦ ((Lp.aestronglyMeasurable (φ n)).eNorm.pow_const 2).const_mul _
  have hlt : (∫⁻ x : E, ∑' n : ℕ, ENNReal.ofReal (lam n) * ‖φ n x‖ₑ ^ 2) ≠ ∞ := by
    rw [lintegral_tsum fun n ↦ ((Lp.aestronglyMeasurable (φ n)).eNorm.pow_const 2).const_mul _]
    have hterm (n : ℕ) :
        (∫⁻ x : E, ENNReal.ofReal (lam n) * ‖φ n x‖ₑ ^ 2) = ENNReal.ofReal (lam n) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hnorm : (∫⁻ x : E, ‖φ n x‖ₑ ^ 2) = ENNReal.ofReal (‖φ n‖ ^ 2) := by
        have hre : ‖φ n‖ ^ 2 = RCLike.re ⟪φ n, φ n⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) (φ n)).symm
        have hint : ∫ x : E, ‖φ n x‖ ^ 2 = ‖φ n‖ ^ 2 := by
          rw [hre, L2.inner_def, ← integral_re (L2.integrable_inner (φ n) (φ n))]
          exact integral_congr_ae (.of_forall fun x ↦ (inner_self_eq_norm_sq (𝕜 := ℂ) (φ n x)).symm)
        rw [← hint, ofReal_integral_eq_lintegral_ofReal (Lp.memLp (φ n)).norm.integrable_sq
          (.of_forall fun _ ↦ sq_nonneg _)]
        exact lintegral_congr fun x ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      rw [hnorm]
      by_cases h0 : lam n = 0
      · simp [h0]
      · rw [hφ_norm n h0, one_pow, ENNReal.ofReal_one, mul_one]
    simp_rw [hterm, ← ENNReal.ofReal_tsum_of_nonneg hlam_nonneg hlam_sum]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top' hm hlt] with x hx
  have hterm (n : ℕ) :
      ENNReal.ofReal (lam n * ‖φ n x‖ ^ 2) = ENNReal.ofReal (lam n) * ‖φ n x‖ₑ ^ 2 := by
    rw [ENNReal.ofReal_mul (hlam_nonneg n), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hne : (∑' n : ℕ, ENNReal.ofReal (lam n * ‖φ n x‖ ^ 2)) ≠ ∞ := by
    simp_rw [hterm]; exact hx.ne
  simpa only [ENNReal.toReal_ofReal (mul_nonneg (hlam_nonneg _) (sq_nonneg _))] using
    ENNReal.summable_toReal hne

private theorem exists_weak_subseq_Lp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H]
    (g : ℕ → H) {R : ℝ} (hg : ∀ n, ‖g n‖ ≤ R) :
    ∃ G : H, ∃ sub : ℕ → ℕ, StrictMono sub ∧ ‖G‖ ≤ R ∧
      ∀ h : H, Tendsto (fun k ↦ ⟪g (sub k), h⟫_ℝ) atTop (𝓝 ⟪G, h⟫_ℝ) := by
  let L : ℕ → WeakDual ℝ H := fun n ↦ StrongDual.toWeakDual (InnerProductSpace.toDual ℝ H (g n))
  have hmem (n : ℕ) : L n ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ H) R := by
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, L]
    change ‖InnerProductSpace.toDual ℝ H (g n)‖ ≤ R
    rw [(InnerProductSpace.toDual ℝ H).norm_map]
    exact hg n
  have hseq := WeakDual.isSeqCompact_closedBall (𝕜 := ℝ) (E := H) (0 : StrongDual ℝ H) R
  obtain ⟨L_lim, hL_mem, sub, hsub_mono, hsub_lim⟩ :=
    hseq.subseq_of_frequently_in (Frequently.of_forall hmem)
  let G : H := (InnerProductSpace.toDual ℝ H).symm (WeakDual.toStrongDual L_lim)
  refine ⟨G, sub, hsub_mono, ?_, fun h ↦ ?_⟩
  · simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right] at hL_mem
    have hnorm : ‖G‖ = ‖WeakDual.toStrongDual L_lim‖ :=
      (InnerProductSpace.toDual ℝ H).symm.norm_map _
    exact hnorm.le.trans hL_mem
  · have heval : Tendsto (fun k ↦ L (sub k) h) atTop (𝓝 (L_lim h)) :=
      ((WeakDual.continuous_eval (𝕜 := ℝ) (E := H) continuous_id h).tendsto L_lim).comp hsub_lim
    have hlim_eq : L_lim h = ⟪G, h⟫_ℝ := by
      change WeakDual.toStrongDual L_lim h = ⟪G, h⟫_ℝ
      rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ)]
      simp [G]
    rw [hlim_eq] at heval
    refine heval.congr fun k ↦ ?_
    simp only [L]
    exact InnerProductSpace.toDual_apply_apply (𝕜 := ℝ)

private theorem exists_sqrtOneBodyDensity
    {γ : Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E)}
    (hγ_pos : 0 ≤ γ) (hγ_tr : γ.nuclearENorm ≠ ∞) (hkin : kineticEnergyENorm γ ≠ ∞) :
    ∃ w : TauCeti.W1p (volume : Measure E) ⊤ 2,
      (TauCeti.W1p.value w : E → ℝ) =ᵐ[volume] (fun x ↦ Real.sqrt (oneBodyDensity γ x)) ∧
      ‖TauCeti.W1p.gradient w‖ ^ 2 ≤ kineticEnergy γ := by
  obtain ⟨φ, lam, hlam_nonneg, hφ_norm, hφ_zero, hφ_orth, hlam_sum, -, -, hquad⟩ :=
    exists_spectral_decomposition_of_isPositive_traceClass hγ_pos hγ_tr
  obtain ⟨u, hu_eq, hdir_sum, hkin_eq⟩ :=
    exists_w12_spectral_decomposition_of_kineticEnergyENorm_ne_top hγ_pos hγ_tr hkin
      hlam_nonneg hφ_norm hφ_zero hφ_orth hquad
  choose w hw_val hw_grad using fun N ↦ finite_sum_hoffmannOstenhof u hlam_nonneg N
  have hw_val' (N : ℕ) :
      (TauCeti.W1p.value (w N) : E → ℝ) =ᵐ[volume]
        fun x ↦ Real.sqrt (∑ n ∈ Finset.range N, lam n * ‖φ n x‖ ^ 2) := by
    filter_upwards [hw_val N] with x hx
    rw [hx]; simp_rw [hu_eq]
  have hw_kin (N : ℕ) : ‖TauCeti.W1p.gradient (w N)‖ ^ 2 ≤ kineticEnergy γ := by
    refine (hw_grad N).trans ?_
    rw [hkin_eq]
    exact hdir_sum.sum_le_tsum (Finset.range N) fun n _ ↦
      mul_nonneg (hlam_nonneg n) (dirichletEnergy_nonneg (u n))
  let ρ_sqrt : E → ℝ := fun x ↦ Real.sqrt (oneBodyDensity γ x)
  have hρ_int : Integrable (oneBodyDensity γ) volume := integrable_oneBodyDensity hγ_pos hγ_tr
  have hρ_mem : MemLp ρ_sqrt 2 (volume : Measure E) := by
    have hm : AEStronglyMeasurable ρ_sqrt volume :=
      Real.continuous_sqrt.comp_aestronglyMeasurable hρ_int.aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq_norm hm]
    refine hρ_int.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only [ρ_sqrt]
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (oneBodyDensity_nonneg γ x)]
  have hρ_ae := oneBodyDensity_ae_eq_tsum_of_spectral hγ_pos hγ_tr hlam_nonneg hφ_norm hφ_orth hquad
  have hsum_ae := ae_summable_mul_norm_sq hlam_nonneg hφ_norm hlam_sum
  have hval_lim : Tendsto (fun N ↦ (memLp_of_restrict_top (Lp.memLp (TauCeti.W1p.value (w N)))).toLp
      (TauCeti.W1p.value (w N))) atTop (𝓝 (hρ_mem.toLp ρ_sqrt)) := by
    refine tendsto_toLp_of_tendsto_integral_sq _ hρ_mem ?_
    rw [← integral_zero E ℝ (μ := (volume : Measure E))]
    refine tendsto_integral_of_dominated_convergence (oneBodyDensity γ)
      (fun N ↦ ((TauCeti.W1p.memLp_value (w N)).sub hρ_mem).norm.aestronglyMeasurable.pow 2)
      hρ_int (fun N ↦ ?_) ?_
    · filter_upwards [hw_val' N, hρ_ae, hsum_ae] with x hwx hρx hsx
      have hsum_le : ∑ n ∈ Finset.range N, lam n * ‖φ n x‖ ^ 2 ≤ oneBodyDensity γ x := by
        rw [hρx]
        exact hsx.sum_le_tsum (Finset.range N) fun n _ ↦ mul_nonneg (hlam_nonneg n) (sq_nonneg _)
      have hwx_nn : 0 ≤ TauCeti.W1p.value (w N) x := by rw [hwx]; exact Real.sqrt_nonneg _
      have hwx_le : TauCeti.W1p.value (w N) x ≤ ρ_sqrt x := by
        rw [hwx]; exact Real.sqrt_le_sqrt hsum_le
      have hdiff_abs : |TauCeti.W1p.value (w N) x - ρ_sqrt x| ≤ ρ_sqrt x := by
        rw [abs_le]; constructor <;> linarith [Real.sqrt_nonneg (oneBodyDensity γ x)]
      rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, sq_abs]
      calc (TauCeti.W1p.value (w N) x - ρ_sqrt x) ^ 2
          = |TauCeti.W1p.value (w N) x - ρ_sqrt x| ^ 2 := (sq_abs _).symm
        _ ≤ ρ_sqrt x ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hdiff_abs 2
        _ = oneBodyDensity γ x := Real.sq_sqrt (oneBodyDensity_nonneg γ x)
    · filter_upwards [ae_all_iff.2 hw_val', hρ_ae, hsum_ae] with x hwx hρx hsx
      have hlim_sum : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, lam n * ‖φ n x‖ ^ 2) atTop
          (𝓝 (oneBodyDensity γ x)) := by
        rw [hρx]; exact hsx.hasSum.tendsto_sum_nat
      have hlim_sqrt : Tendsto (fun N ↦ TauCeti.W1p.value (w N) x) atTop (𝓝 (ρ_sqrt x)) :=
        ((Real.continuous_sqrt.tendsto _).comp hlim_sum).congr fun N ↦ (hwx N).symm
      simpa [sub_self] using (hlim_sqrt.sub_const (ρ_sqrt x)).norm.pow 2
  let gLp : ℕ → Lp E 2 (volume : Measure E) := fun N ↦
    (memLp_of_restrict_top (Lp.memLp (TauCeti.W1p.gradient (w N)))).toLp
      (TauCeti.W1p.gradient (w N))
  have hgLp_norm (N : ℕ) : ‖gLp N‖ ≤ Real.sqrt (kineticEnergy γ) := by
    have hnorm_eq : ‖gLp N‖ = ‖TauCeti.W1p.gradient (w N)‖ := by
      have hcoe := (memLp_of_restrict_top (Lp.memLp (TauCeti.W1p.gradient (w N)))).coeFn_toLp
      rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hcoe]
      exact congrArg (fun μ ↦ (eLpNorm (TauCeti.W1p.gradient (w N) : E → E) 2 μ).toReal)
        volume_restrict_top.symm
    rw [hnorm_eq]
    exact Real.le_sqrt_of_sq_le (hw_kin N)
  have _ : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  have _ : SeparableSpace (Lp E 2 (volume : Measure E)) := inferInstance
  obtain ⟨G, sub, hsub_mono, hG_norm, hG_weak⟩ := exists_weak_subseq_Lp gLp hgLp_norm
  have hweak : TauCeti.HasWeakFDerivOn (volume : Measure E) ⊤ ρ_sqrt (fun x ↦ innerSL ℝ (G x)) := by
    have hu_mem (k : ℕ) : MemLp (TauCeti.W1p.value (w (sub k)) : E → ℝ) 2 (volume : Measure E) :=
      TauCeti.W1p.memLp_value (w (sub k))
    have hg_mem (k : ℕ) : MemLp (TauCeti.W1p.gradient (w (sub k)) : E → E) 2 (volume : Measure E) :=
      memLp_of_restrict_top (Lp.memLp (TauCeti.W1p.gradient (w (sub k))))
    have hG_mem : MemLp (G : E → E) 2 (volume : Measure E) := Lp.memLp G
    have hu_lim : Tendsto (fun k ↦ (hu_mem k).toLp (TauCeti.W1p.value (w (sub k)))) atTop
        (𝓝 (hρ_mem.toLp ρ_sqrt)) :=
      hval_lim.comp hsub_mono.tendsto_atTop
    have hg_lim : ∀ htest : Lp E 2 (volume : Measure E),
        Tendsto (fun k ↦ ⟪(hg_mem k).toLp (TauCeti.W1p.gradient (w (sub k))), htest⟫_ℝ) atTop
          (𝓝 ⟪hG_mem.toLp G, htest⟫_ℝ) := by
      intro htest
      have hG_eq : hG_mem.toLp G = G := Lp.ext hG_mem.coeFn_toLp
      rw [hG_eq]
      exact (hG_weak htest).congr fun k ↦ rfl
    exact hasWeakFDerivOn_of_tendsto_L2_weak hρ_mem hG_mem hu_mem hg_mem
      (fun k ↦ TauCeti.W1p.hasWeakFDerivOn (w (sub k))) hu_lim hg_lim
  have hρ_top := memLp_restrict_top_of hρ_mem
  have hG_top := memLp_restrict_top_of (Lp.memLp G)
  refine ⟨TauCeti.W1p.mk (hρ_top.toLp ρ_sqrt) (hG_top.toLp G)
    ((hweak.congr_ae hρ_top.coeFn_toLp.symm).congr_ae_deriv
      (hG_top.coeFn_toLp.symm.mono fun x hx ↦
        show innerSL ℝ (G x) = innerSL ℝ (hG_top.toLp G x) by rw [hx])),
    ?_, ?_⟩
  · rw [TauCeti.W1p.value_mk]; exact ae_of_restrict_top hρ_top.coeFn_toLp
  · rw [TauCeti.W1p.gradient_mk]
    have hnorm_eq : ‖hG_top.toLp G‖ = ‖G‖ := by
      rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hG_top.coeFn_toLp]
      exact congrArg (fun μ ↦ (eLpNorm (G : E → E) 2 μ).toReal) volume_restrict_top
    rw [hnorm_eq]
    calc ‖G‖ ^ 2 ≤ Real.sqrt (kineticEnergy γ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hG_norm 2
      _ = kineticEnergy γ := Real.sq_sqrt (kineticEnergy_nonneg γ)

/-- Canonical `W^{1,2}(E; ℝ)` representative of `x ↦ √(oneBodyDensity γ x)` for a positive
trace-class operator `γ` with finite kinetic energy (and `0` outside that class). -/
def sqrtOneBodyDensity
    (γ : Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E)) :
    TauCeti.W1p (volume : Measure E) ⊤ 2 :=
  have := Classical.propDecidable (0 ≤ γ ∧ γ.nuclearENorm ≠ ∞ ∧ kineticEnergyENorm γ ≠ ∞)
  if h : 0 ≤ γ ∧ γ.nuclearENorm ≠ ∞ ∧ kineticEnergyENorm γ ≠ ∞ then
    (exists_sqrtOneBodyDensity h.1 h.2.1 h.2.2).choose
  else 0

/-- Almost-everywhere agreement of `sqrtOneBodyDensity γ` with `x ↦ √(oneBodyDensity γ x)`. -/
theorem value_sqrtOneBodyDensity_ae
    {γ : Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E)}
    (hγ_pos : 0 ≤ γ) (hγ_tr : γ.nuclearENorm ≠ ∞) (hkin : kineticEnergyENorm γ ≠ ∞) :
    (TauCeti.W1p.value (sqrtOneBodyDensity γ) : E → ℝ) =ᵐ[volume]
      fun x ↦ Real.sqrt (oneBodyDensity γ x) := by
  have hdef : sqrtOneBodyDensity γ =
      (exists_sqrtOneBodyDensity hγ_pos hγ_tr hkin).choose := by
    unfold sqrtOneBodyDensity; dsimp only; exact dite_eq_left ⟨hγ_pos, hγ_tr, hkin⟩
  rw [hdef]
  exact (exists_sqrtOneBodyDensity hγ_pos hγ_tr hkin).choose_spec.1

/-- **Hoffmann–Ostenhof inequality (1977).** For every positive trace-class density matrix `γ`
with finite kinetic energy, `‖∇ √ρ_γ‖₂² ≤ kineticEnergy γ`. -/
theorem hoffmannOstenhof
    {γ : Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E)}
    (hγ_pos : 0 ≤ γ) (hγ_tr : γ.nuclearENorm ≠ ∞) (hkin : kineticEnergyENorm γ ≠ ∞) :
    ‖TauCeti.W1p.gradient (sqrtOneBodyDensity γ)‖ ^ 2 ≤ kineticEnergy γ := by
  have hdef : sqrtOneBodyDensity γ =
      (exists_sqrtOneBodyDensity hγ_pos hγ_tr hkin).choose := by
    unfold sqrtOneBodyDensity; dsimp only; exact dite_eq_left ⟨hγ_pos, hγ_tr, hkin⟩
  rw [hdef]
  exact (exists_sqrtOneBodyDensity hγ_pos hγ_tr hkin).choose_spec.2

/-- Integral representation `‖∇ √ρ_γ‖₂² = ∫ x, ‖∇ √ρ_γ(x)‖²`. -/
theorem sq_norm_gradient_sqrtOneBodyDensity_eq_integral
    (γ : Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E)) :
    ‖TauCeti.W1p.gradient (sqrtOneBodyDensity γ)‖ ^ 2 =
      ∫ x : E, ‖TauCeti.W1p.gradient (sqrtOneBodyDensity γ) x‖ ^ 2 := by
  rw [← setIntegral_top_eq]
  exact (TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq (sqrtOneBodyDensity γ)).symm

/-- **Hoffmann–Ostenhof inequality in integral form.** For every positive trace-class density matrix
`γ` with finite kinetic energy, `∫ x, ‖∇ √ρ_γ(x)‖² ≤ kineticEnergy γ`. -/
theorem hoffmannOstenhof_integral
    {γ : Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E)}
    (hγ_pos : 0 ≤ γ) (hγ_tr : γ.nuclearENorm ≠ ∞) (hkin : kineticEnergyENorm γ ≠ ∞) :
    ∫ x : E, ‖TauCeti.W1p.gradient (sqrtOneBodyDensity γ) x‖ ^ 2 ≤ kineticEnergy γ := by
  rw [← sq_norm_gradient_sqrtOneBodyDensity_eq_integral]
  exact hoffmannOstenhof hγ_pos hγ_tr hkin

end HoffmannOstenhof

/-! ### Non-vacuity and sharpness (equality attainment) -/

section Sharpness

/-- **Sharpness and equality attainment on rank-one nonnegative real states.** For every
`u ∈ W^{1,2}(E; ℝ)` with `u ≥ 0` a.e. and `‖u‖₂ = 1`, the rank-one projection `γ_u` onto `u`
in `L²(E; ℂ)` satisfies `0 ≤ γ_u ≤ 1`, `γ_u.nuclearENorm = 1`, `kineticEnergyENorm γ_u ≠ ∞`,
`sqrtOneBodyDensity γ_u = u`, and exact equality `∫ ‖∇√ρ_{γ_u}‖² = Tr(-Δγ_u) = ‖∇u‖₂²`. -/
theorem hoffmannOstenhof_rankOne
    (u : TauCeti.W1p (volume : Measure E) ⊤ 2)
    (hu_nn : ∀ᵐ x ∂(volume : Measure E), 0 ≤ TauCeti.W1p.value u x)
    (hu_norm : ‖TauCeti.W1p.value u‖ = 1) :
    let uC : TauCeti.W12Complex (volume : Measure E) ⊤ := TauCeti.W12Complex.mk u 0
    let ψ : Lp ℂ 2 (volume : Measure E) := w12ToL2 uC
    let γ : Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E) := rankOne ℂ ψ ψ
    0 ≤ γ ∧ γ ≤ 1 ∧ γ.nuclearENorm = 1 ∧ kineticEnergyENorm γ ≠ ∞ ∧
      sqrtOneBodyDensity γ = u ∧
      ∫ x : E, ‖TauCeti.W1p.gradient (sqrtOneBodyDensity γ) x‖ ^ 2 = kineticEnergy γ ∧
      kineticEnergy γ = ‖TauCeti.W1p.gradient u‖ ^ 2 := by
  intro uC ψ γ
  have hψ_norm : ‖ψ‖ = 1 := by
    have hnorm_sq : ‖ψ‖ ^ 2 = ‖TauCeti.W1p.value u‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq]
      have heq1 : ∫ x : E, ‖ψ x‖ ^ 2 = ∫ x : E, ‖TauCeti.W1p.value u x‖ ^ 2 := by
        refine integral_congr_ae ?_
        filter_upwards [w12ToL2_apply_ae uC,
          ae_of_restrict_top (TauCeti.W12Complex.value_apply_ae uC),
          ae_of_restrict_top (Lp.coeFn_zero ℝ 2
            ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)))] with x h1 h2 h3
        have h0 : TauCeti.W1p.value (0 : TauCeti.W1p (volume : Measure E) ⊤ 2) = 0 := map_zero _
        rw [h1, h2, TauCeti.W12Complex.re_mk, TauCeti.W12Complex.im_mk, h0, h3, Pi.zero_apply,
          Complex.ofReal_zero, mul_zero, add_zero, Complex.norm_real]
      rw [heq1, ← setIntegral_top_eq]
    have hsq : ‖ψ‖ ^ 2 = 1 := by rw [hnorm_sq, hu_norm, one_pow]
    nlinarith [norm_nonneg ψ]
  have hγ_pos : 0 ≤ γ := ContinuousLinearMap.nonneg_iff_isPositive.mpr (isPositive_rankOne_self ψ)
  have hγ_le : γ ≤ 1 := by
    rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_iff_complex]; intro f
    have hinner : ⟪(1 - γ) f, f⟫_ℂ = ((‖f‖ ^ 2 - ‖⟪ψ, f⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [sub_apply, one_apply_eq_self, inner_sub_left, inner_self_eq_norm_sq_to_K,
        rankOne_apply, inner_smul_left, Complex.conj_mul']; push_cast; rfl
    rw [hinner, RCLike.re_to_complex, Complex.ofReal_re]
    have hcs := norm_inner_le_norm (𝕜 := ℂ) ψ f; rw [hψ_norm, one_mul] at hcs
    exact ⟨rfl, by nlinarith [norm_nonneg ⟪ψ, f⟫_ℂ, norm_nonneg f]⟩
  have hγ_nuc : γ.nuclearENorm = 1 := by
    simp [γ, ContinuousLinearMap.nuclearENorm_rankOne, ← ofReal_norm, hψ_norm]
  have hγ_tr : γ.nuclearENorm ≠ ∞ := by rw [hγ_nuc]; exact ENNReal.one_ne_top
  let φ_seq : ℕ → Lp ℂ 2 (volume : Measure E) := fun n ↦ if n = 0 then ψ else 0
  let lam_seq : ℕ → ℝ := fun n ↦ if n = 0 then 1 else 0
  have hspec_nn (n : ℕ) : 0 ≤ lam_seq n := by dsimp only [lam_seq]; split_ifs <;> norm_num
  have hspec_norm (n : ℕ) (hn : lam_seq n ≠ 0) : ‖φ_seq n‖ = 1 := by
    dsimp only [lam_seq, φ_seq] at hn ⊢; split_ifs at hn ⊢ with h0
    exacts [hψ_norm, absurd rfl hn]
  have hspec_orth (i j : ℕ) (hij : i ≠ j) : ⟪φ_seq i, φ_seq j⟫_ℂ = 0 := by
    dsimp only [φ_seq]; split_ifs with hi hj
    · exact absurd (hi.trans hj.symm) hij
    all_goals simp
  have hspec_quad (f : Lp ℂ 2 (volume : Measure E)) :
      HasSum (fun n ↦ lam_seq n * ‖⟪φ_seq n, f⟫_ℂ‖ ^ 2) (⟪f, γ f⟫_ℂ).re := by
    have hre : (⟪f, γ f⟫_ℂ).re = ‖⟪ψ, f⟫_ℂ‖ ^ 2 := by
      rw [rankOne_apply, inner_smul_right, ← inner_conj_symm ψ f, Complex.conj_mul',
        ← Complex.ofReal_pow, Complex.ofReal_re, RCLike.norm_conj]
    rw [hre]; convert hasSum_ite_eq 0 (‖⟪ψ, f⟫_ℂ‖ ^ 2) with n
    dsimp only [lam_seq, φ_seq]; split_ifs <;> simp
  have hkin_eq : kineticEnergyENorm γ = ENNReal.ofReal (dirichletEnergy uC) := by
    rw [kineticEnergyENorm_eq_tsum_fourier hγ_pos hγ_tr hspec_nn hspec_norm hspec_orth hspec_quad,
      tsum_eq_single 0 (fun n hn ↦ by simp [lam_seq, hn])]
    simp only [lam_seq, φ_seq, ↓reduceIte, ENNReal.ofReal_one, one_mul, ψ]
    exact lintegral_norm_sq_mul_bochnerPlancherel_eq_dirichletEnergy uC
  have hkin_ne_top : kineticEnergyENorm γ ≠ ∞ := by rw [hkin_eq]; exact ENNReal.ofReal_ne_top
  have hgrad0 : TauCeti.W1p.gradient (0 : TauCeti.W1p (volume : Measure E) ⊤ 2) = 0 := map_zero _
  have hdir_eq : dirichletEnergy uC = ‖TauCeti.W1p.gradient u‖ ^ 2 := by
    rw [dirichletEnergy_def, TauCeti.W12Complex.gradRe_def, TauCeti.W12Complex.gradIm_def,
      TauCeti.W12Complex.re_mk, TauCeti.W12Complex.im_mk, hgrad0, norm_zero,
      zero_pow two_ne_zero, add_zero]
  have hkin_real : kineticEnergy γ = ‖TauCeti.W1p.gradient u‖ ^ 2 := by
    rw [kineticEnergy_def, hkin_eq, ENNReal.toReal_ofReal (dirichletEnergy_nonneg uC), hdir_eq]
  have hρ_eq : oneBodyDensity γ =ᵐ[volume] fun x ↦ TauCeti.W1p.value u x ^ 2 := by
    have htsum := oneBodyDensity_ae_eq_tsum_of_spectral hγ_pos hγ_tr hspec_nn hspec_norm hspec_orth
      hspec_quad
    have him0 : (TauCeti.W1p.value uC.im : E → ℝ) =ᵐ[volume] 0 := by
      have him_val : TauCeti.W1p.value (0 : TauCeti.W1p (volume : Measure E) ⊤ 2) = 0 := map_zero _
      rw [TauCeti.W12Complex.im_mk, him_val]
      exact ae_of_restrict_top (Lp.coeFn_zero ℝ 2 _)
    filter_upwards [htsum, w12ToL2_apply_ae uC,
      ae_of_restrict_top (TauCeti.W12Complex.value_apply_ae uC), him0] with x hx1 hx2 hx3 hx4
    rw [hx1, tsum_eq_single 0 (fun n hn ↦ by simp [lam_seq, hn])]
    simp only [lam_seq, φ_seq, ↓reduceIte, one_mul, ψ]
    rw [hx2, hx3, TauCeti.W12Complex.re_mk, hx4, Pi.zero_apply, Complex.ofReal_zero, mul_zero,
      add_zero, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hsqrt_eq : sqrtOneBodyDensity γ = u := by
    refine TauCeti.W1p.ext_value (Lp.ext (ae_restrict_top_of ?_))
    filter_upwards [value_sqrtOneBodyDensity_ae hγ_pos hγ_tr hkin_ne_top, hρ_eq, hu_nn]
      with x hx1 hx2 hx3
    rw [hx1, hx2, Real.sqrt_sq hx3]
  refine ⟨hγ_pos, hγ_le, hγ_nuc, hkin_ne_top, hsqrt_eq, ?_, hkin_real⟩
  rw [← sq_norm_gradient_sqrtOneBodyDensity_eq_integral, hsqrt_eq, hkin_real]

/-- **Non-vacuity and sharpness of the Hoffmann–Ostenhof inequality.** On every nontrivial
finite-dimensional real inner product space `E`, there exists a fermionic trace-class density matrix
`0 ≤ γ ≤ 1` with finite strictly positive kinetic energy achieving exact equality
`‖∇ √ρ_γ‖₂² = kineticEnergy γ`. -/
theorem exists_hoffmannOstenhof_eq_pos [Nontrivial E] :
    ∃ γ : Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E),
      0 ≤ γ ∧ γ ≤ 1 ∧ γ.nuclearENorm ≠ ∞ ∧ kineticEnergyENorm γ ≠ ∞ ∧
        0 < kineticEnergy γ ∧
        ‖TauCeti.W1p.gradient (sqrtOneBodyDensity γ)‖ ^ 2 = kineticEnergy γ := by
  let b : ContDiffBump (0 : E) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hb_diff : ContDiff ℝ (1 : ℕ∞) (b : E → ℝ) := b.contDiff
  obtain ⟨u₀, hu₀_val, hu₀_grad, -, -⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_hasCompactSupport
      (mu := (volume : Measure E)) (p := 2) hb_diff b.hasCompactSupport
  have hu₀_ne : TauCeti.W1p.value u₀ ≠ 0 := by
    intro h0
    have hae0 : (b : E → ℝ) =ᵐ[volume] 0 :=
      hu₀_val.symm.trans (ae_of_restrict_top (h0 ▸ Lp.coeFn_zero ℝ 2 _))
    have hzero : b 0 = 0 :=
      congrFun ((hb_diff.continuous.ae_eq_iff_eq volume continuous_const).mp hae0) 0
    have h1 : b 0 = 1 := b.one_of_mem_closedBall (by simp [b])
    linarith
  have hgrad₀_ne : TauCeti.W1p.gradient u₀ ≠ 0 := by
    intro h0
    have hg0_ae : ∇ (b : E → ℝ) =ᵐ[volume] 0 :=
      hu₀_grad.symm.trans (ae_of_restrict_top (h0 ▸ Lp.coeFn_zero E 2 _))
    have hg0 (x : E) : ∇ (b : E → ℝ) x = 0 :=
      congrFun ((((InnerProductSpace.toDual ℝ E).symm.continuous.comp
        (hb_diff.continuous_fderiv (by simp))).ae_eq_iff_eq volume continuous_const).mp hg0_ae) x
    have hfd0 (x : E) : fderiv ℝ (b : E → ℝ) x = 0 := by
      ext v; rw [← inner_gradient_left, hg0 x, inner_zero_left, zero_apply]
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    let x : E := (2 / ‖v‖) • v
    have hnorm_x : ‖x‖ = 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv)]
    have hbx_eq : b x = b 0 :=
      is_const_of_fderiv_eq_zero (hb_diff.differentiable (by simp)) hfd0 x 0
    have hb0 : b 0 = 1 := b.one_of_mem_closedBall (by simp [b])
    have hbx0 : b x = 0 := b.zero_of_le_dist (by rw [dist_zero_right, hnorm_x])
    linarith
  have hnorm_pos : 0 < ‖TauCeti.W1p.value u₀‖ := norm_pos_iff.mpr hu₀_ne
  let c : ℝ := ‖TauCeti.W1p.value u₀‖⁻¹
  have hc_pos : 0 < c := inv_pos.mpr hnorm_pos
  let u : TauCeti.W1p (volume : Measure E) ⊤ 2 := c • u₀
  have hu_nn : ∀ᵐ x ∂(volume : Measure E), 0 ≤ TauCeti.W1p.value u x := by
    filter_upwards [ae_of_restrict_top (TauCeti.W1p.value_smul_ae c u₀), hu₀_val] with x h1 h2
    rw [h1, Pi.smul_apply, smul_eq_mul, h2]; exact mul_nonneg hc_pos.le b.nonneg
  have hu_norm : ‖TauCeti.W1p.value u‖ = 1 := by
    rw [map_smul, norm_smul, Real.norm_of_nonneg hc_pos.le]
    exact inv_mul_cancel₀ hnorm_pos.ne'
  obtain ⟨hγ_pos, hγ_le, hγ_nuc, hkin_ne_top, hsqrt_eq, _, hkin_eq⟩ :=
    hoffmannOstenhof_rankOne u hu_nn hu_norm
  have hgrad_pos : 0 < ‖TauCeti.W1p.gradient u‖ ^ 2 := by
    rw [map_smul, norm_smul, Real.norm_of_nonneg hc_pos.le, mul_pow]
    exact mul_pos (sq_pos_of_pos hc_pos) (sq_pos_of_pos (norm_pos_iff.mpr hgrad₀_ne))
  refine ⟨_, hγ_pos, hγ_le, by rw [hγ_nuc]; exact ENNReal.one_ne_top, hkin_ne_top,
    by rwa [hkin_eq], ?_⟩
  rw [hsqrt_eq, hkin_eq]

end Sharpness

end Euclidean

end LiebThirring

end
