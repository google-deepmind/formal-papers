module

public import PaperLib.Analysis.IntegralOperator.HilleTamarkinCompact

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Hilbert–Schmidt Integral Operators on `L²` and Conjugate-Transpose Adjoints

Constructs the canonical linear isometric equivalence `MeasureTheory.lpTwoEquivOfReal` between
`Lp 𝕜 2 μ` and `Lp 𝕜 (ENNReal.ofReal 2) μ`, transports Hille–Tamarkin integral operators to
bounded Hilbert–Schmidt operators `MeasureTheory.hilleTamarkinTwoCLM` between `L²` Hilbert spaces,
establishes compactness, the Hilbert–Schmidt operator-norm bound, and the conjugate-transpose
adjoint formula `(hilleTamarkinTwoCLM K hK).adjoint = hilleTamarkinTwoCLM K* _`, and exhibits a
concrete non-self-adjoint rank-one indicator kernel on `L²(ℝ)` attaining unit norm.

All declarations in this module are proved under standard Lean axioms.

## Main declarations

- `MeasureTheory.lpTwoEquivOfReal`, `MeasureTheory.coeFn_lpTwoEquivOfReal`,
  `MeasureTheory.coeFn_lpTwoEquivOfReal_symm`: linear isometric equivalence between `Lp 𝕜 2 μ`
  and `Lp 𝕜 (ENNReal.ofReal 2) μ` preserving almost-everywhere representatives.
- `MeasureTheory.hilleTamarkinTwoCLM`, `MeasureTheory.hilleTamarkinTwoCLM_def`,
  `MeasureTheory.coeFn_hilleTamarkinTwoCLM`, `MeasureTheory.hilleTamarkinTwoCLM_eq_iff`,
  `MeasureTheory.hilleTamarkinTwoCLM_congr_ae`,
  `MeasureTheory.hilleTamarkinTwoCLM_eq_regularKernelCLM`,
  `MeasureTheory.isCompactOperator_hilleTamarkinTwoCLM`: `L²` Hilbert–Schmidt integral operator,
  almost-everywhere integral action, congruence, `regularKernelCLM` compatibility, and compactness.
- `MeasureTheory.norm_hilleTamarkinTwoCLM_le`, `MeasureTheory.norm_hilleTamarkinTwoCLM_sq_le`:
  Hilbert–Schmidt operator-norm bounds `‖T_K‖ ≤ ‖K‖_{L²}` and `‖T_K‖² ≤ ∫ ‖K‖²`.
- `MeasureTheory.memLp_conj_swap`, `MeasureTheory.adjoint_hilleTamarkinTwoCLM`,
  `MeasureTheory.isSelfAdjoint_hilleTamarkinTwoCLM_of_ae`: square-integrability of the
  conjugate-transpose kernel, Hilbert-space adjoint identification, and Hermitian self-adjointness.
- `MeasureTheory.exists_hilleTamarkinTwoCLM_adjoint_ne_and_norm_eq_one`: concrete asymmetric
  indicator kernel on `(ℝ, volume)` whose Hilbert–Schmidt operator is nonzero, non-self-adjoint,
  and has exact operator norm `1`.

## References

* Rafid Umayer Murshed, Shahab Hamidi-Rad, Elahe Soltanaghai, Akshay Malhotra, *GCNO: Gramian
  Chebyshev Neural Operator for Physics-Based Compression of Wireless Channels*,
  arXiv:2608.18522 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Function Filter Topology
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate

namespace MeasureTheory

section L2HilbertSchmidt

local instance instFactOneLeOfRealTwo_HilbertSchmidtAdjoint : Fact (1 ≤ ENNReal.ofReal 2) :=
  ⟨by norm_num⟩

/-- Canonical linear isometric equivalence between `Lp 𝕜 2 μ` and `Lp 𝕜 (ENNReal.ofReal 2) μ`. -/
def lpTwoEquivOfReal (𝕜 : Type*) [RCLike 𝕜] {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) : Lp 𝕜 2 μ ≃ₗᵢ[𝕜] Lp 𝕜 (ENNReal.ofReal 2) μ :=
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  { toFun := fun u ↦ ⟨u.val, h2 ▸ u.property⟩
    invFun := fun v ↦ ⟨v.val, h2.symm ▸ v.property⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    norm_map' := fun u ↦ by
      simp only [Lp.norm_def, show (ENNReal.ofReal 2 : ℝ≥0∞) = 2 by norm_num]
      rfl }

variable {Ω Ω₁ Ω₂ 𝕜 : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
  [RCLike 𝕜]

private theorem lintegral_enorm_sq_lt_top {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {f : α → E} (hf : MemLp f 2 μ) :
    ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ < ∞ := by
  have h := hf.eLpNorm_lt_top
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hf.aestronglyMeasurable, h2] at h
  simpa only [ENNReal.rpow_two] using
    (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).1 h

private theorem integrable_prod_mul_of_memLp {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} [SFinite ν]
    {F : α → β → 𝕜} {u : α → 𝕜} {v : β → 𝕜}
    (hF : MemLp (uncurry F) 2 (μ.prod ν)) (hu : MemLp u 2 μ) (hv : MemLp v 2 ν) :
    Integrable (uncurry fun x y ↦ F x y * (u x * v y)) (μ.prod ν) := by
  have hm : AEStronglyMeasurable (uncurry fun x y ↦ F x y * (u x * v y)) (μ.prod ν) :=
    hF.aestronglyMeasurable.mul
      (hu.aestronglyMeasurable.comp_fst.mul hv.aestronglyMeasurable.comp_snd)
  refine ⟨hm, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hpq : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.2 (by norm_num)
  have h1 : (fun z : α × β ↦ ‖uncurry (fun x y ↦ F x y * (u x * v y)) z‖ₑ) =
      fun z ↦ ‖uncurry F z‖ₑ * (‖u z.1‖ₑ * ‖v z.2‖ₑ) := funext fun z ↦ by
    simp [uncurry, eNorm_mul]
  have huv_lt : ∫⁻ z : α × β, (‖u z.1‖ₑ * ‖v z.2‖ₑ) ^ (2 : ℝ) ∂(μ.prod ν) < ∞ := by
    have heq : (fun z : α × β ↦ (‖u z.1‖ₑ * ‖v z.2‖ₑ) ^ (2 : ℝ)) =
        fun z ↦ ‖u z.1‖ₑ ^ (2 : ℝ) * ‖v z.2‖ₑ ^ (2 : ℝ) :=
      funext fun z ↦ ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
    rw [heq, lintegral_prod_mul (hu.aestronglyMeasurable.eNorm.pow_const _)
      (hv.aestronglyMeasurable.eNorm.pow_const _)]
    exact ENNReal.mul_lt_top (by simpa only [ENNReal.rpow_two] using lintegral_enorm_sq_lt_top hu)
      (by simpa only [ENNReal.rpow_two] using lintegral_enorm_sq_lt_top hv)
  rw [h1]
  exact (ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.prod ν) hpq hF.aestronglyMeasurable.eNorm
    (hu.aestronglyMeasurable.eNorm.comp_fst.mul hv.aestronglyMeasurable.eNorm.comp_snd)).trans_lt
    (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by positivity)
        (by simpa only [ENNReal.rpow_two] using (lintegral_enorm_sq_lt_top hF).ne))
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) huv_lt.ne))

/-- `lpTwoEquivOfReal` preserves almost-everywhere representatives. -/
theorem coeFn_lpTwoEquivOfReal (μ : Measure Ω) (u : Lp 𝕜 2 μ) :
    (lpTwoEquivOfReal 𝕜 μ u : Ω → 𝕜) =ᵐ[μ] u :=
  EventuallyEq.rfl

/-- `(lpTwoEquivOfReal 𝕜 μ).symm` preserves almost-everywhere representatives. -/
theorem coeFn_lpTwoEquivOfReal_symm (μ : Measure Ω) (v : Lp 𝕜 (ENNReal.ofReal 2) μ) :
    ((lpTwoEquivOfReal 𝕜 μ).symm v : Ω → 𝕜) =ᵐ[μ] v :=
  EventuallyEq.rfl

/-- Hilbert–Schmidt integral operator `Lp 𝕜 2 μ₂ →L[𝕜] Lp 𝕜 2 μ₁` associated with a
square-integrable kernel `K` on `μ₁.prod μ₂`. -/
def hilleTamarkinTwoCLM {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [SFinite μ₂]
    (K : Ω₁ → Ω₂ → 𝕜) (hK : MemLp (uncurry K) 2 (μ₁.prod μ₂)) :
    Lp 𝕜 2 μ₂ →L[𝕜] Lp 𝕜 2 μ₁ :=
  (lpTwoEquivOfReal 𝕜 μ₁).symm.toLinearIsometry.toContinuousLinearMap.comp
    ((hilleTamarkinCLM K (isHilleTamarkinKernel_two_iff_memLp.1 hK)).comp
      (lpTwoEquivOfReal 𝕜 μ₂).toLinearIsometry.toContinuousLinearMap)

/-- Definitional expansion of `hilleTamarkinTwoCLM` via `lpTwoEquivOfReal` and
`hilleTamarkinCLM`. -/
theorem hilleTamarkinTwoCLM_def {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [SFinite μ₂]
    (K : Ω₁ → Ω₂ → 𝕜) (hK : MemLp (uncurry K) 2 (μ₁.prod μ₂)) :
    hilleTamarkinTwoCLM K hK =
      (lpTwoEquivOfReal 𝕜 μ₁).symm.toLinearIsometry.toContinuousLinearMap.comp
        ((hilleTamarkinCLM K (isHilleTamarkinKernel_two_iff_memLp.1 hK)).comp
          (lpTwoEquivOfReal 𝕜 μ₂).toLinearIsometry.toContinuousLinearMap) := by
  rfl

/-- `hilleTamarkinTwoCLM` acts `μ₁`-almost everywhere by `x ↦ ∫ y, K x y * u y ∂μ₂`. -/
theorem coeFn_hilleTamarkinTwoCLM {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [SFinite μ₂]
    (K : Ω₁ → Ω₂ → 𝕜) (hK : MemLp (uncurry K) 2 (μ₁.prod μ₂)) (u : Lp 𝕜 2 μ₂) :
    hilleTamarkinTwoCLM K hK u =ᵐ[μ₁] fun x ↦ ∫ y, K x y * u y ∂μ₂ := by
  refine (coeFn_lpTwoEquivOfReal_symm μ₁ _).trans
    ((coeFn_hilleTamarkinCLM (isHilleTamarkinKernel_two_iff_memLp.1 hK)
      (lpTwoEquivOfReal 𝕜 μ₂ u)).trans (.of_forall fun x ↦ ?_))
  exact integral_congr_ae ((coeFn_lpTwoEquivOfReal μ₂ u).mono fun y hy ↦ by dsimp only; rw [hy])

/-- Characterization of equality `hilleTamarkinTwoCLM K hK u = v` by `μ₁`-almost-everywhere
agreement with `x ↦ ∫ y, K x y * u y ∂μ₂`. -/
theorem hilleTamarkinTwoCLM_eq_iff {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [SFinite μ₂]
    (K : Ω₁ → Ω₂ → 𝕜) (hK : MemLp (uncurry K) 2 (μ₁.prod μ₂))
    {u : Lp 𝕜 2 μ₂} {v : Lp 𝕜 2 μ₁} :
    hilleTamarkinTwoCLM K hK u = v ↔ (fun x ↦ ∫ y, K x y * u y ∂μ₂) =ᵐ[μ₁] v :=
  ⟨fun h ↦ h ▸ (coeFn_hilleTamarkinTwoCLM K hK u).symm,
    fun h ↦ Lp.ext ((coeFn_hilleTamarkinTwoCLM K hK u).trans h)⟩

/-- `hilleTamarkinTwoCLM` depends only on the `(μ₁.prod μ₂)`-almost-everywhere equivalence class
of the kernel `K`. -/
theorem hilleTamarkinTwoCLM_congr_ae {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [SFinite μ₂]
    {K K' : Ω₁ → Ω₂ → 𝕜} (hK : MemLp (uncurry K) 2 (μ₁.prod μ₂))
    (hK' : MemLp (uncurry K') 2 (μ₁.prod μ₂)) (hEq : uncurry K =ᵐ[μ₁.prod μ₂] uncurry K') :
    hilleTamarkinTwoCLM K hK = hilleTamarkinTwoCLM K' hK' := by
  rw [hilleTamarkinTwoCLM_def, hilleTamarkinTwoCLM_def,
    hilleTamarkinCLM_congr_ae (isHilleTamarkinKernel_two_iff_memLp.1 hK)
      (isHilleTamarkinKernel_two_iff_memLp.1 hK') hEq]

/-- On `Lp 𝕜 2 μ`, `hilleTamarkinTwoCLM` coincides with `regularKernelCLM`. -/
theorem hilleTamarkinTwoCLM_eq_regularKernelCLM {μ : Measure Ω} [SFinite μ]
    (K : Ω → Ω → 𝕜) (hK : MemLp (uncurry K) 2 (μ.prod μ)) :
    hilleTamarkinTwoCLM K hK = regularKernelCLM K 2 (isRegularKernelLp_two_of_memLp hK) :=
  ContinuousLinearMap.ext fun u ↦
    ((regularKernelCLM_eq_iff _).2 (coeFn_hilleTamarkinTwoCLM K hK u).symm).symm

/-- Every `L²` Hilbert–Schmidt integral operator `hilleTamarkinTwoCLM K hK` is compact on
`σ`-finite measure spaces. -/
theorem isCompactOperator_hilleTamarkinTwoCLM {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [SigmaFinite μ₁] [SigmaFinite μ₂] (K : Ω₁ → Ω₂ → 𝕜) (hK : MemLp (uncurry K) 2 (μ₁.prod μ₂)) :
    IsCompactOperator (hilleTamarkinTwoCLM K hK) :=
  ((isCompactOperator_hilleTamarkinCLM
    (isHilleTamarkinKernel_two_iff_memLp.1 hK)).comp_clm
      (lpTwoEquivOfReal 𝕜 μ₂).toLinearIsometry.toContinuousLinearMap).clm_comp
      (lpTwoEquivOfReal 𝕜 μ₁).symm.toLinearIsometry.toContinuousLinearMap

/-- Hilbert–Schmidt operator-norm bound: the operator norm of `hilleTamarkinTwoCLM K hK` is at
most the `L²(μ₁.prod μ₂)` norm of `uncurry K`. -/
theorem norm_hilleTamarkinTwoCLM_le {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [SFinite μ₂]
    (K : Ω₁ → Ω₂ → 𝕜) (hK : MemLp (uncurry K) 2 (μ₁.prod μ₂)) :
    ‖hilleTamarkinTwoCLM K hK‖ ≤ (eLpNorm (uncurry K) 2 (μ₁.prod μ₂)).toReal := by
  have hK' := isHilleTamarkinKernel_two_iff_memLp.1 hK
  have hop : ‖hilleTamarkinTwoCLM K hK‖ ≤ ‖hilleTamarkinCLM K hK'‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u ↦ ?_
    rw [hilleTamarkinTwoCLM_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    simp only [LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.norm_map]
    simpa only [LinearIsometryEquiv.norm_map] using
      (hilleTamarkinCLM K hK').le_opNorm (lpTwoEquivOfReal 𝕜 μ₂ u)
  refine hop.trans ((norm_hilleTamarkinCLM_le hK').trans_eq ?_)
  congr 1
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hK.aestronglyMeasurable, h2]
  congr 1
  have hdiv : (2 : ℝ) / 2 = 1 := by norm_num
  simp_rw [hdiv, ENNReal.rpow_one]
  exact (lintegral_prod (fun z : Ω₁ × Ω₂ ↦ ‖uncurry K z‖ₑ ^ (2 : ℝ))
    (hK.aestronglyMeasurable.eNorm.pow_const (2 : ℝ))).symm

/-- Squared Hilbert–Schmidt operator-norm bound: `‖hilleTamarkinTwoCLM K hK‖ ^ 2` is bounded by
the Bochner integral `∫ z, ‖uncurry K z‖ ^ 2 ∂(μ₁.prod μ₂)`. -/
theorem norm_hilleTamarkinTwoCLM_sq_le {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [SFinite μ₂]
    (K : Ω₁ → Ω₂ → 𝕜) (hK : MemLp (uncurry K) 2 (μ₁.prod μ₂)) :
    ‖hilleTamarkinTwoCLM K hK‖ ^ 2 ≤ ∫ z : Ω₁ × Ω₂, ‖uncurry K z‖ ^ 2 ∂(μ₁.prod μ₂) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_hilleTamarkinTwoCLM_le K hK) 2).trans_eq ?_
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hK.aestronglyMeasurable, h2, ← ENNReal.toReal_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num
  have heq : ∫⁻ z : Ω₁ × Ω₂, ‖uncurry K z‖ₑ ^ 2 ∂(μ₁.prod μ₂) =
      ENNReal.ofReal (∫ z : Ω₁ × Ω₂, ‖uncurry K z‖ ^ 2 ∂(μ₁.prod μ₂)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hK.norm.integrable_sq
      (.of_forall fun _ ↦ sq_nonneg _)]
    exact lintegral_congr fun z ↦ by rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _) 2]
  rw [heq, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]

/-- Conjugate-transposing a square-integrable kernel preserves `MemLp ... 2` under the swapped
product measure `μ₂.prod μ₁`. -/
theorem memLp_conj_swap {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [SFinite μ₁] [SFinite μ₂]
    {K : Ω₁ → Ω₂ → 𝕜} (hK : MemLp (uncurry K) 2 (μ₁.prod μ₂)) :
    MemLp (uncurry fun y x ↦ star (K x y)) 2 (μ₂.prod μ₁) :=
  (hK.comp_measurePreserving Measure.measurePreserving_swap).star

/-- The Hilbert-space adjoint of `hilleTamarkinTwoCLM K hK` is the Hilbert–Schmidt integral
operator with conjugate-transposed kernel `(y, x) ↦ star (K x y)`. -/
theorem adjoint_hilleTamarkinTwoCLM {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [SFinite μ₁] [SFinite μ₂] (K : Ω₁ → Ω₂ → 𝕜) (hK : MemLp (uncurry K) 2 (μ₁.prod μ₂)) :
    (hilleTamarkinTwoCLM K hK).adjoint =
      hilleTamarkinTwoCLM (fun y x ↦ star (K x y)) (memLp_conj_swap hK) := by
  symm
  refine (ContinuousLinearMap.eq_adjoint_iff
    (hilleTamarkinTwoCLM (fun y x ↦ star (K x y)) (memLp_conj_swap hK))
    (hilleTamarkinTwoCLM K hK)).2 fun v u ↦ ?_
  have hLHS : ⟪hilleTamarkinTwoCLM (fun y x ↦ star (K x y)) (memLp_conj_swap hK) v, u⟫_𝕜 =
      ∫ y, (∫ x, K x y * star (v x) ∂μ₁) * u y ∂μ₂ := by
    rw [L2.inner_def]
    refine integral_congr_ae ((coeFn_hilleTamarkinTwoCLM _ (memLp_conj_swap hK) v).mono
      fun y hy ↦ ?_)
    dsimp only
    rw [RCLike.inner_apply', hy, RCLike.star_def, ← integral_conj]
    simp_rw [map_mul, ← RCLike.star_def, star_star]
  have hRHS : ⟪v, hilleTamarkinTwoCLM K hK u⟫_𝕜 =
      ∫ x, star (v x) * ∫ y, K x y * u y ∂μ₂ ∂μ₁ := by
    rw [L2.inner_def]
    refine integral_congr_ae ((coeFn_hilleTamarkinTwoCLM K hK u).mono fun x hx ↦ ?_)
    dsimp only
    rw [RCLike.inner_apply', hx, RCLike.star_def]
  have hv_star : MemLp (fun x ↦ star (v x)) 2 μ₁ := (Lp.memLp v).star
  have hF_int : Integrable (uncurry fun y x ↦ (K x y * star (v x)) * u y) (μ₂.prod μ₁) := by
    have h1 := integrable_prod_mul_of_memLp
      (F := fun y x ↦ K x y) (hK.comp_measurePreserving Measure.measurePreserving_swap)
      (Lp.memLp u) hv_star
    refine h1.congr (.of_forall fun ⟨y, x⟩ ↦ ?_)
    simp only [uncurry]
    ring
  rw [hLHS, hRHS]
  calc ∫ y, (∫ x, K x y * star (v x) ∂μ₁) * u y ∂μ₂
      = ∫ y, ∫ x, (K x y * star (v x)) * u y ∂μ₁ ∂μ₂ := by simp_rw [integral_mul_const]
    _ = ∫ x, ∫ y, (K x y * star (v x)) * u y ∂μ₂ ∂μ₁ := integral_integral_swap hF_int
    _ = ∫ x, star (v x) * ∫ y, K x y * u y ∂μ₂ ∂μ₁ := by
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        dsimp only
        rw [← integral_const_mul]
        exact integral_congr_ae (.of_forall fun y ↦ by ring)

/-- If a square-integrable kernel `K` on `μ.prod μ` is Hermitian almost everywhere, then
`hilleTamarkinTwoCLM K hK` is self-adjoint on `Lp 𝕜 2 μ`. -/
theorem isSelfAdjoint_hilleTamarkinTwoCLM_of_ae {μ : Measure Ω} [SFinite μ]
    {K : Ω → Ω → 𝕜} (hK : MemLp (uncurry K) 2 (μ.prod μ))
    (hSymm : ∀ᵐ z : Ω × Ω ∂(μ.prod μ), star (K z.2 z.1) = K z.1 z.2) :
    IsSelfAdjoint (hilleTamarkinTwoCLM K hK) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, adjoint_hilleTamarkinTwoCLM]
  exact hilleTamarkinTwoCLM_congr_ae (memLp_conj_swap hK) hK hSymm

/-- Concrete non-degenerate `L²(ℝ)` witness: the asymmetric indicator kernel
`K(x, y) = 1_{[0, 1]}(x) 1_{[1, 2]}(y)` is square-integrable on `ℝ × ℝ` and induces a compact
Hilbert–Schmidt operator `T` on `Lp ℝ 2 (volume : Measure ℝ)` satisfying `T ≠ 0`,
`T.adjoint ≠ T`, and exact operator norm `‖T‖ = 1`. -/
theorem exists_hilleTamarkinTwoCLM_adjoint_ne_and_norm_eq_one :
    ∃ (K : ℝ → ℝ → ℝ) (hK : MemLp (uncurry K) 2 ((volume : Measure ℝ).prod volume)),
      hilleTamarkinTwoCLM K hK ≠ 0 ∧
        (hilleTamarkinTwoCLM K hK).adjoint ≠ hilleTamarkinTwoCLM K hK ∧
        ‖hilleTamarkinTwoCLM K hK‖ = 1 := by
  let A : Set ℝ := Set.Icc 0 1
  let B : Set ℝ := Set.Icc 1 2
  have hA_meas : MeasurableSet A := measurableSet_Icc
  have hB_meas : MeasurableSet B := measurableSet_Icc
  have hvolA : (volume : Measure ℝ) A = 1 := by
    simp [A, Real.volume_Icc]
  have hvolB : (volume : Measure ℝ) B = 1 := by
    rw [Real.volume_Icc]
    norm_num
  let K : ℝ → ℝ → ℝ := fun x y ↦ A.indicator 1 x * B.indicator 1 y
  have hpq : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.2 (by norm_num)
  have hK_ht : IsHilleTamarkinKernel (volume : Measure ℝ) volume 2 2 K := by
    simpa [K] using isHilleTamarkinKernel_indicator_prod hpq (1 : ℝ) hA_meas hB_meas
      (by simp [hvolA]) (by simp [hvolB])
  have hK : MemLp (uncurry K) 2 ((volume : Measure ℝ).prod volume) :=
    isHilleTamarkinKernel_two_iff_memLp.2 hK_ht
  let e₀ : Lp ℝ 2 (volume : Measure ℝ) :=
    indicatorConstLp 2 hA_meas (by simp [hvolA]) (1 : ℝ)
  let e₁ : Lp ℝ 2 (volume : Measure ℝ) :=
    indicatorConstLp 2 hB_meas (by simp [hvolB]) (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top]
    simp [Measure.real, hvolA]
  have he₁_norm : ‖e₁‖ = 1 := by
    rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top]
    simp [Measure.real, hvolB]
  have hTe₁ : hilleTamarkinTwoCLM K hK e₁ = e₀ := by
    rw [hilleTamarkinTwoCLM_eq_iff]
    refine Filter.EventuallyEq.trans ?_ indicatorConstLp_coeFn.symm
    refine Filter.Eventually.of_forall fun x ↦ ?_
    dsimp only
    have hcongr : (fun y : ℝ ↦ K x y * e₁ y) =ᵐ[volume]
        fun y : ℝ ↦ A.indicator (1 : ℝ → ℝ) x * B.indicator (1 : ℝ → ℝ) y := by
      filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hB_meas)
        (hμs := by simp [hvolB]) (c := (1 : ℝ))] with y hy
      change A.indicator (1 : ℝ → ℝ) x * B.indicator (1 : ℝ → ℝ) y * e₁ y = _
      rw [hy]
      by_cases hyB : y ∈ B <;> simp [hyB]
    rw [integral_congr_ae hcongr, integral_const_mul, integral_indicator_one hB_meas]
    simp [Measure.real, hvolB, Pi.one_def]
  refine ⟨K, hK, ?_, ?_, ?_⟩
  · intro h0
    have : ‖e₀‖ = 0 := by rw [← hTe₁, h0, zero_apply, norm_zero]
    linarith
  · have hTe₀ : hilleTamarkinTwoCLM K hK e₀ = 0 := by
      rw [hilleTamarkinTwoCLM_eq_iff]
      refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_zero ℝ 2 volume).symm
      refine Filter.Eventually.of_forall fun x ↦ ?_
      dsimp only
      have hzero_ae : (fun y : ℝ ↦ K x y * e₀ y) =ᵐ[volume] 0 := by
        have hnot1 : ∀ᵐ y : ℝ ∂volume, y ≠ 1 := by
          rw [ae_iff]
          simp
        filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hA_meas)
          (hμs := by simp [hvolA]) (c := (1 : ℝ)), hnot1] with y hy hy1
        change A.indicator (1 : ℝ → ℝ) x * B.indicator (1 : ℝ → ℝ) y * e₀ y = 0
        rw [hy]
        by_cases hyA : y ∈ A
        · have hyB : y ∉ B := fun hB ↦ hy1 (le_antisymm hyA.2 hB.1)
          simp [hyB]
        · simp [hyA]
      exact integral_eq_zero_of_ae hzero_ae
    have hAdje₀ : (hilleTamarkinTwoCLM K hK).adjoint e₀ = e₁ := by
      rw [adjoint_hilleTamarkinTwoCLM, hilleTamarkinTwoCLM_eq_iff]
      refine Filter.EventuallyEq.trans ?_ indicatorConstLp_coeFn.symm
      refine Filter.Eventually.of_forall fun y ↦ ?_
      dsimp only
      have hcongr : (fun x : ℝ ↦ star (K x y) * e₀ x) =ᵐ[volume]
          fun x : ℝ ↦ B.indicator (1 : ℝ → ℝ) y * A.indicator (1 : ℝ → ℝ) x := by
        filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hA_meas)
          (hμs := by simp [hvolA]) (c := (1 : ℝ))] with x hx
        change (A.indicator (1 : ℝ → ℝ) x * B.indicator (1 : ℝ → ℝ) y) * e₀ x = _
        rw [hx]
        by_cases hxA : x ∈ A <;> simp [hxA, mul_comm]
      rw [integral_congr_ae hcongr, integral_const_mul, integral_indicator_one hA_meas]
      simp [Measure.real, hvolA, Pi.one_def]
    intro heq
    have h01 : e₁ = 0 := by rw [← hAdje₀, heq, hTe₀]
    rw [h01, norm_zero] at he₁_norm
    norm_num at he₁_norm
  · refine le_antisymm ?_ ?_
    · have hsq := norm_hilleTamarkinTwoCLM_sq_le K hK
      have hint_sq : ∫ z : ℝ × ℝ, ‖uncurry K z‖ ^ 2 ∂((volume : Measure ℝ).prod volume) = 1 := by
        have hfn : (fun z : ℝ × ℝ ↦ ‖uncurry K z‖ ^ 2) =
            (A ×ˢ B).indicator (1 : ℝ × ℝ → ℝ) := by
          ext ⟨x, y⟩
          by_cases hx : x ∈ A <;> by_cases hy : y ∈ B <;> simp [K, uncurry, hx, hy]
        rw [hfn, integral_indicator_one (hA_meas.prod hB_meas)]
        simp [Measure.real, Measure.prod_prod, hvolA, hvolB]
      rw [hint_sq] at hsq
      nlinarith [norm_nonneg (hilleTamarkinTwoCLM K hK)]
    · have hle := (hilleTamarkinTwoCLM K hK).le_opNorm e₁
      rw [hTe₁, he₀_norm, he₁_norm, mul_one] at hle
      exact hle

end L2HilbertSchmidt

end MeasureTheory
