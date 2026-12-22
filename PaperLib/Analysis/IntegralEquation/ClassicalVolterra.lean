module

public import PaperLib.Analysis.IntegralEquation.Compact
public import PaperLib.Analysis.Spectral.GeneralizedDrazin.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv

/-!
# The Classical Volterra Operator on $L^2([0, 1])$

Let $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ (`[RCLike 𝕜]`) and let $\mu$ denote Lebesgue
measure restricted to $[0, 1]$ (`MeasureTheory.unitIccMeasure`). Specializing the Hilbert–Schmidt
integral operator calculus to the causal triangle indicator
$K(x, y) = \mathbf{1}_{\{0 \le y \le x \le 1\}}$ yields the classical Volterra operator
$V \colon L^2([0, 1]; \mathbb{K}) \to L^2([0, 1]; \mathbb{K})$ satisfying
$(Vf)(x) = \int_0^x f(t)\,dt$ almost everywhere. This module develops its structural, spectral,
and norm theory: compactness, backward-integration adjoint, rank-one integration identity
$V + V^* = \mathcal{T}_{\mathbf{1}}$, unitary conjugation $U V U^{-1} = V^*$ under time reversal
$(Uf)(x) = f(1 - x)$, simplex iterated kernels
$K_n(x, y) = \frac{(x - y)^n}{n!}\mathbf{1}_{\{y \le x\}}$, factorial power decay
$\|V^n\| \le 1 / n!$, quasinilpotency, spectrum $\sigma_{\mathbb{K}}(V) = \{0\}$, Halmos's exact
norm formula $\|V\| = 2 / \pi$, non-normality, and non-nilpotency.

## Main declarations

- `MeasureTheory.volterraKernelL2`, `MeasureTheory.coeFn_volterraKernelL2`,
  `MeasureTheory.norm_volterraKernelL2_sq`, `MeasureTheory.norm_volterraKernelL2`: classical
  Volterra kernel $K \in L^2([0, 1]^2; \mathbb{K})$ and its $L^2$ norm $1 / \sqrt{2}$.
- `MeasureTheory.volterraL2CLM`, `MeasureTheory.coeFn_volterraL2CLM`,
  `MeasureTheory.coeFn_adjoint_volterraL2CLM`, `MeasureTheory.volterraL2CLM_add_adjoint`,
  `MeasureTheory.coeFn_volterraL2CLM_add_adjoint`, `MeasureTheory.isCompactOperator_volterraL2CLM`:
  classical Volterra operator $V$, almost-everywhere forward/backward interval-integral actions,
  rank-one sum $V + V^*$, and compactness.
- `MeasureTheory.measurePreserving_one_sub_unitIcc`, `MeasureTheory.unitIccRevLIE`,
  `MeasureTheory.coeFn_unitIccRevLIE`, `MeasureTheory.unitIccRevLIE_symm`,
  `MeasureTheory.unitIccRevLIE_conj_volterraL2CLM`,
  `MeasureTheory.volterraL2CLM_eq_unitIccRev_adjoint`: time-reversal linear isometric involution
  $(Uf)(x) = f(1 - x)$ and unitary conjugation between $V$ and $V^*$.
- `MeasureTheory.coeFn_iteratedKernelL2_volterraKernelL2`,
  `MeasureTheory.norm_iteratedKernelL2_volterraKernelL2_sq`,
  `MeasureTheory.norm_volterraL2CLM_pow_le`, `MeasureTheory.isQuasinilpotent_volterraL2CLM`,
  `MeasureTheory.spectrum_volterraL2CLM`, `MeasureTheory.isUnit_volterraL2CLM_sub_smul`,
  `MeasureTheory.isUnit_one_sub_smul_volterraL2CLM`: simplex iterated kernels, factorial power
  bounds, quasinilpotency, spectrum $\{0\}$, and global second-kind invertibility.
- `MeasureTheory.norm_volterraL2CLM`, `MeasureTheory.not_isStarNormal_volterraL2CLM`,
  `MeasureTheory.not_isNilpotent_volterraL2CLM`: Halmos's norm theorem $\|V\| = 2 / \pi$,
  non-normality, and non-nilpotency.

## References

* Thomas Ransford, *The norm of the resolvent of the Volterra operator*, arXiv:2206.09937 (2022)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set intervalIntegral
open scoped ENNReal Topology InnerProductSpace ComplexConjugate

namespace MeasureTheory

/-! ### Unit-interval measure and simplex-integral helpers -/

section Helpers

private lemma unitIccMeasure_eq : unitIccMeasure = volume.restrict (Icc (0 : ℝ) 1) := rfl

private lemma unitIccMeasure_eq_restrict_Ioo :
    unitIccMeasure = volume.restrict (Ioo (0 : ℝ) 1) :=
  Measure.restrict_congr_set Ioo_ae_eq_Icc.symm

private lemma unitIccMeasure_real_univ : unitIccMeasure.real univ = 1 := by
  rw [unitIccMeasure_eq, Measure.real, Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

private lemma ae_mem_unitIcc : ∀ᵐ x ∂unitIccMeasure, x ∈ Icc (0 : ℝ) 1 :=
  ae_restrict_mem measurableSet_Icc

private lemma ae_mem_unitIcc_prod :
    ∀ᵐ p : ℝ × ℝ ∂(unitIccMeasure.prod unitIccMeasure),
      p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Icc (0 : ℝ) 1 :=
  ((Measure.quasiMeasurePreserving_fst (μ := unitIccMeasure)
    (ν := unitIccMeasure)).tendsto_ae.eventually ae_mem_unitIcc).and
    ((Measure.quasiMeasurePreserving_snd (μ := unitIccMeasure)
      (ν := unitIccMeasure)).tendsto_ae.eventually ae_mem_unitIcc)

private lemma integral_unitIccMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) : ∫ x, g x ∂unitIccMeasure = ∫ x in (0 : ℝ)..1, g x := by
  rw [unitIccMeasure_eq, intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]

private lemma integral_indicator_Iic_unitIcc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ∫ t, (if t ≤ x then g t else 0) ∂unitIccMeasure = ∫ t in (0 : ℝ)..x, g t := by
  have hfun : (fun t ↦ if t ≤ x then g t else 0) = (Iic x).indicator g := by
    ext t; simp [Set.indicator, mem_Iic]
  have hset : Iic x ∩ Icc (0 : ℝ) 1 = Icc 0 x := by
    ext t; simp only [mem_inter_iff, mem_Iic, mem_Icc]
    exact ⟨fun ⟨htx, h0t, _⟩ ↦ ⟨h0t, htx⟩, fun ⟨h0t, htx⟩ ↦ ⟨htx, h0t, htx.trans hx.2⟩⟩
  rw [hfun, unitIccMeasure_eq, setIntegral_indicator measurableSet_Iic, inter_comm, hset,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx.1]

private lemma integral_indicator_Ici_unitIcc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ∫ t, (if x ≤ t then g t else 0) ∂unitIccMeasure = ∫ t in x..(1 : ℝ), g t := by
  have hfun : (fun t ↦ if x ≤ t then g t else 0) = (Ici x).indicator g := by
    ext t; simp [Set.indicator, mem_Ici]
  have hset : Icc (0 : ℝ) 1 ∩ Ici x = Icc x 1 := by
    ext t; simp only [mem_inter_iff, mem_Icc, mem_Ici]
    exact ⟨fun ⟨⟨_, ht1⟩, hxt⟩ ↦ ⟨hxt, ht1⟩, fun ⟨hxt, ht1⟩ ↦ ⟨⟨hx.1.trans hxt, ht1⟩, hxt⟩⟩
  rw [hfun, unitIccMeasure_eq, setIntegral_indicator measurableSet_Ici, hset,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx.2]

private lemma integral_volterraSimplex_pow (m : ℕ) :
    ∫ p : ℝ × ℝ, (if p.2 ≤ p.1 then (p.1 - p.2) ^ m else 0)
      ∂(unitIccMeasure.prod unitIccMeasure) = 1 / ((m + 1 : ℝ) * (m + 2)) := by
  have hmeas : Measurable fun p : ℝ × ℝ ↦ if p.2 ≤ p.1 then (p.1 - p.2) ^ m else 0 :=
    Measurable.ite (measurableSet_le measurable_snd measurable_fst)
      ((measurable_fst.sub measurable_snd).pow_const m) measurable_const
  have hint : Integrable (fun p : ℝ × ℝ ↦ if p.2 ≤ p.1 then (p.1 - p.2) ^ m else 0)
      (unitIccMeasure.prod unitIccMeasure) := by
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 ?_
    filter_upwards [ae_mem_unitIcc_prod] with p ⟨hp1, hp2⟩
    split_ifs with hle
    · rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (sub_nonneg.2 hle) _)]
      exact pow_le_one₀ (sub_nonneg.2 hle) (by linarith [hp1.2, hp2.1])
    · simp
  rw [integral_prod _ hint]
  have hslice : (fun x ↦ ∫ y, (if y ≤ x then (x - y) ^ m else 0) ∂unitIccMeasure) =ᵐ[unitIccMeasure]
      fun x ↦ x ^ (m + 1) / (m + 1 : ℝ) := by
    filter_upwards [ae_mem_unitIcc] with x hx
    rw [integral_indicator_Iic_unitIcc (fun y ↦ (x - y) ^ m) hx]
    have hsub := intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ m) x (a := 0) (b := x)
    simp only [sub_self, sub_zero] at hsub
    rw [hsub, integral_pow, zero_pow (Nat.succ_ne_zero m), sub_zero]
  rw [integral_congr_ae hslice, integral_unitIccMeasure, intervalIntegral.integral_div,
    integral_pow, one_pow, zero_pow (Nat.succ_ne_zero (m + 1)), sub_zero]
  push_cast
  field_simp
  ring

private lemma enorm_sq_eq_lintegral_enorm_sq {α 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace α]
    {μ : Measure α} (f : Lp 𝕜 2 μ) :
    ‖f‖ₑ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  have h : ‖f‖ₑ = eLpNorm f 2 μ := by
    rw [← ofReal_norm, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top f)]
  rw [h, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    (Lp.aestronglyMeasurable f)]
  simp only [ENNReal.toReal_ofNat, one_div, ENNReal.rpow_two]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, Nat.cast_ofNat, inv_mul_cancel₀ two_ne_zero,
    ENNReal.rpow_one]

private lemma norm_sq_lp_eq_integral_norm_sq {α 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace α]
    {μ : Measure α} (f : Lp 𝕜 2 μ) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have h : ∀ x, ⟪f x, f x⟫_𝕜 = ((‖f x‖ ^ 2 : ℝ) : 𝕜) := fun x ↦ by
    rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_pow]
  rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), L2.inner_def,
    integral_congr_ae (.of_forall h), _root_.integral_ofReal, RCLike.ofReal_re]

end Helpers

/-! ### 1. Classical Volterra $L^2$ kernel and induced bounded operator -/

section KernelAndOperator

/-- The causal triangle indicator $(x, y) \mapsto \mathbf{1}_{\{y \le x\}}$ belongs to
$L^2([0, 1]^2; \mathbb{K})$. -/
theorem memLp_volterraKernel (𝕜 : Type*) [RCLike 𝕜] :
    MemLp (fun p : ℝ × ℝ ↦ if p.2 ≤ p.1 then (1 : 𝕜) else 0) 2
      (unitIccMeasure.prod unitIccMeasure) := by
  have hm : Measurable (fun p : ℝ × ℝ ↦ if p.2 ≤ p.1 then (1 : 𝕜) else 0) :=
    Measurable.ite (measurableSet_le measurable_snd measurable_fst) measurable_const
      measurable_const
  refine MemLp.of_bound hm.aestronglyMeasurable 1 (.of_forall fun p ↦ ?_)
  split_ifs <;> simp

/-- **Classical Volterra $L^2$ kernel** $K \in L^2([0, 1]^2; \mathbb{K})$, representing the causal
triangle indicator $(x, y) \mapsto \mathbf{1}_{\{y \le x\}}$. -/
def volterraKernelL2 (𝕜 : Type*) [RCLike 𝕜] : Lp 𝕜 2 (unitIccMeasure.prod unitIccMeasure) :=
  (memLp_volterraKernel 𝕜).toLp (fun p : ℝ × ℝ ↦ if p.2 ≤ p.1 then (1 : 𝕜) else 0)

theorem volterraKernelL2_def (𝕜 : Type*) [RCLike 𝕜] :
    volterraKernelL2 𝕜 =
      (memLp_volterraKernel 𝕜).toLp (fun p : ℝ × ℝ ↦ if p.2 ≤ p.1 then (1 : 𝕜) else 0) := by
  rw [volterraKernelL2]

/-- `volterraKernelL2 𝕜` agrees almost everywhere on $[0, 1]^2$ with
$(x, y) \mapsto \mathbf{1}_{\{y \le x\}}$. -/
theorem coeFn_volterraKernelL2 (𝕜 : Type*) [RCLike 𝕜] :
    (volterraKernelL2 𝕜 : ℝ × ℝ → 𝕜) =ᵐ[unitIccMeasure.prod unitIccMeasure]
      fun p : ℝ × ℝ ↦ if p.2 ≤ p.1 then (1 : 𝕜) else 0 := by
  rw [volterraKernelL2_def]
  exact (memLp_volterraKernel 𝕜).coeFn_toLp

/-- Squared $L^2$ norm of the classical Volterra kernel: $\|K\|_{L^2([0, 1]^2)}^2 = 1 / 2$. -/
theorem norm_volterraKernelL2_sq (𝕜 : Type*) [RCLike 𝕜] :
    ‖volterraKernelL2 𝕜‖ ^ 2 = 1 / 2 := by
  rw [norm_sq_lp_eq_integral_norm_sq]
  have hae : (fun p : ℝ × ℝ ↦ ‖volterraKernelL2 𝕜 p‖ ^ 2) =ᵐ[unitIccMeasure.prod unitIccMeasure]
      fun p : ℝ × ℝ ↦ if p.2 ≤ p.1 then (p.1 - p.2) ^ 0 else 0 := by
    filter_upwards [coeFn_volterraKernelL2 𝕜] with p hp
    rw [hp]; split_ifs <;> simp
  rw [integral_congr_ae hae, integral_volterraSimplex_pow 0]
  norm_num

/-- $L^2$ norm of the classical Volterra kernel: $\|K\|_{L^2([0, 1]^2)} = 1 / \sqrt{2}$. -/
@[simp, grind =]
theorem norm_volterraKernelL2 (𝕜 : Type*) [RCLike 𝕜] :
    ‖volterraKernelL2 𝕜‖ = 1 / √2 := by
  rw [← Real.sqrt_sq (norm_nonneg (volterraKernelL2 𝕜)), norm_volterraKernelL2_sq,
    Real.sqrt_div zero_le_one, Real.sqrt_one]

/-- **Classical Volterra operator** $V \colon L^2([0, 1]; \mathbb{K}) \to L^2([0, 1]; \mathbb{K})$,
defined as the Hilbert–Schmidt integral operator with kernel `volterraKernelL2 𝕜`. -/
def volterraL2CLM (𝕜 : Type*) [RCLike 𝕜] :
    Lp 𝕜 2 unitIccMeasure →L[𝕜] Lp 𝕜 2 unitIccMeasure :=
  hilbertSchmidtIntegralCLM (volterraKernelL2 𝕜)

theorem volterraL2CLM_def (𝕜 : Type*) [RCLike 𝕜] :
    volterraL2CLM 𝕜 = hilbertSchmidtIntegralCLM (volterraKernelL2 𝕜) := by
  rw [volterraL2CLM]

/-- **Compactness of the classical Volterra operator** on $L^2([0, 1]; \mathbb{K})$. -/
theorem isCompactOperator_volterraL2CLM (𝕜 : Type*) [RCLike 𝕜] :
    IsCompactOperator (volterraL2CLM 𝕜) := by
  rw [volterraL2CLM_def]
  exact isCompactOperator_hilbertSchmidtIntegralCLM (volterraKernelL2 𝕜)

/-- Almost-everywhere forward primitive formula for the classical Volterra operator:
$(Vf)(x) = \int_0^x f(t)\,dt$ for almost every $x \in [0, 1]$. -/
theorem coeFn_volterraL2CLM {𝕜 : Type*} [RCLike 𝕜] (f : Lp 𝕜 2 unitIccMeasure) :
    (volterraL2CLM 𝕜 f : ℝ → 𝕜) =ᵐ[unitIccMeasure] fun x ↦ ∫ t in (0 : ℝ)..x, f t := by
  rw [volterraL2CLM_def]
  filter_upwards [coeFn_hilbertSchmidtIntegralCLM (volterraKernelL2 𝕜) f,
    Measure.ae_ae_of_ae_prod (coeFn_volterraKernelL2 𝕜), ae_mem_unitIcc] with x hVx hKx hx
  rw [hVx]
  have hint : ∫ t, volterraKernelL2 𝕜 (x, t) * f t ∂unitIccMeasure =
      ∫ t, (if t ≤ x then f t else 0) ∂unitIccMeasure :=
    integral_congr_ae (hKx.mono fun t ht ↦ by
      dsimp only at ht ⊢; rw [ht]; split_ifs <;> simp)
  rw [hint, integral_indicator_Iic_unitIcc f hx]

private theorem coeFn_adjointKernelL2_volterraKernelL2 (𝕜 : Type*) [RCLike 𝕜] :
    (adjointKernelL2 (volterraKernelL2 𝕜) : ℝ × ℝ → 𝕜) =ᵐ[unitIccMeasure.prod unitIccMeasure]
      fun q : ℝ × ℝ ↦ if q.1 ≤ q.2 then (1 : 𝕜) else 0 := by
  filter_upwards [coeFn_adjointKernelL2 (volterraKernelL2 𝕜),
    (Measure.measurePreserving_swap (μ := unitIccMeasure)
      (ν := unitIccMeasure)).quasiMeasurePreserving.ae_eq_comp (coeFn_volterraKernelL2 𝕜)]
    with q hstar hswap
  have hswap' : volterraKernelL2 𝕜 q.swap = if q.1 ≤ q.2 then (1 : 𝕜) else 0 := hswap
  rw [hstar, hswap']
  split_ifs <;> simp

/-- Almost-everywhere backward primitive formula for the adjoint Volterra operator:
$(V^* f)(x) = \int_x^1 f(t)\,dt$ for almost every $x \in [0, 1]$. -/
theorem coeFn_adjoint_volterraL2CLM {𝕜 : Type*} [RCLike 𝕜] (f : Lp 𝕜 2 unitIccMeasure) :
    ((volterraL2CLM 𝕜).adjoint f : ℝ → 𝕜) =ᵐ[unitIccMeasure] fun x ↦ ∫ t in x..(1 : ℝ), f t := by
  rw [volterraL2CLM_def, adjoint_hilbertSchmidtIntegralCLM]
  filter_upwards [coeFn_hilbertSchmidtIntegralCLM (adjointKernelL2 (volterraKernelL2 𝕜)) f,
    Measure.ae_ae_of_ae_prod (coeFn_adjointKernelL2_volterraKernelL2 𝕜), ae_mem_unitIcc]
    with x hVx hKx hx
  rw [hVx]
  have hint : ∫ t, adjointKernelL2 (volterraKernelL2 𝕜) (x, t) * f t ∂unitIccMeasure =
      ∫ t, (if x ≤ t then f t else 0) ∂unitIccMeasure :=
    integral_congr_ae (hKx.mono fun t ht ↦ by
      dsimp only at ht ⊢; rw [ht]; split_ifs <;> simp)
  rw [hint, integral_indicator_Ici_unitIcc f hx]

/-- **Rank-one integration identity**: $V + V^*$ equals the Hilbert–Schmidt operator with
constant-$1$ kernel on $[0, 1]^2$. -/
theorem volterraL2CLM_add_adjoint (𝕜 : Type*) [RCLike 𝕜] :
    volterraL2CLM 𝕜 + (volterraL2CLM 𝕜).adjoint =
      hilbertSchmidtIntegralCLM (Lp.const 2 (unitIccMeasure.prod unitIccMeasure) (1 : 𝕜)) := by
  rw [volterraL2CLM_def, adjoint_hilbertSchmidtIntegralCLM, ← map_add]
  congr 1
  have hm_ne : MeasurableSet {p : ℝ × ℝ | p.1 ≠ p.2} :=
    Set.compl_ofPred (fun p : ℝ × ℝ ↦ p.1 = p.2) ▸
      (measurableSet_eq_fun measurable_fst measurable_snd).compl
  have hdiag : ∀ᵐ p : ℝ × ℝ ∂(unitIccMeasure.prod unitIccMeasure), p.1 ≠ p.2 := by
    rw [Measure.ae_prod_iff_ae_ae hm_ne]
    refine .of_forall fun x ↦ ?_
    rw [eventually_iff, mem_ae_iff, show {y : ℝ | x ≠ y}ᶜ = {x} by ext y; simp [eq_comm]]
    exact nonpos_iff_eq_zero.1 ((Measure.restrict_apply_le _ {x}).trans_eq Real.volume_singleton)
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_add (volterraKernelL2 𝕜) (adjointKernelL2 (volterraKernelL2 𝕜)),
    coeFn_volterraKernelL2 𝕜, coeFn_adjointKernelL2_volterraKernelL2 𝕜,
    Lp.coeFn_const 2 (unitIccMeasure.prod unitIccMeasure) (1 : 𝕜), hdiag]
    with p hadd hK hKstar h1 hne
  rw [hadd, Pi.add_apply, hK, hKstar, h1, Function.const_apply]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hnot : ¬ p.2 ≤ p.1 := not_le.2 hlt
    simp [hnot, hlt.le]
  · have hnot : ¬ p.1 ≤ p.2 := not_le.2 hgt
    simp [hnot, hgt.le]

/-- Almost-everywhere action of $V + V^*$ as total integration over $[0, 1]$. -/
theorem coeFn_volterraL2CLM_add_adjoint {𝕜 : Type*} [RCLike 𝕜] (f : Lp 𝕜 2 unitIccMeasure) :
    ((volterraL2CLM 𝕜 + (volterraL2CLM 𝕜).adjoint) f : ℝ → 𝕜) =ᵐ[unitIccMeasure]
      fun _ ↦ ∫ t in (0 : ℝ)..(1 : ℝ), f t := by
  rw [volterraL2CLM_add_adjoint]
  filter_upwards [coeFn_hilbertSchmidtIntegralCLM
      (Lp.const 2 (unitIccMeasure.prod unitIccMeasure) (1 : 𝕜)) f,
    Measure.ae_ae_of_ae_prod (Lp.coeFn_const 2 (unitIccMeasure.prod unitIccMeasure) (1 : 𝕜))]
    with x hTx h1x
  rw [hTx, ← integral_unitIccMeasure]
  exact integral_congr_ae (h1x.mono fun t ht ↦ by
    change Lp.const 2 (unitIccMeasure.prod unitIccMeasure) (1 : 𝕜) (x, t) * f t = f t
    rw [ht, Function.const_apply, one_mul])

end KernelAndOperator

/-! ### 2. Time-reversal unitary involution and adjoint conjugation -/

section TimeReversal

/-- The affine reflection $x \mapsto 1 - x$ preserves restricted Lebesgue measure on $[0, 1]$. -/
theorem measurePreserving_one_sub_unitIcc :
    MeasurePreserving (fun x : ℝ ↦ 1 - x) unitIccMeasure unitIccMeasure := by
  have hm : Measurable fun x : ℝ ↦ 1 - x := by fun_prop
  have hneg : MeasurePreserving (fun x : ℝ ↦ -1 * x) volume volume :=
    ⟨by fun_prop, by simpa using Real.map_volume_mul_left (a := (-1 : ℝ)) (by norm_num)⟩
  have hvol : Measure.map (fun x : ℝ ↦ 1 - x) volume = volume := by
    have hcomp := ((measurePreserving_add_left (volume : Measure ℝ) 1).comp hneg).map_eq
    simpa [Function.comp_def, sub_eq_add_neg] using hcomp
  have hpre : ∀ s : Set ℝ,
      (fun x : ℝ ↦ 1 - x) ⁻¹' s ∩ Icc 0 1 = (fun x : ℝ ↦ 1 - x) ⁻¹' (s ∩ Icc 0 1) := fun s ↦ by
    ext x; simp only [mem_inter_iff, mem_preimage, mem_Icc]
    exact ⟨fun ⟨hs, h1, h2⟩ ↦ ⟨hs, by linarith, by linarith⟩,
      fun ⟨hs, h1, h2⟩ ↦ ⟨hs, by linarith, by linarith⟩⟩
  refine ⟨hm, ?_⟩; ext s hs
  rw [Measure.map_apply hm hs, unitIccMeasure_eq, Measure.restrict_apply (hs.preimage hm),
    Measure.restrict_apply hs, hpre, ← Measure.map_apply hm (hs.inter measurableSet_Icc), hvol]

/-- **Time-reversal linear isometric involution** $U \colon L^2([0, 1]; \mathbb{K}) \simeqₗᵢ
L^2([0, 1]; \mathbb{K})$ sending $f$ to $x \mapsto f(1 - x)$ almost everywhere. -/
def unitIccRevLIE (𝕜 : Type*) [RCLike 𝕜] :
    Lp 𝕜 2 unitIccMeasure ≃ₗᵢ[𝕜] Lp 𝕜 2 unitIccMeasure :=
  Lp.compMeasurePreservingₗᵢEquiv 𝕜 measurePreserving_one_sub_unitIcc
    measurePreserving_one_sub_unitIcc
    (Filter.EventuallyEq.of_eq (funext fun x ↦ by dsimp only [Function.comp_apply, id_eq]; ring))

theorem unitIccRevLIE_def (𝕜 : Type*) [RCLike 𝕜] (f : Lp 𝕜 2 unitIccMeasure) :
    unitIccRevLIE 𝕜 f =
      Lp.compMeasurePreserving (fun x : ℝ ↦ 1 - x) measurePreserving_one_sub_unitIcc f := by
  rw [unitIccRevLIE, Lp.compMeasurePreservingₗᵢEquiv_apply]

/-- `unitIccRevLIE 𝕜 f` agrees almost everywhere on $[0, 1]$ with $x \mapsto f(1 - x)$. -/
theorem coeFn_unitIccRevLIE {𝕜 : Type*} [RCLike 𝕜] (f : Lp 𝕜 2 unitIccMeasure) :
    (unitIccRevLIE 𝕜 f : ℝ → 𝕜) =ᵐ[unitIccMeasure] fun x ↦ f (1 - x) := by
  rw [unitIccRevLIE_def]
  exact Lp.coeFn_compMeasurePreserving f measurePreserving_one_sub_unitIcc

/-- Time reversal on $L^2([0, 1]; \mathbb{K})$ equals its own inverse: $U^{-1} = U$. -/
@[simp, grind =]
theorem unitIccRevLIE_symm (𝕜 : Type*) [RCLike 𝕜] :
    (unitIccRevLIE 𝕜).symm = unitIccRevLIE 𝕜 := by
  refine LinearIsometryEquiv.ext fun f ↦ ?_
  rw [unitIccRevLIE, Lp.compMeasurePreservingₗᵢEquiv_symm_apply,
    Lp.compMeasurePreservingₗᵢEquiv_apply]

@[simp, grind =]
theorem unitIccRevLIE_unitIccRevLIE {𝕜 : Type*} [RCLike 𝕜] (f : Lp 𝕜 2 unitIccMeasure) :
    unitIccRevLIE 𝕜 (unitIccRevLIE 𝕜 f) = f := by
  have h := (unitIccRevLIE 𝕜).symm_apply_apply f
  rwa [unitIccRevLIE_symm] at h

/-- **Time-reversal unitary conjugation of the Volterra operator**: $U V U^{-1} = V^*$. -/
theorem unitIccRevLIE_conj_volterraL2CLM (𝕜 : Type*) [RCLike 𝕜] :
    (unitIccRevLIE 𝕜).toContinuousLinearEquiv.toContinuousLinearMap ∘L volterraL2CLM 𝕜 ∘L
      (unitIccRevLIE 𝕜).symm.toContinuousLinearEquiv.toContinuousLinearMap =
      (volterraL2CLM 𝕜).adjoint := by
  refine ContinuousLinearMap.ext fun f ↦ Lp.ext ?_
  have hsymm : ((unitIccRevLIE 𝕜).symm f : Lp 𝕜 2 unitIccMeasure) = unitIccRevLIE 𝕜 f := by
    rw [unitIccRevLIE_symm]
  set g : Lp 𝕜 2 unitIccMeasure := unitIccRevLIE 𝕜 f
  have hg_Icc : ∀ᵐ t ∂volume, t ∈ Icc (0 : ℝ) 1 → g t = f (1 - t) :=
    (ae_restrict_iff' measurableSet_Icc).1 (coeFn_unitIccRevLIE f)
  filter_upwards [coeFn_unitIccRevLIE (volterraL2CLM 𝕜 g),
    measurePreserving_one_sub_unitIcc.quasiMeasurePreserving.ae_eq_comp
      (coeFn_volterraL2CLM g),
    coeFn_adjoint_volterraL2CLM f, ae_mem_unitIcc] with x hUx hVx hVstar hx
  change (unitIccRevLIE 𝕜 (volterraL2CLM 𝕜 ((unitIccRevLIE 𝕜).symm f)) : ℝ → 𝕜) x =
    ((volterraL2CLM 𝕜).adjoint f : ℝ → 𝕜) x
  rw [hsymm]
  have hVx' : (volterraL2CLM 𝕜 g : ℝ → 𝕜) (1 - x) = ∫ t in (0 : ℝ)..(1 - x), g t := hVx
  rw [hUx, hVx', hVstar]
  have h1x : 1 - x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hcongr : ∫ t in (0 : ℝ)..(1 - x), g t = ∫ t in (0 : ℝ)..(1 - x), f (1 - t) := by
    refine intervalIntegral.integral_congr_ae (hg_Icc.mono fun t ht hmem ↦ ht ?_)
    exact (uIoc_subset_uIcc.trans (uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ h1x)) hmem
  have hcomp := (intervalIntegral.integral_comp_sub_left (fun u ↦ f (1 - u)) (1 : ℝ)
    (a := x) (b := 1)).symm
  simp only [sub_self, sub_sub_cancel] at hcomp
  exact hcongr.trans hcomp

/-- Inverse time-reversal conjugation formula: $V = U^{-1} V^* U$. -/
theorem volterraL2CLM_eq_unitIccRev_adjoint (𝕜 : Type*) [RCLike 𝕜] :
    volterraL2CLM 𝕜 =
      (unitIccRevLIE 𝕜).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
        (volterraL2CLM 𝕜).adjoint ∘L
        (unitIccRevLIE 𝕜).toContinuousLinearEquiv.toContinuousLinearMap := by
  rw [← unitIccRevLIE_conj_volterraL2CLM 𝕜]
  ext f
  simp

end TimeReversal

/-! ### 3. Iterated Volterra kernels, factorial decay, quasinilpotency, and spectrum -/

section IteratedAndSpectrum

/-- **Closed-form simplex formula for iterated Volterra $L^2$ kernels**: for every
$n \in \mathbb{N}$, $K^{\diamond (n + 1)}(x, y) = \frac{(x - y)^n}{n!}\,\mathbf{1}_{\{y \le x\}}$
almost everywhere on $[0, 1]^2$. -/
theorem coeFn_iteratedKernelL2_volterraKernelL2 {𝕜 : Type*} [RCLike 𝕜] (n : ℕ) :
    (iteratedKernelL2 (volterraKernelL2 𝕜) n : ℝ × ℝ → 𝕜) =ᵐ[unitIccMeasure.prod unitIccMeasure]
      fun p ↦ if p.2 ≤ p.1 then (((p.1 - p.2) ^ n / (n.factorial : ℝ) : ℝ) : 𝕜) else 0 := by
  induction n with
  | zero =>
    filter_upwards [coeFn_volterraKernelL2 𝕜] with p hp
    simpa using hp
  | succ n ih =>
    have hf : ∀ᵐ p : ℝ × ℝ ∂(unitIccMeasure.prod unitIccMeasure), ∀ᵐ z ∂unitIccMeasure,
        volterraKernelL2 𝕜 (p.1, z) = if z ≤ p.1 then (1 : 𝕜) else 0 :=
      (Measure.quasiMeasurePreserving_fst (μ := unitIccMeasure)
        (ν := unitIccMeasure)).tendsto_ae.eventually
        (Measure.ae_ae_of_ae_prod (coeFn_volterraKernelL2 𝕜))
    have hs : ∀ᵐ p : ℝ × ℝ ∂(unitIccMeasure.prod unitIccMeasure), ∀ᵐ z ∂unitIccMeasure,
        iteratedKernelL2 (volterraKernelL2 𝕜) n (z, p.2) =
          if p.2 ≤ z then (((z - p.2) ^ n / (n.factorial : ℝ) : ℝ) : 𝕜) else 0 :=
      (Measure.quasiMeasurePreserving_snd (μ := unitIccMeasure)
        (ν := unitIccMeasure)).tendsto_ae.eventually
        (Measure.ae_ae_of_ae_prod <|
          (Measure.measurePreserving_swap (μ := unitIccMeasure)
            (ν := unitIccMeasure)).quasiMeasurePreserving.ae_eq_comp ih)
    filter_upwards [coeFn_compKernelL2 (volterraKernelL2 𝕜)
      (iteratedKernelL2 (volterraKernelL2 𝕜) n), hf, hs, ae_mem_unitIcc_prod]
      with p hcomp hp1 hp2 hmem
    rcases hmem with ⟨hx, hy⟩
    change compKernelL2 (volterraKernelL2 𝕜) (iteratedKernelL2 (volterraKernelL2 𝕜) n) p = _
    rw [hcomp]
    have hint : ∫ z, volterraKernelL2 𝕜 (p.1, z) *
        iteratedKernelL2 (volterraKernelL2 𝕜) n (z, p.2) ∂unitIccMeasure =
        ∫ z, (((if p.2 ≤ z ∧ z ≤ p.1 then (z - p.2) ^ n / (n.factorial : ℝ) else 0 : ℝ)) : 𝕜)
          ∂unitIccMeasure := by
      refine integral_congr_ae ((hp1.and hp2).mono fun z ⟨hz1, hz2⟩ ↦ ?_)
      dsimp only at hz1 hz2 ⊢
      rw [hz1, hz2]
      by_cases h1 : p.2 ≤ z <;> by_cases h2 : z ≤ p.1 <;> simp [h1, h2]
    rw [hint, _root_.integral_ofReal]
    split_ifs with hle
    · congr 1
      have hfun : (fun z : ℝ ↦ if p.2 ≤ z ∧ z ≤ p.1 then (z - p.2) ^ n / (n.factorial : ℝ)
          else 0) = (Icc p.2 p.1).indicator (fun z ↦ (z - p.2) ^ n / (n.factorial : ℝ)) := by
        ext z; simp [Set.indicator, mem_Icc]
      have hset : Icc (0 : ℝ) 1 ∩ Icc p.2 p.1 = Icc p.2 p.1 :=
        inter_eq_right.2 (Icc_subset_Icc hy.1 hx.2)
      rw [hfun, unitIccMeasure_eq, setIntegral_indicator measurableSet_Icc, hset,
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle,
        intervalIntegral.integral_div]
      have hsh := intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u ^ n) p.2
        (a := p.2) (b := p.1)
      simp only [sub_self] at hsh
      rw [hsh, integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero, Nat.factorial_succ]
      field_simp
      push_cast
      ring
    · have hzero : (fun z : ℝ ↦
          if p.2 ≤ z ∧ z ≤ p.1 then (z - p.2) ^ n / (n.factorial : ℝ) else 0) = fun _ ↦ 0 := by
        ext z; simp only [ite_eq_right_iff]; intro ⟨h1, h2⟩
        exact absurd (h1.trans h2) hle
      rw [hzero, MeasureTheory.integral_zero, RCLike.ofReal_zero]

/-- Exact squared $L^2$ norm of the iterated Volterra kernels:
$\|K^{\diamond (n + 1)}\|_{L^2([0, 1]^2)}^2 = \frac{1}{(2n + 1)(2n + 2)(n!)^2}$. -/
theorem norm_iteratedKernelL2_volterraKernelL2_sq (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    ‖iteratedKernelL2 (volterraKernelL2 𝕜) n‖ ^ 2 =
      1 / (((2 * n + 1 : ℝ) * (2 * n + 2)) * (n.factorial : ℝ) ^ 2) := by
  set μ₂ := unitIccMeasure.prod unitIccMeasure
  rw [norm_sq_lp_eq_integral_norm_sq]
  have hae : (fun p : ℝ × ℝ ↦ ‖iteratedKernelL2 (volterraKernelL2 𝕜) n p‖ ^ 2) =ᵐ[μ₂]
      fun p : ℝ × ℝ ↦ (1 / (n.factorial : ℝ) ^ 2) *
        (if p.2 ≤ p.1 then (p.1 - p.2) ^ (2 * n) else 0) := by
    filter_upwards [coeFn_iteratedKernelL2_volterraKernelL2 (𝕜 := 𝕜) n] with p hp
    rw [hp]
    split_ifs with hle
    · rw [RCLike.norm_ofReal, abs_of_nonneg (div_nonneg (pow_nonneg (sub_nonneg.2 hle) _)
        (Nat.cast_nonneg _)), div_pow, ← pow_mul, mul_comm 2 n]
      ring
    · simp
  rw [integral_congr_ae hae, integral_const_mul, integral_volterraSimplex_pow (2 * n)]
  push_cast
  field_simp

/-- **Factorial operator-norm decay of the classical Volterra operator**:
$\|V^n\| \le 1 / n!$ for every $n \in \mathbb{N}$. -/
theorem norm_volterraL2CLM_pow_le (𝕜 : Type*) [RCLike 𝕜] :
    ∀ n : ℕ, ‖(volterraL2CLM 𝕜) ^ n‖ ≤ 1 / (n.factorial : ℝ)
  | 0 => by
    rw [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by simp
  | n + 1 => by
    rw [volterraL2CLM_def, ← hilbertSchmidtIntegralCLM_iteratedKernelL2]
    refine (norm_hilbertSchmidtIntegralCLM_apply_le _).trans ?_
    have hsq : ‖iteratedKernelL2 (volterraKernelL2 𝕜) n‖ ^ 2 ≤
        (1 / ((n + 1).factorial : ℝ)) ^ 2 := by
      rw [norm_iteratedKernelL2_volterraKernelL2_sq, one_div_pow]
      have hfac : ((n + 1).factorial : ℝ) ^ 2 ≤
          ((2 * n + 1 : ℝ) * (2 * n + 2)) * (n.factorial : ℝ) ^ 2 := by
        rw [Nat.factorial_succ, Nat.cast_mul, mul_pow]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        push_cast
        nlinarith
      exact one_div_le_one_div_of_le (by positivity) hfac
    simpa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity :
      (0 : ℝ) ≤ 1 / ((n + 1).factorial : ℝ))] using sq_le_sq.1 hsq

/-- **Quasinilpotency of the classical Volterra operator**:
$\lim_{n \to \infty} \|V^n\|^{1/n} = 0$. -/
theorem isQuasinilpotent_volterraL2CLM (𝕜 : Type*) [RCLike 𝕜] :
    IsQuasinilpotent (volterraL2CLM 𝕜) := by
  rw [isQuasinilpotent_iff_tendsto_norm_pow_rpow]
  refine tendsto_order.2 ⟨fun b hb ↦ .of_forall fun _ ↦ hb.trans_le (by positivity), fun ε hε ↦ ?_⟩
  set M : ℝ := 2 / ε
  have hM : 0 < M := by positivity
  have htend : Tendsto (fun n : ℕ ↦ Real.exp M ^ (n : ℝ)⁻¹ * M⁻¹) atTop (𝓝 (1 * M⁻¹)) :=
    (((Real.continuous_const_rpow (Real.exp_pos M).ne').tendsto' 0 1 (Real.rpow_zero _)).comp
      tendsto_inv_atTop_nhds_zero_nat).mul_const M⁻¹
  have hlim_lt : 1 * M⁻¹ < ε := by
    have : M⁻¹ = ε / 2 := by simp [M]
    linarith
  filter_upwards [htend.eventually_lt_const hlim_lt, eventually_ne_atTop 0] with n hn hn0
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn0)
  have hfac : 1 / (n.factorial : ℝ) ≤ Real.exp M * M⁻¹ ^ n := by
    have hexp := Real.pow_div_factorial_le_exp (hx := hM.le) (n := n)
    have hMn : 0 < M ^ n := pow_pos hM n
    rw [inv_pow]
    exact (div_le_iff₀ (by positivity)).2 <| by
      calc (1 : ℝ) = M ^ n * (M ^ n)⁻¹ := (mul_inv_cancel₀ hMn.ne').symm
        _ ≤ (Real.exp M * n.factorial) * (M ^ n)⁻¹ :=
          mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).1 hexp) (inv_nonneg.2 hMn.le)
        _ = Real.exp M * (M ^ n)⁻¹ * n.factorial := by ring
  calc ‖volterraL2CLM 𝕜 ^ n‖ ^ (n : ℝ)⁻¹
      ≤ (1 / (n.factorial : ℝ)) ^ (n : ℝ)⁻¹ :=
        Real.rpow_le_rpow (by positivity) (norm_volterraL2CLM_pow_le 𝕜 n) (by positivity)
    _ ≤ (Real.exp M * M⁻¹ ^ n) ^ (n : ℝ)⁻¹ :=
        Real.rpow_le_rpow (by positivity) hfac (by positivity)
    _ = Real.exp M ^ (n : ℝ)⁻¹ * M⁻¹ := by
        rw [Real.mul_rpow (Real.exp_pos M).le (by positivity),
          ← Real.rpow_natCast M⁻¹ n, ← Real.rpow_mul (inv_nonneg.2 hM.le),
          mul_inv_cancel₀ hn_pos.ne', Real.rpow_one]
    _ < ε := hn

/-- For every nonzero scalar $\mu \in \mathbb{K}$, $V - \mu I$ is invertible in
$\mathcal{L}(L^2([0, 1]; \mathbb{K}))$. -/
theorem isUnit_volterraL2CLM_sub_smul {𝕜 : Type*} [RCLike 𝕜] {μ : 𝕜} (hμ : μ ≠ 0) :
    IsUnit (volterraL2CLM 𝕜 -
      μ • (1 : Lp 𝕜 2 unitIccMeasure →L[𝕜] Lp 𝕜 2 unitIccMeasure)) := by
  simpa [Algebra.algebraMap_eq_smul_one] using (isQuasinilpotent_volterraL2CLM 𝕜).isUnit_sub_smul hμ

/-- For every scalar $\nu \in \mathbb{K}$, $I - \nu V$ is invertible in
$\mathcal{L}(L^2([0, 1]; \mathbb{K}))$. -/
theorem isUnit_one_sub_smul_volterraL2CLM {𝕜 : Type*} [RCLike 𝕜] (ν : 𝕜) :
    IsUnit ((1 : Lp 𝕜 2 unitIccMeasure →L[𝕜] Lp 𝕜 2 unitIccMeasure) -
      ν • volterraL2CLM 𝕜) :=
  ((isQuasinilpotent_volterraL2CLM 𝕜).smul ν).isUnit_one_sub

/-- **Spectrum of the classical Volterra operator**: $\sigma_{\mathbb{K}}(V) = \{0\}$ over
$\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$. -/
@[simp, grind =]
theorem spectrum_volterraL2CLM (𝕜 : Type*) [RCLike 𝕜] :
    spectrum 𝕜 (volterraL2CLM 𝕜) = {0} := by
  refine Subset.antisymm (fun μ hμ ↦ ?_) (singleton_subset_iff.2 ?_)
  · rw [mem_singleton_iff]
    by_contra hne
    exact spectrum.notMem_iff.2 ((isQuasinilpotent_volterraL2CLM 𝕜).isUnit_smul_sub hne) hμ
  · rw [spectrum.zero_mem_iff]
    rintro ⟨u, hu⟩
    have hid : (volterraL2CLM 𝕜).comp (↑u⁻¹ : Lp 𝕜 2 unitIccMeasure →L[𝕜] Lp 𝕜 2 unitIccMeasure) =
        ContinuousLinearMap.id 𝕜 (Lp 𝕜 2 unitIccMeasure) := by
      rw [← ContinuousLinearMap.mul_def, ← hu, u.mul_inv]; rfl
    exact not_isCompactOperator_id_Lp_unitIccMeasure 𝕜
      (hid ▸ (isCompactOperator_volterraL2CLM 𝕜).comp_clm _)

end IteratedAndSpectrum

/-! ### 4. Halmos's norm theorem, non-normality, and non-nilpotency -/

section HalmosNorm

private lemma integral_cos_pi_div_two_mul {x : ℝ} :
    ∫ t in (0 : ℝ)..x, Real.cos (Real.pi / 2 * t) =
      (2 / Real.pi) * Real.sin (Real.pi / 2 * x) := by
  have hpi : Real.pi / 2 ≠ 0 := by positivity
  calc ∫ t in (0 : ℝ)..x, Real.cos (Real.pi / 2 * t)
      = (Real.pi / 2)⁻¹ * ((Real.pi / 2) * ∫ t in (0 : ℝ)..x, Real.cos (Real.pi / 2 * t)) := by
        rw [inv_mul_cancel_left₀ hpi]
    _ = (Real.pi / 2)⁻¹ * Real.sin (Real.pi / 2 * x) := by
        rw [mul_integral_comp_mul_left, mul_zero, integral_cos, Real.sin_zero, sub_zero]
    _ = (2 / Real.pi) * Real.sin (Real.pi / 2 * x) := by ring

private lemma integral_two_div_pi_sin {t : ℝ} :
    ∫ x in t..(1 : ℝ), (2 / Real.pi) * Real.sin (Real.pi / 2 * x) =
      (2 / Real.pi) ^ 2 * Real.cos (Real.pi / 2 * t) := by
  have hpi : Real.pi / 2 ≠ 0 := by positivity
  calc ∫ x in t..(1 : ℝ), (2 / Real.pi) * Real.sin (Real.pi / 2 * x)
      = (2 / Real.pi) * ((Real.pi / 2)⁻¹ *
          ((Real.pi / 2) * ∫ x in t..(1 : ℝ), Real.sin (Real.pi / 2 * x))) := by
        rw [intervalIntegral.integral_const_mul, inv_mul_cancel_left₀ hpi]
    _ = (2 / Real.pi) * ((Real.pi / 2)⁻¹ * Real.cos (Real.pi / 2 * t)) := by
        rw [mul_integral_comp_mul_left, mul_one, integral_sin, Real.cos_pi_div_two, sub_zero]
    _ = (2 / Real.pi) ^ 2 * Real.cos (Real.pi / 2 * t) := by ring

private lemma integral_cos_sq_pi_div_two :
    ∫ x in (0 : ℝ)..1, Real.cos (Real.pi / 2 * x) ^ 2 = 1 / 2 := by
  have hpi : Real.pi / 2 ≠ 0 := by positivity
  have h := mul_integral_comp_mul_left (a := 0) (b := 1)
    (f := fun u ↦ Real.cos u ^ 2) (Real.pi / 2)
  calc ∫ x in (0 : ℝ)..1, Real.cos (Real.pi / 2 * x) ^ 2
      = (Real.pi / 2)⁻¹ *
          ((Real.pi / 2) * ∫ x in (0 : ℝ)..1, Real.cos (Real.pi / 2 * x) ^ 2) := by
        rw [inv_mul_cancel_left₀ hpi]
    _ = (Real.pi / 2)⁻¹ *
          ((Real.cos (Real.pi / 2) * Real.sin (Real.pi / 2) -
            Real.cos 0 * Real.sin 0 + Real.pi / 2 - 0) / 2) := by
        rw [h, mul_zero, mul_one, integral_cos_sq]
    _ = 1 / 2 := by rw [Real.cos_pi_div_two, Real.sin_zero]; field_simp; ring

private lemma integral_sin_sq_pi_div_two :
    ∫ x in (0 : ℝ)..1, Real.sin (Real.pi / 2 * x) ^ 2 = 1 / 2 := by
  have hpi : Real.pi / 2 ≠ 0 := by positivity
  have h := mul_integral_comp_mul_left (a := 0) (b := 1)
    (f := fun u ↦ Real.sin u ^ 2) (Real.pi / 2)
  calc ∫ x in (0 : ℝ)..1, Real.sin (Real.pi / 2 * x) ^ 2
      = (Real.pi / 2)⁻¹ *
          ((Real.pi / 2) * ∫ x in (0 : ℝ)..1, Real.sin (Real.pi / 2 * x) ^ 2) := by
        rw [inv_mul_cancel_left₀ hpi]
    _ = (Real.pi / 2)⁻¹ *
          ((Real.sin 0 * Real.cos 0 -
            Real.sin (Real.pi / 2) * Real.cos (Real.pi / 2) + Real.pi / 2 - 0) / 2) := by
        rw [h, mul_zero, mul_one, integral_sin_sq]
    _ = 1 / 2 := by rw [Real.cos_pi_div_two, Real.sin_zero]; field_simp; ring

private lemma cos_pi_div_two_pos {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    0 < Real.cos (Real.pi / 2 * t) :=
  Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos, ht.1], by nlinarith [Real.pi_pos, ht.2]⟩

private lemma schur_enorm_sq_pointwise {𝕜 : Type*} [RCLike 𝕜] (f : Lp 𝕜 2 unitIccMeasure)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    ‖∫ t in (0 : ℝ)..x, f t‖ₑ ^ 2 ≤
      ENNReal.ofReal ((2 / Real.pi) * Real.sin (Real.pi / 2 * x)) *
        ∫⁻ t in Ioo (0 : ℝ) x,
          ENNReal.ofReal ((Real.cos (Real.pi / 2 * t))⁻¹) * ‖f t‖ₑ ^ 2 := by
  set w : ℝ → ℝ := fun t ↦ Real.cos (Real.pi / 2 * t)
  set μx : Measure ℝ := volume.restrict (Ioo (0 : ℝ) x)
  set A : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (w t)
  set B : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal ((w t)⁻¹) * ‖f t‖ₑ ^ 2
  have hA_meas : AEMeasurable A μx := (by fun_prop : Measurable A).aemeasurable
  have hB_meas : AEMeasurable B μx := by
    have hf_Ioo : AEStronglyMeasurable f (volume.restrict (Ioo (0 : ℝ) 1)) := by
      rw [← unitIccMeasure_eq_restrict_Ioo]; exact Lp.aestronglyMeasurable f
    exact (by fun_prop : Measurable fun t ↦ ENNReal.ofReal ((w t)⁻¹)).aemeasurable.mul
      ((hf_Ioo.mono_set (Ioo_subset_Ioo_right hx.2.le)).eNorm.pow_const 2)
  have hprod_ae : (fun t ↦ ‖f t‖ₑ) =ᵐ[μx] fun t ↦ A t ^ (1 / 2 : ℝ) * B t ^ (1 / 2 : ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hw_pos : 0 < w t := cos_pi_div_two_pos ⟨ht.1, ht.2.trans hx.2⟩
    have hmul : A t * B t = ‖f t‖ₑ ^ 2 := by
      dsimp only [A, B]
      rw [← mul_assoc, ← ENNReal.ofReal_mul hw_pos.le, mul_inv_cancel₀ hw_pos.ne',
        ENNReal.ofReal_one, one_mul]
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity), hmul, ← ENNReal.rpow_natCast,
      ← ENNReal.rpow_mul, Nat.cast_ofNat,
      show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one]
  have hcs : ∫⁻ t, ‖f t‖ₑ ∂μx ≤
      (∫⁻ t, A t ∂μx) ^ (1 / 2 : ℝ) * (∫⁻ t, B t ∂μx) ^ (1 / 2 : ℝ) := by
    rw [lintegral_congr_ae hprod_ae]
    exact ENNReal.lintegral_mul_norm_pow_le hA_meas hB_meas (by positivity) (by positivity)
      (by norm_num)
  have hA_int : ∫⁻ t, A t ∂μx = ENNReal.ofReal ((2 / Real.pi) * Real.sin (Real.pi / 2 * x)) := by
    have hcont : IntegrableOn w (Ioo (0 : ℝ) x) volume :=
      (by fun_prop : Continuous w).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hnonneg : 0 ≤ᵐ[μx] w := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact (cos_pi_div_two_pos ⟨ht.1, ht.2.trans hx.2⟩).le
    rw [← ofReal_integral_eq_lintegral_ofReal hcont hnonneg, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hx.1.le, integral_cos_pi_div_two_mul]
  have hint_le : ‖∫ t in (0 : ℝ)..x, f t‖ₑ ≤ ∫⁻ t, ‖f t‖ₑ ∂μx := by
    rw [intervalIntegral.integral_of_le hx.1.le, integral_Ioc_eq_integral_Ioo]
    exact eNorm_integral_le_lintegral_eNorm _
  calc ‖∫ t in (0 : ℝ)..x, f t‖ₑ ^ 2
      ≤ ((∫⁻ t, A t ∂μx) ^ (1 / 2 : ℝ) * (∫⁻ t, B t ∂μx) ^ (1 / 2 : ℝ)) ^ 2 :=
        pow_le_pow_left (hint_le.trans hcs) 2
    _ = (∫⁻ t, A t ∂μx) * (∫⁻ t, B t ∂μx) := by
        rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul, Nat.cast_ofNat, one_div_mul_cancel two_ne_zero]
        simp only [ENNReal.rpow_one]
    _ = ENNReal.ofReal ((2 / Real.pi) * Real.sin (Real.pi / 2 * x)) * ∫⁻ t, B t ∂μx := by
        rw [hA_int]

private lemma norm_volterraL2CLM_le (𝕜 : Type*) [RCLike 𝕜] :
    ‖volterraL2CLM 𝕜‖ ≤ 2 / Real.pi := by
  set μ₀ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have hμ₀ : unitIccMeasure = μ₀ := unitIccMeasure_eq_restrict_Ioo
  set w : ℝ → ℝ := fun t ↦ Real.cos (Real.pi / 2 * t)
  set s : ℝ → ℝ := fun x ↦ (2 / Real.pi) * Real.sin (Real.pi / 2 * x)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
  have hf_meas : AEMeasurable (fun t ↦ ‖f t‖ₑ ^ 2) μ₀ :=
    ((Lp.aestronglyMeasurable f).eNorm.pow_const 2).mono_measure hμ₀.symm.le
  have hB_meas : AEMeasurable (fun t ↦ ENNReal.ofReal ((w t)⁻¹) * ‖f t‖ₑ ^ 2) μ₀ :=
    (by fun_prop : Measurable fun t ↦ ENNReal.ofReal ((w t)⁻¹)).aemeasurable.mul hf_meas
  have hV_ae : (fun x ↦ ‖volterraL2CLM 𝕜 f x‖ₑ ^ 2) =ᵐ[μ₀]
      fun x ↦ ‖∫ t in (0 : ℝ)..x, f t‖ₑ ^ 2 := by
    filter_upwards [Filter.Eventually.filter_mono (ae_mono hμ₀.symm.le)
      (coeFn_volterraL2CLM f)] with x hx
    have hx' : (volterraL2CLM 𝕜 f : ℝ → 𝕜) x = ∫ t in (0 : ℝ)..x, f t := hx
    change ‖(volterraL2CLM 𝕜 f : ℝ → 𝕜) x‖ₑ ^ 2 = ‖∫ t in (0 : ℝ)..x, f t‖ₑ ^ 2
    rw [hx']
  have hkern_meas : AEMeasurable (Function.uncurry fun x t ↦
      if t < x then ENNReal.ofReal (s x) * (ENNReal.ofReal ((w t)⁻¹) * ‖f t‖ₑ ^ 2) else 0)
      (μ₀.prod μ₀) := by
    have heq : (Function.uncurry fun x t ↦
        if t < x then ENNReal.ofReal (s x) * (ENNReal.ofReal ((w t)⁻¹) * ‖f t‖ₑ ^ 2) else 0) =
        {p : ℝ × ℝ | p.2 < p.1}.indicator (fun p ↦
          ENNReal.ofReal (s p.1) * (ENNReal.ofReal ((w p.2)⁻¹) * ‖f p.2‖ₑ ^ 2)) := by
      ext ⟨x, t⟩; simp [Set.indicator]
    rw [heq]
    exact (((by fun_prop : Measurable fun x ↦ ENNReal.ofReal (s x)).aemeasurable.comp_fst).mul
      hB_meas.comp_snd).indicator (measurableSet_lt measurable_snd measurable_fst)
  have hlhs : ‖volterraL2CLM 𝕜 f‖ₑ ^ 2 ≤
      ENNReal.ofReal ((2 / Real.pi) ^ 2) * (‖f‖ₑ ^ 2) := by
    have hnorm1 : ‖volterraL2CLM 𝕜 f‖ₑ ^ 2 = ∫⁻ x, ‖volterraL2CLM 𝕜 f x‖ₑ ^ 2 ∂μ₀ :=
      (enorm_sq_eq_lintegral_enorm_sq _).trans
        (congrArg (fun ν : Measure ℝ ↦ ∫⁻ x, ‖volterraL2CLM 𝕜 f x‖ₑ ^ 2 ∂ν) hμ₀)
    have hnorm2 : ‖f‖ₑ ^ 2 = ∫⁻ t, ‖f t‖ₑ ^ 2 ∂μ₀ :=
      (enorm_sq_eq_lintegral_enorm_sq _).trans
        (congrArg (fun ν : Measure ℝ ↦ ∫⁻ t, ‖f t‖ₑ ^ 2 ∂ν) hμ₀)
    rw [hnorm1, hnorm2, lintegral_congr_ae hV_ae]
    have hstep1 : ∫⁻ x, ‖∫ t in (0 : ℝ)..x, f t‖ₑ ^ 2 ∂μ₀ ≤
        ∫⁻ x, ∫⁻ t, (if t < x then ENNReal.ofReal (s x) *
          (ENNReal.ofReal ((w t)⁻¹) * ‖f t‖ₑ ^ 2) else 0) ∂μ₀ ∂μ₀ := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      refine (schur_enorm_sq_pointwise f hx).trans_eq ?_
      have hset : Ioo (0 : ℝ) 1 ∩ Iio x = Ioo 0 x := by
        ext t; simp only [mem_inter_iff, mem_Ioo, mem_Iio]
        exact ⟨fun ⟨⟨h0, _⟩, htx⟩ ↦ ⟨h0, htx⟩, fun ⟨h0, htx⟩ ↦ ⟨⟨h0, htx.trans hx.2⟩, htx⟩⟩
      have hind : (fun t ↦ if t < x then ENNReal.ofReal (s x) *
          (ENNReal.ofReal ((w t)⁻¹) * ‖f t‖ₑ ^ 2) else 0) =
          (Iio x).indicator (fun t ↦ ENNReal.ofReal (s x) *
            (ENNReal.ofReal ((w t)⁻¹) * ‖f t‖ₑ ^ 2)) := by
        ext t; simp [Set.indicator, mem_Iio]
      rw [hind, lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
        inter_comm, hset, lintegral_const_mul'' _ (hB_meas.mono_set (Ioo_subset_Ioo_right hx.2.le))]
    refine hstep1.trans ?_
    rw [lintegral_lintegral_swap hkern_meas]
    have hstep2 : (fun t ↦ ∫⁻ x, (if t < x then ENNReal.ofReal (s x) *
        (ENNReal.ofReal ((w t)⁻¹) * ‖f t‖ₑ ^ 2) else 0) ∂μ₀) =ᵐ[μ₀]
        fun t ↦ ENNReal.ofReal ((2 / Real.pi) ^ 2) * ‖f t‖ₑ ^ 2 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hset : Ioi t ∩ Ioo (0 : ℝ) 1 = Ioo t 1 := by
        ext x; simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
        exact ⟨fun ⟨htx, _, hx1⟩ ↦ ⟨htx, hx1⟩, fun ⟨htx, hx1⟩ ↦ ⟨htx, ht.1.trans htx, hx1⟩⟩
      have hind : (fun x ↦ if t < x then ENNReal.ofReal (s x) *
          (ENNReal.ofReal ((w t)⁻¹) * ‖f t‖ₑ ^ 2) else 0) =
          (Ioi t).indicator (fun x ↦ ENNReal.ofReal (s x) *
            (ENNReal.ofReal ((w t)⁻¹) * ‖f t‖ₑ ^ 2)) := by
        ext x; simp [Set.indicator, mem_Ioi]
      have hs_int : ∫⁻ x in Ioo t 1, ENNReal.ofReal (s x) =
          ENNReal.ofReal ((2 / Real.pi) ^ 2 * w t) := by
        have hcont : IntegrableOn s (Ioo t 1) volume :=
          (by fun_prop : Continuous s).integrableOn_Icc.mono_set Ioo_subset_Icc_self
        have hnonneg : 0 ≤ᵐ[volume.restrict (Ioo t 1)] s := by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
          exact mul_nonneg (by positivity) (Real.sin_nonneg_of_mem_Icc
            ⟨by nlinarith [Real.pi_pos, ht.1, hx.1], by nlinarith [Real.pi_pos, hx.2]⟩)
        rw [← ofReal_integral_eq_lintegral_ofReal hcont hnonneg, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le ht.2.le, integral_two_div_pi_sin]
      have hw_pos : 0 < w t := cos_pi_div_two_pos ht
      rw [hind, lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
        hset, lintegral_mul_const'' _
          (by fun_prop : Measurable fun x ↦ ENNReal.ofReal (s x)).aemeasurable,
        hs_int, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_assoc,
        mul_inv_cancel₀ hw_pos.ne', mul_one]
    rw [lintegral_congr_ae hstep2, lintegral_const_mul'' _ hf_meas]
  have hreal : ‖volterraL2CLM 𝕜 f‖ ^ 2 ≤ ((2 / Real.pi) * ‖f‖) ^ 2 := by
    have hfin : ENNReal.ofReal ((2 / Real.pi) ^ 2) * ‖f‖ₑ ^ 2 ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top eNorm_ne_top)
    have hto := ENNReal.toReal_mono hfin hlhs
    simpa [ENNReal.toReal_pow, toReal_eNorm, ENNReal.toReal_ofReal (sq_nonneg _), mul_pow] using hto
  simpa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity :
    (0 : ℝ) ≤ (2 / Real.pi) * ‖f‖)] using sq_le_sq.1 hreal

private lemma two_div_pi_le_norm_volterraL2CLM (𝕜 : Type*) [RCLike 𝕜] :
    2 / Real.pi ≤ ‖volterraL2CLM 𝕜‖ := by
  set g₀ : ℝ → 𝕜 := fun x ↦ ((Real.cos (Real.pi / 2 * x) : ℝ) : 𝕜)
  set h₀ : ℝ → 𝕜 := fun x ↦ (((2 / Real.pi) * Real.sin (Real.pi / 2 * x) : ℝ) : 𝕜)
  have hg₀ : MemLp g₀ 2 unitIccMeasure := by
    refine MemLp.of_bound (by fun_prop : Continuous g₀).aestronglyMeasurable 1
      (.of_forall fun x ↦ ?_)
    dsimp only [g₀]
    rw [RCLike.norm_ofReal]; exact Real.abs_cos_le_one _
  have hh₀ : MemLp h₀ 2 unitIccMeasure := by
    refine MemLp.of_bound (by fun_prop : Continuous h₀).aestronglyMeasurable (2 / Real.pi)
      (.of_forall fun x ↦ ?_)
    dsimp only [h₀]
    rw [RCLike.norm_ofReal, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
  set g : Lp 𝕜 2 unitIccMeasure := hg₀.toLp g₀
  set h : Lp 𝕜 2 unitIccMeasure := hh₀.toLp h₀
  have hVg : volterraL2CLM 𝕜 g = h := by
    refine Lp.ext ?_
    have hg_Icc : ∀ᵐ t ∂volume, t ∈ Icc (0 : ℝ) 1 → g t = g₀ t :=
      (ae_restrict_iff' measurableSet_Icc).1 hg₀.coeFn_toLp
    filter_upwards [coeFn_volterraL2CLM g, hh₀.coeFn_toLp, ae_mem_unitIcc] with x hVx hhx hx
    rw [hVx, hhx]
    have hcongr : ∫ t in (0 : ℝ)..x, g t = ∫ t in (0 : ℝ)..x, g₀ t := by
      refine intervalIntegral.integral_congr_ae (hg_Icc.mono fun t ht hmem ↦ ht ?_)
      exact (uIoc_subset_uIcc.trans (uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hx)) hmem
    rw [hcongr]
    dsimp only [g₀, h₀]
    rw [RCLike.intervalIntegral_ofReal, integral_cos_pi_div_two_mul]
  have hg_norm_sq : ‖g‖ ^ 2 = 1 / 2 := by
    rw [norm_sq_lp_eq_integral_norm_sq]
    have hae : (fun x ↦ ‖g x‖ ^ 2) =ᵐ[unitIccMeasure] fun x ↦ Real.cos (Real.pi / 2 * x) ^ 2 := by
      filter_upwards [hg₀.coeFn_toLp] with x hx
      rw [hx]; dsimp only [g₀]; rw [RCLike.norm_ofReal, sq_abs]
    rw [integral_congr_ae hae, integral_unitIccMeasure, integral_cos_sq_pi_div_two]
  have hh_norm_sq : ‖h‖ ^ 2 = (2 / Real.pi) ^ 2 * (1 / 2) := by
    rw [norm_sq_lp_eq_integral_norm_sq]
    have hae : (fun x ↦ ‖h x‖ ^ 2) =ᵐ[unitIccMeasure]
        fun x ↦ (2 / Real.pi) ^ 2 * Real.sin (Real.pi / 2 * x) ^ 2 := by
      filter_upwards [hh₀.coeFn_toLp] with x hx
      rw [hx]; dsimp only [h₀]; rw [RCLike.norm_ofReal, sq_abs, mul_pow]
    rw [integral_congr_ae hae, integral_unitIccMeasure, intervalIntegral.integral_const_mul,
      integral_sin_sq_pi_div_two]
  have hg_pos : 0 < ‖g‖ := by
    by_contra hle; push Not at hle
    have h0 : ‖g‖ = 0 := le_antisymm hle (norm_nonneg g)
    rw [h0] at hg_norm_sq; norm_num at hg_norm_sq
  have h_eq : ‖volterraL2CLM 𝕜 g‖ = (2 / Real.pi) * ‖g‖ := by
    have hsq : ‖volterraL2CLM 𝕜 g‖ ^ 2 = ((2 / Real.pi) * ‖g‖) ^ 2 := by
      rw [hVg, hh_norm_sq, mul_pow, hg_norm_sq]
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 hsq
  have hbound := ContinuousLinearMap.le_opNorm (volterraL2CLM 𝕜) g
  rw [h_eq] at hbound
  exact le_of_mul_le_mul_right hbound hg_pos

/-- **Halmos's Volterra norm theorem**: the operator norm of the classical Volterra operator on
$L^2([0, 1]; \mathbb{K})$ is $\|V\| = 2 / \pi$. -/
@[simp, grind =]
theorem norm_volterraL2CLM (𝕜 : Type*) [RCLike 𝕜] :
    ‖volterraL2CLM 𝕜‖ = 2 / Real.pi :=
  le_antisymm (norm_volterraL2CLM_le 𝕜) (two_div_pi_le_norm_volterraL2CLM 𝕜)

private lemma norm_pow_two_pow_of_isStarNormal {E : Type*} [NormedRing E] [StarRing E]
    [CStarRing E] {x : E} (hx : IsStarNormal x) (k : ℕ) :
    ‖x ^ 2 ^ k‖ = ‖x‖ ^ 2 ^ k := by
  have hsq : ‖x ^ 2 ^ k‖ ^ 2 = (‖x‖ ^ 2 ^ k) ^ 2 := by
    calc ‖x ^ 2 ^ k‖ ^ 2
        = ‖star (x ^ 2 ^ k) * x ^ 2 ^ k‖ := by rw [sq, CStarRing.norm_star_mul_self]
      _ = ‖(star x * x) ^ 2 ^ k‖ := by rw [star_pow, ← hx.star_comm_self.mul_pow]
      _ = ‖star x * x‖ ^ 2 ^ k := (IsSelfAdjoint.star_mul_self x).norm_pow_two_pow k
      _ = (‖x‖ ^ 2 ^ k) ^ 2 := by rw [CStarRing.norm_star_mul_self, ← sq, pow_right_comm]
  exact (sq_eq_sq₀ (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)).1 hsq

/-- The classical Volterra operator on $L^2([0, 1]; \mathbb{K})$ is not normal. -/
theorem not_isStarNormal_volterraL2CLM (𝕜 : Type*) [RCLike 𝕜] :
    ¬ IsStarNormal (volterraL2CLM 𝕜) := by
  intro hnorm
  have hpow4 : ‖volterraL2CLM 𝕜 ^ 4‖ = (2 / Real.pi) ^ 4 := by
    simpa [norm_volterraL2CLM] using norm_pow_two_pow_of_isStarNormal hnorm 2
  have hle : ‖volterraL2CLM 𝕜 ^ 4‖ ≤ 1 / 24 := by
    have h4 := norm_volterraL2CLM_pow_le 𝕜 4
    norm_num [Nat.factorial] at h4
    exact h4
  have hhalf : (1 / 2 : ℝ) < 2 / Real.pi := by
    rw [div_lt_div_iff₀ zero_lt_two Real.pi_pos]
    linarith [Real.pi_lt_four]
  have hgt : (1 / 16 : ℝ) < (2 / Real.pi) ^ 4 := by
    calc (1 / 16 : ℝ) = (1 / 2 : ℝ) ^ 4 := by norm_num
      _ < (2 / Real.pi) ^ 4 := pow_lt_pow_left₀ hhalf (by norm_num) (by norm_num)
  linarith

/-- The classical Volterra operator on $L^2([0, 1]; \mathbb{K})$ is not nilpotent. -/
theorem not_isNilpotent_volterraL2CLM (𝕜 : Type*) [RCLike 𝕜] :
    ¬ IsNilpotent (volterraL2CLM 𝕜) := by
  rintro ⟨n, hn⟩
  set e : Lp 𝕜 2 unitIccMeasure := Lp.const 2 unitIccMeasure (1 : 𝕜)
  set μ₂ := unitIccMeasure.prod unitIccMeasure
  cases n with
  | zero =>
    have he0 : e = 0 := by simpa [pow_zero] using congrArg (fun T ↦ T e) hn
    have hnorm : ‖e‖ = 1 := by
      rw [Lp.norm_const' 2 _ _ two_ne_zero ENNReal.ofNat_ne_top, unitIccMeasure_real_univ,
        Real.one_rpow, mul_one, norm_one]
    rw [he0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  | succ m =>
    have hinner0 : ⟪e, ((volterraL2CLM 𝕜) ^ (m + 1)) e⟫_𝕜 = 0 := by rw [hn]; simp
    rw [volterraL2CLM_def, ← hilbertSchmidtIntegralCLM_iteratedKernelL2,
      inner_hilbertSchmidtIntegralCLM_right] at hinner0
    have he1 : ∀ᵐ p : ℝ × ℝ ∂μ₂, e p.1 = 1 :=
      (Measure.quasiMeasurePreserving_fst (μ := unitIccMeasure)
        (ν := unitIccMeasure)).tendsto_ae.eventually (Lp.coeFn_const 2 unitIccMeasure (1 : 𝕜))
    have he2 : ∀ᵐ p : ℝ × ℝ ∂μ₂, e p.2 = 1 :=
      (Measure.quasiMeasurePreserving_snd (μ := unitIccMeasure)
        (ν := unitIccMeasure)).tendsto_ae.eventually (Lp.coeFn_const 2 unitIccMeasure (1 : 𝕜))
    have hae : (fun p : ℝ × ℝ ↦ starRingEnd 𝕜 (e p.1) *
        iteratedKernelL2 (volterraKernelL2 𝕜) m p * e p.2) =ᵐ[μ₂]
        fun p : ℝ × ℝ ↦ (((1 / (m.factorial : ℝ)) *
          (if p.2 ≤ p.1 then (p.1 - p.2) ^ m else 0) : ℝ) : 𝕜) := by
      filter_upwards [he1, he2, coeFn_iteratedKernelL2_volterraKernelL2 (𝕜 := 𝕜) m]
        with p hp1 hp2 hK
      have hp1' : e p.1 = 1 := hp1
      have hp2' : e p.2 = 1 := hp2
      rw [hp1', hp2', map_one, one_mul, mul_one, hK]
      split_ifs
      · congr 1; ring
      · simp
    rw [integral_congr_ae hae, _root_.integral_ofReal, integral_const_mul,
      integral_volterraSimplex_pow m, RCLike.ofReal_eq_zero] at hinner0
    have hpos : (0 : ℝ) < (1 / (m.factorial : ℝ)) * (1 / ((m + 1 : ℝ) * (m + 2))) := by positivity
    exact hpos.ne' hinner0

end HalmosNorm

end MeasureTheory
