/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Interpolation.DampedHadamard
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.Lp.Operator.Extension
import TauCeti.MeasureTheory.Function.SimpleFunc.Basic
import TauCeti.MeasureTheory.Function.SimpleFunc.Dense

/-!
# Stein's Complex Interpolation Theorem for Analytic Families of `L²` Operators

Building on the Gaussian-damped Hadamard three-lines theorem and simple-function Stein
interpolation estimates in `PaperLib.Analysis.Interpolation.DampedHadamard`, this module
establishes **Stein's complex interpolation theorem** for weakly analytic families of continuous
linear operators `T : ℂ → (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν)` with exponential `L²` operator-norm growth
and polynomial boundary growth in `|Im z|`, together with nontrivial positive and negative
witnesses on `(ℕ, Measure.count)` and the unit vertical strip.

## Main declarations

- `TauCeti.steinInterpolation_clm_eLpNorm_le`,
  `TauCeti.steinInterpolation_clm_eLpNorm_le_of_expBoundary`
- `TauCeti.steinCountMultiplier`, `TauCeti.steinCountMultiplier_def`,
  `TauCeti.steinCountMultiplierCLM`, `TauCeti.steinCountMultiplierCLM_def`,
  `TauCeti.steinCountMultiplierCLM_apply_of_nonneg`,
  `TauCeti.steinCountMultiplierCLM_eLpNorm_le`,
  `TauCeti.steinCountMultiplierCLM_half_single_ne_zero`,
  `TauCeti.steinCountMultiplier_eLpNorm_le`,
  `TauCeti.norm_exp_sin_pi_half_gt_one`
-/

public section

open MeasureTheory Filter Complex
open Complex.HadamardThreeLines (verticalStrip verticalClosedStrip)
open scoped ENNReal NNReal Topology InnerProductSpace

namespace TauCeti

/-! ### 1. Analytic Families of Continuous Linear Operators on `L²` -/

section L2Operators

variable {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
  {μ : Measure α} {ν : Measure β}

/-- Every simple function in `L²(μ)` lies in `Lʳ(μ)` for every `r ∈ [0, ∞]`. -/
private theorem simpleFunc_memLp_of_memLp_two {r : ℝ≥0∞} {s : SimpleFunc α ℂ} (hs : MemLp s 2 μ) :
    MemLp s r μ := by
  have hfib := SimpleFunc.measure_preimage_lt_top_of_memLp ENNReal.ofNat_ne_top s hs
  exact SimpleFunc.memLp_of_finite_measure_preimage r hfib

/-- Pointwise conjugation preserves `MemLp` for simple functions. -/
private theorem simpleFunc_conj_memLp {r : ℝ≥0∞} {g : SimpleFunc β ℂ} (hg : MemLp g r ν) :
    MemLp (g.map (starRingEnd ℂ)) r ν :=
  hg.of_le_mul (g.map _).aestronglyMeasurable (c := 1) <|
    ae_of_all _ fun y ↦ by simp [SimpleFunc.map_apply]

/-- Pairing `∫ u * g` for `u ∈ L²(ν)` and `g : SimpleFunc β ℂ` in `L²(ν)` equals the `L²(ν)`
inner product `⟪conj g, u⟫_ℂ`. -/
private theorem integral_mul_eq_L2_inner (u : Lp ℂ 2 ν) {g : SimpleFunc β ℂ} (hg : MemLp g 2 ν) :
    ∫ y, u y * g y ∂ν =
      ⟪(simpleFunc_conj_memLp hg).toLp (g.map (starRingEnd ℂ)), u⟫_ℂ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(simpleFunc_conj_memLp hg).coeFn_toLp] with y hy
  rw [hy, SimpleFunc.map_apply, RCLike.inner_apply]
  simp

/-- Extension of `S : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν` to a linear map `SimpleFunc α ℂ →ₗ[ℂ] (β →ₘ[ν] ℂ)`
via the subspace `{f : SimpleFunc α ℂ | MemLp f 2 μ}` and a linear complement. -/
private noncomputable def clmToSimpleFunc (S : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν) :
    SimpleFunc α ℂ →ₗ[ℂ] (β →ₘ[ν] ℂ) := by
  classical
  let W : Submodule ℂ (SimpleFunc α ℂ) :=
    { carrier := {f | MemLp f 2 μ}
      zero_mem' := by simp
      add_mem' := fun hf hg ↦ hf.add hg
      smul_mem' := fun c _ hf ↦ hf.const_smul c }
  let L₀ : W →ₗ[ℂ] (β →ₘ[ν] ℂ) :=
    { toFun := fun f ↦ (S (f.property.toLp f.val) : β →ₘ[ν] ℂ)
      map_add' := fun f g ↦ by
        have hadd : (f + g).property.toLp (f + g).val =
            f.property.toLp f.val + g.property.toLp g.val := by
          rw [← MemLp.toLp_add]
          exact MemLp.toLp_congr _ _ (by rfl)
        rw [hadd, map_add]
        rfl
      map_smul' := fun c f ↦ by
        have hsmul : (c • f).property.toLp (c • f).val = c • f.property.toLp f.val := by
          rw [← MemLp.toLp_const_smul]
          exact MemLp.toLp_congr _ _ (by rfl)
        simp only [RingHom.id_apply, hsmul, map_smul]
        rfl }
  exact L₀.comp (Submodule.projectionOnto W _ (Submodule.exists_isCompl W).choose_spec)

private theorem clmToSimpleFunc_apply_ae (S : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν)
    {f : SimpleFunc α ℂ} (hf : MemLp f 2 μ) :
    (clmToSimpleFunc S f : β → ℂ) =ᵐ[ν] (S (hf.toLp f) : β → ℂ) := by
  classical
  let W : Submodule ℂ (SimpleFunc α ℂ) :=
    { carrier := {g | MemLp g 2 μ}
      zero_mem' := by simp
      add_mem' := fun hg₁ hg₂ ↦ hg₁.add hg₂
      smul_mem' := fun c _ hg ↦ hg.const_smul c }
  have hproj : Submodule.projectionOnto W _ (Submodule.exists_isCompl W).choose_spec f =
      ⟨f, hf⟩ :=
    Submodule.projectionOnto_apply_left _ ⟨f, hf⟩
  simp only [clmToSimpleFunc, LinearMap.comp_apply, W, hproj]
  exact Filter.EventuallyEq.rfl

/-- Bilinear Stein pairing bound for `L²` simple functions `s ∈ L²(μ)` and `v ∈ L²(ν)`, obtained
directly by specializing `steinInterpolation_enorm_integral_mul_le` at `rα = rβ = 2`. -/
private theorem clm_enorm_integral_mul_le_simpleFunc
    (T : ℂ → (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν)) {p₀ p₁ p q₀ q₁ q : ℝ≥0∞}
    (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁) (hq₀ : 1 ≤ q₀) (hq₁ : 1 ≤ q₁) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
    {B₀ B₁ c₀ c₁ : ℝ} (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁)
    (hcont : ∀ (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν),
      ContinuousOn (fun z ↦ ⟪g, T z f⟫_ℂ) (verticalClosedStrip 0 1))
    (hdiff : ∀ (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν),
      DifferentiableOn ℂ (fun z ↦ ⟪g, T z f⟫_ℂ) (verticalStrip 0 1))
    (hgrow : ∃ C a : ℝ, 0 ≤ C ∧ 0 ≤ a ∧
      ∀ z ∈ verticalClosedStrip 0 1, ‖T z‖ ≤ C * Real.exp (a * |z.im|))
    (h₀ : ∀ (t : ℝ) (f : Lp ℂ 2 μ),
      eLpNorm (T (Complex.I * t) f) q₀ ν ≤
        ENNReal.ofReal (B₀ * Real.exp (c₀ * |t|)) * eLpNorm f p₀ μ)
    (h₁ : ∀ (t : ℝ) (f : Lp ℂ 2 μ),
      eLpNorm (T (1 + Complex.I * t) f) q₁ ν ≤
        ENNReal.ofReal (B₁ * Real.exp (c₁ * |t|)) * eLpNorm f p₁ μ)
    {s : SimpleFunc α ℂ} (hs2 : MemLp s 2 μ) {v : SimpleFunc β ℂ} (hv2 : MemLp v 2 ν) :
    ‖∫ y, (T θ (hs2.toLp s)) y * v y ∂ν‖ₑ ≤
      ENNReal.ofReal ((B₀ * steinDampFactor θ c₀) ^ (1 - θ) *
        (B₁ * steinDampFactor (1 - θ) c₁) ^ θ) *
        eLpNorm s p μ * eLpNorm v q.conjExponent ν := by
  have hθ' := Set.Ioo_subset_Icc_self hθ
  have hp1 : 1 ≤ p := one_le_of_inv_eq hp₀ hp₁ hθ' hp
  have hq1 : 1 ≤ q := one_le_of_inv_eq hq₀ hq₁ hθ' hq
  have hp₀0 : p₀ ≠ 0 := (zero_lt_one.trans_le hp₀).ne'
  have hp₁0 : p₁ ≠ 0 := (zero_lt_one.trans_le hp₁).ne'
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hq' := inv_conjExponent_eq_of_inv_eq hq₀ hq₁ hθ' hq
  have hqq' := ENNReal.HolderConjugate.conjExponent hq1
  have := ENNReal.HolderConjugate.conjExponent hq₀
  have := ENNReal.HolderConjugate.conjExponent hq₁
  have hpair_eq : ∀ (z : ℂ) {f : SimpleFunc α ℂ} (hf : MemLp f 2 μ)
      {g : SimpleFunc β ℂ} (hg : MemLp g 2 ν),
      ∫ y, clmToSimpleFunc (T z) f y * g y ∂ν =
        ⟪(simpleFunc_conj_memLp hg).toLp (g.map (starRingEnd ℂ)), T z (hf.toLp f)⟫_ℂ := by
    intro z f hf g hg
    rw [← integral_mul_eq_L2_inner _ hg]
    refine integral_congr_ae ?_
    filter_upwards [clmToSimpleFunc_apply_ae (T z) hf] with y hy
    rw [hy]
  have hθ_eq : ∫ y, (T θ (hs2.toLp s)) y * v y ∂ν =
      ∫ y, clmToSimpleFunc (T θ) s y * v y ∂ν := by
    refine integral_congr_ae ?_
    filter_upwards [(clmToSimpleFunc_apply_ae (T θ) hs2).symm] with y hy
    rw [hy]
  rw [hθ_eq]
  refine steinInterpolation_enorm_integral_mul_le (q₀ := q₀) (q₁ := q₁) (rα := 2) (rβ := 2)
    (fun z ↦ clmToSimpleFunc (T z)) hp₀0 hp₁0 hp0 hqq'.symm.ne_zero hθ hp hq' hB₀ hB₁
    (fun f g _ _ hf2 _ _ hg2 ↦ ?_)
    (fun f g _ _ hf2 _ _ hg2 ↦ ?_)
    (fun f g _ _ hf2 _ _ hg2 ↦ ?_)
    (fun t f hf2 ↦ ?_) (fun t f hf2 ↦ ?_)
    (simpleFunc_memLp_of_memLp_two hs2).eLpNorm_lt_top.ne
    (simpleFunc_memLp_of_memLp_two hv2).eLpNorm_lt_top.ne hs2 hv2
    (fun u w _ _ hu2 _ _ hw2 ↦ ?_)
  · simp_rw [hpair_eq _ hf2 hg2]
    exact hcont _ _
  · simp_rw [hpair_eq _ hf2 hg2]
    exact hdiff _ _
  · obtain ⟨C₀, a₀, hC₀, ha₀, hTgrow⟩ := hgrow
    set u_f := hf2.toLp f
    set v_g := (simpleFunc_conj_memLp hg2).toLp (g.map (starRingEnd ℂ))
    refine ⟨‖v_g‖ * ‖u_f‖ * C₀, a₀, by positivity, ha₀, fun z hz ↦ ?_⟩
    rw [hpair_eq z hf2 hg2]
    calc ‖⟪v_g, T z u_f⟫_ℂ‖ ≤ ‖v_g‖ * ‖T z u_f‖ := norm_inner_le_norm _ _
      _ ≤ ‖v_g‖ * (‖T z‖ * ‖u_f‖) :=
          mul_le_mul_of_nonneg_left ((T z).le_opNorm u_f) (norm_nonneg _)
      _ ≤ ‖v_g‖ * ((C₀ * Real.exp (a₀ * |z.im|)) * ‖u_f‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hTgrow z hz) (norm_nonneg _)) (norm_nonneg _)
      _ = ‖v_g‖ * ‖u_f‖ * C₀ * Real.exp (a₀ * |z.im|) := by ring
  · rw [eLpNorm_congr_ae (clmToSimpleFunc_apply_ae _ hf2)]
    exact (h₀ t (hf2.toLp f)).trans_eq (by rw [eLpNorm_congr_ae hf2.coeFn_toLp])
  · rw [eLpNorm_congr_ae (clmToSimpleFunc_apply_ae _ hf2)]
    exact (h₁ t (hf2.toLp f)).trans_eq (by rw [eLpNorm_congr_ae hf2.coeFn_toLp])
  · exact ((Lp.memLp (T θ (hu2.toLp u))).integrable_mul hw2).congr
      ((clmToSimpleFunc_apply_ae (T θ) hu2).symm.mono fun y hy ↦ by
        simp only [Pi.mul_apply, hy])

/-- Vanishing of `T θ f` when either endpoint bound constant vanishes (`B₀ = 0` or `B₁ = 0`). -/
private theorem clm_apply_eq_zero_of_mul_eq_zero
    (T : ℂ → (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν)) {p₀ p₁ q₀ q₁ : ℝ≥0∞}
    (hq₀ : 1 ≤ q₀) (hq₁ : 1 ≤ q₁) {θ B₀ B₁ c₀ c₁ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (hB : B₀ * B₁ = 0)
    (hcont : ∀ (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν),
      ContinuousOn (fun z ↦ ⟪g, T z f⟫_ℂ) (verticalClosedStrip 0 1))
    (hdiff : ∀ (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν),
      DifferentiableOn ℂ (fun z ↦ ⟪g, T z f⟫_ℂ) (verticalStrip 0 1))
    (hgrow : ∃ C a : ℝ, 0 ≤ C ∧ 0 ≤ a ∧
      ∀ z ∈ verticalClosedStrip 0 1, ‖T z‖ ≤ C * Real.exp (a * |z.im|))
    (h₀ : ∀ (t : ℝ) (f : Lp ℂ 2 μ),
      eLpNorm (T (Complex.I * t) f) q₀ ν ≤
        ENNReal.ofReal (B₀ * Real.exp (c₀ * |t|)) * eLpNorm f p₀ μ)
    (h₁ : ∀ (t : ℝ) (f : Lp ℂ 2 μ),
      eLpNorm (T (1 + Complex.I * t) f) q₁ ν ≤
        ENNReal.ofReal (B₁ * Real.exp (c₁ * |t|)) * eLpNorm f p₁ μ)
    (f : Lp ℂ 2 μ) : T θ f = 0 := by
  apply ext_inner_left ℂ fun g ↦ ?_
  obtain ⟨C₀, a₀, hC₀, ha₀, hTgrow⟩ := hgrow
  have hinner_grow : ∀ z ∈ verticalClosedStrip 0 1,
      ‖⟪g, T z f⟫_ℂ‖ ≤ ‖g‖ * C₀ * ‖f‖ * Real.exp (a₀ * |z.im|) := fun z hz ↦ by
    calc ‖⟪g, T z f⟫_ℂ‖ ≤ ‖g‖ * (‖T z‖ * ‖f‖) :=
          (norm_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left ((T z).le_opNorm f) (norm_nonneg _))
      _ ≤ ‖g‖ * ((C₀ * Real.exp (a₀ * |z.im|)) * ‖f‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hTgrow z hz) (norm_nonneg _)) (norm_nonneg _)
      _ = ‖g‖ * C₀ * ‖f‖ * Real.exp (a₀ * |z.im|) := by ring
  rcases mul_eq_zero.1 hB with rfl | rfl
  · have hle0 : ‖⟪g, T θ f⟫_ℂ‖ ≤ 0 := by
      have key := norm_le_interp_of_expBoundary (Φ := fun z ↦ ⟪g, T z f⟫_ℂ)
        (Set.Ioo_subset_Icc_self hθ) (B₀ := 0) (B₁ := ‖g‖ * C₀ * ‖f‖) (c₀ := 0) (c₁ := a₀)
        le_rfl (by positivity) (hcont f g) (hdiff f g)
        ⟨‖g‖ * C₀ * ‖f‖, a₀, by positivity, ha₀, hinner_grow⟩ (fun t ↦ ?_) (fun t ↦ ?_)
      · simpa [Real.zero_rpow (sub_pos.2 hθ.2).ne'] using key
      · have hq₀0 : q₀ ≠ 0 := (zero_lt_one.trans_le hq₀).ne'
        have ht0 : eLpNorm (T (Complex.I * t) f) q₀ ν = 0 :=
          nonpos_iff_eq_zero.1 ((h₀ t f).trans_eq (by simp))
        have hLp0 : T (Complex.I * t) f = 0 :=
          Lp.ext (((eLpNorm_eq_zero_iff hq₀0).1 ht0).trans (Lp.coeFn_zero ℂ 2 ν).symm)
        simp [hLp0]
      · simpa using hinner_grow (1 + Complex.I * t) (by simp [verticalClosedStrip])
    simpa using norm_le_zero_iff.1 hle0
  · have hle0 : ‖⟪g, T θ f⟫_ℂ‖ ≤ 0 := by
      have key := norm_le_interp_of_expBoundary (Φ := fun z ↦ ⟪g, T z f⟫_ℂ)
        (Set.Ioo_subset_Icc_self hθ) (B₀ := ‖g‖ * C₀ * ‖f‖) (B₁ := 0) (c₀ := a₀) (c₁ := 0)
        (by positivity) le_rfl (hcont f g) (hdiff f g)
        ⟨‖g‖ * C₀ * ‖f‖, a₀, by positivity, ha₀, hinner_grow⟩ (fun t ↦ ?_) (fun t ↦ ?_)
      · simpa [Real.zero_rpow hθ.1.ne'] using key
      · simpa using hinner_grow (Complex.I * t) (by simp [verticalClosedStrip])
      · have hq₁0 : q₁ ≠ 0 := (zero_lt_one.trans_le hq₁).ne'
        have ht1 : eLpNorm (T (1 + Complex.I * t) f) q₁ ν = 0 :=
          nonpos_iff_eq_zero.1 ((h₁ t f).trans_eq (by simp))
        have hLp1 : T (1 + Complex.I * t) f = 0 :=
          Lp.ext (((eLpNorm_eq_zero_iff hq₁0).1 ht1).trans (Lp.coeFn_zero ℂ 2 ν).symm)
        simp [hLp1]
    simpa using norm_le_zero_iff.1 hle0

/-- Uniform simple-function approximation on a finite-measure set transfers a simple-function
bilinear bound `‖∫ u * v‖ₑ ≤ K * ‖v‖_{q'}` to bounded finite-support functions `g`. -/
private theorem enorm_integral_inner_le_of_forall_simpleFunc_two
    {q' : ℝ≥0∞} (hq'1 : 1 ≤ q') (u : Lp ℂ 2 ν) {K : ℝ≥0∞} (hK : K ≠ ∞)
    (hsimple : ∀ v : SimpleFunc β ℂ, MemLp v 2 ν →
      ‖∫ y, u y * v y ∂ν‖ₑ ≤ K * eLpNorm v q' ν)
    {g : β → ℂ} {E : Set β} (hνE : ν E ≠ ∞) (hgE : ∀ y, y ∉ E → g y = 0)
    (hgtop : MemLp g ∞ ν) :
    ‖∫ y, ⟪u y, g y⟫_ℂ ∂ν‖ₑ ≤ K * eLpNorm g q' ν := by
  set F := toMeasurable ν E
  have hFm : MeasurableSet F := measurableSet_toMeasurable ν E
  have hνF : ν F ≠ ∞ := by rwa [measure_toMeasurable]
  have hgF : ∀ y, y ∉ F → g y = 0 := fun y hy ↦ hgE y (fun h ↦ hy (subset_toMeasurable ν E h))
  have hg2 : MemLp g 2 ν := hgtop.mono_exponent_of_measure_support_ne_top hgF hνF le_top
  set Cg := (eLpNormEssSup g ν).toReal
  have hCg_nn : 0 ≤ Cg := ENNReal.toReal_nonneg
  have hg_ae : ∀ᵐ y ∂ν, ‖g y‖ ≤ Cg := by
    have htop_lt : eLpNormEssSup g ν < ∞ := by
      simpa [eLpNorm_exponent_top hgtop.aestronglyMeasurable] using hgtop.eLpNorm_lt_top
    filter_upwards [ae_le_eLpNormEssSup (f := g) (μ := ν)] with y hy
    rw [← ofReal_norm] at hy
    exact (ENNReal.ofReal_le_iff_le_toReal htop_lt.ne).1 hy
  set gc : β → ℂ := fun y ↦ starRingEnd ℂ (g y)
  have hgc_m : AEStronglyMeasurable gc ν :=
    Complex.conjCLE.continuous.comp_aestronglyMeasurable hg2.aestronglyMeasurable
  set φ₀ := hgc_m.mk gc
  have hφ₀_ae : gc =ᵐ[ν] φ₀ := hgc_m.ae_eq_mk
  let clip : ℂ → ℂ := fun w ↦ if ‖w‖ ≤ Cg then w else (Cg / ‖w‖ : ℝ) • w
  have hclip_meas : Measurable clip :=
    Measurable.ite (measurableSet_le continuous_norm.measurable measurable_const) measurable_id
      ((measurable_const.div continuous_norm.measurable).smul measurable_id)
  set φ : β → ℂ := F.indicator (fun y ↦ clip (φ₀ y))
  have hφ_meas : Measurable φ :=
    (hclip_meas.comp hgc_m.stronglyMeasurable_mk.measurable).indicator hFm
  have hφ_ball : ∀ y, φ y ∈ Metric.closedBall (0 : ℂ) Cg := by
    intro y
    rw [Metric.mem_closedBall, dist_zero_right]
    by_cases hy : y ∈ F
    · simp only [φ, Set.indicator_of_mem hy, clip]
      split_ifs with hw
      · exact hw
      · have hpos : 0 < ‖φ₀ y‖ := lt_of_le_of_lt hCg_nn (not_le.1 hw)
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hCg_nn (norm_nonneg _)),
          div_mul_cancel₀ _ hpos.ne']
    · simp [φ, Set.indicator_of_notMem hy, hCg_nn]
  have hφ_ae : gc =ᵐ[ν] φ := by
    filter_upwards [hφ₀_ae, hg_ae] with y hy hgy
    by_cases hyF : y ∈ F
    · have hnorm_gc : ‖φ₀ y‖ ≤ Cg := by rw [← hy]; simpa [gc] using hgy
      simp [φ, Set.indicator_of_mem hyF, clip, hnorm_gc, hy]
    · simp [φ, Set.indicator_of_notMem hyF, gc, hgF y hyF]
  have h0_ball : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) Cg := Metric.mem_closedBall_self hCg_nn
  set vn_raw : ℕ → SimpleFunc β ℂ := fun n ↦
    SimpleFunc.approxOn φ hφ_meas (Metric.closedBall (0 : ℂ) Cg) 0 h0_ball n
  set vn : ℕ → SimpleFunc β ℂ := fun n ↦ (vn_raw n).restrict F
  have hunif_raw : TendstoUniformly (fun n ↦ ⇑(vn_raw n)) φ atTop :=
    SimpleFunc.tendstoUniformly_approxOn hφ_meas h0_ball
      (isCompact_closedBall (0 : ℂ) Cg).totallyBounded fun y ↦ subset_closure (hφ_ball y)
  have hunif : TendstoUniformly (fun n ↦ ⇑(vn n)) φ atTop := by
    rw [Metric.tendstoUniformly_iff] at hunif_raw ⊢
    intro ε hε
    filter_upwards [hunif_raw ε hε] with n hn y
    rw [SimpleFunc.restrict_apply _ hFm]
    by_cases hy : y ∈ F
    · simpa [Set.indicator_of_mem hy] using hn y
    · simp [φ, Set.indicator_of_notMem hy, hε]
  have hvn_mem2 : ∀ n, MemLp (vn n) 2 ν := fun n ↦
    ((vn n).memLp_top ν).mono_exponent_of_measure_support_ne_top (s := F)
      (fun y hy ↦ by simp [vn, SimpleFunc.restrict_apply _ hFm, hy]) hνF le_top
  have hvn_diff_le : ∀ {r : ℝ≥0∞},
      Tendsto (fun n ↦ eLpNorm (⇑(vn n) - φ) r ν) atTop (𝓝 0) := by
    intro r
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    by_cases hr0 : r = 0
    · subst hr0
      refine Eventually.of_forall fun n ↦ ?_
      rw [eLpNorm_exponent_zero ((vn n).aestronglyMeasurable.sub hφ_meas.aestronglyMeasurable)]
      exact zero_le
    by_cases hεtop : ε = ∞
    · subst hεtop
      exact Eventually.of_forall fun _ ↦ le_top
    have hK_ne : ν F ^ (1 / r.toReal) ≠ ∞ :=
      ENNReal.rpow_ne_top_of_nonneg (by positivity) hνF
    set δ := (ε / 2 / (ν F ^ (1 / r.toReal) + 1)).toReal
    have hδ_pos : 0 < δ := ENNReal.toReal_pos
      (ENNReal.div_ne_zero.2 ⟨(ENNReal.half_pos hε.ne').ne', by finiteness⟩) (by finiteness)
    filter_upwards [Metric.tendstoUniformly_iff.1 hunif δ hδ_pos] with n hn
    have h_ind : (⇑(vn n) - φ) = F.indicator (fun y ↦ vn n y - φ y) := by
      ext y
      by_cases hy : y ∈ F <;> simp [vn, φ, SimpleFunc.restrict_apply _ hFm, hy]
    have hmeas_diff : AEStronglyMeasurable (fun y ↦ vn n y - φ y) ν :=
      (vn n).aestronglyMeasurable.sub hφ_meas.aestronglyMeasurable
    rw [h_ind, eLpNorm_indicator_eq_eLpNorm_restrict hFm.nullMeasurableSet]
    calc eLpNorm (fun y ↦ vn n y - φ y) r (ν.restrict F)
        ≤ eLpNorm (fun y ↦ vn n y - φ y) ∞ (ν.restrict F) *
            (ν.restrict F Set.univ) ^ (1 / r.toReal - 1 / (∞ : ℝ≥0∞).toReal) :=
          eLpNorm_le_eLpNorm_mul_rpow_measure_univ le_top hmeas_diff.restrict
      _ ≤ ENNReal.ofReal δ * ν F ^ (1 / r.toReal) := by
          simp only [ENNReal.toReal_top, div_zero, sub_zero, Measure.restrict_apply_univ]
          gcongr
          rw [eLpNorm_exponent_top hmeas_diff.restrict]
          refine eLpNormEssSup_le_of_ae_bound (C := δ) (ae_of_all _ fun y ↦ ?_)
          rw [← dist_eq_norm, dist_comm]
          exact (hn y).le
      _ ≤ ENNReal.ofReal δ * (ν F ^ (1 / r.toReal) + 1) := by gcongr; exact le_self_add
      _ = ε / 2 := by
          rw [ENNReal.ofReal_toReal (by finiteness)]
          exact ENNReal.div_mul_cancel (by positivity) (by finiteness)
      _ ≤ ε := ENNReal.half_le_self
  have hφ2 : MemLp φ 2 ν :=
    (hg2.of_le_mul hgc_m (c := 1) (ae_of_all _ fun y ↦ by simp [gc])).ae_eq hφ_ae
  have hpair_tend : Tendsto (fun n ↦ ‖∫ y, u y * vn n y ∂ν‖ₑ) atTop
      (𝓝 ‖∫ y, ⟪u y, g y⟫_ℂ ∂ν‖ₑ) := by
    have hconj_eq : ‖∫ y, ⟪u y, g y⟫_ℂ ∂ν‖ₑ = ‖∫ y, u y * φ y ∂ν‖ₑ := by
      have h1 : ∫ y, ⟪u y, g y⟫_ℂ ∂ν = starRingEnd ℂ (∫ y, u y * φ y ∂ν) := by
        rw [← integral_conj]
        refine integral_congr_ae ?_
        filter_upwards [hφ_ae] with y hy
        rw [← hy]
        simp [gc, RCLike.inner_apply, map_mul, mul_comm]
      rw [h1, ← ofReal_norm, ← ofReal_norm, Complex.norm_conj]
    rw [hconj_eq]
    refine (Continuous.tendsto continuous_eNorm _).comp ?_
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h2_tend : Tendsto (fun n ↦ eLpNorm u 2 ν * eLpNorm (⇑(vn n) - φ) 2 ν) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul (hvn_diff_le (r := 2)) (Or.inr (Lp.eLpNorm_ne_top u))
    filter_upwards [h2_tend.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))] with n hn
    rw [dist_eq_norm]
    have hsub : ∫ y, u y * vn n y ∂ν - ∫ y, u y * φ y ∂ν = ∫ y, u y * (vn n y - φ y) ∂ν := by
      have hi1 : Integrable (fun y ↦ u y * vn n y) ν := (Lp.memLp u).integrable_mul (hvn_mem2 n)
      have hi2 : Integrable (fun y ↦ u y * φ y) ν := (Lp.memLp u).integrable_mul hφ2
      rw [← integral_sub hi1 hi2]
      congr 1 with y; ring
    rw [hsub]
    have he : ‖∫ y, u y * (vn n y - φ y) ∂ν‖ₑ < ENNReal.ofReal ε :=
      (enorm_integral_mul_le (p := 2) (q := 2)).trans_lt hn
    rw [← ofReal_norm] at he
    exact (ENNReal.ofReal_lt_ofReal_iff hε).1 he
  have heq_q' : eLpNorm φ q' ν = eLpNorm g q' ν := by
    rw [← eLpNorm_congr_ae hφ_ae]
    exact eLpNorm_congr_norm_ae hgc_m hg2.aestronglyMeasurable (ae_of_all _ fun y ↦ by simp [gc])
  have hrhs_tend : Tendsto (fun n ↦ K * (eLpNorm g q' ν + eLpNorm (⇑(vn n) - φ) q' ν)) atTop
      (𝓝 (K * (eLpNorm g q' ν + 0))) :=
    ENNReal.Tendsto.const_mul (tendsto_const_nhds.add (hvn_diff_le (r := q'))) (Or.inr hK)
  rw [add_zero] at hrhs_tend
  refine le_of_tendsto_of_tendsto hpair_tend hrhs_tend (Eventually.of_forall fun n ↦ ?_)
  refine (hsimple (vn n) (hvn_mem2 n)).trans ?_
  refine mul_le_mul_right ?_ K
  calc eLpNorm (vn n) q' ν
      = eLpNorm (φ + (⇑(vn n) - φ)) q' ν := by rw [add_sub_cancel]
    _ ≤ eLpNorm φ q' ν + eLpNorm (⇑(vn n) - φ) q' ν := eLpNorm_add_le hq'1
    _ = eLpNorm g q' ν + eLpNorm (⇑(vn n) - φ) q' ν := by rw [heq_q']

/-- **Stein's complex interpolation theorem for analytic families of bounded operators on `L²`
(exponential boundary growth).** Let `T : ℂ → (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν)` be a weakly analytic
family on `0 ≤ Re z ≤ 1` with exponential `L²` operator-norm growth `‖T z‖ ≤ C * exp (a * |Im z|)`
and exponential boundary bounds `B₀ * exp (c₀ * |t|)` (`L^{p₀} → L^{q₀}` on `Re z = 0`) and
`B₁ * exp (c₁ * |t|)` (`L^{p₁} → L^{q₁}` on `Re z = 1`), where `p₀, p₁, q₀, q₁ ∈ [1, ∞]` and
`(β, ν)` is σ-finite. If the interpolated exponents `p, q` (`θ ∈ (0, 1)`) satisfy `p ≠ ∞` and
`q ≠ ∞`, then every `f : Lp ℂ 2 μ` satisfies
`eLpNorm (T θ f) q ν ≤ ENNReal.ofReal ((B₀ * steinDampFactor θ c₀) ^ (1 - θ) *
  (B₁ * steinDampFactor (1 - θ) c₁) ^ θ) * eLpNorm f p μ`. -/
theorem steinInterpolation_clm_eLpNorm_le_of_expBoundary [SigmaFinite ν]
    (T : ℂ → (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν)) {p₀ p₁ p q₀ q₁ q : ℝ≥0∞}
    (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁) (hq₀ : 1 ≤ q₀) (hq₁ : 1 ≤ q₁) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
    (hptop : p ≠ ∞) (hqtop : q ≠ ∞)
    {B₀ B₁ c₀ c₁ : ℝ} (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁)
    (hcont : ∀ (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν),
      ContinuousOn (fun z ↦ ⟪g, T z f⟫_ℂ) (verticalClosedStrip 0 1))
    (hdiff : ∀ (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν),
      DifferentiableOn ℂ (fun z ↦ ⟪g, T z f⟫_ℂ) (verticalStrip 0 1))
    (hgrow : ∃ C a : ℝ, 0 ≤ C ∧ 0 ≤ a ∧
      ∀ z ∈ verticalClosedStrip 0 1, ‖T z‖ ≤ C * Real.exp (a * |z.im|))
    (h₀ : ∀ (t : ℝ) (f : Lp ℂ 2 μ),
      eLpNorm (T (Complex.I * t) f) q₀ ν ≤
        ENNReal.ofReal (B₀ * Real.exp (c₀ * |t|)) * eLpNorm f p₀ μ)
    (h₁ : ∀ (t : ℝ) (f : Lp ℂ 2 μ),
      eLpNorm (T (1 + Complex.I * t) f) q₁ ν ≤
        ENNReal.ofReal (B₁ * Real.exp (c₁ * |t|)) * eLpNorm f p₁ μ)
    (f : Lp ℂ 2 μ) :
    eLpNorm (T θ f) q ν ≤
      ENNReal.ofReal ((B₀ * steinDampFactor θ c₀) ^ (1 - θ) *
        (B₁ * steinDampFactor (1 - θ) c₁) ^ θ) * eLpNorm f p μ := by
  have _ := hptop; have _ := hqtop
  have hθ' := Set.Ioo_subset_Icc_self hθ
  have hq1 : 1 ≤ q := one_le_of_inv_eq hq₀ hq₁ hθ' hq
  have hqq' := ENNReal.HolderConjugate.conjExponent hq1
  refine (T θ).continuous.eLpNorm_apply_le_of_forall_simpleFunc ENNReal.ofNat_ne_top
    (fun s hs2 ↦ ?_) f
  refine (Lp.aestronglyMeasurable (T θ (hs2.toLp s))).eLpNorm_le_of_forall_enorm_integral_inner_le
    (𝕜 := ℂ) (q' := q.conjExponent) fun g E hνE hgE hgtop ↦
    enorm_integral_inner_le_of_forall_simpleFunc_two hqq'.symm.one_le (T θ (hs2.toLp s))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (simpleFunc_memLp_of_memLp_two hs2).eLpNorm_lt_top.ne)
      (fun v hv2 ↦ clm_enorm_integral_mul_le_simpleFunc T hp₀ hp₁ hq₀ hq₁ hθ hp hq
        hB₀ hB₁ hcont hdiff hgrow h₀ h₁ hs2 hv2)
      hνE hgE hgtop

/-- **Stein's complex interpolation theorem for analytic families of bounded operators on `L²`.**
Let `T : ℂ → (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν)` be a weakly analytic family on the strip `0 ≤ Re z ≤ 1`
with exponential `L²` operator-norm growth `‖T z‖ ≤ C * exp (a * |Im z|)`. Suppose that on the
boundary lines `Re z = 0` and `Re z = 1`, `T` satisfies polynomial-in-`t` bounds from `L^{p₀}` to
`L^{q₀}` and from `L^{p₁}` to `L^{q₁}` (`p₀, p₁, q₀, q₁ ∈ [1, ∞]`), and that the interpolated
exponents `p, q` (`θ ∈ (0, 1)`) satisfy `p ≠ ∞` and `q ≠ ∞` (covering both `(2, 2)–(∞, ∞)` and
`(2, 2)–(p₁, p₁)` for `1 ≤ p₁ < ∞`). Then for every `f : Lp ℂ 2 μ`,

`eLpNorm (T θ f) q ν ≤
  ENNReal.ofReal ((B₀ * steinDampFactor θ N₀) ^ (1 - θ) *
    (B₁ * steinDampFactor (1 - θ) N₁) ^ θ) * eLpNorm f p μ`. -/
theorem steinInterpolation_clm_eLpNorm_le [SigmaFinite ν]
    (T : ℂ → (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν)) {p₀ p₁ p q₀ q₁ q : ℝ≥0∞}
    (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁) (hq₀ : 1 ≤ q₀) (hq₁ : 1 ≤ q₁) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
    (hptop : p ≠ ∞) (hqtop : q ≠ ∞)
    {B₀ B₁ N₀ N₁ : ℝ} (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hN₀ : 0 ≤ N₀) (hN₁ : 0 ≤ N₁)
    (hcont : ∀ (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν),
      ContinuousOn (fun z ↦ ⟪g, T z f⟫_ℂ) (verticalClosedStrip 0 1))
    (hdiff : ∀ (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν),
      DifferentiableOn ℂ (fun z ↦ ⟪g, T z f⟫_ℂ) (verticalStrip 0 1))
    (hgrow : ∃ C a : ℝ, 0 ≤ C ∧ 0 ≤ a ∧
      ∀ z ∈ verticalClosedStrip 0 1, ‖T z‖ ≤ C * Real.exp (a * |z.im|))
    (h₀ : ∀ (t : ℝ) (f : Lp ℂ 2 μ),
      eLpNorm (T (Complex.I * t) f) q₀ ν ≤
        ENNReal.ofReal (B₀ * (1 + |t|) ^ N₀) * eLpNorm f p₀ μ)
    (h₁ : ∀ (t : ℝ) (f : Lp ℂ 2 μ),
      eLpNorm (T (1 + Complex.I * t) f) q₁ ν ≤
        ENNReal.ofReal (B₁ * (1 + |t|) ^ N₁) * eLpNorm f p₁ μ)
    (f : Lp ℂ 2 μ) :
    eLpNorm (T θ f) q ν ≤
      ENNReal.ofReal ((B₀ * steinDampFactor θ N₀) ^ (1 - θ) *
        (B₁ * steinDampFactor (1 - θ) N₁) ^ θ) * eLpNorm f p μ := by
  refine steinInterpolation_clm_eLpNorm_le_of_expBoundary T hp₀ hp₁ hq₀ hq₁ hθ hp hq hptop hqtop
    hB₀ hB₁ hcont hdiff hgrow
    (fun t g ↦ (h₀ t g).trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le))
    (fun t g ↦ (h₁ t g).trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le))
    f
  · refine mul_le_mul_of_nonneg_left ?_ hB₀
    calc (1 + |t|) ^ N₀ ≤ (Real.exp |t|) ^ N₀ :=
          Real.rpow_le_rpow (by positivity) (by linarith [Real.add_one_le_exp |t|]) hN₀
      _ = Real.exp (N₀ * |t|) := by rw [← Real.exp_mul, mul_comm]
  · refine mul_le_mul_of_nonneg_left ?_ hB₁
    calc (1 + |t|) ^ N₁ ≤ (Real.exp |t|) ^ N₁ :=
          Real.rpow_le_rpow (by positivity) (by linarith [Real.add_one_le_exp |t|]) hN₁
      _ = Real.exp (N₁ * |t|) := by rw [← Real.exp_mul, mul_comm]

end L2Operators

/-! ### 2. Nontrivial Positive and Negative Witnesses -/

section Witnesses

/-- Analytic family of diagonal multipliers on `(ℕ, Measure.count)`:
`steinCountMultiplier z f n = ((n + 1 : ℕ) : ℂ) ^ (-z) * f n`. -/
noncomputable def steinCountMultiplier (z : ℂ) (f : ℕ → ℂ) (n : ℕ) : ℂ :=
  ((n + 1 : ℕ) : ℂ) ^ (-z) * f n

/-- Definitional expansion of `steinCountMultiplier`. -/
theorem steinCountMultiplier_def (z : ℂ) (f : ℕ → ℂ) (n : ℕ) :
    steinCountMultiplier z f n = ((n + 1 : ℕ) : ℂ) ^ (-z) * f n := by
  rfl

@[simp, grind =]
theorem steinCountMultiplier_zero_right (z : ℂ) (n : ℕ) :
    steinCountMultiplier z 0 n = 0 := by
  simp [steinCountMultiplier_def]

@[simp, grind =]
theorem steinCountMultiplier_zero_left (f : ℕ → ℂ) (n : ℕ) :
    steinCountMultiplier 0 f n = f n := by
  simp [steinCountMultiplier_def]

/-- Norm of the diagonal multiplier weight `(n + 1) ^ (-z)` equals `(n + 1) ^ (-z.re)`. -/
private theorem norm_natCast_add_one_cpow_neg (n : ℕ) (z : ℂ) :
    ‖((n + 1 : ℕ) : ℂ) ^ (-z)‖ = ((n + 1 : ℕ) : ℝ) ^ (-z.re) := by
  have hpos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hpos, neg_re]

/-- When `0 ≤ Re z`, the diagonal multiplier weight has modulus at most `1` at every `n : ℕ`. -/
private theorem norm_steinCountMultiplier_le {z : ℂ} (hz : 0 ≤ z.re) (f : ℕ → ℂ) (n : ℕ) :
    ‖steinCountMultiplier z f n‖ ≤ ‖f n‖ := by
  rw [steinCountMultiplier_def, norm_mul, norm_natCast_add_one_cpow_neg]
  have h1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
  have hpow : ((n + 1 : ℕ) : ℝ) ^ (-z.re) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos h1 (neg_nonpos.2 hz)
  calc ((n + 1 : ℕ) : ℝ) ^ (-z.re) * ‖f n‖
      ≤ 1 * ‖f n‖ := mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    _ = ‖f n‖ := one_mul _

/-- Pointwise `L⁴` contraction of the diagonal multiplier at `θ = 1 / 2` on `(ℕ, Measure.count)`. -/
theorem steinCountMultiplier_eLpNorm_le (f : ℕ → ℂ) :
    eLpNorm (steinCountMultiplier (1 / 2 : ℂ) f) 4 Measure.count ≤
      eLpNorm f 4 Measure.count := by
  have hre : (0 : ℝ) ≤ (1 / 2 : ℂ).re := by norm_num
  exact eLpNorm_mono Measurable.of_discrete.aestronglyMeasurable
    (norm_steinCountMultiplier_le hre f)

/-- For `0 ≤ Re z`, `steinCountMultiplier z` preserves `MemLp _ 2 Measure.count`. -/
private theorem memLp_steinCountMultiplier_of_nonneg {z : ℂ} (hz : 0 ≤ z.re)
    (f : Lp ℂ 2 (Measure.count : Measure ℕ)) :
    MemLp (steinCountMultiplier z f) 2 Measure.count :=
  (Lp.memLp f).of_le_mul Measurable.of_discrete.aestronglyMeasurable (c := 1)
    (ae_of_all _ fun n ↦ by simpa using norm_steinCountMultiplier_le hz f n)

/-- Bundled `L²(ℕ, count) →L[ℂ] L²(ℕ, count)` family agreeing with `steinCountMultiplier z` on the
half-plane `0 ≤ Re z` (and hence on the entire closed strip `0 ≤ Re z ≤ 1`) and equal to `0` for
`Re z < 0`. -/
noncomputable def steinCountMultiplierCLM (z : ℂ) :
    Lp ℂ 2 (Measure.count : Measure ℕ) →L[ℂ] Lp ℂ 2 (Measure.count : Measure ℕ) :=
  if hz : 0 ≤ z.re then
    LinearMap.mkContinuous
      { toFun := fun f ↦
          (memLp_steinCountMultiplier_of_nonneg hz f).toLp (steinCountMultiplier z f)
        map_add' := fun f g ↦ by
          apply Lp.ext
          filter_upwards [(memLp_steinCountMultiplier_of_nonneg hz (f + g)).coeFn_toLp,
            (memLp_steinCountMultiplier_of_nonneg hz f).coeFn_toLp,
            (memLp_steinCountMultiplier_of_nonneg hz g).coeFn_toLp,
            Lp.coeFn_add f g,
            Lp.coeFn_add ((memLp_steinCountMultiplier_of_nonneg hz f).toLp _)
              ((memLp_steinCountMultiplier_of_nonneg hz g).toLp _)] with n h1 h2 h3 h4 h5
          rw [h1, h5, Pi.add_apply, h2, h3]
          simp only [steinCountMultiplier_def]
          rw [h4, Pi.add_apply, mul_add]
        map_smul' := fun c f ↦ by
          apply Lp.ext
          filter_upwards [(memLp_steinCountMultiplier_of_nonneg hz (c • f)).coeFn_toLp,
            (memLp_steinCountMultiplier_of_nonneg hz f).coeFn_toLp,
            Lp.coeFn_smul c f,
            Lp.coeFn_smul c ((memLp_steinCountMultiplier_of_nonneg hz f).toLp _)]
            with n h1 h2 h3 h4
          simp only [RingHom.id_apply]
          rw [h1, h4, Pi.smul_apply, smul_eq_mul, h2]
          simp only [steinCountMultiplier_def]
          rw [h3, Pi.smul_apply, smul_eq_mul]
          ring }
      1
      (fun f ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul, Lp.norm_def]
        rw [eLpNorm_congr_ae (MemLp.coeFn_toLp _)]
        exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) <|
          eLpNorm_mono Measurable.of_discrete.aestronglyMeasurable
            (norm_steinCountMultiplier_le hz f))
  else 0

/-- Definitional characterization of `steinCountMultiplierCLM` via its action on `Lp ℂ 2`. -/
theorem steinCountMultiplierCLM_def (z : ℂ) (f : Lp ℂ 2 (Measure.count : Measure ℕ)) (n : ℕ) :
    steinCountMultiplierCLM z f n =
      if 0 ≤ z.re then steinCountMultiplier z f n else 0 := by
  by_cases hz : 0 ≤ z.re
  · simp only [steinCountMultiplierCLM, dite_eq_left hz, ite_eq_left hz,
      LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
    exact Measure.ae_count_iff.1 (MemLp.coeFn_toLp _) n
  · simp only [steinCountMultiplierCLM, dite_eq_right hz, ite_eq_right hz, zero_apply]
    exact Measure.ae_count_iff.1 (Lp.coeFn_zero ℂ 2 Measure.count) n

@[simp, grind =]
theorem steinCountMultiplierCLM_apply_of_nonneg {z : ℂ} (hz : 0 ≤ z.re)
    (f : Lp ℂ 2 (Measure.count : Measure ℕ)) (n : ℕ) :
    steinCountMultiplierCLM z f n = steinCountMultiplier z f n := by
  rw [steinCountMultiplierCLM_def, ite_eq_left hz]

@[simp, grind =]
theorem steinCountMultiplierCLM_of_neg {z : ℂ} (hz : z.re < 0) :
    steinCountMultiplierCLM z = 0 := by
  rw [steinCountMultiplierCLM, dite_eq_right (not_le.2 hz)]

/-- Series expansion of `⟪v, steinCountMultiplierCLM z u⟫_ℂ` on the half-plane `0 ≤ Re z`. -/
private theorem inner_steinCountMultiplierCLM_eq_tsum {z : ℂ} (hz : 0 ≤ z.re)
    (u v : Lp ℂ 2 (Measure.count : Measure ℕ)) :
    ⟪v, steinCountMultiplierCLM z u⟫_ℂ =
      ∑' n : ℕ, starRingEnd ℂ (v n) * (((n + 1 : ℕ) : ℂ) ^ (-z) * u n) := by
  have hint : Integrable (fun n : ℕ ↦ ⟪v n, steinCountMultiplierCLM z u n⟫_ℂ) Measure.count :=
    L2.integrable_inner v (steinCountMultiplierCLM z u)
  rw [L2.inner_def, MeasureTheory.integral_countable hint]
  refine tsum_congr fun n ↦ ?_
  rw [Measure.real_def, Measure.count_singleton, ENNReal.toReal_one, one_smul,
    steinCountMultiplierCLM_apply_of_nonneg hz, steinCountMultiplier_def, RCLike.inner_apply,
    mul_comm]

/-- Uniform convergence of the multiplier inner-product series on `{z : ℂ | 0 ≤ z.re}`. -/
private theorem tendstoUniformlyOn_inner_steinCountMultiplierCLM
    (u v : Lp ℂ 2 (Measure.count : Measure ℕ)) :
    TendstoUniformlyOn
      (fun (s : Finset ℕ) (z : ℂ) ↦
        ∑ n ∈ s, starRingEnd ℂ (v n) * (((n + 1 : ℕ) : ℂ) ^ (-z) * u n))
      (fun z ↦ ∑' n : ℕ, starRingEnd ℂ (v n) * (((n + 1 : ℕ) : ℂ) ^ (-z) * u n))
      atTop {z : ℂ | 0 ≤ z.re} := by
  have hsum : Summable (fun n : ℕ ↦ ‖v n‖ * ‖u n‖) := by
    have hint : Integrable (fun n : ℕ ↦ ⟪v n, u n⟫_ℂ) Measure.count := L2.integrable_inner v u
    have hnorm := summable_norm_iff.2 (integrable_count_iff.1 hint)
    refine hnorm.congr fun n ↦ ?_
    simp [RCLike.inner_apply, norm_mul, mul_comm]
  refine tendstoUniformlyOn_tsum hsum fun n z hz ↦ ?_
  rw [norm_mul, Complex.norm_conj]
  have hle := norm_steinCountMultiplier_le hz u n
  rw [steinCountMultiplier_def] at hle
  exact mul_le_mul_of_nonneg_left hle (norm_nonneg _)

/-- Positive witness exercising `steinInterpolation_clm_eLpNorm_le` end-to-end on
`(ℕ, Measure.count)`: interpolating `L² → L²` at `Re z = 0` and `L^∞ → L^∞` at `Re z = 1` at
`θ = 1 / 2` yields the `L⁴ → L⁴` bound. -/
theorem steinCountMultiplierCLM_eLpNorm_le (f : Lp ℂ 2 (Measure.count : Measure ℕ)) :
    eLpNorm (steinCountMultiplierCLM (1 / 2 : ℝ) f) 4 Measure.count ≤
      ENNReal.ofReal ((1 * steinDampFactor (1 / 2) 0) ^ (1 - (1 / 2 : ℝ)) *
        (1 * steinDampFactor (1 - 1 / 2) 0) ^ (1 / 2 : ℝ)) *
        eLpNorm f 4 Measure.count := by
  have hexp : (4 : ℝ≥0∞)⁻¹ =
      ENNReal.ofReal (1 - (1 / 2 : ℝ)) * (2 : ℝ≥0∞)⁻¹ + ENNReal.ofReal (1 / 2 : ℝ) * ∞⁻¹ := by
    rw [ENNReal.inv_top, mul_zero, add_zero]
    have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by ring
    rw [h12, ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat,
      one_div, ← ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
    norm_num
  have hterm_diff : ∀ (u v : Lp ℂ 2 (Measure.count : Measure ℕ)) (n : ℕ),
      Differentiable ℂ (fun z : ℂ ↦
        starRingEnd ℂ (v n) * (((n + 1 : ℕ) : ℂ) ^ (-z) * u n)) := by
    intro u v n
    have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)
    exact ((differentiable_id.neg.const_cpow (Or.inl hne)).mul_const (u n)).const_mul _
  refine steinInterpolation_clm_eLpNorm_le steinCountMultiplierCLM
    (p₀ := 2) (p₁ := ∞) (p := 4) (q₀ := 2) (q₁ := ∞) (q := 4) (θ := 1 / 2)
    one_le_two le_top one_le_two le_top ⟨by norm_num, by norm_num⟩ hexp hexp
    ENNReal.ofNat_ne_top ENNReal.ofNat_ne_top zero_le_one zero_le_one le_rfl le_rfl
    (fun u v ↦ ?_) (fun u v ↦ ?_) ⟨1, 0, zero_le_one, le_rfl, fun z hz ↦ ?_⟩
    (fun t u ↦ ?_) (fun t u ↦ ?_) f
  · have hunif := (tendstoUniformlyOn_inner_steinCountMultiplierCLM u v).mono
      (fun z (hz : z ∈ verticalClosedStrip 0 1) ↦ hz.1)
    have hcont_tsum : ContinuousOn
        (fun z : ℂ ↦ ∑' n : ℕ, starRingEnd ℂ (v n) * (((n + 1 : ℕ) : ℂ) ^ (-z) * u n))
        (verticalClosedStrip 0 1) :=
      hunif.continuousOn <| (Eventually.of_forall fun s ↦
        (Differentiable.fun_sum fun n _ ↦ hterm_diff u v n).continuous.continuousOn).frequently
    exact hcont_tsum.congr fun z hz ↦ inner_steinCountMultiplierCLM_eq_tsum hz.1 u v
  · have hunif := (tendstoUniformlyOn_inner_steinCountMultiplierCLM u v).mono
      (fun z (hz : z ∈ verticalStrip 0 1) ↦ hz.1.le)
    have hopen : IsOpen (verticalStrip 0 1) := isOpen_Ioo.preimage Complex.continuous_re
    have hdiff_tsum : DifferentiableOn ℂ
        (fun z : ℂ ↦ ∑' n : ℕ, starRingEnd ℂ (v n) * (((n + 1 : ℕ) : ℂ) ^ (-z) * u n))
        (verticalStrip 0 1) :=
      hunif.tendstoLocallyUniformlyOn.differentiableOn
        (Eventually.of_forall fun s ↦
          DifferentiableOn.fun_sum fun n _ ↦ (hterm_diff u v n).differentiableOn) hopen
    exact hdiff_tsum.congr fun z hz ↦ inner_steinCountMultiplierCLM_eq_tsum hz.1.le u v
  · have hz0 : 0 ≤ z.re := hz.1
    simp only [steinCountMultiplierCLM, dite_eq_left hz0, zero_mul, Real.exp_zero, mul_one]
    exact LinearMap.mkContinuous_norm_le _ zero_le_one _
  · have hre : 0 ≤ (Complex.I * (t : ℂ)).re := by simp
    simp only [Real.rpow_zero, mul_one, ENNReal.ofReal_one, one_mul]
    exact eLpNorm_mono Measurable.of_discrete.aestronglyMeasurable fun n ↦ by
      rw [steinCountMultiplierCLM_apply_of_nonneg hre]
      exact norm_steinCountMultiplier_le hre u n
  · have hre : 0 ≤ (1 + Complex.I * (t : ℂ)).re := by simp
    simp only [Real.rpow_zero, mul_one, ENNReal.ofReal_one, one_mul]
    exact eLpNorm_mono Measurable.of_discrete.aestronglyMeasurable fun n ↦ by
      rw [steinCountMultiplierCLM_apply_of_nonneg hre]
      exact norm_steinCountMultiplier_le hre u n

/-- Non-vacuity witness: evaluating `steinCountMultiplierCLM (1 / 2)` on the unit basis vector
`δ₀ ∈ L²(ℕ, count) ∩ L⁴(ℕ, count)` yields a strictly nonzero element of `L²(ℕ, count)` with
nonzero finite `L⁴` norm. -/
theorem steinCountMultiplierCLM_half_single_ne_zero :
    let e₀ : Lp ℂ 2 (Measure.count : Measure ℕ) :=
      indicatorConstLp 2 (MeasurableSet.singleton (0 : ℕ)) (by simp) (1 : ℂ)
    steinCountMultiplierCLM (1 / 2 : ℝ) e₀ ≠ 0 ∧
      eLpNorm (steinCountMultiplierCLM (1 / 2 : ℝ) e₀) 4 Measure.count ≠ 0 ∧
      eLpNorm e₀ 4 Measure.count < ∞ := by
  intro e₀
  have he₀ : ∀ n : ℕ, e₀ n = Set.indicator {(0 : ℕ)} (fun _ ↦ (1 : ℂ)) n :=
    Measure.ae_count_iff.1 (indicatorConstLp_coeFn (p := 2)
      (hs := MeasurableSet.singleton (0 : ℕ)) (hμs := by simp) (c := (1 : ℂ)))
  have hre : (0 : ℝ) ≤ ((1 / 2 : ℝ) : ℂ).re := by norm_num
  have hval0 : steinCountMultiplierCLM (1 / 2 : ℝ) e₀ 0 = 1 := by
    rw [steinCountMultiplierCLM_apply_of_nonneg hre, steinCountMultiplier_def, he₀ 0]
    simp
  have hne0 : steinCountMultiplierCLM (1 / 2 : ℝ) e₀ ≠ 0 := by
    intro h0
    have := Measure.ae_count_iff.1 (Lp.coeFn_zero ℂ 2 Measure.count) 0
    rw [h0, this] at hval0
    exact one_ne_zero hval0.symm
  refine ⟨hne0, ?_, ?_⟩
  · intro he4
    have hae0 := (eLpNorm_eq_zero_iff (by norm_num : (4 : ℝ≥0∞) ≠ 0)).1 he4
    exact one_ne_zero (hval0.symm.trans (Measure.ae_count_iff.1 hae0 0))
  · have hEq : (e₀ : ℕ → ℂ) = Set.indicator {(0 : ℕ)} (fun _ ↦ (1 : ℂ)) := funext he₀
    rw [hEq, eLpNorm_indicator_const (MeasurableSet.singleton (0 : ℕ)).nullMeasurableSet
      (by norm_num : (4 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top]
    simp

/-- Negative witness: `Φ(z) = exp (sin (π * z))` is entire and satisfies `‖Φ(i t)‖ = 1` and
`‖Φ(1 + i t)‖ = 1` for all `t ∈ ℝ`, yet `‖Φ(1 / 2)‖ = exp 1 > 1`. This demonstrates that the
exponential vertical growth hypothesis in `norm_le_interp_of_constBoundary` (and Stein's theorem)
cannot be dropped. -/
theorem norm_exp_sin_pi_half_gt_one :
    let Φ : ℂ → ℂ := fun z ↦ Complex.exp (Complex.sin ((Real.pi : ℂ) * z))
    Differentiable ℂ Φ ∧
    (∀ t : ℝ, ‖Φ (Complex.I * t)‖ = 1) ∧
    (∀ t : ℝ, ‖Φ (1 + Complex.I * t)‖ = 1) ∧
    1 < ‖Φ (1 / 2 : ℝ)‖ := by
  intro Φ
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Complex.differentiable_exp.comp
      (Complex.differentiable_sin.comp (differentiable_id.const_mul _))
  · intro t
    simp only [Φ, Complex.norm_exp]
    have harg : (Real.pi : ℂ) * (Complex.I * (t : ℂ)) = ((Real.pi * t : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.sin_mul_I]
    have hre : (Complex.sinh ((Real.pi * t : ℝ) : ℂ) * Complex.I).re = 0 := by
      rw [Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, zero_sub,
        ← Complex.ofReal_sinh, Complex.ofReal_im, mul_one, neg_zero]
    rw [hre, Real.exp_zero]
  · intro t
    simp only [Φ, Complex.norm_exp]
    have harg : (Real.pi : ℂ) * (1 + Complex.I * (t : ℂ)) =
        ((Real.pi * t : ℝ) : ℂ) * Complex.I + (Real.pi : ℂ) := by
      push_cast; ring
    rw [harg, Complex.sin_add_pi, neg_re, Complex.sin_mul_I]
    have hre : (Complex.sinh ((Real.pi * t : ℝ) : ℂ) * Complex.I).re = 0 := by
      rw [Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, zero_sub,
        ← Complex.ofReal_sinh, Complex.ofReal_im, mul_one, neg_zero]
    rw [hre, neg_zero, Real.exp_zero]
  · simp only [Φ, Complex.norm_exp]
    have harg : (Real.pi : ℂ) * (((1 / 2 : ℝ) : ℂ)) = ((Real.pi / 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [harg, Complex.sin_ofReal_re, Real.sin_pi_div_two]
    exact Real.one_lt_exp_iff.2 one_pos

end Witnesses

end TauCeti
