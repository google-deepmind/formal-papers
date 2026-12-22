module

public import PaperLib.Analysis.CoronaCauchyBeltrami.MeasurableRiemann.Basic
public import TauCeti.Analysis.Complex.Wirtinger.Beurling.Basic
public import TauCeti.Analysis.Complex.Pompeiu.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Complex.Pompeiu.Pointwise
import TauCeti.Analysis.Complex.Wirtinger.Beurling.Cauchy
import TauCeti.Analysis.Complex.Wirtinger.Beurling.Lp
import TauCeti.Analysis.Sobolev.Morrey.Basic
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Bilinear
import TauCeti.MeasureTheory.Function.Lp.Operator.Extension
import TauCeti.MeasureTheory.Function.SimpleFunc.Dense
import TauCeti.MeasureTheory.Integral.RieszThorin

/-!
# Beurling `L^p` Contraction and Compact-Support Cauchy Transform

This module builds the Calderón–Zygmund, Morrey–Sobolev, and weak-derivative machinery needed for
the pure-proof under standard Lean axioms of Ahlfors–Bers continuous parameter dependence
(`Complex.ahlforsBers_beltrami_continuity`):

1. **Riesz–Thorin contraction and adjoint identity for the Beurling operator**: interpolating
   `TauCeti.beurlingL2 ℂ` between `(2, 2)` and `(4, 4)` produces, for every `0 ≤ k < 1`, an
   exponent `p ∈ (2, 4)` with `k * ‖beurlingLp p‖ < 1`, together with smooth compact-support
   mollification, `L²`/`L^p` compatibility, and the distributional adjoint identity
   `∫ (∂_{\bar z} φ) * (B_p g) = ∫ (∂_z φ) * g`.
2. **Cauchy transform on compactly supported `L^p` (`2 < p < ∞`)**: global `(1 - 2 / p)`-Hölder
   continuity (via Morrey's inequality on smooth approximants), global supremum bounds, and
   `TauCeti`-backed continuity, decay at infinity, and weak Fréchet derivatives
   `∂_z (T h) = B_p h` and `∂_{\bar z} (T h) = h` (kept for downstream `PaperLib` callers until
   external callers migrate directly to `TauCeti`).
-/

@[expose] public section

namespace Complex.AhlforsBers

open MeasureTheory Metric Set Filter Topology Function ContinuousLinearMap Bornology
  TopologicalSpace
open scoped ENNReal NNReal Real ComplexConjugate ContDiff Convolution Distributions

/-! ### Section 0: Small `L^p` and Hölder helper lemmas -/

/-- `1 ≤ (p : ℝ≥0∞)` as a `Fact` for any `p : ℝ≥0` with `2 < p`. -/
theorem fact_one_le_of_two_lt {p : ℝ≥0} (hp2 : (2 : ℝ≥0) < p) : Fact (1 ≤ (p : ℝ≥0∞)) :=
  ⟨by exact_mod_cast ((by norm_num : (1 : ℝ≥0) ≤ 2).trans hp2.le)⟩

/-- `1 < (p : ℝ≥0∞)` for any `p : ℝ≥0` with `2 < p`. -/
theorem one_lt_coe_of_two_lt {p : ℝ≥0} (hp2 : (2 : ℝ≥0) < p) : (1 : ℝ≥0∞) < (p : ℝ≥0∞) := by
  exact_mod_cast ((by norm_num : (1 : ℝ≥0) < 2).trans hp2)

/-- The conjugate exponent of `p > 2` satisfies `q < 2`. -/
theorem conjExponent_lt_two_of_two_lt {p : ℝ≥0} (hp2 : (2 : ℝ≥0) < p) :
    ENNReal.conjExponent (p : ℝ≥0∞) < 2 := by
  have hp1 : (1 : ℝ≥0∞) ≤ (p : ℝ≥0∞) := (one_lt_coe_of_two_lt hp2).le
  have hpq : (p : ℝ≥0∞).HolderConjugate (ENNReal.conjExponent (p : ℝ≥0∞)) :=
    ENNReal.HolderConjugate.conjExponent hp1
  have h2 : (2 : ℝ≥0∞) < (p : ℝ≥0∞) := by exact_mod_cast hp2
  have hinv : ((p : ℝ≥0∞))⁻¹ < (2 : ℝ≥0∞)⁻¹ := ENNReal.inv_lt_inv.2 h2
  have hsum : ((p : ℝ≥0∞))⁻¹ + (ENNReal.conjExponent (p : ℝ≥0∞))⁻¹ = 1 := by
    simpa using hpq.inv_add_inv_eq_inv
  have h2half : (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ = 1 := by
    rw [← two_mul, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]
  refine ENNReal.inv_lt_inv.1 ?_
  by_contra hle
  push Not at hle
  have hq0 : ENNReal.conjExponent (p : ℝ≥0∞) ≠ 0 := (zero_lt_one.trans_le hpq.symm.one_le).ne'
  have hlt : ((p : ℝ≥0∞))⁻¹ + (ENNReal.conjExponent (p : ℝ≥0∞))⁻¹ < 1 :=
    (ENNReal.add_lt_add_of_lt_of_le (ENNReal.inv_ne_top.2 hq0) hinv hle).trans_eq h2half
  exact hlt.ne hsum

/-- Hölder bound for the Bochner integral of a product of `L^q` and `L^p` functions. -/
theorem norm_integral_mul_le_eLpNorm_mul_eLpNorm {p q : ℝ≥0∞} [hpq : ENNReal.HolderConjugate q p]
    {a u : ℂ → ℂ} (ha : MemLp a q volume) (hu : MemLp u p volume) :
    ‖∫ z, a z * u z‖ ≤ (eLpNorm a q volume).toReal * (eLpNorm u p volume).toReal := by
  have hmul : MemLp (fun z ↦ a z * u z) 1 volume := ha.fun_mul hu
  have hint : Integrable (fun z ↦ a z * u z) volume := memLp_one_iff_integrable.1 hmul
  have hle : eLpNorm (fun z ↦ a z * u z) 1 volume ≤ eLpNorm a q volume * eLpNorm u p volume := by
    have h := eLpNorm_smul_le_mul_eLpNorm (p := q) (q := p) (r := 1) (μ := volume)
      ha.aestronglyMeasurable hu.aestronglyMeasurable
    simpa only [Pi.smul_def, smul_eq_mul, Pi.mul_def] using h
  have hfin : eLpNorm a q volume * eLpNorm u p volume ≠ ⊤ :=
    ENNReal.mul_ne_top ha.eLpNorm_lt_top.ne hu.eLpNorm_lt_top.ne
  have hreal := ENNReal.toReal_mono hfin hle
  rw [ENNReal.toReal_mul, eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hint,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)] at hreal
  exact (norm_integral_le_integral_norm _).trans hreal

/-- `L^p` dominated convergence to zero for `1 ≤ p < ⊤`. -/
theorem tendsto_eLpNorm_zero_of_dominated_convergence {E : Type*} [NormedAddCommGroup E]
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ⊤) {fn : ℕ → ℂ → E} (bound : ℂ → ℝ)
    (hbound_mem : MemLp bound p volume)
    (hmeas : ∀ n, AEStronglyMeasurable (fn n) volume)
    (hbound : ∀ n, ∀ᵐ z ∂volume, ‖fn n z‖ ≤ bound z)
    (hpt : ∀ᵐ z ∂volume, Tendsto (fun n ↦ fn n z) atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm (fn n) p volume) atTop (𝓝 0) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hlint : Tendsto (fun n ↦ ∫⁻ z, ‖fn n z‖ₑ ^ p.toReal ∂volume) atTop (𝓝 0) := by
    have hdom_fin : (∫⁻ z, ‖bound z‖ₑ ^ p.toReal ∂volume) ≠ ⊤ := by
      have hlt := hbound_mem.eLpNorm_lt_top
      rw [eLpNorm_eq_eLpNorm' hp0 hp_top hbound_mem.aestronglyMeasurable, eLpNorm', one_div,
        ENNReal.rpow_lt_top_iff_of_pos (inv_pos.2 hp_pos)] at hlt
      exact hlt.ne
    have hlim0 : (∫⁻ _ : ℂ, (0 : ℝ≥0∞) ∂volume) = 0 := by simp
    rw [← hlim0]
    refine tendsto_lintegral_of_dominated_convergence' (fun z ↦ ‖bound z‖ₑ ^ p.toReal)
      (fun n ↦ (hmeas n).eNorm.pow_const p.toReal) (fun n ↦ ?_) hdom_fin ?_
    · filter_upwards [hbound n] with z hz
      refine ENNReal.rpow_le_rpow ?_ hp_pos.le
      have hnn : 0 ≤ bound z := (norm_nonneg _).trans hz
      rw [← ofReal_norm, ← ofReal_norm, Real.norm_of_nonneg hnn]
      exact ENNReal.ofReal_le_ofReal hz
    · filter_upwards [hpt] with z hz
      have hen : Tendsto (fun n ↦ ‖fn n z‖ₑ) atTop (𝓝 0) := by
        simpa using (tendsto_zero_iff_norm_tendsto_zero.1 hz).eNorm
      have hpow : Tendsto (fun n ↦ ‖fn n z‖ₑ ^ p.toReal) atTop (𝓝 ((0 : ℝ≥0∞) ^ p.toReal)) :=
        (ENNReal.continuous_rpow_const (y := p.toReal)).continuousAt.tendsto.comp hen
      simpa [ENNReal.zero_rpow_of_pos hp_pos] using hpow
  have hrpow : Tendsto (fun n ↦ (∫⁻ z, ‖fn n z‖ₑ ^ p.toReal ∂volume) ^ (1 / p.toReal))
      atTop (𝓝 ((0 : ℝ≥0∞) ^ (1 / p.toReal))) :=
    (ENNReal.continuous_rpow_const (y := 1 / p.toReal)).continuousAt.tendsto.comp hlint
  rw [ENNReal.zero_rpow_of_pos (one_div_pos.2 hp_pos)] at hrpow
  refine hrpow.congr fun n ↦ ?_
  rw [eLpNorm_eq_eLpNorm' hp0 hp_top (hmeas n), eLpNorm']

/-! ### Section 1: Riesz–Thorin contraction and adjoint identity for the Beurling operator -/

/-- Extend `TauCeti.beurlingL2 ℂ` from `L²` simple functions to a `ℂ`-linear map on all simple
functions into `ℂ →ₘ[volume] ℂ`. -/
private theorem exists_linearMap_beurlingL2 :
    ∃ U : SimpleFunc ℂ ℂ →ₗ[ℂ] (ℂ →ₘ[volume] ℂ),
      ∀ (s : SimpleFunc ℂ ℂ) (hs : MemLp s 2 volume),
        U s = (TauCeti.beurlingL2 ℂ (hs.toLp s) : ℂ →ₘ[volume] ℂ) := by
  let S : Submodule ℂ (SimpleFunc ℂ ℂ) :=
    { carrier := {s | MemLp s 2 volume}
      add_mem' := fun ha hb ↦ ha.add hb
      zero_mem' := MemLp.zero
      smul_mem' := fun c _ hs ↦ hs.const_smul c }
  let T₀ : S →ₗ[ℂ] (ℂ →ₘ[volume] ℂ) :=
    { toFun := fun s ↦ (TauCeti.beurlingL2 ℂ (s.property.toLp s) : ℂ →ₘ[volume] ℂ)
      map_add' := fun a b ↦ by
        have h : TauCeti.beurlingL2 ℂ ((a + b).property.toLp (↑(a + b) : SimpleFunc ℂ ℂ)) =
            TauCeti.beurlingL2 ℂ (a.property.toLp a) +
                TauCeti.beurlingL2 ℂ (b.property.toLp b) := by
          rw [← map_add, ← MemLp.toLp_add]
          exact congrArg (TauCeti.beurlingL2 ℂ) (MemLp.toLp_congr _ _ (by simp))
        exact congrArg (fun u : Lp ℂ 2 volume ↦ (u : ℂ →ₘ[volume] ℂ)) h
      map_smul' := fun c a ↦ by
        have h : TauCeti.beurlingL2 ℂ ((c • a).property.toLp (↑(c • a) : SimpleFunc ℂ ℂ)) =
            c • TauCeti.beurlingL2 ℂ (a.property.toLp a) := by
          rw [← map_smul, ← MemLp.toLp_const_smul]
          exact congrArg (TauCeti.beurlingL2 ℂ) (MemLp.toLp_congr _ _ (by simp))
        exact congrArg (fun u : Lp ℂ 2 volume ↦ (u : ℂ →ₘ[volume] ℂ)) h }
  obtain ⟨U, hU⟩ := LinearMap.exists_extend T₀
  exact ⟨U, fun s hs ↦ LinearMap.congr_fun hU ⟨s, hs⟩⟩

/-- Riesz–Thorin interpolation for `TauCeti.beurlingL2 ℂ` between `(2, 2)` and `(4, 4)`: for any
`θ ∈ (0, 1)` and `p = 4 / (2 - θ) ∈ (2, 4)`, the `L^p` norm of `beurlingL2` is bounded by
`M₄ ^ θ`, where `M₄ ≥ 1` is any `L⁴` bound for `beurlingL2`. -/
private theorem eLpNorm_beurlingL2_interp_le {M₄ : ℝ≥0} (hM₄_pos : 1 ≤ M₄)
    (hM₄ : ∀ u : Lp ℂ 2 volume,
      eLpNorm (TauCeti.beurlingL2 ℂ u) 4 volume ≤ M₄ * eLpNorm u 4 volume)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    let p : ℝ≥0 := ⟨4 / (2 - θ), div_nonneg (by norm_num) (by linarith [hθ.2])⟩
    ∀ u : Lp ℂ 2 volume,
      eLpNorm (TauCeti.beurlingL2 ℂ u) (p : ℝ≥0∞) volume ≤
        (M₄ ^ θ : ℝ≥0) * eLpNorm u (p : ℝ≥0∞) volume := by
  intro p u
  have h2θ : 0 < 2 - θ := by linarith [hθ.2]
  have hptop : (p : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  have hp_inv : ((p : ℝ≥0∞))⁻¹ =
      ENNReal.ofReal (1 - θ) * (2 : ℝ≥0∞)⁻¹ + ENNReal.ofReal θ * (4 : ℝ≥0∞)⁻¹ := by
    have hp_eq : (p : ℝ≥0∞) = ENNReal.ofReal (4 / (2 - θ)) := by
      rw [ENNReal.ofReal_eq_coe_nnreal (div_nonneg (by norm_num) h2θ.le)]
      rfl
    rw [hp_eq, ← ENNReal.ofReal_inv_of_pos (div_pos (by norm_num) h2θ)]
    have h2 : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (2⁻¹ : ℝ) := by
      rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
    have h4 : (4 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (4⁻¹ : ℝ) := by
      rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
    rw [h2, h4, ← ENNReal.ofReal_mul (by linarith [hθ.2]), ← ENNReal.ofReal_mul hθ.1.le,
      ← ENNReal.ofReal_add (mul_nonneg (by linarith [hθ.2]) (by norm_num))
        (mul_nonneg hθ.1.le (by norm_num))]
    congr 1
    field_simp
    ring
  have hM₄_ne : M₄ ≠ 0 := (zero_lt_one.trans_le hM₄_pos).ne'
  obtain ⟨U, hU⟩ := exists_linearMap_beurlingL2
  have hsimple : ∀ (g : SimpleFunc ℂ ℂ) (hg : MemLp g 2 volume),
      eLpNorm (TauCeti.beurlingL2 ℂ (hg.toLp g)) (p : ℝ≥0∞) volume ≤
        ((M₄ ^ θ : ℝ≥0) : ℝ≥0∞) * eLpNorm g (p : ℝ≥0∞) volume := by
    intro g hg
    have key := TauCeti.eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_of_ne_top (T := U) (μ := volume)
      (ν := volume) one_le_two (by norm_num : (1 : ℝ≥0∞) ≤ 4) hθ hp_inv hp_inv hptop
      (M₀ := 1) (M₁ := M₄) (fun s ↦ ?_) (fun s ↦ ?_) g
    · rw [hU g hg, NNReal.one_rpow, one_mul] at key
      exact key
    · by_cases hs : MemLp s 2 volume
      · rw [hU s hs]
        exact (ContinuousLinearMap.eLpNorm_apply_le_of_norm_le (TauCeti.beurlingL2 ℂ)
          TauCeti.norm_beurlingL2_le _).trans_eq (by rw [eLpNorm_congr_ae hs.coeFn_toLp])
      · rw [SimpleFunc.eLpNorm_eq_top_of_not_memLp two_ne_zero ENNReal.ofNat_ne_top hs,
          ENNReal.coe_one, one_mul]
        exact le_top
    · by_cases hs : MemLp s 2 volume
      · rw [hU s hs]
        exact (hM₄ _).trans_eq (by rw [eLpNorm_congr_ae hs.coeFn_toLp])
      · rw [SimpleFunc.eLpNorm_eq_top_of_not_memLp (by norm_num) ENNReal.ofNat_ne_top hs,
          ENNReal.mul_top (by exact_mod_cast hM₄_ne)]
        exact le_top
  exact (TauCeti.beurlingL2 ℂ).continuous.eLpNorm_apply_le_of_forall_simpleFunc
    ENNReal.ofNat_ne_top hsimple u

/-- **Riesz–Thorin Beurling contraction**: for every `0 ≤ k < 1`, there exists an exponent
`p : ℝ≥0` with `2 < p < 4` such that `k * ‖beurlingLp p‖ < 1`. -/
theorem exists_beurlingLp_exponent_mul_norm_lt_one {k : ℝ} (hk : IsBeltramiCoeff k) :
    ∃ (p : ℝ≥0) (hp2 : (2 : ℝ≥0) < p) (_ : p < 4),
      ∀ [Fact (1 ≤ (p : ℝ≥0∞))],
        k * ‖TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞)
          (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top‖ < 1 := by
  obtain ⟨C₄, hC₄⟩ := TauCeti.exists_eLpNorm_beurlingL2_le (F := ℂ) (p := 4)
    (by norm_num) ENNReal.ofNat_ne_top
  let M₄ : ℝ≥0 := max C₄ 1
  have hM₄_ge : 1 ≤ M₄ := le_max_right C₄ 1
  have hM₄ : ∀ u : Lp ℂ 2 volume,
      eLpNorm (TauCeti.beurlingL2 ℂ u) 4 volume ≤ M₄ * eLpNorm u 4 volume := fun u ↦ by
    refine (hC₄ u).trans ?_
    gcongr
    exact le_max_left C₄ 1
  have htend : Tendsto (fun θ : ℝ ↦ k * (M₄ : ℝ) ^ θ) (𝓝[>] 0)
      (𝓝 (k * (M₄ : ℝ) ^ (0 : ℝ))) := by
    have hpos : (0 : ℝ) < (M₄ : ℝ) := by exact_mod_cast zero_lt_one.trans_le hM₄_ge
    exact tendsto_const_nhds.mul
      ((Real.continuousAt_const_rpow hpos.ne').tendsto.mono_left nhdsWithin_le_nhds)
  rw [Real.rpow_zero, mul_one] at htend
  have hev : ∀ᶠ θ in 𝓝[>] (0 : ℝ), k * (M₄ : ℝ) ^ θ < 1 ∧ θ ∈ Set.Ioo (0 : ℝ) 1 := by
    filter_upwards [htend.eventually (gt_mem_nhds hk.lt_one),
      Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with θ h₁ h₂ using ⟨h₁, h₂⟩
  obtain ⟨θ, hθ_bound, hθ⟩ := hev.exists
  let p : ℝ≥0 := ⟨4 / (2 - θ), div_nonneg (by norm_num) (by linarith [hθ.2])⟩
  have h2θ : 0 < 2 - θ := by linarith [hθ.2]
  have hp2 : (2 : ℝ≥0) < p := by
    change (2 : ℝ) < 4 / (2 - θ)
    rw [lt_div_iff₀ h2θ]
    linarith [hθ.1]
  have hp4 : p < 4 := by
    change (4 / (2 - θ) : ℝ) < 4
    rw [div_lt_iff₀ h2θ]
    linarith [hθ.2]
  refine ⟨p, hp2, hp4, ?_⟩
  intro _
  have hnorm : ‖TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞)
      (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top‖ ≤ (M₄ ^ θ : ℝ≥0) :=
    TauCeti.norm_beurlingLp_le (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top
      (eLpNorm_beurlingL2_interp_le hM₄_ge hM₄ hθ)
  calc k * ‖TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞)
          (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top‖
      ≤ k * ((M₄ ^ θ : ℝ≥0) : ℝ) := mul_le_mul_of_nonneg_left hnorm hk.nonneg
    _ = k * (M₄ : ℝ) ^ θ := by rw [NNReal.coe_rpow]
    _ < 1 := hθ_bound

/-- Smooth compactly supported mollification of any compactly supported `L^p` function (`1 ≤ p < ⊤`)
converges to it in `L^p` while keeping uniform compact support. -/
theorem exists_contDiff_hasCompactSupport_tendsto_eLpNorm {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {f : ℂ → ℂ} {R : ℝ} (_hR : 0 ≤ R) (hf : MemLp f p volume) (hsupp : support f ⊆ closedBall 0 R) :
    ∃ fn : ℕ → ℂ → ℂ,
      (∀ n, ContDiff ℝ ∞ (fn n)) ∧
      (∀ n, HasCompactSupport (fn n)) ∧
      (∀ n, support (fn n) ⊆ closedBall 0 (R + 1)) ∧
      Tendsto (fun n ↦ eLpNorm (fn n - f) p volume) atTop (𝓝 0) := by
  let φ : ℕ → ContDiffBump (0 : ℂ) := ContDiffBump.shrinking (c := (0 : ℂ)) one_pos
  have hφ_tend : Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0) :=
    ContDiffBump.tendsto_rOut_shrinking one_pos
  have hfi : Integrable f volume := by
    have : IsFiniteMeasure (volume.restrict (closedBall (0 : ℂ) R)) :=
      isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
    have h1 : Integrable ((closedBall (0 : ℂ) R).indicator f) volume :=
      (integrable_indicator_iff isClosed_closedBall.measurableSet).2
        ((hf.restrict _).integrable Fact.out)
    rwa [indicator_eq_self.2 hsupp] at h1
  let fn : ℕ → ℂ → ℂ := fun n ↦ (φ n).normed volume ⋆[lsmul ℝ ℝ, volume] f
  have hfn_supp : ∀ n, support (fn n) ⊆ closedBall 0 (R + 1) := fun n ↦ by
    refine (subset_tsupport _).trans <|
      (ContDiffBump.tsupport_normed_convolution_subset (φ n)).trans ?_
    rintro z ⟨x, hx, y, hy, rfl⟩
    have hts : tsupport f ⊆ closedBall 0 R := closure_minimal hsupp isClosed_closedBall
    have hx' : ‖x‖ ≤ 1 := by
      rw [mem_closedBall_zero_iff] at hx
      have hr : (φ n).rOut = 1 / ((n : ℝ) + 1) := ContDiffBump.rOut_shrinking one_pos n
      rw [hr] at hx
      exact hx.trans (div_le_self zero_le_one (by linarith [n.cast_nonneg' (α := ℝ)]))
    have hy' : ‖y‖ ≤ R := mem_closedBall_zero_iff.1 (hts hy)
    rw [mem_closedBall_zero_iff]
    exact (norm_add_le x y).trans (by linarith)
  refine ⟨fn, fun n ↦ ?_, fun n ↦ ?_, hfn_supp,
    TauCeti.tendsto_eLpNorm_normed_convolution_sub hp hφ_tend hf⟩
  · exact (φ n).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
      (φ n).contDiff_normed hfi.locallyIntegrable
  · exact HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (R + 1))
      (hfn_supp n)

/-- Compactly supported `MemLp` at `p ≥ 2` implies `MemLp` at `2`. -/
theorem memLp_two_of_memLp_of_support_subset {p : ℝ≥0∞} (hp : 2 ≤ p) {f : ℂ → ℂ} {R : ℝ}
    (hf : MemLp f p volume) (hsupp : support f ⊆ closedBall 0 R) :
    MemLp f 2 volume := by
  have : IsFiniteMeasure (volume.restrict (closedBall (0 : ℂ) R)) :=
    isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
  have hm : NullMeasurableSet (closedBall (0 : ℂ) R) volume :=
    (isClosed_closedBall (x := (0 : ℂ)) (ε := R)).measurableSet.nullMeasurableSet
  have h2 : MemLp ((closedBall (0 : ℂ) R).indicator f) 2 volume :=
    (memLp_indicator_iff_restrict hm).2 ((hf.restrict _).mono_exponent hp)
  rwa [indicator_eq_self.2 hsupp] at h2

/-- Compactly supported `MemLp` at `p ≥ 1` implies `Integrable`. -/
theorem integrable_of_memLp_of_support_subset {p : ℝ≥0∞} (hp : 1 ≤ p) {f : ℂ → ℂ} {R : ℝ}
    (hf : MemLp f p volume) (hsupp : support f ⊆ closedBall 0 R) :
    Integrable f volume := by
  have : IsFiniteMeasure (volume.restrict (closedBall (0 : ℂ) R)) :=
    isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
  have h1 : Integrable ((closedBall (0 : ℂ) R).indicator f) volume :=
    (integrable_indicator_iff isClosed_closedBall.measurableSet).2 ((hf.restrict _).integrable hp)
  rwa [indicator_eq_self.2 hsupp] at h1

/-- Compatibility of `beurlingLp p` and `beurlingL2` on compactly supported `L^p` functions
(`2 ≤ p < ⊤`). -/
theorem beurlingLp_ae_eq_beurlingL2_of_support_subset {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp2 : 2 ≤ p) (hp_top : p ≠ ⊤) {f : ℂ → ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hfp : MemLp f p volume) (hf2 : MemLp f 2 volume) (hsupp : support f ⊆ closedBall 0 R) :
    (TauCeti.beurlingLp (F := ℂ) p (lt_of_lt_of_le (by norm_num) hp2) hp_top (hfp.toLp f) :
        ℂ → ℂ) =ᵐ[volume]
      (TauCeti.beurlingL2 ℂ (hf2.toLp f) : ℂ → ℂ) := by
  have hp1 : 1 < p := lt_of_lt_of_le (by norm_num) hp2
  obtain ⟨fn, hfn_sm, hfn_cpt, hfn_supp, hfn_lim⟩ :=
    exists_contDiff_hasCompactSupport_tendsto_eLpNorm hp_top hR hfp hsupp
  have hfn_p : ∀ n, MemLp (fn n) p volume := fun n ↦
    (hfn_sm n).continuous.memLp_of_hasCompactSupport (hfn_cpt n)
  have hfn_2 : ∀ n, MemLp (fn n) 2 volume := fun n ↦
    (hfn_sm n).continuous.memLp_of_hasCompactSupport (hfn_cpt n)
  have hlim_p : Tendsto (fun n ↦ (hfn_p n).toLp (fn n)) atTop (𝓝 (hfp.toLp f)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    refine hfn_lim.congr fun n ↦ eLpNorm_congr_ae ?_
    filter_upwards [(hfn_p n).coeFn_toLp, hfp.coeFn_toLp] with z h₁ h₂
    simp only [Pi.sub_apply, h₁, h₂]
  have hlim_2 : Tendsto (fun n ↦ (hfn_2 n).toLp (fn n)) atTop (𝓝 (hf2.toLp f)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    have hfin : volume (closedBall (0 : ℂ) (R + 1)) ≠ ⊤ := measure_closedBall_lt_top.ne
    have hbound : ∀ n, eLpNorm (fn n - f) 2 volume ≤
        volume (closedBall (0 : ℂ) (R + 1)) ^ ((2 : ℝ≥0∞)⁻¹.toReal - p⁻¹.toReal) *
          eLpNorm (fn n - f) p volume := fun n ↦ by
      have hsub : support (fn n - f) ⊆ closedBall 0 (R + 1) := by
        intro z hz
        by_contra hnot
        apply hz
        simp only [Pi.sub_apply, sub_eq_zero]
        have h1 : fn n z = 0 := notMem_support.1 fun h ↦ hnot (hfn_supp n h)
        have h2 : f z = 0 := notMem_support.1 fun h ↦
          hnot (closedBall_subset_closedBall (by linarith) (hsupp h))
        rw [h1, h2]
      have h_eq : (closedBall (0 : ℂ) (R + 1)).indicator (fn n - f) = fn n - f :=
        indicator_eq_self.2 hsub
      have hm : NullMeasurableSet (closedBall (0 : ℂ) (R + 1)) volume :=
        (isClosed_closedBall (x := (0 : ℂ)) (ε := R + 1)).measurableSet.nullMeasurableSet
      rw [← h_eq, eLpNorm_indicator_eq_eLpNorm_restrict hm,
        eLpNorm_indicator_eq_eLpNorm_restrict hm]
      have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
        (μ := volume.restrict (closedBall (0 : ℂ) (R + 1))) hp2
        ((hfn_p n).sub hfp).aestronglyMeasurable.restrict
      rw [Measure.restrict_apply_univ, mul_comm] at hle
      simpa only [one_div, ENNReal.toReal_inv] using hle
    have hexp_nn : 0 ≤ (2 : ℝ≥0∞)⁻¹.toReal - p⁻¹.toReal := by
      have : p⁻¹.toReal ≤ (2 : ℝ≥0∞)⁻¹.toReal :=
        ENNReal.toReal_mono (by simp) (ENNReal.inv_le_inv.2 hp2)
      linarith
    have hrpow_ne : volume (closedBall (0 : ℂ) (R + 1)) ^
        ((2 : ℝ≥0∞)⁻¹.toReal - p⁻¹.toReal) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg hexp_nn hfin
    have hlim2_fn : Tendsto (fun n ↦ eLpNorm (fn n - f) 2 volume) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using ENNReal.Tendsto.const_mul hfn_lim (Or.inr hrpow_ne))
        (Eventually.of_forall fun _ ↦ zero_le) (Eventually.of_forall hbound)
    refine hlim2_fn.congr fun n ↦ eLpNorm_congr_ae ?_
    filter_upwards [(hfn_2 n).coeFn_toLp, hf2.coeFn_toLp] with z h₁ h₂
    simp [h₁, h₂]
  have hBp_lim := ((TauCeti.beurlingLp (F := ℂ) p hp1 hp_top).continuous.tendsto _).comp hlim_p
  have hB2_lim := ((TauCeti.beurlingL2 ℂ).continuous.tendsto _).comp hlim_2
  obtain ⟨ns, hns, hae_p⟩ := (tendstoInMeasure_of_tendsto_Lp hBp_lim).exists_seq_tendsto_ae
  obtain ⟨ms, hms, hae_2⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hB2_lim.comp hns.tendsto_atTop)).exists_seq_tendsto_ae
  have hae_eq : ∀ k, (TauCeti.beurlingLp (F := ℂ) p hp1 hp_top ((hfn_p k).toLp (fn k)) :
        ℂ → ℂ) =ᵐ[volume]
      (TauCeti.beurlingL2 ℂ ((hfn_2 k).toLp (fn k)) : ℂ → ℂ) := fun k ↦ by
    have h1 := (hfn_cpt k).wirtingerDeriv_cauchyTransform_ae_eq_beurlingLp (hfn_sm k) hp1 hp_top
    have h2 := (hfn_cpt k).wirtingerDeriv_cauchyTransform_ae_eq_beurlingL2 (hfn_sm k)
    exact h1.symm.trans h2
  filter_upwards [hae_p, hae_2, ae_all_iff.2 fun j ↦ hae_eq (ns (ms j))] with z hp_z h2_z heq_z
  have hp_sub : Tendsto (fun j ↦ (TauCeti.beurlingLp (F := ℂ) p hp1 hp_top
      ((hfn_p (ns (ms j))).toLp (fn (ns (ms j)))) : ℂ → ℂ) z) atTop
      (𝓝 ((TauCeti.beurlingLp (F := ℂ) p hp1 hp_top (hfp.toLp f) : ℂ → ℂ) z)) :=
    hp_z.comp hms.tendsto_atTop
  have hp_sub' : Tendsto (fun j ↦ (TauCeti.beurlingL2 ℂ
      ((hfn_2 (ns (ms j))).toLp (fn (ns (ms j)))) : ℂ → ℂ) z) atTop
      (𝓝 ((TauCeti.beurlingLp (F := ℂ) p hp1 hp_top (hfp.toLp f) : ℂ → ℂ) z)) :=
    hp_sub.congr fun j ↦ heq_z j
  exact tendsto_nhds_unique hp_sub' h2_z

/-- Integration by parts for directional Fréchet derivatives when `φ` has compact support. -/
theorem integral_fderiv_mul_eq_neg_integral_mul_fderiv {φ u : ℂ → ℂ}
    (hφ_cpt : HasCompactSupport φ) (hφ : ContDiff ℝ 1 φ) (hu : ContDiff ℝ 1 u) (v : ℂ) :
    ∫ z, fderiv ℝ φ z v * u z = -∫ z, φ z * fderiv ℝ u z v := by
  have hcont_φ' : Continuous fun z ↦ fderiv ℝ φ z v :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hcont_u' : Continuous fun z ↦ fderiv ℝ u z v :=
    (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hsupp_φ' : HasCompactSupport fun z ↦ fderiv ℝ φ z v :=
    (hφ_cpt.fderiv ℝ).comp_left (g := fun L : ℂ →L[ℝ] ℂ ↦ L v) rfl
  have h1 : Integrable (fun z ↦ fderiv ℝ φ z v * u z) volume :=
    (hcont_φ'.mul hu.continuous).integrable_of_hasCompactSupport hsupp_φ'.mul_right
  have h2 : Integrable (fun z ↦ φ z * fderiv ℝ u z v) volume :=
    (hφ.continuous.mul hcont_u').integrable_of_hasCompactSupport hφ_cpt.mul_right
  have h3 : Integrable (fun z ↦ φ z * u z) volume :=
    (hφ.continuous.mul hu.continuous).integrable_of_hasCompactSupport hφ_cpt.mul_right
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 h2 h3
    (fun z _ ↦ hφ.differentiable one_ne_zero z) (fun z _ ↦ hu.differentiable one_ne_zero z)
  rw [hibp, neg_neg]

/-- Integration by parts for `∂_{\bar z}` against a smooth compactly supported test function `φ`. -/
theorem integral_planarWirtingerDerivBar_mul_eq_neg {φ u : ℂ → ℂ}
    (hφ_cpt : HasCompactSupport φ) (hφ : ContDiff ℝ 1 φ) (hu : ContDiff ℝ 1 u) :
    ∫ z, planarWirtingerDerivBar φ z * u z = -∫ z, φ z * planarWirtingerDerivBar u z := by
  have h1 := integral_fderiv_mul_eq_neg_integral_mul_fderiv hφ_cpt hφ hu 1
  have hI := integral_fderiv_mul_eq_neg_integral_mul_fderiv hφ_cpt hφ hu I
  have hcont_φ : ∀ v, Continuous fun z ↦ fderiv ℝ φ z v := fun v ↦
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hcont_u : ∀ v, Continuous fun z ↦ fderiv ℝ u z v := fun v ↦
    (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hsupp_φ : ∀ v, HasCompactSupport fun z ↦ fderiv ℝ φ z v := fun v ↦
    (hφ_cpt.fderiv ℝ).comp_left (g := fun L : ℂ →L[ℝ] ℂ ↦ L v) rfl
  have hi_φ1 : Integrable (fun z ↦ fderiv ℝ φ z 1 * u z) volume :=
    ((hcont_φ 1).mul hu.continuous).integrable_of_hasCompactSupport (hsupp_φ 1).mul_right
  have hi_φI : Integrable (fun z ↦ I * (fderiv ℝ φ z I * u z)) volume :=
    (((hcont_φ I).mul hu.continuous).integrable_of_hasCompactSupport
      (hsupp_φ I).mul_right).const_mul I
  have hi_u1 : Integrable (fun z ↦ φ z * fderiv ℝ u z 1) volume :=
    (hφ.continuous.mul (hcont_u 1)).integrable_of_hasCompactSupport hφ_cpt.mul_right
  have hi_uI : Integrable (fun z ↦ I * (φ z * fderiv ℝ u z I)) volume :=
    ((hφ.continuous.mul (hcont_u I)).integrable_of_hasCompactSupport hφ_cpt.mul_right).const_mul I
  have hLHS : (∫ z, planarWirtingerDerivBar φ z * u z) =
      (2 : ℂ)⁻¹ * ((∫ z, fderiv ℝ φ z 1 * u z) + I * (∫ z, fderiv ℝ φ z I * u z)) := by
    rw [← integral_const_mul I, ← integral_add hi_φ1 hi_φI, ← integral_const_mul (2 : ℂ)⁻¹]
    congr 1 with z
    rw [planarWirtingerDerivBar_eq_fderiv]
    ring
  have hRHS : (∫ z, φ z * planarWirtingerDerivBar u z) =
      (2 : ℂ)⁻¹ * ((∫ z, φ z * fderiv ℝ u z 1) + I * (∫ z, φ z * fderiv ℝ u z I)) := by
    rw [← integral_const_mul I, ← integral_add hi_u1 hi_uI, ← integral_const_mul (2 : ℂ)⁻¹]
    congr 1 with z
    rw [planarWirtingerDerivBar_eq_fderiv]
    ring
  rw [hLHS, hRHS, h1, hI]
  ring

/-- Integration by parts for `∂_z` against a smooth compactly supported test function `φ`. -/
theorem integral_planarWirtingerDeriv_mul_eq_neg {φ u : ℂ → ℂ}
    (hφ_cpt : HasCompactSupport φ) (hφ : ContDiff ℝ 1 φ) (hu : ContDiff ℝ 1 u) :
    ∫ z, planarWirtingerDeriv φ z * u z = -∫ z, φ z * planarWirtingerDeriv u z := by
  have h1 := integral_fderiv_mul_eq_neg_integral_mul_fderiv hφ_cpt hφ hu 1
  have hI := integral_fderiv_mul_eq_neg_integral_mul_fderiv hφ_cpt hφ hu I
  have hcont_φ : ∀ v, Continuous fun z ↦ fderiv ℝ φ z v := fun v ↦
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hcont_u : ∀ v, Continuous fun z ↦ fderiv ℝ u z v := fun v ↦
    (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hsupp_φ : ∀ v, HasCompactSupport fun z ↦ fderiv ℝ φ z v := fun v ↦
    (hφ_cpt.fderiv ℝ).comp_left (g := fun L : ℂ →L[ℝ] ℂ ↦ L v) rfl
  have hi_φ1 : Integrable (fun z ↦ fderiv ℝ φ z 1 * u z) volume :=
    ((hcont_φ 1).mul hu.continuous).integrable_of_hasCompactSupport (hsupp_φ 1).mul_right
  have hi_φI : Integrable (fun z ↦ I * (fderiv ℝ φ z I * u z)) volume :=
    (((hcont_φ I).mul hu.continuous).integrable_of_hasCompactSupport
      (hsupp_φ I).mul_right).const_mul I
  have hi_u1 : Integrable (fun z ↦ φ z * fderiv ℝ u z 1) volume :=
    (hφ.continuous.mul (hcont_u 1)).integrable_of_hasCompactSupport hφ_cpt.mul_right
  have hi_uI : Integrable (fun z ↦ I * (φ z * fderiv ℝ u z I)) volume :=
    ((hφ.continuous.mul (hcont_u I)).integrable_of_hasCompactSupport hφ_cpt.mul_right).const_mul I
  have hLHS : (∫ z, planarWirtingerDeriv φ z * u z) =
      (2 : ℂ)⁻¹ * ((∫ z, fderiv ℝ φ z 1 * u z) - I * (∫ z, fderiv ℝ φ z I * u z)) := by
    rw [← integral_const_mul I, ← integral_sub hi_φ1 hi_φI, ← integral_const_mul (2 : ℂ)⁻¹]
    congr 1 with z
    rw [planarWirtingerDeriv_eq_fderiv]
    ring
  have hRHS : (∫ z, φ z * planarWirtingerDeriv u z) =
      (2 : ℂ)⁻¹ * ((∫ z, φ z * fderiv ℝ u z 1) - I * (∫ z, φ z * fderiv ℝ u z I)) := by
    rw [← integral_const_mul I, ← integral_sub hi_u1 hi_uI, ← integral_const_mul (2 : ℂ)⁻¹]
    congr 1 with z
    rw [planarWirtingerDeriv_eq_fderiv]
    ring
  rw [hLHS, hRHS, h1, hI]
  ring

/-- Symmetry of mixed Wirtinger derivatives `∂_{\bar z}(∂_z u) = ∂_z(∂_{\bar z} u)` for `C²`
maps. -/
theorem planarWirtingerDerivBar_planarWirtingerDeriv_eq {u : ℂ → ℂ} (hu : ContDiff ℝ 2 u) (z : ℂ) :
    planarWirtingerDerivBar (planarWirtingerDeriv u) z =
      planarWirtingerDeriv (planarWirtingerDerivBar u) z := by
  have h1 : ContDiff ℝ 1 (fun w ↦ fderiv ℝ u w 1) :=
    (hu.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hI : ContDiff ℝ 1 (fun w ↦ fderiv ℝ u w I) :=
    (hu.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hd1 := h1.differentiable one_ne_zero z
  have hdI := hI.differentiable one_ne_zero z
  have hfderiv_apply : ∀ v w : ℂ,
      fderiv ℝ (fun x ↦ fderiv ℝ u x v) z w = fderiv ℝ (fderiv ℝ u) z w v := by
    intro v w
    have hD := ((hu.fderiv_right (by norm_num)).differentiable one_ne_zero z).hasFDerivAt
    exact (hD.clm_apply (hasFDerivAt_const v z)).fderiv ▸ by simp
  have hsymm : fderiv ℝ (fderiv ℝ u) z I 1 = fderiv ℝ (fderiv ℝ u) z 1 I :=
    (hu.contDiffAt (x := z)).isSymmSndFDerivAt (by simp) I 1
  have hdu : planarWirtingerDeriv u =
      fun w ↦ (2 : ℂ)⁻¹ * (fderiv ℝ u w 1 - I * fderiv ℝ u w I) :=
    funext (planarWirtingerDeriv_eq_fderiv u)
  have hdub : planarWirtingerDerivBar u =
      fun w ↦ (2 : ℂ)⁻¹ * (fderiv ℝ u w 1 + I * fderiv ℝ u w I) :=
    funext (planarWirtingerDerivBar_eq_fderiv u)
  have hcomp1 : ∀ w : ℂ, fderiv ℝ (planarWirtingerDeriv u) z w =
      (2 : ℂ)⁻¹ * (fderiv ℝ (fderiv ℝ u) z w 1 - I * fderiv ℝ (fderiv ℝ u) z w I) := fun w ↦ by
    rw [hdu]
    have hmul : HasFDerivAt (fun x ↦ (2 : ℂ)⁻¹ * (fderiv ℝ u x 1 - I * fderiv ℝ u x I))
        ((2 : ℂ)⁻¹ • (fderiv ℝ (fun x ↦ fderiv ℝ u x 1) z -
          I • fderiv ℝ (fun x ↦ fderiv ℝ u x I) z)) z :=
      (hd1.hasFDerivAt.sub (hdI.hasFDerivAt.const_mul I)).const_mul (2 : ℂ)⁻¹
    rw [hmul.fderiv]
    simp [hfderiv_apply]
  have hcomp2 : ∀ w : ℂ, fderiv ℝ (planarWirtingerDerivBar u) z w =
      (2 : ℂ)⁻¹ * (fderiv ℝ (fderiv ℝ u) z w 1 + I * fderiv ℝ (fderiv ℝ u) z w I) := fun w ↦ by
    rw [hdub]
    have hmul : HasFDerivAt (fun x ↦ (2 : ℂ)⁻¹ * (fderiv ℝ u x 1 + I * fderiv ℝ u x I))
        ((2 : ℂ)⁻¹ • (fderiv ℝ (fun x ↦ fderiv ℝ u x 1) z +
          I • fderiv ℝ (fun x ↦ fderiv ℝ u x I) z)) z :=
      (hd1.hasFDerivAt.add (hdI.hasFDerivAt.const_mul I)).const_mul (2 : ℂ)⁻¹
    rw [hmul.fderiv]
    simp [hfderiv_apply]; ring
  rw [planarWirtingerDerivBar_eq_fderiv, planarWirtingerDeriv_eq_fderiv, hcomp1, hcomp1,
    hcomp2, hcomp2, hsymm]
  ring

/-- **Bilinear adjoint identity for the Beurling operator on `L^p`** (`1 < p < ⊤`): for every smooth
compactly supported test function `φ : ℂ → ℂ` and every `g ∈ L^p(ℂ)`,
`∫ (∂_{\bar z} φ) * (B_p g) = ∫ (∂_z φ) * g`. -/
theorem integral_planarWirtingerDerivBar_mul_beurlingLp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) {φ : ℂ → ℂ} (hφ_cpt : HasCompactSupport φ) (hφ : ContDiff ℝ ∞ φ)
    (g : Lp ℂ p volume) :
    ∫ z, planarWirtingerDerivBar φ z * (TauCeti.beurlingLp (F := ℂ) p hp hp_top g : ℂ → ℂ) z =
      ∫ z, planarWirtingerDeriv φ z * (g : ℂ → ℂ) z := by
  have hsmooth : ∀ (f : ℂ → ℂ) (hf_cpt : HasCompactSupport f) (hf_sm : ContDiff ℝ ∞ f),
      ∫ z, planarWirtingerDerivBar φ z *
          (TauCeti.beurlingLp (F := ℂ) p hp hp_top
            ((hf_sm.continuous.memLp_of_hasCompactSupport hf_cpt).toLp f) : ℂ → ℂ) z =
        ∫ z, planarWirtingerDeriv φ z * f z := by
    intro f hf_cpt hf_sm
    have hf_mem : MemLp f p volume := hf_sm.continuous.memLp_of_hasCompactSupport hf_cpt
    set u := TauCeti.cauchyTransform f
    have hu_sm : ContDiff ℝ ∞ u := hf_cpt.contDiff_cauchyTransform hf_sm
    have hu_du : (fun z ↦ planarWirtingerDeriv u z) =ᵐ[volume]
        (TauCeti.beurlingLp (F := ℂ) p hp hp_top (hf_mem.toLp f) : ℂ → ℂ) :=
      hf_cpt.wirtingerDeriv_cauchyTransform_ae_eq_beurlingLp hf_sm hp hp_top
    have hu_dub : planarWirtingerDerivBar u = f :=
      funext (hf_cpt.conjWirtingerDeriv_cauchyTransform (hf_sm.of_le (by simp)))
    have hdu_sm : ContDiff ℝ 1 (planarWirtingerDeriv u) := by
      have : planarWirtingerDeriv u =
          fun z ↦ (2 : ℂ)⁻¹ * (fderiv ℝ u z 1 - I * fderiv ℝ u z I) :=
        funext (planarWirtingerDeriv_eq_fderiv u)
      rw [this]
      have hfd : ContDiff ℝ 1 (fderiv ℝ u) := hu_sm.fderiv_right (m := 1) (by simp)
      exact contDiff_const.mul
        ((hfd.clm_apply contDiff_const).sub (contDiff_const.mul (hfd.clm_apply contDiff_const)))
    have hdub_sm : ContDiff ℝ 1 (planarWirtingerDerivBar u) := hu_dub ▸ hf_sm.of_le (by simp)
    calc ∫ z, planarWirtingerDerivBar φ z *
            (TauCeti.beurlingLp (F := ℂ) p hp hp_top (hf_mem.toLp f) : ℂ → ℂ) z
        = ∫ z, planarWirtingerDerivBar φ z * planarWirtingerDeriv u z := by
          refine integral_congr_ae ?_
          filter_upwards [hu_du] with z hz using by rw [hz]
      _ = -∫ z, φ z * planarWirtingerDerivBar (planarWirtingerDeriv u) z :=
          integral_planarWirtingerDerivBar_mul_eq_neg hφ_cpt (hφ.of_le (by simp)) hdu_sm
      _ = -∫ z, φ z * planarWirtingerDeriv (planarWirtingerDerivBar u) z := by
          congr 1; refine integral_congr_ae (.of_forall fun z ↦ ?_)
          dsimp only
          rw [planarWirtingerDerivBar_planarWirtingerDeriv_eq (hu_sm.of_le (by simp)) z]
      _ = ∫ z, planarWirtingerDeriv φ z * planarWirtingerDerivBar u z :=
          (integral_planarWirtingerDeriv_mul_eq_neg hφ_cpt (hφ.of_le (by simp)) hdub_sm).symm
      _ = ∫ z, planarWirtingerDeriv φ z * f z := by rw [hu_dub]
  let q := ENNReal.conjExponent p
  have hpq : p.HolderConjugate q := ENNReal.HolderConjugate.conjExponent hp.le
  have hqp : q.HolderConjugate p := hpq.symm
  have hφ_dbar_cont : Continuous (planarWirtingerDerivBar φ) := by
    have : planarWirtingerDerivBar φ =
        fun z ↦ (2 : ℂ)⁻¹ * (fderiv ℝ φ z 1 + I * fderiv ℝ φ z I) :=
      funext (planarWirtingerDerivBar_eq_fderiv φ)
    rw [this]
    have hd := hφ.continuous_fderiv (by simp)
    fun_prop
  have hφ_dz_cont : Continuous (planarWirtingerDeriv φ) := by
    have : planarWirtingerDeriv φ =
        fun z ↦ (2 : ℂ)⁻¹ * (fderiv ℝ φ z 1 - I * fderiv ℝ φ z I) :=
      funext (planarWirtingerDeriv_eq_fderiv φ)
    rw [this]
    have hd := hφ.continuous_fderiv (by simp)
    fun_prop
  have hφ_dbar_cpt : HasCompactSupport (planarWirtingerDerivBar φ) := by
    have : planarWirtingerDerivBar φ =
        fun z ↦ (2 : ℂ)⁻¹ * (fderiv ℝ φ z 1 + I * fderiv ℝ φ z I) :=
      funext (planarWirtingerDerivBar_eq_fderiv φ)
    rw [this]
    exact (((hφ_cpt.fderiv ℝ).comp_left (g := fun L : ℂ →L[ℝ] ℂ ↦ L 1) rfl).add
      (((hφ_cpt.fderiv ℝ).comp_left (g := fun L : ℂ →L[ℝ] ℂ ↦ L I) rfl).mul_left)).mul_left
  have hφ_dz_cpt : HasCompactSupport (planarWirtingerDeriv φ) := by
    have : planarWirtingerDeriv φ =
        fun z ↦ (2 : ℂ)⁻¹ * (fderiv ℝ φ z 1 - I * fderiv ℝ φ z I) :=
      funext (planarWirtingerDeriv_eq_fderiv φ)
    rw [this]
    exact (((hφ_cpt.fderiv ℝ).comp_left (g := fun L : ℂ →L[ℝ] ℂ ↦ L 1) rfl).sub
      (((hφ_cpt.fderiv ℝ).comp_left (g := fun L : ℂ →L[ℝ] ℂ ↦ L I) rfl).mul_left)).mul_left
  have hmem_dbar : MemLp (planarWirtingerDerivBar φ) q volume :=
    hφ_dbar_cont.memLp_of_hasCompactSupport hφ_dbar_cpt
  have hmem_dz : MemLp (planarWirtingerDeriv φ) q volume :=
    hφ_dz_cont.memLp_of_hasCompactSupport hφ_dz_cpt
  have hex_seq : ∃ (gn : ℕ → ℂ → ℂ) (hgn_cpt : ∀ n, HasCompactSupport (gn n))
      (hgn_sm : ∀ n, ContDiff ℝ ∞ (gn n)),
      Tendsto (fun n ↦ ((hgn_sm n).continuous.memLp_of_hasCompactSupport (hgn_cpt n)).toLp (gn n))
        atTop (𝓝 g) := by
    have hcut : ∀ n : ℕ, ∃ f : ℂ → ℂ, HasCompactSupport f ∧ ContDiff ℝ ∞ f ∧
        eLpNorm (f - (g : ℂ → ℂ)) p volume < ENNReal.ofReal ((n + 1 : ℝ)⁻¹) := by
      intro n
      have htrunc : Tendsto (fun m : ℕ ↦
          eLpNorm ((closedBall (0 : ℂ) (m : ℝ)).indicator (g : ℂ → ℂ) - (g : ℂ → ℂ)) p volume)
          atTop (𝓝 0) := by
        refine tendsto_eLpNorm_zero_of_dominated_convergence hp.le hp_top (fun z ↦ ‖(g : ℂ → ℂ) z‖)
          (Lp.memLp g).norm (fun m ↦ ((Lp.aestronglyMeasurable g).indicator
            (isClosed_closedBall (x := (0 : ℂ)) (ε := (m : ℝ))).measurableSet).sub
              (Lp.aestronglyMeasurable g))
          (fun m ↦ .of_forall fun z ↦ ?_) (.of_forall fun z ↦ ?_)
        · by_cases hz : z ∈ closedBall (0 : ℂ) (m : ℝ) <;> simp [hz]
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_ge_atTop ⌈‖z‖⌉₊] with m hm
          have hz : z ∈ closedBall (0 : ℂ) (m : ℝ) := by
            rw [mem_closedBall_zero_iff]
            exact (Nat.le_ceil ‖z‖).trans (Nat.cast_le.2 hm)
          simp [hz]
      have hε2 : (0 : ℝ≥0∞) < ENNReal.ofReal ((n + 1 : ℝ)⁻¹ / 2) :=
        ENNReal.ofReal_pos.2 (by positivity)
      obtain ⟨m, hm⟩ := (htrunc.eventually (gt_mem_nhds hε2)).exists
      let gm := (closedBall (0 : ℂ) (m : ℝ)).indicator (g : ℂ → ℂ)
      have hm_meas : NullMeasurableSet (closedBall (0 : ℂ) (m : ℝ)) volume :=
        (isClosed_closedBall (x := (0 : ℂ)) (ε := (m : ℝ))).measurableSet.nullMeasurableSet
      have hgm_mem : MemLp gm p volume :=
        (memLp_indicator_iff_restrict hm_meas).2 ((Lp.memLp g).restrict _)
      have hgm_supp : support gm ⊆ closedBall 0 (m : ℝ) :=
        fun _ hz ↦ by by_contra hnot; exact hz (indicator_of_notMem hnot _)
      obtain ⟨fn, hfn_sm, hfn_cpt, _, hfn_lim⟩ :=
        exists_contDiff_hasCompactSupport_tendsto_eLpNorm hp_top (Nat.cast_nonneg m) hgm_mem
          hgm_supp
      obtain ⟨k, hk⟩ := (hfn_lim.eventually (gt_mem_nhds hε2)).exists
      refine ⟨fn k, hfn_cpt k, hfn_sm k, ?_⟩
      calc eLpNorm (fn k - (g : ℂ → ℂ)) p volume
          = eLpNorm ((fn k - gm) + (gm - (g : ℂ → ℂ))) p volume := by
            congr 1; funext z; simp
        _ ≤ eLpNorm (fn k - gm) p volume + eLpNorm (gm - (g : ℂ → ℂ)) p volume :=
            eLpNorm_add_le Fact.out
        _ < ENNReal.ofReal ((n + 1 : ℝ)⁻¹ / 2) + ENNReal.ofReal ((n + 1 : ℝ)⁻¹ / 2) :=
            ENNReal.add_lt_add hk hm
        _ = ENNReal.ofReal ((n + 1 : ℝ)⁻¹) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
    choose gn hgn_cpt hgn_sm hgn_est using hcut
    refine ⟨gn, hgn_cpt, hgn_sm, ?_⟩
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    have h0 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((n + 1 : ℝ)⁻¹)) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
      (Eventually.of_forall fun _ ↦ zero_le) (Eventually.of_forall fun n ↦ ?_)
    have hmem : MemLp (gn n) p volume :=
      (hgn_sm n).continuous.memLp_of_hasCompactSupport (hgn_cpt n)
    have hcongr : eLpNorm (⇑(hmem.toLp (gn n)) - ⇑g) p volume = eLpNorm (gn n - ⇑g) p volume := by
      refine eLpNorm_congr_ae ?_
      filter_upwards [hmem.coeFn_toLp] with z hz using by simp [hz]
    rw [hcongr]
    exact (hgn_est n).le
  obtain ⟨gn, hgn_cpt, hgn_sm, hgn_lim⟩ := hex_seq
  have hpair_cont : ∀ (a : ℂ → ℂ), MemLp a q volume →
      ∀ (un : ℕ → Lp ℂ p volume) (u : Lp ℂ p volume), Tendsto un atTop (𝓝 u) →
        Tendsto (fun n ↦ ∫ z, a z * (un n : ℂ → ℂ) z) atTop
          (𝓝 (∫ z, a z * (u : ℂ → ℂ) z)) := by
    intro a ha un u hun
    have hsub : ∀ n, ‖(∫ z, a z * (un n : ℂ → ℂ) z) - ∫ z, a z * (u : ℂ → ℂ) z‖ ≤
        (eLpNorm a q volume).toReal * ‖un n - u‖ := fun n ↦ by
      have hi1 : Integrable (fun z ↦ a z * (un n : ℂ → ℂ) z) volume :=
        memLp_one_iff_integrable.1 (ha.fun_mul (Lp.memLp (un n)))
      have hi2 : Integrable (fun z ↦ a z * (u : ℂ → ℂ) z) volume :=
        memLp_one_iff_integrable.1 (ha.fun_mul (Lp.memLp u))
      rw [← integral_sub hi1 hi2]
      have hsub_ae : (fun z ↦ a z * (un n : ℂ → ℂ) z - a z * (u : ℂ → ℂ) z) =ᵐ[volume]
          (fun z ↦ a z * ((un n - u : Lp ℂ p volume) : ℂ → ℂ) z) := by
        filter_upwards [Lp.coeFn_sub (un n) u] with z hz
        rw [hz, Pi.sub_apply, mul_sub]
      rw [integral_congr_ae hsub_ae]
      simpa only [Lp.norm_def] using
        norm_integral_mul_le_eLpNorm_mul_eLpNorm ha (Lp.memLp (un n - u))
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h0 : Tendsto (fun n ↦ (eLpNorm a q volume).toReal * ‖un n - u‖) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (tendsto_iff_norm_sub_tendsto_zero.1 hun)
    filter_upwards [h0.eventually (gt_mem_nhds hε)] with n hn
    rw [dist_eq_norm]
    exact (hsub n).trans_lt hn
  have hB_lim := ((TauCeti.beurlingLp (F := ℂ) p hp hp_top).continuous.tendsto g).comp hgn_lim
  have hL := hpair_cont _ hmem_dbar _ _ hB_lim
  have hR := hpair_cont _ hmem_dz _ _ hgn_lim
  have hR' : Tendsto (fun n ↦ ∫ z, planarWirtingerDeriv φ z * gn n z) atTop
      (𝓝 (∫ z, planarWirtingerDeriv φ z * (g : ℂ → ℂ) z)) := by
    refine hR.congr fun n ↦ integral_congr_ae ?_
    filter_upwards [((hgn_sm n).continuous.memLp_of_hasCompactSupport (hgn_cpt n)).coeFn_toLp]
      with z hz using by rw [hz]
  have hLR : ∀ n, ∫ z, planarWirtingerDerivBar φ z *
      (TauCeti.beurlingLp (F := ℂ) p hp hp_top
        (((hgn_sm n).continuous.memLp_of_hasCompactSupport (hgn_cpt n)).toLp (gn n)) : ℂ → ℂ) z =
      ∫ z, planarWirtingerDeriv φ z * gn n z := fun n ↦ hsmooth (gn n) (hgn_cpt n) (hgn_sm n)
  exact tendsto_nhds_unique (hL.congr hLR) hR'

/-! ### Section 2: Cauchy transform on compactly supported `L^p` (`2 < p < ∞`) -/

/-- For `p > 2`, the Cauchy transform of compactly supported `L^p` data satisfies a global
`(1 - 2 / p)`-Hölder bound with a constant depending only on `p`. -/
theorem exists_holder_bound_cauchyTransform {p : ℝ≥0} (hp2 : (2 : ℝ≥0) < p) :
    ∃ H > 0, ∀ (h : ℂ → ℂ) (R : ℝ), 0 ≤ R → MemLp h (p : ℝ≥0∞) volume →
      support h ⊆ closedBall 0 R →
      ∀ z₁ z₂ : ℂ,
        ‖TauCeti.cauchyTransform h z₁ - TauCeti.cauchyTransform h z₂‖ ≤
          H * (eLpNorm h (p : ℝ≥0∞) volume).toReal * ‖z₁ - z₂‖ ^ (1 - 2 / (p : ℝ)) := by
  have hp1_gt : (1 : ℝ≥0∞) < (p : ℝ≥0∞) := one_lt_coe_of_two_lt hp2
  have : Fact (1 ≤ (p : ℝ≥0∞)) := fact_one_le_of_two_lt hp2
  obtain ⟨Cf, hCf⟩ := TauCeti.exists_eLpNorm_fderiv_cauchyTransform_le (F := ℂ) hp1_gt
    ENNReal.coe_ne_top
  let vol1 := (volume : Measure ℂ).real (ball (0 : ℂ) 1)
  let M_morrey : ℝ :=
    2 ^ (2 + 1) / (2 * vol1) * (2 * vol1 * ((p : ℝ) - 1) / ((p : ℝ) - 2)) ^ (1 - 1 / (p : ℝ)) *
      2 ^ (1 - 2 / (p : ℝ))
  have hvol1_pos : 0 < vol1 :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : ℂ) one_pos).ne' measure_ball_lt_top.ne
  have hp2_real : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
  have hM_pos : 0 < M_morrey := by
    have hK : 0 < 2 * vol1 * ((p : ℝ) - 1) / ((p : ℝ) - 2) :=
      div_pos (mul_pos (by positivity) (by linarith)) (by linarith)
    positivity
  let H : ℝ := max (M_morrey * (Cf : ℝ)) 1
  have hH_pos : 0 < H := lt_max_of_lt_right one_pos
  refine ⟨H, hH_pos, fun h R hR hh hsupp z₁ z₂ ↦ ?_⟩
  let q := ENNReal.conjExponent (p : ℝ≥0∞)
  have : (p : ℝ≥0∞).HolderConjugate q := ENNReal.HolderConjugate.conjExponent hp1_gt.le
  have hq2 : q < 2 := conjExponent_lt_two_of_two_lt hp2
  obtain ⟨hn, hhn_sm, hhn_cpt, hhn_supp, hhn_lim⟩ :=
    exists_contDiff_hasCompactSupport_tendsto_eLpNorm ENNReal.coe_ne_top hR hh hsupp
  have hpt : ∀ w : ℂ, Tendsto (fun n ↦ TauCeti.cauchyTransform (hn n) w) atTop
      (𝓝 (TauCeti.cauchyTransform h w)) := by
    intro w
    let Rw := max ‖w‖ 0
    have hw_mem : w ∈ closedBall (0 : ℂ) Rw := by simp [Rw]
    have hsub_supp : ∀ n, support (hn n - h) ⊆ closedBall 0 (R + 1) := by
      intro n z hz
      by_contra hnot
      apply hz
      simp only [Pi.sub_apply, sub_eq_zero]
      have h1 : hn n z = 0 := notMem_support.1 fun hf ↦ hnot (hhn_supp n hf)
      have h2 : h z = 0 := notMem_support.1 fun hf ↦
        hnot (closedBall_subset_closedBall (by linarith) (hsupp hf))
      rw [h1, h2]
    have hdiff : ∀ n, ‖TauCeti.cauchyTransform (hn n) w - TauCeti.cauchyTransform h w‖ ≤
        Real.pi⁻¹ * (eLpNorm (TauCeti.truncatedCauchyKernel (R + 1 + Rw)) q volume).toReal *
          (eLpNorm (hn n - h) (p : ℝ≥0∞) volume).toReal := fun n ↦ by
      have hhn_mem : MemLp (hn n) (p : ℝ≥0∞) volume :=
        (hhn_sm n).continuous.memLp_of_hasCompactSupport (hhn_cpt n)
      have hi1 := TauCeti.integrable_sub_inv_smul_of_memLp hq2 hhn_mem (hhn_supp n) w
      have hi2 := TauCeti.integrable_sub_inv_smul_of_memLp hq2 hh hsupp w
      have heq : TauCeti.cauchyTransform (hn n) w - TauCeti.cauchyTransform h w =
          TauCeti.cauchyTransform (hn n - h) w := by
        rw [TauCeti.cauchyTransform_apply, TauCeti.cauchyTransform_apply,
          TauCeti.cauchyTransform_apply, ← smul_sub, ← integral_sub hi1 hi2]
        congr 1; congr 1 with z; simp only [smul_eq_mul, Pi.sub_apply]; ring
      rw [heq]
      exact TauCeti.norm_cauchyTransform_le hq2 (hhn_mem.sub hh) (hsub_supp n) hw_mem
    have hlim_real : Tendsto (fun n ↦ (eLpNorm (hn n - h) (p : ℝ≥0∞) volume).toReal)
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.toReal_zero] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hhn_lim
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hdiff
      (by simpa using tendsto_const_nhds.mul hlim_real)
  have hstep : ∀ n, ‖TauCeti.cauchyTransform (hn n) z₁ - TauCeti.cauchyTransform (hn n) z₂‖ ≤
      H * (eLpNorm (hn n) (p : ℝ≥0∞) volume).toReal * ‖z₁ - z₂‖ ^ (1 - 2 / (p : ℝ)) := by
    intro n
    have hu_c1 : ContDiff ℝ 1 (TauCeti.cauchyTransform (hn n)) :=
      ((hhn_cpt n).contDiff_cauchyTransform (hhn_sm n)).of_le (by simp)
    have hp_dim : (Module.finrank ℝ ℂ : ℝ≥0) < p := by
      simpa [Complex.finrank_real_complex] using hp2
    have hmorrey := TauCeti.enorm_sub_le_of_contDiff_of_finrank_lt (μ := volume) hu_c1 z₁ z₂ hp_dim
    simp only [Complex.finrank_real_complex, Nat.cast_ofNat] at hmorrey
    have hhn_mem : MemLp (hn n) (p : ℝ≥0∞) volume :=
      (hhn_sm n).continuous.memLp_of_hasCompactSupport (hhn_cpt n)
    have hcz := hCf (hn n) (hhn_cpt n) (hhn_sm n)
    have hcomb : ‖TauCeti.cauchyTransform (hn n) z₁ - TauCeti.cauchyTransform (hn n) z₂‖ₑ ≤
        ENNReal.ofReal (M_morrey * ‖z₁ - z₂‖ ^ (1 - 2 / (p : ℝ))) *
          ((Cf : ℝ≥0∞) * eLpNorm (hn n) (p : ℝ≥0∞) volume) := by
      refine hmorrey.trans ?_
      have hscale :
          2 ^ (2 + 1) / (2 * vol1) * (2 * vol1 * ((p : ℝ) - 1) / ((p : ℝ) - 2)) ^ (1 - 1 / (p : ℝ))
            * (2 * ‖z₁ - z₂‖) ^ (1 - 2 / (p : ℝ)) =
            M_morrey * ‖z₁ - z₂‖ ^ (1 - 2 / (p : ℝ)) := by
        dsimp only [M_morrey]
        rw [Real.mul_rpow zero_le_two (norm_nonneg _)]
        ring
      rw [show (volume : Measure ℂ).real (ball 0 1) = vol1 from rfl, hscale]
      gcongr
    have hfin : ENNReal.ofReal (M_morrey * ‖z₁ - z₂‖ ^ (1 - 2 / (p : ℝ))) *
        ((Cf : ℝ≥0∞) * eLpNorm (hn n) (p : ℝ≥0∞) volume) ≠ ⊤ := by
      have := hhn_mem.eLpNorm_lt_top.ne
      finiteness
    have hreal := ENNReal.toReal_mono hfin hcomb
    rw [toReal_eNorm, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (mul_nonneg hM_pos.le (Real.rpow_nonneg (norm_nonneg _) _)),
      ENNReal.coe_toReal] at hreal
    calc ‖TauCeti.cauchyTransform (hn n) z₁ - TauCeti.cauchyTransform (hn n) z₂‖
        ≤ M_morrey * ‖z₁ - z₂‖ ^ (1 - 2 / (p : ℝ)) *
            ((Cf : ℝ) * (eLpNorm (hn n) (p : ℝ≥0∞) volume).toReal) := hreal
      _ = (M_morrey * (Cf : ℝ)) * (eLpNorm (hn n) (p : ℝ≥0∞) volume).toReal *
            ‖z₁ - z₂‖ ^ (1 - 2 / (p : ℝ)) := by ring
      _ ≤ H * (eLpNorm (hn n) (p : ℝ≥0∞) volume).toReal *
            ‖z₁ - z₂‖ ^ (1 - 2 / (p : ℝ)) := by
          gcongr
          exact le_max_left _ _
  have hnorm_lim : Tendsto (fun n ↦ (eLpNorm (hn n) (p : ℝ≥0∞) volume).toReal) atTop
      (𝓝 (eLpNorm h (p : ℝ≥0∞) volume).toReal) := by
    have hLp : Tendsto (fun n ↦
        ((hhn_sm n).continuous.memLp_of_hasCompactSupport (hhn_cpt n)).toLp (hn n))
        atTop (𝓝 (hh.toLp h)) := by
      rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
      refine hhn_lim.congr fun n ↦ eLpNorm_congr_ae ?_
      filter_upwards [((hhn_sm n).continuous.memLp_of_hasCompactSupport (hhn_cpt n)).coeFn_toLp,
        hh.coeFn_toLp] with z h₁ h₂
      rw [Pi.sub_apply, Pi.sub_apply, h₁, h₂]
    simpa only [Lp.norm_toLp] using hLp.norm
  exact le_of_tendsto_of_tendsto' (((hpt z₁).sub (hpt z₂)).norm)
    ((tendsto_const_nhds.mul hnorm_lim).mul tendsto_const_nhds) hstep

/-- Global supremum bound for `TauCeti.cauchyTransform h` for `h ∈ L^p` (`p > 2`) supported in
`closedBall 0 R`. -/
theorem exists_sup_bound_cauchyTransform {p : ℝ≥0} (hp2 : (2 : ℝ≥0) < p) {R : ℝ} (_hR : 0 ≤ R) :
    ∃ M > 0, ∀ h : ℂ → ℂ, MemLp h (p : ℝ≥0∞) volume → support h ⊆ closedBall 0 R →
      ∀ z : ℂ, ‖TauCeti.cauchyTransform h z‖ ≤ M * (eLpNorm h (p : ℝ≥0∞) volume).toReal := by
  have hp1_gt : (1 : ℝ≥0∞) < (p : ℝ≥0∞) := one_lt_coe_of_two_lt hp2
  let q := ENNReal.conjExponent (p : ℝ≥0∞)
  have : (p : ℝ≥0∞).HolderConjugate q := ENNReal.HolderConjugate.conjExponent hp1_gt.le
  have hq2 : q < 2 := conjExponent_lt_two_of_two_lt hp2
  let R₁ := max R 1
  have hR₁ : 0 < R₁ := lt_max_of_lt_right one_pos
  have hvol_fin : volume (closedBall (0 : ℂ) R₁) ≠ ⊤ := measure_closedBall_lt_top.ne
  let C_in := Real.pi⁻¹ * (eLpNorm (TauCeti.truncatedCauchyKernel (R₁ + 2 * R₁)) q volume).toReal
  let C_out := 2 * Real.pi⁻¹ * (2 * R₁)⁻¹ *
    ((volume (closedBall (0 : ℂ) R₁)) ^ (1 - ((p : ℝ≥0∞))⁻¹.toReal)).toReal
  let M := max (max C_in C_out) 1
  refine ⟨M, lt_max_of_lt_right one_pos, fun h hh hsupp z ↦ ?_⟩
  have hsupp₁ : support h ⊆ closedBall 0 R₁ :=
    hsupp.trans (closedBall_subset_closedBall (le_max_left R 1))
  by_cases hz : ‖z‖ ≤ 2 * R₁
  · have hmem : z ∈ closedBall (0 : ℂ) (2 * R₁) := mem_closedBall_zero_iff.2 hz
    have hb := TauCeti.norm_cauchyTransform_le hq2 hh hsupp₁ hmem
    calc ‖TauCeti.cauchyTransform h z‖
        ≤ C_in * (eLpNorm h (p : ℝ≥0∞) volume).toReal := hb
      _ ≤ M * (eLpNorm h (p : ℝ≥0∞) volume).toReal :=
          mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _))
            ENNReal.toReal_nonneg
  · push Not at hz
    have hhi : Integrable h volume := integrable_of_memLp_of_support_subset hp1_gt.le hh hsupp₁
    have hdec := TauCeti.norm_mul_norm_cauchyTransform_le hsupp₁ hhi hz.le
    have hL1 : ∫ w, ‖h w‖ ≤
        ((volume (closedBall (0 : ℂ) R₁)) ^ (1 - ((p : ℝ≥0∞))⁻¹.toReal)).toReal *
          (eLpNorm h (p : ℝ≥0∞) volume).toReal := by
      have h1 : eLpNorm h 1 volume ≤
          volume (closedBall (0 : ℂ) R₁) ^ ((1 : ℝ≥0∞)⁻¹.toReal - ((p : ℝ≥0∞))⁻¹.toReal) *
            eLpNorm h (p : ℝ≥0∞) volume := by
        have h_eq : (closedBall (0 : ℂ) R₁).indicator h = h := indicator_eq_self.2 hsupp₁
        have hm : NullMeasurableSet (closedBall (0 : ℂ) R₁) volume :=
          (isClosed_closedBall (x := (0 : ℂ)) (ε := R₁)).measurableSet.nullMeasurableSet
        rw [← h_eq, eLpNorm_indicator_eq_eLpNorm_restrict hm,
          eLpNorm_indicator_eq_eLpNorm_restrict hm]
        have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
          (μ := volume.restrict (closedBall (0 : ℂ) R₁)) hp1_gt.le
          hh.aestronglyMeasurable.restrict
        rw [Measure.restrict_apply_univ, mul_comm] at hle
        simpa only [one_div, ENNReal.toReal_inv] using hle
      have hfin : volume (closedBall (0 : ℂ) R₁) ^
          ((1 : ℝ≥0∞)⁻¹.toReal - ((p : ℝ≥0∞))⁻¹.toReal) * eLpNorm h (p : ℝ≥0∞) volume ≠ ⊤ := by
        have hnonneg : 0 ≤ (1 : ℝ≥0∞)⁻¹.toReal - ((p : ℝ≥0∞))⁻¹.toReal := by
          have : ((p : ℝ≥0∞))⁻¹.toReal ≤ (1 : ℝ≥0∞)⁻¹.toReal :=
            ENNReal.toReal_mono (by simp) (ENNReal.inv_le_inv.2 hp1_gt.le)
          linarith
        have h1ne := ENNReal.rpow_ne_top_of_nonneg hnonneg hvol_fin
        have h2ne := hh.eLpNorm_lt_top.ne
        finiteness
      have hreal := ENNReal.toReal_mono hfin h1
      rw [ENNReal.toReal_mul, inv_one, ENNReal.toReal_one] at hreal
      have hl1eq : (eLpNorm h 1 volume).toReal = ∫ w, ‖h w‖ := by
        rw [eLpNorm_one_eq_lintegral_eNorm hhi.aestronglyMeasurable,
          ← ofReal_integral_norm_eq_lintegral_eNorm hhi,
          ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
      rwa [hl1eq] at hreal
    have hzpos : 0 < ‖z‖ := by linarith
    have hnorm : ‖TauCeti.cauchyTransform h z‖ ≤ 2 * Real.pi⁻¹ * ‖z‖⁻¹ * ∫ w, ‖h w‖ := by
      have := (le_div_iff₀' hzpos).2 hdec
      convert this using 1
      ring
    calc ‖TauCeti.cauchyTransform h z‖
        ≤ 2 * Real.pi⁻¹ * ‖z‖⁻¹ * ∫ w, ‖h w‖ := hnorm
      _ ≤ 2 * Real.pi⁻¹ * (2 * R₁)⁻¹ * ∫ w, ‖h w‖ := by
          have hinv : ‖z‖⁻¹ ≤ (2 * R₁)⁻¹ := inv_anti₀ (by positivity) hz.le
          have hi_nn : 0 ≤ ∫ w, ‖h w‖ := integral_nonneg fun _ ↦ norm_nonneg _
          gcongr
      _ ≤ C_out * (eLpNorm h (p : ℝ≥0∞) volume).toReal := by
          dsimp only [C_out]
          have hfac : 0 ≤ 2 * Real.pi⁻¹ * (2 * R₁)⁻¹ := by positivity
          exact (mul_le_mul_of_nonneg_left hL1 hfac).trans_eq (by ring)
      _ ≤ M * (eLpNorm h (p : ℝ≥0∞) volume).toReal :=
          mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _))
            ENNReal.toReal_nonneg

/-- Continuity of `TauCeti.cauchyTransform h` for compactly supported `h ∈ L^p` (`p > 2`). -/
theorem continuous_cauchyTransform_of_memLp {p : ℝ≥0} (hp2 : (2 : ℝ≥0) < p) {h : ℂ → ℂ} {R : ℝ}
    (_hR : 0 ≤ R) (hh : MemLp h (p : ℝ≥0∞) volume) (hsupp : support h ⊆ closedBall 0 R) :
    Continuous (TauCeti.cauchyTransform h) := by
  have : (p : ℝ≥0∞).HolderConjugate (ENNReal.conjExponent (p : ℝ≥0∞)) :=
    ENNReal.HolderConjugate.conjExponent (one_lt_coe_of_two_lt hp2).le
  exact TauCeti.continuous_cauchyTransform_of_memLp (conjExponent_lt_two_of_two_lt hp2) hh hsupp

/-- Decay at infinity: `TauCeti.cauchyTransform h z → 0` as `‖z‖ → ∞` for compactly supported
`h ∈ L^p` (`p ≥ 1`). -/
theorem tendsto_cauchyTransform_cobounded_of_memLp {p : ℝ≥0∞} (hp : 1 ≤ p) {h : ℂ → ℂ} {R : ℝ}
    (hh : MemLp h p volume) (hsupp : support h ⊆ closedBall 0 R) :
    Tendsto (TauCeti.cauchyTransform h) (cobounded ℂ) (𝓝 0) :=
  (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R)
    hsupp).tendsto_cauchyTransform_cobounded (integrable_of_memLp_of_support_subset hp hh hsupp)

/-- Real-linear map `v ↦ a * v + b * conj v` built from scalar Wirtinger components `(a, b)`. -/
noncomputable def wirtingerCLM (a b : ℂ) : ℂ →L[ℝ] ℂ :=
  TauCeti.wirtingerPartsCLM a b

/-- Evaluation formula for `wirtingerCLM a b`. -/
@[simp]
theorem wirtingerCLM_apply (a b v : ℂ) : wirtingerCLM a b v = a * v + b * conj v := by
  simp [wirtingerCLM, TauCeti.wirtingerPartsCLM_apply, mul_comm]

/-- Continuity of `z ↦ wirtingerCLM (a z) (b z)` when `a` and `b` are continuous. -/
theorem continuous_wirtingerCLM {a b : ℂ → ℂ} (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun z ↦ wirtingerCLM (a z) (b z)) :=
  ha.wirtingerPartsCLM hb

/-- Weak Fréchet derivative of `TauCeti.cauchyTransform h`: for compactly supported `h ∈ L^p`
(`2 < p < ∞`), `T h` has weak Fréchet derivative `z ↦ wirtingerCLM (B_p h z) (h z)` on `ℂ`. -/
theorem hasWeakFDerivOn_cauchyTransform_of_memLp {p : ℝ≥0} (hp2 : (2 : ℝ≥0) < p)
    [Fact (1 ≤ (p : ℝ≥0∞))] {h : ℂ → ℂ} {R : ℝ} (_hR : 0 ≤ R) (hh : MemLp h (p : ℝ≥0∞) volume)
    (hsupp : support h ⊆ closedBall 0 R) :
    TauCeti.HasWeakFDerivOn volume ⊤ (TauCeti.cauchyTransform h)
      (fun z ↦ wirtingerCLM
        ((TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞) (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top
          (hh.toLp h) : ℂ → ℂ) z)
        (h z)) :=
  TauCeti.hasWeakFDerivOn_cauchyTransform_of_memLp (one_lt_coe_of_two_lt hp2)
    ENNReal.coe_ne_top hh hsupp ⊤

end Complex.AhlforsBers
