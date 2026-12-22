module

public import PaperLib.Analysis.FunctionalSpaces.GagliardoNirenberg

import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent

/-!
# Low-Dimensional and Unified Whole-Space Gagliardo--Nirenberg Interpolation

Whole-space `L^2`-gradient Gagliardo--Nirenberg interpolation inequalities in low dimensions
(`n = 1` via the Fundamental Theorem of Calculus and Cauchy--Schwarz; `n = 2` via the `L¹`-Sobolev
embedding applied to powers of `‖u‖`, inductive bootstrapping, `L^p` interpolation, and smooth
radial cutoff approximation) together with the unified all-dimensions (`1 ≤ n`) `eLpNorm` and
scalar integral forms on arbitrary finite-dimensional real normed spaces with additive Haar
measure.

## Main declarations

* `MeasureTheory.eLpNorm_le_gagliardoNirenberg_real`: explicit 1D whole-space Gagliardo--Nirenberg
  inequality on `(ℝ, volume)` with constant `((q + 2) / 4) ^ θ`.
* `MeasureTheory.exists_pos_eLpNorm_le_gagliardoNirenberg_dim_one`: 1D whole-space
  Gagliardo--Nirenberg inequality on any 1-dimensional real normed space `(E, μ)`.
* `MeasureTheory.exists_pos_eLpNorm_le_gagliardoNirenberg_dim_two`: 2D whole-space
  Gagliardo--Nirenberg inequality on any 2-dimensional real normed space `(E, μ)` for all
  `0 < q ≤ p < ∞`.
* `MeasureTheory.exists_pos_eLpNorm_le_gagliardoNirenberg_two`: unified `r = 2` whole-space
  Gagliardo--Nirenberg inequality for all `1 ≤ finrank ℝ E` (`p ≤ 2*` when `2 < finrank ℝ E`).
* `MeasureTheory.exists_pos_integral_abs_rpow_le_gagliardoNirenberg_two`,
  `MeasureTheory.exists_pos_integral_abs_rpow_le_gagliardoNirenberg_dim_one`,
  `MeasureTheory.exists_pos_integral_abs_rpow_le_gagliardoNirenberg_dim_two`: scalar Lebesgue
  integral forms for `u : E → ℝ` in `MemSobolevW1 u q 2 μ`.
-/

public section
noncomputable section
namespace MeasureTheory

open Filter Module Set
open scoped ENNReal NNReal Topology

/-! ### Auxiliary `L¹` power-gradient and `.toReal` packaging lemmas -/

private lemma eLpNorm_one_norm_rpow_half_mul_fderiv_le {E F' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]
    (μ : Measure E) [NormedAddCommGroup F'] [InnerProductSpace ℝ F'] {v : E → F'}
    (hv : ContDiff ℝ 1 v) {s : ℝ≥0} (hs : 0 < s) :
    eLpNorm (fun x ↦ ‖v x‖ ^ ((s : ℝ) / 2) * ‖fderiv ℝ v x‖) 1 μ ≤
      eLpNorm v s μ ^ ((s : ℝ) / 2) * eLpNorm (fderiv ℝ v) 2 μ := by
  have hs2 : 0 < (s : ℝ) / 2 := half_pos (mod_cast hs)
  have hvm : AEStronglyMeasurable v μ := hv.continuous.aestronglyMeasurable
  have hdvm : AEStronglyMeasurable (fderiv ℝ v) μ :=
    (hv.continuous_fderiv one_ne_zero).aestronglyMeasurable
  have hpm : AEStronglyMeasurable (fun x ↦ ‖v x‖ ^ ((s : ℝ) / 2) * ‖fderiv ℝ v x‖) μ :=
    ((hv.continuous.norm.rpow_const fun _ ↦ Or.inr hs2.le).mul
      (hv.continuous_fderiv one_ne_zero).norm).aestronglyMeasurable
  have htr : ENNReal.HolderTriple (2 : ℝ≥0∞) 2 1 := ⟨by rw [inv_one, ENNReal.inv_two_add_inv_two]⟩
  rw [← eLpNorm_eNorm _ hpm, show (fun x ↦ ‖‖v x‖ ^ ((s : ℝ) / 2) * ‖fderiv ℝ v x‖‖ₑ) =
    (fun x ↦ ‖v x‖ₑ ^ ((s : ℝ) / 2) * ‖fderiv ℝ v x‖ₑ) by
      ext x; rw [Real.eNorm_eq_ofReal (by positivity), ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hs2.le, ofReal_norm, ofReal_norm]]
  exact (eLpNorm_le_eLpNorm_mul_eLpNorm_ennreal (hvm.eNorm.pow_const _).aestronglyMeasurable
    hdvm.eNorm.aestronglyMeasurable).trans_eq (by
      rw [eLpNorm_eNorm_rpow v hvm hs2, eLpNorm_eNorm _ hdvm,
        show (2 : ℝ≥0∞) * ENNReal.ofReal ((s : ℝ) / 2) = (s : ℝ≥0∞) by
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul zero_le_two,
            mul_div_cancel₀ _ two_ne_zero, ENNReal.ofReal_coe_nnreal]])

private lemma memLp_and_toReal_of_eLpNorm_gn_le {E F' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] (μ : Measure E) [NormedAddCommGroup F']
    [NormedSpace ℝ F'] {p q : ℝ≥0} {K θ : ℝ} {u : E → F'} (hp : 0 < p) (hK : 0 ≤ K)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hu : MemSobolevW1 u q 2 μ)
    (hle : eLpNorm u p μ ≤
      ENNReal.ofReal K * eLpNorm u q μ ^ (1 - θ) * eLpNorm (fderiv ℝ u) 2 μ ^ θ) :
    MemLp u p μ ∧
      eLpNorm u p μ ≤ ENNReal.ofReal K * eLpNorm u q μ ^ (1 - θ) * eLpNorm (fderiv ℝ u) 2 μ ^ θ ∧
      (eLpNorm u p μ).toReal ≤
        K * (eLpNorm u q μ).toReal ^ (1 - θ) * (eLpNorm (fderiv ℝ u) 2 μ).toReal ^ θ := by
  have hnt : ENNReal.ofReal K * eLpNorm u q μ ^ (1 - θ) * eLpNorm (fderiv ℝ u) 2 μ ^ θ ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hθ.2) hu.memLp.eLpNorm_ne_top))
      (ENNReal.rpow_ne_top_of_nonneg hθ.1 hu.memLp_fderiv.eLpNorm_ne_top)
  refine ⟨(memLp_iff_eLpNorm_of_pos (ENNReal.coe_pos.mpr hp)).mpr (hle.trans_lt hnt.lt_top), hle,
    ?_⟩
  have hr := ENNReal.toReal_mono hnt hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hK,
    ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at hr

/-! ### 1D whole-space Gagliardo--Nirenberg inequality on `ℝ` -/

/-- **1D whole-space Gagliardo--Nirenberg inequality on `(ℝ, volume)`** with explicit constant
`((q + 2) / 4)^θ` for `0 < q ≤ p`, `r = 2`, and Hilbert codomain `F'`. -/
theorem eLpNorm_le_gagliardoNirenberg_real {F' : Type*} [NormedAddCommGroup F']
    [InnerProductSpace ℝ F'] {p q : ℝ≥0} {v : ℝ → F'} (hv : MemSobolevW1 v q 2 volume)
    (hq : 0 < q) (hqp : q ≤ p) :
    let θ := gagliardoNirenbergExponent 1 p q 2
    MemLp v p volume ∧
      eLpNorm v p volume ≤ ENNReal.ofReal ((((q : ℝ) + 2) / 4) ^ θ) *
        eLpNorm v q volume ^ (1 - θ) * eLpNorm (fderiv ℝ v) 2 volume ^ θ := by
  intro θ
  have hq0 : (0 : ℝ) < q := mod_cast hq
  have hp0 : (0 : ℝ) < p := hq0.trans_le (mod_cast hqp)
  set α : ℝ := (q : ℝ) / 2 + 1
  have hα : 1 < α := by dsimp [α]; linarith
  let w : ℝ → ℝ := fun t ↦ ‖v t‖ ^ α
  let f : ℝ → ℝ := fun t ↦ ‖v t‖ ^ ((q : ℝ) / 2) * ‖fderiv ℝ v t‖
  have hw_cd : ContDiff ℝ 1 w := (contDiff_norm_rpow hα).comp hv.contDiff
  have hf_meas : AEStronglyMeasurable f volume :=
    ((hv.contDiff.continuous.norm.rpow_const fun _ ↦ Or.inr (by positivity)).mul
      (hv.contDiff.continuous_fderiv one_ne_zero).norm).aestronglyMeasurable
  have hf_eLp := eLpNorm_one_norm_rpow_half_mul_fderiv_le volume hv.contDiff hq
  have hf_lt : eLpNorm f 1 volume < ∞ := hf_eLp.trans_lt <| ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) hv.memLp.eLpNorm_ne_top)
    hv.memLp_fderiv.eLpNorm_lt_top
  have hf_int : Integrable f volume :=
    memLp_one_iff_integrable.mp ((memLp_iff_eLpNorm_of_pos one_pos).mpr hf_lt)
  have hf_eq : ∫ t, f t = (eLpNorm f 1 volume).toReal := by
    simpa [Real.norm_eq_abs, show ∀ t, |f t| = f t from fun t ↦ abs_of_nonneg (by positivity)] using
      integral_norm_rpow_eq_toReal_eLpNorm volume (s := 1) one_ne_zero hf_meas
  have hinf_ray (S : Set ℝ) (hSm : MeasurableSet S) (hS : volume S = ∞) (ε : ℝ) (hε : 0 < ε) :
      ∃ t ∈ S, ‖v t‖ < ε := by
    by_contra h; push Not at h
    have hfin : ∫⁻ t, ‖v t‖ₑ ^ (q : ℝ) < ∞ :=
      (hv.memLp.integrable_norm_rpow (ENNReal.coe_ne_zero.mpr hq.ne')
        ENNReal.coe_ne_top).hasFiniteIntegral.trans_eq' (lintegral_congr fun t ↦ by
          dsimp only; rw [ENNReal.coe_toReal, Real.eNorm_eq_ofReal (by positivity),
            ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le, ofReal_norm])
    have hle : ENNReal.ofReal (ε ^ (q : ℝ)) * volume S ≤ ∫⁻ t, ‖v t‖ₑ ^ (q : ℝ) := by
      rw [← setLIntegral_const]
      refine (setLIntegral_mono' hSm fun t ht ↦ ?_).trans (setLIntegral_le_lintegral _ _)
      rw [← ENNReal.ofReal_rpow_of_nonneg hε.le hq0.le, ← ofReal_norm]
      exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (h t ht)) hq0.le
    rw [hS, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hε _)).ne'] at hle
    exact (lt_of_le_of_lt hle hfin).false
  have hwx (x : ℝ) : w x ≤ (α / 2) * ∫ t, f t := by
    have hftc (c d : ℝ) (hcd : c ≤ d) : |w d - w c| ≤ ∫ t in Set.Ioc c d, α * f t := by
      rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ (hw_cd.differentiable one_ne_zero t).hasDerivAt)
        ((hw_cd.continuous_deriv le_rfl).intervalIntegrable c d),
        intervalIntegral.integral_of_le hcd]
      refine (norm_integral_le_integral_norm (deriv w)).trans (integral_mono_of_nonneg
        (Eventually.of_forall fun _ ↦ norm_nonneg _) (hf_int.const_mul α).integrableOn
        (Eventually.of_forall fun t ↦ by
          dsimp only; rw [norm_deriv_eq_norm_fderiv]
          simpa [w, f, α, mul_assoc] using
            norm_fderiv_norm_rpow_le (hv.contDiff.differentiable one_ne_zero) hα (x := t)))
    have hlim : Tendsto (fun ε : ℝ ↦ (α / 2 * ∫ t, f t) + ε ^ α) (𝓝[>] 0)
        (𝓝 (α / 2 * ∫ t, f t)) := by
      have hc := (Real.continuousAt_rpow_const 0 α (Or.inr (by positivity))).tendsto
      rw [Real.zero_rpow (by positivity)] at hc
      simpa using
        (tendsto_const_nhds (x := α / 2 * ∫ t, f t)).add (hc.mono_left nhdsWithin_le_nhds)
    refine ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε ↦ ?_)
    obtain ⟨a, ha, hva⟩ := hinf_ray (Set.Iic x) measurableSet_Iic Real.volume_Iic ε hε
    obtain ⟨b, hb, hvb⟩ := hinf_ray (Set.Ici x) measurableSet_Ici Real.volume_Ici ε hε
    have hu : (∫ t in Set.Ioc a x, α * f t) + (∫ t in Set.Ioc x b, α * f t) ≤ α * ∫ t, f t := by
      rw [← setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hf_int.const_mul α).integrableOn (hf_int.const_mul α).integrableOn,
        Set.Ioc_union_Ioc_eq_Ioc ha hb, ← integral_const_mul]
      exact setIntegral_le_integral (hf_int.const_mul α)
        (Eventually.of_forall fun _ ↦ by positivity)
    linarith [(le_abs_self (w x - w a)).trans (hftc a x ha),
      (neg_le_abs (w b - w x)).trans (hftc x b hb),
      Real.rpow_le_rpow (norm_nonneg _) hva.le (by positivity : 0 ≤ α),
      Real.rpow_le_rpow (norm_nonneg _) hvb.le (by positivity : 0 ≤ α)]
  let M : ℝ≥0∞ := (ENNReal.ofReal (α / 2) *
      (eLpNorm v q volume ^ ((q : ℝ) / 2) * eLpNorm (fderiv ℝ v) 2 volume)) ^ α⁻¹
  have hnorm_le (x : ℝ) : ‖v x‖ₑ ≤ M := by
    have h1 : ‖v x‖ₑ ^ α ≤ ENNReal.ofReal (α / 2) * eLpNorm f 1 volume := by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity),
        ← ENNReal.ofReal_toReal hf_lt.ne, ← hf_eq, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (hwx x)
    have hpow := ENNReal.rpow_le_rpow (h1.trans (mul_le_mul_right hf_eLp _))
      (inv_nonneg.mpr (by positivity : 0 ≤ α))
    rwa [← ENNReal.rpow_mul, mul_inv_cancel₀ (by positivity), ENNReal.rpow_one] at hpow
  have hM_nt : M ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) <| ENNReal.mul_ne_top
    ENNReal.ofReal_ne_top <| ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) hv.memLp.eLpNorm_ne_top)
      hv.memLp_fderiv.eLpNorm_ne_top
  have hθ_eq : θ = 2 * (1 - (q : ℝ) / p) / ((q : ℝ) + 2) := by
    rw [add_comm (q : ℝ) 2]; exact gagliardoNirenbergExponent_dim_one hp0.ne' (by positivity)
  have hqp_sub : 0 ≤ (p : ℝ) - q := sub_nonneg.mpr (mod_cast hqp)
  have h1qp : 0 ≤ 1 - (q : ℝ) / p := sub_nonneg.mpr ((div_le_one hp0).mpr (mod_cast hqp))
  have hbound : eLpNorm v p volume ≤ ENNReal.ofReal ((((q : ℝ) + 2) / 4) ^ θ) *
      eLpNorm v q volume ^ (1 - θ) * eLpNorm (fderiv ℝ v) 2 volume ^ θ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.coe_ne_zero.mpr (hq.trans_le hqp).ne')
      ENNReal.coe_ne_top hv.contDiff.continuous.aestronglyMeasurable, ENNReal.coe_toReal, one_div]
    have hlin : ∫⁻ x, ‖v x‖ₑ ^ (p : ℝ) ≤ (∫⁻ x, ‖v x‖ₑ ^ (q : ℝ)) * M ^ ((p : ℝ) - q) := by
      rw [← lintegral_mul_const' _ _ (ENNReal.rpow_ne_top_of_nonneg hqp_sub hM_nt)]
      refine lintegral_mono fun x ↦ ?_
      calc ‖v x‖ₑ ^ (p : ℝ) = ‖v x‖ₑ ^ (q : ℝ) * ‖v x‖ₑ ^ ((p : ℝ) - q) := by
            rw [← ENNReal.rpow_add_of_nonneg _ _ hq0.le hqp_sub, add_sub_cancel]
        _ ≤ ‖v x‖ₑ ^ (q : ℝ) * M ^ ((p : ℝ) - q) :=
            mul_le_mul_right (ENNReal.rpow_le_rpow (hnorm_le x) hqp_sub) _
    have hp1 := ENNReal.rpow_le_rpow hlin (by positivity : (0 : ℝ) ≤ (p : ℝ)⁻¹)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul M,
      show (∫⁻ x, ‖v x‖ₑ ^ (q : ℝ)) ^ (p : ℝ)⁻¹ = eLpNorm v q volume ^ ((q : ℝ) / p) by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.coe_ne_zero.mpr hq.ne')
          ENNReal.coe_ne_top hv.contDiff.continuous.aestronglyMeasurable, ENNReal.coe_toReal,
          ← ENNReal.rpow_mul, one_div, show (q : ℝ)⁻¹ * ((q : ℝ) / p) = (p : ℝ)⁻¹ by field_simp]]
      at hp1
    refine hp1.trans_eq ?_; dsimp [M]
    rw [← ENNReal.rpow_mul,
      show α⁻¹ * (((p : ℝ) - q) * (p : ℝ)⁻¹) = θ by rw [hθ_eq]; dsimp [α]; field_simp,
      ENNReal.mul_rpow_of_nonneg _ _ (by rw [hθ_eq]; positivity),
      ENNReal.mul_rpow_of_nonneg _ _ (by rw [hθ_eq]; positivity),
      ← ENNReal.rpow_mul (eLpNorm v q volume),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by rw [hθ_eq]; positivity),
      show α / 2 = ((q : ℝ) + 2) / 4 by dsimp [α]; ring,
      show eLpNorm v q volume ^ ((q : ℝ) / p) * (ENNReal.ofReal ((((q : ℝ) + 2) / 4) ^ θ) *
          (eLpNorm v q volume ^ ((q : ℝ) / 2 * θ) * eLpNorm (fderiv ℝ v) 2 volume ^ θ)) =
        ENNReal.ofReal ((((q : ℝ) + 2) / 4) ^ θ) * (eLpNorm v q volume ^ ((q : ℝ) / p) *
          eLpNorm v q volume ^ ((q : ℝ) / 2 * θ)) * eLpNorm (fderiv ℝ v) 2 volume ^ θ by ring,
      ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by rw [hθ_eq]; positivity)]
    congr 3; rw [hθ_eq]; field_simp; ring
  have hθ_icc : θ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨gagliardoNirenbergExponent_nonneg two_pos hq0 (mod_cast hqp) (by norm_num),
      gagliardoNirenbergExponent_le_one two_pos hq0 (mod_cast hqp) (by norm_num)⟩
  exact ⟨(memLp_and_toReal_of_eLpNorm_gn_le volume (hq.trans_le hqp) (by positivity) hθ_icc hv
    hbound).1, hbound⟩

/-! ### Arbitrary 1D, 2D, and unified (`1 ≤ n`, `r = 2`) whole-space inequalities -/

section LowDimAndUnified

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **1D whole-space Gagliardo--Nirenberg inequality on any 1D real normed space `(E, μ)`** for
`0 < q ≤ p`, `r = 2`, and Hilbert codomain `F'`. -/
theorem exists_pos_eLpNorm_le_gagliardoNirenberg_dim_one {F' : Type*} [NormedAddCommGroup F']
    [InnerProductSpace ℝ F'] (hdim : finrank ℝ E = 1) {p q : ℝ≥0} (hq : 0 < q) (hqp : q ≤ p) :
    ∃ K : ℝ, 0 < K ∧ ∀ {u : E → F'}, MemSobolevW1 u q 2 μ →
      MemLp u p μ ∧
      eLpNorm u p μ ≤ ENNReal.ofReal K *
        eLpNorm u q μ ^ (1 - gagliardoNirenbergExponent 1 p q 2) *
        eLpNorm (fderiv ℝ u) 2 μ ^ gagliardoNirenbergExponent 1 p q 2 ∧
      (eLpNorm u p μ).toReal ≤ K *
        (eLpNorm u q μ).toReal ^ (1 - gagliardoNirenbergExponent 1 p q 2) *
        (eLpNorm (fderiv ℝ u) 2 μ).toReal ^ gagliardoNirenbergExponent 1 p q 2 := by
  let b := Module.finBasisOfFinrankEq ℝ E hdim
  have hb0 : ‖b 0‖ ≠ 0 := norm_ne_zero_iff.mpr (b.ne_zero 0)
  let φ_lin : ℝ ≃ₗ[ℝ] E := (LinearEquiv.smulOfNeZero ℝ ℝ (‖b 0‖)⁻¹ (inv_ne_zero hb0)).trans
    ((LinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans b.equivFun.symm)
  let φ : ℝ ≃ₗᵢ[ℝ] E := { φ_lin with
    norm_map' := fun t ↦ by
      have h : φ_lin t = (‖b 0‖⁻¹ * t) • b 0 := by
        simp [φ_lin, LinearEquiv.funUnique, Basis.equivFun_symm_apply]
      rw [h, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        mul_assoc, mul_comm |t|, ← mul_assoc, inv_mul_cancel₀ hb0, one_mul]; rfl }
  let ν : Measure E := Measure.map φ volume
  have : ν.IsAddHaarMeasure := φ.toContinuousLinearEquiv.isAddHaarMeasure_map volume
  let c : ℝ≥0 := Measure.addHaarScalarFactor μ ν
  have hc_pos : 0 < c := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ ν
  have hμ_eq : μ = (c : ℝ≥0∞) • ν := by rw [Measure.isAddLeftInvariant_eq_smul μ ν]; rfl
  set θ : ℝ := gagliardoNirenbergExponent 1 p q 2
  have hq0 : (0 : ℝ) < q := mod_cast hq
  have hp0 : (0 : ℝ) < p := hq0.trans_le (mod_cast hqp)
  have hθ_icc : θ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨gagliardoNirenbergExponent_nonneg two_pos hq0 (mod_cast hqp) (by norm_num),
      gagliardoNirenbergExponent_le_one two_pos hq0 (mod_cast hqp) (by norm_num)⟩
  let K : ℝ := (((q : ℝ) + 2) / 4) ^ θ * (c : ℝ) ^ (-θ)
  have hK_pos : 0 < K :=
    mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos (mod_cast hc_pos) _)
  refine ⟨K, hK_pos, fun {u} hu ↦
    memLp_and_toReal_of_eLpNorm_gn_le μ (hq.trans_le hqp) hK_pos.le hθ_icc hu ?_⟩
  let v : ℝ → F' := u ∘ φ
  have hv_cd : ContDiff ℝ 1 v := hu.contDiff.comp φ.contDiff
  have hsc_u (s : ℝ≥0) : eLpNorm u s μ = (c : ℝ≥0∞) ^ (s : ℝ)⁻¹ * eLpNorm v s volume := by
    rw [hμ_eq, eLpNorm_smul_measure_of_ne_zero (ENNReal.coe_ne_zero.mpr hc_pos.ne'),
      one_div, ENNReal.toReal_inv, ENNReal.coe_toReal, smul_eq_mul,
      eLpNorm_map_measure hu.contDiff.continuous.aestronglyMeasurable φ.continuous.aemeasurable]
  have hsc_du : eLpNorm (fderiv ℝ u) 2 μ =
      (c : ℝ≥0∞) ^ (2 : ℝ)⁻¹ * eLpNorm (fderiv ℝ v) 2 volume := by
    rw [hμ_eq, eLpNorm_smul_measure_of_ne_zero (ENNReal.coe_ne_zero.mpr hc_pos.ne'), one_div,
      ENNReal.toReal_inv, show (2 : ℝ≥0∞).toReal = 2 by norm_num, smul_eq_mul,
      ← eLpNorm_norm _ (hu.contDiff.continuous_fderiv one_ne_zero).aestronglyMeasurable,
      eLpNorm_map_measure (hu.contDiff.continuous_fderiv one_ne_zero).norm.aestronglyMeasurable
        φ.continuous.aemeasurable,
      ← eLpNorm_norm _ (hv_cd.continuous_fderiv one_ne_zero).aestronglyMeasurable]
    congr 2; ext t; change ‖fderiv ℝ u (φ t)‖ = ‖fderiv ℝ v t‖
    rw [((hu.contDiff.differentiable one_ne_zero (φ t)).hasFDerivAt.comp t
        (φ : ℝ →L[ℝ] E).hasFDerivAt).fderiv, (fderiv ℝ u (φ t)).opNorm_comp_linearIsometryEquiv φ]
  have hc_ne0 : (c : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hc_pos.ne'
  have hc_nt : (c : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
  have hinv_u : eLpNorm v q volume = (c : ℝ≥0∞) ^ (-(q : ℝ)⁻¹) * eLpNorm u q μ := by
    rw [hsc_u q, ← mul_assoc, ← ENNReal.rpow_add _ _ hc_ne0 hc_nt, neg_add_cancel,
      ENNReal.rpow_zero, one_mul]
  have hinv_du : eLpNorm (fderiv ℝ v) 2 volume =
      (c : ℝ≥0∞) ^ (-(2 : ℝ)⁻¹) * eLpNorm (fderiv ℝ u) 2 μ := by
    rw [hsc_du, ← mul_assoc, ← ENNReal.rpow_add _ _ hc_ne0 hc_nt, neg_add_cancel,
      ENNReal.rpow_zero, one_mul]
  have hcpow_lt (r : ℝ) : (c : ℝ≥0∞) ^ (-r) < ∞ := by
    rw [ENNReal.rpow_neg, ENNReal.inv_lt_top]
    exact ENNReal.rpow_pos (ENNReal.coe_pos.mpr hc_pos) hc_nt
  have hv_sob : MemSobolevW1 v q 2 volume :=
    ⟨hv_cd, (memLp_iff_eLpNorm_of_pos (ENNReal.coe_pos.mpr hq)).mpr
        (hinv_u.symm ▸ ENNReal.mul_lt_top (hcpow_lt _) hu.memLp.eLpNorm_lt_top),
      (memLp_iff_eLpNorm_of_pos two_pos).mpr
        (hinv_du.symm ▸ ENNReal.mul_lt_top (hcpow_lt _) hu.memLp_fderiv.eLpNorm_lt_top)⟩
  have hbal : (p : ℝ)⁻¹ + (-(q : ℝ)⁻¹ * (1 - θ) + -(2 : ℝ)⁻¹ * θ) = -θ := by
    have hb : -(1 : ℝ) / p = θ * (1 - 1 / 2) + (1 - θ) * (-(1 : ℝ) / q) := by
      simpa [θ] using neg_dim_div_eq_gagliardoNirenberg_balance (n := 1) hp0.ne' hq0.ne'
        two_ne_zero (by push_cast; linarith)
    field_simp at hb ⊢; linarith
  rw [hsc_u p]
  refine (mul_le_mul_right (eLpNorm_le_gagliardoNirenberg_real hv_sob hq hqp).2 _).trans_eq ?_
  rw [hinv_u, hinv_du, ENNReal.mul_rpow_of_nonneg _ _ (sub_nonneg.mpr hθ_icc.2),
    ENNReal.mul_rpow_of_nonneg _ _ hθ_icc.1, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    show (c : ℝ≥0∞) ^ (p : ℝ)⁻¹ * (ENNReal.ofReal ((((q : ℝ) + 2) / 4) ^ θ) *
        ((c : ℝ≥0∞) ^ (-(q : ℝ)⁻¹ * (1 - θ)) * eLpNorm u q μ ^ (1 - θ)) *
        ((c : ℝ≥0∞) ^ (-(2 : ℝ)⁻¹ * θ) * eLpNorm (fderiv ℝ u) 2 μ ^ θ)) =
      (ENNReal.ofReal ((((q : ℝ) + 2) / 4) ^ θ) * ((c : ℝ≥0∞) ^ (p : ℝ)⁻¹ *
        ((c : ℝ≥0∞) ^ (-(q : ℝ)⁻¹ * (1 - θ)) * (c : ℝ≥0∞) ^ (-(2 : ℝ)⁻¹ * θ)))) *
        eLpNorm u q μ ^ (1 - θ) * eLpNorm (fderiv ℝ u) 2 μ ^ θ by ring,
    ← ENNReal.rpow_add _ _ hc_ne0 hc_nt, ← ENNReal.rpow_add _ _ hc_ne0 hc_nt, hbal,
    show (c : ℝ≥0∞) ^ (-θ) = ENNReal.ofReal ((c : ℝ) ^ (-θ)) by
      rw [← ENNReal.ofReal_rpow_of_pos (mod_cast hc_pos), ENNReal.ofReal_coe_nnreal],
    ← ENNReal.ofReal_mul (by positivity)]

private lemma eLpNorm_add_two_le_of_hasCompactSupport_dim_two {F' : Type*} [NormedAddCommGroup F']
    [InnerProductSpace ℝ F'] (hdim : finrank ℝ E = 2) {s : ℝ≥0} (hs : 0 < s) {g : E → F'}
    (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) :
    let α : ℝ := (s : ℝ) / 2 + 1
    eLpNorm g ((s + 2 : ℝ≥0) : ℝ≥0∞) μ ≤
      ENNReal.ofReal (((eLpNormLESNormFDerivOfEqInnerConst μ 1 : ℝ) * α) ^ α⁻¹) *
        eLpNorm g s μ ^ ((s : ℝ) / ((s : ℝ) + 2)) *
        eLpNorm (fderiv ℝ g) 2 μ ^ (2 / ((s : ℝ) + 2)) := by
  intro α
  have hs0 : (0 : ℝ) < s := mod_cast hs
  have hα : 1 < α := by dsimp [α]; linarith
  have hα0 : 0 < α := zero_lt_one.trans hα
  let w : E → ℝ := fun x ↦ ‖g x‖ ^ α
  have hw_cd : ContDiff ℝ 1 w := (contDiff_norm_rpow hα).comp hg
  have hsob := eLpNorm_le_eLpNorm_fderiv_of_eq_inner μ hw_cd
    (hgc.comp_left (g := fun y : F' ↦ ‖y‖ ^ α) (by simp [Real.zero_rpow hα0.ne']))
    (p := 1) (p' := 2) le_rfl (by omega) (by rw [hdim]; norm_num)
  norm_cast at hsob
  have hlhs : eLpNorm w 2 μ = eLpNorm g ((s + 2 : ℝ≥0) : ℝ≥0∞) μ ^ α := by
    rw [← eLpNorm_eNorm _ hw_cd.continuous.aestronglyMeasurable,
      show (fun x ↦ ‖w x‖ₑ) = (fun x ↦ ‖g x‖ₑ ^ α) by
        ext x; dsimp [w]; rw [Real.eNorm_eq_ofReal (by positivity),
          ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hα0.le, ofReal_norm],
      eLpNorm_eNorm_rpow g hg.continuous.aestronglyMeasurable hα0,
      show (2 : ℝ≥0∞) * ENNReal.ofReal α = ((s + 2 : ℝ≥0) : ℝ≥0∞) by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul zero_le_two,
          show (2 : ℝ) * α = ((s + 2 : ℝ≥0) : ℝ) by dsimp [α]; ring,
          ENNReal.ofReal_coe_nnreal]]
  have hdw : eLpNorm (fderiv ℝ w) 1 μ ≤
      ENNReal.ofReal α * (eLpNorm g s μ ^ ((s : ℝ) / 2) * eLpNorm (fderiv ℝ g) 2 μ) := by
    have h1 : eLpNorm (fderiv ℝ w) 1 μ ≤
        eLpNorm (α • fun x ↦ ‖g x‖ ^ ((s : ℝ) / 2) * ‖fderiv ℝ g x‖) 1 μ :=
      eLpNorm_mono_real (hw_cd.continuous_fderiv one_ne_zero).aestronglyMeasurable fun x ↦ by
        simpa [w, α, mul_assoc] using
          norm_fderiv_norm_rpow_le (hg.differentiable one_ne_zero) hα (x := x)
    rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hα0.le] at h1
    exact h1.trans (mul_le_mul_right (eLpNorm_one_norm_rpow_half_mul_fderiv_le μ hg hs) _)
  rw [hlhs] at hsob
  have hpow := ENNReal.rpow_le_rpow (hsob.trans (mul_le_mul_right hdw _)) (inv_nonneg.mpr hα0.le)
  rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hα0.ne', ENNReal.rpow_one] at hpow
  refine hpow.trans_eq ?_
  rw [← mul_assoc, ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hα0.le),
    ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hα0.le),
    ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hα0.le), ← ENNReal.rpow_mul (eLpNorm g s μ),
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hα0.le),
    ← ENNReal.ofReal_mul NNReal.zero_le_coe,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (inv_nonneg.mpr hα0.le),
    show (s : ℝ) / 2 * α⁻¹ = (s : ℝ) / ((s : ℝ) + 2) by dsimp [α]; field_simp,
    show α⁻¹ = 2 / ((s : ℝ) + 2) by dsimp [α]; field_simp, ← mul_assoc]

private lemma exists_pos_eLpNorm_add_two_mul_le_of_hasCompactSupport_dim_two {F' : Type*}
    [NormedAddCommGroup F'] [InnerProductSpace ℝ F'] (hdim : finrank ℝ E = 2) {q : ℝ≥0}
    (hq : 0 < q) : ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ {g : E → F'}, ContDiff ℝ 1 g → HasCompactSupport g →
      eLpNorm g ((q + 2 * (k : ℝ≥0) : ℝ≥0) : ℝ≥0∞) μ ≤ ENNReal.ofReal C *
        eLpNorm g q μ ^ ((q : ℝ) / ((q : ℝ) + 2 * k)) *
        eLpNorm (fderiv ℝ g) 2 μ ^ (1 - (q : ℝ) / ((q : ℝ) + 2 * k))
  | 0 => ⟨1, one_pos, fun _ _ ↦ by simp [div_self (NNReal.coe_pos.mpr hq).ne']⟩
  | k + 1 => by
      obtain ⟨Ck, hCk, hk⟩ :=
        exists_pos_eLpNorm_add_two_mul_le_of_hasCompactSupport_dim_two (F' := F') hdim hq k
      set s : ℝ≥0 := q + 2 * (k : ℝ≥0)
      have hs : 0 < s := add_pos_of_pos_of_nonneg hq zero_le
      have hs0 : (0 : ℝ) < s := mod_cast hs
      have hq0 : (0 : ℝ) < q := mod_cast hq
      set α : ℝ := (s : ℝ) / 2 + 1
      have hC1 : 0 < (eLpNormLESNormFDerivOfEqInnerConst μ 1 : ℝ) :=
        mod_cast eLpNormLESNormFDerivOfEqInnerConst_pos μ le_rfl (by rw [hdim]; norm_num)
      set Cstep : ℝ := ((eLpNormLESNormFDerivOfEqInnerConst μ 1 : ℝ) * α) ^ α⁻¹
      have hCstep : 0 < Cstep := Real.rpow_pos_of_pos (mul_pos hC1 (by dsimp [α]; positivity)) _
      refine ⟨Cstep * Ck ^ ((s : ℝ) / ((s : ℝ) + 2)),
        mul_pos hCstep (Real.rpow_pos_of_pos hCk _), fun {g} hg hgc ↦ ?_⟩
      rw [show (q + 2 * ((k + 1 : ℕ) : ℝ≥0) : ℝ≥0) = s + 2 by dsimp [s]; push_cast; ring,
        show (q : ℝ) + 2 * ((k + 1 : ℕ) : ℝ) = (s : ℝ) + 2 by dsimp [s]; push_cast; ring]
      have he1 : (0 : ℝ) ≤ (s : ℝ) / ((s : ℝ) + 2) := by positivity
      have he2 : (0 : ℝ) ≤ 1 - (q : ℝ) / (s : ℝ) := by
        rw [sub_nonneg, div_le_one hs0]; dsimp [s]; push_cast
        linarith [Nat.cast_nonneg (α := ℝ) k]
      calc eLpNorm g ((s + 2 : ℝ≥0) : ℝ≥0∞) μ
          ≤ ENNReal.ofReal Cstep * eLpNorm g s μ ^ ((s : ℝ) / ((s : ℝ) + 2)) *
              eLpNorm (fderiv ℝ g) 2 μ ^ (2 / ((s : ℝ) + 2)) :=
            eLpNorm_add_two_le_of_hasCompactSupport_dim_two μ hdim hs hg hgc
        _ ≤ ENNReal.ofReal Cstep * (ENNReal.ofReal Ck * eLpNorm g q μ ^ ((q : ℝ) / (s : ℝ)) *
              eLpNorm (fderiv ℝ g) 2 μ ^ (1 - (q : ℝ) / (s : ℝ))) ^ ((s : ℝ) / ((s : ℝ) + 2)) *
              eLpNorm (fderiv ℝ g) 2 μ ^ (2 / ((s : ℝ) + 2)) := by
            gcongr; simpa [s] using hk hg hgc
        _ = ENNReal.ofReal (Cstep * Ck ^ ((s : ℝ) / ((s : ℝ) + 2))) *
              eLpNorm g q μ ^ ((q : ℝ) / ((s : ℝ) + 2)) *
              eLpNorm (fderiv ℝ g) 2 μ ^ (1 - (q : ℝ) / ((s : ℝ) + 2)) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ he1, ENNReal.mul_rpow_of_nonneg _ _ he1,
              ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ENNReal.ofReal_rpow_of_nonneg hCk.le he1,
              show ENNReal.ofReal Cstep * (ENNReal.ofReal (Ck ^ ((s : ℝ) / ((s : ℝ) + 2))) *
                  eLpNorm g q μ ^ ((q : ℝ) / (s : ℝ) * ((s : ℝ) / ((s : ℝ) + 2))) *
                  eLpNorm (fderiv ℝ g) 2 μ ^
                    ((1 - (q : ℝ) / (s : ℝ)) * ((s : ℝ) / ((s : ℝ) + 2)))) *
                  eLpNorm (fderiv ℝ g) 2 μ ^ (2 / ((s : ℝ) + 2)) =
                (ENNReal.ofReal Cstep * ENNReal.ofReal (Ck ^ ((s : ℝ) / ((s : ℝ) + 2)))) *
                  eLpNorm g q μ ^ ((q : ℝ) / (s : ℝ) * ((s : ℝ) / ((s : ℝ) + 2))) *
                  (eLpNorm (fderiv ℝ g) 2 μ ^
                    ((1 - (q : ℝ) / (s : ℝ)) * ((s : ℝ) / ((s : ℝ) + 2))) *
                    eLpNorm (fderiv ℝ g) 2 μ ^ (2 / ((s : ℝ) + 2))) by ring,
              ← ENNReal.ofReal_mul hCstep.le,
              ← ENNReal.rpow_add_of_nonneg _ _ (mul_nonneg he2 he1) (by positivity),
              show (q : ℝ) / (s : ℝ) * ((s : ℝ) / ((s : ℝ) + 2)) = (q : ℝ) / ((s : ℝ) + 2) by
                field_simp,
              show (1 - (q : ℝ) / (s : ℝ)) * ((s : ℝ) / ((s : ℝ) + 2)) + 2 / ((s : ℝ) + 2) =
                1 - (q : ℝ) / ((s : ℝ) + 2) by field_simp; ring]

private lemma exists_pos_eLpNorm_le_of_hasCompactSupport_dim_two {F' : Type*}
    [NormedAddCommGroup F'] [InnerProductSpace ℝ F'] (hdim : finrank ℝ E = 2)
    {p q : ℝ≥0} (hq : 0 < q) (hqp : q ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {g : E → F'}, ContDiff ℝ 1 g → HasCompactSupport g →
      eLpNorm g p μ ≤ ENNReal.ofReal C *
        eLpNorm g q μ ^ (1 - gagliardoNirenbergExponent 2 p q 2) *
        eLpNorm (fderiv ℝ g) 2 μ ^ gagliardoNirenbergExponent 2 p q 2 := by
  have hq0 : (0 : ℝ) < q := mod_cast hq
  have hp0 : (0 : ℝ) < p := hq0.trans_le (mod_cast hqp)
  have hθ_eq := gagliardoNirenbergExponent_dim_two (q := (q : ℝ)) hp0.ne'
  rcases hqp.eq_or_lt with rfl | hqp_lt
  · exact ⟨1, one_pos, fun _ _ ↦ by simp⟩
  · let k : ℕ := Nat.ceil (((p : ℝ) - q) / 2)
    set s : ℝ≥0 := q + 2 * (k : ℝ≥0)
    have hs : 0 < s := add_pos_of_pos_of_nonneg hq zero_le
    have hs0 : (0 : ℝ) < s := mod_cast hs
    have hps : (p : ℝ) ≤ s := by
      have := Nat.le_ceil (((p : ℝ) - q) / 2); dsimp [s, k]; push_cast; linarith
    have hqs : (q : ℝ) < s := (NNReal.coe_lt_coe.mpr hqp_lt).trans_le hps
    obtain ⟨Ck, hCk, hk⟩ :=
      exists_pos_eLpNorm_add_two_mul_le_of_hasCompactSupport_dim_two μ (F' := F') hdim hq k
    set β : ℝ := ((q : ℝ)⁻¹ - (p : ℝ)⁻¹) / ((q : ℝ)⁻¹ - (s : ℝ)⁻¹)
    have hden : 0 < (q : ℝ)⁻¹ - (s : ℝ)⁻¹ := sub_pos.mpr ((inv_lt_inv₀ hs0 hq0).mpr hqs)
    have hβ0 : 0 ≤ β :=
      div_nonneg (sub_nonneg.mpr ((inv_le_inv₀ hp0 hq0).mpr (mod_cast hqp))) hden.le
    have hβ1 : β ≤ 1 := (div_le_one hden).mpr (sub_le_sub_left ((inv_le_inv₀ hs0 hp0).mpr hps) _)
    have hrel : (p : ℝ)⁻¹ = (1 - β) * (q : ℝ)⁻¹ + β * (s : ℝ)⁻¹ := by
      dsimp [β]; field_simp [hden.ne']; ring
    refine ⟨Ck ^ β, Real.rpow_pos_of_pos hCk β, fun {g} hg hgc ↦ ?_⟩
    calc eLpNorm g p μ ≤ eLpNorm g q μ ^ (1 - β) * eLpNorm g s μ ^ β :=
          eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow ⟨hβ0, hβ1⟩
            (inv_coe_eq_ofReal_interp (hq.trans_le hqp) hq hs hβ0 hβ1 hrel)
      _ ≤ eLpNorm g q μ ^ (1 - β) * (ENNReal.ofReal Ck * eLpNorm g q μ ^ ((q : ℝ) / (s : ℝ)) *
            eLpNorm (fderiv ℝ g) 2 μ ^ (1 - (q : ℝ) / (s : ℝ))) ^ β := by
          gcongr; simpa [s] using hk hg hgc
      _ = ENNReal.ofReal (Ck ^ β) * eLpNorm g q μ ^ (1 - gagliardoNirenbergExponent 2 p q 2) *
            eLpNorm (fderiv ℝ g) 2 μ ^ gagliardoNirenbergExponent 2 p q 2 := by
          have hβ_id : (1 - (q : ℝ) / (s : ℝ)) * β = 1 - (q : ℝ) / p := by
            dsimp [β]; field_simp [hden.ne']
          rw [ENNReal.mul_rpow_of_nonneg _ _ hβ0, ENNReal.mul_rpow_of_nonneg _ _ hβ0,
            ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ENNReal.ofReal_rpow_of_nonneg hCk.le hβ0,
            show eLpNorm g q μ ^ (1 - β) * (ENNReal.ofReal (Ck ^ β) *
                eLpNorm g q μ ^ ((q : ℝ) / (s : ℝ) * β) *
                eLpNorm (fderiv ℝ g) 2 μ ^ ((1 - (q : ℝ) / (s : ℝ)) * β)) =
              ENNReal.ofReal (Ck ^ β) * (eLpNorm g q μ ^ (1 - β) *
                eLpNorm g q μ ^ ((q : ℝ) / (s : ℝ) * β)) *
                eLpNorm (fderiv ℝ g) 2 μ ^ ((1 - (q : ℝ) / (s : ℝ)) * β) by ring,
            ← ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr hβ1) (by positivity), hθ_eq, hβ_id,
            show 1 - β + (q : ℝ) / (s : ℝ) * β = 1 - (1 - (q : ℝ) / p) by linarith]

/-- **2D whole-space Gagliardo--Nirenberg inequality on any 2D real normed space `(E, μ)`** for
`0 < q ≤ p`, `r = 2`, and Hilbert codomain `F'`. -/
theorem exists_pos_eLpNorm_le_gagliardoNirenberg_dim_two {F' : Type*} [NormedAddCommGroup F']
    [InnerProductSpace ℝ F'] (hdim : finrank ℝ E = 2) {p q : ℝ≥0} (hq : 0 < q) (hqp : q ≤ p) :
    ∃ K : ℝ, 0 < K ∧ ∀ {u : E → F'}, MemSobolevW1 u q 2 μ →
      MemLp u p μ ∧
      eLpNorm u p μ ≤ ENNReal.ofReal K *
        eLpNorm u q μ ^ (1 - gagliardoNirenbergExponent 2 p q 2) *
        eLpNorm (fderiv ℝ u) 2 μ ^ gagliardoNirenbergExponent 2 p q 2 ∧
      (eLpNorm u p μ).toReal ≤ K *
        (eLpNorm u q μ).toReal ^ (1 - gagliardoNirenbergExponent 2 p q 2) *
        (eLpNorm (fderiv ℝ u) 2 μ).toReal ^ gagliardoNirenbergExponent 2 p q 2 := by
  obtain ⟨K, hK, hcpt⟩ :=
    exists_pos_eLpNorm_le_of_hasCompactSupport_dim_two μ (F' := F') hdim hq hqp
  set θ : ℝ := gagliardoNirenbergExponent 2 p q 2
  have hq0 : (0 : ℝ) < q := mod_cast hq
  have hθ_icc : θ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨gagliardoNirenbergExponent_nonneg two_pos hq0 (mod_cast hqp) (by norm_num),
      gagliardoNirenbergExponent_le_one two_pos hq0 (mod_cast hqp) (by norm_num)⟩
  refine ⟨K, hK, fun {u} hu ↦
    memLp_and_toReal_of_eLpNorm_gn_le μ (hq.trans_le hqp) hK.le hθ_icc hu ?_⟩
  have hCpre_nt : ENNReal.ofReal K * eLpNorm u q μ ^ (1 - θ) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hθ_icc.2) hu.memLp.eLpNorm_ne_top)
  rcases le_or_gt (2 : ℝ≥0) q with h2q | hq2
  · have hexp : (finrank ℝ E : ℝ) * (((2 : ℝ≥0) : ℝ)⁻¹ - (q : ℝ)⁻¹) ≤ 1 := by
      have : (0 : ℝ) ≤ (q : ℝ)⁻¹ := by positivity
      rw [hdim]; push_cast; linarith
    refine eLpNorm_le_of_hasCompactSupport_cutoff_annulus μ hCpre_nt hθ_icc.1 (by norm_num) h2q hexp
      hu.contDiff hu.memLp fun g hg hgc hgq ↦ ?_
    exact (hcpt hg hgc).trans (mul_le_mul_left (mul_le_mul_right
      (ENNReal.rpow_le_rpow hgq (sub_nonneg.mpr hθ_icc.2)) _) _)
  · obtain ⟨C₄, hC₄, hcpt4⟩ := exists_pos_eLpNorm_le_of_hasCompactSupport_dim_two μ (F' := F') hdim
      hq (hq2.le.trans (by norm_num : (2 : ℝ≥0) ≤ 4))
    set θ₄ : ℝ := gagliardoNirenbergExponent 2 (4 : ℝ≥0) q 2
    have hθ₄_eq : θ₄ = 1 - (q : ℝ) / 4 := by
      simpa [θ₄] using gagliardoNirenbergExponent_dim_two (p := (4 : ℝ)) (q := q) (by norm_num)
    have hθ₄0 : 0 < θ₄ := by rw [hθ₄_eq]; linarith [show (q : ℝ) < 2 from mod_cast hq2]
    have hθ₄1 : θ₄ ≤ 1 := by rw [hθ₄_eq]; linarith
    have hCs_nt : ENNReal.ofReal C₄ * eLpNorm u q μ ^ (1 - θ₄) ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hθ₄1) hu.memLp.eLpNorm_ne_top)
    exact eLpNorm_le_of_hasCompactSupport_cutoff_young μ hCpre_nt hCs_nt hθ_icc.1 hθ₄0 hθ₄1
      (by norm_num) hq hq2 (by norm_num : (2 : ℝ≥0) < 4) hu.contDiff hu.memLp
      hu.memLp_fderiv.eLpNorm_ne_top
      (fun g hg hgc hgq ↦ (hcpt hg hgc).trans (mul_le_mul_left (mul_le_mul_right
        (ENNReal.rpow_le_rpow hgq (sub_nonneg.mpr hθ_icc.2)) _) _))
      (fun g hg hgc hgq ↦ (hcpt4 hg hgc).trans (mul_le_mul_left (mul_le_mul_right
        (ENNReal.rpow_le_rpow hgq (sub_nonneg.mpr hθ₄1)) _) _))

/-- **Unified whole-space Gagliardo--Nirenberg inequality (`r = 2`, all dimensions `1 ≤ n`)** on
any nontrivial finite-dimensional real normed space `(E, μ)` with Hilbert codomain `F'`. -/
theorem exists_pos_eLpNorm_le_gagliardoNirenberg_two {F' : Type*} [NormedAddCommGroup F']
    [InnerProductSpace ℝ F'] (hn : 1 ≤ finrank ℝ E) {p q : ℝ≥0} (hq : 0 < q) (hqp : q ≤ p)
    (hpr : 2 < finrank ℝ E → (p : ℝ) ≤ sobolevCriticalExponent (finrank ℝ E) 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ {u : E → F'}, MemSobolevW1 u q 2 μ →
      MemLp u p μ ∧
      eLpNorm u p μ ≤ ENNReal.ofReal K *
        eLpNorm u q μ ^ (1 - gagliardoNirenbergExponent (finrank ℝ E) p q 2) *
        eLpNorm (fderiv ℝ u) 2 μ ^ gagliardoNirenbergExponent (finrank ℝ E) p q 2 ∧
      (eLpNorm u p μ).toReal ≤ K *
        (eLpNorm u q μ).toReal ^ (1 - gagliardoNirenbergExponent (finrank ℝ E) p q 2) *
        (eLpNorm (fderiv ℝ u) 2 μ).toReal ^ gagliardoNirenbergExponent (finrank ℝ E) p q 2 := by
  have hcases : finrank ℝ E = 1 ∨ finrank ℝ E = 2 ∨ 2 < finrank ℝ E := by omega
  rcases hcases with h1 | h2 | h3
  · simpa [h1] using exists_pos_eLpNorm_le_gagliardoNirenberg_dim_one μ (F' := F') h1 hq hqp
  · simpa [h2] using exists_pos_eLpNorm_le_gagliardoNirenberg_dim_two μ (F' := F') h2 hq hqp
  · have h2n : ((2 : ℝ≥0) : ℝ) < finrank ℝ E := by exact_mod_cast h3
    have hCpos : 0 < (eLpNormLESNormFDerivOfEqInnerConst μ 2 : ℝ) :=
      mod_cast eLpNormLESNormFDerivOfEqInnerConst_pos μ (by norm_num) h2n
    set θ : ℝ := gagliardoNirenbergExponent (finrank ℝ E) p q 2
    have hKpos : 0 < (eLpNormLESNormFDerivOfEqInnerConst μ 2 : ℝ) ^ θ :=
      Real.rpow_pos_of_pos hCpos θ
    have hq0 : (0 : ℝ) < q := mod_cast hq
    have hqp_real : (q : ℝ) ≤ p := mod_cast hqp
    have hθ_icc : θ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨gagliardoNirenbergExponent_nonneg two_pos hq0 hqp_real fun _ ↦ hqp_real.trans (hpr h3),
        gagliardoNirenbergExponent_le_one two_pos hq0 hqp_real fun _ ↦ hpr h3⟩
    refine ⟨_, hKpos, fun {u} hu ↦
      memLp_and_toReal_of_eLpNorm_gn_le μ (hq.trans_le hqp) hKpos.le hθ_icc hu ?_⟩
    rw [← ENNReal.ofReal_rpow_of_pos hCpos, ENNReal.ofReal_coe_nnreal]
    exact eLpNorm_le_mul_rpow_fderiv_gagliardoNirenberg μ hu.contDiff hu.memLp
      (r := (2 : ℝ≥0)) (by norm_num) h2n hq hqp (hpr h3)

/-- **Unified whole-space scalar Gagliardo--Nirenberg integral inequality (`r = 2`, `1 ≤ n`)** for
`u : E → ℝ` in `MemSobolevW1 u q 2 μ`. -/
theorem exists_pos_integral_abs_rpow_le_gagliardoNirenberg_two (hn : 1 ≤ finrank ℝ E)
    {p q : ℝ≥0} (hq : 0 < q) (hqp : q ≤ p)
    (hpr : 2 < finrank ℝ E → (p : ℝ) ≤ sobolevCriticalExponent (finrank ℝ E) 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : E → ℝ}, MemSobolevW1 u q 2 μ →
      Integrable (fun x ↦ |u x| ^ (p : ℝ)) μ ∧
      ∫ x, |u x| ^ (p : ℝ) ∂μ ≤ C *
        (∫ x, |u x| ^ (q : ℝ) ∂μ) ^
          ((p : ℝ) * (1 - gagliardoNirenbergExponent (finrank ℝ E) p q 2) / (q : ℝ)) *
        (∫ x, ‖fderiv ℝ u x‖ ^ (2 : ℝ) ∂μ) ^
          ((p : ℝ) * gagliardoNirenbergExponent (finrank ℝ E) p q 2 / 2) := by
  obtain ⟨K, hK, hgn⟩ := exists_pos_eLpNorm_le_gagliardoNirenberg_two μ (F' := ℝ) hn hq hqp hpr
  refine ⟨K ^ (p : ℝ), Real.rpow_pos_of_pos hK _, fun {u} hu ↦ ?_⟩
  obtain ⟨hmem_p, -, htoReal⟩ := hgn hu
  simpa using integral_abs_rpow_le_of_toReal_eLpNorm μ hK.le (hq.trans_le hqp) hq two_pos
    hu.contDiff.continuous.aestronglyMeasurable
    (hu.contDiff.continuous_fderiv one_ne_zero).aestronglyMeasurable hmem_p htoReal

/-- 1D whole-space scalar Gagliardo--Nirenberg integral inequality (`finrank ℝ E = 1`, `r = 2`). -/
theorem exists_pos_integral_abs_rpow_le_gagliardoNirenberg_dim_one (hdim : finrank ℝ E = 1)
    {p q : ℝ≥0} (hq : 0 < q) (hqp : q ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : E → ℝ}, MemSobolevW1 u q 2 μ →
      Integrable (fun x ↦ |u x| ^ (p : ℝ)) μ ∧
      ∫ x, |u x| ^ (p : ℝ) ∂μ ≤ C *
        (∫ x, |u x| ^ (q : ℝ) ∂μ) ^
          ((p : ℝ) * (1 - gagliardoNirenbergExponent 1 p q 2) / (q : ℝ)) *
        (∫ x, ‖fderiv ℝ u x‖ ^ (2 : ℝ) ∂μ) ^
          ((p : ℝ) * gagliardoNirenbergExponent 1 p q 2 / 2) := by
  simpa [hdim] using exists_pos_integral_abs_rpow_le_gagliardoNirenberg_two μ (by omega) hq hqp
    (by omega)

/-- 2D whole-space scalar Gagliardo--Nirenberg integral inequality (`finrank ℝ E = 2`, `r = 2`). -/
theorem exists_pos_integral_abs_rpow_le_gagliardoNirenberg_dim_two (hdim : finrank ℝ E = 2)
    {p q : ℝ≥0} (hq : 0 < q) (hqp : q ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : E → ℝ}, MemSobolevW1 u q 2 μ →
      Integrable (fun x ↦ |u x| ^ (p : ℝ)) μ ∧
      ∫ x, |u x| ^ (p : ℝ) ∂μ ≤ C *
        (∫ x, |u x| ^ (q : ℝ) ∂μ) ^
          ((p : ℝ) * (1 - gagliardoNirenbergExponent 2 p q 2) / (q : ℝ)) *
        (∫ x, ‖fderiv ℝ u x‖ ^ (2 : ℝ) ∂μ) ^
          ((p : ℝ) * gagliardoNirenbergExponent 2 p q 2 / 2) := by
  simpa [hdim] using exists_pos_integral_abs_rpow_le_gagliardoNirenberg_two μ (by omega) hq hqp
    (by omega)

end LowDimAndUnified
end MeasureTheory
