module

public import PaperLib.Analysis.HarmonicAnalysis.FourierLocalization
public import PaperLib.MeasureTheory.Geometric.FrostmanLemma

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Frostman Mollifier $L^6$ Duality Estimate in $\mathbb{R}^3$

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module proves the
Frostman mollifier $L^6$ duality estimate in $\mathbb{R}^3$: if $\mu$ is an $s$-Frostman
probability measure on $\mathbb{R}^3$ ($0 < s < 1$, constant $C_F < \infty$), $\rho \ge 1$, and
$F \in \mathcal{S}(\mathbb{R}^3, \mathbb{C})$ has Fourier support in $\overline{B}(0, 4\rho)$, then
$$
  \left\lvert \int_{\mathbb{R}^3} F(x)\, d\mu(x) \right\rvert
  \le C (C_F + 1)^{1/6} \rho^{(3 - s)/6} \lVert F \rVert_{L^6(\mathbb{R}^3)}.
$$

## Main declarations

* `PaperLib.MeasureTheory.exists_frostman_mollifier_integral_le`: the $L^6$ duality bound against an
  $s$-Frostman probability measure for band-limited Schwartz functions in $\mathbb{R}^3$.
-/

public section

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory

open Complex Real FourierTransform
open scoped ENNReal NNReal ContDiff SchwartzMap RealInnerProductSpace

private noncomputable def mollScaleCLE (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℝ} (ha : a ≠ 0) : E ≃L[ℝ] E :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (a • ContinuousLinearMap.id ℝ E)
    (a⁻¹ • ContinuousLinearMap.id ℝ E)
    (by ext x; simp [smul_smul, inv_mul_cancel₀ ha])
    (by ext x; simp [smul_smul, mul_inv_cancel₀ ha])

private lemma mollScaleCLE_apply (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℝ} (ha : a ≠ 0) (x : E) : mollScaleCLE E ha x = a • x := rfl

private lemma mollScaleCLE_symm_apply (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℝ} (ha : a ≠ 0) (x : E) : (mollScaleCLE E ha).symm x = a⁻¹ • x := rfl

private noncomputable def mollifierBump3D : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) where
  rIn := 4
  rOut := 8
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private lemma mollifierCutoff3D_hasCompactSupport :
    HasCompactSupport (fun ξ : EuclideanSpace ℝ (Fin 3) ↦ ((mollifierBump3D ξ : ℝ) : ℂ)) :=
  mollifierBump3D.hasCompactSupport.comp_left Complex.ofReal_zero

private lemma mollifierCutoff3D_contDiff :
    ContDiff ℝ ∞ (fun ξ : EuclideanSpace ℝ (Fin 3) ↦ ((mollifierBump3D ξ : ℝ) : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (mollifierBump3D.contDiff (n := (⊤ : ℕ∞)))

private noncomputable def mollifierCutoff3D : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) :=
  mollifierCutoff3D_hasCompactSupport.toSchwartzMap mollifierCutoff3D_contDiff

private lemma mollifierCutoff3D_apply (ξ : EuclideanSpace ℝ (Fin 3)) :
    mollifierCutoff3D ξ = ((mollifierBump3D ξ : ℝ) : ℂ) := rfl

private lemma mollifierCutoff3D_eq_one {ξ : EuclideanSpace ℝ (Fin 3)} (hξ : ‖ξ‖ ≤ 4) :
    mollifierCutoff3D ξ = 1 := by
  rw [mollifierCutoff3D_apply]
  have hmem : ξ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) mollifierBump3D.rIn := by
    simpa [mollifierBump3D, Metric.mem_closedBall, dist_zero_right] using hξ
  rw [mollifierBump3D.one_of_mem_closedBall hmem, Complex.ofReal_one]

private noncomputable def mollifierKernel3D : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) :=
  𝓕⁻ mollifierCutoff3D

private lemma exists_mollifierKernel3D_quartic_decay :
    ∃ C : ℝ, 0 < C ∧ ∀ z : EuclideanSpace ℝ (Fin 3),
      ‖mollifierKernel3D z‖ ≤ C / (1 + ‖z‖) ^ 4 := by
  obtain ⟨C₀, hC₀⟩ := mollifierKernel3D.decay' 0 0
  obtain ⟨C₄, hC₄⟩ := mollifierKernel3D.decay' 4 0
  refine ⟨max 1 (16 * max C₀ C₄), by positivity, fun z ↦ ?_⟩
  have h0 : ‖mollifierKernel3D z‖ ≤ max C₀ C₄ := by
    have := hC₀ z
    simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this
    exact this.trans (le_max_left _ _)
  have h4 : ‖z‖ ^ 4 * ‖mollifierKernel3D z‖ ≤ max C₀ C₄ := by
    have := hC₄ z
    simp only [norm_iteratedFDeriv_zero] at this
    exact this.trans (le_max_right _ _)
  have hpos : 0 < (1 + ‖z‖) ^ 4 := by positivity
  rw [le_div_iff₀ hpos]
  have hpow : (1 + ‖z‖) ^ 4 ≤ 8 * (1 + ‖z‖ ^ 4) := by
    have h1 : (1 + ‖z‖) ^ 2 ≤ 2 * (1 + ‖z‖ ^ 2) := by nlinarith [sq_nonneg (1 - ‖z‖)]
    have h2 : (1 + ‖z‖ ^ 2) ^ 2 ≤ 2 * (1 + ‖z‖ ^ 4) := by nlinarith [sq_nonneg (1 - ‖z‖ ^ 2)]
    have h3 : (1 + ‖z‖) ^ 4 ≤ (2 * (1 + ‖z‖ ^ 2)) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) h1 2
      simpa [← pow_mul] using this
    linarith
  calc ‖mollifierKernel3D z‖ * (1 + ‖z‖) ^ 4
      ≤ ‖mollifierKernel3D z‖ * (8 * (1 + ‖z‖ ^ 4)) :=
        mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
    _ = 8 * (‖mollifierKernel3D z‖ + ‖z‖ ^ 4 * ‖mollifierKernel3D z‖) := by ring
    _ ≤ 8 * (max C₀ C₄ + max C₀ C₄) := by linarith
    _ = 16 * max C₀ C₄ := by ring
    _ ≤ max 1 (16 * max C₀ C₄) := le_max_right _ _

private lemma det_mollScaleCLE_fin3 {a : ℝ} (ha : a ≠ 0) :
    LinearMap.det (mollScaleCLE (EuclideanSpace ℝ (Fin 3)) ha).toLinearMap = a ^ 3 := by
  have h : (mollScaleCLE (EuclideanSpace ℝ (Fin 3)) ha).toLinearMap = a • LinearMap.id := rfl
  rw [h, LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin]

private lemma adjointCLE_mollScaleCLE_symm {a : ℝ} (ha : a ≠ 0) (z : EuclideanSpace ℝ (Fin 3)) :
    (adjointCLE (mollScaleCLE (EuclideanSpace ℝ (Fin 3)) ha)).symm z = a⁻¹ • z := by
  rw [adjointCLE_symm_apply]
  refine ext_inner_right ℝ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [ContinuousLinearEquiv.coe_coe, mollScaleCLE_symm_apply, inner_smul_left,
    inner_smul_right, conj_trivial]

private lemma frostman_mollifier_pointwise_bound {C_φ : ℝ} (hC_φ : 0 < C_φ)
    (hdec : ∀ z : EuclideanSpace ℝ (Fin 3), ‖mollifierKernel3D z‖ ≤ C_φ / (1 + ‖z‖) ^ 4)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    {C_F : ℝ≥0∞} (hCF_top : C_F ≠ ⊤) (hμ : IsFrostmanMeasure μ s C_F ⊤)
    {ρ : ℝ} (hρ : 1 ≤ ρ) (x : EuclideanSpace ℝ (Fin 3)) :
    ∫⁻ y : EuclideanSpace ℝ (Fin 3),
        ENNReal.ofReal (ρ ^ 3 * ‖mollifierKernel3D (ρ • (y - x))‖) ∂μ ≤
      ENNReal.ofReal (4 * C_φ * (C_F.toReal + 1) * ρ ^ (3 - s)) := by
  have hρ_pos : 0 < ρ := by linarith
  let B₀ : Set (EuclideanSpace ℝ (Fin 3)) := Metric.closedBall x ρ⁻¹
  let A : ℕ → Set (EuclideanSpace ℝ (Fin 3)) := fun j ↦
    Metric.closedBall x ((2 : ℝ) ^ (j + 1) * ρ⁻¹) \ Metric.closedBall x ((2 : ℝ) ^ j * ρ⁻¹)
  have hcover : (Set.univ : Set (EuclideanSpace ℝ (Fin 3))) ⊆ B₀ ∪ ⋃ j : ℕ, A j := by
    intro y _
    by_cases hy : dist y x ≤ ρ⁻¹
    · exact Or.inl hy
    · push Not at hy
      right
      have hex : ∃ k : ℕ, dist y x ≤ (2 : ℝ) ^ k * ρ⁻¹ := by
        obtain ⟨k, hk⟩ := exists_nat_gt (ρ * dist y x)
        refine ⟨k, ?_⟩
        have hpow : (k : ℝ) ≤ (2 : ℝ) ^ k := by
          exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self
        have h1 : dist y x * ρ < (2 : ℝ) ^ k := by linarith
        exact ((le_div_iff₀ hρ_pos).mpr h1.le).trans_eq (div_eq_mul_inv _ _)
      classical
      let k := Nat.find hex
      have hk_spec : dist y x ≤ (2 : ℝ) ^ k * ρ⁻¹ := Nat.find_spec hex
      have hk_pos : 0 < k := by
        by_contra h0
        have hk0 : k = 0 := Nat.eq_zero_of_not_pos h0
        rw [hk0, pow_zero, one_mul] at hk_spec
        linarith
      have hprev : ¬ dist y x ≤ (2 : ℝ) ^ (k - 1) * ρ⁻¹ :=
        Nat.find_min hex (Nat.sub_lt hk_pos zero_lt_one)
      push Not at hprev
      refine Set.mem_iUnion.mpr ⟨k - 1, ?_, ?_⟩
      · simpa [Metric.mem_closedBall, Nat.sub_add_cancel hk_pos] using hk_spec
      · simpa [Metric.mem_closedBall, not_le] using hprev
  have hCF_eq : C_F = ENNReal.ofReal C_F.toReal := (ENNReal.ofReal_toReal hCF_top).symm
  -- Inner ball bound.
  have hB₀ : ∫⁻ y in B₀, ENNReal.ofReal (ρ ^ 3 * ‖mollifierKernel3D (ρ • (y - x))‖) ∂μ ≤
      ENNReal.ofReal (C_φ * C_F.toReal * ρ ^ (3 - s)) := by
    have hpt : ∀ y ∈ B₀, ENNReal.ofReal (ρ ^ 3 * ‖mollifierKernel3D (ρ • (y - x))‖) ≤
        ENNReal.ofReal (C_φ * ρ ^ 3) := fun y _ ↦ by
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 := hdec (ρ • (y - x))
      have hden : (1 : ℝ) ≤ (1 + ‖ρ • (y - x)‖) ^ 4 :=
        one_le_pow₀ (by linarith [norm_nonneg (ρ • (y - x))])
      have h2 : ‖mollifierKernel3D (ρ • (y - x))‖ ≤ C_φ :=
        h1.trans (div_le_self hC_φ.le hden)
      nlinarith [pow_nonneg hρ_pos.le 3]
    calc ∫⁻ y in B₀, ENNReal.ofReal (ρ ^ 3 * ‖mollifierKernel3D (ρ • (y - x))‖) ∂μ
        ≤ ∫⁻ _y in B₀, ENNReal.ofReal (C_φ * ρ ^ 3) ∂μ := setLIntegral_mono_ae'
          (Metric.isClosed_closedBall.measurableSet) (Filter.Eventually.of_forall hpt)
      _ = ENNReal.ofReal (C_φ * ρ ^ 3) * μ B₀ := by
          rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal (C_φ * ρ ^ 3) * (C_F * ENNReal.ofReal ρ⁻¹ ^ s) :=
          mul_le_mul_right (hμ.measure_closedBall_le_of_top x (inv_nonneg.mpr hρ_pos.le)) _
      _ = ENNReal.ofReal (C_φ * C_F.toReal * ρ ^ (3 - s)) := by
          conv_lhs => rw [hCF_eq]
          rw [ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hρ_pos),
            ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [Real.inv_rpow hρ_pos.le, Real.rpow_sub hρ_pos, ← Real.rpow_natCast ρ 3,
            div_eq_mul_inv]
          norm_num
          ring
  -- Annulus j bound.
  have hAj : ∀ j : ℕ,
      ∫⁻ y in A j, ENNReal.ofReal (ρ ^ 3 * ‖mollifierKernel3D (ρ • (y - x))‖) ∂μ ≤
        ENNReal.ofReal (2 * C_φ * C_F.toReal * ρ ^ (3 - s) * ((1 / 8 : ℝ) ^ j)) := fun j ↦ by
    have hA_meas : MeasurableSet (A j) :=
      Metric.isClosed_closedBall.measurableSet.diff Metric.isClosed_closedBall.measurableSet
    have hpt : ∀ y ∈ A j, ENNReal.ofReal (ρ ^ 3 * ‖mollifierKernel3D (ρ • (y - x))‖) ≤
        ENNReal.ofReal (C_φ * ρ ^ 3 / ((2 : ℝ) ^ j) ^ 4) := fun y hy ↦ by
      refine ENNReal.ofReal_le_ofReal ?_
      have hgt : (2 : ℝ) ^ j * ρ⁻¹ < ‖y - x‖ := by
        have hnot := hy.2
        rw [Metric.mem_closedBall, not_le, dist_eq_norm] at hnot
        exact hnot
      have hnorm : (2 : ℝ) ^ j ≤ 1 + ‖ρ • (y - x)‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ_pos]
        have hmul : (2 : ℝ) ^ j < ρ * ‖y - x‖ := by
          have := mul_lt_mul_of_pos_left hgt hρ_pos
          rwa [← mul_assoc, mul_comm ρ ((2 : ℝ) ^ j), mul_assoc, mul_inv_cancel₀ hρ_pos.ne',
            mul_one] at this
        linarith
      have hpow : ((2 : ℝ) ^ j) ^ 4 ≤ (1 + ‖ρ • (y - x)‖) ^ 4 :=
        pow_le_pow_left₀ (by positivity) hnorm 4
      have h1 := (hdec (ρ • (y - x))).trans
        (div_le_div_of_nonneg_left hC_φ.le (by positivity) hpow)
      calc ρ ^ 3 * ‖mollifierKernel3D (ρ • (y - x))‖
          ≤ ρ ^ 3 * (C_φ / ((2 : ℝ) ^ j) ^ 4) :=
            mul_le_mul_of_nonneg_left h1 (pow_nonneg hρ_pos.le 3)
        _ = C_φ * ρ ^ 3 / ((2 : ℝ) ^ j) ^ 4 := by ring
    have hμA : μ (A j) ≤ C_F * ENNReal.ofReal ((2 : ℝ) ^ (j + 1) * ρ⁻¹) ^ s :=
      (measure_mono Set.sdiff_subset).trans
        (hμ.measure_closedBall_le_of_top x (by positivity))
    calc ∫⁻ y in A j, ENNReal.ofReal (ρ ^ 3 * ‖mollifierKernel3D (ρ • (y - x))‖) ∂μ
        ≤ ∫⁻ _y in A j, ENNReal.ofReal (C_φ * ρ ^ 3 / ((2 : ℝ) ^ j) ^ 4) ∂μ :=
          setLIntegral_mono_ae' hA_meas (Filter.Eventually.of_forall hpt)
      _ = ENNReal.ofReal (C_φ * ρ ^ 3 / ((2 : ℝ) ^ j) ^ 4) * μ (A j) := by
          rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal (C_φ * ρ ^ 3 / ((2 : ℝ) ^ j) ^ 4) *
            (C_F * ENNReal.ofReal ((2 : ℝ) ^ (j + 1) * ρ⁻¹) ^ s) :=
          mul_le_mul_right hμA _
      _ ≤ ENNReal.ofReal (2 * C_φ * C_F.toReal * ρ ^ (3 - s) * ((1 / 8 : ℝ) ^ j)) := by
          conv_lhs => rw [hCF_eq]
          rw [ENNReal.ofReal_rpow_of_pos (by positivity),
            ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h2s : (2 : ℝ) ^ s ≤ 2 := by
            calc (2 : ℝ) ^ s ≤ (2 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) hs1.le
              _ = 2 := Real.rpow_one 2
          have h2js : ((2 : ℝ) ^ j) ^ s ≤ (2 : ℝ) ^ j := by
            have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
            calc ((2 : ℝ) ^ j) ^ s ≤ ((2 : ℝ) ^ j) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le hge1 hs1.le
              _ = (2 : ℝ) ^ j := Real.rpow_one _
          have hrpow_split : ((2 : ℝ) ^ (j + 1) * ρ⁻¹) ^ s =
              (2 : ℝ) ^ s * ((2 : ℝ) ^ j) ^ s * ρ ^ (-s) := by
            rw [pow_succ, mul_assoc, Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hρ_pos.le,
              Real.rpow_neg hρ_pos.le]
            ring
          rw [hrpow_split]
          have hfrac : ((2 : ℝ) ^ j) ^ s / ((2 : ℝ) ^ j) ^ 4 ≤ (1 / 8 : ℝ) ^ j := by
            have h1 : ((2 : ℝ) ^ j) ^ s / ((2 : ℝ) ^ j) ^ 4 ≤ (2 : ℝ) ^ j / ((2 : ℝ) ^ j) ^ 4 :=
              div_le_div_of_nonneg_right h2js (by positivity)
            refine h1.trans_eq ?_
            have hpow3 : ((2 : ℝ) ^ j) ^ 4 = (2 : ℝ) ^ j * ((2 : ℝ) ^ 3) ^ j := by
              rw [← pow_mul, ← pow_mul, ← pow_add]
              congr 1; ring
            rw [hpow3, div_mul_eq_div_div, div_self (by positivity), one_div, ← inv_pow]
            norm_num
          have hρ_split : ρ ^ 3 * ρ ^ (-s) = ρ ^ (3 - s) := by
            rw [← Real.rpow_natCast ρ 3, ← Real.rpow_add hρ_pos, sub_eq_add_neg]
            norm_num
          have hrew : C_φ * ρ ^ 3 / ((2 : ℝ) ^ j) ^ 4 *
              (C_F.toReal * ((2 : ℝ) ^ s * ((2 : ℝ) ^ j) ^ s * ρ ^ (-s))) =
              C_φ * C_F.toReal * ρ ^ (3 - s) * (2 : ℝ) ^ s *
                (((2 : ℝ) ^ j) ^ s / ((2 : ℝ) ^ j) ^ 4) := by
            rw [← hρ_split]; ring
          rw [hrew]
          have hnn : 0 ≤ C_φ * C_F.toReal * ρ ^ (3 - s) := by positivity
          calc C_φ * C_F.toReal * ρ ^ (3 - s) * (2 : ℝ) ^ s *
                (((2 : ℝ) ^ j) ^ s / ((2 : ℝ) ^ j) ^ 4)
              ≤ C_φ * C_F.toReal * ρ ^ (3 - s) * 2 * ((1 / 8 : ℝ) ^ j) := by
                refine mul_le_mul (mul_le_mul_of_nonneg_left h2s hnn) hfrac (by positivity)
                  (by positivity)
            _ = 2 * C_φ * C_F.toReal * ρ ^ (3 - s) * ((1 / 8 : ℝ) ^ j) := by ring
  -- Sum inner ball and dyadic annuli.
  have hgeom : ∑' j : ℕ, ENNReal.ofReal ((1 / 8 : ℝ) ^ j) = ENNReal.ofReal (8 / 7) := by
    have hs : Summable (fun j : ℕ ↦ (1 / 8 : ℝ) ^ j) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by positivity) hs,
      tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have hsum_A : ∫⁻ y in ⋃ j : ℕ, A j,
        ENNReal.ofReal (ρ ^ 3 * ‖mollifierKernel3D (ρ • (y - x))‖) ∂μ ≤
      ENNReal.ofReal (2 * C_φ * C_F.toReal * ρ ^ (3 - s) * (8 / 7)) := by
    calc ∫⁻ y in ⋃ j : ℕ, A j,
          ENNReal.ofReal (ρ ^ 3 * ‖mollifierKernel3D (ρ • (y - x))‖) ∂μ
        ≤ ∑' j : ℕ, ∫⁻ y in A j,
            ENNReal.ofReal (ρ ^ 3 * ‖mollifierKernel3D (ρ • (y - x))‖) ∂μ :=
          lintegral_iUnion_le _ _
      _ ≤ ∑' j : ℕ, ENNReal.ofReal (2 * C_φ * C_F.toReal * ρ ^ (3 - s) * ((1 / 8 : ℝ) ^ j)) :=
          tsum_le_tsum hAj
      _ = ENNReal.ofReal (2 * C_φ * C_F.toReal * ρ ^ (3 - s)) *
            ∑' j : ℕ, ENNReal.ofReal ((1 / 8 : ℝ) ^ j) := by
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun j ↦ ?_
          rw [ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal (2 * C_φ * C_F.toReal * ρ ^ (3 - s) * (8 / 7)) := by
          rw [hgeom, ← ENNReal.ofReal_mul (by positivity)]
  calc ∫⁻ y, ENNReal.ofReal (ρ ^ 3 * ‖mollifierKernel3D (ρ • (y - x))‖) ∂μ
      = ∫⁻ y in Set.univ, ENNReal.ofReal (ρ ^ 3 * ‖mollifierKernel3D (ρ • (y - x))‖) ∂μ := by
        simp
    _ ≤ ∫⁻ y in B₀ ∪ ⋃ j : ℕ, A j,
          ENNReal.ofReal (ρ ^ 3 * ‖mollifierKernel3D (ρ • (y - x))‖) ∂μ :=
        lintegral_mono_set hcover
    _ ≤ (∫⁻ y in B₀, ENNReal.ofReal (ρ ^ 3 * ‖mollifierKernel3D (ρ • (y - x))‖) ∂μ) +
          (∫⁻ y in ⋃ j : ℕ, A j,
            ENNReal.ofReal (ρ ^ 3 * ‖mollifierKernel3D (ρ • (y - x))‖) ∂μ) :=
        lintegral_union_le _ _ _
    _ ≤ ENNReal.ofReal (C_φ * C_F.toReal * ρ ^ (3 - s)) +
          ENNReal.ofReal (2 * C_φ * C_F.toReal * ρ ^ (3 - s) * (8 / 7)) :=
        add_le_add hB₀ hsum_A
    _ = ENNReal.ofReal (C_φ * C_F.toReal * ρ ^ (3 - s) * (23 / 7)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring
    _ ≤ ENNReal.ofReal (4 * C_φ * (C_F.toReal + 1) * ρ ^ (3 - s)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hnn : 0 ≤ C_φ * ρ ^ (3 - s) := by positivity
        nlinarith [ENNReal.toReal_nonneg (a := C_F)]

/-- Frostman mollifier $L^6$ duality estimate in $\mathbb{R}^3$: for any $s$-Frostman probability
measure $\mu$ with $0 < s < 1$, any frequency scale $\rho \ge 1$, and any Schwartz function $F$
whose Fourier support lies in $\overline{B}(0, 4\rho)$,
$\lvert \int F \, d\mu \rvert \le C (C_F + 1)^{1/6} \rho^{(3-s)/6} \lVert F \rVert_{L^6}$. -/
theorem exists_frostman_mollifier_integral_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {s : ℝ} (_hs0 : 0 < s) (_hs1 : s < 1)
      (μ : Measure (EuclideanSpace ℝ (Fin 3))) [IsProbabilityMeasure μ]
      {C_F : ℝ≥0∞}, C_F ≠ ⊤ → IsFrostmanMeasure μ s C_F ⊤ →
      ∀ {ρ : ℝ}, 1 ≤ ρ →
      ∀ F : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ),
        tsupport (𝓕 (F : EuclideanSpace ℝ (Fin 3) → ℂ)) ⊆ Metric.closedBall 0 (4 * ρ) →
        ‖∫ x, F x ∂μ‖ ≤
          C * (C_F.toReal + 1) ^ (1 / (6 : ℝ)) * ρ ^ ((3 - s) / 6) *
            (eLpNorm (F : EuclideanSpace ℝ (Fin 3) → ℂ) 6 volume).toReal := by
  obtain ⟨C_φ, hC_φ, hdec⟩ := exists_mollifierKernel3D_quartic_decay
  let M₁ : ℝ := max 1 (∫ z : EuclideanSpace ℝ (Fin 3), ‖mollifierKernel3D z‖)
  have hM₁_pos : 0 < M₁ := by positivity
  let C : ℝ := (4 * C_φ) ^ (1 / (6 : ℝ)) * M₁ ^ (5 / (6 : ℝ))
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun {s} hs0 hs1 μ _ {C_F} hCF_top hμ {ρ} hρ F hsupp ↦ ?_⟩
  have hρ_pos : 0 < ρ := by linarith
  let L_ρ := mollScaleCLE (EuclideanSpace ℝ (Fin 3)) (inv_ne_zero hρ_pos.ne')
  let Φ_ρ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) := schwartzAffine L_ρ 0 mollifierCutoff3D
  let φ_ρ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) := 𝓕⁻ Φ_ρ
  -- Step 1: F = schwartzFreqMult Φ_ρ F = φ_ρ ⋆ F.
  have hmult : schwartzFreqMult Φ_ρ F = F := by
    refine schwartzFreqMult_eq_self_of_eq_one_on_tsupport fun ξ hξ ↦ ?_
    have hξ_le : ‖ξ‖ ≤ 4 * ρ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hsupp hξ
    rw [schwartzAffine_apply, add_zero, mollScaleCLE_apply]
    refine mollifierCutoff3D_eq_one ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρ_pos)]
    exact (inv_mul_le_iff₀ hρ_pos).mpr (by linarith)
  have hF_rep : ∀ y : EuclideanSpace ℝ (Fin 3),
      F y = ∫ x : EuclideanSpace ℝ (Fin 3), φ_ρ (y - x) * F x := fun y ↦ by
    have h1 := congr_arg (fun G : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) ↦ G y) hmult.symm
    exact h1.trans (schwartzFreqMult_apply Φ_ρ F y)
  -- Step 2: Pointwise scaling identity for ‖φ_ρ z‖.
  have hφ_norm : ∀ z : EuclideanSpace ℝ (Fin 3),
      ‖φ_ρ z‖ = ρ ^ 3 * ‖mollifierKernel3D (ρ • z)‖ := fun z ↦ by
    change ‖(𝓕⁻ (schwartzAffine L_ρ 0 mollifierCutoff3D) :
      𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) z‖ = _
    rw [SchwartzMap.fourierInv_coe]
    change ‖𝓕⁻ (fun ξ ↦ (mollifierCutoff3D : _ → ℂ) (L_ρ ξ + 0)) z‖ = _
    rw [fourierInv_affine_apply L_ρ 0 (mollifierCutoff3D : _ → ℂ) z,
      det_mollScaleCLE_fin3, adjointCLE_mollScaleCLE_symm, inv_inv, norm_smul, Circle.norm_smul,
      Real.norm_eq_abs]
    simp only [inv_pow, abs_inv, inv_inv, abs_of_pos (by positivity : 0 < ρ ^ 3),
      ← SchwartzMap.fourierInv_coe]
    rfl
  -- Step 3: Define mollified measure μ_ρ(x) = ∫ y, φ_ρ (y - x) ∂μ and apply Fubini.
  let μ_ρ : EuclideanSpace ℝ (Fin 3) → ℂ := fun x ↦ ∫ y, φ_ρ (y - x) ∂μ
  have hprod_int : Integrable (Function.uncurry fun (y x : EuclideanSpace ℝ (Fin 3)) ↦
      φ_ρ (y - x) * F x) (μ.prod volume) := by
    have hcont : Continuous (Function.uncurry fun (y x : EuclideanSpace ℝ (Fin 3)) ↦
        φ_ρ (y - x) * F x) := by fun_prop
    obtain ⟨Mφ, hMφ⟩ := φ_ρ.decay' 0 0
    have hMφ_bound : ∀ z, ‖φ_ρ z‖ ≤ Mφ := fun z ↦ by
      have := hMφ z
      simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this
      exact this
    have hdom : Integrable (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        (1 : ℝ) * (Mφ * ‖F p.2‖)) (μ.prod volume) :=
      (integrable_const (1 : ℝ)).mul_prod (F.integrable.norm.const_mul Mφ)
    refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun ⟨y, x⟩ ↦ ?_)
    simp only [Function.uncurry_apply_pair, one_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (hMφ_bound (y - x)) (norm_nonneg _)
  have hfubini : ∫ y, F y ∂μ = ∫ x, μ_ρ x * F x := by
    calc ∫ y, F y ∂μ
        = ∫ y, (∫ x, φ_ρ (y - x) * F x) ∂μ :=
          integral_congr_ae (Filter.Eventually.of_forall hF_rep)
      _ = ∫ x, ∫ y, φ_ρ (y - x) * F x ∂μ := integral_integral_swap hprod_int
      _ = ∫ x, μ_ρ x * F x :=
          integral_congr_ae (Filter.Eventually.of_forall fun x ↦ integral_mul_const _ _)
  -- Step 4: L¹ and L^∞ bounds on μ_ρ.
  have hμρ_meas : AEStronglyMeasurable μ_ρ volume := by
    have hcont : Continuous (Function.uncurry fun (x y : EuclideanSpace ℝ (Fin 3)) ↦
        φ_ρ (y - x)) := by fun_prop
    exact hcont.aestronglyMeasurable.integral_prod_right'
  have hL1 : ∫⁻ x, ‖μ_ρ x‖ₑ ≤ ENNReal.ofReal M₁ := by
    have hmeas_e : AEMeasurable (Function.uncurry fun (x y : EuclideanSpace ℝ (Fin 3)) ↦
        ‖φ_ρ (y - x)‖ₑ) (volume.prod μ) := by
      have hcont : Continuous (Function.uncurry fun (x y : EuclideanSpace ℝ (Fin 3)) ↦
          φ_ρ (y - x)) := by fun_prop
      exact hcont.aestronglyMeasurable.eNorm
    calc ∫⁻ x, ‖μ_ρ x‖ₑ
        ≤ ∫⁻ x, ∫⁻ y, ‖φ_ρ (y - x)‖ₑ ∂μ :=
          lintegral_mono fun x ↦ eNorm_integral_le_lintegral_eNorm _
      _ = ∫⁻ y, (∫⁻ x, ‖φ_ρ (y - x)‖ₑ) ∂μ := lintegral_lintegral_swap hmeas_e
      _ = ∫⁻ _y, (∫⁻ z, ‖φ_ρ z‖ₑ) ∂μ := by
          refine lintegral_congr fun y ↦ ?_
          exact lintegral_sub_left_eq_self (fun z ↦ ‖φ_ρ z‖ₑ) y
      _ = ∫⁻ z, ‖φ_ρ z‖ₑ := by simp [lintegral_const]
      _ = ENNReal.ofReal (∫ z, ‖φ_ρ z‖) :=
          (ofReal_integral_norm_eq_lintegral_eNorm φ_ρ.integrable).symm
      _ = ENNReal.ofReal (∫ z, ‖mollifierKernel3D z‖) := by
          congr 1
          exact integral_norm_fourierInv_schwartzAffine L_ρ 0 mollifierCutoff3D
      _ ≤ ENNReal.ofReal M₁ := ENNReal.ofReal_le_ofReal (le_max_right 1 _)
  let M_inf : ℝ := 4 * C_φ * (C_F.toReal + 1) * ρ ^ (3 - s)
  have hM_inf_pos : 0 < M_inf := by
    have : 0 ≤ C_F.toReal := ENNReal.toReal_nonneg
    positivity
  have hLinf : ∀ x : EuclideanSpace ℝ (Fin 3), ‖μ_ρ x‖ₑ ≤ ENNReal.ofReal M_inf := fun x ↦ by
    calc ‖μ_ρ x‖ₑ
        ≤ ∫⁻ y, ‖φ_ρ (y - x)‖ₑ ∂μ := eNorm_integral_le_lintegral_eNorm _
      _ = ∫⁻ y, ENNReal.ofReal (ρ ^ 3 * ‖mollifierKernel3D (ρ • (y - x))‖) ∂μ := by
          refine lintegral_congr fun y ↦ ?_
          rw [← hφ_norm (y - x), eNorm_eq_nnNorm, ENNReal.ofReal_eq_coe_nnreal (norm_nonneg _)]
          rfl
      _ ≤ ENNReal.ofReal M_inf :=
          frostman_mollifier_pointwise_bound hC_φ hdec hs0 hs1 μ hCF_top hμ hρ x
  -- Step 5: Interpolate L^{6/5} from L^1 and L^∞.
  have hL65 : (∫⁻ x, ‖μ_ρ x‖ₑ ^ ((6 : ℝ) / 5)) ^ ((5 : ℝ) / 6) ≤
      ENNReal.ofReal (C * (C_F.toReal + 1) ^ (1 / (6 : ℝ)) * ρ ^ ((3 - s) / 6)) := by
    have hpow : ∫⁻ x, ‖μ_ρ x‖ₑ ^ ((6 : ℝ) / 5) ≤
        ENNReal.ofReal M_inf ^ ((1 : ℝ) / 5) * ENNReal.ofReal M₁ := by
      calc ∫⁻ x, ‖μ_ρ x‖ₑ ^ ((6 : ℝ) / 5)
          = ∫⁻ x, ‖μ_ρ x‖ₑ ^ ((1 : ℝ) / 5) * ‖μ_ρ x‖ₑ := by
            refine lintegral_congr fun x ↦ ?_
            conv_rhs => arg 2; rw [← ENNReal.rpow_one ‖μ_ρ x‖ₑ]
            rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
            norm_num
        _ ≤ ∫⁻ x, ENNReal.ofReal M_inf ^ ((1 : ℝ) / 5) * ‖μ_ρ x‖ₑ :=
            lintegral_mono fun x ↦
              mul_le_mul_left (ENNReal.rpow_le_rpow (hLinf x) (by norm_num)) _
        _ = ENNReal.ofReal M_inf ^ ((1 : ℝ) / 5) * ∫⁻ x, ‖μ_ρ x‖ₑ :=
            lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
              ENNReal.ofReal_ne_top)
        _ ≤ ENNReal.ofReal M_inf ^ ((1 : ℝ) / 5) * ENNReal.ofReal M₁ :=
            mul_le_mul_right hL1 _
    calc (∫⁻ x, ‖μ_ρ x‖ₑ ^ ((6 : ℝ) / 5)) ^ ((5 : ℝ) / 6)
        ≤ (ENNReal.ofReal M_inf ^ ((1 : ℝ) / 5) * ENNReal.ofReal M₁) ^ ((5 : ℝ) / 6) :=
          ENNReal.rpow_le_rpow hpow (by norm_num)
      _ = ENNReal.ofReal M_inf ^ ((1 : ℝ) / 6) * ENNReal.ofReal M₁ ^ ((5 : ℝ) / 6) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
          norm_num
      _ = ENNReal.ofReal (M_inf ^ ((1 : ℝ) / 6) * M₁ ^ ((5 : ℝ) / 6)) := by
          rw [ENNReal.ofReal_rpow_of_pos hM_inf_pos, ENNReal.ofReal_rpow_of_pos hM₁_pos,
            ← ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal (C * (C_F.toReal + 1) ^ (1 / (6 : ℝ)) * ρ ^ ((3 - s) / 6)) := by
          congr 1
          have h1 : 0 ≤ C_F.toReal + 1 := by linarith [ENNReal.toReal_nonneg (a := C_F)]
          have hM_split : M_inf ^ (1 / (6 : ℝ)) =
              (4 * C_φ) ^ (1 / (6 : ℝ)) * (C_F.toReal + 1) ^ (1 / (6 : ℝ)) *
                ρ ^ ((3 - s) / 6) := by
            simp only [M_inf]
            rw [Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow (by positivity) h1, ← Real.rpow_mul hρ_pos.le]
            congr 1; congr 1; ring
          rw [hM_split]
          simp only [C]; ring
  -- Step 6: Hölder (6, 6/5) on ∫ μ_ρ * F.
  have hconj : Real.HolderConjugate (6 : ℝ) ((6 : ℝ) / 5) := by
    rw [Real.holderConjugate_iff]
    constructor <;> norm_num
  have hF_eLp : (∫⁻ x, ‖F x‖ₑ ^ (6 : ℝ)) ^ (1 / (6 : ℝ)) =
      eLpNorm (F : EuclideanSpace ℝ (Fin 3) → ℂ) 6 volume := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)]
    · simp only [ENNReal.toReal_ofNat]
    · exact F.continuous.aestronglyMeasurable
  have hF_ne_top : eLpNorm (F : EuclideanSpace ℝ (Fin 3) → ℂ) 6 volume ≠ ⊤ :=
    (F.memLp 6 (by norm_num) volume).eLpNorm_lt_top.ne
  have hholder : ‖∫ x, F x ∂μ‖ₑ ≤
      eLpNorm (F : EuclideanSpace ℝ (Fin 3) → ℂ) 6 volume *
        ENNReal.ofReal (C * (C_F.toReal + 1) ^ (1 / (6 : ℝ)) * ρ ^ ((3 - s) / 6)) := by
    calc ‖∫ x, F x ∂μ‖ₑ
        = ‖∫ x, μ_ρ x * F x‖ₑ := by rw [hfubini]
      _ ≤ ∫⁻ x, ‖μ_ρ x * F x‖ₑ := eNorm_integral_le_lintegral_eNorm _
      _ = ∫⁻ x, ‖F x‖ₑ * ‖μ_ρ x‖ₑ := by
          refine lintegral_congr fun x ↦ ?_
          rw [eNorm_mul, mul_comm]
      _ ≤ (∫⁻ x, ‖F x‖ₑ ^ (6 : ℝ)) ^ (1 / (6 : ℝ)) *
            (∫⁻ x, ‖μ_ρ x‖ₑ ^ ((6 : ℝ) / 5)) ^ (1 / ((6 : ℝ) / 5)) :=
          ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj
            F.continuous.aestronglyMeasurable.eNorm hμρ_meas.eNorm
      _ = eLpNorm (F : EuclideanSpace ℝ (Fin 3) → ℂ) 6 volume *
            (∫⁻ x, ‖μ_ρ x‖ₑ ^ ((6 : ℝ) / 5)) ^ ((5 : ℝ) / 6) := by
          rw [hF_eLp]
          congr 2
          norm_num
      _ ≤ eLpNorm (F : EuclideanSpace ℝ (Fin 3) → ℂ) 6 volume *
            ENNReal.ofReal (C * (C_F.toReal + 1) ^ (1 / (6 : ℝ)) * ρ ^ ((3 - s) / 6)) :=
          mul_le_mul_right hL65 _
  have hrhs_nn : 0 ≤ C * (C_F.toReal + 1) ^ (1 / (6 : ℝ)) * ρ ^ ((3 - s) / 6) := by
    have : 0 ≤ C_F.toReal := ENNReal.toReal_nonneg
    positivity
  have htoReal := ENNReal.toReal_mono (ENNReal.mul_ne_top hF_ne_top ENNReal.ofReal_ne_top) hholder
  rw [toReal_eNorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal hrhs_nn, mul_comm] at htoReal
  linarith

end PaperLib.MeasureTheory
