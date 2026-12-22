module

public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.Pseudodifferential.Quantization

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Calculus.BumpFunction.LatticePartition
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.InnerProductSpace.CotlarStein
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Function.Lp.InfiniteSum
import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Adjoint
import TauCeti.Topology.Algebra.InfiniteSum.PiProd

/-!
# Quantitative Calderón–Vaillancourt Bounds and Unitary Dilation Scaling

Quantitative `L²` operator-norm bounds for the Calderón–Vaillancourt theorem on `S^0_{0,0}`,
together with unitary dilation rescaling to symbols whose spatial derivatives grow like `λ^p` and
whose frequency derivatives decay like `λ^{-p}`.

## Main declarations

* `TauCeti.exists_quantize_S00_Lp_bound`: quantitative `S^0_{0,0}` Calderón–Vaillancourt bound
  `‖Op(a)‖ ≤ K_n * Ca` with `K_n` independent of the symbol and derivative bound `Ca`.
* `TauCeti.exists_quantize_scaled_Lp_bound`: unitary-dilation rescaled Calderón–Vaillancourt bound
  for symbols with `‖D_x^p b‖ ≤ M λ^p` and `‖D_ξ^p b‖ ≤ M λ^{-p}`.
* `TauCeti.eq_of_toLp_ae_eq`, `TauCeti.opNorm_le_of_inner_toLp`: density helpers on `L²`.
-/

public section

open scoped SchwartzMap FourierTransform RealInnerProductSpace InnerProductSpace ENNReal NNReal
  ContDiff
open MeasureTheory Real Finset ContinuousLinearMap Metric

noncomputable section

namespace TauCeti

section LatticeEstimates

private def cellVolume (n : ℕ) : ℝ≥0 := (volume (closedBall (0 : CoordinateSpace n) √n)).toNNReal

private lemma volume_closedBall_eq_cellVolume {n : ℕ} (c : CoordinateSpace n) :
    volume (closedBall c √n) = cellVolume n := by
  rw [cellVolume, Measure.addHaar_closedBall_center, ENNReal.coe_toNNReal
    measure_closedBall_lt_top.ne]

private lemma inv_one_add_norm_pow_le {n : ℕ} {x y : CoordinateSpace n} {j j' : Fin n → ℤ}
    (hx : x ∈ closedBall (latticePoint j) √n) (hy : y ∈ closedBall (latticePoint j') √n) :
    ((1 + ‖x - y‖) ^ (4 * n))⁻¹ ≤ (1 + 2 * √n) ^ (4 * n) * latticeWeight (j - j') ^ 2 := by
  set d := j - j'
  have hd : 1 + ‖latticePoint d‖ ≤ (1 + 2 * √n) * (1 + ‖x - y‖) := by
    rw [mem_closedBall, dist_eq_norm] at hx hy
    have h := norm_add₃_le (a := x - y) (b := -(x - latticePoint j)) (c := y - latticePoint j')
    rw [norm_neg, ← sub_eq_add_neg, show (x - y) - (x - latticePoint j) + (y - latticePoint j') =
      latticePoint d by rw [latticePoint_sub]; abel] at h
    nlinarith [norm_nonneg (x - y), Real.sqrt_nonneg n]
  have hprod : ∏ i, (1 + |(d i : ℝ)|) ^ 4 ≤ (1 + ‖latticePoint d‖) ^ (4 * n) := by
    rw [pow_mul, ← Fin.prod_const]; exact prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ by
      gcongr; simpa using PiLp.norm_apply_le (latticePoint d) i
  have hpos : 0 < ∏ i, (1 + |(d i : ℝ)|) ^ 4 := prod_pos fun _ _ ↦ by positivity
  rw [show latticeWeight d ^ 2 = (∏ i, (1 + |(d i : ℝ)|) ^ 4)⁻¹ by
    rw [latticeWeight_def, ← prod_pow, ← prod_inv_distrib]
    exact prod_congr rfl fun _ _ ↦ by rw [inv_pow, ← pow_mul]]
  exact (show ((1 + ‖x - y‖) ^ (4 * n))⁻¹ =
      (1 + 2 * √n) ^ (4 * n) * (((1 + 2 * √n) * (1 + ‖x - y‖)) ^ (4 * n))⁻¹ by
    rw [mul_pow, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]).le.trans
    (by gcongr; exact hprod.trans (by gcongr))

private lemma ae_lintegral_enorm_le_of_cell {n : ℕ} {Y Z : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {K : CoordinateSpace n → CoordinateSpace n → Y →L[ℂ] Z} {c : ℝ≥0} {j k : Fin n → ℤ}
    (hsupp : ∀ x y, K x y ≠ 0 →
      x ∈ closedBall (latticePoint j) √n ∧ y ∈ closedBall (latticePoint k) √n)
    (hc : ∀ x y, ‖K x y‖ ≤ c) :
    (∀ᵐ x ∂volume, ∫⁻ y, ‖K x y‖ₑ ≤ ↑(c * cellVolume n)) ∧
      ∀ᵐ y ∂volume, ∫⁻ x, ‖K x y‖ₑ ≤ ↑(c * cellVolume n) := by
  have h (x y : CoordinateSpace n) : ‖K x y‖ₑ ≤ (closedBall (latticePoint j) √n).indicator
      (fun _ ↦ (closedBall (latticePoint k) √n).indicator (fun _ ↦ (c : ℝ≥0∞)) y) x := by
    by_cases hK : K x y = 0
    · rw [hK, eNorm_eq_nnNorm, nnNorm_zero, ENNReal.coe_zero]; exact zero_le
    obtain ⟨hx, hy⟩ := hsupp x y hK; simpa [hx, hy, eNorm_le_coe, ← NNReal.coe_le_coe] using hc x y
  exact ⟨.of_forall fun x ↦ (lintegral_enorm_row_le_of_le_indicator measurableSet_closedBall h x)
      |>.trans_eq (by rw [volume_closedBall_eq_cellVolume, ENNReal.coe_mul]),
    .of_forall fun y ↦ (lintegral_enorm_column_le_of_le_indicator measurableSet_closedBall h y)
      |>.trans_eq (by rw [volume_closedBall_eq_cellVolume, ENNReal.coe_mul])⟩

private def pieceConst (n : ℕ) (Cχ C : ℝ) : ℝ :=
  2 ^ (4 * n) * (4 ^ (4 * n) * (2 ^ (4 * n) * (Cχ * Cχ) * (C * C)) * cellVolume n) *
    ((1 + 2 * √n) ^ (4 * n) * 16 ^ n)

private lemma norm_cutoff_smul_fourier_cutoff_bilinear_le {n : ℕ} {F G U : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup U] [NormedSpace ℂ U] (B : F →L[ℝ] G →L[ℝ] U) (hB : ‖B‖ ≤ 1)
    {f : CoordinateSpace n → F} {g : CoordinateSpace n → G}
    (hf : ContDiff ℝ (4 * n) f) (hg : ContDiff ℝ (4 * n) g) {Cχ C : ℝ}
    (hχ : ∀ p ≤ 4 * n, ∀ x, ‖iteratedFDeriv ℝ p (latticeBump n) x‖ ≤ Cχ)
    (hfC : ∀ p ≤ 4 * n, ∀ x, ‖iteratedFDeriv ℝ p f x‖ ≤ C)
    (hgC : ∀ p ≤ 4 * n, ∀ x, ‖iteratedFDeriv ℝ p g x‖ ≤ C) (j j' k k' : Fin n → ℤ)
    {x y w : CoordinateSpace n} (hw : ‖w‖ = ‖x - y‖) :
    ‖((latticeBump n (x - latticePoint k) * latticeBump n (y - latticePoint k') : ℝ) : ℂ) •
      𝓕 (fun z ↦ (latticeBump n (z - latticePoint j) * latticeBump n (z - latticePoint j')) •
        B (f z) (g z)) w‖ ≤
      pieceConst n Cχ C * (latticeWeight (j - j') * latticeWeight (k - k')) ^ 2 := by
  rw [norm_smul, Complex.norm_real]
  have hPC : 0 ≤ pieceConst n Cχ C := by
    dsimp only [pieceConst]; have := mul_self_nonneg Cχ; have := mul_self_nonneg C; positivity
  have hRHS := mul_nonneg hPC (sq_nonneg (latticeWeight (j - j') * latticeWeight (k - k')))
  by_cases hc : latticeBump n (x - latticePoint k) * latticeBump n (y - latticePoint k') = 0
  · simpa [hc] using hRHS
  by_cases hj : ∀ i, |(j - j') i| ≤ 1
  · have hχ' (c p) (hp : p ≤ 4 * n) (z : CoordinateSpace n) :
        ‖iteratedFDeriv ℝ p (fun u ↦ latticeBump n (u - c)) z‖ ≤ Cχ := by
      rw [iteratedFDeriv_comp_sub]; exact hχ p hp _
    have hc1 (c : CoordinateSpace n) : ContDiff ℝ (4 * n) fun u ↦ latticeBump n (u - c) :=
      contDiff_latticeBump.comp (contDiff_id.sub contDiff_const)
    have hφ' (p) (hp : p ≤ 4 * n) (z : CoordinateSpace n) : ‖iteratedFDeriv ℝ p
        (fun u ↦ latticeBump n (u - latticePoint j) * latticeBump n (u - latticePoint j')) z‖ ≤
          2 ^ (4 * n) * (Cχ * Cχ) := by
      simpa only [mul_apply', Function.comp_def, id] using
        ((mul ℝ ℝ).norm_iteratedFDeriv_le_two_pow_mul_of_bilinear (opNorm_mul_le ℝ ℝ)
          (hc1 _) (hc1 _) (fun q hq ↦ hχ' _ q hq z) (fun q hq ↦ hχ' _ q hq z) hp).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hp) (mul_self_nonneg Cχ))
    have hsmul (p) (hp : p ≤ 4 * n) (z : CoordinateSpace n) :
        ‖iteratedFDeriv ℝ p (fun u ↦ (latticeBump n (u - latticePoint j) *
          latticeBump n (u - latticePoint j')) • B (f u) (g u)) z‖ ≤
            4 ^ (4 * n) * (2 ^ (4 * n) * (Cχ * Cχ) * (C * C)) := by
      have h := (lsmul ℝ ℝ).norm_iteratedFDeriv_le_two_pow_mul_of_bilinear opNorm_lsmul_le
        ((hc1 _).mul (hc1 _)) ((B.contDiff.comp hf).clm_apply hg)
        (fun q hq ↦ hφ' q hq z)
        (fun q hq ↦ (B.norm_iteratedFDeriv_le_two_pow_mul_of_bilinear hB hf hg
          (fun r hr ↦ hfC r hr z) (fun r hr ↦ hgC r hr z) hq).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hq) (mul_self_nonneg C))) hp
      simp only [lsmul_apply] at h; have := mul_self_nonneg Cχ; have := mul_self_nonneg C
      exact h.trans ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hp)
        (by positivity)).trans_eq (by rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; ring))
    have hF := one_add_norm_pow_mul_norm_fourier_le_of_tsupport_subset
      (((hc1 _).mul (hc1 _)).smul ((B.contDiff.comp hf).clm_apply hg))
      measure_closedBall_lt_top.ne (closure_minimal (fun _ hz ↦
        mem_closedBall_of_latticeBump_sub_ne_zero (left_ne_zero_of_mul (left_ne_zero_of_smul hz)))
        isClosed_closedBall) hsmul w
    rw [Measure.real, volume_closedBall_eq_cellVolume, ENNReal.coe_toReal, hw, mul_comm,
      ← le_mul_inv_iff₀ (by positivity : (0 : ℝ) < (1 + ‖x - y‖) ^ (4 * n))] at hF
    have h1 : 1 ≤ 16 ^ n * latticeWeight (j - j') ^ 2 := by
      have hle : (16 : ℝ)⁻¹ ^ n ≤ latticeWeight (j - j') ^ 2 := by
        rw [latticeWeight_def, ← prod_pow, ← Fin.prod_const]
        refine prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ ?_
        have : |((j - j') i : ℝ)| ≤ 1 := by exact_mod_cast hj i
        rw [inv_pow, ← pow_mul]
        exact (show (16 : ℝ)⁻¹ = (2 ^ (2 * 2))⁻¹ by norm_num).le.trans (by gcongr; linarith)
      rw [inv_pow] at hle
      exact (mul_inv_cancel₀ (by positivity : (16 : ℝ) ^ n ≠ 0)).symm.le.trans (by gcongr)
    set K := 2 ^ (4 * n) * (4 ^ (4 * n) * (2 ^ (4 * n) * (Cχ * Cχ) * (C * C)) * cellVolume n)
    have hK0 : 0 ≤ K := by have := mul_self_nonneg Cχ; have := mul_self_nonneg C; positivity
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_latticeBump_mul_le _ _)).trans
      ((hF.trans (mul_le_mul_of_nonneg_left (inv_one_add_norm_pow_le
        (mem_closedBall_of_latticeBump_sub_ne_zero (left_ne_zero_of_mul hc))
        (mem_closedBall_of_latticeBump_sub_ne_zero (right_ne_zero_of_mul hc))) hK0)).trans
        ((le_mul_of_one_le_right (by positivity) h1).trans_eq (by dsimp [K, pieceConst]; ring)))
  · obtain ⟨i, hi⟩ := not_forall.1 hj
    have hzero : (fun z ↦ (latticeBump n (z - latticePoint j) *
        latticeBump n (z - latticePoint j')) • B (f z) (g z)) = 0 := funext fun z ↦ by
      rw [latticeBump_mul_eq_zero_of_one_lt_abs (by simpa using not_le.1 hi) z, zero_smul]; rfl
    simpa [hzero, Real.fourier_eq, Circle.smul_def] using hRHS

end LatticeEstimates

section QuantitativeS00

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]

private def pieceKernel (a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W)
    (ν : (Fin n → ℤ) × (Fin n → ℤ)) (x ζ : CoordinateSpace n) : V →L[ℂ] W :=
  𝐞 ⟪ζ, x⟫ • ((latticeBump n (x - latticePoint ν.1) * latticeBump n (ζ - latticePoint ν.2)) •
    a (x, (2 * π) • ζ))

private lemma continuous_pieceKernel {a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W}
    (ha : Continuous a) (ν : (Fin n → ℤ) × (Fin n → ℤ)) :
    Continuous (Function.uncurry (pieceKernel a ν)) :=
  (Real.continuous_fourierChar.comp (continuous_snd.inner continuous_fst)).smul
    ((((contDiff_latticeBump (k := 0)).continuous.comp (continuous_fst.sub continuous_const)).mul
      ((contDiff_latticeBump (k := 0)).continuous.comp (continuous_snd.sub continuous_const))).smul
        (ha.comp (continuous_fst.prodMk (continuous_snd.const_smul (2 * π)))))

variable [CompleteSpace V] [CompleteSpace W]

private lemma integral_adjoint_pieceKernel_comp
    (a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W)
    (ν μ : (Fin n → ℤ) × (Fin n → ℤ)) (ζ' ζ : CoordinateSpace n) :
    ∫ x, adjoint (pieceKernel a ν x ζ') ∘L pieceKernel a μ x ζ =
      ((latticeBump n (ζ' - latticePoint ν.2) * latticeBump n (ζ - latticePoint μ.2) : ℝ) : ℂ) •
        𝓕 (fun x ↦ (latticeBump n (x - latticePoint ν.1) * latticeBump n (x - latticePoint μ.1)) •
          adjointCompL (a (x, (2 * π) • ζ')) (a (x, (2 * π) • ζ))) (ζ' - ζ) := by
  rw [Real.fourier_eq, ← integral_smul]; congr 1; funext x
  simp only [pieceKernel, adjointCompL_apply, Circle.smul_def, ← Complex.coe_smul, map_smulₛₗ,
    smul_smul, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]
  congr 1; rw [show (𝐞 (-⟪x, ζ' - ζ⟫) : ℂ) = (starRingEnd ℂ) (𝐞 ⟪ζ', x⟫ : ℂ) * 𝐞 ⟪ζ, x⟫ by
    rw [← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv, ← Circle.coe_mul,
      ← AddChar.map_add_eq_mul, inner_sub_right, real_inner_comm x ζ', real_inner_comm x ζ,
      neg_sub, neg_add_eq_sub], map_mul, Complex.conj_ofReal]; push_cast; ring

private lemma integral_pieceKernel_comp_adjoint
    (a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W)
    (ν μ : (Fin n → ℤ) × (Fin n → ℤ)) (x y : CoordinateSpace n) :
    ∫ ζ, pieceKernel a ν x ζ ∘L adjoint (pieceKernel a μ y ζ) =
      ((latticeBump n (x - latticePoint ν.1) * latticeBump n (y - latticePoint μ.1) : ℝ) : ℂ) •
        𝓕 (fun ζ ↦ (latticeBump n (ζ - latticePoint ν.2) * latticeBump n (ζ - latticePoint μ.2)) •
          compAdjointL (a (y, (2 * π) • ζ)) (a (x, (2 * π) • ζ))) (y - x) := by
  rw [Real.fourier_eq, ← integral_smul]; congr 1; funext ζ
  simp only [pieceKernel, compAdjointL_apply, Circle.smul_def, ← Complex.coe_smul, map_smulₛₗ,
    smul_smul, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]
  congr 1; rw [show (𝐞 (-⟪ζ, y - x⟫) : ℂ) = (𝐞 ⟪ζ, x⟫ : ℂ) * (starRingEnd ℂ) (𝐞 ⟪ζ, y⟫ : ℂ) by
    rw [← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv, ← Circle.coe_mul,
      ← AddChar.map_add_eq_mul, inner_sub_right, neg_sub, sub_eq_add_neg],
    map_mul, Complex.conj_ofReal]; push_cast; ring

private def pieceOp {a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W} (ha : Continuous a)
    {C : ℝ≥0} (hC : ∀ p, ‖a p‖ ≤ C) (ν : (Fin n → ℤ) × (Fin n → ℤ)) :
    Lp V 2 (volume : Measure (CoordinateSpace n)) →L[ℂ]
      Lp W 2 (volume : Measure (CoordinateSpace n)) :=
  have hcell := ae_lintegral_enorm_le_of_cell (K := pieceKernel a ν) (c := C)
    (fun _ _ h ↦ have h' := left_ne_zero_of_smul (right_ne_zero_of_smul h)
      ⟨mem_closedBall_of_latticeBump_sub_ne_zero (left_ne_zero_of_mul h'),
        mem_closedBall_of_latticeBump_sub_ne_zero (right_ne_zero_of_mul h')⟩)
    fun x ζ ↦ by
      rw [pieceKernel, Circle.smul_def, norm_smul, Circle.norm_coe, one_mul, norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (norm_latticeBump_mul_le _ _)).trans (hC _)
  integralOperatorLp (pieceKernel a ν) 2 (continuous_pieceKernel ha ν).aestronglyMeasurable
    hcell.1 hcell.2

private lemma norm_le_of_eq_integralOperatorLp {Y Z : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {K F : CoordinateSpace n → CoordinateSpace n → Y →L[ℂ] Z} {k k' : Fin n → ℤ}
    {hK : AEStronglyMeasurable (Function.uncurry K) (volume.prod volume)}
    (hKF : ∀ x y, K x y =
      ((latticeBump n (x - latticePoint k) * latticeBump n (y - latticePoint k') : ℝ) : ℂ) •
        F x y)
    {r : ℝ} (hr : 0 ≤ r) (hKr : ∀ x y, ‖K x y‖ ≤ r)
    {T : Lp Y 2 (volume : Measure (CoordinateSpace n)) →L[ℂ]
      Lp Z 2 (volume : Measure (CoordinateSpace n))}
    (hT : ∀ {A B : ℝ≥0} (hA : ∀ᵐ x ∂volume, ∫⁻ y, ‖K x y‖ₑ ≤ A)
      (hB : ∀ᵐ y ∂volume, ∫⁻ x, ‖K x y‖ₑ ≤ B), T = integralOperatorLp K 2 hK hA hB) :
    ‖T‖ ≤ r * cellVolume n := by
  obtain ⟨hA, hB⟩ := ae_lintegral_enorm_le_of_cell (fun x y h ↦ by
    rw [hKF] at h; have h' := Complex.ofReal_ne_zero.1 (left_ne_zero_of_smul h)
    exact ⟨mem_closedBall_of_latticeBump_sub_ne_zero (left_ne_zero_of_mul h'),
      mem_closedBall_of_latticeBump_sub_ne_zero (right_ne_zero_of_mul h')⟩)
    fun x y ↦ (hKr x y).trans (Real.le_coe_toNNReal _)
  rw [hT hA hB]
  exact norm_integralOperatorLp_le_max.trans
    (by rw [max_self, NNReal.coe_mul, Real.coe_toNNReal _ hr])

private lemma norm_integral_adjoint_pieceKernel_comp_le {Cχ : ℝ}
    (hχ : ∀ p ≤ 4 * n, ∀ x, ‖iteratedFDeriv ℝ p (latticeBump n) x‖ ≤ Cχ)
    {a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W}
    (ha : ContDiff ℝ ∞ a) {C' : ℝ}
    (hC' : ∀ p ≤ 4 * n, ∀ x ξ : CoordinateSpace n,
      ‖iteratedFDeriv ℝ p (fun y ↦ a (y, ξ)) x‖ ≤ C')
    (ν μ : (Fin n → ℤ) × (Fin n → ℤ)) (ζ' ζ : CoordinateSpace n) :
    ‖∫ x, adjoint (pieceKernel a ν x ζ') ∘L pieceKernel a μ x ζ‖ ≤
      pieceConst n Cχ C' * (latticeWeight (ν.1 - μ.1) * latticeWeight (ν.2 - μ.2)) ^ 2 := by
  rw [integral_adjoint_pieceKernel_comp]
  have hf (ξ) : ContDiff ℝ (4 * n) fun y ↦ a (y, ξ) :=
    contDiff_infty.1 (ha.comp (contDiff_id.prodMk contDiff_const)) _
  exact norm_cutoff_smul_fourier_cutoff_bilinear_le (adjointCompL (𝕜 := ℂ) (V := V) (W := W))
    (opNorm_le_bound₂ _ zero_le_one fun S T ↦ by
      rw [one_mul]; exact norm_adjointCompL_apply_le S T)
    (hf _) (hf _) hχ (fun p hp x ↦ hC' p hp x _) (fun p hp x ↦ hC' p hp x _) ν.1 μ.1 ν.2 μ.2 rfl

private lemma norm_integral_pieceKernel_comp_adjoint_le {Cχ : ℝ}
    (hχ : ∀ p ≤ 4 * n, ∀ x, ‖iteratedFDeriv ℝ p (latticeBump n) x‖ ≤ Cχ)
    {a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W}
    (ha : ContDiff ℝ ∞ a) {Ca : ℝ}
    (hCa : ∀ p ≤ 4 * n, ∀ x ξ : CoordinateSpace n,
      ‖iteratedFDeriv ℝ p (fun η ↦ a (x, η)) ξ‖ ≤ Ca)
    (ν μ : (Fin n → ℤ) × (Fin n → ℤ)) (x y : CoordinateSpace n) :
    ‖∫ ζ, pieceKernel a ν x ζ ∘L adjoint (pieceKernel a μ y ζ)‖ ≤
      pieceConst n Cχ ((2 * π) ^ (4 * n) * Ca) *
        (latticeWeight (ν.1 - μ.1) * latticeWeight (ν.2 - μ.2)) ^ 2 := by
  have h2π : 1 ≤ ‖2 * π‖ := by rw [Real.norm_of_nonneg two_pi_pos.le]; linarith [two_le_pi]
  rw [integral_pieceKernel_comp_adjoint,
    mul_comm (latticeWeight (ν.1 - μ.1)) (latticeWeight (ν.2 - μ.2))]
  have hf (z) : ContDiff ℝ (4 * n) fun η ↦ a (z, η) :=
    contDiff_infty.1 (ha.comp (contDiff_const.prodMk contDiff_id)) _
  have hfC (z p) (hp : p ≤ 4 * n) (ζ) :
      ‖iteratedFDeriv ℝ p (fun ζ ↦ a (z, (2 * π) • ζ)) ζ‖ ≤ (2 * π) ^ (4 * n) * Ca := by
    simpa only [Real.norm_of_nonneg two_pi_pos.le] using
      (hf z).norm_iteratedFDeriv_comp_const_smul_le (fun q hq η ↦ hCa q hq z η) h2π hp ζ
  exact norm_cutoff_smul_fourier_cutoff_bilinear_le (compAdjointL (𝕜 := ℂ) (V := V) (W := W))
    (opNorm_le_bound₂ _ zero_le_one fun T S ↦ by
      rw [one_mul]; exact norm_compAdjointL_apply_le T S)
    ((hf y).comp (contDiff_const_smul _)) ((hf x).comp (contDiff_const_smul _))
    hχ (hfC y) (hfC x) ν.2 μ.2 ν.1 μ.1 (norm_sub_rev y x)

private lemma pieceConst_nonneg (n : ℕ) (Cχ C : ℝ) : 0 ≤ pieceConst n Cχ C := by
  dsimp only [pieceConst]; have := mul_self_nonneg Cχ; have := mul_self_nonneg C; positivity

private lemma norm_adjoint_pieceOp_comp_le {Cχ : ℝ}
    (hχ : ∀ p ≤ 4 * n, ∀ x, ‖iteratedFDeriv ℝ p (latticeBump n) x‖ ≤ Cχ)
    {a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W}
    (ha : ContDiff ℝ ∞ a) {Ca : ℝ} (hCa0 : 0 ≤ Ca)
    (hCa : ∀ p ≤ 4 * n, ∀ x ξ : CoordinateSpace n,
      ‖iteratedFDeriv ℝ p (fun y ↦ a (y, ξ)) x‖ ≤ Ca ∧
        ‖iteratedFDeriv ℝ p (fun η ↦ a (x, η)) ξ‖ ≤ Ca)
    (h0 : ∀ p, ‖a p‖ ≤ (⟨Ca, hCa0⟩ : ℝ≥0)) (ν μ : (Fin n → ℤ) × (Fin n → ℤ)) :
    ‖adjoint (pieceOp ha.continuous h0 ν) ∘L pieceOp ha.continuous h0 μ‖ ≤
      pieceConst n Cχ ((2 * π) ^ (4 * n) * Ca) *
        (latticeWeight (ν.1 - μ.1) * latticeWeight (ν.2 - μ.2)) ^ 2 * cellVolume n :=
  norm_le_of_eq_integralOperatorLp (integral_adjoint_pieceKernel_comp a ν μ)
    (mul_nonneg (pieceConst_nonneg n Cχ _) (sq_nonneg _))
    (norm_integral_adjoint_pieceKernel_comp_le hχ ha
      (fun p hp x ξ ↦ (hCa p hp x ξ).1.trans
        (le_mul_of_one_le_left hCa0 (one_le_pow₀ (by linarith [two_le_pi])))) ν μ)
    fun hA hB ↦ by
      dsimp only [pieceOp]
      rw [adjoint_comp_integralOperatorLp (hA := hA) (hB := hB)]

private lemma norm_pieceOp_comp_adjoint_le {Cχ : ℝ}
    (hχ : ∀ p ≤ 4 * n, ∀ x, ‖iteratedFDeriv ℝ p (latticeBump n) x‖ ≤ Cχ)
    {a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W}
    (ha : ContDiff ℝ ∞ a) {Ca : ℝ} (hCa0 : 0 ≤ Ca)
    (hCa : ∀ p ≤ 4 * n, ∀ x ξ : CoordinateSpace n,
      ‖iteratedFDeriv ℝ p (fun y ↦ a (y, ξ)) x‖ ≤ Ca ∧
        ‖iteratedFDeriv ℝ p (fun η ↦ a (x, η)) ξ‖ ≤ Ca)
    (h0 : ∀ p, ‖a p‖ ≤ (⟨Ca, hCa0⟩ : ℝ≥0)) (ν μ : (Fin n → ℤ) × (Fin n → ℤ)) :
    ‖pieceOp ha.continuous h0 ν ∘L adjoint (pieceOp ha.continuous h0 μ)‖ ≤
      pieceConst n Cχ ((2 * π) ^ (4 * n) * Ca) *
        (latticeWeight (ν.1 - μ.1) * latticeWeight (ν.2 - μ.2)) ^ 2 * cellVolume n :=
  norm_le_of_eq_integralOperatorLp (integral_pieceKernel_comp_adjoint a ν μ)
    (mul_nonneg (pieceConst_nonneg n Cχ _) (sq_nonneg _))
    (norm_integral_pieceKernel_comp_adjoint_le hχ ha (fun p hp x ξ ↦ (hCa p hp x ξ).2) ν μ)
    fun hA hB ↦ by
      dsimp only [pieceOp]
      rw [integralOperatorLp_comp_adjoint (hA := hA) (hB := hB)]

private lemma exists_hasSum_pieceOp_bound {Cχ : ℝ}
    (hχ : ∀ p ≤ 4 * n, ∀ x, ‖iteratedFDeriv ℝ p (latticeBump n) x‖ ≤ Cχ)
    {a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W}
    (ha : ContDiff ℝ ∞ a) {Ca : ℝ} (hCa0 : 0 ≤ Ca)
    (hCa : ∀ p ≤ 4 * n, ∀ x ξ : CoordinateSpace n,
      ‖iteratedFDeriv ℝ p (fun y ↦ a (y, ξ)) x‖ ≤ Ca ∧
        ‖iteratedFDeriv ℝ p (fun η ↦ a (x, η)) ξ‖ ≤ Ca) :
    ∃ (h0 : ∀ p, ‖a p‖ ≤ (⟨Ca, hCa0⟩ : ℝ≥0))
      (S : Lp V 2 (volume : Measure (CoordinateSpace n)) →L[ℂ]
        Lp W 2 (volume : Measure (CoordinateSpace n))),
      ‖S‖ ≤ (√(pieceConst n Cχ ((2 * π) ^ (4 * n)) * cellVolume n) *
          ∑' d : (Fin n → ℤ) × (Fin n → ℤ), latticeWeight d.1 * latticeWeight d.2) * Ca ∧
        ∀ f, HasSum (fun ν ↦ pieceOp ha.continuous h0 ν f) (S f) := by
  have h0 : ∀ p, ‖a p‖ ≤ (⟨Ca, hCa0⟩ : ℝ≥0) := fun p ↦ by
    simpa using (hCa 0 (Nat.zero_le _) p.1 p.2).1
  set C' := (2 * π) ^ (4 * n) * Ca
  have hPC : 0 ≤ pieceConst n Cχ C' := by
    dsimp only [pieceConst]; have := mul_self_nonneg Cχ; have := mul_self_nonneg C'; positivity
  have hPC_unit : 0 ≤ pieceConst n Cχ ((2 * π) ^ (4 * n)) := by
    dsimp only [pieceConst]; have := mul_self_nonneg Cχ; positivity
  let pw : (Fin n → ℤ) × (Fin n → ℤ) → ℝ := fun d ↦ latticeWeight d.1 * latticeWeight d.2
  have hlw0 (d : Fin n → ℤ) : 0 ≤ latticeWeight d := latticeWeight_nonneg d
  have hpw0 (d) : 0 ≤ pw d := mul_nonneg (hlw0 _) (hlw0 _)
  have hpws : Summable pw := summable_latticeWeight.mul_of_nonneg summable_latticeWeight hlw0 hlw0
  set D := √(pieceConst n Cχ C' * cellVolume n)
  have hD_eq : D = √(pieceConst n Cχ ((2 * π) ^ (4 * n)) * cellVolume n) * Ca := by
    have hmul : pieceConst n Cχ C' * cellVolume n =
        (pieceConst n Cχ ((2 * π) ^ (4 * n)) * cellVolume n) * Ca ^ 2 := by
      dsimp only [pieceConst, C']; ring
    rw [show D = √(pieceConst n Cχ C' * cellVolume n) from rfl, hmul,
      Real.sqrt_mul (mul_nonneg hPC_unit (NNReal.coe_nonneg _)), Real.sqrt_sq hCa0]
  have hsum {P : (Fin n → ℤ) × (Fin n → ℤ) → ℝ} {ν}
      (hP : ∀ μ, P μ ≤ pieceConst n Cχ C' * pw (ν - μ) ^ 2 * cellVolume n) (s) :
      ∑ μ ∈ s, √(P μ) ≤ D * ∑' d, pw d := by
    refine (sum_le_sum fun μ _ ↦ (Real.sqrt_le_sqrt (hP μ)).trans_eq (by
      rw [show pieceConst n Cχ C' * pw (ν - μ) ^ 2 * cellVolume n =
        (pieceConst n Cχ C' * cellVolume n) * pw (ν - μ) ^ 2 by ring,
        Real.sqrt_mul (mul_nonneg hPC (NNReal.coe_nonneg _)), Real.sqrt_sq (hpw0 _)])).trans ?_
    rw [← mul_sum]; refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    rw [← (Equiv.subLeft ν).tsum_eq]
    exact ((Equiv.subLeft ν).summable_iff.2 hpws).sum_le_tsum s fun _ _ ↦ hpw0 _
  have h₁ (ν s) : ∑ μ ∈ s, √‖adjoint (pieceOp ha.continuous h0 ν) ∘L
      pieceOp ha.continuous h0 μ‖ ≤ D * ∑' d, pw d :=
    hsum (fun μ ↦ norm_adjoint_pieceOp_comp_le hχ ha hCa0 hCa h0 ν μ) s
  have h₂ (ν s) : ∑ μ ∈ s, √‖pieceOp ha.continuous h0 ν ∘L
      adjoint (pieceOp ha.continuous h0 μ)‖ ≤ D * ∑' d, pw d :=
    hsum (fun μ ↦ norm_pieceOp_comp_adjoint_le hχ ha hCa0 hCa h0 ν μ) s
  obtain ⟨S, hS_norm, hS⟩ := exists_hasSum_apply_of_almost_orthogonal (pieceOp ha.continuous h0)
    (show 0 ≤ D * ∑' d, pw d from mul_nonneg (Real.sqrt_nonneg _) (tsum_nonneg hpw0)) h₁ h₂
  refine ⟨h0, S, ?_, hS⟩
  rw [hD_eq, mul_right_comm] at hS_norm
  exact hS_norm

omit [CompleteSpace V] [CompleteSpace W] in
private lemma ae_eq_quantizeSchwartzValue_of_hasSum_pieceOp
    {a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W} (ha : Continuous a)
    {C : ℝ≥0} (hC : ∀ p, ‖a p‖ ≤ C)
    {S : Lp V 2 (volume : Measure (CoordinateSpace n)) →L[ℂ]
      Lp W 2 (volume : Measure (CoordinateSpace n))}
    (hS : ∀ f, HasSum (fun ν ↦ pieceOp ha hC ν f) (S f)) (u : 𝓢(CoordinateSpace n, V)) :
    S ((𝓕 u).toLp 2 volume) =ᵐ[volume] quantizeSchwartzValue a u := by
  refine Lp.ae_eq_of_hasSum_of_ae_hasSum (hS _) ?_
  have h1 : ∀ᵐ x ∂volume, ∀ ν, (pieceOp ha hC ν ((𝓕 u).toLp 2) :
      CoordinateSpace n → W) x = ∫ ζ, pieceKernel a ν x ζ (𝓕 u ζ) := ae_all_iff.2 fun ν ↦ by
    filter_upwards [coeFn_integralOperatorLp (K := pieceKernel a ν) (p := 2)
      (hK := (continuous_pieceKernel ha ν).aestronglyMeasurable) ((𝓕 u).toLp 2)]
      with x hx; dsimp only [pieceOp]; rw [hx]
    exact integral_congr_ae (by
      filter_upwards [(𝓕 u).coeFn_toLp (p := 2) (by norm_num)] with ζ hζ; rw [hζ])
  filter_upwards [h1] with x hx; simp_rw [hx]
  set g : CoordinateSpace n → W := fun ζ ↦ 𝐞 ⟪ζ, x⟫ • a (x, (2 * π) • ζ) (𝓕 u ζ)
  have hg : Integrable g := integrable_quantizeSchwartzValue_integrand (m := 0)
    (ha.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (fun ξ ↦ by simpa using hC (x, ξ)) (𝓕 u)
  have hsum_bump (ζ) : HasSum (fun ν : (Fin n → ℤ) × (Fin n → ℤ) ↦
      latticeBump n (x - latticePoint ν.1) * latticeBump n (ζ - latticePoint ν.2)) 1 := by
    rw [show (1 : ℝ) = 1 * 1 by norm_num]
    exact (hasSum_latticeBump_sub x).mul (hasSum_latticeBump_sub ζ)
      ((hasSum_latticeBump_sub x).summable.mul_of_nonneg (hasSum_latticeBump_sub ζ).summable
        (fun _ ↦ latticeBump_nonneg _) fun _ ↦ latticeBump_nonneg _)
  rw [quantizeSchwartzValue_def]
  simp_rw [show ∀ ν ζ, pieceKernel a ν x ζ (𝓕 u ζ) =
      (latticeBump n (x - latticePoint ν.1) * latticeBump n (ζ - latticePoint ν.2)) • g ζ from
    fun ν ζ ↦ by simp only [pieceKernel, g, Circle.smul_def, smul_apply, smul_comm (_ : ℝ)]]
  exact hasSum_integral_of_dominated_convergence
    (fun ν ζ ↦ latticeBump n (x - latticePoint ν.1) * latticeBump n (ζ - latticePoint ν.2) * ‖g ζ‖)
    (fun _ ↦ (continuous_const.mul ((contDiff_latticeBump (k := 0)).continuous.comp
      (continuous_id.sub continuous_const))).aestronglyMeasurable.smul hg.1)
    (fun _ ↦ .of_forall fun _ ↦ by
      simp [norm_smul, abs_of_nonneg (latticeBump_nonneg _)])
    (.of_forall fun ζ ↦ ((hsum_bump ζ).mul_right _).summable)
    (by simpa [((hsum_bump _).mul_right _).tsum_eq] using hg.norm)
    (.of_forall fun ζ ↦ by simpa using (hsum_bump ζ).smul_const (g ζ))

/-- **Quantitative Calderón–Vaillancourt theorem for `S^0_{0,0}`.** There is a dimension-only
constant `K ≥ 0` such that any smooth symbol `a` whose pure spatial and frequency derivatives up to
order `4n` are uniformly bounded by `Ca ≥ 0` extends to a bounded operator `T : L²(V) →L[ℂ] L²(W)`
with `‖T‖ ≤ K * Ca`. -/
theorem exists_quantize_S00_Lp_bound :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W},
        ContDiff ℝ ∞ a → ∀ {Ca : ℝ}, 0 ≤ Ca →
        (∀ p ≤ 4 * n, ∀ x ξ : CoordinateSpace n,
          ‖iteratedFDeriv ℝ p (fun y ↦ a (y, ξ)) x‖ ≤ Ca ∧
            ‖iteratedFDeriv ℝ p (fun η ↦ a (x, η)) ξ‖ ≤ Ca) →
        ∃ T : Lp V 2 (volume : Measure (CoordinateSpace n)) →L[ℂ]
            Lp W 2 (volume : Measure (CoordinateSpace n)),
          ‖T‖ ≤ K * Ca ∧
            ∀ u : 𝓢(CoordinateSpace n, V),
              T (u.toLp 2 volume) =ᵐ[volume] quantizeSchwartzValue a u := by
  obtain ⟨Cχ, -, hχ⟩ := hasCompactSupport_latticeBump.exists_bound_iteratedFDeriv
    (contDiff_latticeBump (n := n)) (4 * n)
  let pw : (Fin n → ℤ) × (Fin n → ℤ) → ℝ := fun d ↦ latticeWeight d.1 * latticeWeight d.2
  have hpw0 (d) : 0 ≤ pw d :=
    mul_nonneg (latticeWeight_nonneg _) (latticeWeight_nonneg _)
  set K := √(pieceConst n Cχ ((2 * π) ^ (4 * n)) * cellVolume n) * ∑' d, pw d
  have hK0 : 0 ≤ K := mul_nonneg (Real.sqrt_nonneg _) (tsum_nonneg hpw0)
  refine ⟨K, hK0, fun {a} ha {Ca} hCa0 hCa ↦ ?_⟩
  obtain ⟨hC, S, hS_norm, hS⟩ := exists_hasSum_pieceOp_bound hχ ha hCa0 hCa
  let T : Lp V 2 (volume : Measure (CoordinateSpace n)) →L[ℂ]
      Lp W 2 (volume : Measure (CoordinateSpace n)) :=
    S ∘L ((Lp.fourierTransformₗᵢ (CoordinateSpace n) V).toContinuousLinearEquiv :
      Lp V 2 (volume : Measure (CoordinateSpace n)) →L[ℂ] Lp V 2 volume)
  have hT_norm : ‖T‖ ≤ K * Ca :=
    opNorm_le_bound T (mul_nonneg hK0 hCa0) fun f ↦
      calc ‖T f‖ = ‖S ((Lp.fourierTransformₗᵢ (CoordinateSpace n) V) f)‖ := rfl
        _ ≤ ‖S‖ * ‖(Lp.fourierTransformₗᵢ (CoordinateSpace n) V) f‖ := S.le_opNorm _
        _ = ‖S‖ * ‖f‖ := by rw [LinearIsometryEquiv.norm_map]
        _ ≤ K * Ca * ‖f‖ := mul_le_mul_of_nonneg_right hS_norm (norm_nonneg _)
  refine ⟨T, hT_norm, fun u ↦ ?_⟩
  have hu : (Lp.fourierTransformₗᵢ (CoordinateSpace n) V) (u.toLp 2 volume) = (𝓕 u).toLp 2 volume :=
    SchwartzMap.toLp_fourier_eq u
  simp only [T, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, hu]
  exact ae_eq_quantizeSchwartzValue_of_hasSum_pieceOp ha.continuous hC hS u

end QuantitativeS00

section DilationScaling

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

private def dilateLpC {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (r : ℝ) (hr : 0 < r) :
    Lp F 2 (volume : Measure (CoordinateSpace n)) ≃ₗᵢ[ℂ]
      Lp F 2 (volume : Measure (CoordinateSpace n)) :=
  Measure.dilateLp (F := F) (volume : Measure (CoordinateSpace n)) ℂ 2 r hr

private lemma coeFn_dilateLpC {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {r : ℝ} (hr : 0 < r) (f : Lp F 2 (volume : Measure (CoordinateSpace n))) :
    ⇑(dilateLpC r hr f) =ᵐ[volume] fun x ↦ r ^ (-((n : ℝ) / 2)) • f (r⁻¹ • x) := by
  simpa [dilateLpC, finrank_euclideanSpace_fin] using
    Measure.coeFn_dilateLp (μ := (volume : Measure (CoordinateSpace n))) (𝕜 := ℂ) (p := 2) hr f

private lemma dilateLpC_symm_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {r : ℝ} (hr : 0 < r) (f : Lp F 2 (volume : Measure (CoordinateSpace n))) :
    (dilateLpC r hr).symm f = dilateLpC r⁻¹ (inv_pos.2 hr) f := by
  simp [dilateLpC]

private def dilateSchwartz {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (r : ℝ) (hr : 0 < r) (u : 𝓢(CoordinateSpace n, F)) : 𝓢(CoordinateSpace n, F) :=
  r ^ (-((n : ℝ) / 2)) •
    SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
      (LinearEquiv.smulOfNeZero ℝ (CoordinateSpace n) r⁻¹
        (inv_ne_zero hr.ne')).toContinuousLinearEquiv u

private lemma dilateSchwartz_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {r : ℝ} (hr : 0 < r) (u : 𝓢(CoordinateSpace n, F)) (x : CoordinateSpace n) :
    dilateSchwartz r hr u x = r ^ (-((n : ℝ) / 2)) • u (r⁻¹ • x) := rfl

private lemma toLp_dilateSchwartz {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {r : ℝ} (hr : 0 < r) (u : 𝓢(CoordinateSpace n, F)) :
    (dilateSchwartz r hr u).toLp 2 volume = dilateLpC r hr (u.toLp 2 volume) := by
  apply Lp.ext
  filter_upwards [(dilateSchwartz r hr u).coeFn_toLp (p := 2) (by norm_num) volume,
    coeFn_dilateLpC hr (u.toLp 2 volume),
    (Measure.quasiMeasurePreserving_smul (volume : Measure (CoordinateSpace n))
      (inv_ne_zero hr.ne')).ae_eq_comp (u.coeFn_toLp (p := 2) (by norm_num) volume)] with x h₁ h₂ h₃
  simp only [Function.comp_apply] at h₃
  rw [h₁, h₂, h₃, dilateSchwartz_apply]

private lemma fourier_dilateSchwartz {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {r : ℝ} (hr : 0 < r) (u : 𝓢(CoordinateSpace n, F)) (ζ : CoordinateSpace n) :
    𝓕 (dilateSchwartz r hr u) ζ = r ^ ((n : ℝ) / 2) • 𝓕 u (r • ζ) := by
  have h1 : 𝓕 (dilateSchwartz r hr u) ζ =
      r ^ (-((n : ℝ) / 2)) • 𝓕 (fun x ↦ u (r⁻¹ • x)) ζ := by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq, ← integral_smul]
    congr 1; funext x
    rw [dilateSchwartz_apply, smul_comm]
  rw [h1, fourier_comp_smul (u : CoordinateSpace n → F) r⁻¹ ζ, finrank_euclideanSpace_fin,
    inv_inv, inv_pow, abs_inv, inv_inv, abs_of_pos (pow_pos hr n), smul_smul,
    ← Real.rpow_natCast, ← Real.rpow_add hr, show -((n : ℝ) / 2) + (n : ℝ) = (n : ℝ) / 2 by ring]
  rfl

private lemma quantizeSchwartzValue_dilate
    {b : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W} {r : ℝ} (hr : 0 < r)
    (u : 𝓢(CoordinateSpace n, V)) (x : CoordinateSpace n) :
    quantizeSchwartzValue (fun p ↦ b (r⁻¹ • p.1, r • p.2)) (dilateSchwartz r hr u) x =
      r ^ (-((n : ℝ) / 2)) • quantizeSchwartzValue b u (r⁻¹ • x) := by
  rw [quantizeSchwartzValue_def, quantizeSchwartzValue_def]
  have hrew : (fun ζ : CoordinateSpace n ↦
      𝐞 ⟪ζ, x⟫ • b (r⁻¹ • x, r • ((2 * π) • ζ)) (𝓕 (dilateSchwartz r hr u) ζ)) =
      fun ζ : CoordinateSpace n ↦ r ^ ((n : ℝ) / 2) •
        (𝐞 ⟪r • ζ, r⁻¹ • x⟫ • b (r⁻¹ • x, (2 * π) • (r • ζ)) (𝓕 u (r • ζ))) := by
    funext ζ
    rw [fourier_dilateSchwartz hr u ζ, map_smul_of_tower, smul_comm (𝐞 ⟪ζ, x⟫),
      real_inner_smul_left, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul,
      smul_comm r (2 * π) ζ]
  rw [hrew, integral_smul,
    Measure.integral_comp_smul volume
      (fun η : CoordinateSpace n ↦ 𝐞 ⟪η, r⁻¹ • x⟫ • b (r⁻¹ • x, (2 * π) • η) (𝓕 u η)) r,
    finrank_euclideanSpace_fin, abs_inv, abs_of_pos (pow_pos hr n), smul_smul,
    ← Real.rpow_natCast, ← Real.rpow_neg hr.le, ← Real.rpow_add hr,
    show (n : ℝ) / 2 + -(n : ℝ) = -((n : ℝ) / 2) by ring]

end DilationScaling

section ScaledBound

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- **Scaled Calderón–Vaillancourt theorem** via unitary dilation: for any `λ > 0` and any smooth
symbol `b` satisfying `‖D_x^p b‖ ≤ M λ^p` and `‖D_ξ^p b‖ ≤ M λ^{-p}` for `p ≤ 4n`, `Op(b)` extends
to a bounded operator `T : L²(V) →L[ℂ] L²(W)` with `‖T‖ ≤ K * M`, where `K` depends only on `n`. -/
theorem exists_quantize_scaled_Lp_bound :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {b : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W},
        ContDiff ℝ ∞ b → ∀ {r M : ℝ}, 0 < r → 0 ≤ M →
        (∀ p ≤ 4 * n, ∀ x ξ : CoordinateSpace n,
          ‖iteratedFDeriv ℝ p (fun y ↦ b (y, ξ)) x‖ ≤ M * r ^ p ∧
            ‖iteratedFDeriv ℝ p (fun η ↦ b (x, η)) ξ‖ ≤ M * r⁻¹ ^ p) →
        ∃ T : Lp V 2 (volume : Measure (CoordinateSpace n)) →L[ℂ]
            Lp W 2 (volume : Measure (CoordinateSpace n)),
          ‖T‖ ≤ K * M ∧
            ∀ u : 𝓢(CoordinateSpace n, V),
              T (u.toLp 2 volume) =ᵐ[volume] quantizeSchwartzValue b u := by
  obtain ⟨K, hK0, hS00⟩ := exists_quantize_S00_Lp_bound (n := n) (V := V) (W := W)
  refine ⟨K, hK0, fun {b} hb {r M} hr hM0 hb_bound ↦ ?_⟩
  let br : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W :=
    fun p ↦ b (r⁻¹ • p.1, r • p.2)
  have hbr_smooth : ContDiff ℝ ∞ br :=
    hb.comp ((contDiff_const_smul r⁻¹ |>.comp contDiff_fst).prodMk
      (contDiff_const_smul r |>.comp contDiff_snd))
  have hbr_bound : ∀ p ≤ 4 * n, ∀ x ξ : CoordinateSpace n,
      ‖iteratedFDeriv ℝ p (fun y ↦ br (y, ξ)) x‖ ≤ M ∧
        ‖iteratedFDeriv ℝ p (fun η ↦ br (x, η)) ξ‖ ≤ M := fun p hp x ξ ↦ by
    refine ⟨?_, ?_⟩
    · have hfx : ContDiff ℝ p (fun z ↦ b (z, r • ξ)) :=
        (hb.comp (contDiff_id.prodMk contDiff_const)).of_le (mod_cast le_top)
      have heq : iteratedFDeriv ℝ p (fun y ↦ br (y, ξ)) x =
          r⁻¹ ^ p • iteratedFDeriv ℝ p (fun z ↦ b (z, r • ξ)) (r⁻¹ • x) :=
        congrFun (iteratedFDeriv_comp_const_smul r⁻¹ hfx) x
      rw [heq, norm_smul, norm_pow, Real.norm_of_nonneg (inv_pos.2 hr).le]
      exact (mul_le_mul_of_nonneg_left (hb_bound p hp (r⁻¹ • x) (r • ξ)).1 (by positivity)).trans_eq
        (by rw [mul_left_comm, ← mul_pow, inv_mul_cancel₀ hr.ne', one_pow, mul_one])
    · have hfξ : ContDiff ℝ p (fun η ↦ b (r⁻¹ • x, η)) :=
        (hb.comp (contDiff_const.prodMk contDiff_id)).of_le (mod_cast le_top)
      have heq : iteratedFDeriv ℝ p (fun η ↦ br (x, η)) ξ =
          r ^ p • iteratedFDeriv ℝ p (fun η ↦ b (r⁻¹ • x, η)) (r • ξ) :=
        congrFun (iteratedFDeriv_comp_const_smul r hfξ) ξ
      rw [heq, norm_smul, norm_pow, Real.norm_of_nonneg hr.le]
      exact (mul_le_mul_of_nonneg_left (hb_bound p hp (r⁻¹ • x) (r • ξ)).2 (by positivity)).trans_eq
        (by rw [mul_left_comm, ← mul_pow, mul_inv_cancel₀ hr.ne', one_pow, mul_one])
  obtain ⟨Tr, hTr_norm, hTr⟩ := hS00 hbr_smooth hM0 hbr_bound
  let T : Lp V 2 (volume : Measure (CoordinateSpace n)) →L[ℂ]
      Lp W 2 (volume : Measure (CoordinateSpace n)) :=
    (dilateLpC (F := W) r hr).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    Tr ∘L
    (dilateLpC (F := V) r hr).toContinuousLinearEquiv.toContinuousLinearMap
  have hT_norm : ‖T‖ ≤ K * M :=
    opNorm_le_bound T (mul_nonneg hK0 hM0) fun f ↦
      calc ‖T f‖ = ‖(dilateLpC (F := W) r hr).symm (Tr (dilateLpC (F := V) r hr f))‖ := rfl
        _ = ‖Tr (dilateLpC (F := V) r hr f)‖ := LinearIsometryEquiv.norm_map _ _
        _ ≤ ‖Tr‖ * ‖dilateLpC (F := V) r hr f‖ := Tr.le_opNorm _
        _ = ‖Tr‖ * ‖f‖ := by rw [LinearIsometryEquiv.norm_map]
        _ ≤ K * M * ‖f‖ := mul_le_mul_of_nonneg_right hTr_norm (norm_nonneg _)
  refine ⟨T, hT_norm, fun u ↦ ?_⟩
  have h1 : T (u.toLp 2 volume) = dilateLpC r⁻¹ (inv_pos.2 hr)
      (Tr ((dilateSchwartz r hr u).toLp 2 volume)) := by
    simp only [T, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, toLp_dilateSchwartz hr u,
      dilateLpC_symm_eq hr]
  rw [h1]
  filter_upwards [coeFn_dilateLpC (inv_pos.2 hr) (Tr ((dilateSchwartz r hr u).toLp 2 volume)),
    (Measure.quasiMeasurePreserving_smul (volume : Measure (CoordinateSpace n)) hr.ne').ae_eq_comp
      (hTr (dilateSchwartz r hr u))] with y hy₁ hy₂
  simp only [Function.comp_apply] at hy₂
  rw [hy₁, inv_inv, hy₂, quantizeSchwartzValue_dilate hr u (r • y), inv_smul_smul₀ hr.ne',
    smul_smul, Real.inv_rpow hr.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos hr _).ne', one_smul]

end ScaledBound

section DensityHelpers

/-- Two bounded operators on `L²` agreeing a.e. on all Schwartz functions are equal. -/
theorem eq_of_toLp_ae_eq {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    {T₁ T₂ : Lp V 2 (volume : Measure (CoordinateSpace n)) →L[ℂ]
      Lp W 2 (volume : Measure (CoordinateSpace n))}
    (h : ∀ u : 𝓢(CoordinateSpace n, V), T₁ (u.toLp 2 volume) =ᵐ[volume] T₂ (u.toLp 2 volume)) :
    T₁ = T₂ := by
  ext1 f
  refine DenseRange.induction_on
    (SchwartzMap.denseRange_toLpCLM (E := CoordinateSpace n) (F := V) (p := 2) (μ := volume)
      ENNReal.ofNat_ne_top) f (isClosed_eq T₁.continuous T₂.continuous) fun u ↦ ?_
  exact Lp.ext (h u)

/-- An operator norm bound verified on complex inner products against Schwartz functions extends to
all of `L²`. -/
theorem opNorm_le_of_inner_toLp {n : ℕ} {V W : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {A : Lp V 2 (volume : Measure (CoordinateSpace n)) →L[ℂ]
      Lp W 2 (volume : Measure (CoordinateSpace n))} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (u : 𝓢(CoordinateSpace n, V)) (v : 𝓢(CoordinateSpace n, W)),
      ‖⟪A (u.toLp 2 volume), v.toLp 2 volume⟫_ℂ‖ ≤
        C * ‖u.toLp 2 volume‖ * ‖v.toLp 2 volume‖) :
    ‖A‖ ≤ C := by
  have h1 (u : 𝓢(CoordinateSpace n, V)) (y : Lp W 2 (volume : Measure (CoordinateSpace n))) :
      ‖⟪A (u.toLp 2 volume), y⟫_ℂ‖ ≤ C * ‖u.toLp 2 volume‖ * ‖y‖ :=
    DenseRange.induction_on
      (SchwartzMap.denseRange_toLpCLM (E := CoordinateSpace n) (F := W) (p := 2) (μ := volume)
        ENNReal.ofNat_ne_top) y
      (isClosed_le (continuous_const.inner continuous_id).norm
        (continuous_const.mul continuous_norm))
      fun v ↦ h u v
  have h2 (x : Lp V 2 (volume : Measure (CoordinateSpace n)))
      (y : Lp W 2 (volume : Measure (CoordinateSpace n))) :
      ‖⟪A x, y⟫_ℂ‖ ≤ C * ‖x‖ * ‖y‖ :=
    DenseRange.induction_on
      (SchwartzMap.denseRange_toLpCLM (E := CoordinateSpace n) (F := V) (p := 2) (μ := volume)
        ENNReal.ofNat_ne_top) x
      (isClosed_le (A.continuous.inner continuous_const).norm
        ((continuous_const.mul continuous_norm).mul continuous_const))
      fun u ↦ h1 u y
  refine opNorm_le_bound A hC fun x ↦ ?_
  by_cases hAx : ‖A x‖ = 0
  · rw [hAx]; exact mul_nonneg hC (norm_nonneg x)
  have hpos : 0 < ‖A x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hAx)
  have hsq : ‖A x‖ * ‖A x‖ ≤ C * ‖x‖ * ‖A x‖ := by
    simpa [inner_self_eq_norm_sq_to_K, sq] using h2 x (A x)
  exact le_of_mul_le_mul_right hsq hpos

end DensityHelpers

end TauCeti
