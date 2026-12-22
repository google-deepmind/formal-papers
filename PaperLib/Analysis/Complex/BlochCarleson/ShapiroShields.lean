module

public import PaperLib.Analysis.Complex.BlochCarleson.CarlesonEmbedding
public import PaperLib.Analysis.CoronaCauchyBeltrami.FrostmanBlaschke.Dyadic
public import PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame
public import TauCeti.Analysis.Fourier.Hardy.ReproducingKernel
public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic

import PaperLib.Analysis.Complex.HardySpace.Beurling
import PaperLib.Analysis.CoronaCauchyBeltrami.CarlesonBlaschke
import PaperLib.Analysis.SeipSamplingInterpolation.FrameSynthesis
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn

/-!
# Shapiro–Shields Weighted $H^2(\mathbb{D})$ Interpolation and Dynamical Frames

Shapiro–Shields weighted $H^2(\mathbb{D})$ interpolation on `TauCeti.HardySpace` and the
Christensen–Hasannasab–Philipp dynamical frame characterization for diagonal operator orbits.

## Main declarations

* `TauCeti.HardySpace.weightedEvalSeq`, `TauCeti.HardySpace.weightedEvalCLM`,
  `TauCeti.HardySpace.surjective_weightedEvalCLM`: weighted evaluation sequence $\Phi_Z(f)$ and
  bounded surjective $\mathbb{C}$-linear operator $H^2(\mathbb{D}) \to \ell^2(\mathbb{N})$.
* `TauCeti.HardySpace.isBesselFamily_normalize_reproducingKernel_of_isCarlesonSeqWith`,
  `TauCeti.HardySpace.isBesselFamily_normalize_reproducingKernel_of_isCarlesonSeq`,
  `TauCeti.HardySpace.isRieszSequence_normalize_reproducingKernel_iff`,
  `TauCeti.HardySpace.isRieszSequence_normalize_reproducingKernel_iff_memℓp_and_surjective`,
  `TauCeti.HardySpace.weightedEvalSeq_memℓp_and_surjective_iff_isUniformlySeparatedSeq`: Carleson
  Bessel bound and three-way Shapiro–Shields interpolation equivalences.
* `InnerProductSpace.basisDiagonalCLM`,
  `InnerProductSpace.summable_sqrt_one_sub_norm_sq_smul_basis`,
  `InnerProductSpace.hasSum_pow_apply_tsum_sqrt_one_sub_norm_sq`,
  `InnerProductSpace.pow_apply_tsum_sqrt_one_sub_norm_sq`,
  `InnerProductSpace.exists_isHilbertFrame_pow_tsum_iff_isUniformlySeparatedSeq`: diagonal operators
  along a Hilbert basis and the Christensen–Hasannasab–Philipp dynamical frame theorem.
* `InnerProductSpace.dupZeroDyadicSeq`,
  `InnerProductSpace.exists_dynamical_frame_dyadicBlaschkeSeq_hardySpace`,
  `InnerProductSpace.dupZeroDyadicSeq_bessel_and_not_dynamical_frame`: non-vacuity and sharpness.

## References

* Nabin Kumar Sahu, Vishesh Kumar, *Dynamical Representation of Frames in Tensor Product of
  Hardy Spaces*, arXiv:2308.11330 (2023) (source licensed under CC BY 4.0).
-/

public noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal lp

/-! ### 1. Shapiro–Shields Weighted $H^2(\mathbb{D})$ Interpolation -/

namespace TauCeti.HardySpace

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)

private abbrev L2T := Lp ℂ 2 μT

private abbrev LinfT := Lp ℂ ∞ μT

private abbrev toC (t : UnitAddCircle) : ℂ := (AddCircle.toCircle t : ℂ)

/-- Weighted evaluation sequence $\Phi_Z(f)_k = \sqrt{1 - \|z_k\|^2}\,F_f(z_k)$ along `z`. -/
def weightedEvalSeq (z : ℕ → ℂ) (f : HardySpace) (k : ℕ) : ℂ :=
  (√(1 - ‖z k‖ ^ 2) : ℂ) * f.diskFunction (z k)

/-- Function-level unfolding of `TauCeti.HardySpace.weightedEvalSeq`. -/
theorem weightedEvalSeq_def (z : ℕ → ℂ) (f : HardySpace) :
    weightedEvalSeq z f = fun k : ℕ ↦ (√(1 - ‖z k‖ ^ 2) : ℂ) * f.diskFunction (z k) := by rfl

@[simp, grind =] theorem weightedEvalSeq_apply (z : ℕ → ℂ) (f : HardySpace) (k : ℕ) :
    weightedEvalSeq z f k = (√(1 - ‖z k‖ ^ 2) : ℂ) * f.diskFunction (z k) := by rfl

@[simp] theorem weightedEvalSeq_zero (z : ℕ → ℂ) : weightedEvalSeq z 0 = 0 := by ext k; simp

/-- Pairing `f` with the unit-normalized Szegő kernel at `z k` reproduces `weightedEvalSeq`. -/
theorem inner_normalize_reproducingKernel_eq_weightedEvalSeq {z : ℕ → ℂ}
    (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) (f : HardySpace) (k : ℕ) :
    ⟪NormedSpace.normalize (reproducingKernel ⟨z k, hz k⟩), f⟫_ℂ = weightedEvalSeq z f k := by
  rw [inner_normalize_reproducingKernel, weightedEvalSeq_apply]

/-- Squared modulus of `weightedEvalSeq z f k` for `z k ∈ ball (0 : ℂ) 1`. -/
theorem norm_weightedEvalSeq_sq {z : ℕ → ℂ} (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1)
    (f : HardySpace) (k : ℕ) :
    ‖weightedEvalSeq z f k‖ ^ 2 = (1 - ‖z k‖ ^ 2) * ‖f.diskFunction (z k)‖ ^ 2 := by
  have hlt : ‖z k‖ < 1 := mem_ball_zero_iff.mp (hz k)
  rw [weightedEvalSeq_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt (by nlinarith [norm_nonneg (z k)])]

private lemma norm_le_planarPoissonIntegral {f : ℂ → ℂ} {c w : ℂ} {R : ℝ}
    (hf : DiffContOnCl ℂ f (ball c R)) (hw : w ∈ ball c R) :
    ‖f w‖ ≤ TauCeti.planarPoissonIntegral (fun ζ ↦ ‖f ζ‖) c R w := by
  have hR : 0 < R := pos_of_mem_ball hw
  rw [← hf.circleAverage_poissonKernel_smul hw, TauCeti.planarPoissonIntegral_def]
  refine Real.norm_circleAverage_le_circleAverage_norm.trans_eq
    (Real.circleAverage_congr_sphere fun ζ hζ ↦ ?_)
  have hk : 0 ≤ poissonKernel c w ζ := TauCeti.poissonKernel_nonneg (by
    rw [mem_sphere_iff_norm, abs_of_pos hR] at hζ; linarith [mem_ball_iff_norm.mp hw])
  simp [Real.norm_of_nonneg hk]

private lemma isCarlesonSeq_of_isUniformlySeparatedSeq {z : ℕ → ℂ}
    (hz : Complex.IsUniformlySeparatedSeq z) : Complex.IsCarlesonSeq z := by
  rcases Complex.isUniformlySeparatedSeq_iff.mp hz with ⟨hz_ball, δ', hδ'_pos, hsep'⟩
  let δ : ℝ := min δ' 1
  have hδ0 : 0 < δ := lt_min hδ'_pos zero_lt_one
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hlog_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (one_div δ ▸ (one_le_inv₀ hδ0).mpr hδ1)
  let M : ℝ := 2 * (8 + 232 * Real.log (1 / δ))
  refine Complex.isCarlesonSeq_iff.mpr ⟨M, Complex.isCarlesonSeqWith_iff_summable_tsum_le.mpr
    ⟨by dsimp [M]; positivity, hz_ball, fun w hw ↦ ?_⟩⟩
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  let z' : ℕ → ℂ := fun k ↦ (z k - w) / (1 - starRingEnd ℂ w * z k)
  have hz'_ball : ∀ k, z' k ∈ ball (0 : ℂ) 1 := fun k ↦
    TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hw1 (hz_ball k)
  have hz'_norm : ∀ k, ‖z' k‖ = TauCeti.pseudoHyperbolicExpr w (z k) := fun k ↦ by
    rw [TauCeti.pseudoHyperbolicExpr_comm, TauCeti.pseudoHyperbolicExpr_def]
  have hz'_sep : ∀ k : ℕ,
      (Multipliable fun j : {j : ℕ // j ≠ k} ↦ TauCeti.pseudoHyperbolicExpr (z' j.val) (z' k)) ∧
        δ ≤ ∏' j : {j : ℕ // j ≠ k}, TauCeti.pseudoHyperbolicExpr (z' j.val) (z' k) := fun k ↦ by
    have heq : (fun j : {j : ℕ // j ≠ k} ↦ TauCeti.pseudoHyperbolicExpr (z' j.val) (z' k)) =
        fun j : {j : ℕ // j ≠ k} ↦ TauCeti.pseudoHyperbolicExpr (z j.val) (z k) := funext fun j ↦
      TauCeti.pseudoHyperbolicExpr_unitDiscMoebiusFormula_of_norm_lt_one hw1 (hz_ball j.val)
        (hz_ball k)
    rw [heq]; exact ⟨(hsep' k).1, (min_le_left _ _).trans (hsep' k).2⟩
  have hsum1 := (Complex.isBlaschkeSeq_iff.mp (Complex.IsUniformlySeparatedSeq.isBlaschkeSeq
    (Complex.isUniformlySeparatedSeq_iff.mpr ⟨hz'_ball, δ, hδ0, hz'_sep⟩))).2
  have htsum1 := Complex.tsum_one_sub_norm_le_of_isUniformlySeparatedSeq hδ0 hδ1 hz'_ball hz'_sep
  have hpt : ∀ k : ℕ, 0 ≤ 1 - ‖z' k‖ ^ 2 ∧ 1 - ‖z' k‖ ^ 2 ≤ 2 * (1 - ‖z' k‖) := fun k ↦ by
    have hk1 : ‖z' k‖ < 1 := mem_ball_zero_iff.mp (hz'_ball k)
    exact ⟨by nlinarith [norm_nonneg (z' k)], by nlinarith [norm_nonneg (z' k)]⟩
  have hsum2 := (hsum1.mul_left 2).of_nonneg_of_le (fun k ↦ (hpt k).1) (fun k ↦ (hpt k).2)
  simpa only [hz'_norm] using And.intro hsum2
    ((hsum2.tsum_le_tsum (fun k ↦ (hpt k).2) (hsum1.mul_left 2)).trans
      (tsum_mul_left.trans_le (mul_le_mul_of_nonneg_left htsum1 zero_le_two)))

private def singleBlaschkeFn (a : ℂ) (t : UnitAddCircle) : ℂ :=
  (toC t - a) / (1 - starRingEnd ℂ a * toC t)

private lemma norm_singleBlaschkeFn {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (t : UnitAddCircle) :
    ‖singleBlaschkeFn a t‖ = 1 := by
  have hzt : ‖toC t‖ = 1 := Circle.norm_coe _
  have hden := TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hzt.le
    (mem_ball_zero_iff.mp ha)
  have hid := TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub (toC t) a
  rw [hzt, one_pow, sub_self, zero_mul, sub_eq_zero] at hid
  rw [singleBlaschkeFn, norm_div, (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hid.symm,
    div_self hden.ne']

private lemma memLp_singleBlaschkeFn {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    MemLp (singleBlaschkeFn a) ∞ μT := by
  have hc : Continuous toC := continuous_subtypeVal.comp AddCircle.continuous_toCircle
  have hcont : Continuous (singleBlaschkeFn a) :=
    (hc.sub continuous_const).div (continuous_const.sub (continuous_const.mul hc)) fun t ↦
      TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
        (Circle.norm_coe (AddCircle.toCircle t)).le (mem_ball_zero_iff.mp ha)
  exact memLp_top_of_bound hcont.aestronglyMeasurable 1
    (Eventually.of_forall fun t ↦ (norm_singleBlaschkeFn ha t).le)

private def singleBlaschkeMultiplier (a : ℂ) (ha : a ∈ ball (0 : ℂ) 1) : LinfT :=
  (memLp_singleBlaschkeFn ha).toLp (singleBlaschkeFn a)

private lemma singleBlaschkeMultiplier_ae {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    (singleBlaschkeMultiplier a ha : UnitAddCircle → ℂ) =ᵐ[μT] singleBlaschkeFn a :=
  (memLp_singleBlaschkeFn ha).coeFn_toLp

private lemma singleBlaschkeMultiplier_spec {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    TauCeti.IsInnerMultiplier (singleBlaschkeMultiplier a ha) ∧
      ∀ w ∈ ball (0 : ℂ) 1,
        (TauCeti.toeplitz (singleBlaschkeMultiplier a ha) (TauCeti.hardyBasis 0)).diskFunction w =
          (w - a) / (1 - starRingEnd ℂ a * w) := by
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  let F : ℂ → ℂ := fun w ↦ (w - a) / (1 - starRingEnd ℂ a * w)
  have hF_diff : DifferentiableOn ℂ F (ball 0 1) :=
    (differentiableOn_id.sub (differentiableOn_const a)).div
      ((differentiableOn_const 1).sub ((differentiableOn_const _).mul differentiableOn_id))
      fun _ hw ↦ TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hw ha
  have hF_bd : ∀ w ∈ ball (0 : ℂ) 1, ‖F w‖ ≤ 1 := fun w hw ↦ by
    dsimp [F]; rw [norm_div, ← TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm]
    exact (TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball hw ha).le
  let rad : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hrad0 : ∀ n, 0 < rad n := fun n ↦ by
    have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    dsimp [rad]; linarith
  have hrad_lim : Tendsto rad atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr
        fun n ↦ by simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
  have hlift := TauCeti.mem_hardyMultiplierAlgebra_and_diskFunction_eq_of_tendsto_ae
    hF_diff hF_bd hrad0 (fun n ↦ sub_lt_self 1 (by positivity)) hrad_lim
    (a := singleBlaschkeMultiplier a ha) <| (singleBlaschkeMultiplier_ae ha).mono fun t ht ↦ by
      rw [ht]
      have hden := TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
        (Circle.norm_coe (AddCircle.toCircle t)).le ha1
      exact (((continuousAt_id.sub continuousAt_const).div
        (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)) hden).tendsto).comp
        (by simpa using (Complex.continuous_ofReal.tendsto 1 |>.comp hrad_lim).mul_const _)
  exact ⟨TauCeti.isInnerMultiplier_iff.mpr ⟨hlift.1, (singleBlaschkeMultiplier_ae ha).mono
    fun t ht ↦ ht.symm ▸ norm_singleBlaschkeFn ha t⟩, hlift.2⟩

private def finsetBlaschkeMultiplier {z : ℕ → ℂ} (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1)
    (S : Finset ℕ) : LinfT := ∏ j ∈ S, singleBlaschkeMultiplier (z j) (hz j)

private lemma finsetBlaschkeMultiplier_spec {z : ℕ → ℂ} (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1)
    (S : Finset ℕ) :
    TauCeti.IsInnerMultiplier (finsetBlaschkeMultiplier hz S) ∧
    ((finsetBlaschkeMultiplier hz S : UnitAddCircle → ℂ) =ᵐ[μT]
      fun t : UnitAddCircle ↦ ∏ j ∈ S, singleBlaschkeFn (z j) t) ∧
    ∀ (f : HardySpace) {w : ℂ}, w ∈ ball (0 : ℂ) 1 →
      (TauCeti.toeplitz (finsetBlaschkeMultiplier hz S) f).diskFunction w =
        (∏ j ∈ S, (w - z j) / (1 - starRingEnd ℂ (z j) * w)) * f.diskFunction w := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨by simpa [finsetBlaschkeMultiplier] using TauCeti.isInnerMultiplier_one, ?_,
      fun f {w} _ ↦ ?_⟩
    · rw [finsetBlaschkeMultiplier, Finset.prod_empty]
      exact (Lp.coeFn_one (E := ℂ) (μ := μT)).mono fun _ ht ↦ by simp [ht]
    · have hone : (1 : LinfT) = algebraMap ℂ LinfT 1 := (map_one _).symm
      rw [finsetBlaschkeMultiplier, Finset.prod_empty, Finset.prod_empty, one_mul, hone,
        TauCeti.toeplitz_algebraMap, one_smul, ContinuousLinearMap.id_apply]
  | @insert k s hk ih =>
    have hk_s := singleBlaschkeMultiplier_spec (hz k)
    have hps : ∏ j ∈ s, singleBlaschkeMultiplier (z j) (hz j) = finsetBlaschkeMultiplier hz s := rfl
    refine ⟨by rw [finsetBlaschkeMultiplier, Finset.prod_insert hk]; exact hk_s.1.mul ih.1, ?_,
      fun f {w} hw ↦ ?_⟩
    · rw [finsetBlaschkeMultiplier, Finset.prod_insert hk, hps]
      filter_upwards [Lp.coeFn_mul (singleBlaschkeMultiplier (z k) (hz k))
        (finsetBlaschkeMultiplier hz s), singleBlaschkeMultiplier_ae (hz k), ih.2.1] with t hm h1 h2
      rw [hm, Pi.mul_apply, h1, h2, Finset.prod_insert hk]
    · rw [finsetBlaschkeMultiplier, Finset.prod_insert hk, hps, ← TauCeti.toeplitz_comp_of_analytic
        _ _ ((TauCeti.mem_hardyMultiplierAlgebra_iff _).mp ih.1.mem_hardyMultiplierAlgebra),
        ContinuousLinearMap.comp_apply, TauCeti.diskFunction_toeplitz_apply
          hk_s.1.mem_hardyMultiplierAlgebra _ (mem_ball_zero_iff.mp hw),
        hk_s.2 w hw, ih.2.2 f hw, Finset.prod_insert hk, mul_assoc]

private lemma coe_normalize_reproducingKernel_ae_eq (w : ball (0 : ℂ) 1) :
    ((NormedSpace.normalize (reproducingKernel w) : HardySpace) : L2T) =ᵐ[μT] fun t ↦
      (√(1 - ‖(w : ℂ)‖ ^ 2) : ℂ) * (1 - starRingEnd ℂ (w : ℂ) * toC t)⁻¹ := by
  have hw : ‖(w : ℂ)‖ < 1 := mem_ball_zero_iff.mp w.property
  let g : ℕ → C(UnitAddCircle, ℂ) :=
      fun n ↦ ((starRingEnd ℂ (w : ℂ)) ^ n) • AddCircle.fourier (T := 1) n
  have hg : Summable g := Summable.of_norm_bounded
    (summable_geometric_of_lt_one (norm_nonneg (w : ℂ)) hw) fun n ↦ by
      rw [norm_smul, AddCircle.fourier_norm, mul_one, norm_pow, Complex.norm_conj]
  have hrepr := TauCeti.hardyBasis.hasSum_repr (reproducingKernel w)
  have hsum_h : Summable fun n : ℕ ↦ ((starRingEnd ℂ (w : ℂ)) ^ n) • TauCeti.hardyBasis n := by
    simpa only [hardyBasis_repr_reproducingKernel] using hrepr.summable
  have htsum_h : (∑' n : ℕ, ((starRingEnd ℂ (w : ℂ)) ^ n) • TauCeti.hardyBasis n) =
      reproducingKernel w := by simpa only [hardyBasis_repr_reproducingKernel] using hrepr.tsum_eq
  have hcoe : ((reproducingKernel w : HardySpace) : L2T) =
      ContinuousMap.toLp 2 μT ℂ (∑' n : ℕ, g n) := by
    rw [← htsum_h, ← TauCeti.hardySubmodule.subtypeL_apply, ContinuousLinearMap.map_tsum _ hsum_h,
      ContinuousLinearMap.map_tsum _ hg]; congr 1; funext n; simp [g, AddCircle.coe_fourierBasis]
  rw [normalize_reproducingKernel, Submodule.coe_smul]
  filter_upwards [Lp.coeFn_smul ((√(1 - ‖(w : ℂ)‖ ^ 2) : ℂ)) ((reproducingKernel w : HardySpace) :
    L2T), hcoe ▸ ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μT (∑' n : ℕ, g n)] with t hsm ht
  rw [hsm, Pi.smul_apply, smul_eq_mul, ht, tsum_apply hg t]; congr 1
  have hlt : ‖starRingEnd ℂ (w : ℂ) * toC t‖ < 1 := by
    rw [norm_mul, Complex.norm_conj, Circle.norm_coe, mul_one]; exact hw
  rw [← tsum_geometric_of_norm_lt_one hlt]
  exact tsum_congr fun n ↦ by simp only [g, smul_apply, smul_eq_mul, AddCircle.fourier_apply,
    natCast_zsmul, AddCircle.toCircle_nsmul, Circle.coe_pow, mul_pow]

private lemma coe_finset_sum_hardy_ae_eq (F : Finset ℕ) (v : ℕ → HardySpace)
    (g : ℕ → UnitAddCircle → ℂ) (hg : ∀ k ∈ F, ((v k : HardySpace) : L2T) =ᵐ[μT] g k) :
    (((∑ k ∈ F, v k : HardySpace) : L2T) : UnitAddCircle → ℂ) =ᵐ[μT]
      fun t : UnitAddCircle ↦ ∑ k ∈ F, g k t := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Submodule.coe_zero]; exact (Lp.coeFn_zero ℂ 2 μT).mono fun _ ht ↦ ht
  | @insert k s hk ih =>
    rw [Finset.sum_insert hk, Submodule.coe_add]
    filter_upwards [Lp.coeFn_add ((v k : HardySpace) : L2T) (((∑ j ∈ s, v j : HardySpace) : L2T)),
      hg k (Finset.mem_insert_self k s),
      ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)] with t hadd h1 h2
    rw [hadd, Pi.add_apply, h1, h2, Finset.sum_insert hk]

private lemma exists_finsetBlaschkeMultiplier_eq_of_diskFunction_eq_zero {z : ℕ → ℂ}
    (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) (hinj : Function.Injective z)
    (S : Finset ℕ) (h : HardySpace) (hh : ∀ j ∈ S, h.diskFunction (z j) = 0) :
    ∃ q : HardySpace, TauCeti.toeplitz (finsetBlaschkeMultiplier hz S) q = h ∧ ‖q‖ = ‖h‖ := by
  classical
  induction S using Finset.induction_on generalizing h with
  | empty =>
    have hone : (1 : LinfT) = algebraMap ℂ LinfT 1 := (map_one _).symm
    exact ⟨h, by rw [finsetBlaschkeMultiplier, Finset.prod_empty, hone,
      TauCeti.toeplitz_algebraMap, one_smul, ContinuousLinearMap.id_apply], rfl⟩
  | @insert k s hk ih =>
    obtain ⟨q₁, hq₁, hnorm₁⟩ := ih h fun j hj ↦ hh j (Finset.mem_insert_of_mem hj)
    have h0 := hh k (Finset.mem_insert_self k s)
    rw [← hq₁, (finsetBlaschkeMultiplier_spec hz s).2.2 q₁ (hz k)] at h0
    have hprod_ne : (∏ j ∈ s, (z k - z j) / (1 - starRingEnd ℂ (z j) * z k)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj ↦ div_ne_zero
        (sub_ne_zero.mpr fun heq ↦ hk (hinj heq ▸ hj))
        (TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball (hz k) (hz j))
    obtain ⟨g, hg, _⟩ := TauCeti.exists_unique_hardyShift_sub_smul_eq_of_diskFunction_eq_zero q₁
      (hz k) ((mul_eq_zero.mp h0).resolve_left hprod_ne)
    let q : HardySpace := g + (-starRingEnd ℂ (z k)) • TauCeti.hardyShift g
    have hk_s := singleBlaschkeMultiplier_spec (hz k)
    have hps : ∏ j ∈ s, singleBlaschkeMultiplier (z j) (hz j) = finsetBlaschkeMultiplier hz s := rfl
    have hq_eq : TauCeti.toeplitz (singleBlaschkeMultiplier (z k) (hz k)) q = q₁ :=
      sub_eq_zero.mp <| (eqOn_diskFunction_zero_iff _).mp fun w hw ↦ by
        have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
        have hq_d : q.diskFunction w = (1 - starRingEnd ℂ (z k) * w) * g.diskFunction w := by
          dsimp [q]; rw [diskFunction_add _ _ hw1, diskFunction_smul,
            TauCeti.diskFunction_hardyShift g hw1]; ring
        have hq₁_d : q₁.diskFunction w = (w - z k) * g.diskFunction w := by
          rw [← hg, sub_eq_add_neg, ← neg_one_smul ℂ (z k • g), diskFunction_add _ _ hw1,
            TauCeti.diskFunction_hardyShift g hw1, diskFunction_smul, diskFunction_smul]; ring
        rw [Pi.zero_apply, sub_eq_add_neg, ← neg_one_smul ℂ q₁, diskFunction_add _ _ hw1,
          diskFunction_smul,
          TauCeti.diskFunction_toeplitz_apply hk_s.1.mem_hardyMultiplierAlgebra q hw1,
          hk_s.2 w hw, hq_d, hq₁_d, ← mul_assoc,
          div_mul_cancel₀ _ (TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hw (hz k))]; ring
    refine ⟨q, ?_, by rw [← hnorm₁, ← hq_eq,
      TauCeti.norm_toeplitz_apply_eq_of_isInnerMultiplier hk_s.1]⟩
    rw [finsetBlaschkeMultiplier, Finset.prod_insert hk, mul_comm, hps,
      ← TauCeti.toeplitz_comp_of_analytic _ _
        ((TauCeti.mem_hardyMultiplierAlgebra_iff _).mp hk_s.1.mem_hardyMultiplierAlgebra),
      ContinuousLinearMap.comp_apply, hq_eq, hq₁]

private lemma norm_sum_smul_sq_le_of_isBesselFamily {v : ℕ → HardySpace} {B : ℝ}
    (hv : InnerProductSpace.IsBesselFamily ℂ v B) (F : Finset ℕ) (c : ℕ → ℂ) :
    ‖∑ k ∈ F, c k • v k‖ ^ 2 ≤ B * ∑ k ∈ F, ‖c k‖ ^ 2 := by
  let c₀ : lp (fun _ : ℕ ↦ ℂ) 2 := ∑ k ∈ F, lp.single 2 k (c k)
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hc₀ : ‖c₀‖ ^ 2 = ∑ k ∈ F, ‖c k‖ ^ 2 := by
    have hn := lp.norm_sum_single (E := fun _ : ℕ ↦ ℂ) (p := 2) (by rw [h2]; positivity) c F
    rw [h2] at hn; simpa [c₀, Real.rpow_two] using hn
  rw [← hv.synthesisCLM_sum_single F c, ← hc₀]
  calc ‖hv.synthesisCLM c₀‖ ^ 2 ≤ (‖hv.synthesisCLM‖ * ‖c₀‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hv.synthesisCLM.le_opNorm c₀) 2
    _ ≤ (√B * ‖c₀‖) ^ 2 := by gcongr; exact hv.norm_synthesisCLM_le
    _ = B * ‖c₀‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hv.nonneg]

/-- Quantitative Carleson Bessel inequality on `TauCeti.HardySpace`: if
`Complex.IsCarlesonSeqWith M z` (`hz : ∀ k, z k ∈ ball (0 : ℂ) 1`), then the normalized Szegő
kernels form a `((72 * 2 ^ 25) * M)`-Bessel family in `TauCeti.HardySpace`. -/
theorem isBesselFamily_normalize_reproducingKernel_of_isCarlesonSeqWith {M : ℝ} {z : ℕ → ℂ}
    (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) (hM : Complex.IsCarlesonSeqWith M z) :
    InnerProductSpace.IsBesselFamily ℂ
      (fun k : ℕ ↦ NormedSpace.normalize (reproducingKernel ⟨z k, hz k⟩))
      ((72 * (2 : ℝ) ^ 25) * M) := by
  have hM0 : 0 ≤ M := (Complex.isCarlesonSeqWith_iff.mp hM).1
  refine InnerProductSpace.isBesselFamily_iff.mpr ⟨by positivity, fun f ↦ ?_⟩
  have hfin : ∀ F : Finset ℕ,
      ∑ n ∈ F, ‖⟪NormedSpace.normalize (reproducingKernel ⟨z n, hz n⟩), f⟫_ℂ‖ ^ 2 ≤
        ((72 * (2 : ℝ) ^ 25) * M) * ‖f‖ ^ 2 := fun F ↦ by
    have hmid : Tendsto (fun r : ℝ ↦ (1 + r) / 2) (𝓝[<] 1) (𝓝[<] 1) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa using ((show Continuous fun r : ℝ ↦ (1 + r) / 2 by fun_prop).tendsto 1).mono_left
          nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r hr; rw [mem_Iio] at hr ⊢; linarith
    have hlim : Tendsto
        (fun r : ℝ ↦ ((72 * (2 : ℝ) ^ 25) * M) *
          Real.circleAverage (fun ζ ↦ ‖f.diskFunction ζ‖ ^ 2) 0 ((1 + r) / 2))
        (𝓝[<] 1) (𝓝 (((72 * (2 : ℝ) ^ 25) * M) * ‖f‖ ^ 2)) :=
      (f.tendsto_circleAverage_norm_sq_diskFunction.comp hmid).const_mul _
    have hev_lt : ∀ᶠ r : ℝ in 𝓝[<] 1, ∀ n ∈ F, ‖z n‖ < r := by
      classical
      induction F using Finset.induction_on with
      | empty => exact Eventually.of_forall fun _ _ hn ↦ absurd hn (Finset.notMem_empty _)
      | @insert n s _ ih =>
        filter_upwards [Ioo_mem_nhdsLT (mem_ball_zero_iff.mp (hz n)), ih] with r hr hs m hm
        exact (Finset.mem_insert.mp hm).elim (fun h ↦ h ▸ hr.1) (hs m)
    refine ge_of_tendsto hlim (((eventually_mem_set.mpr (Ioo_mem_nhdsLT zero_lt_one)).and
      hev_lt).mono fun r ⟨hr, hrF⟩ ↦ ?_)
    set R : ℝ := (1 + r) / 2
    have hR0 : 0 < R := by dsimp [R]; linarith [hr.1]
    have hR1 : R < 1 := by dsimp [R]; linarith [hr.2]
    let g : ℂ → ℝ := fun ζ ↦ ‖f.diskFunction ζ‖
    have hg_cont : ContinuousOn g (ball 0 1) := f.differentiableOn_diskFunction.continuousOn.norm
    have hsph : sphere (0 : ℂ) |R| ⊆ ball (0 : ℂ) 1 :=
      (abs_of_pos hR0).symm ▸ sphere_subset_ball hR1
    have hf_dc : DiffContOnCl ℂ f.diskFunction (ball (0 : ℂ) R) :=
      (f.differentiableOn_diskFunction.mono (closedBall_subset_ball hR1)).diffContOnCl_ball
        subset_rfl
    have hcarl := hM.tsum_planarPoissonIntegral_rescale_sq_le hr
      (hg_cont.mono hsph).circleIntegrable' ((hg_cont.pow 2).mono hsph).circleIntegrable'
    refine (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity)
      (Real.circleAverage_nonneg_of_nonneg fun _ _ ↦ sq_nonneg _))).mp ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
    refine (Finset.sum_le_sum fun n hn ↦ ?_).trans ((_root_.sum_le_tsum F).trans hcarl)
    have hlt : ‖z n‖ < r := hrF n hn
    have hzR : z n ∈ ball (0 : ℂ) R := mem_ball_zero_iff.mpr (by dsimp [R]; linarith [hr.2])
    have hp := norm_le_planarPoissonIntegral hf_dc hzR
    have hlt1 : ‖z n‖ < 1 := mem_ball_zero_iff.mp (hz n)
    simp only [hlt, ↓reduceIte, inner_normalize_reproducingKernel_eq_weightedEvalSeq hz,
      norm_weightedEvalSeq_sq hz, mul_comm (1 - ‖z n‖ ^ 2)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) hp 2) (by nlinarith [norm_nonneg (z n)]))
  have hs := summable_of_sum_le (fun _ ↦ sq_nonneg _) hfin; exact ⟨hs, hs.tsum_le_of_sum_le hfin⟩

/-- Every Carleson sequence `z` in `ball (0 : ℂ) 1` induces a Bessel family of normalized Szegő
reproducing kernels in `TauCeti.HardySpace`. -/
theorem isBesselFamily_normalize_reproducingKernel_of_isCarlesonSeq {z : ℕ → ℂ}
    (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) (hc : Complex.IsCarlesonSeq z) :
    ∃ B : ℝ, InnerProductSpace.IsBesselFamily ℂ
      (fun k : ℕ ↦ NormedSpace.normalize (reproducingKernel ⟨z k, hz k⟩)) B :=
  let ⟨M, hM⟩ := Complex.isCarlesonSeq_iff.mp hc
  ⟨(72 * (2 : ℝ) ^ 25) * M, isBesselFamily_normalize_reproducingKernel_of_isCarlesonSeqWith hz hM⟩

/-- Every uniformly separated sequence `z` induces a Bessel family of normalized Szegő kernels. -/
theorem isBesselFamily_normalize_reproducingKernel_of_isUniformlySeparatedSeq {z : ℕ → ℂ}
    (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) (hsep : Complex.IsUniformlySeparatedSeq z) :
    ∃ B : ℝ, InnerProductSpace.IsBesselFamily ℂ
      (fun k : ℕ ↦ NormedSpace.normalize (reproducingKernel ⟨z k, hz k⟩)) B :=
  isBesselFamily_normalize_reproducingKernel_of_isCarlesonSeq hz
    (isCarlesonSeq_of_isUniformlySeparatedSeq hsep)

/-- Every Carleson sequence `z` maps every `f : TauCeti.HardySpace` into `ℓ²(ℕ)`. -/
theorem memℓp_weightedEvalSeq_of_isCarlesonSeq {z : ℕ → ℂ} (hc : Complex.IsCarlesonSeq z)
    (f : HardySpace) : Memℓp (weightedEvalSeq z f) 2 := by
  have hz := (Complex.isCarlesonSeqWith_iff.mp (Classical.choose_spec
    (Complex.isCarlesonSeq_iff.mp hc))).2.1
  obtain ⟨_, hv⟩ := isBesselFamily_normalize_reproducingKernel_of_isCarlesonSeq hz hc
  simpa only [inner_normalize_reproducingKernel_eq_weightedEvalSeq hz] using hv.memℓp f

/-- Every Carleson sequence `z` satisfies `Memℓp (fun k : ℕ ↦ √(1 - ‖z k‖ ^ 2)) 2`. -/
theorem memℓp_sqrt_one_sub_norm_sq_of_isCarlesonSeq {z : ℕ → ℂ}
    (hc : Complex.IsCarlesonSeq z) : Memℓp (fun k : ℕ ↦ √(1 - ‖z k‖ ^ 2)) 2 := by
  obtain ⟨M, hM⟩ := Complex.isCarlesonSeq_iff.mp hc
  have hz := (Complex.isCarlesonSeqWith_iff.mp hM).2.1
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  refine memℓp_gen (hM.summable_one_sub_norm_sq.1.congr fun k ↦ ?_)
  have hlt : ‖z k‖ < 1 := mem_ball_zero_iff.mp (hz k)
  rw [h2, Real.rpow_two, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (by nlinarith [norm_nonneg (z k)])]

/-- Every uniformly separated sequence `z` satisfies `Memℓp (fun k : ℕ ↦ √(1 - ‖z k‖ ^ 2)) 2`. -/
theorem memℓp_sqrt_one_sub_norm_sq_of_isUniformlySeparatedSeq {z : ℕ → ℂ}
    (hz : Complex.IsUniformlySeparatedSeq z) : Memℓp (fun k : ℕ ↦ √(1 - ‖z k‖ ^ 2)) 2 :=
  memℓp_sqrt_one_sub_norm_sq_of_isCarlesonSeq (isCarlesonSeq_of_isUniformlySeparatedSeq hz)

private lemma exists_lagrange_blaschke_test_fn {z : ℕ → ℂ} (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1)
    {B δ : ℝ} (hB_pos : 0 < B) (hδ : 0 < δ)
    (hv : InnerProductSpace.IsBesselFamily ℂ
      (fun k : ℕ ↦ NormedSpace.normalize (reproducingKernel ⟨z k, hz k⟩)) B)
    (F : Finset ℕ) (c : ℕ → ℂ)
    (hβ_ge : ∀ k ∈ F, δ ≤ ‖∏ j ∈ F.erase k, (z k - z j) / (1 - starRingEnd ℂ (z j) * z k)‖) :
    ∃ ψ : HardySpace,
      (∀ n ∈ F, ⟪NormedSpace.normalize (reproducingKernel ⟨z n, hz n⟩), ψ⟫_ℂ = c n) ∧
      ‖ψ‖ ^ 2 ≤ B * (δ⁻¹ ^ 2 * ∑ n ∈ F, ‖c n‖ ^ 2) := by
  classical
  let kVec : ℕ → HardySpace := fun k ↦ NormedSpace.normalize (reproducingKernel ⟨z k, hz k⟩)
  let β : ℕ → ℂ := fun k ↦ ∏ j ∈ F.erase k, (z k - z j) / (1 - starRingEnd ℂ (z j) * z k)
  let d : ℕ → ℂ := fun k ↦ if k ∈ F then c k / β k else 0
  let ψ := ∑ k ∈ F, d k • TauCeti.toeplitz (finsetBlaschkeMultiplier hz (F.erase k)) (kVec k)
  let φ := ∑ k ∈ F, starRingEnd ℂ (d k) • kVec k
  refine ⟨ψ, fun n hn ↦ ?_, ?_⟩
  · rw [show ψ = ∑ k ∈ F, d k • TauCeti.toeplitz (finsetBlaschkeMultiplier hz (F.erase k))
      (kVec k) from rfl, inner_sum (𝕜 := ℂ) (E := HardySpace)]
    have hterm : ∀ k ∈ F,
        ⟪kVec n, d k • TauCeti.toeplitz (finsetBlaschkeMultiplier hz (F.erase k)) (kVec k)⟫_ℂ =
          if k = n then c n else 0 := fun k hk ↦ by
      rw [inner_smul_right (E := HardySpace), inner_normalize_reproducingKernel,
        (finsetBlaschkeMultiplier_spec hz (F.erase k)).2.2 (kVec k) (hz n)]
      by_cases hkn : k = n
      · subst hkn
        have hself : (√(1 - ‖z k‖ ^ 2) : ℂ) * (kVec k).diskFunction (z k) = 1 :=
          (inner_normalize_reproducingKernel ⟨z k, hz k⟩ (kVec k)).symm.trans
            (inner_self_eq_one_of_norm_eq_one (norm_normalize_reproducingKernel ⟨z k, hz k⟩))
        have hβ_ne : β k ≠ 0 := norm_ne_zero_iff.mp (hδ.trans_le (hβ_ge k hk)).ne'
        simp only [↓reduceIte, d, hk]
        calc (c k / β k) * ((√(1 - ‖z k‖ ^ 2) : ℂ) * (β k * (kVec k).diskFunction (z k)))
            = ((c k / β k) * β k) * ((√(1 - ‖z k‖ ^ 2) : ℂ) * (kVec k).diskFunction (z k)) := by
              ring
          _ = c k := by rw [div_mul_cancel₀ _ hβ_ne, hself, mul_one]
      · simp only [hkn, ↓reduceIte]
        rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hkn, hn⟩) (by simp),
          zero_mul, mul_zero, mul_zero]
    rw [Finset.sum_congr rfl hterm]; simp [hn]
  · have hψ_eq_φ : ‖ψ‖ ^ 2 = ‖φ‖ ^ 2 := by
      rw [← Submodule.norm_coe ψ, ← Submodule.norm_coe φ,
        ← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq]
      have hψ_ae : ((ψ : L2T) : UnitAddCircle → ℂ) =ᵐ[μT] fun t ↦
          ∑ k ∈ F, d k * ((∏ j ∈ F.erase k, singleBlaschkeFn (z j) t) *
            ((√(1 - ‖z k‖ ^ 2) : ℂ) * (1 - starRingEnd ℂ (z k) * toC t)⁻¹)) :=
        coe_finset_sum_hardy_ae_eq F _ _ fun k _ ↦ by
          have hsp := finsetBlaschkeMultiplier_spec hz (F.erase k); rw [Submodule.coe_smul]
          filter_upwards [Lp.coeFn_smul (d k) ((TauCeti.toeplitz
            (finsetBlaschkeMultiplier hz (F.erase k)) (kVec k) : HardySpace) : L2T),
            (TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra
              hsp.1.mem_hardyMultiplierAlgebra (kVec k)) ▸
              Lp.multiplicationOperator_ae (finsetBlaschkeMultiplier hz (F.erase k))
                ((kVec k : HardySpace) : L2T),
            hsp.2.1, coe_normalize_reproducingKernel_ae_eq ⟨z k, hz k⟩] with t hsm hmul hbf hrk
          rw [hsm, Pi.smul_apply, smul_eq_mul, hmul, smul_eq_mul, hbf, hrk]
      have hφ_ae : ((φ : L2T) : UnitAddCircle → ℂ) =ᵐ[μT] fun t ↦
          ∑ k ∈ F, starRingEnd ℂ (d k) *
            ((√(1 - ‖z k‖ ^ 2) : ℂ) * (1 - starRingEnd ℂ (z k) * toC t)⁻¹) :=
        coe_finset_sum_hardy_ae_eq F _ _ fun k _ ↦ by
          rw [Submodule.coe_smul]
          filter_upwards [Lp.coeFn_smul (starRingEnd ℂ (d k)) ((kVec k : HardySpace) : L2T),
            coe_normalize_reproducingKernel_ae_eq ⟨z k, hz k⟩] with t hsm hrk
          rw [hsm, Pi.smul_apply, smul_eq_mul, hrk]
      refine integral_congr_ae (hψ_ae.mp (hφ_ae.mono fun t htφ htψ ↦ ?_))
      dsimp only; rw [htψ, htφ]; dsimp only
      set ζ : ℂ := toC t; have hζ_norm : ‖ζ‖ = 1 := Circle.norm_coe _
      have hζ_ne : ζ ≠ 0 := Circle.coe_ne_zero _
      have hζ_conj : ζ * starRingEnd ℂ ζ = 1 := by rw [Complex.mul_conj', hζ_norm]; simp
      let P : ℂ := ∏ j ∈ F, singleBlaschkeFn (z j) t
      have hP_norm : ‖P‖ = 1 := by
        dsimp [P]; rw [norm_prod]; exact Finset.prod_eq_one fun j _ ↦ norm_singleBlaschkeFn (hz j) t
      have hterm_id : ∀ k ∈ F,
          d k * ((∏ j ∈ F.erase k, singleBlaschkeFn (z j) t) *
            ((√(1 - ‖z k‖ ^ 2) : ℂ) * (1 - starRingEnd ℂ (z k) * ζ)⁻¹)) =
            (P * ζ⁻¹) * starRingEnd ℂ (starRingEnd ℂ (d k) *
              ((√(1 - ‖z k‖ ^ 2) : ℂ) * (1 - starRingEnd ℂ (z k) * ζ)⁻¹)) := fun k hk ↦ by
        have hzk1 : ‖z k‖ < 1 := mem_ball_zero_iff.mp (hz k)
        have hden1 := TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hζ_norm.le hzk1
        have hnum1 : ζ - z k ≠ 0 := sub_ne_zero.mpr fun heq ↦ by
          rw [← heq, hζ_norm] at hzk1; exact lt_irrefl 1 hzk1
        have hsplit : singleBlaschkeFn (z k) t * ∏ j ∈ F.erase k, singleBlaschkeFn (z j) t = P :=
          Finset.mul_prod_erase F (fun j ↦ singleBlaschkeFn (z j) t) hk
        have herase : ∏ j ∈ F.erase k, singleBlaschkeFn (z j) t =
            P * ((1 - starRingEnd ℂ (z k) * ζ) / (ζ - z k)) := by
          dsimp [singleBlaschkeFn] at hsplit
          exact (eq_div_of_mul_eq (div_ne_zero hnum1 hden1)
            (mul_comm ((ζ - z k) / (1 - starRingEnd ℂ (z k) * ζ)) _ ▸ hsplit)).trans
            (by field_simp [hnum1, hden1])
        have hconj_den : ζ * starRingEnd ℂ (1 - starRingEnd ℂ (z k) * ζ) = ζ - z k := by
          rw [map_sub, map_one, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
          linear_combination -z k * hζ_conj
        have hconj_ne : starRingEnd ℂ (1 - starRingEnd ℂ (z k) * ζ) ≠ 0 := star_ne_zero.mpr hden1
        rw [herase, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, map_mul,
          Complex.conj_ofReal, map_inv₀]
        calc d k * (P * ((1 - starRingEnd ℂ (z k) * ζ) / (ζ - z k)) *
              ((√(1 - ‖z k‖ ^ 2) : ℂ) * (1 - starRingEnd ℂ (z k) * ζ)⁻¹))
            = d k * P * (√(1 - ‖z k‖ ^ 2) : ℂ) /
                (ζ * starRingEnd ℂ (1 - starRingEnd ℂ (z k) * ζ)) := by
              rw [hconj_den]; field_simp [hnum1, hden1]
          _ = P * ζ⁻¹ * (d k * ((√(1 - ‖z k‖ ^ 2) : ℂ) *
                (starRingEnd ℂ (1 - starRingEnd ℂ (z k) * ζ))⁻¹)) := by field_simp [hζ_ne, hconj_ne]
      rw [Finset.sum_congr rfl hterm_id, ← Finset.mul_sum, ← map_sum, norm_mul, norm_mul, hP_norm,
        norm_inv, hζ_norm, inv_one, mul_one, one_mul, Complex.norm_conj]
    rw [hψ_eq_φ]
    refine (norm_sum_smul_sq_le_of_isBesselFamily hv F (fun k ↦ starRingEnd ℂ (d k))).trans
      (mul_le_mul_of_nonneg_left ?_ hB_pos.le)
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ ?_
    simp only [Complex.norm_conj, d, hk, ↓reduceIte, norm_div, div_pow]
    rw [div_eq_mul_inv, mul_comm, inv_pow]
    exact mul_le_mul_of_nonneg_right
      (inv_anti₀ (pow_pos hδ 2) (pow_le_pow_left₀ hδ.le (hβ_ge k hk) 2)) (sq_nonneg _)

private lemma isRieszSequence_of_isUniformlySeparatedSeq {z : ℕ → ℂ}
    (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) (hsep : Complex.IsUniformlySeparatedSeq z) :
    ∃ A B : ℝ, InnerProductSpace.IsRieszSequence ℂ
      (fun k : ℕ ↦ NormedSpace.normalize (reproducingKernel ⟨z k, hz k⟩)) A B := by
  classical
  let kVec : ℕ → HardySpace := fun k ↦ NormedSpace.normalize (reproducingKernel ⟨z k, hz k⟩)
  obtain ⟨B₀, hv₀⟩ := isBesselFamily_normalize_reproducingKernel_of_isUniformlySeparatedSeq hz hsep
  let B : ℝ := max B₀ 1; have hB_pos : 0 < B := lt_max_of_lt_right zero_lt_one
  have hv : InnerProductSpace.IsBesselFamily ℂ kVec B := hv₀.mono (le_max_left B₀ 1)
  rcases Complex.isUniformlySeparatedSeq_iff.mp hsep with ⟨_, δ, hδ, hprod⟩
  let A : ℝ := min B (δ ^ 2 / B)
  refine ⟨A, B, InnerProductSpace.isRieszSequence_iff_finset.mpr ⟨lt_min hB_pos (by positivity),
    min_le_left _ _, fun F c ↦ ⟨?_, norm_sum_smul_sq_le_of_isBesselFamily hv F c⟩⟩⟩
  set S : ℝ := ∑ n ∈ F, ‖c n‖ ^ 2
  by_cases hS0 : S = 0
  · rw [hS0, mul_zero]; exact sq_nonneg _
  have hS_pos : 0 < S := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hS0)
  have hβ_ge : ∀ k ∈ F,
      δ ≤ ‖∏ j ∈ F.erase k, (z k - z j) / (1 - starRingEnd ℂ (z j) * z k)‖ := fun k _ ↦ by
    have hterm : ∀ j ∈ F.erase k, ‖(z k - z j) / (1 - starRingEnd ℂ (z j) * z k)‖ =
        TauCeti.pseudoHyperbolicExpr (z j) (z k) := fun j _ ↦ by
      rw [norm_div, TauCeti.pseudoHyperbolicExpr_comm,
        TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm]
    rw [norm_prod, Finset.prod_congr rfl hterm, ← Finset.filter_ne',
      ← Finset.prod_subtype_eq_prod_filter]
    obtain ⟨hm, hge⟩ := hprod k; refine hge.trans (le_of_tendsto hm.hasProd ?_)
    filter_upwards [Filter.eventually_ge_atTop (F.subtype fun j ↦ j ≠ k)] with t hst
    exact Finset.prod_le_prod_of_subset_of_le_one₀ hst
      (fun j _ ↦ TauCeti.pseudoHyperbolicExpr_nonneg (z j.val) (z k))
      (fun j _ _ ↦ (TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball (hz j.val) (hz k)).le)
  obtain ⟨ψ, hbio, hψ_le⟩ := exists_lagrange_blaschke_test_fn hz hB_pos hδ hv F c hβ_ge
  set v : HardySpace := ∑ n ∈ F, c n • kVec n
  have hvψ : RCLike.re ⟪v, ψ⟫_ℂ = S := by
    rw [show v = ∑ n ∈ F, c n • kVec n from rfl, show S = ∑ n ∈ F, ‖c n‖ ^ 2 from rfl,
      sum_inner (𝕜 := ℂ) (E := HardySpace), map_sum]
    exact Finset.sum_congr rfl fun n hn ↦ by
      rw [inner_smul_left (E := HardySpace), hbio n hn, Complex.conj_mul', ← Complex.ofReal_pow]
      exact Complex.ofReal_re (‖c n‖ ^ 2)
  have hcs1 : S ≤ ‖v‖ * ‖ψ‖ := hvψ ▸ (RCLike.re_le_norm _).trans (norm_inner_le_norm v ψ)
  have hcs2 : S * S ≤ S * ((B / δ ^ 2) * ‖v‖ ^ 2) :=
    calc S * S = (‖v‖ * ‖ψ‖) ^ 2 - ((‖v‖ * ‖ψ‖) ^ 2 - S ^ 2) := by ring
      _ ≤ ‖v‖ ^ 2 * ‖ψ‖ ^ 2 := by linarith [pow_le_pow_left₀ hS_pos.le hcs1 2, mul_pow ‖v‖ ‖ψ‖ 2]
      _ ≤ ‖v‖ ^ 2 * (B * (δ⁻¹ ^ 2 * S)) := mul_le_mul_of_nonneg_left hψ_le (sq_nonneg _)
      _ = S * ((B / δ ^ 2) * ‖v‖ ^ 2) := by rw [inv_pow, div_eq_mul_inv]; ring
  have hpos_bd : 0 < B / δ ^ 2 := by positivity
  refine (mul_le_mul_of_nonneg_right (min_le_right B (δ ^ 2 / B)) hS_pos.le).trans ?_
  calc (δ ^ 2 / B) * S = (B / δ ^ 2)⁻¹ * S := by rw [inv_div]
    _ ≤ (B / δ ^ 2)⁻¹ * ((B / δ ^ 2) * ‖v‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left hcs2 hS_pos) (inv_nonneg.mpr hpos_bd.le)
    _ = ‖v‖ ^ 2 := inv_mul_cancel_left₀ hpos_bd.ne' _

private lemma isUniformlySeparatedSeq_of_isRieszSequence {z : ℕ → ℂ}
    (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) {A B : ℝ}
    (hr : InnerProductSpace.IsRieszSequence ℂ
      (fun k : ℕ ↦ NormedSpace.normalize (reproducingKernel ⟨z k, hz k⟩)) A B) :
    Complex.IsUniformlySeparatedSeq z := by
  classical
  let kVec : ℕ → HardySpace := fun k ↦ NormedSpace.normalize (reproducingKernel ⟨z k, hz k⟩)
  have hA : 0 < A := (InnerProductSpace.isRieszSequence_iff.mp hr).1
  have hinj : Function.Injective z := fun m n hmn ↦
    hr.linearIndependent.injective (by congr 2; exact Subtype.ext hmn)
  refine Complex.isUniformlySeparatedSeq_iff.mpr ⟨hz, √A, Real.sqrt_pos.mpr hA, fun n ↦ ?_⟩
  have hfin_prod : ∀ F' : Finset {j : ℕ // j ≠ n},
      √A ≤ ∏ j ∈ F', TauCeti.pseudoHyperbolicExpr (z j.val) (z n) := fun F' ↦ by
    let F : Finset ℕ := F'.map ⟨Subtype.val, Subtype.val_injective⟩
    have hnF : n ∉ F := by simp [F]
    set V : Submodule ℂ HardySpace := Submodule.span ℂ (kVec '' (F : Set ℕ))
    let w : HardySpace := V.starProjection (kVec n); let h : HardySpace := kVec n - w
    have hex_sum : ∀ v ∈ V, ∃ c : ℕ → ℂ, ∑ j ∈ F, c j • kVec j = v := fun v hv_mem ↦ by
      induction hv_mem using Submodule.span_induction with
      | mem _ hx =>
        rcases hx with ⟨j, hj, rfl⟩
        exact ⟨fun i ↦ if i = j then 1 else 0, by simp [Finset.mem_coe.mp hj]⟩
      | zero => exact ⟨0, by simp⟩
      | add _ _ _ _ h1 h2 =>
        rcases h1 with ⟨c₁, rfl⟩; rcases h2 with ⟨c₂, rfl⟩
        exact ⟨c₁ + c₂, by simp [add_smul, Finset.sum_add_distrib]⟩
      | smul a _ _ h1 =>
        rcases h1 with ⟨c₁, rfl⟩; exact ⟨a • c₁, by simp [Finset.smul_sum, smul_smul]⟩
    obtain ⟨c, hw_sum⟩ := hex_sum w (Submodule.starProjection_apply_mem V (kVec n))
    let b : ℕ → ℂ := fun j ↦ if j = n then 1 else -c j
    have hb_sum : ∑ j ∈ insert n F, b j • kVec j = h := by
      have hrest : ∑ j ∈ F, b j • kVec j = -w := by
        rw [← hw_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j hj ↦ by
          simp only [b, show j ≠ n from fun heq ↦ hnF (heq ▸ hj), ↓reduceIte]
          exact neg_smul (c j) (kVec j)
      rw [Finset.sum_insert hnF, hrest]; simp [b, h, sub_eq_add_neg]
    have hA_le_h : A ≤ ‖h‖ ^ 2 := by
      have hlow := hr.le_norm_sum_sq (insert n F) b; rw [hb_sum, Finset.sum_insert hnF] at hlow
      have h1 : (1 : ℝ) ≤ ‖b n‖ ^ 2 + ∑ j ∈ F, ‖b j‖ ^ 2 := by
        simp only [b, ↓reduceIte, norm_one, one_pow]
        linarith [Finset.sum_nonneg fun (j : ℕ) (_ : j ∈ F) ↦ sq_nonneg ‖b j‖]
      nlinarith
    have hh_ge : √A ≤ ‖h‖ := Real.sqrt_sq (norm_nonneg h) ▸ Real.sqrt_le_sqrt hA_le_h
    have hh_pos : 0 < ‖h‖ := (Real.sqrt_pos.mpr hA).trans_le hh_ge
    have horth_V : ∀ v ∈ V, ⟪v, h⟫_ℂ = 0 := fun v hv_mem ↦
      inner_eq_zero_symm.mp (Submodule.starProjection_inner_eq_zero (kVec n) v hv_mem)
    have hh_zeros : ∀ j ∈ F, h.diskFunction (z j) = 0 := fun j hj ↦ by
      have h0 : ⟪kVec j, h⟫_ℂ = 0 := horth_V (kVec j) (Submodule.subset_span ⟨j, hj, rfl⟩)
      rw [inner_normalize_reproducingKernel] at h0
      have hlt : ‖z j‖ < 1 := mem_ball_zero_iff.mp (hz j)
      exact (mul_eq_zero.mp h0).resolve_left
        (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by nlinarith [norm_nonneg (z j)])).ne')
    obtain ⟨q, hq_eq, hq_norm⟩ :=
      exists_finsetBlaschkeMultiplier_eq_of_diskFunction_eq_zero hz hinj F h hh_zeros
    have h1 : ‖⟪kVec n, h⟫_ℂ‖ = ‖h‖ ^ 2 := by
      have hkn : ⟪kVec n, h⟫_ℂ = ((‖h‖ ^ 2 : ℝ) : ℂ) := by
        rw [show kVec n = h + w by simp [h], inner_add_left,
          horth_V w (Submodule.starProjection_apply_mem V (kVec n)), add_zero,
          inner_self_eq_norm_sq_to_K]; push_cast; rfl
      rw [hkn, Complex.norm_of_nonneg (sq_nonneg ‖h‖)]
    have h2 : ⟪kVec n, h⟫_ℂ =
        (∏ j ∈ F, (z n - z j) / (1 - starRingEnd ℂ (z j) * z n)) * ⟪kVec n, q⟫_ℂ := by
      rw [← hq_eq, inner_normalize_reproducingKernel,
        (finsetBlaschkeMultiplier_spec hz F).2.2 q (hz n), inner_normalize_reproducingKernel]; ring
    have hprod_norm : ‖∏ j ∈ F, (z n - z j) / (1 - starRingEnd ℂ (z j) * z n)‖ =
        ∏ j ∈ F, TauCeti.pseudoHyperbolicExpr (z j) (z n) := by
      rw [norm_prod]; exact Finset.prod_congr rfl fun j _ ↦ by
        rw [norm_div, TauCeti.pseudoHyperbolicExpr_comm,
          TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm]
    have hnorm_sq : ‖h‖ ^ 2 ≤ (∏ j ∈ F, TauCeti.pseudoHyperbolicExpr (z j) (z n)) * ‖h‖ := by
      rw [← h1, h2, norm_mul, hprod_norm]
      exact (mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _)
        (Finset.prod_nonneg fun _ _ ↦ TauCeti.pseudoHyperbolicExpr_nonneg _ _)).trans_eq
        (by rw [norm_normalize_reproducingKernel, one_mul, hq_norm])
    have hF_eq : ∏ j ∈ F, TauCeti.pseudoHyperbolicExpr (z j) (z n) =
        ∏ j ∈ F', TauCeti.pseudoHyperbolicExpr (z j.val) (z n) := by simp [F]
    exact hh_ge.trans (hF_eq ▸ le_of_mul_le_mul_right (by simpa [sq] using hnorm_sq) hh_pos)
  let r : {j : ℕ // j ≠ n} → ℝ := fun j ↦ TauCeti.pseudoHyperbolicExpr (z j.val) (z n)
  have hr0 : ∀ j, 0 ≤ r j := fun j ↦ TauCeti.pseudoHyperbolicExpr_nonneg _ _
  have hr1 : ∀ j, r j ≤ 1 := fun j ↦
    (TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball (hz j.val) (hz n)).le
  have hsum_1sub : Summable (fun j ↦ 1 - r j) :=
    summable_of_sum_le (fun j ↦ sub_nonneg.mpr (hr1 j)) (c := -Real.log (√A)) fun F' ↦ by
      have hexp : √A ≤ Real.exp (-(∑ j ∈ F', (1 - r j))) :=
        calc √A ≤ ∏ j ∈ F', r j := hfin_prod F'
          _ ≤ ∏ j ∈ F', Real.exp (-(1 - r j)) := Finset.prod_le_prod₀ (fun j _ ↦ hr0 j)
              fun j _ ↦ by linarith [Real.add_one_le_exp (-(1 - r j))]
          _ = Real.exp (-(∑ j ∈ F', (1 - r j))) := by rw [← Real.exp_sum, Finset.sum_neg_distrib]
      have hlog := Real.log_le_log (Real.sqrt_pos.mpr hA) hexp; rw [Real.log_exp] at hlog; linarith
  have hnorm_sum : Summable (fun j ↦ ‖r j - 1‖) := hsum_1sub.congr fun j ↦ by
    rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (hr1 j)), neg_sub]
  have hm : Multipliable r := by simpa using multipliable_one_add_of_summable hnorm_sum
  exact ⟨hm, ge_of_tendsto hm.hasProd (Eventually.of_forall hfin_prod)⟩

/-- **Shapiro–Shields Riesz-sequence characterization**: for `z : ℕ → ℂ` in `ball (0 : ℂ) 1`, the
normalized Szegő kernels form a Riesz sequence iff `z` is uniformly Blaschke separated. -/
theorem isRieszSequence_normalize_reproducingKernel_iff {z : ℕ → ℂ}
    (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) :
    (∃ A B : ℝ, InnerProductSpace.IsRieszSequence ℂ
      (fun k : ℕ ↦ NormedSpace.normalize (reproducingKernel ⟨z k, hz k⟩)) A B) ↔
      Complex.IsUniformlySeparatedSeq z :=
  ⟨fun ⟨_, _, hr⟩ ↦ isUniformlySeparatedSeq_of_isRieszSequence hz hr,
    isRieszSequence_of_isUniformlySeparatedSeq hz⟩

/-- Equivalence between the Riesz-sequence property of normalized Szegő kernels and well-defined
surjectivity of `weightedEvalSeq z` from `TauCeti.HardySpace` onto `ℓ²(ℕ)`. -/
theorem isRieszSequence_normalize_reproducingKernel_iff_memℓp_and_surjective {z : ℕ → ℂ}
    (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) :
    (∃ A B : ℝ, InnerProductSpace.IsRieszSequence ℂ
      (fun k : ℕ ↦ NormedSpace.normalize (reproducingKernel ⟨z k, hz k⟩)) A B) ↔
      (∀ f : HardySpace, Memℓp (weightedEvalSeq z f) 2) ∧
        ∀ c : lp (fun _ : ℕ ↦ ℂ) 2, ∃ f : HardySpace, ∀ k : ℕ, weightedEvalSeq z f k = c k := by
  let kVec : ℕ → HardySpace := fun k ↦ NormedSpace.normalize (reproducingKernel ⟨z k, hz k⟩)
  refine ⟨fun ⟨A, B, hr⟩ ↦ ?_, fun ⟨hmem, hsurj⟩ ↦ ?_⟩
  · obtain ⟨hv, hmom⟩ := (InnerProductSpace.isRieszSequence_iff_bessel_and_moment
      (InnerProductSpace.isRieszSequence_iff.mp hr).1
      (InnerProductSpace.isRieszSequence_iff.mp hr).2.1).mp hr
    refine ⟨fun f ↦ ?_, fun c ↦ ?_⟩
    · simpa only [inner_normalize_reproducingKernel_eq_weightedEvalSeq hz] using hv.memℓp f
    · obtain ⟨f, hf, _⟩ := hmom c
      exact ⟨f, fun k ↦ (inner_normalize_reproducingKernel_eq_weightedEvalSeq hz f k).symm.trans
        (hf k)⟩
  · let truncCLM : ℕ → HardySpace →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := fun N ↦ ∑ k ∈ Finset.range N,
      (lp.singleContinuousLinearMap ℂ (fun _ : ℕ ↦ ℂ) 2 k).comp (innerSL ℂ (kVec k))
    have htrunc_apply : ∀ (N : ℕ) (f : HardySpace) (j : ℕ),
        (truncCLM N f : ℕ → ℂ) j = if j < N then weightedEvalSeq z f j else 0 := fun N f j ↦ by
      rw [← lp.evalCLM_apply (𝕜 := ℂ) j (truncCLM N f)]
      simp only [truncCLM, sum_apply, ContinuousLinearMap.comp_apply,
        lp.singleContinuousLinearMap_apply, innerSL_apply_apply, map_sum, lp.evalCLM_apply,
        lp.single_apply, Pi.single_apply, Finset.sum_ite_eq]
      by_cases hj : j < N
      · simp only [Finset.mem_range.mpr hj, hj, ↓reduceIte]
        exact inner_normalize_reproducingKernel_eq_weightedEvalSeq hz f j
      · simp [show j ∉ Finset.range N from fun hm ↦ hj (Finset.mem_range.mp hm), hj]
    have hbdd : ∀ f : HardySpace, ∃ M : ℝ, ∀ N : ℕ, ‖truncCLM N f‖ ≤ M := fun f ↦
      ⟨‖(⟨weightedEvalSeq z f, hmem f⟩ : lp (fun _ : ℕ ↦ ℂ) 2)‖, fun N ↦
        lp.norm_mono two_ne_zero fun j ↦ by
          rw [htrunc_apply]; by_cases hj : j < N
          · simp [hj]
          · simp only [hj, ↓reduceIte, norm_zero]; exact norm_nonneg (weightedEvalSeq z f j)⟩
    obtain ⟨C, hC⟩ := banach_steinhaus hbdd; let C₀ : ℝ := max C 0
    have hv : InnerProductSpace.IsBesselFamily ℂ kVec (C₀ ^ 2) := by
      refine InnerProductSpace.isBesselFamily_iff.mpr ⟨sq_nonneg C₀, fun f ↦ ?_⟩
      have hfin : ∀ F : Finset ℕ, ∑ k ∈ F, ‖⟪kVec k, f⟫_ℂ‖ ^ 2 ≤ C₀ ^ 2 * ‖f‖ ^ 2 := fun F ↦ by
        obtain ⟨N, hFN⟩ := Finset.exists_nat_subset_range F
        have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
        have hnorm_sq : ‖truncCLM N f‖ ^ 2 = ∑ k ∈ Finset.range N, ‖⟪kVec k, f⟫_ℂ‖ ^ 2 := by
          have hsum : truncCLM N f = ∑ k ∈ Finset.range N, lp.single 2 k ⟪kVec k, f⟫_ℂ := by
            simp [truncCLM, lp.singleContinuousLinearMap_apply]
          have hn := lp.norm_sum_single (E := fun _ : ℕ ↦ ℂ) (p := 2) (by rw [h2]; positivity)
            (fun k ↦ ⟪kVec k, f⟫_ℂ) (Finset.range N)
          rw [h2] at hn; simpa [hsum, Real.rpow_two] using hn
        have hop : ‖truncCLM N f‖ ≤ C₀ * ‖f‖ := ((truncCLM N).le_opNorm f).trans
          (mul_le_mul_of_nonneg_right ((hC N).trans (le_max_left C 0)) (norm_nonneg f))
        exact (Finset.sum_le_sum_of_subset_of_nonneg hFN fun _ _ _ ↦ sq_nonneg _).trans
          (hnorm_sq ▸ (pow_le_pow_left₀ (norm_nonneg _) hop 2).trans_eq (mul_pow _ _ 2))
      have hs := summable_of_sum_le (fun _ ↦ sq_nonneg _) hfin
      exact ⟨hs, hs.tsum_le_of_sum_le hfin⟩
    have hsurj_clm : Function.Surjective hv.analysisCLM := fun c ↦
      let ⟨f, hf⟩ := hsurj c
      ⟨f, lp.ext (funext fun k ↦ by
        rw [hv.analysisCLM_apply, inner_normalize_reproducingKernel_eq_weightedEvalSeq hz, hf k])⟩
    obtain ⟨K, hK, hpre⟩ := hv.analysisCLM.exists_preimage_norm_le hsurj_clm
    refine ⟨(K ^ 2)⁻¹, max (K ^ 2)⁻¹ (C₀ ^ 2),
      (InnerProductSpace.isRieszSequence_iff_bessel_and_moment (inv_pos.mpr (pow_pos hK 2))
        (le_max_left _ _)).mpr ⟨hv.mono (le_max_right _ _), fun c ↦ ?_⟩⟩
    obtain ⟨f, hf_eq, hf_norm⟩ := hpre c
    refine ⟨f, fun k ↦ ?_,
      (pow_le_pow_left₀ (norm_nonneg f) hf_norm 2).trans_eq (by rw [inv_inv, mul_pow])⟩
    simpa only [hv.analysisCLM_apply] using congrArg (fun x : lp (fun _ : ℕ ↦ ℂ) 2 ↦ x k) hf_eq

/-- **Shapiro–Shields weighted $H^2(\mathbb{D})$ interpolation theorem**: for `z : ℕ → ℂ` in
`ball (0 : ℂ) 1`, `weightedEvalSeq z` maps `TauCeti.HardySpace` into `ℓ²(ℕ)` and surjects onto
`ℓ²(ℕ)` if and only if `z` is uniformly Blaschke separated. -/
theorem weightedEvalSeq_memℓp_and_surjective_iff_isUniformlySeparatedSeq {z : ℕ → ℂ}
    (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) :
    ((∀ f : HardySpace, Memℓp (weightedEvalSeq z f) 2) ∧
      ∀ c : lp (fun _ : ℕ ↦ ℂ) 2, ∃ f : HardySpace, ∀ k : ℕ, weightedEvalSeq z f k = c k) ↔
      Complex.IsUniformlySeparatedSeq z :=
  (isRieszSequence_normalize_reproducingKernel_iff_memℓp_and_surjective hz).symm.trans
    (isRieszSequence_normalize_reproducingKernel_iff hz)

/-- Bundled bounded $\mathbb{C}$-linear weighted evaluation operator
$\Phi_Z : H^2(\mathbb{D}) \to \ell^2(\mathbb{N})$ for a uniformly separated sequence `z : ℕ → ℂ`. -/
def weightedEvalCLM {z : ℕ → ℂ} (hz : Complex.IsUniformlySeparatedSeq z) :
    HardySpace →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  (Classical.choose_spec (isBesselFamily_normalize_reproducingKernel_of_isUniformlySeparatedSeq
    (Complex.isUniformlySeparatedSeq_iff.mp hz).1 hz)).analysisCLM

/-- Definitional unfolding of `TauCeti.HardySpace.weightedEvalCLM`. -/
theorem weightedEvalCLM_def {z : ℕ → ℂ} (hz : Complex.IsUniformlySeparatedSeq z) :
    weightedEvalCLM hz =
      (Classical.choose_spec (isBesselFamily_normalize_reproducingKernel_of_isUniformlySeparatedSeq
        (Complex.isUniformlySeparatedSeq_iff.mp hz).1 hz)).analysisCLM := by rfl

@[simp, grind =] theorem weightedEvalCLM_apply {z : ℕ → ℂ} (hz : Complex.IsUniformlySeparatedSeq z)
    (f : HardySpace) (k : ℕ) : (weightedEvalCLM hz f : ℕ → ℂ) k = weightedEvalSeq z f k := by
  rw [weightedEvalCLM_def, InnerProductSpace.IsBesselFamily.analysisCLM_apply,
    inner_normalize_reproducingKernel_eq_weightedEvalSeq
      (Complex.isUniformlySeparatedSeq_iff.mp hz).1]

/-- Underlying function equality `(weightedEvalCLM hz f : ℕ → ℂ) = weightedEvalSeq z f`. -/
theorem coe_weightedEvalCLM_apply {z : ℕ → ℂ} (hz : Complex.IsUniformlySeparatedSeq z)
    (f : HardySpace) : (weightedEvalCLM hz f : ℕ → ℂ) = weightedEvalSeq z f :=
  funext (weightedEvalCLM_apply hz f)

/-- For every uniformly separated sequence `z`, `weightedEvalCLM hz` is surjective onto `ℓ²(ℕ)`. -/
theorem surjective_weightedEvalCLM {z : ℕ → ℂ} (hz : Complex.IsUniformlySeparatedSeq z) :
    Function.Surjective (weightedEvalCLM hz) := fun c ↦ by
  obtain ⟨_, hsurj⟩ := (weightedEvalSeq_memℓp_and_surjective_iff_isUniformlySeparatedSeq
    (Complex.isUniformlySeparatedSeq_iff.mp hz).1).mpr hz
  obtain ⟨f, hf⟩ := hsurj c
  exact ⟨f, lp.ext (funext fun k ↦ (weightedEvalCLM_apply hz f k).trans (hf k))⟩

end TauCeti.HardySpace

/-! ### 2. Christensen–Hasannasab–Philipp Dynamical Frame Characterization -/

namespace InnerProductSpace

section BasisDiagonal

variable {𝕜 ι H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Every scalar family taking values in `Metric.ball (0 : 𝕜) 1` belongs to `ℓ^∞(ι, 𝕜)`. -/
theorem memℓp_infty_of_mem_ball_one {α : ι → 𝕜} (hα : ∀ k : ι, α k ∈ ball (0 : 𝕜) 1) :
    Memℓp α ∞ := memℓp_infty ⟨1, by rintro _ ⟨k, rfl⟩; exact (mem_ball_zero_iff.mp (hα k)).le⟩

/-- Bounded diagonal operator on `H` relative to `e : HilbertBasis ι 𝕜 H` and `hα : Memℓp α ∞`. -/
def basisDiagonalCLM (e : HilbertBasis ι 𝕜 H) {α : ι → 𝕜} (hα : Memℓp α ∞) : H →L[𝕜] H :=
  e.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((lp.diagonalCLM (p := 2) ⟨α, hα⟩).comp e.repr.toContinuousLinearEquiv.toContinuousLinearMap)

/-- Definitional unfolding of `InnerProductSpace.basisDiagonalCLM`. -/
theorem basisDiagonalCLM_def (e : HilbertBasis ι 𝕜 H) {α : ι → 𝕜} (hα : Memℓp α ∞) :
    basisDiagonalCLM e hα = e.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((lp.diagonalCLM (p := 2) ⟨α, hα⟩).comp
        e.repr.toContinuousLinearEquiv.toContinuousLinearMap) := by rfl

@[simp, grind =] theorem repr_basisDiagonalCLM_apply (e : HilbertBasis ι 𝕜 H) {α : ι → 𝕜}
    (hα : Memℓp α ∞) (x : H) (k : ι) :
    e.repr (basisDiagonalCLM e hα x) k = α k * e.repr x k := by simp [basisDiagonalCLM_def]

@[simp, grind =] theorem basisDiagonalCLM_apply_basis (e : HilbertBasis ι 𝕜 H) {α : ι → 𝕜}
    (hα : Memℓp α ∞) (k : ι) : basisDiagonalCLM e hα (e k) = α k • e k := by
  classical
  apply e.repr.injective; ext j
  simp only [repr_basisDiagonalCLM_apply, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    e.repr_self, lp.single_apply, Pi.single_apply]
  by_cases h : j = k <;> simp [h]

end BasisDiagonal

section DynamicalFrame

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma repr_symm_single_smul {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (b : HilbertBasis ℕ ℂ K) (k : ℕ) (c : ℂ) : b.repr.symm (lp.single 2 k c) = c • b k := by
  apply b.repr.injective; refine lp.ext (funext fun j ↦ ?_)
  simp only [b.repr.apply_symm_apply, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    HilbertBasis.repr_self, lp.single_apply, Pi.single_apply]
  by_cases hjk : j = k <;> simp [hjk]

private lemma memℓp_complex_of_real {w : ℕ → ℝ} (hw : Memℓp w 2) :
    Memℓp (fun k : ℕ ↦ (w k : ℂ)) 2 := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  exact memℓp_gen ((hw.summable (by rw [h2]; positivity)).congr fun _ ↦ by rw [Complex.norm_real])

private lemma hasSum_sqrt_one_sub_norm_sq_smul_basis_eq (e : HilbertBasis ℕ ℂ H) {α : ℕ → ℂ}
    (hℓ2 : Memℓp (fun k : ℕ ↦ √(1 - ‖α k‖ ^ 2)) 2) :
    let w : lp (fun _ : ℕ ↦ ℂ) 2 := ⟨fun k ↦ (√(1 - ‖α k‖ ^ 2) : ℂ), memℓp_complex_of_real hℓ2⟩
    HasSum (fun k : ℕ ↦ (√(1 - ‖α k‖ ^ 2) : ℂ) • e k) (e.repr.symm w) := by
  intro w
  exact (e.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasSum
    (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ∞) w)).congr_fun
      fun k ↦ (repr_symm_single_smul e k (w k)).symm

/-- If `(√(1 - ‖α k‖ ^ 2))_k ∈ ℓ²(ℕ)`, then `∑' k, (√(1 - ‖α k‖ ^ 2) : ℂ) • e k` is summable. -/
theorem summable_sqrt_one_sub_norm_sq_smul_basis (e : HilbertBasis ℕ ℂ H) {α : ℕ → ℂ}
    (hℓ2 : Memℓp (fun k : ℕ ↦ √(1 - ‖α k‖ ^ 2)) 2) :
    Summable (fun k : ℕ ↦ (√(1 - ‖α k‖ ^ 2) : ℂ) • e k) :=
  (hasSum_sqrt_one_sub_norm_sq_smul_basis_eq e hℓ2).summable

private lemma pow_apply_basis_of_eigen (e : HilbertBasis ℕ ℂ H) {α : ℕ → ℂ} {T : H →L[ℂ] H}
    (hT : ∀ k : ℕ, T (e k) = α k • e k) (n k : ℕ) : (T ^ n) (e k) = (α k ^ n) • e k := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hT k, smul_smul, pow_succ', mul_comm]

/-- Unconditional `HasSum` expansion of `(T ^ n) (∑' k, √(1 - ‖α k‖ ^ 2) • e k)`. -/
theorem hasSum_pow_apply_tsum_sqrt_one_sub_norm_sq (e : HilbertBasis ℕ ℂ H) {α : ℕ → ℂ}
    {T : H →L[ℂ] H} (hℓ2 : Memℓp (fun k : ℕ ↦ √(1 - ‖α k‖ ^ 2)) 2)
    (hT : ∀ k : ℕ, T (e k) = α k • e k) (n : ℕ) :
    HasSum (fun k : ℕ ↦ (α k ^ n * (√(1 - ‖α k‖ ^ 2) : ℂ)) • e k)
      ((T ^ n) (∑' k : ℕ, (√(1 - ‖α k‖ ^ 2) : ℂ) • e k)) := by
  have hh := hasSum_sqrt_one_sub_norm_sq_smul_basis_eq e hℓ2
  rw [hh.tsum_eq]; refine ((T ^ n).hasSum hh).congr_fun fun k ↦ ?_
  rw [map_smul, pow_apply_basis_of_eigen e hT n k, smul_smul, mul_comm]

/-- Series representation `(T ^ n) (∑' k, √(1 - ‖α k‖ ^ 2) • e k) =
∑' k, (α k ^ n * √(1 - ‖α k‖ ^ 2)) • e k`. -/
theorem pow_apply_tsum_sqrt_one_sub_norm_sq (e : HilbertBasis ℕ ℂ H) {α : ℕ → ℂ} {T : H →L[ℂ] H}
    (hℓ2 : Memℓp (fun k : ℕ ↦ √(1 - ‖α k‖ ^ 2)) 2) (hT : ∀ k : ℕ, T (e k) = α k • e k) (n : ℕ) :
    (T ^ n) (∑' k : ℕ, (√(1 - ‖α k‖ ^ 2) : ℂ) • e k) =
      ∑' k : ℕ, (α k ^ n * (√(1 - ‖α k‖ ^ 2) : ℂ)) • e k :=
  (hasSum_pow_apply_tsum_sqrt_one_sub_norm_sq e hℓ2 hT n).tsum_eq.symm

/-- Inner product of `e k` with the `n`-th iterate
`(T ^ n) (∑' j, (√(1 - ‖α j‖ ^ 2) : ℂ) • e j)`. -/
theorem inner_basis_pow_apply_tsum_sqrt_one_sub_norm_sq (e : HilbertBasis ℕ ℂ H)
    {α : ℕ → ℂ} {T : H →L[ℂ] H} (hℓ2 : Memℓp (fun k : ℕ ↦ √(1 - ‖α k‖ ^ 2)) 2)
    (hT : ∀ k : ℕ, T (e k) = α k • e k) (n k : ℕ) :
    ⟪e k, (T ^ n) (∑' j : ℕ, (√(1 - ‖α j‖ ^ 2) : ℂ) • e j)⟫_ℂ =
      α k ^ n * (√(1 - ‖α k‖ ^ 2) : ℂ) := by
  refine ((innerSL ℂ (e k)).hasSum
    (hasSum_pow_apply_tsum_sqrt_one_sub_norm_sq e hℓ2 hT n)).unique
    ((hasSum_ite_eq k (α k ^ n * (√(1 - ‖α k‖ ^ 2) : ℂ))).congr_fun fun j ↦ ?_)
  rw [innerSL_apply_apply, inner_smul_right, orthonormal_iff_ite.mp e.orthonormal k j]
  by_cases hjk : j = k
  · subst hjk; simp
  · simp [hjk, Ne.symm hjk]

/-- **Christensen–Hasannasab–Philipp dynamical frame characterization**: given a Hilbert basis
`e : HilbertBasis ℕ ℂ H`, `α : ℕ → ℂ` in `ball (0 : ℂ) 1` with `Memℓp (fun k ↦ √(1 - ‖α k‖ ^ 2)) 2`,
and `T : H →L[ℂ] H` satisfying `T (e k) = α k • e k`, the orbit
`n ↦ (T ^ n) (∑' k, (√(1 - ‖α k‖ ^ 2) : ℂ) • e k)` is a Hilbert frame for `H` if and only if `α`
is uniformly Blaschke separated. -/
theorem exists_isHilbertFrame_pow_tsum_iff_isUniformlySeparatedSeq [CompleteSpace H]
    (e : HilbertBasis ℕ ℂ H) {α : ℕ → ℂ} {T : H →L[ℂ] H}
    (hα : ∀ k : ℕ, α k ∈ ball (0 : ℂ) 1) (hℓ2 : Memℓp (fun k : ℕ ↦ √(1 - ‖α k‖ ^ 2)) 2)
    (hT : ∀ k : ℕ, T (e k) = α k • e k) :
    (∃ A B : ℝ, IsHilbertFrame ℂ
      (fun n : ℕ ↦ (T ^ n) (∑' k : ℕ, (√(1 - ‖α k‖ ^ 2) : ℂ) • e k)) A B) ↔
      Complex.IsUniformlySeparatedSeq α := by
  let orb : ℕ → H := fun n ↦ (T ^ n) (∑' k : ℕ, (√(1 - ‖α k‖ ^ 2) : ℂ) • e k)
  have hinner_orb : ∀ n k : ℕ, ⟪e k, orb n⟫_ℂ = α k ^ n * (√(1 - ‖α k‖ ^ 2) : ℂ) :=
    fun n k ↦ inner_basis_pow_apply_tsum_sqrt_one_sub_norm_sq e hℓ2 hT n k
  refine ⟨fun ⟨A, B, hframe⟩ ↦ ?_, fun hsep ↦ ?_⟩
  · let hv := hframe.isBesselFamily
    have hsurj_V := hv.exists_isHilbertFrame_iff_surjective_synthesisCLM.mp ⟨A, B, hframe⟩
    have hrepr_eval : ∀ (f : TauCeti.HardySpace) (k : ℕ),
        e.repr (hv.synthesisCLM (TauCeti.hardyBasis.repr f)) k =
          TauCeti.HardySpace.weightedEvalSeq α f k := fun f k ↦ by
      rw [HilbertBasis.repr_apply_apply]
      have hs1 := (innerSL ℂ (e k)).hasSum (hv.hasSum_synthesisCLM (TauCeti.hardyBasis.repr f))
      have hs2 := (f.hasSum_diskFunction (mem_ball_zero_iff.mp (hα k))).mul_left
        (√(1 - ‖α k‖ ^ 2) : ℂ)
      rw [← TauCeti.HardySpace.weightedEvalSeq_apply] at hs2
      refine hs1.unique (hs2.congr_fun fun n ↦ ?_)
      rw [innerSL_apply_apply, inner_smul_right, hinner_orb n k, TauCeti.hardyBasis_repr]; ring
    refine (TauCeti.HardySpace.weightedEvalSeq_memℓp_and_surjective_iff_isUniformlySeparatedSeq
      hα).mp ⟨fun f ↦ ?_, fun c ↦ ?_⟩
    · rw [show TauCeti.HardySpace.weightedEvalSeq α f =
        (e.repr (hv.synthesisCLM (TauCeti.hardyBasis.repr f)) : ℕ → ℂ) from
          funext fun k ↦ (hrepr_eval f k).symm]; exact lp.memℓp _
    · obtain ⟨a, ha⟩ := hsurj_V (e.repr.symm c)
      refine ⟨TauCeti.hardyBasis.repr.symm a, fun k ↦ ?_⟩
      rw [← hrepr_eval, TauCeti.hardyBasis.repr.apply_symm_apply, ha, e.repr.apply_symm_apply]
  · let Φ := TauCeti.HardySpace.weightedEvalCLM hsep; let Θ := TauCeti.hardyBasis.repr.symm
    have htrunc_id : ∀ (a : lp (fun _ : ℕ ↦ ℂ) 2) (N : ℕ),
        ∑ n ∈ Finset.range N, a n • orb n =
          e.repr.symm (Φ (Θ (∑ n ∈ Finset.range N, lp.single 2 n (a n)))) := fun a N ↦ by
      have hΘ_sum : Θ (∑ n ∈ Finset.range N, lp.single 2 n (a n)) =
          ∑ n ∈ Finset.range N, a n • TauCeti.hardyBasis n := by
        rw [map_sum]; exact Finset.sum_congr rfl fun n _ ↦ repr_symm_single_smul _ n (a n)
      have hdisk_sum : ∀ (S : Finset ℕ) (k : ℕ),
          (∑ n ∈ S, a n • TauCeti.hardyBasis n).diskFunction (α k) =
            ∑ n ∈ S, a n * α k ^ n := fun S k ↦ by
        induction S using Finset.induction_on with
        | empty => simp
        | @insert m s hm ih =>
          rw [Finset.sum_insert hm,
            TauCeti.HardySpace.diskFunction_add _ _ (mem_ball_zero_iff.mp (hα k)),
            TauCeti.HardySpace.diskFunction_smul, TauCeti.HardySpace.diskFunction_hardyBasis,
            ih, Finset.sum_insert hm]
      apply e.repr.injective; refine lp.ext (funext fun k ↦ ?_)
      rw [e.repr.apply_symm_apply, TauCeti.HardySpace.weightedEvalCLM_apply,
        TauCeti.HardySpace.weightedEvalSeq_apply, HilbertBasis.repr_apply_apply, inner_sum,
        hΘ_sum, hdisk_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ ↦ by rw [inner_smul_right, hinner_orb n k]; ring
    have hconv : ∀ a : lp (fun _ : ℕ ↦ ℂ) 2, Tendsto (fun N ↦ ∑ n ∈ Finset.range N, a n • orb n)
        atTop (𝓝 (e.repr.symm (Φ (Θ a)))) := fun a ↦ by
      simp_rw [htrunc_id a]
      exact (e.repr.symm.continuous.comp (Φ.continuous.comp Θ.continuous)).continuousAt.tendsto.comp
        (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ∞) a).tendsto_sum_nat
    refine isHilbertFrame_nat_iff_tendsto_sum_range.mpr
      ⟨fun a ↦ ⟨e.repr.symm (Φ (Θ a)), hconv a⟩, fun x ↦ ?_⟩
    obtain ⟨f, hf⟩ := TauCeti.HardySpace.surjective_weightedEvalCLM hsep (e.repr x)
    refine ⟨TauCeti.hardyBasis.repr f, ?_⟩
    have hlim := hconv (TauCeti.hardyBasis.repr f)
    have hΘf : Θ (TauCeti.hardyBasis.repr f) = f := TauCeti.hardyBasis.repr.symm_apply_apply f
    rwa [hΘf, hf, e.repr.symm_apply_apply] at hlim

end DynamicalFrame

/-! ### 3. Joint Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section Witnesses

/-- Sequence in `ball (0 : ℂ) 1` prepending `(0, 0)` to `Complex.dyadicBlaschkeSeq`: Carleson and
`ℓ²` defect-summable yet non-injective and not uniformly separated. -/
def dupZeroDyadicSeq (n : ℕ) : ℂ := if n < 2 then 0 else Complex.dyadicBlaschkeSeq (n - 2)

/-- Function-level unfolding of `InnerProductSpace.dupZeroDyadicSeq`. -/
theorem dupZeroDyadicSeq_def :
    dupZeroDyadicSeq = fun n : ℕ ↦ if n < 2 then 0 else Complex.dyadicBlaschkeSeq (n - 2) := by rfl

@[simp, grind =] theorem dupZeroDyadicSeq_apply (n : ℕ) :
    dupZeroDyadicSeq n = if n < 2 then 0 else Complex.dyadicBlaschkeSeq (n - 2) := by rfl

/-- Every term of `dupZeroDyadicSeq` belongs to `Metric.ball (0 : ℂ) 1`. -/
theorem dupZeroDyadicSeq_mem_ball (k : ℕ) : dupZeroDyadicSeq k ∈ ball (0 : ℂ) 1 := by
  rw [dupZeroDyadicSeq_apply]; split_ifs
  · exact mem_ball_self zero_lt_one
  · exact (Complex.isUniformlySeparatedSeq_iff.mp
      Complex.isUniformlySeparatedSeq_dyadicBlaschkeSeq).1 _

private lemma isCarlesonSeq_dupZeroDyadicSeq : Complex.IsCarlesonSeq dupZeroDyadicSeq := by
  obtain ⟨M, hM⟩ := Complex.isCarlesonSeq_iff.mp
    (TauCeti.HardySpace.isCarlesonSeq_of_isUniformlySeparatedSeq
      Complex.isUniformlySeparatedSeq_dyadicBlaschkeSeq)
  obtain ⟨hM0, _, hts⟩ := Complex.isCarlesonSeqWith_iff_summable_tsum_le.mp hM
  refine Complex.isCarlesonSeq_iff.mpr ⟨M + 2, Complex.isCarlesonSeqWith_iff_summable_tsum_le.mpr
    ⟨by linarith, dupZeroDyadicSeq_mem_ball, fun w hw ↦ ?_⟩⟩
  obtain ⟨hsum_dyad, htsum_dyad⟩ := hts w hw
  let f : ℕ → ℝ := fun n ↦ 1 - TauCeti.pseudoHyperbolicExpr w (dupZeroDyadicSeq n) ^ 2
  have hf_shift : (fun k : ℕ ↦ f (k + 2)) =
      fun k : ℕ ↦ 1 - TauCeti.pseudoHyperbolicExpr w (Complex.dyadicBlaschkeSeq k) ^ 2 :=
    funext fun k ↦ by simp [f]
  have hf_sum : Summable f := (summable_nat_add_iff 2).mp (hf_shift ▸ hsum_dyad)
  have hf01 : f 0 + f 1 ≤ 2 := by
    have h0 := sq_nonneg (TauCeti.pseudoHyperbolicExpr w 0)
    simp only [f, dupZeroDyadicSeq_apply, Nat.ofNat_pos, one_lt_two, ↓reduceIte]; linarith
  refine ⟨hf_sum, ?_⟩
  rw [← hf_sum.sum_add_tsum_nat_add 2, Finset.sum_range_succ, Finset.sum_range_one, hf_shift]
  linarith

private lemma not_isUniformlySeparatedSeq_dupZeroDyadicSeq :
    ¬ Complex.IsUniformlySeparatedSeq dupZeroDyadicSeq := fun h ↦
  zero_ne_one (h.injective (by simp : dupZeroDyadicSeq 0 = dupZeroDyadicSeq 1))

/-- Joint non-vacuity witness on infinite-dimensional `TauCeti.HardySpace` via
`Complex.dyadicBlaschkeSeq` for both Shapiro–Shields and dynamical frames. -/
theorem exists_dynamical_frame_dyadicBlaschkeSeq_hardySpace :
    Nontrivial TauCeti.HardySpace ∧
    (∃ A B : ℝ, IsRieszSequence ℂ (fun k ↦ NormedSpace.normalize
      (TauCeti.HardySpace.reproducingKernel ⟨Complex.dyadicBlaschkeSeq k,
        (Complex.isUniformlySeparatedSeq_iff.mp
          Complex.isUniformlySeparatedSeq_dyadicBlaschkeSeq).1 k⟩)) A B) ∧
    Function.Surjective
      (TauCeti.HardySpace.weightedEvalCLM Complex.isUniformlySeparatedSeq_dyadicBlaschkeSeq) ∧
    ∃ T : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace,
      (∀ k : ℕ, T (TauCeti.hardyBasis k) = Complex.dyadicBlaschkeSeq k • TauCeti.hardyBasis k) ∧
      Memℓp (fun k : ℕ ↦ √(1 - ‖Complex.dyadicBlaschkeSeq k‖ ^ 2)) 2 ∧
      ∃ A B : ℝ, IsHilbertFrame ℂ (fun n ↦ (T ^ n) (∑' k : ℕ,
        (√(1 - ‖Complex.dyadicBlaschkeSeq k‖ ^ 2) : ℂ) • TauCeti.hardyBasis k)) A B := by
  have hsep := Complex.isUniformlySeparatedSeq_dyadicBlaschkeSeq
  have hball := (Complex.isUniformlySeparatedSeq_iff.mp hsep).1
  have hℓ2 := TauCeti.HardySpace.memℓp_sqrt_one_sub_norm_sq_of_isUniformlySeparatedSeq hsep
  let T := basisDiagonalCLM TauCeti.hardyBasis (memℓp_infty_of_mem_ball_one hball)
  have hT := basisDiagonalCLM_apply_basis TauCeti.hardyBasis (memℓp_infty_of_mem_ball_one hball)
  have hnontriv : Nontrivial TauCeti.HardySpace :=
    ⟨TauCeti.hardyBasis 0, 0, fun h0 ↦ zero_ne_one <| by
      have h1 := TauCeti.hardyBasis.orthonormal.1 0; rwa [h0, norm_zero] at h1⟩
  exact ⟨hnontriv,
    (TauCeti.HardySpace.isRieszSequence_normalize_reproducingKernel_iff hball).mpr hsep,
    TauCeti.HardySpace.surjective_weightedEvalCLM hsep, T, hT, hℓ2,
    (exists_isHilbertFrame_pow_tsum_iff_isUniformlySeparatedSeq TauCeti.hardyBasis hball hℓ2
      hT).mpr hsep⟩

/-- Sharpness witness on `TauCeti.HardySpace`: `dupZeroDyadicSeq` is Carleson and `ℓ²`
defect-summable yet its normalized Szegő kernels fail Riesz-sequence lower bounds and its diagonal
orbit fails to form a Hilbert frame. -/
theorem dupZeroDyadicSeq_bessel_and_not_dynamical_frame :
    (∀ k : ℕ, dupZeroDyadicSeq k ∈ ball (0 : ℂ) 1) ∧ Complex.IsCarlesonSeq dupZeroDyadicSeq ∧
    Memℓp (fun k : ℕ ↦ √(1 - ‖dupZeroDyadicSeq k‖ ^ 2)) 2 ∧
    (∀ f : TauCeti.HardySpace, Memℓp (TauCeti.HardySpace.weightedEvalSeq dupZeroDyadicSeq f) 2) ∧
    (∃ B : ℝ, IsBesselFamily ℂ (fun k ↦ NormedSpace.normalize (TauCeti.HardySpace.reproducingKernel
      ⟨dupZeroDyadicSeq k, dupZeroDyadicSeq_mem_ball k⟩)) B) ∧
    (¬ ∃ A B : ℝ, IsRieszSequence ℂ (fun k ↦ NormedSpace.normalize
      (TauCeti.HardySpace.reproducingKernel ⟨dupZeroDyadicSeq k, dupZeroDyadicSeq_mem_ball k⟩))
      A B) ∧
    ∀ T : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace,
      (∀ k : ℕ, T (TauCeti.hardyBasis k) = dupZeroDyadicSeq k • TauCeti.hardyBasis k) →
      ¬ ∃ A B : ℝ, IsHilbertFrame ℂ (fun n : ℕ ↦ (T ^ n)
        (∑' k : ℕ, (√(1 - ‖dupZeroDyadicSeq k‖ ^ 2) : ℂ) • TauCeti.hardyBasis k)) A B := by
  have hc := isCarlesonSeq_dupZeroDyadicSeq
  have hℓ2 := TauCeti.HardySpace.memℓp_sqrt_one_sub_norm_sq_of_isCarlesonSeq hc
  exact ⟨dupZeroDyadicSeq_mem_ball, hc, hℓ2,
    TauCeti.HardySpace.memℓp_weightedEvalSeq_of_isCarlesonSeq hc,
    TauCeti.HardySpace.isBesselFamily_normalize_reproducingKernel_of_isCarlesonSeq
      dupZeroDyadicSeq_mem_ball hc,
    fun hr ↦ not_isUniformlySeparatedSeq_dupZeroDyadicSeq
      ((TauCeti.HardySpace.isRieszSequence_normalize_reproducingKernel_iff
        dupZeroDyadicSeq_mem_ball).mp hr),
    fun T hT hf ↦ not_isUniformlySeparatedSeq_dupZeroDyadicSeq
      ((exists_isHilbertFrame_pow_tsum_iff_isUniformlySeparatedSeq TauCeti.hardyBasis
        dupZeroDyadicSeq_mem_ball hℓ2 hT).mp hf)⟩

end Witnesses

end InnerProductSpace
