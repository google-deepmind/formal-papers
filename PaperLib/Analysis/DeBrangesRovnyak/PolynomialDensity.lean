/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.DeBrangesRovnyak.NonExtremeModel
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Complex.Poisson.Integral
import TauCeti.MeasureTheory.Measure.AddCircle

/-!
# Polynomial Containment, Density, and Coefficient Formula in de Branges–Rovnyak Spaces

Develops polynomial containment, polynomial density, monomial norm boundedness, and Taylor
coefficient norm/inner-product formulas for non-extreme de Branges–Rovnyak spaces
`DeBrangesRovnyak.DeBrangesRovnyakSpace b` associated with $b \in \overline{B}_{H^\infty}(0, 1)$.

## Main declarations

* `DeBrangesRovnyak.DeBrangesRovnyakSpace.monomial`, `polynomialSubmodule`,
  `containsPolynomials_iff_not_mem_extremePoints`, `containsPolynomials_iff_integrable_log`:
  polynomial containment iff $b$ is non-extreme iff $\log(1 - |b^*|^2) \in L^1(\mathbb{T})$.
* `DeBrangesRovnyak.DeBrangesRovnyakSpace.pythagoreanRatio`, `pythagoreanRatioCoeff`,
  `snd_sarasonPairEquiv_symm_monomial`, `norm_monomial_sq`,
  `topologicalClosure_polynomialSubmodule`, `dense_polynomialSubmodule`: Sarason mate of monomials,
  exact monomial norm formula $\|z^n\|_b^2 = 1 + \sum_{k=0}^n |\hat{\phi}(k)|^2$, and polynomial
  density.
* Monomial norm boundedness and inverse-defect integrability:
  `DeBrangesRovnyak.DeBrangesRovnyakSpace.bddAbove_norm_monomial_iff_summable_pythagoreanRatioCoeff`
  with `bddAbove_norm_monomial_iff_exists_hardySpace` and
  `exists_hardySpace_pythagoreanRatio_iff_integrable_inv` ($\phi = b/a \in H^2$ iff
  $(1 - |b^*|^2)^{-1} \in L^1(\mathbb{T})$).
* `DeBrangesRovnyak.DeBrangesRovnyakSpace.summable_conj_pythagoreanRatio_mul`,
  `tsum_conj_pythagoreanRatio_mul`, `mem_range_toHardy_iff_coeffFormula`,
  `norm_sq_eq_coeffFormula`, `inner_eq_coeffFormula`: Taylor coefficient membership, norm-squared,
  and inner-product formulas when $\phi = b/a \in H^2$.
* `DeBrangesRovnyak.exists_nonExtreme_pythagoreanRatio_eq`: converse symbol construction from
  any $\phi \in H^2$.

## References

* Thomas Ransford, *A pathological de Branges-Rovnyak space*, arXiv:2606.09807 (2026) (source
  licensed under CC BY 4.0).
-/

public section
noncomputable section

open Complex ContinuousLinearMap Filter InnerProductSpace MeasureTheory Metric Set Submodule
  Topology
open scoped ComplexConjugate ENNReal InnerProduct InnerProductSpace NNReal lp

namespace DeBrangesRovnyak

open TauCeti

private local instance instCFCHardySpacePoly :
    ContinuousFunctionalCalculus ℝ (HardySpace →L[ℂ] HardySpace) IsSelfAdjoint :=
  IsSelfAdjoint.instContinuousFunctionalCalculus

private abbrev HInf := HInftyBanachAlg (ball (0 : ℂ) 1)
private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)
private abbrev L2T := Lp ℂ 2 μT
private abbrev LinfT := Lp ℂ ∞ μT
private abbrev toC (t : UnitAddCircle) : ℂ := (AddCircle.toCircle t : ℂ)
private abbrev rbv (a : HInf) := Complex.radialBoundaryValue a
private lemma haar_vol : (volume : Measure UnitAddCircle) = μT := by
  simp [μT, AddCircle.volume_eq_smul_haarAddCircle]
private def radialSeq (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 2)
private lemma radialSeq_pos (n : ℕ) : 0 < radialSeq n := by
  have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  dsimp only [radialSeq]; linarith
private lemma radialSeq_lt_one (n : ℕ) : radialSeq n < 1 := sub_lt_self 1 (by positivity)
private lemma tendsto_one_div_add_two :
    Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
  ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
    (tendsto_add_atTop_nat 1)).congr fun n ↦ by simp only [Function.comp_apply, Nat.cast_add]; ring
private lemma tendsto_radialSeq : Tendsto radialSeq atTop (𝓝 1) := by
  change Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1)
  simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_two
private lemma tendsto_radialSeq_nhdsLT : Tendsto radialSeq atTop (𝓝[<] (1 : ℝ)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_radialSeq
    (Eventually.of_forall radialSeq_lt_one)
private lemma mul_toC_mem_ball {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (t : UnitAddCircle) :
    (r : ℂ) * toC t ∈ ball (0 : ℂ) 1 := by
  rwa [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg hr0.le]
private lemma hardyBasis_zero_eq_reproducingKernel_zero :
    hardyBasis 0 = HardySpace.reproducingKernel ⟨0, mem_ball_self zero_lt_one⟩ := by
  apply hardyBasis.repr.injective; ext k
  rw [HilbertBasis.repr_self, lp.single_apply, HardySpace.hardyBasis_repr_reproducingKernel]
  rcases eq_or_ne k 0 with rfl | hk <;> simp [*, zero_pow]
private lemma hardyBasis_repr_tsum_smul {c : ℕ → ℂ}
    (hc : Summable fun n : ℕ ↦ c n • hardyBasis n) (k : ℕ) :
    hardyBasis.repr (∑' n : ℕ, c n • hardyBasis n) k = c k := by
  rw [HilbertBasis.repr_apply_apply, ← innerSL_apply_apply ℂ,
    ContinuousLinearMap.map_tsum _ hc, tsum_eq_single k fun m hm ↦ by
      rw [innerSL_apply_apply, inner_smul_right (𝕜 := ℂ) (E := HardySpace),
        (orthonormal_iff_ite.mp hardyBasis.orthonormal k m).trans (ite_eq_right (Ne.symm hm)),
        mul_zero],
    innerSL_apply_apply, inner_smul_right (𝕜 := ℂ) (E := HardySpace),
    inner_self_eq_one_of_norm_eq_one (hardyBasis.orthonormal.1 k), mul_one]
private lemma adjoint_hardyShift_pow (m : ℕ) : (hardyShift ^ m)† = hardyBackwardShift ^ m := by
  induction m with
  | zero => rw [pow_zero, pow_zero, ContinuousLinearMap.adjoint_one]
  | succ k ih =>
    rw [pow_succ', pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.adjoint_comp, ih, ← hardyBackwardShift_def]
private lemma hardyBackwardShift_pow_hardyBasis (m n : ℕ) :
    (hardyBackwardShift ^ m) (hardyBasis n) = if m ≤ n then hardyBasis (n - m) else 0 := by
  induction m generalizing n with
  | zero => simp [pow_zero]
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih]; split_ifs with h1 h2 h3
    · rw [show n - k = (n - (k + 1)) + 1 by omega, hardyBackwardShift_hardyBasis_succ]
    · rw [show n - k = 0 by omega, hardyBackwardShift_hardyBasis_zero]
    · omega
    · rw [map_zero]
private lemma hardyBasis_repr_hardyShift_pow (f : HardySpace) (m n : ℕ) :
    hardyBasis.repr ((hardyShift ^ m) f) n = if m ≤ n then hardyBasis.repr f (n - m) else 0 := by
  rw [HilbertBasis.repr_apply_apply, ← ContinuousLinearMap.adjoint_inner_left,
    adjoint_hardyShift_pow, hardyBackwardShift_pow_hardyBasis]
  split_ifs <;> simp [HilbertBasis.repr_apply_apply]
private lemma hardyBasis_repr_hardyBackwardShift_pow (f : HardySpace) (m k : ℕ) :
    hardyBasis.repr ((hardyBackwardShift ^ m) f) k = hardyBasis.repr f (k + m) := by
  induction m generalizing k with
  | zero => simp [pow_zero]
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, hardyBasis_repr_hardyBackwardShift, ih,
      show k + 1 + n = k + (n + 1) by omega]
private lemma analyticToeplitz_hardyBasis (c : HInf) (m : ℕ) :
    analyticToeplitz c (hardyBasis m) = (hardyShift ^ m) (symbolHardy c) := by
  induction m with
  | zero => rw [pow_zero, one_apply_eq_self, symbolHardy_def]
  | succ k ih =>
    rw [← hardyShift_hardyBasis, ← comp_apply, analyticToeplitz_comp_hardyShift, comp_apply,
      ih, pow_succ', mul_apply_eq_comp]
private lemma hardyBasis_repr_adjoint_analyticToeplitz (c : HInf) (f : HardySpace) (m : ℕ) :
    hardyBasis.repr (((analyticToeplitz c)†) f) m = ⟪(hardyShift ^ m) (symbolHardy c), f⟫_ℂ := by
  rw [HilbertBasis.repr_apply_apply, ContinuousLinearMap.adjoint_inner_right,
    analyticToeplitz_hardyBasis]
private lemma hardyBasis_repr_adjoint_analyticToeplitz_hardyBasis (c : HInf) (n m : ℕ) :
    hardyBasis.repr (((analyticToeplitz c)†) (hardyBasis n)) m =
      if m ≤ n then starRingEnd ℂ (hardyBasis.repr (symbolHardy c) (n - m)) else 0 := by
  rw [hardyBasis_repr_adjoint_analyticToeplitz, ← inner_conj_symm,
    ← HilbertBasis.repr_apply_apply, hardyBasis_repr_hardyShift_pow]; split_ifs <;> simp
private lemma hardyBasis_repr_eq_iteratedDeriv (f : HardySpace) (k : ℕ) :
    hardyBasis.repr f k = iteratedDeriv k f.diskFunction 0 / (k.factorial : ℂ) := by
  have h0 : HardySpace.genSzegoKernel ⟨0, mem_ball_self zero_lt_one⟩ k = hardyBasis k := by
    apply hardyBasis.repr.injective; ext j
    rw [HardySpace.hardyBasis_repr_genSzegoKernel, HilbertBasis.repr_self, lp.single_apply]
    rcases lt_trichotomy j k with hlt | rfl | hgt
    · simp [hlt, hlt.ne]
    · simp
    · simp [not_lt.mpr hgt.le, hgt.ne', zero_pow (Nat.sub_ne_zero_of_lt hgt)]
  rw [HilbertBasis.repr_apply_apply, ← h0, HardySpace.inner_genSzegoKernel, div_eq_inv_mul]
private lemma hardyBasis_repr_symbolHardy_eq_iteratedDeriv (c : HInf) (k : ℕ) :
    hardyBasis.repr (symbolHardy c) k =
      iteratedDeriv k (Complex.evalHInftyDisc c) 0 / (k.factorial : ℂ) := by
  rw [hardyBasis_repr_eq_iteratedDeriv, (Filter.eventuallyEq_iff_exists_mem.mpr ⟨ball (0 : ℂ) 1,
    isOpen_ball.mem_nhds (mem_ball_self zero_lt_one),
    fun _ hz ↦ diskFunction_symbolHardy c (mem_ball_zero_iff.mp hz)⟩).iteratedDeriv_eq]
private lemma coe_analyticToeplitz_apply_ae (a : HInf) (g : HardySpace) :
    ((analyticToeplitz a g : HardySpace) : L2T) =ᵐ[μT] fun t ↦ rbv a t * (g : L2T) t := by
  rw [analyticToeplitz_def,
    TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra
        (Complex.hInftyBoundaryEquiv a).property]
  filter_upwards [Lp.multiplicationOperator_ae (Complex.hInftyBoundaryEquiv a : LinfT) (g : L2T),
    Complex.ae_hInftyBoundaryEquiv a] with t ht hbd; rw [ht, smul_eq_mul, hbd]
private abbrev evalD (a : HInf) := Complex.evalHInftyDisc a
private lemma coe_symbolHardy_ae (b : HInf) :
    ((symbolHardy b : HardySpace) : L2T) =ᵐ[μT] rbv b := by
  rw [symbolHardy_def]
  filter_upwards [coe_analyticToeplitz_apply_ae b (hardyBasis 0),
    AddCircle.coeFn_fourierLp (T := 1) 2 0] with t ht h0
  rw [ht, TauCeti.coe_hardyBasis, AddCircle.coe_fourierBasis, Nat.cast_zero, h0,
      AddCircle.fourier_zero, mul_one]
private lemma norm_sq_eq_tsum_hardyBasis_repr (f : HardySpace) :
    ‖f‖ ^ 2 = ∑' k : ℕ, ‖hardyBasis.repr f k‖ ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map] using
    lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (hardyBasis.repr f)
private lemma summable_norm_sq_hardyBasis_repr (f : HardySpace) :
    Summable fun k : ℕ ↦ ‖hardyBasis.repr f k‖ ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    (lp.memℓp (hardyBasis.repr f)).summable (by norm_num)
private lemma hasSum_conj_hardyBasis_repr_mul (φ f : HardySpace) (k : ℕ) :
    HasSum (fun j : ℕ ↦ starRingEnd ℂ (hardyBasis.repr φ j) * hardyBasis.repr f (j + k))
      ⟪(hardyShift ^ k) φ, f⟫_ℂ := by
  have h2 : HasSum (fun n : ℕ ↦ starRingEnd ℂ (hardyBasis.repr ((hardyShift ^ k) φ) n) *
      hardyBasis.repr f n) ⟪(hardyShift ^ k) φ, f⟫_ℂ :=
    ((innerSL ℂ ((hardyShift ^ k) φ)).hasSum (hardyBasis.hasSum_repr f)).congr_fun fun n ↦ by
      rw [innerSL_apply_apply, inner_smul_right, ← inner_conj_symm,
        ← HilbertBasis.repr_apply_apply, mul_comm]
  have hfin : ∑ i ∈ Finset.range k,
      starRingEnd ℂ (hardyBasis.repr ((hardyShift ^ k) φ) i) * hardyBasis.repr f i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [hardyBasis_repr_hardyShift_pow, ite_eq_right (not_le.mpr (Finset.mem_range.mp hi)),
        map_zero, zero_mul]
  refine ((hasSum_nat_add_iff k).mpr (by rwa [hfin, add_zero])).congr_fun fun j ↦ ?_
  rw [hardyBasis_repr_hardyShift_pow, ite_eq_left (Nat.le_add_left k j), Nat.add_sub_cancel]
private lemma hardyBasis_repr_sum_range_smul (c : ℕ → ℂ) (n k : ℕ) :
    hardyBasis.repr (∑ j ∈ Finset.range (n + 1), c j • hardyBasis j) k =
      if k ≤ n then c k else 0 := by
  rw [map_sum, FunLike.coe_sum, Finset.sum_apply]; split_ifs with hk
  · rw [Finset.sum_eq_single k (fun j _ hjk ↦ by
        rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, HilbertBasis.repr_self,
          lp.single_apply, Pi.single_eq_of_ne (Ne.symm hjk), mul_zero])
        (fun hnk ↦ (hnk (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).elim),
      map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, HilbertBasis.repr_self,
      lp.single_apply, Pi.single_eq_same, mul_one]
  · refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, HilbertBasis.repr_self,
      lp.single_apply, Pi.single_eq_of_ne (by omega : k ≠ j), mul_zero]
private lemma integral_norm_sq_tsum_pow_eq_tsum {c : ℕ → ℂ} (hc : Summable fun n : ℕ ↦ ‖c n‖) :
    ∫ t : UnitAddCircle, ‖∑' n : ℕ, c n * (toC t) ^ n‖ ^ 2 ∂μT = ∑' n : ℕ, ‖c n‖ ^ 2 := by
  let gC : ℕ → C(UnitAddCircle, ℂ) := fun n ↦ c n • AddCircle.fourier (n : ℤ)
  have hgC : Summable gC := Summable.of_norm_bounded hc fun n ↦ by
    rw [norm_smul, AddCircle.fourier_norm, mul_one]
  have hgH : Summable fun n : ℕ ↦ c n • hardyBasis n :=
    Summable.of_norm_bounded hc fun n ↦ by rw [norm_smul, hardyBasis.orthonormal.1 n, mul_one]
  let gH : HardySpace := ∑' n : ℕ, c n • hardyBasis n
  have hcoe : (gH : L2T) =ᵐ[μT] fun t ↦ ∑' n : ℕ, c n * (toC t) ^ n := by
    rw [show (gH : L2T) = ContinuousMap.toLp 2 μT ℂ (∑' n, gC n) by
      rw [← hardySubmodule.subtypeL_apply, ContinuousLinearMap.map_tsum _ hgH,
        ContinuousLinearMap.map_tsum _ hgC]
      congr 1; funext n; simp [gC, TauCeti.coe_hardyBasis, AddCircle.coe_fourierBasis]]
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μT (∑' n, gC n)] with t ht
    rw [ht]; refine (tsum_apply hgC t).trans ?_; congr 1; funext n
    simp only [gC, smul_apply, smul_eq_mul, AddCircle.fourier_apply, natCast_zsmul,
      AddCircle.toCircle_nsmul, Circle.coe_pow]
  calc ∫ t : UnitAddCircle, ‖∑' n : ℕ, c n * (toC t) ^ n‖ ^ 2 ∂μT
      = ∫ t : UnitAddCircle, ‖(gH : L2T) t‖ ^ 2 ∂μT :=
        integral_congr_ae (hcoe.mono fun _ ht ↦ by dsimp only; rw [ht])
    _ = ‖gH‖ ^ 2 := by rw [Lp.integral_norm_sq_eq_norm_sq, Submodule.norm_coe]
    _ = ∑' n : ℕ, ‖hardyBasis.repr gH n‖ ^ 2 := norm_sq_eq_tsum_hardyBasis_repr gH
    _ = ∑' n : ℕ, ‖c n‖ ^ 2 := by
        congr 1; funext n; exact congrArg (‖·‖ ^ 2) (hardyBasis_repr_tsum_smul hgH n)
private lemma integral_norm_sq_diskFunction_radial_le (f : HardySpace) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) :
    ∫ t : UnitAddCircle, ‖f.diskFunction ((r : ℂ) * toC t)‖ ^ 2 ∂μT ≤ ‖f‖ ^ 2 := by
  let c : ℕ → ℂ := fun n ↦ hardyBasis.repr f n * (r : ℂ) ^ n
  have hc_sum : Summable fun n : ℕ ↦ ‖c n‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ by
      rw [norm_mul, norm_pow, Complex.norm_of_nonneg hr0.le, hardyBasis_repr]
      exact mul_le_mul_of_nonneg_right (f.norm_fourierCoeff_le n) (pow_nonneg hr0.le n))
      ((summable_geometric_of_lt_one hr0.le hr1).mul_left ‖f‖)
  have hEq (t : UnitAddCircle) :
      f.diskFunction ((r : ℂ) * toC t) = ∑' n : ℕ, c n * (toC t) ^ n := by
    rw [HardySpace.diskFunction_def]; congr 1; funext n
    simp only [c, hardyBasis_repr, mul_pow]; ring
  have hterm (n : ℕ) : ‖c n‖ ^ 2 ≤ ‖hardyBasis.repr f n‖ ^ 2 := by
    rw [norm_mul, norm_pow, Complex.norm_of_nonneg hr0.le, mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _)
      (pow_le_one₀ (pow_nonneg hr0.le n) (pow_le_one₀ hr0.le hr1.le))
  simp_rw [hEq]; rw [integral_norm_sq_tsum_pow_eq_tsum hc_sum, norm_sq_eq_tsum_hardyBasis_repr f]
  exact Summable.tsum_le_tsum hterm
    (Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hterm (summable_norm_sq_hardyBasis_repr f))
    (summable_norm_sq_hardyBasis_repr f)
private lemma isOuterElement_smul_circle {c : ℂ} (hc : ‖c‖ = 1) {v : HInf}
    (hv : Complex.IsOuterElement v) : Complex.IsOuterElement (c • v) := by
  obtain ⟨hv_nz, hv_lim, hv_bd_nz, hv_int, hv_log⟩ := Complex.isOuterElement_iff.mp hv
  have hc0 : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc]; exact one_ne_zero)
  have hae : ∀ᵐ t : UnitAddCircle ∂volume, ‖rbv (c • v) t‖ = ‖rbv v t‖ :=
    hv_lim.mono fun t ⟨L, hL⟩ ↦ by
      dsimp only [rbv]
      rw [(hL.smul c).radialBoundaryValue_eq, hL.radialBoundaryValue_eq, norm_mul, hc, one_mul]
  refine Complex.isOuterElement_iff.mpr ⟨fun z ↦ mul_ne_zero hc0 (hv_nz z),
    hv_lim.mono fun t ⟨L, hL⟩ ↦ ⟨c * L, hL.smul c⟩,
    (hae.and hv_bd_nz).mono fun t ⟨hn, hne⟩ ↦
      norm_ne_zero_iff.mp (hn.trans_ne (norm_ne_zero_iff.mpr hne)),
    hv_int.congr (hae.mono fun _ ht ↦ (congrArg Real.log ht).symm), ?_⟩
  rw [show ‖(c • v).val ⟨0, mem_ball_self zero_lt_one⟩‖ = ‖v.val ⟨0, mem_ball_self zero_lt_one⟩‖ by
    change ‖c * v.val _‖ = _; rw [norm_mul, hc, one_mul], hv_log]
  exact integral_congr_ae (hae.mono fun _ ht ↦ (congrArg Real.log ht).symm)
private lemma norm_diskFunction_le_of_ae_norm_le {g : HardySpace} {M : ℝ}
    (hae : ∀ᵐ s ∂μT, ‖(g : L2T) s‖ ≤ M) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ‖g.diskFunction w‖ ≤ M := by
  have hpk_c : Continuous fun s : UnitAddCircle ↦ poissonKernel 0 w (toC s) :=
    (TauCeti.continuousOn_poissonKernel (c := 0) (w := w) (s := sphere 0 1) fun h ↦
      (mem_ball_zero_iff.mp hw).ne (mem_sphere_zero_iff_norm.mp h)).comp_continuous
      (continuous_subtypeVal.comp AddCircle.continuous_toCircle) fun _ ↦ by
        rw [mem_sphere_zero_iff_norm, Circle.norm_coe]
  have hpk_1 : ∫ s : UnitAddCircle, poissonKernel 0 w (toC s) ∂μT = 1 := by
    have h := AddCircle.integral_haarAddCircle_comp_toCircle (T := 1) (poissonKernel 0 w) 0 1
    simp only [Complex.ofReal_one, one_mul, add_zero] at h
    rw [h]; exact TauCeti.circleAverage_poissonKernel (by simpa using hw)
  have hpk_nn (s) : 0 ≤ poissonKernel 0 w (toC s) :=
    TauCeti.poissonKernel_nonneg (by simpa [Circle.norm_coe] using (mem_ball_zero_iff.mp hw).le)
  obtain ⟨MK, hMK⟩ := isCompact_univ.exists_bound_of_continuousOn hpk_c.continuousOn
  have hint : Integrable (fun s : UnitAddCircle ↦ ‖poissonKernel 0 w (toC s) • (g : L2T) s‖) μT :=
    (((Lp.memLp (g : L2T)).integrable one_le_two).norm.const_mul MK).mono'
      (hpk_c.aestronglyMeasurable.smul (Lp.aestronglyMeasurable (g : L2T))).norm
      (Eventually.of_forall fun s ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _), norm_smul]
        exact mul_le_mul_of_nonneg_right (hMK s (mem_univ s)) (norm_nonneg _))
  rw [g.diskFunction_eq_integral_poissonKernel hw]
  refine (norm_integral_le_integral_norm _).trans <| (integral_mono_ae hint
    ((hpk_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).mul_const M)
    (hae.mono fun s hs ↦ ?_)).trans_eq (by rw [integral_mul_const, hpk_1, one_mul])
  change ‖poissonKernel 0 w (toC s) • (g : L2T) s‖ ≤ poissonKernel 0 w (toC s) * M
  rw [norm_smul, Real.norm_of_nonneg (hpk_nn s)]; exact mul_le_mul_of_nonneg_left hs (hpk_nn s)
private lemma isBoundedHolomorphicOn_dilate (a : HInf) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Complex.IsBoundedHolomorphicOn (ball (0 : ℂ) 1)
      (fun z ↦ Complex.evalHInftyDisc a ((r : ℂ) * z)) :=
  Complex.isBoundedHolomorphicOn_iff.mpr ⟨(Complex.differentiableOn_evalHInftyDisc a).comp
    ((differentiable_const (r : ℂ)).mul differentiable_id).differentiableOn fun z hz ↦ by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0.le]
      exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz) hr0).trans (by linarith),
    ‖a‖, norm_nonneg a, fun _ _ ↦ Complex.norm_evalHInftyDisc_le a _⟩
private def dilateHInfty (a : HInf) (n : ℕ) : HInf :=
  Complex.toHInftyBanachAlg (isBoundedHolomorphicOn_dilate a (radialSeq_pos n) (radialSeq_lt_one n))
private lemma radialBoundaryValue_dilateHInfty (a : HInf) (n : ℕ) (t : UnitAddCircle) :
    rbv (dilateHInfty a n) t = Complex.evalHInftyDisc a ((radialSeq n : ℂ) * toC t) :=
  (Complex.hasRadialBoundaryLimitAt_toHInftyBanachAlg_of_continuousAt
    (isBoundedHolomorphicOn_dilate a (radialSeq_pos n) (radialSeq_lt_one n))
    (((Complex.differentiableOn_evalHInftyDisc a).continuousOn.continuousAt
      (isOpen_ball.mem_nhds (mul_toC_mem_ball (radialSeq_pos n) (radialSeq_lt_one n) t))).comp
      (continuous_const.mul continuous_id).continuousAt)).radialBoundaryValue_eq
private lemma summable_dilate_hardyShift_pow (a : HInf) (φ : HardySpace) (n : ℕ) :
    Summable fun k : ℕ ↦
      (hardyBasis.repr (symbolHardy a) k * (radialSeq n : ℂ) ^ k) • (hardyShift ^ k) φ := by
  have hr0 := radialSeq_pos n; have hr1 := radialSeq_lt_one n
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one hr0.le hr1).mul_left (‖symbolHardy a‖ * ‖φ‖)) fun k ↦ ?_
  have hiso : ‖(hardyShift ^ k) φ‖ = ‖φ‖ := by
    induction k with
    | zero => simp [pow_zero]
    | succ m ih => rw [pow_succ', mul_apply_eq_comp, norm_hardyShift_apply, ih]
  rw [norm_smul, norm_mul, norm_pow, Complex.norm_of_nonneg hr0.le, hiso, hardyBasis_repr]
  calc ‖AddCircle.fourierCoeff (symbolHardy a : L2T) k‖ * radialSeq n ^ k * ‖φ‖
      ≤ ‖symbolHardy a‖ * radialSeq n ^ k * ‖φ‖ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ((symbolHardy a).norm_fourierCoeff_le k) (pow_nonneg hr0.le k))
        (norm_nonneg φ)
    _ = ‖symbolHardy a‖ * ‖φ‖ * radialSeq n ^ k := by ring
private lemma analyticToeplitz_dilateHInfty_eq_tsum (a : HInf) (φ : HardySpace) (n : ℕ) :
    analyticToeplitz (dilateHInfty a n) φ = ∑' k : ℕ,
      (hardyBasis.repr (symbolHardy a) k * (radialSeq n : ℂ) ^ k) • (hardyShift ^ k) φ := by
  have hr0 := radialSeq_pos n; have hr1 := radialSeq_lt_one n
  have hsum := summable_dilate_hardyShift_pow a φ n
  refine sub_eq_zero.mp <| (HardySpace.eqOn_diskFunction_zero_iff _).mp fun z hz ↦ ?_
  have hz' := mem_ball_zero_iff.mp hz
  have hrz' : ‖(radialSeq n : ℂ) * z‖ < 1 := by
    rw [norm_mul, Complex.norm_of_nonneg hr0.le]
    exact (mul_lt_mul_of_pos_left hz' hr0).trans (by linarith)
  rw [HardySpace.diskFunction_sub _ _ hz', Pi.zero_apply, sub_eq_zero,
    diskFunction_analyticToeplitz _ _ hz', dilateHInfty, Complex.evalHInftyDisc_def,
    Complex.bcfZeroExtend_of_mem _ hz, Complex.coe_toHInftyBanachAlg_apply,
    ← diskFunction_symbolHardy a hrz', HardySpace.diskFunction_def, ← tsum_mul_right]
  conv_rhs =>
    rw [← HardySpace.diskEvaluation_apply ⟨z, hz⟩,
      ContinuousLinearMap.map_tsum (HardySpace.diskEvaluation ⟨z, hz⟩) hsum]
  congr 1; funext k
  rw [HardySpace.diskEvaluation_apply, HardySpace.diskFunction_smul,
    diskFunction_hardyShift_pow k φ hz', hardyBasis_repr, mul_pow]; ring
private lemma inner_tsum_smul_left {u : ℕ → HardySpace} {c : ℕ → ℂ}
    (hc : Summable fun k : ℕ ↦ c k • u k) (v : HardySpace) :
    ⟪∑' k : ℕ, c k • u k, v⟫_ℂ = ∑' k : ℕ, starRingEnd ℂ (c k) * ⟪u k, v⟫_ℂ := by
  have heq : starRingEnd ℂ ⟪v, ∑' k : ℕ, c k • u k⟫_ℂ =
      ∑' k : ℕ, starRingEnd ℂ ⟪v, c k • u k⟫_ℂ :=
    (((innerSL ℂ v).hasSum hc.hasSum).map (starRingEnd ℂ).toAddMonoidHom
      Complex.continuous_conj).tsum_eq.symm
  rw [← inner_conj_symm, heq]; congr 1; funext k; rw [inner_smul_right, map_mul, inner_conj_symm]

/-! ### 1. Monomials and polynomial containment in $\mathcal{H}(b)$ -/

namespace DeBrangesRovnyakSpace

/-- The $n$-th monomial $z^n \in \mathcal{H}(b)$ for a non-extreme symbol
`b ∈ closedBall 0 1`, obtained by iterating `forwardShift` on the constant function `1`. -/
def monomial (b : HInftyBanachAlg (ball (0 : ℂ) 1)) (hb : b ∈ closedBall 0 1)
    (hnon : b ∉ extremePoints ℝ (closedBall 0 1)) (n : ℕ) : DeBrangesRovnyakSpace b :=
  ((forwardShift b hb hnon) ^ n) (cauchyKernel b hb hnon ⟨0, mem_ball_self zero_lt_one⟩)

/-- Explicit formula for `DeBrangesRovnyakSpace.monomial`. -/
theorem monomial_def (b : HInftyBanachAlg (ball (0 : ℂ) 1)) (hb : b ∈ closedBall 0 1)
    (hnon : b ∉ extremePoints ℝ (closedBall 0 1)) (n : ℕ) :
    monomial b hb hnon n =
      ((forwardShift b hb hnon) ^ n)
        (cauchyKernel b hb hnon ⟨0, mem_ball_self zero_lt_one⟩) := by rfl

/-- Applying `toHardy b` to `monomial b hb hnon n` yields `hardyBasis n`. -/
@[grind =] theorem toHardy_monomial (b : HInftyBanachAlg (ball (0 : ℂ) 1))
    (hb : b ∈ closedBall 0 1) (hnon : b ∉ extremePoints ℝ (closedBall 0 1)) (n : ℕ) :
    toHardy b (monomial b hb hnon n) = hardyBasis n := by
  induction n with
  | zero => rw [monomial_def, pow_zero, one_apply_eq_self, toHardy_cauchyKernel,
      ← hardyBasis_zero_eq_reproducingKernel_zero]
  | succ k ih => rw [monomial_def, pow_succ', mul_apply_eq_comp, toHardy_forwardShift,
      ← monomial_def, ih, hardyShift_hardyBasis]

/-- The disk function of `monomial b hb hnon n` is $z \mapsto z^n$. -/
@[simp, grind =] theorem diskFunction_monomial (b : HInftyBanachAlg (ball (0 : ℂ) 1))
    (hb : b ∈ closedBall 0 1) (hnon : b ∉ extremePoints ℝ (closedBall 0 1)) (n : ℕ) (z : ℂ) :
    (monomial b hb hnon n).diskFunction z = z ^ n := by
  rw [diskFunction_def, toHardy_monomial, HardySpace.diskFunction_hardyBasis]

/-- `forwardShift` advances `monomial b hb hnon n` to `monomial b hb hnon (n + 1)`. -/
@[simp] theorem forwardShift_monomial (b : HInftyBanachAlg (ball (0 : ℂ) 1))
    (hb : b ∈ closedBall 0 1) (hnon : b ∉ extremePoints ℝ (closedBall 0 1)) (n : ℕ) :
    forwardShift b hb hnon (monomial b hb hnon n) = monomial b hb hnon (n + 1) :=
  injective_toHardy b (by
    rw [toHardy_forwardShift, toHardy_monomial, toHardy_monomial, hardyShift_hardyBasis])

/-- `backwardShift` annihilates `monomial b hb hnon 0`. -/
@[simp] theorem backwardShift_monomial_zero (b : HInftyBanachAlg (ball (0 : ℂ) 1))
    (hb : b ∈ closedBall 0 1) (hnon : b ∉ extremePoints ℝ (closedBall 0 1)) :
    backwardShift b hb (monomial b hb hnon 0) = 0 :=
  injective_toHardy b (by
    rw [toHardy_backwardShift, toHardy_monomial, hardyBackwardShift_hardyBasis_zero, map_zero])

/-- `backwardShift` shifts `monomial b hb hnon (n + 1)` back to `monomial b hb hnon n`. -/
@[simp] theorem backwardShift_monomial_succ (b : HInftyBanachAlg (ball (0 : ℂ) 1))
    (hb : b ∈ closedBall 0 1) (hnon : b ∉ extremePoints ℝ (closedBall 0 1)) (n : ℕ) :
    backwardShift b hb (monomial b hb hnon (n + 1)) = monomial b hb hnon n :=
  injective_toHardy b (by
    rw [toHardy_backwardShift, toHardy_monomial, toHardy_monomial,
      hardyBackwardShift_hardyBasis_succ])

/-- The polynomial subspace of a non-extreme de Branges–Rovnyak space, defined as the linear
span of `{monomial b hb hnon n | n : ℕ}`. -/
def polynomialSubmodule (b : HInftyBanachAlg (ball (0 : ℂ) 1)) (hb : b ∈ closedBall 0 1)
    (hnon : b ∉ extremePoints ℝ (closedBall 0 1)) : Submodule ℂ (DeBrangesRovnyakSpace b) :=
  Submodule.span ℂ (Set.range (monomial b hb hnon))

/-- Explicit formula for `DeBrangesRovnyakSpace.polynomialSubmodule`. -/
theorem polynomialSubmodule_def (b : HInftyBanachAlg (ball (0 : ℂ) 1)) (hb : b ∈ closedBall 0 1)
    (hnon : b ∉ extremePoints ℝ (closedBall 0 1)) :
    polynomialSubmodule b hb hnon = Submodule.span ℂ (Set.range (monomial b hb hnon)) := by rfl

/-- **Polynomial containment iff non-extremality.**
For $b \in \overline{B}_{H^\infty}(0, 1)$, $\mathcal{H}(b)$ contains all monomials $z^n$ (as
elements of $H^2$) if and only if $b$ is not an extreme point of $\overline{B}_{H^\infty}(0, 1)$. -/
theorem containsPolynomials_iff_not_mem_extremePoints {b : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hb : b ∈ closedBall 0 1) :
    (∀ n : ℕ, hardyBasis n ∈
        LinearMap.range ((toHardy b : DeBrangesRovnyakSpace b →L[ℂ] HardySpace) :
          DeBrangesRovnyakSpace b →ₗ[ℂ] HardySpace)) ↔
      b ∉ extremePoints ℝ (closedBall 0 1) := by
  classical
  refine ⟨fun hpoly hext ↦ ?_,
    fun hnon n ↦ ⟨monomial b hb hnon n, toHardy_monomial b hb hnon n⟩⟩
  have hb_ne : b ≠ 0 := fun h0 ↦ Complex.not_mem_extremePoints_closedBall_of_norm_lt_one
    (by simp only [h0, norm_zero, zero_lt_one]) hext
  have hsym_ne : symbolHardy b ≠ 0 := fun h0 ↦ hb_ne <|
    Subtype.ext <| BoundedContinuousFunction.ext fun z ↦ by
      have hz := diskFunction_symbolHardy b (mem_ball_zero_iff.mp z.property)
      rw [h0, HardySpace.diskFunction_zero, Complex.evalHInftyDisc_def,
        Complex.bcfZeroExtend_of_mem b.val z.property] at hz; exact hz.symm
  have hex : ∃ k : ℕ, hardyBasis.repr (symbolHardy b) k ≠ 0 := by
    by_contra hall; push Not at hall
    exact hsym_ne (hardyBasis.repr.injective <| by ext k; simpa using hall k)
  let n : ℕ := Nat.find hex
  have hbn : hardyBasis.repr (symbolHardy b) n ≠ 0 := Nat.find_spec hex
  have hadj : ((analyticToeplitz b)†) (hardyBasis n) =
      starRingEnd ℂ (hardyBasis.repr (symbolHardy b) n) • hardyBasis 0 := by
    apply hardyBasis.repr.injective; ext m
    rw [hardyBasis_repr_adjoint_analyticToeplitz_hardyBasis, map_smul, HilbertBasis.repr_self,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply]
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · simp only [Pi.single_eq_of_ne hm, mul_zero]; split_ifs with hle
      · rw [not_not.mp (Nat.find_min hex (Nat.sub_lt (lt_of_lt_of_le (Nat.pos_of_ne_zero hm) hle)
          (Nat.pos_of_ne_zero hm))), map_zero]
      · rfl
  have hsmul_mem : starRingEnd ℂ (hardyBasis.repr (symbolHardy b) n) • symbolHardy b ∈
      LinearMap.range ((toHardy b : DeBrangesRovnyakSpace b →L[ℂ] HardySpace) :
        DeBrangesRovnyakSpace b →ₗ[ℂ] HardySpace) := by
    have hsub := Submodule.sub_mem _ (hpoly n)
      ⟨((toHardy b)†) (hardyBasis n), toHardy_adjoint_toHardy hb (hardyBasis n)⟩
    have hval : hardyBasis n - (defectOp b) (hardyBasis n) =
        starRingEnd ℂ (hardyBasis.repr (symbolHardy b) n) • symbolHardy b := by
      rw [defectOp_def, sub_apply, one_apply_eq_self, comp_apply, hadj, map_smul, symbolHardy_def,
        sub_sub_cancel]
    rwa [hval] at hsub
  have hsym_sqrt : analyticToeplitz b (hardyBasis 0) ∈
      LinearMap.range ((CFC.sqrt (1 - analyticToeplitz b ∘L (analyticToeplitz b)†) :
        HardySpace →L[ℂ] HardySpace) : HardySpace →ₗ[ℂ] HardySpace) := by
    have hinv := Submodule.smul_mem _
      (starRingEnd ℂ (hardyBasis.repr (symbolHardy b) n))⁻¹ hsmul_mem
    rw [smul_smul, inv_mul_cancel₀ ((map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr hbn),
      one_smul] at hinv
    rw [← defectOp_def, ← symbolHardy_def]; exact (range_toHardy b ▸ hinv)
  obtain ⟨K, hK, hbd⟩ :=
    PaperLib.ContinuousLinearMap.exists_inner_sq_le_defect_of_map_mem_range_sqrt
      (by rw [norm_analyticToeplitz]; exact mem_closedBall_zero_iff.mp hb) hsym_sqrt
  refine Complex.not_mem_extremePoints_of_eval_le_defect hb (mem_ball_self zero_lt_one) hK
    (fun u ↦ ?_) hext
  rw [show u.diskFunction 0 = ⟪hardyBasis 0, u⟫_ℂ by
    rw [hardyBasis_zero_eq_reproducingKernel_zero, HardySpace.inner_reproducingKernel]]
  exact hbd u

/-- **Logarithmic integrability characterization of polynomial containment.**
For $b \in \overline{B}_{H^\infty}(0, 1)$, $\mathcal{H}(b)$ contains all monomials $z^n$ if and
only if $|b^*| < 1$ a.e. on $\mathbb{T}$ and $\log(1 - |b^*|^2) \in L^1(\mathbb{T})$. -/
theorem containsPolynomials_iff_integrable_log {b : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hb : b ∈ closedBall 0 1) :
    (∀ n : ℕ, hardyBasis n ∈
        LinearMap.range ((toHardy b : DeBrangesRovnyakSpace b →L[ℂ] HardySpace) :
          DeBrangesRovnyakSpace b →ₗ[ℂ] HardySpace)) ↔
      (∀ᵐ t : UnitAddCircle ∂volume, ‖Complex.radialBoundaryValue b t‖ < 1) ∧
        Integrable (fun t : UnitAddCircle ↦
          Real.log (1 - ‖Complex.radialBoundaryValue b t‖ ^ 2)) volume :=
  (containsPolynomials_iff_not_mem_extremePoints hb).trans
    (Complex.not_mem_extremePoints_closedBall_hInfty_iff_integrable hb)

/-! ### 2. Pythagorean ratio $\phi = b / a$, monomial norms, and polynomial density -/

/-- The ratio $\phi(z) = b(z) / a(z)$ formed from $b$ and its canonical outer Pythagorean mate
$a = \mathrm{pythagoreanMate}(b)$. -/
def pythagoreanRatio (b : HInftyBanachAlg (ball (0 : ℂ) 1)) (z : ℂ) : ℂ :=
  Complex.evalHInftyDisc b z / Complex.evalHInftyDisc (Complex.pythagoreanMate b) z

/-- Explicit formula for `DeBrangesRovnyakSpace.pythagoreanRatio`. -/
theorem pythagoreanRatio_def (b : HInftyBanachAlg (ball (0 : ℂ) 1)) (z : ℂ) :
    pythagoreanRatio b z =
      Complex.evalHInftyDisc b z / Complex.evalHInftyDisc (Complex.pythagoreanMate b) z := by rfl

/-- For non-extreme `b ∈ closedBall 0 1`, `pythagoreanRatio b` is holomorphic on `ball 0 1`. -/
theorem differentiableOn_pythagoreanRatio {b : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hb : b ∈ closedBall 0 1) (hnon : b ∉ extremePoints ℝ (closedBall 0 1)) :
    DifferentiableOn ℂ (pythagoreanRatio b) (ball (0 : ℂ) 1) :=
  (Complex.differentiableOn_evalHInftyDisc b).div
    (Complex.differentiableOn_evalHInftyDisc (Complex.pythagoreanMate b))
    (Complex.isPythagoreanPair_pythagoreanMate hb hnon).evalHInftyDisc_ne_zero

/-- The $n$-th Taylor coefficient $\hat{\phi}(n) = \phi^{(n)}(0) / n!$ of `pythagoreanRatio b`. -/
def pythagoreanRatioCoeff (b : HInftyBanachAlg (ball (0 : ℂ) 1)) (n : ℕ) : ℂ :=
  iteratedDeriv n (pythagoreanRatio b) 0 / (n.factorial : ℂ)

/-- Explicit formula for `DeBrangesRovnyakSpace.pythagoreanRatioCoeff`. -/
theorem pythagoreanRatioCoeff_def (b : HInftyBanachAlg (ball (0 : ℂ) 1)) (n : ℕ) :
    pythagoreanRatioCoeff b n =
      iteratedDeriv n (pythagoreanRatio b) 0 / (n.factorial : ℂ) := by rfl

private lemma hardyBasis_repr_symbolHardy_eq_cauchyProduct {a b : HInf}
    (hab : Complex.IsPythagoreanPair a b) (hb : b ∈ closedBall 0 1)
    (hnon : b ∉ extremePoints ℝ (closedBall 0 1)) (k : ℕ) :
    hardyBasis.repr (symbolHardy b) k = ∑ i ∈ Finset.range (k + 1),
      hardyBasis.repr (symbolHardy a) i * pythagoreanRatioCoeff b (k - i) := by
  have ha_eq := Complex.eq_pythagoreanMate_of_isPythagoreanPair hab
  have hev : Complex.evalHInftyDisc b =ᶠ[𝓝 (0 : ℂ)]
      (Complex.evalHInftyDisc a * pythagoreanRatio b) := Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨ball (0 : ℂ) 1, isOpen_ball.mem_nhds (mem_ball_self zero_lt_one), fun z hz ↦ by
      simp only [Pi.mul_apply, pythagoreanRatio_def, ← ha_eq]
      exact (mul_div_cancel₀ _ (hab.evalHInftyDisc_ne_zero z hz)).symm⟩
  have hca : ContDiffAt ℂ k (Complex.evalHInftyDisc a) 0 :=
    (((Complex.differentiableOn_evalHInftyDisc a).contDiffOn isOpen_ball).contDiffAt
      (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).of_le le_top
  have hcφ : ContDiffAt ℂ k (pythagoreanRatio b) 0 :=
    (((differentiableOn_pythagoreanRatio hb hnon).contDiffOn isOpen_ball).contDiffAt
      (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).of_le le_top
  rw [hardyBasis_repr_symbolHardy_eq_iteratedDeriv, hev.iteratedDeriv_eq,
    iteratedDeriv_mul hca hcφ, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hfac : (k.choose i : ℂ) * (i.factorial : ℂ) * ((k - i).factorial : ℂ) = (k.factorial : ℂ) :=
    by exact_mod_cast (Nat.choose_mul_factorial_mul_factorial
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
  have hif : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
  have hkf : ((k - i).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (k - i)
  have hkf' : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  rw [hardyBasis_repr_symbolHardy_eq_iteratedDeriv, pythagoreanRatioCoeff_def]
  field_simp [hif, hkf, hkf']; rw [← hfac]; ring

/-- **Second Sarason coordinate of a monomial.** For every Pythagorean pair `(a, b)` and every
$n \in \mathbb{N}$, the mate component of `monomial b hb hnon n` under `(sarasonPairEquiv hab).symm`
is $-\sum_{j=0}^n \overline{\hat{\phi}(n - j)}\,e_j$. -/
theorem snd_sarasonPairEquiv_symm_monomial {a b : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hab : Complex.IsPythagoreanPair a b) (hb : b ∈ closedBall 0 1)
    (hnon : b ∉ extremePoints ℝ (closedBall 0 1)) (n : ℕ) :
    ((sarasonPairEquiv hab).symm (monomial b hb hnon n)).val.snd =
      - ∑ j ∈ Finset.range (n + 1),
        starRingEnd ℂ (pythagoreanRatioCoeff b (n - j)) • hardyBasis j := by
  let mSnd : HardySpace :=
    - ∑ j ∈ Finset.range (n + 1), starRingEnd ℂ (pythagoreanRatioCoeff b (n - j)) • hardyBasis j
  have hmem : WithLp.toLp 2 (hardyBasis n, mSnd) ∈ sarasonPairSubmodule a b := by
    rw [mem_sarasonPairSubmodule_iff]; apply hardyBasis.repr.injective; ext m
    simp only [map_add, FunLike.coe_add, Pi.add_apply, map_zero, FunLike.coe_zero, Pi.zero_apply]
    change hardyBasis.repr (((analyticToeplitz b)†) (hardyBasis n)) m +
      hardyBasis.repr (((analyticToeplitz a)†) mSnd) m = 0
    rw [hardyBasis_repr_adjoint_analyticToeplitz_hardyBasis]
    have hmsnd : hardyBasis.repr (((analyticToeplitz a)†) mSnd) m =
        - ∑ j ∈ Finset.range (n + 1), starRingEnd ℂ (pythagoreanRatioCoeff b (n - j)) *
          (if m ≤ j then starRingEnd ℂ (hardyBasis.repr (symbolHardy a) (j - m)) else 0) := by
      dsimp only [mSnd]; rw [map_neg, map_sum, map_neg, FunLike.coe_neg, Pi.neg_apply, map_sum,
        FunLike.coe_sum, Finset.sum_apply]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        hardyBasis_repr_adjoint_analyticToeplitz_hardyBasis]
    rw [hmsnd]; by_cases hmn : m ≤ n
    · rw [ite_eq_left hmn]; set k : ℕ := n - m
      rw [show n + 1 = m + (k + 1) by omega, Finset.sum_range_add, Finset.sum_eq_zero fun j hj ↦ by
        rw [ite_eq_right (not_le.mpr (Finset.mem_range.mp hj)), mul_zero], zero_add]
      have hsec : ∑ i ∈ Finset.range (k + 1),
          starRingEnd ℂ (pythagoreanRatioCoeff b (n - (m + i))) *
            (if m ≤ m + i then starRingEnd ℂ (hardyBasis.repr (symbolHardy a) (m + i - m)) else 0) =
          starRingEnd ℂ (hardyBasis.repr (symbolHardy b) k) := by
        rw [hardyBasis_repr_symbolHardy_eq_cauchyProduct hab hb hnon k, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [ite_eq_left (Nat.le_add_right m i), Nat.add_sub_cancel_left,
          show n - (m + i) = k - i by omega, map_mul, mul_comm]
      rw [hsec, add_neg_cancel]
    · rw [ite_eq_right hmn, zero_add, neg_eq_zero]; refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [ite_eq_right (by omega : ¬ m ≤ j), mul_zero]
  have heq : (sarasonPairEquiv hab).symm (monomial b hb hnon n) =
      ⟨WithLp.toLp 2 (hardyBasis n, mSnd), hmem⟩ := SarasonPairSpace.eq_of_fst_eq hab (by
    rw [← SarasonPairSpace.fstCLM_apply, fstCLM_sarasonPairEquiv_symm, toHardy_monomial]; rfl)
  rw [heq]; rfl

/-- **Exact squared norm of monomials in non-extreme $\mathcal{H}(b)$.**
$\|z^n\|_{\mathcal{H}(b)}^2 = 1 + \sum_{k=0}^n |\hat{\phi}(k)|^2$. -/
theorem norm_monomial_sq (b : HInftyBanachAlg (ball (0 : ℂ) 1)) (hb : b ∈ closedBall 0 1)
    (hnon : b ∉ extremePoints ℝ (closedBall 0 1)) (n : ℕ) :
    ‖monomial b hb hnon n‖ ^ 2 =
      1 + ∑ k ∈ Finset.range (n + 1), ‖pythagoreanRatioCoeff b k‖ ^ 2 := by
  let hab := Complex.isPythagoreanPair_pythagoreanMate hb hnon
  let p := (sarasonPairEquiv hab).symm (monomial b hb hnon n)
  have hnorm_p : ‖monomial b hb hnon n‖ ^ 2 = ‖p.val.fst‖ ^ 2 + ‖p.val.snd‖ ^ 2 := by
    rw [← LinearIsometryEquiv.norm_map (sarasonPairEquiv hab).symm, SarasonPairSpace.norm_sq_eq p]
  have hfst : ‖p.val.fst‖ ^ 2 = 1 := by
    rw [← SarasonPairSpace.fstCLM_apply, fstCLM_sarasonPairEquiv_symm, toHardy_monomial,
      hardyBasis.orthonormal.1 n, one_pow]
  have hsnd : ‖p.val.snd‖ ^ 2 = ∑ k ∈ Finset.range (n + 1), ‖pythagoreanRatioCoeff b k‖ ^ 2 := by
    rw [snd_sarasonPairEquiv_symm_monomial hab hb hnon n, norm_neg,
      norm_sq_eq_tsum_hardyBasis_repr]
    simp_rw [hardyBasis_repr_sum_range_smul]
    rw [tsum_eq_sum (s := Finset.range (n + 1)) fun k hk ↦ by
      rw [ite_eq_right (by intro h; exact hk (Finset.mem_range.mpr (Nat.lt_succ_of_le h))),
        norm_zero, zero_pow two_ne_zero]]
    refine (Finset.sum_congr rfl fun k hk ↦ by
      rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), RCLike.norm_conj]).trans ?_
    simpa only [Nat.add_sub_cancel] using
      Finset.sum_range_reflect (fun k ↦ ‖pythagoreanRatioCoeff b k‖ ^ 2) (n + 1)
  rw [hnorm_p, hfst, hsnd]
private lemma exists_bound_pythagoreanRatioCoeff_mul_pow {b : HInf} (hb : b ∈ closedBall 0 1)
    (hnon : b ∉ extremePoints ℝ (closedBall 0 1)) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ k : ℕ, ‖pythagoreanRatioCoeff b k‖ * r ^ k ≤ C := by
  have hsum : Summable (fun k : ℕ ↦ pythagoreanRatioCoeff b k * (r : ℂ) ^ k) :=
    (Complex.hasSum_taylorSeries_on_ball (differentiableOn_pythagoreanRatio hb hnon)
      (by rwa [mem_ball_zero_iff, Complex.norm_of_nonneg hr0.le])).summable.congr fun k ↦ by
        simp only [sub_zero, smul_eq_mul, pythagoreanRatioCoeff_def, div_eq_inv_mul]; ring
  have hlim : Tendsto (fun k : ℕ ↦ ‖pythagoreanRatioCoeff b k‖ * r ^ k) atTop (𝓝 0) :=
    (by simpa only [norm_zero] using hsum.tendsto_atTop_zero.norm :
      Tendsto (fun k ↦ ‖pythagoreanRatioCoeff b k * (r : ℂ) ^ k‖) atTop (𝓝 0)).congr fun k ↦ by
        rw [norm_mul, norm_pow, Complex.norm_of_nonneg hr0.le]
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) 1 zero_lt_one
  refine ⟨max 1 (∑ k ∈ Finset.range N, ‖pythagoreanRatioCoeff b k‖ * r ^ k), le_max_left _ _,
    fun k ↦ ?_⟩
  by_cases hk : k < N
  · exact (Finset.single_le_sum (fun j _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr0.le j))
      (Finset.mem_range.mpr hk)).trans (le_max_right _ _)
  · have hlt := hN k (not_lt.mp hk)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hr0.le k))]
      at hlt; exact hlt.le.trans (le_max_left _ _)

/-- **Polynomial density in non-extreme $\mathcal{H}(b)$.**
When $b \in \overline{B}_{H^\infty}(0, 1)$ is non-extreme, the polynomial subspace is dense in
$\mathcal{H}(b)$. -/
theorem topologicalClosure_polynomialSubmodule (b : HInftyBanachAlg (ball (0 : ℂ) 1))
    (hb : b ∈ closedBall 0 1) (hnon : b ∉ extremePoints ℝ (closedBall 0 1)) :
    (polynomialSubmodule b hb hnon).topologicalClosure = ⊤ := by
  have hle : span ℂ (Set.range (cauchyKernel b hb hnon)) ≤
      (polynomialSubmodule b hb hnon).topologicalClosure := by
    rw [span_le]; rintro _ ⟨w, rfl⟩
    let r : ℝ := (1 + ‖(w : ℂ)‖) / 2
    have hw_lt : ‖(w : ℂ)‖ < 1 := mem_ball_zero_iff.mp w.property
    have hr0 : 0 < r := by dsimp only [r]; linarith [norm_nonneg (w : ℂ)]
    have hr1 : r < 1 := by dsimp only [r]; linarith
    have hwr : ‖(w : ℂ)‖ < r := by dsimp only [r]; linarith
    obtain ⟨C, hC1, hCbd⟩ := exists_bound_pythagoreanRatioCoeff_mul_pow hb hnon hr0 hr1
    let q : ℝ := ‖(w : ℂ)‖ / r
    have hq_nn : 0 ≤ q := div_nonneg (norm_nonneg _) hr0.le
    have hq_lt : q < 1 := (div_lt_one hr0).mpr hwr
    have hmon_bd (n : ℕ) : ‖monomial b hb hnon n‖ ≤ ((n : ℝ) + 2) * C / r ^ n := by
      have hX : 1 ≤ C / r ^ n := (one_le_div (pow_pos hr0 n)).mpr
        ((pow_le_one₀ hr0.le hr1.le).trans hC1)
      have hsum_le : ∑ k ∈ Finset.range (n + 1), ‖pythagoreanRatioCoeff b k‖ ^ 2 ≤
          ((n : ℝ) + 1) * (C / r ^ n) ^ 2 := by
        calc ∑ k ∈ Finset.range (n + 1), ‖pythagoreanRatioCoeff b k‖ ^ 2
            ≤ ∑ _k ∈ Finset.range (n + 1), (C / r ^ n) ^ 2 := Finset.sum_le_sum fun k hk ↦ by
              refine pow_le_pow_left₀ (norm_nonneg _) ((le_div_iff₀ (pow_pos hr0 n)).mpr ?_) 2
              exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0.le hr1.le
                (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) (norm_nonneg _)).trans (hCbd k)
          _ = ((n : ℝ) + 1) * (C / r ^ n) ^ 2 := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; rfl
      have hsq : ‖monomial b hb hnon n‖ ^ 2 ≤ (((n : ℝ) + 2) * C / r ^ n) ^ 2 := by
        rw [norm_monomial_sq b hb hnon n]
        have hXsq : 1 ≤ (C / r ^ n) ^ 2 := by nlinarith
        have h1 : 1 + ((n : ℝ) + 1) * (C / r ^ n) ^ 2 ≤ (((n : ℝ) + 2) * (C / r ^ n)) ^ 2 := by
          nlinarith [Nat.cast_nonneg (α := ℝ) n, sq_nonneg (C / r ^ n)]
        calc 1 + ∑ k ∈ Finset.range (n + 1), ‖pythagoreanRatioCoeff b k‖ ^ 2
            ≤ (((n : ℝ) + 2) * (C / r ^ n)) ^ 2 := by linarith
          _ = (((n : ℝ) + 2) * C / r ^ n) ^ 2 := by ring
      nlinarith [norm_nonneg (monomial b hb hnon n),
        show 0 ≤ ((n : ℝ) + 2) * C / r ^ n by positivity]
    have hsum_maj : Summable fun n : ℕ ↦ C * (((n : ℝ) + 2) * q ^ n) := by
      have h1 : Summable fun n : ℕ ↦ (n : ℝ) * q ^ n :=
        (summable_norm_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1
          (by rwa [Real.norm_of_nonneg hq_nn])).congr fun n ↦ by
            rw [pow_one, Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hq_nn n))]
      exact ((h1.add ((summable_geometric_of_lt_one hq_nn hq_lt).mul_left 2)).mul_left C).congr
        fun n ↦ by ring
    have hsum : Summable fun n : ℕ ↦ (starRingEnd ℂ (w : ℂ)) ^ n • monomial b hb hnon n :=
      Summable.of_norm_bounded hsum_maj fun n ↦ by
        rw [norm_smul, norm_pow, RCLike.norm_conj]
        have hqp : q ^ n = ‖(w : ℂ)‖ ^ n / r ^ n := div_pow ‖(w : ℂ)‖ r n
        calc ‖(w : ℂ)‖ ^ n * ‖monomial b hb hnon n‖
            ≤ ‖(w : ℂ)‖ ^ n * (((n : ℝ) + 2) * C / r ^ n) :=
              mul_le_mul_of_nonneg_left (hmon_bd n) (pow_nonneg (norm_nonneg _) n)
          _ = C * (((n : ℝ) + 2) * q ^ n) := by rw [hqp]; ring
    have hh_eq : ∑' n : ℕ, (starRingEnd ℂ (w : ℂ)) ^ n • monomial b hb hnon n =
        cauchyKernel b hb hnon w := by
      apply injective_toHardy b; rw [toHardy_cauchyKernel, ContinuousLinearMap.map_tsum _ hsum]
      have hsum_h : Summable fun n : ℕ ↦ (starRingEnd ℂ (w : ℂ)) ^ n • hardyBasis n :=
        ((toHardy b).hasSum hsum.hasSum).summable.congr fun n ↦ by rw [map_smul, toHardy_monomial]
      rw [show (∑' n : ℕ, toHardy b ((starRingEnd ℂ (w : ℂ)) ^ n • monomial b hb hnon n)) =
          ∑' n : ℕ, (starRingEnd ℂ (w : ℂ)) ^ n • hardyBasis n by
        congr 1; funext n; rw [map_smul, toHardy_monomial]]
      apply hardyBasis.repr.injective; ext k
      rw [hardyBasis_repr_tsum_smul hsum_h k, HardySpace.hardyBasis_repr_reproducingKernel]
    rw [← hh_eq]
    refine (polynomialSubmodule b hb hnon).isClosed_topologicalClosure.mem_of_tendsto hsum.hasSum
      (Eventually.of_forall fun _ ↦ Submodule.le_topologicalClosure _ <|
        Submodule.sum_mem _ fun n _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩))
  exact top_unique <| (topologicalClosure_span_cauchyKernel b hb hnon) ▸
    SetLike.coe_subset_coe.mp (closure_minimal (SetLike.coe_subset_coe.mpr hle)
      (polynomialSubmodule b hb hnon).isClosed_topologicalClosure)

/-- Polynomial density in non-extreme $\mathcal{H}(b)$ stated via `Dense`. -/
theorem dense_polynomialSubmodule (b : HInftyBanachAlg (ball (0 : ℂ) 1))
    (hb : b ∈ closedBall 0 1) (hnon : b ∉ extremePoints ℝ (closedBall 0 1)) :
    Dense (polynomialSubmodule b hb hnon : Set (DeBrangesRovnyakSpace b)) :=
  Submodule.dense_iff_topologicalClosure_eq_top.mpr
    (topologicalClosure_polynomialSubmodule b hb hnon)

/-! ### 3. Bounded monomials, $\phi = b / a \in H^2$, and inverse-defect integrability -/

private lemma summable_pythagoreanRatioCoeff_iff_exists_hardySpace {b : HInf}
    (hb : b ∈ closedBall 0 1) (hnon : b ∉ extremePoints ℝ (closedBall 0 1)) :
    Summable (fun k : ℕ ↦ ‖pythagoreanRatioCoeff b k‖ ^ 2) ↔
      ∃ φ : HardySpace, ∀ z ∈ ball (0 : ℂ) 1, φ.diskFunction z = pythagoreanRatio b z := by
  constructor
  · intro hsum
    let φ : HardySpace := hardyBasis.repr.symm
      ⟨pythagoreanRatioCoeff b, memℓp_gen (by simpa [Real.rpow_two] using hsum)⟩
    refine ⟨φ, fun z hz ↦ ?_⟩; rw [HardySpace.diskFunction_def]
    have hcoeff (k : ℕ) : AddCircle.fourierCoeff (φ : L2T) k =
        (k.factorial : ℂ)⁻¹ * iteratedDeriv k (pythagoreanRatio b) 0 := by
      rw [← hardyBasis_repr, LinearIsometryEquiv.apply_symm_apply]
      change pythagoreanRatioCoeff b k = _; rw [pythagoreanRatioCoeff_def, div_eq_inv_mul]
    simp_rw [hcoeff]
    simpa only [sub_zero] using
      Complex.taylorSeries_eq_on_ball' hz (differentiableOn_pythagoreanRatio hb hnon)
  · rintro ⟨φ, hφ⟩
    have hcoeff (k : ℕ) : hardyBasis.repr φ k = pythagoreanRatioCoeff b k := by
      rw [hardyBasis_repr_eq_iteratedDeriv, (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨ball (0 : ℂ) 1, isOpen_ball.mem_nhds (mem_ball_self zero_lt_one), hφ⟩).iteratedDeriv_eq,
        pythagoreanRatioCoeff_def]
    simpa only [hcoeff] using summable_norm_sq_hardyBasis_repr φ

/-- **Monomial norm boundedness iff square-summability of Taylor coefficients of $b / a$.** -/
theorem bddAbove_norm_monomial_iff_summable_pythagoreanRatioCoeff
    {b : HInftyBanachAlg (ball (0 : ℂ) 1)} (hb : b ∈ closedBall 0 1)
    (hnon : b ∉ extremePoints ℝ (closedBall 0 1)) :
    BddAbove (Set.range fun n : ℕ ↦ ‖monomial b hb hnon n‖) ↔
      Summable (fun k : ℕ ↦ ‖pythagoreanRatioCoeff b k‖ ^ 2) := by
  constructor
  · rintro ⟨M, hM⟩
    refine summable_of_sum_le (fun _ ↦ sq_nonneg _) (c := (max M 0) ^ 2) fun s ↦ ?_
    let N : ℕ := s.sup id
    have hsq : ‖monomial b hb hnon N‖ ^ 2 ≤ (max M 0) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) ((hM ⟨N, rfl⟩).trans (le_max_left M 0)) 2
    rw [norm_monomial_sq b hb hnon N] at hsq
    calc ∑ k ∈ s, ‖pythagoreanRatioCoeff b k‖ ^ 2
        ≤ ∑ k ∈ Finset.range (N + 1), ‖pythagoreanRatioCoeff b k‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ Finset.mem_range.mpr
            (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))) fun _ _ _ ↦ sq_nonneg _
      _ ≤ (max M 0) ^ 2 := by linarith
  · intro hsum
    refine ⟨√(1 + ∑' k : ℕ, ‖pythagoreanRatioCoeff b k‖ ^ 2), ?_⟩; rintro _ ⟨n, rfl⟩
    refine Real.le_sqrt_of_sq_le ?_; rw [norm_monomial_sq b hb hnon n]
    linarith [hsum.sum_le_tsum (Finset.range (n + 1)) (fun _ _ ↦ sq_nonneg _)]

/-- **Monomial norm boundedness iff $\phi = b / a$ belongs to $H^2(\mathbb{T})$.** -/
theorem bddAbove_norm_monomial_iff_exists_hardySpace
    {b : HInftyBanachAlg (ball (0 : ℂ) 1)} (hb : b ∈ closedBall 0 1)
    (hnon : b ∉ extremePoints ℝ (closedBall 0 1)) :
    BddAbove (Set.range fun n : ℕ ↦ ‖monomial b hb hnon n‖) ↔
      ∃ φ : HardySpace, ∀ z ∈ ball (0 : ℂ) 1, φ.diskFunction z = pythagoreanRatio b z :=
  (bddAbove_norm_monomial_iff_summable_pythagoreanRatioCoeff hb hnon).trans
    (summable_pythagoreanRatioCoeff_iff_exists_hardySpace hb hnon)

private lemma analyticToeplitz_pythagoreanMate_eq_symbolHardy {b : HInf}
    (hb : b ∈ closedBall 0 1) (hnon : b ∉ extremePoints ℝ (closedBall 0 1)) {φ : HardySpace}
    (hφ : ∀ z ∈ ball (0 : ℂ) 1, φ.diskFunction z = pythagoreanRatio b z) :
    analyticToeplitz (Complex.pythagoreanMate b) φ = symbolHardy b := by
  have hab := Complex.isPythagoreanPair_pythagoreanMate hb hnon
  refine sub_eq_zero.mp <| (HardySpace.eqOn_diskFunction_zero_iff _).mp fun z hz ↦ ?_
  have hz' := mem_ball_zero_iff.mp hz
  rw [HardySpace.diskFunction_sub _ _ hz', Pi.zero_apply, sub_eq_zero,
    diskFunction_analyticToeplitz _ _ hz', hφ z hz, pythagoreanRatio_def,
    mul_div_cancel₀ _ (hab.evalHInftyDisc_ne_zero z hz), diskFunction_symbolHardy b hz']
private lemma exists_outer_cutoff_seq {b : HInf} (hb : b ∈ closedBall 0 1)
    (hnon : b ∉ extremePoints ℝ (closedBall 0 1)) (n : ℕ) :
    let a := Complex.pythagoreanMate b; let ε : ℝ := 1 / ((n : ℝ) + 2)
    ∃ v w : HInf, Complex.IsOuterElement v ∧ v * w = 1 ∧ w * v = 1 ∧
      (∀ᵐ t : UnitAddCircle ∂volume, ‖rbv v t‖ = max ‖rbv a t‖ ε) := by
  have ha_le1 : ‖Complex.pythagoreanMate b‖ ≤ 1 :=
    (Complex.isPythagoreanPair_iff.mp (Complex.isPythagoreanPair_pythagoreanMate hb hnon)).1
  let a := Complex.pythagoreanMate b; let ε : ℝ := 1 / ((n : ℝ) + 2)
  have hε_pos : 0 < ε := by positivity
  have hε_le1 : ε ≤ 1 := by dsimp only [ε]; rw [div_le_one (by positivity)]; linarith
  let η : UnitAddCircle → ℝ := fun t ↦ max ‖rbv a t‖ ε
  have hu_le0 (t) : Real.log (η t) ≤ 0 := Real.log_nonpos (hε_pos.trans_le (le_max_right _ _)).le
    (max_le ((Complex.norm_radialBoundaryValue_le_norm a t).trans ha_le1) hε_le1)
  have hu_int : Integrable (fun t ↦ Real.log (η t)) volume :=
    (integrable_const |Real.log ε|).mono' (Real.measurable_log.comp_aemeasurable
      ((Complex.integrable_radialBoundaryValue_hInfty a).aestronglyMeasurable.norm.aemeasurable.max
        aemeasurable_const)).aestronglyMeasurable (Eventually.of_forall fun t ↦ by
      rw [Real.norm_eq_abs, abs_of_nonpos (hu_le0 t),
        abs_of_nonpos (Real.log_nonpos hε_pos.le hε_le1)]
      linarith [Real.log_le_log hε_pos (le_max_right ‖rbv a t‖ ε)])
  obtain ⟨v, _, hv_bd, hv_out⟩ := Complex.exists_outer_norm_le_and_ae_radialBoundaryValue_eq
    hu_int (M := 0) (Eventually.of_forall hu_le0)
  have hv_ae : ∀ᵐ t ∂volume, ‖rbv v t‖ = η t :=
    hv_bd.mono fun t ht ↦ ht.trans (Real.exp_log (hε_pos.trans_le (le_max_right _ _)))
  obtain ⟨w, hvw⟩ := (Complex.isUnit_of_isOuterElement_of_ae_le_norm hv_out hε_pos
    (hv_ae.mono fun t ht ↦ by rw [ht]; exact le_max_right _ _)).exists_right_inv
  exact ⟨v, w, hv_out, hvw, by rw [mul_comm]; exact hvw, hv_ae⟩
private lemma tendsto_norm_eval_of_norm_le_one_of_zero {q : ℕ → HInf} (hq_norm : ∀ n, ‖q n‖ ≤ 1)
    (hlim0 : Tendsto (fun n : ℕ ↦ ‖evalD (q n) 0‖) atTop (𝓝 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Tendsto (fun n : ℕ ↦ ‖evalD (q n) z‖) atTop (𝓝 1) := by
  let c : ℕ → ℂ := fun n ↦ if evalD (q n) 0 = 0 then 1
    else starRingEnd ℂ (evalD (q n) 0) / (‖evalD (q n) 0‖ : ℂ)
  have hc_norm (n : ℕ) : ‖c n‖ = 1 := by
    dsimp only [c]; split_ifs with h0
    · exact norm_one
    · have hp := norm_pos_iff.mpr h0
      rw [norm_div, Complex.norm_conj, Complex.norm_of_nonneg hp.le, div_self hp.ne']
  let f : ℕ → HardySpace := fun n ↦ symbolHardy (c n • q n)
  have hf_sub_lim : Tendsto (fun n : ℕ ↦ ‖f n - hardyBasis 0‖) atTop (𝓝 0) := by
    have hsq_le : ∀ᶠ n : ℕ in atTop, ‖f n - hardyBasis 0‖ ^ 2 ≤ 2 * (1 - ‖evalD (q n) 0‖) :=
      (hlim0.eventually (Ioi_mem_nhds zero_lt_one)).mono fun n hp ↦ by
        have hfn_le : ‖f n‖ ≤ 1 := by
          dsimp only [f]; rw [symbolHardy_def]
          exact (le_opNorm _ _).trans <| (by rw [norm_analyticToeplitz, hardyBasis.orthonormal.1 0,
            mul_one, norm_smul, hc_norm n, one_mul]; exact hq_norm n)
        have hinner : ⟪hardyBasis 0, f n⟫_ℂ = (‖evalD (q n) 0‖ : ℂ) := by
          rw [hardyBasis_zero_eq_reproducingKernel_zero, HardySpace.inner_reproducingKernel]
          dsimp only [f, c]; rw [diskFunction_symbolHardy _ (by simp), Complex.evalHInftyDisc_smul,
            ite_eq_right (norm_pos_iff.mp hp), div_mul_eq_mul_div, Complex.conj_mul', sq,
            mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hp.ne')]
        have hre : RCLike.re ⟪f n, hardyBasis 0⟫_ℂ = ‖evalD (q n) 0‖ := by
          rw [← inner_conj_symm, hinner]; simp
        rw [norm_sub_sq (𝕜 := ℂ), hre, hardyBasis.orthonormal.1 0]; nlinarith [norm_nonneg (f n)]
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _) hsq_le (by simpa only [sub_self,
        mul_zero] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hlim0).const_mul 2)).sqrt
  have hpt : Tendsto (fun n : ℕ ↦ c n * evalD (q n) z) atTop (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbd (n : ℕ) : ‖c n * evalD (q n) z - 1‖ ≤
        ‖f n - hardyBasis 0‖ / Real.sqrt (1 - ‖z‖ ^ 2) := by
      have hval : (f n - hardyBasis 0).diskFunction z = c n * evalD (q n) z - 1 := by
        rw [HardySpace.diskFunction_sub _ _ (mem_ball_zero_iff.mp hz),
          HardySpace.diskFunction_hardyBasis, pow_zero]
        dsimp only [f]; rw [diskFunction_symbolHardy _ (mem_ball_zero_iff.mp hz),
          Complex.evalHInftyDisc_smul]
      rw [← hval]
      exact (f n - hardyBasis 0).norm_diskFunction_le (mem_ball_zero_iff.mp hz)
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hbd
      (by simpa only [zero_div] using hf_sub_lim.div_const (Real.sqrt (1 - ‖z‖ ^ 2)))
  simpa only [norm_one] using hpt.norm.congr fun n ↦ by rw [norm_mul, hc_norm n, one_mul]
private lemma integral_norm_sq_pythagoreanRatio_radial_le {b : HInf} (hb : b ∈ closedBall 0 1)
    (hnon : b ∉ extremePoints ℝ (closedBall 0 1))
    (hint : Integrable (fun t : UnitAddCircle ↦ (1 - ‖rbv b t‖ ^ 2)⁻¹) volume)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∫ t : UnitAddCircle, ‖pythagoreanRatio b ((r : ℂ) * toC t)‖ ^ 2 ∂μT ≤
      ∫ t : UnitAddCircle, (1 - ‖rbv b t‖ ^ 2)⁻¹ := by
  classical
  have hab := Complex.isPythagoreanPair_pythagoreanMate hb hnon
  obtain ⟨ha_le1, _, ha_out, _, _, hae_py⟩ := Complex.isPythagoreanPair_iff.mp hab
  obtain ⟨ha_nz, _, ha_bd_nz, ha_log_int, ha_log_eq⟩ := Complex.isOuterElement_iff.mp ha_out
  let a := Complex.pythagoreanMate b; let z0 : ball (0 : ℂ) 1 := ⟨0, mem_ball_self zero_lt_one⟩
  let M : ℝ := ∫ t : UnitAddCircle, (1 - ‖rbv b t‖ ^ 2)⁻¹
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  let v : ℕ → HInf := fun n ↦ (exists_outer_cutoff_seq hb hnon n).choose
  let w : ℕ → HInf := fun n ↦ (exists_outer_cutoff_seq hb hnon n).choose_spec.choose
  have hspec (n : ℕ) := (exists_outer_cutoff_seq hb hnon n).choose_spec.choose_spec
  let q : ℕ → HInf := fun n ↦ a * w n; let H : ℕ → HardySpace := fun n ↦ symbolHardy (b * w n)
  have hvw_ae (n : ℕ) : ∀ᵐ t : UnitAddCircle ∂volume, rbv (v n) t * rbv (w n) t = 1 := by
    filter_upwards [Complex.fatouRadialLimitProperty (v n),
      Complex.fatouRadialLimitProperty (w n)] with t ⟨Lv, hLv⟩ ⟨Lw, hLw⟩
    have hmul := hLv.mul hLw; rw [(hspec n).2.1] at hmul
    dsimp only [rbv]; rw [hLv.radialBoundaryValue_eq, hLw.radialBoundaryValue_eq]
    exact hmul.unique (Complex.hasRadialBoundaryLimitAt_one t)
  have hq_norm (n : ℕ) : ‖q n‖ ≤ 1 := by
    refine Complex.norm_hInfty_le_of_ae_norm_radialBoundaryValue_le zero_le_one ?_
    filter_upwards [Complex.fatouRadialLimitProperty a, Complex.fatouRadialLimitProperty (w n),
      hvw_ae n, (hspec n).2.2.2] with t ⟨La, hLa⟩ ⟨Lw, hLw⟩ h1 hvbd
    rw [(hLa.mul hLw).radialBoundaryValue_eq, ← hLa.radialBoundaryValue_eq,
      ← hLw.radialBoundaryValue_eq, norm_mul]
    have hvn_pos : 0 < ‖rbv (v n) t‖ := by
      rw [hvbd]; exact lt_of_lt_of_le (by positivity : 0 < ε n) (le_max_right _ _)
    have h1' := congrArg Norm.norm h1; rw [norm_mul, norm_one] at h1'
    rw [eq_inv_of_mul_eq_one_right h1', ← div_eq_mul_inv, div_le_one hvn_pos, hvbd]
    exact le_max_left _ _
  have hlim_log : Tendsto (fun n : ℕ ↦ Real.log ‖(v n).val z0‖) atTop (𝓝
      (Real.log ‖a.val z0‖)) := by
    have hv_log (n : ℕ) : Real.log ‖(v n).val z0‖ =
        ∫ t : UnitAddCircle, Real.log (max ‖rbv a t‖ (ε n)) := by
      rw [(Complex.isOuterElement_iff.mp (hspec n).1).2.2.2.2]
      exact integral_congr_ae ((hspec n).2.2.2.mono fun _ ht ↦ congrArg Real.log ht)
    simp_rw [hv_log]; rw [ha_log_eq]
    refine tendsto_integral_of_dominated_convergence (fun t ↦ ‖Real.log ‖rbv a t‖‖)
      (fun n ↦ (Real.measurable_log.comp_aemeasurable
        ((Complex.integrable_radialBoundaryValue_hInfty a).aestronglyMeasurable.norm.aemeasurable
          |>.max aemeasurable_const)).aestronglyMeasurable) ha_log_int.norm
      (fun n ↦ ha_bd_nz.mono fun t hne ↦ by
        have hpos := norm_pos_iff.mpr hne
        have hle1 := (Complex.norm_radialBoundaryValue_le_norm a t).trans ha_le1
        have hε_le1 : ε n ≤ 1 := by dsimp only [ε]; rw [div_le_one (by positivity)]; linarith
        rw [Real.norm_eq_abs, abs_of_nonpos (Real.log_nonpos (hpos.le.trans (le_max_left _ _))
          (max_le hle1 hε_le1)), Real.norm_eq_abs, abs_of_nonpos (Real.log_nonpos hpos.le hle1)]
        linarith [Real.log_le_log hpos (le_max_left _ (ε n))])
      (ha_bd_nz.mono fun t hne ↦ (Real.continuousAt_log (norm_pos_iff.mpr hne).ne').tendsto.comp <|
        by simpa only [max_eq_left (norm_nonneg (rbv a t))] using
          (tendsto_const_nhds (x := ‖rbv a t‖)).max tendsto_one_div_add_two)
  have hlim_q0 : Tendsto (fun n : ℕ ↦ ‖evalD (q n) 0‖) atTop (𝓝 1) := by
    have ha0_pos : 0 < ‖a.val z0‖ := norm_pos_iff.mpr (ha_nz z0)
    have hvn0 : Tendsto (fun n : ℕ ↦ ‖(v n).val z0‖) atTop (𝓝 ‖a.val z0‖) := by
      have hexp := Real.continuous_exp.continuousAt.tendsto.comp hlim_log
      rw [Real.exp_log ha0_pos] at hexp
      exact hexp.congr fun n ↦
        Real.exp_log (norm_pos_iff.mpr ((Complex.isOuterElement_iff.mp (hspec n).1).1 z0))
    have hq0_eq (n : ℕ) : ‖evalD (q n) 0‖ = ‖a.val z0‖ / ‖(v n).val z0‖ := by
      have hmul : evalD (q n) 0 * evalD (v n) 0 = evalD a 0 := by
        rw [← Complex.evalHInftyDisc_mul_of_mem _ _ z0.property]
        dsimp only [q]; rw [mul_assoc, (hspec n).2.2.1, mul_one]
      have hnm := congrArg Norm.norm hmul
      dsimp only [evalD] at hnm
      rw [norm_mul, Complex.evalHInftyDisc_def a, Complex.bcfZeroExtend_of_mem a.val z0.property,
        Complex.evalHInftyDisc_def (v n), Complex.bcfZeroExtend_of_mem (v n).val z0.property] at hnm
      exact eq_div_of_mul_eq
        (norm_ne_zero_iff.mpr ((Complex.isOuterElement_iff.mp (hspec n).1).1 z0)) hnm
    simp_rw [hq0_eq]
    exact (by simpa only [div_self ha0_pos.ne'] using
      (tendsto_const_nhds (x := ‖a.val z0‖)).div hvn0 ha0_pos.ne' :
      Tendsto ((fun _ : ℕ ↦ ‖a.val z0‖) / fun n ↦ ‖(v n).val z0‖) atTop (𝓝 1)).congr fun _ ↦ rfl
  have hH_norm_sq (n : ℕ) : ‖H n‖ ^ 2 ≤ M := by
    rw [show ‖H n‖ ^ 2 = ∫ t : UnitAddCircle, ‖((H n : HardySpace) : L2T) t‖ ^ 2 ∂μT by
      rw [← Submodule.norm_coe, ← Lp.integral_norm_sq_eq_norm_sq], ← haar_vol]
    refine integral_mono_ae
      (haar_vol.symm ▸ (Lp.memLp ((H n : HardySpace) : L2T)).norm.integrable_sq) hint ?_
    filter_upwards [haar_vol ▸ coe_symbolHardy_ae (b * w n), Complex.fatouRadialLimitProperty b,
      Complex.fatouRadialLimitProperty (w n), hvw_ae n, (hspec n).2.2.2, hae_py, ha_bd_nz]
      with t hHt ⟨Lb, hLb⟩ ⟨Lw, hLw⟩ h1t hvbd hpy ha_ne
    rw [hHt]; dsimp only [rbv]
    rw [(hLb.mul hLw).radialBoundaryValue_eq, ← hLb.radialBoundaryValue_eq,
      ← hLw.radialBoundaryValue_eq, norm_mul, mul_pow]
    have h1' := congrArg Norm.norm h1t; rw [norm_mul, norm_one] at h1'
    rw [eq_inv_of_mul_eq_one_right h1', inv_pow, ← div_eq_mul_inv,
      show 1 - ‖rbv b t‖ ^ 2 = ‖rbv a t‖ ^ 2 by linarith]
    exact (div_le_div_of_nonneg_right (by nlinarith [sq_nonneg ‖rbv a t‖]) (sq_nonneg _)).trans <|
      (one_div_le_one_div_of_le (sq_pos_of_pos (norm_pos_iff.mpr ha_ne))
        (by rw [hvbd]; exact pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) 2)).trans_eq
        (one_div _)
  have hH_disk (n : ℕ) (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
      (H n).diskFunction z = pythagoreanRatio b z * evalD (q n) z := by
    dsimp only [H, q, evalD]; rw [diskFunction_symbolHardy _ (mem_ball_zero_iff.mp hz),
      Complex.evalHInftyDisc_mul_of_mem _ _ hz, Complex.evalHInftyDisc_mul_of_mem _ _ hz,
      pythagoreanRatio_def]
    have hanz := hab.evalHInftyDisc_ne_zero z hz; dsimp only [a]; field_simp [hanz]
  have hcont_φ : Continuous fun t : UnitAddCircle ↦ ‖pythagoreanRatio b ((r : ℂ) * toC t)‖ ^ 2 :=
    ((((differentiableOn_pythagoreanRatio hb hnon).continuousOn.comp_continuous
      (continuous_const.mul (continuous_subtypeVal.comp AddCircle.continuous_toCircle))
      (mul_toC_mem_ball hr0 hr1))).norm).pow 2
  have hcont_H (n : ℕ) : Continuous fun t : UnitAddCircle ↦
      ‖(H n).diskFunction ((r : ℂ) * toC t)‖ ^ 2 :=
    ((((H n).analyticOnNhd_diskFunction.continuousOn.comp_continuous
      (continuous_const.mul (continuous_subtypeVal.comp AddCircle.continuous_toCircle))
      (mul_toC_mem_ball hr0 hr1))).norm).pow 2
  have hlint : ∫⁻ t : UnitAddCircle,
      ENNReal.ofReal (‖pythagoreanRatio b ((r : ℂ) * toC t)‖ ^ 2) ∂μT ≤ ENNReal.ofReal M := by
    have hpt (t : UnitAddCircle) : ENNReal.ofReal (‖pythagoreanRatio b ((r : ℂ) * toC t)‖ ^ 2) =
        liminf (fun n : ℕ ↦ ENNReal.ofReal (‖(H n).diskFunction ((r : ℂ) * toC t)‖ ^ 2)) atTop := by
      have h2 := (tendsto_norm_eval_of_norm_le_one_of_zero hq_norm hlim_q0
        (mul_toC_mem_ball hr0 hr1 t)).const_mul ‖pythagoreanRatio b ((r : ℂ) * toC t)‖
      rw [mul_one] at h2
      exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((h2.pow 2).congr fun n ↦ by
        rw [hH_disk n _ (mul_toC_mem_ball hr0 hr1 t), norm_mul])).liminf_eq.symm
    calc ∫⁻ t : UnitAddCircle, ENNReal.ofReal (‖pythagoreanRatio b ((r : ℂ) * toC t)‖ ^ 2) ∂μT
        = ∫⁻ t : UnitAddCircle, liminf (fun n : ℕ ↦
            ENNReal.ofReal (‖(H n).diskFunction ((r : ℂ) * toC t)‖ ^ 2)) atTop ∂μT := by
            simp_rw [hpt]
      _ ≤ liminf (fun n : ℕ ↦ ∫⁻ t : UnitAddCircle,
            ENNReal.ofReal (‖(H n).diskFunction ((r : ℂ) * toC t)‖ ^ 2) ∂μT) atTop :=
          lintegral_liminf_le' fun n ↦
            ENNReal.measurable_ofReal.comp_aemeasurable (hcont_H n).aemeasurable
      _ ≤ ENNReal.ofReal M := liminf_le_of_le (by isBoundedDefault) fun _ hb' ↦ by
          obtain ⟨n, hn⟩ := hb'.exists; refine hn.trans ?_
          rw [← ofReal_integral_eq_lintegral_ofReal
            ((hcont_H n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            (Eventually.of_forall fun _ ↦ sq_nonneg _)]
          exact ENNReal.ofReal_le_ofReal
            ((integral_norm_sq_diskFunction_radial_le (H n) hr0 hr1).trans (hH_norm_sq n))
  rw [← ofReal_integral_eq_lintegral_ofReal
    (hcont_φ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (Eventually.of_forall fun _ ↦ sq_nonneg _)] at hlint
  exact (ENNReal.ofReal_le_ofReal_iff ((sq_nonneg ‖H 0‖).trans (hH_norm_sq 0))).mp hlint

/-- **Sarason's inverse-defect integrability criterion.** For a non-extreme Schur symbol
`b ∈ closedBall 0 1`, the Pythagorean ratio $\phi = b / a$ belongs to `TauCeti.HardySpace` if and
only if $(1 - |b^*|^2)^{-1} \in L^1(\mathbb{T})$. -/
theorem exists_hardySpace_pythagoreanRatio_iff_integrable_inv
    {b : HInftyBanachAlg (ball (0 : ℂ) 1)} (hb : b ∈ closedBall 0 1)
    (hnon : b ∉ extremePoints ℝ (closedBall 0 1)) :
    (∃ φ : HardySpace, ∀ z ∈ ball (0 : ℂ) 1, φ.diskFunction z = pythagoreanRatio b z) ↔
      Integrable (fun t : UnitAddCircle ↦
        (1 - ‖Complex.radialBoundaryValue b t‖ ^ 2)⁻¹) volume := by
  obtain ⟨_, _, ha_out, _, _, hae_py⟩ :=
    Complex.isPythagoreanPair_iff.mp (Complex.isPythagoreanPair_pythagoreanMate hb hnon)
  have ha_bd_nz := (Complex.isOuterElement_iff.mp ha_out).2.2.1
  constructor
  · rintro ⟨φ, hφ⟩
    have hae_mul : ∀ᵐ t : UnitAddCircle ∂volume,
        rbv (Complex.pythagoreanMate b) t * (φ : L2T) t = rbv b t := by
      have h1 := coe_analyticToeplitz_apply_ae (Complex.pythagoreanMate b) φ
      rw [analyticToeplitz_pythagoreanMate_eq_symbolHardy hb hnon hφ] at h1; rw [haar_vol]
      filter_upwards [h1, coe_symbolHardy_ae b] with t ht1 ht2; exact ht1.symm.trans ht2
    refine ((haar_vol.symm ▸ (integrable_const (1 : ℝ)).add
      (Lp.memLp (φ : L2T)).norm.integrable_sq) :
      Integrable (fun t : UnitAddCircle ↦ 1 + ‖(φ : L2T) t‖ ^ 2) volume).congr ?_
    filter_upwards [hae_mul, hae_py, ha_bd_nz] with t hmt hpy _
    have h1sub : 1 - ‖rbv b t‖ ^ 2 = ‖rbv (Complex.pythagoreanMate b) t‖ ^ 2 := by linarith
    have hprod : ‖rbv (Complex.pythagoreanMate b) t‖ ^ 2 * (1 + ‖(φ : L2T) t‖ ^ 2) = 1 := by
      have hsq : ‖rbv (Complex.pythagoreanMate b) t‖ ^ 2 * ‖(φ : L2T) t‖ ^ 2 = ‖rbv b t‖ ^ 2 := by
        rw [← mul_pow, ← norm_mul, hmt]
      linarith
    rw [h1sub]; exact eq_inv_of_mul_eq_one_right hprod
  · intro hint
    rw [← summable_pythagoreanRatioCoeff_iff_exists_hardySpace hb hnon]
    let M : ℝ := ∫ t : UnitAddCircle, (1 - ‖rbv b t‖ ^ 2)⁻¹
    refine summable_of_sum_range_le (fun _ ↦ sq_nonneg _) (c := M) fun N ↦ ?_
    have hlim : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range N, ‖pythagoreanRatioCoeff b k‖ ^ 2 *
        (radialSeq n) ^ (2 * k))
        atTop (𝓝 (∑ k ∈ Finset.range N, ‖pythagoreanRatioCoeff b k‖ ^ 2)) := by
      induction N with
      | zero => simp
      | succ m ih =>
        simp_rw [Finset.sum_range_succ]
        exact ih.add (by simpa only [one_pow, mul_one] using
          (tendsto_radialSeq.pow (2 * m)).const_mul (‖pythagoreanRatioCoeff b m‖ ^ 2))
    refine le_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
    let r : ℝ := radialSeq n; have hr0 := radialSeq_pos n; have hr1 := radialSeq_lt_one n
    let R : ℝ := (1 + r) / 2
    have hR0 : 0 < R := by dsimp only [R]; linarith
    have hR1 : R < 1 := by dsimp only [R]; linarith
    have hrR : r < R := by dsimp only [R]; linarith
    obtain ⟨C, _, hCbd⟩ := exists_bound_pythagoreanRatioCoeff_mul_pow hb hnon hR0 hR1
    let c : ℕ → ℂ := fun k ↦ pythagoreanRatioCoeff b k * (r : ℂ) ^ k
    have hc_sum : Summable fun k : ℕ ↦ ‖c k‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
        dsimp only [c]; rw [norm_mul, norm_pow, Complex.norm_of_nonneg hr0.le, div_pow,
          show ‖pythagoreanRatioCoeff b k‖ * r ^ k =
            (‖pythagoreanRatioCoeff b k‖ * R ^ k) * (r ^ k / R ^ k) by
            field_simp [(pow_pos hR0 k).ne']]
        exact mul_le_mul_of_nonneg_right (hCbd k)
          (div_nonneg (pow_nonneg hr0.le k) (pow_nonneg hR0.le k)))
        ((summable_geometric_of_lt_one (div_nonneg hr0.le hR0.le)
          ((div_lt_one hR0).mpr hrR)).mul_left C)
    have hEq (t : UnitAddCircle) :
        pythagoreanRatio b ((r : ℂ) * toC t) = ∑' k : ℕ, c k * (toC t) ^ k := by
      rw [← Complex.taylorSeries_eq_on_ball' (mul_toC_mem_ball hr0 hr1 t)
        (differentiableOn_pythagoreanRatio hb hnon)]
      congr 1; funext k
      simp only [c, pythagoreanRatioCoeff_def, sub_zero, div_eq_inv_mul, mul_pow]; ring
    have hc_sq (k : ℕ) : ‖c k‖ ^ 2 = ‖pythagoreanRatioCoeff b k‖ ^ 2 * r ^ (2 * k) := by
      dsimp only [c]
      rw [norm_mul, norm_pow, Complex.norm_of_nonneg hr0.le, mul_pow, ← pow_mul, mul_comm k 2]
    have hsum_sq : Summable fun k : ℕ ↦ ‖pythagoreanRatioCoeff b k‖ ^ 2 * r ^ (2 * k) :=
      (Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ by
        rw [sq]; exact mul_le_mul_of_nonneg_right (hc_sum.le_tsum k fun _ _ ↦ norm_nonneg _)
          (norm_nonneg _)) (hc_sum.mul_left (∑' j : ℕ, ‖c j‖))).congr hc_sq
    calc ∑ k ∈ Finset.range N, ‖pythagoreanRatioCoeff b k‖ ^ 2 * r ^ (2 * k)
        ≤ ∑' k : ℕ, ‖pythagoreanRatioCoeff b k‖ ^ 2 * r ^ (2 * k) :=
          hsum_sq.sum_le_tsum (Finset.range N) fun _ _ ↦ by positivity
      _ = ∫ t : UnitAddCircle, ‖pythagoreanRatio b ((r : ℂ) * toC t)‖ ^ 2 ∂μT := by
          simp_rw [hEq, ← hc_sq]; exact (integral_norm_sq_tsum_pow_eq_tsum hc_sum).symm
      _ ≤ M := integral_norm_sq_pythagoreanRatio_radial_le hb hnon hint hr0 hr1

/-! ### 4. Taylor coefficient membership, norm, and inner-product formulas -/

/-- For any `φ f : HardySpace` and `k : ℕ`, the shifted Fourier-coefficient correlation series
$\sum_{j=0}^\infty \overline{\hat{\phi}(j)}\,\hat{f}(j + k)$ is summable. -/
theorem summable_conj_pythagoreanRatio_mul (φ f : HardySpace) (k : ℕ) :
    Summable (fun j : ℕ ↦ starRingEnd ℂ (hardyBasis.repr φ j) * hardyBasis.repr f (j + k)) :=
  (hasSum_conj_hardyBasis_repr_mul φ f k).summable

/-- Value of the shifted Fourier-coefficient correlation series:
$\sum_{j=0}^\infty \overline{\hat{\phi}(j)}\,\hat{f}(j + k) = \langle S^k \phi, f \rangle_{H^2}$.
-/
theorem tsum_conj_pythagoreanRatio_mul (φ f : HardySpace) (k : ℕ) :
    ∑' j : ℕ, starRingEnd ℂ (hardyBasis.repr φ j) * hardyBasis.repr f (j + k) =
      ⟪(hardyShift ^ k) φ, f⟫_ℂ :=
  (hasSum_conj_hardyBasis_repr_mul φ f k).tsum_eq

private lemma hardyBasis_repr_snd_sarasonPairEquiv_symm {b : HInf} (hb : b ∈ closedBall 0 1)
    (hnon : b ∉ extremePoints ℝ (closedBall 0 1)) {φ : HardySpace}
    (hφ : ∀ z ∈ ball (0 : ℂ) 1, φ.diskFunction z = pythagoreanRatio b z)
    (u : DeBrangesRovnyakSpace b) (k : ℕ) :
    hardyBasis.repr
      (((sarasonPairEquiv (Complex.isPythagoreanPair_pythagoreanMate hb hnon)).symm u).val.snd) k =
      - ⟪(hardyShift ^ k) φ, toHardy b u⟫_ℂ := by
  let hab := Complex.isPythagoreanPair_pythagoreanMate hb hnon
  let L₁ : DeBrangesRovnyakSpace b →L[ℂ] ℂ :=
    innerSL ℂ (hardyBasis k) ∘L SarasonPairSpace.sndCLM (Complex.pythagoreanMate b) b ∘L
      ((sarasonPairEquiv hab).symm : DeBrangesRovnyakSpace b →L[ℂ]
        SarasonPairSpace (Complex.pythagoreanMate b) b)
  let L₂ : DeBrangesRovnyakSpace b →L[ℂ] ℂ := -(innerSL ℂ ((hardyShift ^ k) φ) ∘L toHardy b)
  have hL1 (x : DeBrangesRovnyakSpace b) :
      L₁ x = hardyBasis.repr (((sarasonPairEquiv hab).symm x).val.snd) k := by
    simp only [L₁, comp_apply, innerSL_apply_apply, SarasonPairSpace.sndCLM_apply,
      HilbertBasis.repr_apply_apply]; rfl
  have hφ_coeff (j : ℕ) : hardyBasis.repr φ j = pythagoreanRatioCoeff b j := by
    rw [hardyBasis_repr_eq_iteratedDeriv, (Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨ball (0 : ℂ) 1, isOpen_ball.mem_nhds (mem_ball_self zero_lt_one), hφ⟩).iteratedDeriv_eq,
      pythagoreanRatioCoeff_def]
  have hmon (n : ℕ) : L₁ (monomial b hb hnon n) = L₂ (monomial b hb hnon n) := by
    rw [hL1, show L₂ (monomial b hb hnon n) = - ⟪(hardyShift ^ k) φ,
        toHardy b (monomial b hb hnon n)⟫_ℂ from rfl,
      snd_sarasonPairEquiv_symm_monomial hab hb hnon n, toHardy_monomial,
      ← tsum_conj_pythagoreanRatio_mul, map_neg, FunLike.coe_neg, Pi.neg_apply,
      hardyBasis_repr_sum_range_smul]
    congr 1; by_cases hkn : k ≤ n
    · rw [ite_eq_left hkn, tsum_eq_single (n - k) fun j hj ↦ by
          rw [HilbertBasis.repr_self, lp.single_apply,
            Pi.single_eq_of_ne (by omega : j + k ≠ n), mul_zero],
        hφ_coeff (n - k), HilbertBasis.repr_self, lp.single_apply,
        show n - k + k = n by omega, Pi.single_eq_same, mul_one]
    · rw [ite_eq_right hkn]
      have h0 (j : ℕ) : starRingEnd ℂ (hardyBasis.repr φ j) *
          hardyBasis.repr (hardyBasis n) (j + k) = 0 := by
        rw [HilbertBasis.repr_self, lp.single_apply,
          Pi.single_eq_of_ne (by omega : j + k ≠ n), mul_zero]
      simp_rw [h0]; exact tsum_zero.symm
  have hsub : (polynomialSubmodule b hb hnon : Set (DeBrangesRovnyakSpace b)) ⊆
      {x | L₁ x = L₂ x} := fun x hx ↦ by
    have hker : polynomialSubmodule b hb hnon ≤ LinearMap.ker (L₁ - L₂).toLinearMap := by
      rw [polynomialSubmodule_def, Submodule.span_le]; rintro _ ⟨n, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      change L₁ (monomial b hb hnon n) - L₂ (monomial b hb hnon n) = 0; rw [hmon n, sub_self]
    exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hker hx))
  have hu : L₁ u = L₂ u := closure_minimal hsub (isClosed_eq L₁.continuous L₂.continuous)
    (dense_polynomialSubmodule b hb hnon u)
  rwa [hL1] at hu
private lemma tendsto_inner_symbolHardy_dilate (a : HInf) (gPlus : HardySpace) :
    Tendsto (fun n : ℕ ↦ ⟪symbolHardy (dilateHInfty a n), gPlus⟫_ℂ)
      atTop (𝓝 ⟪symbolHardy a, gPlus⟫_ℂ) := by
  have hcoeff (n k : ℕ) : hardyBasis.repr (symbolHardy (dilateHInfty a n)) k =
      hardyBasis.repr (symbolHardy a) k * ((radialSeq n : ℂ) ^ k) := by
    have hsum : Summable fun j : ℕ ↦
        (hardyBasis.repr (symbolHardy a) j * ((radialSeq n : ℂ) ^ j)) • hardyBasis j := by
      simpa only [hardyShift_pow_hardyBasis, add_zero] using
        summable_dilate_hardyShift_pow a (hardyBasis 0) n
    rw [symbolHardy_def, analyticToeplitz_dilateHInfty_eq_tsum a (hardyBasis 0) n]
    simp only [hardyShift_pow_hardyBasis, add_zero]; exact hardyBasis_repr_tsum_smul hsum k
  have hinner_eq (x : HardySpace) :
      ⟪x, gPlus⟫_ℂ = ∑' k : ℕ, starRingEnd ℂ (hardyBasis.repr x k) * hardyBasis.repr gPlus k := by
    simpa only [pow_zero, one_apply_eq_self, add_zero] using
      (tsum_conj_pythagoreanRatio_mul x gPlus 0).symm
  simp_rw [hinner_eq, hcoeff]
  have hdom : Summable fun k : ℕ ↦
      ‖hardyBasis.repr (symbolHardy a) k‖ * ‖hardyBasis.repr gPlus k‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun k ↦ by nlinarith [sq_nonneg (‖hardyBasis.repr (symbolHardy a) k‖ -
        ‖hardyBasis.repr gPlus k‖)])
      ((summable_norm_sq_hardyBasis_repr (symbolHardy a)).add
        (summable_norm_sq_hardyBasis_repr gPlus))
  refine tendsto_tsum_of_dominated_convergence hdom (fun k ↦ ?_)
    (Eventually.of_forall fun n k ↦ ?_)
  · have hof : Tendsto (fun n : ℕ ↦ (radialSeq n : ℂ)) atTop (𝓝 (1 : ℂ)) := by
      have hc : Tendsto (fun n : ℕ ↦ (radialSeq n : ℂ)) atTop (𝓝 ((1 : ℝ) : ℂ)) :=
        (Complex.continuous_ofReal.tendsto (1 : ℝ)).comp tendsto_radialSeq
      simpa only [Complex.ofReal_one] using hc
    have h0 : Tendsto (fun n : ℕ ↦ (radialSeq n : ℂ) ^ k) atTop (𝓝 (1 : ℂ)) := by
      simpa only [one_pow] using hof.pow k
    have h1 : Tendsto (fun n : ℕ ↦ starRingEnd ℂ ((radialSeq n : ℂ) ^ k)) atTop (𝓝 (1 : ℂ)) := by
      have hc : Tendsto (fun n : ℕ ↦ starRingEnd ℂ ((radialSeq n : ℂ) ^ k)) atTop
          (𝓝 (starRingEnd ℂ (1 : ℂ))) := (Complex.continuous_conj.tendsto (1 : ℂ)).comp h0
      simpa only [map_one] using hc
    simpa only [map_mul, mul_one] using
      (h1.const_mul (starRingEnd ℂ (hardyBasis.repr (symbolHardy a) k))).mul_const
        (hardyBasis.repr gPlus k)
  · rw [map_mul, norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj, norm_pow,
      Complex.norm_of_nonneg (radialSeq_pos n).le]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (radialSeq_pos n).le (radialSeq_lt_one n).le)) (norm_nonneg _)
private lemma tendsto_inner_analyticToeplitz_dilate {a b : HInf} (ha_le1 : ‖a‖ ≤ 1)
    {φ g : HardySpace} (hmul : analyticToeplitz a φ = symbolHardy b) :
    Tendsto (fun n : ℕ ↦ ⟪analyticToeplitz (dilateHInfty a n) φ, g⟫_ℂ)
      atTop (𝓝 ⟪symbolHardy b, g⟫_ℂ) := by
  have hae_mul : ∀ᵐ t ∂μT, rbv a t * (φ : L2T) t = rbv b t := by
    have h1 := coe_analyticToeplitz_apply_ae a φ; rw [hmul] at h1
    filter_upwards [h1, coe_symbolHardy_ae b] with t ht1 ht2; exact ht1.symm.trans ht2
  have hinner_n (n : ℕ) : ⟪analyticToeplitz (dilateHInfty a n) φ, g⟫_ℂ = ∫ t : UnitAddCircle,
      starRingEnd ℂ (evalD a ((radialSeq n : ℂ) * toC t) * (φ : L2T) t) * (g : L2T) t ∂μT := by
    rw [Submodule.coe_inner, L2.inner_def]
    refine integral_congr_ae <| (coe_analyticToeplitz_apply_ae (dilateHInfty a n) φ).mono
      fun t ht ↦ ?_
    change ⟪((analyticToeplitz (dilateHInfty a n) φ : HardySpace) : L2T) t, (g : L2T) t⟫_ℂ = _
    rw [ht]; dsimp only; rw [radialBoundaryValue_dilateHInfty a n t, RCLike.inner_apply, mul_comm]
  have hinner_b : ⟪symbolHardy b, g⟫_ℂ = ∫ t : UnitAddCircle,
      starRingEnd ℂ (rbv a t * (φ : L2T) t) * (g : L2T) t ∂μT := by
    rw [Submodule.coe_inner, L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [coe_symbolHardy_ae b, hae_mul] with t hbt hmt
    rw [hbt, ← hmt, RCLike.inner_apply, mul_comm]
  have hmeas (n : ℕ) : AEStronglyMeasurable (fun t : UnitAddCircle ↦
      starRingEnd ℂ (evalD a ((radialSeq n : ℂ) * toC t) * (φ : L2T) t) * (g : L2T) t) μT :=
    (Complex.continuous_conj.comp_aestronglyMeasurable
      ((((Complex.differentiableOn_evalHInftyDisc a).continuousOn.comp_continuous
        (continuous_const.mul (continuous_subtypeVal.comp AddCircle.continuous_toCircle))
        (mul_toC_mem_ball (radialSeq_pos n) (radialSeq_lt_one n))).aestronglyMeasurable).mul
        (Lp.aestronglyMeasurable (φ : L2T)))).mul (Lp.aestronglyMeasurable (g : L2T))
  have hdom (n : ℕ) : ∀ᵐ t ∂μT,
      ‖starRingEnd ℂ (evalD a ((radialSeq n : ℂ) * toC t) * (φ : L2T) t) * (g : L2T) t‖ ≤
        ‖(φ : L2T) t‖ ^ 2 + ‖(g : L2T) t‖ ^ 2 :=
    Eventually.of_forall fun t ↦ by
      rw [norm_mul, RCLike.norm_conj, norm_mul]
      have h0 := mul_le_mul_of_nonneg_right
        ((Complex.norm_evalHInftyDisc_le a ((radialSeq n : ℂ) * toC t)).trans ha_le1)
        (norm_nonneg ((φ : L2T) t))
      rw [one_mul] at h0
      exact (mul_le_mul_of_nonneg_right h0 (norm_nonneg ((g : L2T) t))).trans
        (by nlinarith [sq_nonneg (‖(φ : L2T) t‖ - ‖(g : L2T) t‖)])
  have hpt : ∀ᵐ t ∂μT, Tendsto (fun n : ℕ ↦
      starRingEnd ℂ (evalD a ((radialSeq n : ℂ) * toC t) * (φ : L2T) t) * (g : L2T) t)
      atTop (𝓝 (starRingEnd ℂ (rbv a t * (φ : L2T) t) * (g : L2T) t)) :=
    (haar_vol ▸ Complex.fatouRadialLimitProperty a).mono fun t ⟨La, hLa⟩ ↦ by
      have ha_lim : Tendsto (fun n : ℕ ↦ evalD a ((radialSeq n : ℂ) * toC t)) atTop (𝓝 (rbv a t)) :=
        by dsimp only [rbv]; rw [hLa.radialBoundaryValue_eq]
           exact ((Complex.hasRadialBoundaryLimitAt_iff.mp hLa).comp
             tendsto_radialSeq_nhdsLT).congr fun n ↦ (Complex.evalHInftyDisc_def a _).symm
      have h1 : Tendsto (fun n : ℕ ↦ evalD a ((radialSeq n : ℂ) * toC t) * (φ : L2T) t)
          atTop (𝓝 (rbv a t * (φ : L2T) t)) := ha_lim.mul tendsto_const_nhds
      have h2 : Tendsto (fun n : ℕ ↦
          starRingEnd ℂ (evalD a ((radialSeq n : ℂ) * toC t) * (φ : L2T) t))
          atTop (𝓝 (starRingEnd ℂ (rbv a t * (φ : L2T) t))) :=
        (Complex.continuous_conj.tendsto _).comp h1
      exact h2.mul tendsto_const_nhds
  simp_rw [hinner_n]; rw [hinner_b]
  exact tendsto_integral_of_dominated_convergence _ hmeas
    ((Lp.memLp (φ : L2T)).norm.integrable_sq.add (Lp.memLp (g : L2T)).norm.integrable_sq) hdom hpt
private lemma inner_symbolHardy_add_eq_zero_of_repr {b : HInf} (hb : b ∈ closedBall 0 1)
    (hnon : b ∉ extremePoints ℝ (closedBall 0 1)) {φ : HardySpace}
    (hφ : ∀ z ∈ ball (0 : ℂ) 1, φ.diskFunction z = pythagoreanRatio b z)
    {g gPlus : HardySpace} (hg : ∀ k : ℕ, hardyBasis.repr gPlus k = - ⟪(hardyShift ^ k) φ, g⟫_ℂ) :
    ⟪symbolHardy b, g⟫_ℂ + ⟪symbolHardy (Complex.pythagoreanMate b), gPlus⟫_ℂ = 0 := by
  have ha_le1 : ‖Complex.pythagoreanMate b‖ ≤ 1 :=
    (Complex.isPythagoreanPair_iff.mp (Complex.isPythagoreanPair_pythagoreanMate hb hnon)).1
  let a := Complex.pythagoreanMate b
  have hstep (n : ℕ) :
      ⟪symbolHardy (dilateHInfty a n), gPlus⟫_ℂ = - ⟪analyticToeplitz (dilateHInfty a n) φ, g⟫_ℂ :=
    by
      have hsum_a : Summable fun k : ℕ ↦
          (hardyBasis.repr (symbolHardy a) k * ((radialSeq n : ℂ) ^ k)) • hardyBasis k := by
        simpa only [hardyShift_pow_hardyBasis, add_zero] using
          summable_dilate_hardyShift_pow a (hardyBasis 0) n
      rw [symbolHardy_def, analyticToeplitz_dilateHInfty_eq_tsum a (hardyBasis 0) n,
        analyticToeplitz_dilateHInfty_eq_tsum a φ n]
      simp only [hardyShift_pow_hardyBasis, add_zero]
      rw [inner_tsum_smul_left hsum_a gPlus,
        inner_tsum_smul_left (summable_dilate_hardyShift_pow a φ n) g, ← tsum_neg]
      congr 1; funext k; rw [← HilbertBasis.repr_apply_apply, hg k, mul_neg]
  have hEq := tendsto_nhds_unique (tendsto_inner_symbolHardy_dilate a gPlus)
    ((tendsto_inner_analyticToeplitz_dilate ha_le1
      (analyticToeplitz_pythagoreanMate_eq_symbolHardy hb hnon hφ)).neg.congr fun n ↦
        (hstep n).symm)
  linear_combination hEq

/-- **Sarason Taylor coefficient membership criterion in $\mathcal{H}(b)$.**
When `b ∈ closedBall 0 1` is non-extreme and $\phi = b / a \in H^2(\mathbb{T})$, an element
$f \in H^2(\mathbb{T})$ lies in $\mathcal{H}(b)$ if and only if
$\sum_{k=0}^\infty \left|\sum_{j=0}^\infty \overline{\hat{\phi}(j)}\,\hat{f}(j + k)\right|^2 <
\infty$. -/
theorem mem_range_toHardy_iff_coeffFormula {b : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hb : b ∈ closedBall 0 1) (hnon : b ∉ extremePoints ℝ (closedBall 0 1)) {φ : HardySpace}
    (hφ : ∀ z ∈ ball (0 : ℂ) 1, φ.diskFunction z = pythagoreanRatio b z) (f : HardySpace) :
    f ∈ LinearMap.range ((toHardy b : DeBrangesRovnyakSpace b →L[ℂ] HardySpace) :
        DeBrangesRovnyakSpace b →ₗ[ℂ] HardySpace) ↔
      Summable (fun k : ℕ ↦
        ‖∑' j : ℕ, starRingEnd ℂ (hardyBasis.repr φ j) * hardyBasis.repr f (j + k)‖ ^ 2) := by
  let hab := Complex.isPythagoreanPair_pythagoreanMate hb hnon
  constructor
  · rintro ⟨u, rfl⟩
    refine (summable_norm_sq_hardyBasis_repr (((sarasonPairEquiv hab).symm u).val.snd)).congr
      fun k ↦ ?_
    rw [hardyBasis_repr_snd_sarasonPairEquiv_symm hb hnon hφ u k, norm_neg,
      tsum_conj_pythagoreanRatio_mul]; rfl
  · intro hsum
    let cSeq : lp (fun _ : ℕ ↦ ℂ) 2 := ⟨fun k ↦ - ⟪(hardyShift ^ k) φ, f⟫_ℂ, memℓp_gen (by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two, norm_neg,
        tsum_conj_pythagoreanRatio_mul] using hsum)⟩
    let fPlus : HardySpace := hardyBasis.repr.symm cSeq
    have hpair : WithLp.toLp 2 (f, fPlus) ∈ sarasonPairSubmodule (Complex.pythagoreanMate b) b := by
      rw [mem_sarasonPairSubmodule_iff]; apply hardyBasis.repr.injective; ext m
      simp only [map_add, FunLike.coe_add, Pi.add_apply, map_zero, FunLike.coe_zero, Pi.zero_apply]
      change hardyBasis.repr (((analyticToeplitz b)†) f) m +
        hardyBasis.repr (((analyticToeplitz (Complex.pythagoreanMate b))†) fPlus) m = 0
      rw [hardyBasis_repr_adjoint_analyticToeplitz, hardyBasis_repr_adjoint_analyticToeplitz,
        ← ContinuousLinearMap.adjoint_inner_right (hardyShift ^ m),
        ← ContinuousLinearMap.adjoint_inner_right (hardyShift ^ m), adjoint_hardyShift_pow]
      refine inner_symbolHardy_add_eq_zero_of_repr hb hnon hφ fun k ↦ ?_
      rw [hardyBasis_repr_hardyBackwardShift_pow,
        show hardyBasis.repr fPlus (k + m) = - ⟪(hardyShift ^ (k + m)) φ, f⟫_ℂ by
          rw [show hardyBasis.repr fPlus = cSeq from hardyBasis.repr.apply_symm_apply cSeq]; rfl]
      congr 1; rw [show k + m = m + k by omega, pow_add, mul_apply_eq_comp,
        ← ContinuousLinearMap.adjoint_inner_right (hardyShift ^ m), adjoint_hardyShift_pow]
    refine ⟨sarasonPairEquiv hab ⟨WithLp.toLp 2 (f, fPlus), hpair⟩, ?_⟩
    change toHardy b (sarasonPairEquiv hab ⟨WithLp.toLp 2 (f, fPlus), hpair⟩) = f
    rw [toHardy_sarasonPairEquiv, SarasonPairSpace.fstCLM_apply]; rfl

/-- **Sarason Taylor coefficient norm-squared formula in $\mathcal{H}(b)$.**
When `b ∈ closedBall 0 1` is non-extreme and $\phi = b / a \in H^2(\mathbb{T})$,
$\|f\|_{\mathcal{H}(b)}^2 = \|f\|_{H^2}^2 +
\sum_{k=0}^\infty \left|\sum_{j=0}^\infty \overline{\hat{\phi}(j)}\,\hat{f}(j + k)\right|^2$. -/
theorem norm_sq_eq_coeffFormula {b : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hb : b ∈ closedBall 0 1) (hnon : b ∉ extremePoints ℝ (closedBall 0 1)) {φ : HardySpace}
    (hφ : ∀ z ∈ ball (0 : ℂ) 1, φ.diskFunction z = pythagoreanRatio b z)
    (f : DeBrangesRovnyakSpace b) :
    ‖f‖ ^ 2 = (∑' k : ℕ, ‖hardyBasis.repr (toHardy b f) k‖ ^ 2) +
      ∑' k : ℕ, ‖∑' j : ℕ, starRingEnd ℂ (hardyBasis.repr φ j) *
        hardyBasis.repr (toHardy b f) (j + k)‖ ^ 2 := by
  let hab := Complex.isPythagoreanPair_pythagoreanMate hb hnon
  let p := (sarasonPairEquiv hab).symm f
  have h1 : ‖f‖ ^ 2 = ‖p.val.fst‖ ^ 2 + ‖p.val.snd‖ ^ 2 := by
    rw [← LinearIsometryEquiv.norm_map (sarasonPairEquiv hab).symm, SarasonPairSpace.norm_sq_eq p]
  have hfst : p.val.fst = toHardy b f := by
    rw [← SarasonPairSpace.fstCLM_apply, fstCLM_sarasonPairEquiv_symm]
  rw [h1, hfst, norm_sq_eq_tsum_hardyBasis_repr (toHardy b f),
    norm_sq_eq_tsum_hardyBasis_repr p.val.snd]
  congr 1; congr 1; funext k
  rw [hardyBasis_repr_snd_sarasonPairEquiv_symm hb hnon hφ f k, norm_neg,
    tsum_conj_pythagoreanRatio_mul]

/-- **Polarized Taylor coefficient inner-product formula in $\mathcal{H}(b)$.**
When `b ∈ closedBall 0 1` is non-extreme and $\phi = b / a \in H^2(\mathbb{T})$, the inner product
$\langle f, g \rangle_{\mathcal{H}(b)}$ is given explicitly in terms of the Taylor coefficients of
$f$, $g$, and $\phi$. -/
theorem inner_eq_coeffFormula {b : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hb : b ∈ closedBall 0 1) (hnon : b ∉ extremePoints ℝ (closedBall 0 1)) {φ : HardySpace}
    (hφ : ∀ z ∈ ball (0 : ℂ) 1, φ.diskFunction z = pythagoreanRatio b z)
    (f g : DeBrangesRovnyakSpace b) :
    ⟪f, g⟫_ℂ =
      (∑' k : ℕ, starRingEnd ℂ (hardyBasis.repr (toHardy b f) k) *
        hardyBasis.repr (toHardy b g) k) +
      ∑' k : ℕ,
        starRingEnd ℂ (∑' i : ℕ, starRingEnd ℂ (hardyBasis.repr φ i) *
          hardyBasis.repr (toHardy b f) (i + k)) *
        (∑' j : ℕ, starRingEnd ℂ (hardyBasis.repr φ j) *
          hardyBasis.repr (toHardy b g) (j + k)) := by
  let hab := Complex.isPythagoreanPair_pythagoreanMate hb hnon
  let p := (sarasonPairEquiv hab).symm f; let q := (sarasonPairEquiv hab).symm g
  have h1 : ⟪f, g⟫_ℂ = ⟪p.val.fst, q.val.fst⟫_ℂ + ⟪p.val.snd, q.val.snd⟫_ℂ := by
    rw [← SarasonPairSpace.inner_eq p q, inner_eq_sum_norm_sq_div_four,
      inner_eq_sum_norm_sq_div_four]
    simp only [p, q, ← map_add, ← map_sub, ← map_smul, LinearIsometryEquiv.norm_map]
  have hinner_eq (x y : HardySpace) :
      ⟪x, y⟫_ℂ = ∑' k : ℕ, starRingEnd ℂ (hardyBasis.repr x k) * hardyBasis.repr y k := by
    simpa only [pow_zero, one_apply_eq_self, add_zero] using
      (tsum_conj_pythagoreanRatio_mul x y 0).symm
  have hpf : p.val.fst = toHardy b f := by
    rw [← SarasonPairSpace.fstCLM_apply, fstCLM_sarasonPairEquiv_symm]
  have hqg : q.val.fst = toHardy b g := by
    rw [← SarasonPairSpace.fstCLM_apply, fstCLM_sarasonPairEquiv_symm]
  rw [h1, hpf, hqg, hinner_eq (toHardy b f) (toHardy b g), hinner_eq p.val.snd q.val.snd]
  congr 1; congr 1; funext k
  rw [hardyBasis_repr_snd_sarasonPairEquiv_symm hb hnon hφ f k,
    hardyBasis_repr_snd_sarasonPairEquiv_symm hb hnon hφ g k,
    tsum_conj_pythagoreanRatio_mul, tsum_conj_pythagoreanRatio_mul, map_neg, neg_mul_neg]

end DeBrangesRovnyakSpace

/-! ### 5. Converse construction of a non-extreme symbol from a prescribed ratio $\phi \in H^2$ -/

/-- **Converse Pythagorean ratio realization.** Every $\phi \in H^2(\mathbb{T})$ arises as the
Pythagorean ratio $\phi = b / a$ on $B(0, 1)$ for some non-extreme Schur symbol
$b \in \overline{B}_{H^\infty}(0, 1)$ with outer Pythagorean mate $a = \mathrm{pythagoreanMate}(b)$.
-/
theorem exists_nonExtreme_pythagoreanRatio_eq (φ : HardySpace) :
    ∃ b : HInftyBanachAlg (ball (0 : ℂ) 1),
      b ∈ closedBall 0 1 ∧ b ∉ extremePoints ℝ (closedBall 0 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1, DeBrangesRovnyakSpace.pythagoreanRatio b z = φ.diskFunction z := by
  let u : UnitAddCircle → ℝ := fun t ↦ -(1 / 2 : ℝ) * Real.log (1 + ‖(φ : L2T) t‖ ^ 2)
  have hu_le0 (t : UnitAddCircle) : u t ≤ 0 := by
    dsimp only [u]
    nlinarith [Real.log_nonneg (by linarith [sq_nonneg ‖(φ : L2T) t‖] : 1 ≤ 1 + ‖(φ : L2T) t‖ ^ 2)]
  have hu_int : Integrable u volume := by
    rw [haar_vol]
    refine ((Lp.memLp (φ : L2T)).norm.integrable_sq.const_mul (1 / 2 : ℝ)).mono'
      (aemeasurable_const.mul (Real.measurable_log.comp_aemeasurable
        (aemeasurable_const.add ((Lp.aestronglyMeasurable (φ : L2T)).norm.aemeasurable.pow_const
          2))) |>.aestronglyMeasurable) (Eventually.of_forall fun t ↦ by
        have hle := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + ‖(φ : L2T) t‖ ^ 2)
        rw [Real.norm_eq_abs, abs_of_nonpos (hu_le0 t)]; dsimp only [u]; linarith)
  obtain ⟨v, hv_norm, hv_bd, hv_out⟩ := Complex.exists_outer_norm_le_and_ae_radialBoundaryValue_eq
    hu_int (M := 0) (Eventually.of_forall hu_le0)
  rw [Real.exp_zero] at hv_norm
  let z0 : ball (0 : ℂ) 1 := ⟨0, mem_ball_self zero_lt_one⟩; let v0 : ℂ := v.val z0
  have hv0_pos : 0 < ‖v0‖ := norm_pos_iff.mpr (hv_out.apply_ne_zero z0)
  let c : ℂ := starRingEnd ℂ v0 / (‖v0‖ : ℂ)
  have hc_norm : ‖c‖ = 1 := by
    dsimp only [c]; rw [norm_div, Complex.norm_conj, Complex.norm_of_nonneg hv0_pos.le,
      div_self hv0_pos.ne']
  let a : HInf := c • v
  have ha_norm : ‖a‖ ≤ 1 := by dsimp only [a]; rw [norm_smul, hc_norm, one_mul]; exact hv_norm
  have ha_out : Complex.IsOuterElement a := isOuterElement_smul_circle hc_norm hv_out
  have ha0 : Complex.evalHInftyDisc a 0 = (‖v0‖ : ℂ) := by
    dsimp only [a]; rw [Complex.evalHInftyDisc_smul, Complex.evalHInftyDisc_def,
      Complex.bcfZeroExtend_of_mem v.val z0.property]
    change (starRingEnd ℂ v0 / (‖v0‖ : ℂ)) * v0 = (‖v0‖ : ℂ)
    rw [div_mul_eq_mul_div, Complex.conj_mul', sq,
      mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hv0_pos.ne')]
  have ha_bd_sq : ∀ᵐ t : UnitAddCircle ∂volume, ‖rbv a t‖ ^ 2 = (1 + ‖(φ : L2T) t‖ ^ 2)⁻¹ := by
    filter_upwards [(Complex.isOuterElement_iff.mp hv_out).2.1, hv_bd] with t ⟨Lv, hLv⟩ hvt
    have hpos : 0 < 1 + ‖(φ : L2T) t‖ ^ 2 := by positivity
    dsimp only [a, rbv]; rw [(hLv.smul c).radialBoundaryValue_eq, norm_mul, hc_norm, one_mul,
      ← hLv.radialBoundaryValue_eq, hvt, ← Real.exp_natCast_mul,
      show ((2 : ℕ) : ℝ) * u t = -Real.log (1 + ‖(φ : L2T) t‖ ^ 2) by
        dsimp only [u]; push_cast; ring, Real.exp_neg, Real.exp_log hpos]
  let bH : HardySpace := analyticToeplitz a φ
  have hbH_py : ∀ᵐ t ∂μT, ‖rbv a t‖ ^ 2 + ‖(bH : L2T) t‖ ^ 2 = 1 := by
    filter_upwards [coe_analyticToeplitz_apply_ae a φ, haar_vol ▸ ha_bd_sq] with t hbt ha2
    have hpos : 0 < 1 + ‖(φ : L2T) t‖ ^ 2 := by positivity
    rw [hbt, norm_mul, mul_pow, ← mul_one_add, ha2, inv_mul_cancel₀ hpos.ne']
  have hbH_disk_le1 (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) : ‖bH.diskFunction w‖ ≤ 1 :=
    norm_diskFunction_le_of_ae_norm_le (hbH_py.mono fun t ht ↦ by
      have hsq : ‖(bH : L2T) t‖ ^ 2 ≤ 1 := by linarith [sq_nonneg ‖rbv a t‖]
      nlinarith [norm_nonneg ((bH : L2T) t)]) hw
  let b : HInf := Complex.toHInftyBanachAlg (Complex.isBoundedHolomorphicOn_iff.mpr
    ⟨bH.differentiableOn_diskFunction, 1, zero_le_one, hbH_disk_le1⟩)
  have hb_eval (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
      Complex.evalHInftyDisc b z = bH.diskFunction z := by
    rw [Complex.evalHInftyDisc_def, Complex.bcfZeroExtend_of_mem b.val hz,
      Complex.coe_toHInftyBanachAlg_apply]
  have hb_norm : ‖b‖ ≤ 1 :=
    (BoundedContinuousFunction.norm_le zero_le_one).mpr fun z ↦ hbH_disk_le1 z.val z.property
  have hb : b ∈ closedBall 0 1 := mem_closedBall_zero_iff.mpr hb_norm
  have hsym_b : symbolHardy b = bH := sub_eq_zero.mp <|
    (HardySpace.eqOn_diskFunction_zero_iff _).mp fun z hz ↦ by
      have hz' := mem_ball_zero_iff.mp hz
      rw [HardySpace.diskFunction_sub _ _ hz', Pi.zero_apply, sub_eq_zero,
        diskFunction_symbolHardy b hz', hb_eval z hz]
  have hae_py_ab : ∀ᵐ t : UnitAddCircle ∂volume, ‖rbv a t‖ ^ 2 + ‖rbv b t‖ ^ 2 = 1 := by
    rw [haar_vol]; filter_upwards [coe_symbolHardy_ae b, hbH_py] with t hbt hpy
    rw [hsym_b] at hbt; rwa [← hbt]
  have hab : Complex.IsPythagoreanPair a b := Complex.isPythagoreanPair_iff.mpr
    ⟨ha_norm, hb_norm, ha_out, by rw [ha0, Complex.ofReal_re]; exact hv0_pos,
      by rw [ha0, Complex.ofReal_im], hae_py_ab⟩
  obtain ⟨_, _, ha_bd_nz, ha_log_int, _⟩ := Complex.isOuterElement_iff.mp ha_out
  have hnon : b ∉ extremePoints ℝ (closedBall 0 1) := by
    rw [Complex.not_mem_extremePoints_closedBall_hInfty_iff_integrable hb]
    refine ⟨(hae_py_ab.and ha_bd_nz).mono fun t ⟨hpy, ha_ne⟩ ↦ by
        nlinarith [sq_pos_of_pos (norm_pos_iff.mpr ha_ne), norm_nonneg (rbv b t)],
      (ha_log_int.const_mul 2).congr <| hae_py_ab.mono fun t hpy ↦ by
        change 2 * Real.log ‖rbv a t‖ = Real.log (1 - ‖rbv b t‖ ^ 2)
        rw [show 1 - ‖rbv b t‖ ^ 2 = ‖rbv a t‖ ^ 2 by linarith, Real.log_pow, Nat.cast_ofNat]⟩
  refine ⟨b, hb, hnon, fun z hz ↦ ?_⟩
  rw [DeBrangesRovnyakSpace.pythagoreanRatio_def,
    ← Complex.eq_pythagoreanMate_of_isPythagoreanPair hab, hb_eval z hz]
  dsimp only [bH]; rw [diskFunction_analyticToeplitz a φ (mem_ball_zero_iff.mp hz),
    mul_div_cancel_left₀ _ (hab.evalHInftyDisc_ne_zero z hz)]

end DeBrangesRovnyak
