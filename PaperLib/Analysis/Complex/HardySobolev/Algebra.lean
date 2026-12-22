/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BanachAlgebra.CyclicIdeal
public import PaperLib.Analysis.Complex.DiskAlgebra
public import PaperLib.Analysis.Complex.HardySobolev.Basic

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# Banach-Algebra Structure, Polynomial Density, and Volterra Similarity on $\mathcal{S}^2$

This module develops the Banach-algebra structure of `PaperLib.Complex.HardySobolevSpace`
($\mathcal{S}^2(\mathbb{D})$), its continuous injective embedding into `Complex.DiskAlgebra`
($A(\mathbb{D})$) and `Complex.HInftyBanachAlg (Metric.ball 0 1)` ($H^\infty(\mathbb{D})$),
polynomial density in $\mathcal{S}^2(\mathbb{D})$ and in the closed codimension-one ideal
$\mathcal{S}_0^2(\mathbb{D})$, cyclicity of the coordinate element
$z \in \mathcal{S}_0^2(\mathbb{D})$, the bounded linear Volterra isomorphism
$\mathcal{V} : H^2(\mathbb{D}) \xrightarrow{\sim} \mathcal{S}_0^2(\mathbb{D})$, and the
shift-plus-Volterra similarity identity $\mathcal{V}(M_z + \mathcal{V}) = M_z \mathcal{V}$.

## Main declarations

* `PaperLib.Complex.HardySobolevSpace.norm_diskFunction_sub_zero_le`,
  `PaperLib.Complex.HardySobolevSpace.summable_norm_hardyBasis_repr`,
  `PaperLib.Complex.HardySobolevSpace.toDiskAlgebra`,
  `PaperLib.Complex.HardySobolevSpace.norm_toDiskAlgebra_le`,
  `PaperLib.Complex.HardySobolevSpace.toDiskAlgebra_injective`,
  `PaperLib.Complex.HardySobolevSpace.toHardyMultiplier`,
  `PaperLib.Complex.HardySobolevSpace.toHardyMultiplier_spec`:
  continuous embedding $\mathcal{S}^2(\mathbb{D}) \hookrightarrow A(\mathbb{D}) \hookrightarrow
  H^\infty(\mathbb{D})$.
* `PaperLib.Complex.HardySobolevSpace.instCommRing`,
  `PaperLib.Complex.HardySobolevSpace.instAlgebraComplex`,
  `PaperLib.Complex.HardySobolevSpace.norm_mul_le`,
  `PaperLib.Complex.HardySobolevSpace.instContinuousMul`,
  `PaperLib.Complex.HardySobolevSpace.toDiskAlgebraAlgHom`,
  `PaperLib.Complex.HardySobolevSpace.toHInftyAlgHom`,
  `PaperLib.Complex.HardySobolevSpace.dense_span_monomial`:
  commutative Banach-algebra structure and polynomial density in $\mathcal{S}^2(\mathbb{D})$.
* `PaperLib.Complex.HardySobolevSpace.evalZeroAlgHom`,
  `PaperLib.Complex.HardySobolevSpace.zeroSubspace`,
  `PaperLib.Complex.HardySobolevSpace.isClosed_zeroSubspace`,
  `PaperLib.Complex.HardySobolevSpace.isCompl_span_one_zeroSubspace`,
  `PaperLib.Complex.HardySobolevSpace.coordZero`,
  `PaperLib.Complex.HardySobolevSpace.isCyclicElement_coordZero`,
  `PaperLib.Complex.HardySobolevSpace.volterraEquiv`,
  `PaperLib.Complex.HardySobolevSpace.mulCoordZeroCLM`,
  `PaperLib.Complex.HardySobolevSpace.volterraEquiv_shift_add_volterra`:
  the closed codimension-one ideal $\mathcal{S}_0^2(\mathbb{D})$, cyclicity of $z$, the Volterra
  isomorphism $H^2(\mathbb{D}) \simeq \mathcal{S}_0^2(\mathbb{D})$, and similarity
  $\mathcal{V}(M_z + \mathcal{V}) = M_z \mathcal{V}$.

## References

* Željko Čučković, Bhupendra Paudyal, *Invariant subspaces of the shift plus complex Volterra
  operator*, arXiv:1501.05985 (2015) (source licensed under CC-PDDC).
-/

public section

noncomputable section

open _root_.Complex Filter MeasureTheory Metric Set Submodule Topology
open scoped ENNReal InnerProductSpace NNReal Real

namespace PaperLib.Complex.HardySobolevSpace

/-! ### Section 1: Embedding into $A(\mathbb{D})$, $H^\infty(\mathbb{D})$, and Multiplication -/

section DiskAlgebraAndMultiplication

/-- Integral bound for `HardySobolevSpace`:
`‖f(z) - f(0)‖ ≤ 2 * ‖Df‖_{H^2}` for every `z ∈ Metric.ball 0 1`. -/
theorem norm_diskFunction_sub_zero_le (f : HardySobolevSpace) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    ‖f.toHardy.diskFunction z - f.toHardy.diskFunction 0‖ ≤ 2 * ‖f.derivHardy‖ := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hsub : f.toHardy.diskFunction z - f.toHardy.diskFunction 0 =
      ∫ t in (0 : ℝ)..1, z * f.derivHardy.diskFunction ((t : ℂ) * z) := by
    have hrec := f.toHardy_eq_const_add_volterraOp
    conv_lhs => rw [hrec]
    rw [TauCeti.HardySpace.diskFunction_add _ _ hz1, TauCeti.HardySpace.diskFunction_smul,
      TauCeti.HardySpace.diskFunction_hardyBasis, pow_zero, mul_one,
      TauCeti.HardySpace.diskFunction_add _ _ (by norm_num : ‖(0 : ℂ)‖ < 1),
      TauCeti.HardySpace.diskFunction_smul, TauCeti.HardySpace.diskFunction_hardyBasis,
      pow_zero, mul_one, PaperLib.HardySpace.volterraOp_diskFunction_zero, add_zero,
      add_sub_cancel_left]
    exact PaperLib.HardySpace.volterraOp_diskFunction_eq_integral f.derivHardy hz
  rw [hsub]
  have hcont_g : ContinuousOn (fun t : ℝ ↦ ‖z‖ / Real.sqrt (1 - t * ‖z‖)) (Icc 0 1) := by
    refine continuousOn_const.div (Real.continuous_sqrt.comp_continuousOn
      (continuousOn_const.sub (continuousOn_id.mul continuousOn_const))) fun t ht ↦ ?_
    have hpos : 0 < 1 - t * ‖z‖ := by nlinarith [ht.1, ht.2, norm_nonneg z]
    exact (Real.sqrt_pos.mpr hpos).ne'
  have hcont_f : ContinuousOn (fun t : ℝ ↦ ‖z * f.derivHardy.diskFunction ((t : ℂ) * z)‖)
      (Icc 0 1) := by
    refine ContinuousOn.norm (continuousOn_const.mul ?_)
    exact f.derivHardy.differentiableOn_diskFunction.continuousOn.comp
      (_root_.Complex.continuous_ofReal.mul continuous_const).continuousOn fun t ht ↦ by
        rw [mem_ball_zero_iff, norm_mul, _root_.Complex.norm_of_nonneg ht.1]
        nlinarith [ht.1, ht.2, norm_nonneg z]
  have hint_bound : ∫ t in (0 : ℝ)..1, ‖z‖ / Real.sqrt (1 - t * ‖z‖) ≤ 2 := by
    by_cases hz0 : ‖z‖ = 0
    · simp [hz0]
    · have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ ↦ -2 * Real.sqrt (1 - s * ‖z‖))
            (‖z‖ / Real.sqrt (1 - t * ‖z‖)) t := by
        intro t ht
        rw [uIcc_of_le zero_le_one] at ht
        have hpos : 0 < 1 - t * ‖z‖ := by nlinarith [ht.1, ht.2, norm_nonneg z]
        have hlin : HasDerivAt (fun s : ℝ ↦ 1 - s * ‖z‖) (-‖z‖) t := by
          simpa only [one_mul] using ((hasDerivAt_id' t).mul_const ‖z‖).const_sub (1 : ℝ)
        have hsqrt : HasDerivAt Real.sqrt ((1 - t * ‖z‖) ^ (-(1 / 2 : ℝ)) / 2) (1 - t * ‖z‖) := by
          have hr := Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl hpos.ne')
          have heq : (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) = Real.sqrt :=
            funext fun x ↦ (Real.sqrt_eq_rpow x).symm
          rw [heq] at hr
          convert hr using 1
          ring_nf
        have hsq : HasDerivAt (fun s : ℝ ↦ Real.sqrt (1 - s * ‖z‖))
            ((1 - t * ‖z‖) ^ (-(1 / 2 : ℝ)) / 2 * (-‖z‖)) t := hsqrt.comp t hlin
        have hmul := hsq.const_mul (-2 : ℝ)
        refine hmul.congr_deriv ?_
        rw [Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow]
        field_simp [(Real.sqrt_pos.mpr hpos).ne']
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (by rw [← uIcc_of_le zero_le_one] at hcont_g; exact hcont_g.intervalIntegrable)
      rw [hftc]
      have hnn : 0 ≤ Real.sqrt (1 - 1 * ‖z‖) := Real.sqrt_nonneg _
      simp only [zero_mul, sub_zero, Real.sqrt_one]
      linarith
  calc ‖∫ t in (0 : ℝ)..1, z * f.derivHardy.diskFunction ((t : ℂ) * z)‖
      ≤ ∫ t in (0 : ℝ)..1, ‖z * f.derivHardy.diskFunction ((t : ℂ) * z)‖ :=
        intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ t in (0 : ℝ)..1, ‖f.derivHardy‖ * (‖z‖ / Real.sqrt (1 - t * ‖z‖)) := by
        refine intervalIntegral.integral_mono_on zero_le_one
          (by rw [← uIcc_of_le zero_le_one] at hcont_f; exact hcont_f.intervalIntegrable)
          (by rw [← uIcc_of_le zero_le_one] at hcont_g
              exact (continuousOn_const.mul hcont_g).intervalIntegrable)
          fun t ht ↦ ?_
        have htz_norm : ‖(t : ℂ) * z‖ = t * ‖z‖ := by
          rw [norm_mul, _root_.Complex.norm_of_nonneg ht.1]
        have htz_lt : ‖(t : ℂ) * z‖ < 1 := by
          rw [htz_norm]; nlinarith [ht.1, ht.2, norm_nonneg z]
        have h1 : ‖f.derivHardy.diskFunction ((t : ℂ) * z)‖ ≤
            ‖f.derivHardy‖ / Real.sqrt (1 - (t * ‖z‖) ^ 2) := by
          simpa only [htz_norm] using f.derivHardy.norm_diskFunction_le htz_lt
        have h2 : 1 - t * ‖z‖ ≤ 1 - (t * ‖z‖) ^ 2 := by
          have : 0 ≤ t * ‖z‖ := mul_nonneg ht.1 (norm_nonneg z)
          nlinarith [ht.2]
        have hpos : 0 < 1 - t * ‖z‖ := by nlinarith [ht.1, ht.2, norm_nonneg z]
        have h3 : Real.sqrt (1 - t * ‖z‖) ≤ Real.sqrt (1 - (t * ‖z‖) ^ 2) :=
          Real.sqrt_le_sqrt h2
        rw [norm_mul]
        calc ‖z‖ * ‖f.derivHardy.diskFunction ((t : ℂ) * z)‖
            ≤ ‖z‖ * (‖f.derivHardy‖ / Real.sqrt (1 - (t * ‖z‖) ^ 2)) :=
              mul_le_mul_of_nonneg_left h1 (norm_nonneg z)
          _ ≤ ‖z‖ * (‖f.derivHardy‖ / Real.sqrt (1 - t * ‖z‖)) :=
              mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_left (norm_nonneg _) (Real.sqrt_pos.mpr hpos) h3)
                (norm_nonneg z)
          _ = ‖f.derivHardy‖ * (‖z‖ / Real.sqrt (1 - t * ‖z‖)) := by ring
    _ = ‖f.derivHardy‖ * ∫ t in (0 : ℝ)..1, ‖z‖ / Real.sqrt (1 - t * ‖z‖) :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ ‖f.derivHardy‖ * 2 := mul_le_mul_of_nonneg_left hint_bound (norm_nonneg _)
    _ = 2 * ‖f.derivHardy‖ := mul_comm _ _

/-- Absolute summability of the Taylor coefficients of any `f : HardySobolevSpace`
(via Cauchy–Schwarz against $\sum_{n=1}^\infty 1/n^2 < \infty$). -/
theorem summable_norm_hardyBasis_repr (f : HardySobolevSpace) :
    Summable fun n : ℕ ↦ ‖TauCeti.hardyBasis.repr f.toHardy n‖ := by
  have hsum_d : Summable fun n : ℕ ↦ ‖TauCeti.hardyBasis.repr f.derivHardy n‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp (TauCeti.hardyBasis.repr f.derivHardy)).summable (by norm_num)
  have hsum_inv : Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ ^ 2 := by
    have h2 : Summable fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 2 :=
      Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
    rw [← summable_nat_add_iff 1] at h2
    exact h2.congr fun n ↦ by simp [one_div, inv_pow]
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((hsum_d.add hsum_inv).mul_left (1 / 2 : ℝ))
  have hcoeff := PaperLib.HardySpace.hardyBasis_repr_deriv_eq f.deriv_eq' n
  have hdiv : ‖TauCeti.hardyBasis.repr f.toHardy (n + 1)‖ =
      ‖TauCeti.hardyBasis.repr f.derivHardy n‖ * ((n + 1 : ℕ) : ℝ)⁻¹ := by
    have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have h1 : TauCeti.hardyBasis.repr f.toHardy (n + 1) =
        TauCeti.hardyBasis.repr f.derivHardy n / ((n + 1 : ℕ) : ℂ) := by
      rw [hcoeff, mul_div_cancel_left₀ _ hne]
    rw [h1, norm_div, _root_.Complex.norm_natCast, div_eq_mul_inv]
  rw [hdiv]
  have hsq := sq_nonneg (‖TauCeti.hardyBasis.repr f.derivHardy n‖ - ((n + 1 : ℕ) : ℝ)⁻¹)
  linarith

/-- The continuous boundary extension of `f : HardySobolevSpace` as an element of the disc algebra
`Complex.DiskAlgebra`, defined by its absolutely convergent Taylor series
$\sum_{n=0}^\infty \widehat{f}(n) z^n$ on $\overline{\mathbb{D}}$. -/
@[expose]
def toDiskAlgebra (f : HardySobolevSpace) : DiskAlgebra :=
  ∑' n : ℕ, TauCeti.hardyBasis.repr f.toHardy n • diskCoord ^ n

private lemma summable_toDiskAlgebra_series (f : HardySobolevSpace) :
    Summable fun n : ℕ ↦ TauCeti.hardyBasis.repr f.toHardy n • diskCoord ^ n := by
  refine Summable.of_norm_bounded (summable_norm_hardyBasis_repr f) fun n ↦ ?_
  rw [norm_smul]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  cases n with
  | zero => rw [pow_zero, norm_one_diskAlgebra]
  | succ k =>
    exact (norm_pow_le' diskCoord (Nat.succ_pos k)).trans_eq (by rw [norm_diskCoord, one_pow])

/-- On `Metric.ball 0 1`, `f.toDiskAlgebra` agrees with `f.toHardy.diskFunction`. -/
theorem toDiskAlgebra_apply_of_mem_ball (f : HardySobolevSpace) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    (f.toDiskAlgebra : C(closedBall (0 : ℂ) 1, ℂ)) ⟨z, ball_subset_closedBall hz⟩ =
      f.toHardy.diskFunction z := by
  have hsumm := summable_toDiskAlgebra_series f
  let ev : DiskAlgebra →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun g ↦ (g : C(closedBall (0 : ℂ) 1, ℂ)) ⟨z, ball_subset_closedBall hz⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1 fun g ↦ by rw [one_mul]; exact norm_diskAlgebra_apply_le g _
  change ev (∑' n : ℕ, TauCeti.hardyBasis.repr f.toHardy n • diskCoord ^ n) = _
  rw [ev.map_tsum hsumm, TauCeti.HardySpace.diskFunction_def]
  refine tsum_congr fun n ↦ ?_
  rw [← TauCeti.hardyBasis_repr]
  have hpow : ∀ k : ℕ, (diskCoord ^ k : DiskAlgebra).val ⟨z, ball_subset_closedBall hz⟩ =
      z ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ j ih =>
      rw [pow_succ]
      change (diskCoord ^ j : DiskAlgebra).val ⟨z, ball_subset_closedBall hz⟩ *
        diskCoord.val ⟨z, ball_subset_closedBall hz⟩ = z ^ (j + 1)
      rw [ih, coe_diskCoord_apply, pow_succ]
  change TauCeti.hardyBasis.repr f.toHardy n *
    (diskCoord ^ n : DiskAlgebra).val ⟨z, ball_subset_closedBall hz⟩ = _
  rw [hpow n]

/-- Supremum-norm bound on `f.toDiskAlgebra`:
`‖f.toDiskAlgebra‖ ≤ 2 * ‖f.derivHardy‖ + ‖f.toHardy‖`. -/
theorem norm_toDiskAlgebra_le (f : HardySobolevSpace) :
    ‖f.toDiskAlgebra‖ ≤ 2 * ‖f.derivHardy‖ + ‖f.toHardy‖ := by
  have hM : 0 ≤ 2 * ‖f.derivHardy‖ + ‖f.toHardy‖ := by positivity
  rw [← norm_diskAlgebraToHInfty]
  refine (BoundedContinuousFunction.norm_le hM).mpr fun z ↦ ?_
  change ‖(diskAlgebraToHInfty f.toDiskAlgebra).val z‖ ≤ _
  rw [coe_diskAlgebraToHInfty_apply, toDiskAlgebra_apply_of_mem_ball f z.property]
  have h0 : ‖f.toHardy.diskFunction 0‖ ≤ ‖f.toHardy‖ := by
    rw [TauCeti.HardySpace.diskFunction_apply_zero]
    exact f.toHardy.norm_fourierCoeff_le 0
  have htri : ‖f.toHardy.diskFunction z.val‖ ≤
      ‖f.toHardy.diskFunction 0‖ + ‖f.toHardy.diskFunction z.val - f.toHardy.diskFunction 0‖ :=
    norm_le_insert' _ _
  linarith [norm_diskFunction_sub_zero_le f z.property]

/-- Uniform bound `‖f.toDiskAlgebra‖ ≤ Real.sqrt 5 * ‖f‖`. -/
theorem norm_toDiskAlgebra_le_sqrt_five (f : HardySobolevSpace) :
    ‖f.toDiskAlgebra‖ ≤ Real.sqrt 5 * ‖f‖ := by
  refine (norm_toDiskAlgebra_le f).trans ?_
  have hsq : (2 * ‖f.derivHardy‖ + ‖f.toHardy‖) ^ 2 ≤ (Real.sqrt 5 * ‖f‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), norm_sq_eq]
    nlinarith [sq_nonneg (‖f.derivHardy‖ - 2 * ‖f.toHardy‖)]
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg 5) (norm_nonneg f))

/-- `toDiskAlgebra` is injective. -/
theorem toDiskAlgebra_injective : Function.Injective toDiskAlgebra := by
  intro f g hfg
  refine ext (sub_eq_zero.mp ?_)
  rw [← TauCeti.HardySpace.eqOn_diskFunction_zero_iff]
  intro z hz
  rw [TauCeti.HardySpace.diskFunction_sub _ _ (mem_ball_zero_iff.mp hz)]
  change f.toHardy.diskFunction z - g.toHardy.diskFunction z = 0
  rw [← toDiskAlgebra_apply_of_mem_ball f hz, ← toDiskAlgebra_apply_of_mem_ball g hz, hfg, sub_self]

/-- The continuous boundary function of `f : HardySobolevSpace` on `UnitAddCircle`. -/
@[expose]
def boundaryContinuousMap (f : HardySobolevSpace) : C(UnitAddCircle, ℂ) where
  toFun t := (f.toDiskAlgebra : C(closedBall (0 : ℂ) 1, ℂ))
    ⟨(AddCircle.toCircle t : ℂ), by rw [mem_closedBall_zero_iff, Circle.norm_coe]⟩
  continuous_toFun := f.toDiskAlgebra.val.continuous.comp
    ((continuous_subtypeVal.comp AddCircle.continuous_toCircle).subtype_mk _)

/-- The bounded analytic multiplier symbol in `TauCeti.hardyMultiplierAlgebra` associated to
`f : HardySobolevSpace`. -/
@[expose]
def toHardyMultiplier (f : HardySobolevSpace) :
    Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)) :=
  ContinuousMap.toLp ∞ (AddCircle.haarAddCircle (T := 1)) ℂ (boundaryContinuousMap f)

/-- `toHardyMultiplier f` belongs to `TauCeti.hardyMultiplierAlgebra` and its Toeplitz action on
`hardyBasis 0` recovers `f.toHardy`. -/
theorem toHardyMultiplier_spec (f : HardySobolevSpace) :
    toHardyMultiplier f ∈ TauCeti.hardyMultiplierAlgebra ∧
      TauCeti.toeplitz (toHardyMultiplier f) (TauCeti.hardyBasis 0) = f.toHardy := by
  let rseq : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hr0 : ∀ n, 0 < rseq n := fun n ↦ by
    have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    dsimp [rseq]; linarith
  have hr1 : ∀ n, rseq n < 1 := fun n ↦ sub_lt_self 1 (by positivity)
  have hr_lim : Tendsto rseq atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr
        fun n ↦ by simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
    change Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1)
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  have hspec := TauCeti.mem_hardyMultiplierAlgebra_and_diskFunction_eq_of_tendsto_ae
    f.toHardy.differentiableOn_diskFunction
    (M := ‖f.toDiskAlgebra‖)
    (fun w hw ↦ by
      rw [← toDiskAlgebra_apply_of_mem_ball f hw]
      exact norm_diskAlgebra_apply_le f.toDiskAlgebra _)
    hr0 hr1 hr_lim (a := toHardyMultiplier f) (by
      filter_upwards [ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ)
        (AddCircle.haarAddCircle (T := 1)) (boundaryContinuousMap f)] with t ht
      change Tendsto (fun n ↦ f.toHardy.diskFunction ((rseq n : ℂ) * (AddCircle.toCircle t : ℂ)))
        atTop (𝓝 ((ContinuousMap.toLp ∞ (AddCircle.haarAddCircle (T := 1)) ℂ
          (boundaryContinuousMap f)) t))
      rw [ht]
      have hmaps : MapsTo (fun r : ℝ ↦ (r : ℂ) * (AddCircle.toCircle t : ℂ))
          (Icc 0 1) (closedBall (0 : ℂ) 1) := fun r hr ↦ by
        rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one,
          _root_.Complex.norm_of_nonneg hr.1]
        exact hr.2
      have h0_lim : Tendsto (fun n : ℕ ↦ (rseq n : ℂ) * (AddCircle.toCircle t : ℂ)) atTop
          (𝓝 (AddCircle.toCircle t : ℂ)) := by
        simpa using ((_root_.Complex.continuous_ofReal.tendsto 1).comp hr_lim).mul_const
          (AddCircle.toCircle t : ℂ)
      have h1 : Tendsto (fun n : ℕ ↦ (rseq n : ℂ) * (AddCircle.toCircle t : ℂ)) atTop
          (𝓝[closedBall (0 : ℂ) 1] (AddCircle.toCircle t : ℂ)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h0_lim
          (Eventually.of_forall fun n ↦ hmaps ⟨(hr0 n).le, (hr1 n).le⟩)
      have h2 := ((continuousOn_diskZeroExtend f.toDiskAlgebra.val).continuousWithinAt
        (show (AddCircle.toCircle t : ℂ) ∈ closedBall (0 : ℂ) 1 by
          rw [mem_closedBall_zero_iff, Circle.norm_coe])).tendsto.comp h1
      rw [diskZeroExtend_of_mem _ (by rw [mem_closedBall_zero_iff, Circle.norm_coe])] at h2
      refine h2.congr fun n ↦ ?_
      have hmem : (rseq n : ℂ) * (AddCircle.toCircle t : ℂ) ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one,
          _root_.Complex.norm_of_nonneg (hr0 n).le]
        exact hr1 n
      simp only [Function.comp_apply, diskZeroExtend_of_mem _ (ball_subset_closedBall hmem),
        toDiskAlgebra_apply_of_mem_ball f hmem])
  refine ⟨hspec.1, sub_eq_zero.mp ?_⟩
  rw [← TauCeti.HardySpace.eqOn_diskFunction_zero_iff]
  intro w hw
  rw [TauCeti.HardySpace.diskFunction_sub _ _ (mem_ball_zero_iff.mp hw)]
  change (TauCeti.toeplitz (toHardyMultiplier f) (TauCeti.hardyBasis 0)).diskFunction w -
    f.toHardy.diskFunction w = 0
  rw [hspec.2 w hw, sub_self]

theorem toHardyMultiplier_mem (f : HardySobolevSpace) :
    toHardyMultiplier f ∈ TauCeti.hardyMultiplierAlgebra :=
  (toHardyMultiplier_spec f).1

theorem toeplitz_toHardyMultiplier_zero (f : HardySobolevSpace) :
    TauCeti.toeplitz (toHardyMultiplier f) (TauCeti.hardyBasis 0) = f.toHardy :=
  (toHardyMultiplier_spec f).2

theorem norm_toHardyMultiplier_le (f : HardySobolevSpace) :
    ‖toHardyMultiplier f‖ ≤ ‖f.toDiskAlgebra‖ := by
  rw [Lp.norm_def]
  refine ENNReal.toReal_le_of_le_ofReal (norm_nonneg _) ?_
  have hae : ∀ᵐ t ∂(AddCircle.haarAddCircle (T := 1)),
      ‖(toHardyMultiplier f : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) t‖ ≤
        ‖f.toDiskAlgebra‖ := by
    filter_upwards [ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ)
      (AddCircle.haarAddCircle (T := 1)) (boundaryContinuousMap f)] with t ht
    change ‖(ContinuousMap.toLp ∞ (AddCircle.haarAddCircle (T := 1)) ℂ
      (boundaryContinuousMap f)) t‖ ≤ ‖f.toDiskAlgebra‖
    rw [ht]
    exact norm_diskAlgebra_apply_le f.toDiskAlgebra _
  rw [eLpNorm_exponent_top]
  · exact eLpNormEssSup_le_of_ae_bound hae
  · exact Lp.aestronglyMeasurable (toHardyMultiplier f)

/-- Pointwise multiplication on `HardySobolevSpace`:
`(f * g).toHardy = T_{f} g`, `(f * g).derivHardy = T_{g} (Df) + T_{f} (Dg)`. -/
instance instMul : Mul HardySobolevSpace where
  mul f g :=
    { toHardy := TauCeti.toeplitz (toHardyMultiplier f) g.toHardy
      derivHardy := TauCeti.toeplitz (toHardyMultiplier g) f.derivHardy +
        TauCeti.toeplitz (toHardyMultiplier f) g.derivHardy
      deriv_eq' := fun z hz ↦ by
        have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
        have hf := (f.toHardy.differentiableOn_diskFunction.differentiableAt
          (isOpen_ball.mem_nhds hz)).hasDerivAt
        have hg := (g.toHardy.differentiableOn_diskFunction.differentiableAt
          (isOpen_ball.mem_nhds hz)).hasDerivAt
        have hev : (TauCeti.toeplitz (toHardyMultiplier f) g.toHardy).diskFunction =ᶠ[𝓝 z]
            fun w ↦ f.toHardy.diskFunction w * g.toHardy.diskFunction w := by
          filter_upwards [isOpen_ball.mem_nhds hz] with w hw
          rw [TauCeti.diskFunction_toeplitz_apply (toHardyMultiplier_mem f) g.toHardy
            (mem_ball_zero_iff.mp hw), toeplitz_toHardyMultiplier_zero f]
        rw [((hf.mul hg).congr_of_eventuallyEq hev).deriv, f.deriv_eq' hz, g.deriv_eq' hz,
          TauCeti.HardySpace.diskFunction_add _ _ hz1,
          TauCeti.diskFunction_toeplitz_apply (toHardyMultiplier_mem g) f.derivHardy hz1,
          TauCeti.diskFunction_toeplitz_apply (toHardyMultiplier_mem f) g.derivHardy hz1,
          toeplitz_toHardyMultiplier_zero g, toeplitz_toHardyMultiplier_zero f]
        ring }

/-- Multiplicative unit $1$ in `HardySobolevSpace` (`monomial 0`). -/
instance instOne : One HardySobolevSpace where
  one := monomial 0

@[simp, grind =]
theorem toHardy_one : (1 : HardySobolevSpace).toHardy = TauCeti.hardyBasis 0 := rfl

@[simp, grind =]
theorem derivHardy_one : (1 : HardySobolevSpace).derivHardy = 0 := rfl

theorem toHardy_mul (f g : HardySobolevSpace) :
    (f * g).toHardy = TauCeti.toeplitz (toHardyMultiplier f) g.toHardy := rfl

theorem derivHardy_mul (f g : HardySobolevSpace) :
    (f * g).derivHardy = TauCeti.toeplitz (toHardyMultiplier g) f.derivHardy +
      TauCeti.toeplitz (toHardyMultiplier f) g.derivHardy := rfl

/-- Disk function of a product in `HardySobolevSpace`. -/
@[simp, grind =]
theorem diskFunction_mul (f g : HardySobolevSpace) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (f * g).toHardy.diskFunction z = f.toHardy.diskFunction z * g.toHardy.diskFunction z := by
  rw [toHardy_mul,
    TauCeti.diskFunction_toeplitz_apply (toHardyMultiplier_mem f) g.toHardy
      (mem_ball_zero_iff.mp hz),
    toeplitz_toHardyMultiplier_zero f]

/-- Two elements of `HardySobolevSpace` with identical disk functions on `Metric.ball 0 1`
coincide. -/
theorem ext_of_diskFunction_eq {f g : HardySobolevSpace}
    (h : ∀ z ∈ ball (0 : ℂ) 1, f.toHardy.diskFunction z = g.toHardy.diskFunction z) : f = g := by
  refine ext (sub_eq_zero.mp ?_)
  rw [← TauCeti.HardySpace.eqOn_diskFunction_zero_iff]
  intro z hz
  rw [TauCeti.HardySpace.diskFunction_sub _ _ (mem_ball_zero_iff.mp hz)]
  change f.toHardy.diskFunction z - g.toHardy.diskFunction z = 0
  rw [h z hz, sub_self]

/-- `CommRing` structure on `HardySobolevSpace` (sharing the existing `AddCommGroup` structure). -/
instance instCommRing : CommRing HardySobolevSpace :=
  { instAddCommGroup with
    mul_assoc := fun f g h ↦ ext_of_diskFunction_eq fun z hz ↦ by
      simp only [diskFunction_mul _ _ hz, mul_assoc]
    one_mul := fun f ↦ ext_of_diskFunction_eq fun z hz ↦ by
      rw [diskFunction_mul 1 f hz, toHardy_one, TauCeti.HardySpace.diskFunction_hardyBasis,
        pow_zero, one_mul]
    mul_one := fun f ↦ ext_of_diskFunction_eq fun z hz ↦ by
      rw [diskFunction_mul f 1 hz, toHardy_one, TauCeti.HardySpace.diskFunction_hardyBasis,
        pow_zero, mul_one]
    left_distrib := fun f g h ↦ ext_of_diskFunction_eq fun z hz ↦ by
      simp only [diskFunction_mul _ _ hz, toHardy_add,
        TauCeti.HardySpace.diskFunction_add _ _ (mem_ball_zero_iff.mp hz), mul_add]
    right_distrib := fun f g h ↦ ext_of_diskFunction_eq fun z hz ↦ by
      simp only [diskFunction_mul _ _ hz, toHardy_add,
        TauCeti.HardySpace.diskFunction_add _ _ (mem_ball_zero_iff.mp hz), add_mul]
    zero_mul := fun f ↦ ext_of_diskFunction_eq fun z hz ↦ by
      simp only [diskFunction_mul _ _ hz, toHardy_zero, TauCeti.HardySpace.diskFunction_zero,
        zero_mul]
    mul_zero := fun f ↦ ext_of_diskFunction_eq fun z hz ↦ by
      simp only [diskFunction_mul _ _ hz, toHardy_zero, TauCeti.HardySpace.diskFunction_zero,
        mul_zero]
    mul_comm := fun f g ↦ ext_of_diskFunction_eq fun z hz ↦ by
      simp only [diskFunction_mul _ _ hz, mul_comm] }

/-- Complex `Algebra` structure on `HardySobolevSpace`. -/
instance instAlgebraComplex : Algebra ℂ HardySobolevSpace where
  algebraMap :=
    { toFun := fun c ↦ c • (1 : HardySobolevSpace)
      map_one' := one_smul ℂ 1
      map_mul' := fun a b ↦ ext_of_diskFunction_eq fun z hz ↦ by
        simp only [diskFunction_mul _ _ hz, toHardy_smul, toHardy_one,
          TauCeti.HardySpace.diskFunction_smul, TauCeti.HardySpace.diskFunction_hardyBasis,
          pow_zero, mul_one]
      map_zero' := zero_smul ℂ 1
      map_add' := fun a b ↦ add_smul a b 1 }
  commutes' _ _ := mul_comm _ _
  smul_def' c f := ext_of_diskFunction_eq fun z hz ↦ by
    change (c • f).toHardy.diskFunction z =
      ((c • (1 : HardySobolevSpace)) * f).toHardy.diskFunction z
    simp only [diskFunction_mul _ _ hz, toHardy_smul, toHardy_one,
      TauCeti.HardySpace.diskFunction_smul, TauCeti.HardySpace.diskFunction_hardyBasis,
      pow_zero, mul_one]

/-- Multiplication in `HardySobolevSpace` is jointly bounded:
`‖f * g‖ ≤ 5 * ‖f‖ * ‖g‖`. -/
theorem norm_mul_le (f g : HardySobolevSpace) : ‖f * g‖ ≤ 5 * ‖f‖ * ‖g‖ := by
  have h1 : ‖(f * g).toHardy‖ ≤ ‖f.toDiskAlgebra‖ * ‖g.toHardy‖ := by
    rw [toHardy_mul]
    calc ‖TauCeti.toeplitz (toHardyMultiplier f) g.toHardy‖
        ≤ ‖TauCeti.toeplitz (toHardyMultiplier f)‖ * ‖g.toHardy‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖toHardyMultiplier f‖ * ‖g.toHardy‖ := by rw [TauCeti.norm_toeplitz]
      _ ≤ ‖f.toDiskAlgebra‖ * ‖g.toHardy‖ :=
          mul_le_mul_of_nonneg_right (norm_toHardyMultiplier_le f) (norm_nonneg _)
  have h2 : ‖TauCeti.toeplitz (toHardyMultiplier g) f.derivHardy‖ ≤
      ‖g.toDiskAlgebra‖ * ‖f.derivHardy‖ := by
    calc ‖TauCeti.toeplitz (toHardyMultiplier g) f.derivHardy‖
        ≤ ‖TauCeti.toeplitz (toHardyMultiplier g)‖ * ‖f.derivHardy‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖toHardyMultiplier g‖ * ‖f.derivHardy‖ := by rw [TauCeti.norm_toeplitz]
      _ ≤ ‖g.toDiskAlgebra‖ * ‖f.derivHardy‖ :=
          mul_le_mul_of_nonneg_right (norm_toHardyMultiplier_le g) (norm_nonneg _)
  have h3 : ‖TauCeti.toeplitz (toHardyMultiplier f) g.derivHardy‖ ≤
      ‖f.toDiskAlgebra‖ * ‖g.derivHardy‖ := by
    calc ‖TauCeti.toeplitz (toHardyMultiplier f) g.derivHardy‖
        ≤ ‖TauCeti.toeplitz (toHardyMultiplier f)‖ * ‖g.derivHardy‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖toHardyMultiplier f‖ * ‖g.derivHardy‖ := by rw [TauCeti.norm_toeplitz]
      _ ≤ ‖f.toDiskAlgebra‖ * ‖g.derivHardy‖ :=
          mul_le_mul_of_nonneg_right (norm_toHardyMultiplier_le f) (norm_nonneg _)
  have hderiv : ‖(f * g).derivHardy‖ ≤
      ‖g.toDiskAlgebra‖ * ‖f.derivHardy‖ + ‖f.toDiskAlgebra‖ * ‖g.derivHardy‖ :=
    (norm_add_le _ _).trans (add_le_add h2 h3)
  have hf_inf := norm_toDiskAlgebra_le_sqrt_five f
  have hg_inf := norm_toDiskAlgebra_le_sqrt_five g
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hsq : ‖f * g‖ ^ 2 ≤ (5 * ‖f‖ * ‖g‖) ^ 2 := by
    rw [norm_sq_eq]
    have ha : ‖(f * g).toHardy‖ ^ 2 ≤ 5 * ‖f‖ ^ 2 * ‖g.toHardy‖ ^ 2 := by
      have h1' : ‖(f * g).toHardy‖ ≤ Real.sqrt 5 * ‖f‖ * ‖g.toHardy‖ :=
        h1.trans (mul_le_mul_of_nonneg_right hf_inf (norm_nonneg _))
      have h1sq := pow_le_pow_left₀ (norm_nonneg _) h1' 2
      simpa only [mul_pow, hsq5] using h1sq
    have hb : ‖(f * g).derivHardy‖ ^ 2 ≤
        10 * ‖g‖ ^ 2 * ‖f.derivHardy‖ ^ 2 + 10 * ‖f‖ ^ 2 * ‖g.derivHardy‖ ^ 2 := by
      have h2' : ‖(f * g).derivHardy‖ ≤
          Real.sqrt 5 * ‖g‖ * ‖f.derivHardy‖ + Real.sqrt 5 * ‖f‖ * ‖g.derivHardy‖ :=
        hderiv.trans (add_le_add (mul_le_mul_of_nonneg_right hg_inf (norm_nonneg _))
          (mul_le_mul_of_nonneg_right hf_inf (norm_nonneg _)))
      have h2sq := pow_le_pow_left₀ (norm_nonneg _) h2' 2
      have hcs : (Real.sqrt 5 * ‖g‖ * ‖f.derivHardy‖ + Real.sqrt 5 * ‖f‖ * ‖g.derivHardy‖) ^ 2 ≤
          2 * (Real.sqrt 5 * ‖g‖ * ‖f.derivHardy‖) ^ 2 +
            2 * (Real.sqrt 5 * ‖f‖ * ‖g.derivHardy‖) ^ 2 := by
        nlinarith [sq_nonneg (Real.sqrt 5 * ‖g‖ * ‖f.derivHardy‖ -
          Real.sqrt 5 * ‖f‖ * ‖g.derivHardy‖)]
      have hsimp : 2 * (Real.sqrt 5 * ‖g‖ * ‖f.derivHardy‖) ^ 2 +
            2 * (Real.sqrt 5 * ‖f‖ * ‖g.derivHardy‖) ^ 2 =
          10 * ‖g‖ ^ 2 * ‖f.derivHardy‖ ^ 2 + 10 * ‖f‖ ^ 2 * ‖g.derivHardy‖ ^ 2 := by
        simp only [mul_pow, hsq5]; ring
      linarith
    have hfg1 : ‖g.toHardy‖ ^ 2 ≤ ‖g‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) g.norm_toHardy_le 2
    have hfg2 : ‖f.derivHardy‖ ^ 2 ≤ ‖f‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) f.norm_derivHardy_le 2
    have hfg3 : ‖g.derivHardy‖ ^ 2 ≤ ‖g‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) g.norm_derivHardy_le 2
    nlinarith [sq_nonneg ‖f‖, sq_nonneg ‖g‖]
  exact le_of_sq_le_sq hsq (by positivity)

/-- Multiplication on `HardySobolevSpace` is continuous. -/
@[expose]
instance instContinuousMul : ContinuousMul HardySobolevSpace := by
  let B : HardySobolevSpace →L[ℂ] HardySobolevSpace →L[ℂ] HardySobolevSpace :=
    LinearMap.mkContinuous₂
      { toFun := fun f ↦
          { toFun := fun g ↦ f * g
            map_add' := fun g h ↦ mul_add f g h
            map_smul' := fun c g ↦ by simp }
        map_add' := fun f₁ f₂ ↦ LinearMap.ext fun g ↦ add_mul f₁ f₂ g
        map_smul' := fun c f ↦ LinearMap.ext fun g ↦ by simp }
      5 fun f g ↦ norm_mul_le f g
  exact ⟨B.continuous₂⟩

/-- `HardySobolevSpace` is a topological ring. -/
@[expose]
instance instIsTopologicalRing : IsTopologicalRing HardySobolevSpace where

/-- The canonical injective continuous `ℂ`-algebra homomorphism
`toDiskAlgebraAlgHom : HardySobolevSpace →ₐ[ℂ] Complex.DiskAlgebra`. -/
@[expose]
def toDiskAlgebraAlgHom : HardySobolevSpace →ₐ[ℂ] DiskAlgebra where
  toFun := toDiskAlgebra
  map_one' := eq_of_eqOn_ball_diskAlgebra fun z ↦ by
    change (toDiskAlgebra 1 : C(closedBall
        (0 : ℂ) 1, ℂ)) ⟨z.val, ball_subset_closedBall z.property⟩ = 1
    rw [toDiskAlgebra_apply_of_mem_ball 1 z.property, toHardy_one,
      TauCeti.HardySpace.diskFunction_hardyBasis, pow_zero]
  map_mul' f g := eq_of_eqOn_ball_diskAlgebra fun z ↦ by
    change (toDiskAlgebra (f * g) : C(closedBall
        (0 : ℂ) 1, ℂ)) ⟨z.val, ball_subset_closedBall z.property⟩ =
      (f.toDiskAlgebra : C(closedBall (0 : ℂ) 1, ℂ)) ⟨z.val, ball_subset_closedBall z.property⟩ *
      (g.toDiskAlgebra : C(closedBall (0 : ℂ) 1, ℂ)) ⟨z.val, ball_subset_closedBall z.property⟩
    rw [toDiskAlgebra_apply_of_mem_ball (f * g) z.property, diskFunction_mul f g z.property,
      toDiskAlgebra_apply_of_mem_ball f z.property, toDiskAlgebra_apply_of_mem_ball g z.property]
  map_zero' := eq_of_eqOn_ball_diskAlgebra fun z ↦ by
    change (toDiskAlgebra 0 : C(closedBall
        (0 : ℂ) 1, ℂ)) ⟨z.val, ball_subset_closedBall z.property⟩ = 0
    rw [toDiskAlgebra_apply_of_mem_ball 0 z.property, toHardy_zero,
      TauCeti.HardySpace.diskFunction_zero]
  map_add' f g := eq_of_eqOn_ball_diskAlgebra fun z ↦ by
    change (toDiskAlgebra (f +
        g) : C(closedBall (0 : ℂ) 1, ℂ)) ⟨z.val, ball_subset_closedBall z.property⟩ =
      (f.toDiskAlgebra : C(closedBall (0 : ℂ) 1, ℂ)) ⟨z.val, ball_subset_closedBall z.property⟩ +
      (g.toDiskAlgebra : C(closedBall (0 : ℂ) 1, ℂ)) ⟨z.val, ball_subset_closedBall z.property⟩
    rw [toDiskAlgebra_apply_of_mem_ball (f + g) z.property, toHardy_add,
      TauCeti.HardySpace.diskFunction_add _ _ (mem_ball_zero_iff.mp z.property),
      toDiskAlgebra_apply_of_mem_ball f z.property, toDiskAlgebra_apply_of_mem_ball g z.property]
  commutes' c := eq_of_eqOn_ball_diskAlgebra fun z ↦ by
    change ((c • (1 : HardySobolevSpace)).toDiskAlgebra : C(closedBall (0 : ℂ) 1, ℂ))
      ⟨z.val, ball_subset_closedBall z.property⟩ = c
    rw [toDiskAlgebra_apply_of_mem_ball _ z.property, toHardy_smul, toHardy_one,
      TauCeti.HardySpace.diskFunction_smul, TauCeti.HardySpace.diskFunction_hardyBasis,
      pow_zero, mul_one]

@[simp, grind =]
theorem toDiskAlgebraAlgHom_apply (f : HardySobolevSpace) :
    toDiskAlgebraAlgHom f = f.toDiskAlgebra := rfl

/-- `toDiskAlgebra` as a continuous linear map into `Complex.DiskAlgebra`. -/
@[expose]
def toDiskAlgebraCLM : HardySobolevSpace →L[ℂ] DiskAlgebra :=
  LinearMap.mkContinuous toDiskAlgebraAlgHom.toLinearMap (Real.sqrt 5)
    norm_toDiskAlgebra_le_sqrt_five

/-- Continuous injective embedding of `HardySobolevSpace` into
`Complex.HInftyBanachAlg (Metric.ball 0 1)`. -/
@[expose]
def toHInftyAlgHom : HardySobolevSpace →ₐ[ℂ] HInftyBanachAlg (ball (0 : ℂ) 1) :=
  diskAlgebraToHInfty.comp toDiskAlgebraAlgHom

/-- `toHInftyAlgHom` is injective. -/
theorem toHInftyAlgHom_injective : Function.Injective toHInftyAlgHom :=
  diskAlgebraToHInfty_injective.comp toDiskAlgebra_injective

/-- Powers of the coordinate monomial `monomial 1` equal `monomial n`. -/
@[simp]
theorem monomial_one_pow (n : ℕ) : (monomial 1) ^ n = monomial n := by
  refine ext_of_diskFunction_eq fun z hz ↦ ?_
  rw [toHardy_monomial, TauCeti.HardySpace.diskFunction_hardyBasis]
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, toHardy_one, TauCeti.HardySpace.diskFunction_hardyBasis, pow_zero]
  | succ j ih =>
    rw [pow_succ, diskFunction_mul _ _ hz, ih, toHardy_monomial,
      TauCeti.HardySpace.diskFunction_hardyBasis, pow_one, pow_succ]

/-- Polynomials (finite linear combinations of `monomial n`) are dense in `HardySobolevSpace`. -/
theorem dense_span_monomial :
    (Submodule.span ℂ (Set.range monomial)).topologicalClosure = ⊤ := by
  refine top_unique fun f _ ↦ ?_
  let P (N : ℕ) : HardySobolevSpace :=
    ∑ n ∈ Finset.range N, TauCeti.hardyBasis.repr f.toHardy n • monomial n
  have hP_mem (N : ℕ) : P N ∈ Submodule.span ℂ (Set.range monomial) :=
    Submodule.sum_mem _ fun n _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)
  have htend_toHardy : Tendsto (fun N ↦ (P N).toHardy) atTop (𝓝 f.toHardy) := by
    have hlim := (TauCeti.hardyBasis.hasSum_repr f.toHardy).tendsto_sum_nat
    refine hlim.congr fun N ↦ ?_
    change ∑ n ∈ Finset.range N, TauCeti.hardyBasis.repr f.toHardy n • TauCeti.hardyBasis n =
      toHardyCLM (∑ n ∈ Finset.range N, TauCeti.hardyBasis.repr f.toHardy n • monomial n)
    rw [map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [map_smul, toHardyCLM_apply, toHardy_monomial]
  have htend_deriv : Tendsto (fun N ↦ (P (N + 1)).derivHardy) atTop (𝓝 f.derivHardy) := by
    have hlim := (TauCeti.hardyBasis.hasSum_repr f.derivHardy).tendsto_sum_nat
    refine hlim.congr fun N ↦ ?_
    change ∑ k ∈ Finset.range N, TauCeti.hardyBasis.repr f.derivHardy k • TauCeti.hardyBasis k =
      derivCLM (∑ n ∈ Finset.range (N + 1), TauCeti.hardyBasis.repr f.toHardy n • monomial n)
    rw [map_sum, Finset.sum_range_succ', map_smul, derivCLM_apply,
      derivHardy_monomial_zero, smul_zero, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, derivCLM_apply, derivHardy_monomial_succ, smul_smul,
      PaperLib.HardySpace.hardyBasis_repr_deriv_eq f.deriv_eq' k, mul_comm]
  have htend_P : Tendsto (fun N ↦ P (N + 1)) atTop (𝓝 f) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h1 : Tendsto (fun N ↦ ‖(P (N + 1)).toHardy - f.toHardy‖ ^ 2) atTop (𝓝 0) := by
      have := (tendsto_iff_norm_sub_tendsto_zero.mp
        (htend_toHardy.comp (tendsto_add_atTop_nat 1))).pow 2
      simpa using this
    have h2 : Tendsto (fun N ↦ ‖(P (N + 1)).derivHardy - f.derivHardy‖ ^ 2) atTop (𝓝 0) := by
      have := (tendsto_iff_norm_sub_tendsto_zero.mp htend_deriv).pow 2
      simpa using this
    have hsq : Tendsto (fun N ↦ ‖P (N + 1) - f‖ ^ 2) atTop (𝓝 0) := by
      have := h1.add h2
      rw [add_zero] at this
      exact this.congr fun N ↦ (norm_sq_eq (P (N + 1) - f)).symm
    simpa only [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt
  exact (Submodule.isClosed_topologicalClosure _).mem_of_tendsto htend_P
    (Eventually.of_forall fun N ↦ Submodule.le_topologicalClosure _ (hP_mem (N + 1)))

end DiskAlgebraAndMultiplication

/-! ### Section 2: The Closed Subalgebra $\mathcal{S}_0^2(\mathbb{D})$ and Volterra Similarity -/

section ZeroSubspaceAndVolterra

/-- Evaluation at the origin as a continuous `ℂ`-algebra character on `HardySobolevSpace`. -/
@[expose]
def evalZeroAlgHom : HardySobolevSpace →ₐ[ℂ] ℂ where
  toFun f := f.toHardy.diskFunction 0
  map_one' := by rw [toHardy_one, TauCeti.HardySpace.diskFunction_hardyBasis, pow_zero]
  map_mul' f g := diskFunction_mul f g (mem_ball_self zero_lt_one)
  map_zero' := by rw [toHardy_zero, TauCeti.HardySpace.diskFunction_zero]
  map_add' f g := TauCeti.HardySpace.diskFunction_add _ _ (by norm_num : ‖(0 : ℂ)‖ < 1)
  commutes' c := by
    change (c • (1 : HardySobolevSpace)).toHardy.diskFunction 0 = c
    rw [toHardy_smul, toHardy_one, TauCeti.HardySpace.diskFunction_smul,
      TauCeti.HardySpace.diskFunction_hardyBasis, pow_zero, mul_one]

@[simp, grind =]
theorem evalZeroAlgHom_apply (f : HardySobolevSpace) :
    evalZeroAlgHom f = f.toHardy.diskFunction 0 := rfl

/-- Evaluation at the origin is continuous on `HardySobolevSpace`. -/
theorem continuous_evalZeroAlgHom : Continuous evalZeroAlgHom := by
  have h :=
    (TauCeti.HardySpace.diskEvaluation ⟨0, mem_ball_self zero_lt_one⟩).continuous.comp
      toHardyCLM.continuous
  exact h.congr fun f ↦ TauCeti.HardySpace.diskEvaluation_apply _ _

/-- The closed codimension-one ideal $\mathcal{S}_0^2(\mathbb{D}) =
\{f \in \mathcal{S}^2(\mathbb{D}) : f(0) = 0\}$. -/
@[expose]
def zeroSubspace : Submodule ℂ HardySobolevSpace :=
  LinearMap.ker evalZeroAlgHom.toLinearMap

/-- Definitional characterization of `zeroSubspace`. -/
@[simp, grind =]
theorem mem_zeroSubspace_iff {f : HardySobolevSpace} :
    f ∈ zeroSubspace ↔ f.toHardy.diskFunction 0 = 0 :=
  Iff.rfl

/-- `zeroSubspace` equals `RingHom.ker evalZeroAlgHom.toRingHom` as a set. -/
theorem zeroSubspace_eq_ker :
    (zeroSubspace : Set HardySobolevSpace) =
      (RingHom.ker evalZeroAlgHom.toRingHom : Set HardySobolevSpace) :=
  rfl

/-- `zeroSubspace` is closed in `HardySobolevSpace`. -/
theorem isClosed_zeroSubspace : IsClosed (zeroSubspace : Set HardySobolevSpace) := by
  have : (zeroSubspace : Set HardySobolevSpace) = evalZeroAlgHom ⁻¹' {0} := by
    ext f; simp
  rw [this]
  exact isClosed_singleton.preimage continuous_evalZeroAlgHom

/-- `zeroSubspace` is a complete Hilbert space. -/
@[expose]
instance instCompleteSpaceZeroSubspace : CompleteSpace zeroSubspace :=
  isClosed_zeroSubspace.completeSpace_coe

/-- `zeroSubspace` is closed under multiplication by arbitrary elements of `HardySobolevSpace`. -/
theorem mul_mem_zeroSubspace (f : HardySobolevSpace) {g : HardySobolevSpace}
    (hg : g ∈ zeroSubspace) : f * g ∈ zeroSubspace := by
  rw [mem_zeroSubspace_iff] at hg ⊢
  rw [diskFunction_mul f g (mem_ball_self zero_lt_one), hg, mul_zero]

/-- `zeroSubspace` as a non-unital commutative ring (and topological algebra over `ℂ`). -/
instance instNonUnitalCommRingZeroSubspace : NonUnitalCommRing zeroSubspace where
  mul f g := ⟨f.val * g.val, mul_mem_zeroSubspace f.val g.property⟩
  left_distrib a b c := Subtype.ext (mul_add a.val b.val c.val)
  right_distrib a b c := Subtype.ext (add_mul a.val b.val c.val)
  zero_mul a := Subtype.ext (zero_mul a.val)
  mul_zero a := Subtype.ext (mul_zero a.val)
  mul_assoc a b c := Subtype.ext (mul_assoc a.val b.val c.val)
  mul_comm a b := Subtype.ext (mul_comm a.val b.val)

@[simp, grind =]
theorem coe_mul_zeroSubspace (f g : zeroSubspace) :
    ((f * g : zeroSubspace) : HardySobolevSpace) = f.val * g.val := rfl

@[expose]
instance instIsScalarTowerZeroSubspace : IsScalarTower ℂ zeroSubspace zeroSubspace where
  smul_assoc c f g := Subtype.ext (smul_mul_assoc c f.val g.val)

@[expose]
instance instSMulCommClassZeroSubspace : SMulCommClass ℂ zeroSubspace zeroSubspace where
  smul_comm c f g := Subtype.ext (mul_smul_comm c f.val g.val).symm

@[expose]
instance instContinuousMulZeroSubspace : ContinuousMul zeroSubspace where
  continuous_mul :=
    continuous_induced_rng.mpr
      ((continuous_subtypeVal.comp continuous_fst).mul
        (continuous_subtypeVal.comp continuous_snd))

/-- Direct sum decomposition $\mathcal{S}^2(\mathbb{D}) = \mathbb{C}\cdot 1 \oplus
\mathcal{S}_0^2(\mathbb{D})$. -/
theorem isCompl_span_one_zeroSubspace :
    IsCompl (Submodule.span ℂ ({(1 : HardySobolevSpace)} : Set HardySobolevSpace))
      zeroSubspace := by
  rw [isCompl_iff]
  constructor
  · rw [disjoint_iff, eq_bot_iff]
    intro f ⟨hf1, hf0⟩
    change f ∈ Submodule.span ℂ ({(1 : HardySobolevSpace)} : Set HardySobolevSpace) at hf1
    rw [Submodule.mem_span_singleton] at hf1
    rcases hf1 with ⟨c, rfl⟩
    change c • (1 : HardySobolevSpace) ∈ zeroSubspace at hf0
    rw [mem_zeroSubspace_iff, toHardy_smul, toHardy_one, TauCeti.HardySpace.diskFunction_smul,
      TauCeti.HardySpace.diskFunction_hardyBasis, pow_zero, mul_one] at hf0
    simp [hf0]
  · rw [codisjoint_iff]
    refine top_unique fun f _ ↦ ?_
    have hdecomp : f = (f.toHardy.diskFunction 0 • (1 : HardySobolevSpace)) +
        (f - f.toHardy.diskFunction 0 • (1 : HardySobolevSpace)) := by abel
    rw [hdecomp]
    refine Submodule.add_mem_sup
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton 1))) ?_
    rw [mem_zeroSubspace_iff, toHardy_sub, toHardy_smul, toHardy_one,
      TauCeti.HardySpace.diskFunction_sub _ _ (by norm_num : ‖(0 : ℂ)‖ < 1),
      TauCeti.HardySpace.diskFunction_smul, TauCeti.HardySpace.diskFunction_hardyBasis,
      pow_zero, mul_one, sub_self]

/-- The coordinate element $z \in \mathcal{S}_0^2(\mathbb{D})$. -/
@[expose]
def coordZero : zeroSubspace :=
  ⟨monomial 1, by
    rw [mem_zeroSubspace_iff, toHardy_monomial, TauCeti.HardySpace.diskFunction_hardyBasis,
      pow_one]⟩

@[simp, grind =]
theorem coe_coordZero : (coordZero : HardySobolevSpace) = monomial 1 := rfl

/-- Positive powers of `coordZero` in `zeroSubspace` are `monomial n` (`n ≥ 1`). -/
theorem coe_coordZero_pnatPow (n : ℕ+) :
    ((NonUnitalAlgebra.pnatPow coordZero n : zeroSubspace) : HardySobolevSpace) =
      monomial (n : ℕ) := by
  induction n using PNat.recOn with
  | one => rw [NonUnitalAlgebra.pnatPow_one, coe_coordZero]; rfl
  | succ k ih =>
    rw [NonUnitalAlgebra.pnatPow_succ, coe_mul_zeroSubspace, coe_coordZero, ih,
      ← monomial_one_pow (k : ℕ), ← pow_succ', monomial_one_pow]
    rfl

/-- `zeroSubspace` is the closed linear span of `{z^n : n ≥ 1}`, i.e., `coordZero` is cyclic in
`zeroSubspace`. -/
theorem isCyclicElement_coordZero :
    NonUnitalAlgebra.IsCyclicElement ℂ coordZero := by
  rw [NonUnitalAlgebra.isCyclicElement_iff_dense_span_pnatPow, dense_iff_closure_eq,
    eq_univ_iff_forall]
  intro f
  have hcl : f.val ∈ closure (Submodule.span ℂ (Set.range monomial) : Set HardySobolevSpace) := by
    change f.val ∈ (Submodule.span ℂ (Set.range monomial)).topologicalClosure
    rw [dense_span_monomial]; trivial
  rw [Metric.mem_closure_iff] at hcl ⊢
  intro ε hε
  obtain ⟨p, hp_span, hdist⟩ := hcl (ε / 2) (by positivity)
  let p₀ : HardySobolevSpace := p - p.toHardy.diskFunction 0 • (1 : HardySobolevSpace)
  have hp₀_zero : p₀ ∈ zeroSubspace := by
    rw [mem_zeroSubspace_iff, toHardy_sub, toHardy_smul, toHardy_one,
      TauCeti.HardySpace.diskFunction_sub _ _ (by norm_num : ‖(0 : ℂ)‖ < 1),
      TauCeti.HardySpace.diskFunction_smul, TauCeti.HardySpace.diskFunction_hardyBasis,
      pow_zero, mul_one, sub_self]
  have hval_le : ‖p.toHardy.diskFunction 0‖ ≤ ‖f.val - p‖ := by
    have hf0 : f.val.toHardy.diskFunction 0 = 0 := f.property
    have hdiff : ‖(f.val - p).toHardy.diskFunction 0‖ ≤ ‖f.val - p‖ := by
      calc ‖(f.val - p).toHardy.diskFunction 0‖
          ≤ ‖(f.val - p).toHardy‖ := by
            rw [TauCeti.HardySpace.diskFunction_apply_zero]
            exact (f.val - p).toHardy.norm_fourierCoeff_le 0
        _ ≤ ‖f.val - p‖ := norm_toHardy_le _
    rw [toHardy_sub, TauCeti.HardySpace.diskFunction_sub _ _ (by norm_num : ‖(0 : ℂ)‖ < 1),
      hf0, zero_sub, norm_neg] at hdiff
    exact hdiff
  have hp₀_span : (⟨p₀, hp₀_zero⟩ : zeroSubspace) ∈
      Submodule.span ℂ (Set.range fun n : ℕ+ ↦ NonUnitalAlgebra.pnatPow coordZero n) := by
    have hmap : ∀ q ∈ Submodule.span ℂ (Set.range monomial),
        (⟨q - q.toHardy.diskFunction 0 • (1 : HardySobolevSpace), by
          rw [mem_zeroSubspace_iff, toHardy_sub, toHardy_smul, toHardy_one,
            TauCeti.HardySpace.diskFunction_sub _ _ (by norm_num : ‖(0 : ℂ)‖ < 1),
            TauCeti.HardySpace.diskFunction_smul, TauCeti.HardySpace.diskFunction_hardyBasis,
            pow_zero, mul_one, sub_self]⟩ : zeroSubspace) ∈
        Submodule.span ℂ (Set.range fun n : ℕ+ ↦ NonUnitalAlgebra.pnatPow coordZero n) := by
      intro q hq
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hq
      · rintro _ ⟨n, rfl⟩
        cases n with
        | zero =>
          have hm0 : (monomial 0).toHardy.diskFunction 0 = 1 := by
            rw [toHardy_monomial, TauCeti.HardySpace.diskFunction_hardyBasis, pow_zero]
          have h0 : (⟨monomial 0 - (monomial 0).toHardy.diskFunction 0 • (1 : HardySobolevSpace),
              by
                rw [mem_zeroSubspace_iff, hm0, one_smul]
                change (monomial 0 - monomial 0).toHardy.diskFunction 0 = 0
                rw [sub_self, toHardy_zero, TauCeti.HardySpace.diskFunction_zero]⟩ :
              zeroSubspace) = 0 := by
            apply Subtype.ext
            change monomial 0 - (monomial 0).toHardy.diskFunction 0 • monomial 0 = 0
            rw [hm0, one_smul, sub_self]
          rw [h0]; exact Submodule.zero_mem _
        | succ k =>
          let k1 : ℕ+ := ⟨k + 1, Nat.succ_pos k⟩
          have hmk : (monomial (k + 1)).toHardy.diskFunction 0 = 0 := by
            rw [toHardy_monomial, TauCeti.HardySpace.diskFunction_hardyBasis,
              zero_pow (Nat.succ_ne_zero k)]
          have heq : (⟨monomial (k + 1) -
              (monomial (k + 1)).toHardy.diskFunction 0 • (1 : HardySobolevSpace), by
                rw [mem_zeroSubspace_iff, hmk, zero_smul, sub_zero, hmk]⟩ :
              zeroSubspace) = NonUnitalAlgebra.pnatPow coordZero k1 := by
            apply Subtype.ext
            rw [coe_coordZero_pnatPow k1]
            change monomial (k + 1) - (monomial (k + 1)).toHardy.diskFunction 0 • (1 :
              HardySobolevSpace) = monomial (k + 1)
            rw [hmk, zero_smul, sub_zero]
          rw [heq]
          exact Submodule.subset_span ⟨k1, rfl⟩
      · convert Submodule.zero_mem _ using 1
        apply Subtype.ext
        change (0 : HardySobolevSpace) - (0 : HardySobolevSpace).toHardy.diskFunction 0 • 1 = 0
        rw [toHardy_zero, TauCeti.HardySpace.diskFunction_zero, zero_smul, sub_zero]
      · intro u v _ _ hu hv
        convert Submodule.add_mem _ hu hv using 1
        apply Subtype.ext
        change u + v - (u + v).toHardy.diskFunction 0 • (1 : HardySobolevSpace) =
          (u - u.toHardy.diskFunction 0 • 1) + (v - v.toHardy.diskFunction 0 • 1)
        rw [toHardy_add, TauCeti.HardySpace.diskFunction_add _ _ (by norm_num : ‖(0 : ℂ)‖ < 1),
          add_smul]
        abel
      · intro c u _ hu
        convert Submodule.smul_mem _ c hu using 1
        apply Subtype.ext
        change c • u - (c • u).toHardy.diskFunction 0 • (1 : HardySobolevSpace) =
          c • (u - u.toHardy.diskFunction 0 • 1)
        rw [toHardy_smul, TauCeti.HardySpace.diskFunction_smul, smul_sub, smul_smul]
    exact hmap p hp_span
  refine ⟨⟨p₀, hp₀_zero⟩, hp₀_span, ?_⟩
  rw [dist_eq_norm] at hdist ⊢
  change ‖f.val - p₀‖ < ε
  have h1 : ‖(1 : HardySobolevSpace)‖ = 1 := by
    have hsq : ‖(1 : HardySobolevSpace)‖ ^ 2 = 1 := by
      change ‖monomial 0‖ ^ 2 = 1
      simpa using norm_monomial_sq 0
    nlinarith [norm_nonneg (1 : HardySobolevSpace)]
  have hsplit : f.val - p₀ = (f.val - p) + p.toHardy.diskFunction 0 • (1 : HardySobolevSpace) := by
    dsimp [p₀]; abel
  rw [hsplit]
  calc ‖(f.val - p) + p.toHardy.diskFunction 0 • (1 : HardySobolevSpace)‖
      ≤ ‖f.val - p‖ + ‖p.toHardy.diskFunction 0 • (1 : HardySobolevSpace)‖ := norm_add_le _ _
    _ = ‖f.val - p‖ + ‖p.toHardy.diskFunction 0‖ := by rw [norm_smul, h1, mul_one]
    _ ≤ ‖f.val - p‖ + ‖f.val - p‖ := add_le_add_right hval_le _
    _ < ε / 2 + ε / 2 := add_lt_add hdist hdist
    _ = ε := add_halves ε

/-- Bounded linear isomorphism $\mathcal{V} : H^2(\mathbb{D}) \xrightarrow{\sim}
\mathcal{S}_0^2(\mathbb{D})$ given by the complex Volterra operator, with inverse $D$. -/
@[expose]
def volterraEquiv : TauCeti.HardySpace ≃L[ℂ] zeroSubspace :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (LinearMap.mkContinuous
      { toFun := fun f ↦ ⟨ofZeroDeriv 0 f, by
          rw [mem_zeroSubspace_iff, ofZeroDeriv_diskFunction_zero]⟩
        map_add' := fun f g ↦ Subtype.ext <| ext_of_eval_zero_derivHardy
          (by
            change (ofZeroDeriv 0 (f + g)).toHardy.diskFunction 0 =
              (ofZeroDeriv 0 f + ofZeroDeriv 0 g).toHardy.diskFunction 0
            rw [ofZeroDeriv_diskFunction_zero, toHardy_add,
              TauCeti.HardySpace.diskFunction_add _ _ (by norm_num : ‖(0 : ℂ)‖ < 1),
              ofZeroDeriv_diskFunction_zero, ofZeroDeriv_diskFunction_zero, add_zero])
          (by simp)
        map_smul' := fun c f ↦ Subtype.ext <| ext_of_eval_zero_derivHardy
          (by
            change (ofZeroDeriv 0 (c • f)).toHardy.diskFunction 0 =
              (c • ofZeroDeriv 0 f).toHardy.diskFunction 0
            rw [ofZeroDeriv_diskFunction_zero, toHardy_smul,
              TauCeti.HardySpace.diskFunction_smul, ofZeroDeriv_diskFunction_zero, mul_zero])
          (by simp) }
      2 fun f ↦ by
        change ‖ofZeroDeriv 0 f‖ ≤ 2 * ‖f‖
        have hsq : ‖ofZeroDeriv 0 f‖ ^ 2 ≤ (2 * ‖f‖) ^ 2 := by
          rw [norm_sq_eq, ofZeroDeriv_toHardy, zero_smul, zero_add, ofZeroDeriv_derivHardy]
          have hV := PaperLib.HardySpace.norm_volterraOp_apply_le f
          nlinarith [norm_nonneg (PaperLib.HardySpace.volterraOp f), norm_nonneg f]
        exact le_of_sq_le_sq hsq (by positivity))
    (derivCLM.comp (Submodule.subtypeL zeroSubspace))
    (ContinuousLinearMap.ext fun g ↦ Subtype.ext <| ext_of_eval_zero_derivHardy
      (by
        change (ofZeroDeriv 0 g.val.derivHardy).toHardy.diskFunction 0 =
            g.val.toHardy.diskFunction 0
        rw [ofZeroDeriv_diskFunction_zero]
        exact (mem_zeroSubspace_iff.mp g.property).symm)
      rfl)
    (ContinuousLinearMap.ext fun _ ↦ rfl)

@[simp, grind =]
theorem volterraEquiv_apply_toHardy (f : TauCeti.HardySpace) :
    (volterraEquiv f : HardySobolevSpace).toHardy = PaperLib.HardySpace.volterraOp f := by
  change (ofZeroDeriv 0 f).toHardy = _
  rw [ofZeroDeriv_toHardy, zero_smul, zero_add]

@[simp, grind =]
theorem volterraEquiv_apply_derivHardy (f : TauCeti.HardySpace) :
    (volterraEquiv f : HardySobolevSpace).derivHardy = f := rfl

@[simp, grind =]
theorem volterraEquiv_symm_apply (g : zeroSubspace) :
    volterraEquiv.symm g = g.val.derivHardy := rfl

/-- The multiplication-by-$z$ continuous linear operator $M_z$ on $\mathcal{S}_0^2(\mathbb{D})$. -/
@[expose]
def mulCoordZeroCLM : zeroSubspace →L[ℂ] zeroSubspace :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ coordZero * g
      map_add' := fun g h ↦ mul_add coordZero g h
      map_smul' := fun c g ↦ by simp [mul_smul_comm] }
    (5 * ‖(coordZero : HardySobolevSpace)‖) fun g ↦
      norm_mul_le (coordZero : HardySobolevSpace) g.val

@[simp, grind =]
theorem mulCoordZeroCLM_apply (g : zeroSubspace) :
    mulCoordZeroCLM g = coordZero * g := rfl

/-- **Shift-plus-Volterra similarity theorem**: the complex Volterra isomorphism
`volterraEquiv : H^2(𝔻) ≃L[ℂ] S_0^2(𝔻)` intertwines `T = hardyShift + volterraOp` on
`TauCeti.HardySpace` with `mulCoordZeroCLM` ($M_z$) on `zeroSubspace`:
`volterraEquiv ((hardyShift + volterraOp) f) = mulCoordZeroCLM (volterraEquiv f)`. -/
theorem volterraEquiv_shift_add_volterra (f : TauCeti.HardySpace) :
    volterraEquiv ((TauCeti.hardyShift + PaperLib.HardySpace.volterraOp) f) =
      mulCoordZeroCLM (volterraEquiv f) := by
  apply Subtype.ext
  apply ext_of_eval_zero_derivHardy
  · rw [mem_zeroSubspace_iff.mp (volterraEquiv _).property,
      mem_zeroSubspace_iff.mp (mulCoordZeroCLM _).property]
  · rw [volterraEquiv_apply_derivHardy, mulCoordZeroCLM_apply, coe_mul_zeroSubspace, coe_coordZero]
    refine sub_eq_zero.mp ?_
    rw [← TauCeti.HardySpace.eqOn_diskFunction_zero_iff]
    intro z hz
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    rw [TauCeti.HardySpace.diskFunction_sub _ _ hz1]
    change (TauCeti.hardyShift f + PaperLib.HardySpace.volterraOp f).diskFunction z -
      (monomial 1 * (volterraEquiv f : HardySobolevSpace)).derivHardy.diskFunction z = 0
    have hterm1 :
        (TauCeti.toeplitz (volterraEquiv f : HardySobolevSpace).toHardyMultiplier
          (monomial 1).derivHardy).diskFunction z =
        (PaperLib.HardySpace.volterraOp f).diskFunction z := by
      rw [TauCeti.diskFunction_toeplitz_apply (toHardyMultiplier_mem _) _ hz1,
        toeplitz_toHardyMultiplier_zero, volterraEquiv_apply_toHardy,
        derivHardy_monomial_succ 0, show ((0 + 1 : ℕ) : ℂ) = 1 by norm_num, one_smul,
        TauCeti.HardySpace.diskFunction_hardyBasis, pow_zero, mul_one]
    have hterm2 :
        (TauCeti.toeplitz (monomial 1).toHardyMultiplier
          (volterraEquiv f : HardySobolevSpace).derivHardy).diskFunction z =
        z * f.diskFunction z := by
      rw [TauCeti.diskFunction_toeplitz_apply (toHardyMultiplier_mem _) _ hz1,
        toeplitz_toHardyMultiplier_zero, toHardy_monomial, volterraEquiv_apply_derivHardy,
        TauCeti.HardySpace.diskFunction_hardyBasis, pow_one]
    rw [TauCeti.HardySpace.diskFunction_add _ _ hz1, TauCeti.diskFunction_hardyShift f hz1,
      derivHardy_mul, TauCeti.HardySpace.diskFunction_add _ _ hz1, hterm1, hterm2]
    ring

end ZeroSubspaceAndVolterra

end PaperLib.Complex.HardySobolevSpace
