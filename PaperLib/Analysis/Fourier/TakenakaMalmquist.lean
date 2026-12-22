/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.HardySpace.Beurling
public import TauCeti.Analysis.Complex.Conformal.PseudoHyperbolic

/-!
# The Takenaka–Malmquist Orthonormal System and Finite Blaschke Model Spaces

This module develops scalar and finite Blaschke products on the disc and circle, the boundary
realization of the Szegő kernel via the Cauchy-denominator multiplier `(1 - w̄ z)⁻¹`, Blaschke
zero removal on `TauCeti.HardySpace`, the Takenaka–Malmquist orthonormal system associated with an
arbitrary finite pole tuple `a : Fin n → Metric.ball (0 : ℂ) 1` (allowing repeated poles),
continuity in the poles, and the canonical orthogonal complement, quotient, and Szegő projection
theory of the Takenaka–Malmquist model space `takenakaMalmquistSpan a`.

## Main declarations

* `TauCeti.blaschkeFactorDisk`, `TauCeti.blaschkeFactorCircle`, `TauCeti.blaschkeFactorLp`:
  scalar Blaschke factors on `ℂ`, `C(UnitAddCircle, ℂ)`, and `L∞(UnitAddCircle)`.
* `TauCeti.finiteBlaschkeDisk`, `TauCeti.finiteBlaschkeLp`: finite Blaschke products of a tuple
  `a : Fin n → Metric.ball (0 : ℂ) 1` on `ℂ` and `L∞(UnitAddCircle)`.
* `TauCeti.invOneSubConjMulCircle`, `TauCeti.invOneSubConjMulLp`: Szegő Cauchy-denominator
  multipliers realizing `HardySpace.reproducingKernel` on the circle.
* `TauCeti.takenakaMalmquist`, `TauCeti.takenakaMalmquistCircle`: the Takenaka–Malmquist system
  in `HardySpace` and its continuous circle representative, with
  `TauCeti.continuous_takenakaMalmquist` and unconditional `TauCeti.orthonormal_takenakaMalmquist`.
* `TauCeti.takenakaMalmquistSpan`: the finite-dimensional closed model space spanned by
  `takenakaMalmquist a`, with `TauCeti.orthogonal_takenakaMalmquistSpan_eq_range`,
  permutation invariance, canonical quotient, Szegő projection formulas, and separation witnesses.

## References

* Tao Qian, Yan-Bo Wang, *Pseudo-hyperbolic distance and n-best rational approximation in H^2
  space*, arXiv:2012.06184 (2020) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Submodule Topology
open scoped ENNReal InnerProductSpace

namespace TauCeti

/-! ### Private radial and Toeplitz helpers -/

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)

private abbrev L2T := Lp ℂ 2 μT

private abbrev LinfT := Lp ℂ ∞ μT

private abbrev toC (t : UnitAddCircle) : ℂ := (AddCircle.toCircle t : ℂ)

private def radialSeq (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 2)

private lemma radialSeq_pos (n : ℕ) : 0 < radialSeq n := by
  have hle : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  rw [radialSeq]
  linarith

private lemma radialSeq_lt_one (n : ℕ) : radialSeq n < 1 :=
  sub_lt_self 1 (by positivity)

private lemma tendsto_radialSeq : Tendsto radialSeq atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (tendsto_add_atTop_nat 1)).congr fun n ↦ by
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
      ring
  change Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1)
  simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h1

private lemma mem_hardyMultiplierAlgebra_and_diskFunction_of_continuousOn
    {F : ℂ → ℂ} (hFc : ContinuousOn F (Metric.closedBall 0 1))
    (hFd : DifferentiableOn ℂ F (Metric.ball 0 1))
    {M : ℝ} (hM : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖F w‖ ≤ M)
    {a : LinfT}
    (hae : (a : UnitAddCircle → ℂ) =ᵐ[μT] fun t ↦ F (toC t)) :
    a ∈ hardyMultiplierAlgebra ∧
      ∀ w ∈ Metric.ball (0 : ℂ) 1, (toeplitz a (hardyBasis 0)).diskFunction w = F w := by
  refine mem_hardyMultiplierAlgebra_and_diskFunction_eq_of_tendsto_ae hFd hM
    radialSeq_pos radialSeq_lt_one tendsto_radialSeq ?_
  filter_upwards [hae] with t ht
  have hct : ContinuousWithinAt F (Metric.closedBall 0 1) (toC t) :=
    hFc (toC t) (mem_closedBall_zero_iff.mpr (Circle.norm_coe _).le)
  have hlim : Tendsto (fun n ↦ (radialSeq n : ℂ) * toC t) atTop (𝓝 (toC t)) := by
    have h := (Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_radialSeq).mul
      (tendsto_const_nhds (x := toC t))
    simpa only [Function.comp_apply, Complex.ofReal_one, one_mul] using h
  have hmem : ∀ n, (radialSeq n : ℂ) * toC t ∈ Metric.closedBall (0 : ℂ) 1 := fun n ↦ by
    rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one,
      Complex.norm_of_nonneg (radialSeq_pos n).le]
    exact (radialSeq_lt_one n).le
  have hlim' := hct.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    hlim (Eventually.of_forall hmem))
  rw [ht]
  exact hlim'

private lemma toeplitz_one_eq_id :
    toeplitz (1 : LinfT) = ContinuousLinearMap.id ℂ HardySpace := by
  rw [show (1 : LinfT) = algebraMap ℂ LinfT 1 from (map_one (algebraMap ℂ LinfT)).symm,
    toeplitz_algebraMap, one_smul]

private lemma toeplitz_mul_analytic {a b : LinfT} (hb : b ∈ hardyMultiplierAlgebra)
    (f : HardySpace) : toeplitz (a * b) f = toeplitz a (toeplitz b f) := by
  rw [← ContinuousLinearMap.comp_apply,
    toeplitz_comp_of_analytic a b ((mem_hardyMultiplierAlgebra_iff b).mp hb)]

private lemma inner_toeplitz_eq_of_isInnerMultiplier {θ : LinfT} (hθ : IsInnerMultiplier θ)
    (x y : HardySpace) : ⟪toeplitz θ x, toeplitz θ y⟫_ℂ = ⟪x, y⟫_ℂ :=
  ({ toLinearMap := (toeplitz θ).toLinearMap
     norm_map' := norm_toeplitz_apply_eq_of_isInnerMultiplier hθ } :
    HardySpace →ₗᵢ[ℂ] HardySpace).inner_map_map x y

private lemma coe_toeplitz_toLp_hardyBasis_zero {c : C(UnitAddCircle, ℂ)}
    (hc : ContinuousMap.toLp (E := ℂ) ∞ μT ℂ c ∈ hardyMultiplierAlgebra) :
    ((toeplitz (ContinuousMap.toLp (E := ℂ) ∞ μT ℂ c) (hardyBasis 0) : HardySpace) : L2T) =
      ContinuousMap.toLp (E := ℂ) 2 μT ℂ c := by
  apply Lp.ext
  rw [coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hc]
  filter_upwards [Lp.multiplicationOperator_ae (ContinuousMap.toLp (E := ℂ) ∞ μT ℂ c)
      ((hardyBasis 0 : HardySpace) : L2T),
    ContinuousMap.coeFn_toLp (E := ℂ) (p := ∞) (𝕜 := ℂ) μT c,
    ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (𝕜 := ℂ) μT c,
    AddCircle.coeFn_fourierLp (T := 1) 2 0] with t hm hinf h2 h0
  rw [hm, hinf, h2, coe_hardyBasis, AddCircle.coe_fourierBasis, Nat.cast_zero, h0,
      AddCircle.fourier_zero,
    smul_eq_mul, mul_one]

/-! ### Scalar and finite Blaschke factors and products -/

section BlaschkeFactors

/-- The scalar Blaschke factor $b_a(z) = (z - a) / (1 - \bar{a} z)$ on $\mathbb{C}$. -/
def blaschkeFactorDisk (a z : ℂ) : ℂ :=
  (z - a) / (1 - starRingEnd ℂ a * z)

/-- Defining formula for `TauCeti.blaschkeFactorDisk`. -/
theorem blaschkeFactorDisk_def (a z : ℂ) :
    blaschkeFactorDisk a z = (z - a) / (1 - starRingEnd ℂ a * z) := by
  rfl

/-- Evaluating `blaschkeFactorDisk` with pole `0` gives the identity function. -/
@[simp, grind =]
theorem blaschkeFactorDisk_zero (z : ℂ) : blaschkeFactorDisk 0 z = z := by
  simp [blaschkeFactorDisk_def]

/-- Every scalar Blaschke factor vanishes at its pole. -/
@[simp]
theorem blaschkeFactorDisk_self (a : ℂ) : blaschkeFactorDisk a a = 0 := by
  simp [blaschkeFactorDisk_def]

/-- Evaluating `blaschkeFactorDisk a` at `0` gives `-a`. -/
@[simp, grind =]
theorem blaschkeFactorDisk_apply_zero (a : ℂ) : blaschkeFactorDisk a 0 = -a := by
  simp [blaschkeFactorDisk_def]

/-- The modulus of `blaschkeFactorDisk a z` is the pseudo-hyperbolic expression
`pseudoHyperbolicExpr z a`. -/
theorem norm_blaschkeFactorDisk_eq_pseudoHyperbolicExpr (a z : ℂ) :
    ‖blaschkeFactorDisk a z‖ = pseudoHyperbolicExpr z a := by
  rw [blaschkeFactorDisk_def, pseudoHyperbolicExpr_def]

private theorem norm_blaschkeFactorDisk_le_one_of_le_one {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    ‖blaschkeFactorDisk a z‖ ≤ 1 := by
  rw [blaschkeFactorDisk_def, norm_div,
    div_le_one (norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hz ha),
    ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have hdef := norm_sq_one_sub_conj_mul_sub_norm_sq_sub z a
  have h1 : 0 ≤ 1 - ‖z‖ ^ 2 := sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) hz)
  have h2 : 0 ≤ 1 - ‖a‖ ^ 2 := (one_sub_sq_norm_pos_of_norm_lt_one ha).le
  nlinarith [mul_nonneg h1 h2]

/-- A scalar Blaschke factor with pole in the open unit disc has modulus `1` on the unit
circle. -/
theorem norm_blaschkeFactorDisk_eq_one {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ = 1) :
    ‖blaschkeFactorDisk a z‖ = 1 := by
  rw [blaschkeFactorDisk_def, norm_div,
    div_eq_one_iff_eq (norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hz.le ha).ne']
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have hdef := norm_sq_one_sub_conj_mul_sub_norm_sq_sub z a
  rw [hz, one_pow, sub_self, zero_mul, sub_eq_zero] at hdef
  exact hdef.symm

/-- A scalar Blaschke factor with pole in the open unit disc maps the open unit disc into
itself. -/
theorem norm_blaschkeFactorDisk_lt_one {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    ‖blaschkeFactorDisk a z‖ < 1 := by
  rw [norm_blaschkeFactorDisk_eq_pseudoHyperbolicExpr]
  exact pseudoHyperbolicExpr_lt_one_of_norm_lt_one hz ha

/-- A scalar Blaschke factor with pole in the open unit disc is complex-analytic on an open
neighborhood of the closed unit disc. -/
theorem analyticOnNhd_blaschkeFactorDisk_closedBall {a : ℂ} (ha : ‖a‖ < 1) :
    AnalyticOnNhd ℂ (blaschkeFactorDisk a) (Metric.closedBall 0 1) := by
  intro z hz
  change AnalyticAt ℂ (fun w ↦ (w - a) / (1 - starRingEnd ℂ a * w)) z
  refine (analyticAt_id.sub analyticAt_const).div
    (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) ?_
  exact one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
    (mem_closedBall_zero_iff.mp hz) ha

/-- The continuous boundary restriction $t \mapsto b_a(e^{2\pi i t})$ of a scalar Blaschke
factor with pole $a \in B(0, 1)$. -/
def blaschkeFactorCircle (a : Metric.ball (0 : ℂ) 1) : C(UnitAddCircle, ℂ) where
  toFun t := blaschkeFactorDisk (a : ℂ) (AddCircle.toCircle t : ℂ)
  continuous_toFun := by
    have ha : ‖(a : ℂ)‖ < 1 := mem_ball_zero_iff.mp a.property
    have hcont : Continuous (fun t : UnitAddCircle ↦ (AddCircle.toCircle t : ℂ)) :=
      continuous_subtypeVal.comp AddCircle.continuous_toCircle
    refine (analyticOnNhd_blaschkeFactorDisk_closedBall ha).continuousOn.comp_continuous
      hcont fun t ↦ mem_closedBall_zero_iff.mpr (Circle.norm_coe _).le

/-- Defining formula for `TauCeti.blaschkeFactorCircle`. -/
theorem blaschkeFactorCircle_def (a : Metric.ball (0 : ℂ) 1) :
    (blaschkeFactorCircle a : UnitAddCircle → ℂ) =
      fun t ↦ blaschkeFactorDisk (a : ℂ) (AddCircle.toCircle t : ℂ) := by
  rfl

/-- Pointwise evaluation of `TauCeti.blaschkeFactorCircle`. -/
@[simp, grind =]
theorem blaschkeFactorCircle_apply (a : Metric.ball (0 : ℂ) 1) (t : UnitAddCircle) :
    blaschkeFactorCircle a t = blaschkeFactorDisk (a : ℂ) (AddCircle.toCircle t : ℂ) := by
  rfl

/-- At pole `0`, `blaschkeFactorCircle 0` equals the first Fourier character `fourier 1`. -/
@[simp]
theorem blaschkeFactorCircle_zero : blaschkeFactorCircle 0 = AddCircle.fourier (T := 1) 1 := by
  ext t
  simp [blaschkeFactorCircle_apply, AddCircle.fourier_apply]

/-- Every scalar Blaschke factor has modulus `1` everywhere on the circle. -/
theorem norm_blaschkeFactorCircle_apply (a : Metric.ball (0 : ℂ) 1) (t : UnitAddCircle) :
    ‖blaschkeFactorCircle a t‖ = 1 := by
  rw [blaschkeFactorCircle_apply]
  exact norm_blaschkeFactorDisk_eq_one (mem_ball_zero_iff.mp a.property) (Circle.norm_coe _)

/-- The scalar Blaschke factor as an essentially bounded circle symbol in `L∞`. -/
def blaschkeFactorLp (a : Metric.ball (0 : ℂ) 1) :
    Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)) :=
  ContinuousMap.toLp (E := ℂ) ∞ AddCircle.haarAddCircle ℂ (blaschkeFactorCircle a)

/-- Defining formula for `TauCeti.blaschkeFactorLp`. -/
theorem blaschkeFactorLp_def (a : Metric.ball (0 : ℂ) 1) :
    blaschkeFactorLp a =
      ContinuousMap.toLp (E := ℂ) ∞ AddCircle.haarAddCircle ℂ (blaschkeFactorCircle a) := by
  rfl

/-- Almost-everywhere evaluation of `TauCeti.blaschkeFactorLp`. -/
theorem coeFn_blaschkeFactorLp (a : Metric.ball (0 : ℂ) 1) :
    (blaschkeFactorLp a : UnitAddCircle → ℂ) =ᵐ[AddCircle.haarAddCircle]
      blaschkeFactorCircle a := by
  rw [blaschkeFactorLp_def]
  exact ContinuousMap.coeFn_toLp AddCircle.haarAddCircle (blaschkeFactorCircle a)

private lemma blaschkeFactorLp_spec (a : Metric.ball (0 : ℂ) 1) :
    blaschkeFactorLp a ∈ hardyMultiplierAlgebra ∧
      ∀ w ∈ Metric.ball (0 : ℂ) 1,
        (toeplitz (blaschkeFactorLp a) (hardyBasis 0)).diskFunction w =
          blaschkeFactorDisk (a : ℂ) w := by
  have ha : ‖(a : ℂ)‖ < 1 := mem_ball_zero_iff.mp a.property
  have hAn := analyticOnNhd_blaschkeFactorDisk_closedBall ha
  exact mem_hardyMultiplierAlgebra_and_diskFunction_of_continuousOn hAn.continuousOn
    (hAn.differentiableOn.mono Metric.ball_subset_closedBall)
    (fun w hw ↦ (norm_blaschkeFactorDisk_lt_one ha (mem_ball_zero_iff.mp hw)).le)
    (coeFn_blaschkeFactorLp a)

/-- Every scalar Blaschke factor with pole in `B(0, 1)` is an inner multiplier. -/
theorem isInnerMultiplier_blaschkeFactorLp (a : Metric.ball (0 : ℂ) 1) :
    IsInnerMultiplier (blaschkeFactorLp a) := by
  rw [isInnerMultiplier_iff]
  refine ⟨(blaschkeFactorLp_spec a).1, ?_⟩
  filter_upwards [coeFn_blaschkeFactorLp a] with t ht
  rw [ht, norm_blaschkeFactorCircle_apply]

/-- Multiplying a Hardy function by `blaschkeFactorLp a` multiplies its disc function by
`blaschkeFactorDisk (a : ℂ)`. -/
theorem diskFunction_toeplitz_blaschkeFactorLp (a : Metric.ball (0 : ℂ) 1) (f : HardySpace)
    {w : ℂ} (hw : ‖w‖ < 1) :
    (toeplitz (blaschkeFactorLp a) f).diskFunction w =
      blaschkeFactorDisk (a : ℂ) w * f.diskFunction w := by
  have hspec := blaschkeFactorLp_spec a
  rw [diskFunction_toeplitz_apply hspec.1 f hw, hspec.2 w (mem_ball_zero_iff.mpr hw)]

/-- At pole `0`, `blaschkeFactorLp 0` equals the `L∞` Fourier mode `fourierLp ∞ 1`. -/
@[simp]
theorem blaschkeFactorLp_zero : blaschkeFactorLp 0 = AddCircle.fourierLp (T := 1) ∞ 1 := by
  rw [blaschkeFactorLp_def, blaschkeFactorCircle_zero]

/-- The finite Blaschke product $\prod_{j < n} b_{a_j}(z)$ on $\mathbb{C}$ associated with a
tuple $a : \mathrm{Fin}\,n \to B(0, 1)$. -/
def finiteBlaschkeDisk {n : ℕ} (a : Fin n → Metric.ball (0 : ℂ) 1) (z : ℂ) : ℂ :=
  ∏ j : Fin n, blaschkeFactorDisk (a j : ℂ) z

/-- Defining formula for `TauCeti.finiteBlaschkeDisk`. -/
theorem finiteBlaschkeDisk_def {n : ℕ} (a : Fin n → Metric.ball (0 : ℂ) 1) (z : ℂ) :
    finiteBlaschkeDisk a z = ∏ j : Fin n, blaschkeFactorDisk (a j : ℂ) z := by
  rfl

/-- The finite Blaschke product of an empty tuple equals `1` on `ℂ`. -/
@[simp, grind =]
theorem finiteBlaschkeDisk_zero (a : Fin 0 → Metric.ball (0 : ℂ) 1) (z : ℂ) :
    finiteBlaschkeDisk a z = 1 := by
  simp [finiteBlaschkeDisk_def]

/-- Appending a pole to the right multiplies `finiteBlaschkeDisk` by its Blaschke factor. -/
theorem finiteBlaschkeDisk_snoc {n : ℕ} (a : Fin n → Metric.ball (0 : ℂ) 1)
    (b : Metric.ball (0 : ℂ) 1) (z : ℂ) :
    finiteBlaschkeDisk (Fin.snoc a b) z =
      finiteBlaschkeDisk a z * blaschkeFactorDisk (b : ℂ) z := by
  rw [finiteBlaschkeDisk_def, finiteBlaschkeDisk_def, Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

/-- Prepending a pole to the left multiplies `finiteBlaschkeDisk` by its Blaschke factor. -/
theorem finiteBlaschkeDisk_cons {n : ℕ} (b : Metric.ball (0 : ℂ) 1)
    (a : Fin n → Metric.ball (0 : ℂ) 1) (z : ℂ) :
    finiteBlaschkeDisk (Fin.cons b a) z =
      blaschkeFactorDisk (b : ℂ) z * finiteBlaschkeDisk a z := by
  rw [finiteBlaschkeDisk_def, finiteBlaschkeDisk_def, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

/-- Permuting the poles leaves `finiteBlaschkeDisk` unchanged. -/
theorem finiteBlaschkeDisk_comp_equiv {n : ℕ} (a : Fin n → Metric.ball (0 : ℂ) 1)
    (σ : Equiv.Perm (Fin n)) (z : ℂ) :
    finiteBlaschkeDisk (a ∘ σ) z = finiteBlaschkeDisk a z := by
  rw [finiteBlaschkeDisk_def, finiteBlaschkeDisk_def]
  exact Equiv.prod_comp σ fun j ↦ blaschkeFactorDisk (a j : ℂ) z

/-- Every finite Blaschke product has modulus `1` on the unit circle. -/
theorem norm_finiteBlaschkeDisk_eq_one {n : ℕ} (a : Fin n → Metric.ball (0 : ℂ) 1)
    {z : ℂ} (hz : ‖z‖ = 1) :
    ‖finiteBlaschkeDisk a z‖ = 1 := by
  rw [finiteBlaschkeDisk_def, norm_prod]
  exact Finset.prod_eq_one fun j _ ↦
    norm_blaschkeFactorDisk_eq_one (mem_ball_zero_iff.mp (a j).property) hz

/-- A non-empty finite Blaschke product maps the open unit disc strictly inside itself. -/
theorem norm_finiteBlaschkeDisk_lt_one {n : ℕ} (hn : 0 < n) (a : Fin n → Metric.ball (0 : ℂ) 1)
    {z : ℂ} (hz : ‖z‖ < 1) :
    ‖finiteBlaschkeDisk a z‖ < 1 := by
  rw [finiteBlaschkeDisk_def, norm_prod]
  let j₀ : Fin n := ⟨0, hn⟩
  rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ ‖blaschkeFactorDisk (a j : ℂ) z‖)
    (Finset.mem_univ j₀)]
  have hj₀ : ‖blaschkeFactorDisk (a j₀ : ℂ) z‖ < 1 :=
    norm_blaschkeFactorDisk_lt_one (mem_ball_zero_iff.mp (a j₀).property) hz
  have hrest : ∏ j ∈ Finset.univ.erase j₀, ‖blaschkeFactorDisk (a j : ℂ) z‖ ≤ 1 :=
    Finset.prod_le_one₀ (fun j _ ↦ norm_nonneg _) fun j _ ↦
      (norm_blaschkeFactorDisk_lt_one (mem_ball_zero_iff.mp (a j).property) hz).le
  nlinarith [norm_nonneg (blaschkeFactorDisk (a j₀ : ℂ) z)]

/-- Every finite Blaschke product has modulus at most `1` on the closed unit disc. -/
theorem norm_finiteBlaschkeDisk_le_one_closedBall {n : ℕ} (a : Fin n → Metric.ball (0 : ℂ) 1)
    {z : ℂ} (hz : z ∈ Metric.closedBall 0 1) :
    ‖finiteBlaschkeDisk a z‖ ≤ 1 := by
  rw [finiteBlaschkeDisk_def, norm_prod]
  exact Finset.prod_le_one₀ (fun j _ ↦ norm_nonneg _) fun j _ ↦
    norm_blaschkeFactorDisk_le_one_of_le_one (mem_ball_zero_iff.mp (a j).property)
      (mem_closedBall_zero_iff.mp hz)

/-- Every finite Blaschke product is complex-analytic on an open neighborhood of the closed
unit disc. -/
theorem analyticOnNhd_finiteBlaschkeDisk_closedBall {n : ℕ} (a : Fin n → Metric.ball (0 : ℂ) 1) :
    AnalyticOnNhd ℂ (finiteBlaschkeDisk a) (Metric.closedBall 0 1) := by
  have hprod := Finset.analyticOnNhd_prod (Finset.univ : Finset (Fin n))
    (f := fun j z ↦ blaschkeFactorDisk (a j : ℂ) z) (s := Metric.closedBall 0 1)
    fun j _ ↦ analyticOnNhd_blaschkeFactorDisk_closedBall (mem_ball_zero_iff.mp (a j).property)
  intro z hz
  exact (hprod z hz).congr (Eventually.of_forall fun w ↦ by
    simp [finiteBlaschkeDisk_def, Finset.prod_apply])

/-- The finite Blaschke product $\prod_{j < n} b_{a_j}$ as an element of `L∞`. -/
def finiteBlaschkeLp {n : ℕ} (a : Fin n → Metric.ball (0 : ℂ) 1) :
    Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)) :=
  ∏ j : Fin n, blaschkeFactorLp (a j)

/-- Defining formula for `TauCeti.finiteBlaschkeLp`. -/
theorem finiteBlaschkeLp_def {n : ℕ} (a : Fin n → Metric.ball (0 : ℂ) 1) :
    finiteBlaschkeLp a = ∏ j : Fin n, blaschkeFactorLp (a j) := by
  rfl

/-- The finite Blaschke product of an empty tuple equals `1` in `L∞`. -/
@[simp]
theorem finiteBlaschkeLp_zero (a : Fin 0 → Metric.ball (0 : ℂ) 1) :
    finiteBlaschkeLp a = 1 := by
  simp [finiteBlaschkeLp_def]

/-- Appending a pole to the right multiplies `finiteBlaschkeLp` by its Blaschke factor. -/
theorem finiteBlaschkeLp_snoc {n : ℕ} (a : Fin n → Metric.ball (0 : ℂ) 1)
    (b : Metric.ball (0 : ℂ) 1) :
    finiteBlaschkeLp (Fin.snoc a b) = finiteBlaschkeLp a * blaschkeFactorLp b := by
  rw [finiteBlaschkeLp_def, finiteBlaschkeLp_def, Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

/-- Prepending a pole to the left multiplies `finiteBlaschkeLp` by its Blaschke factor. -/
theorem finiteBlaschkeLp_cons {n : ℕ} (b : Metric.ball (0 : ℂ) 1)
    (a : Fin n → Metric.ball (0 : ℂ) 1) :
    finiteBlaschkeLp (Fin.cons b a) = blaschkeFactorLp b * finiteBlaschkeLp a := by
  rw [finiteBlaschkeLp_def, finiteBlaschkeLp_def, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

/-- Permuting the poles leaves `finiteBlaschkeLp` unchanged. -/
theorem finiteBlaschkeLp_comp_equiv {n : ℕ} (a : Fin n → Metric.ball (0 : ℂ) 1)
    (σ : Equiv.Perm (Fin n)) :
    finiteBlaschkeLp (a ∘ σ) = finiteBlaschkeLp a := by
  rw [finiteBlaschkeLp_def, finiteBlaschkeLp_def]
  exact Equiv.prod_comp σ fun j ↦ blaschkeFactorLp (a j)

/-- Almost everywhere on the circle, `finiteBlaschkeLp a` equals `finiteBlaschkeDisk a` evaluated
on `AddCircle.toCircle`. -/
theorem coeFn_finiteBlaschkeLp {n : ℕ} (a : Fin n → Metric.ball (0 : ℂ) 1) :
    (finiteBlaschkeLp a : UnitAddCircle → ℂ) =ᵐ[AddCircle.haarAddCircle]
      fun t ↦ finiteBlaschkeDisk a (AddCircle.toCircle t : ℂ) := by
  induction n with
  | zero =>
    rw [finiteBlaschkeLp_zero]
    filter_upwards [Lp.coeFn_one (E := ℂ) (μ := μT)] with t ht
    rw [ht, Pi.one_apply, finiteBlaschkeDisk_zero]
  | succ n ih =>
    rw [← Fin.cons_self_tail a, finiteBlaschkeLp_cons]
    filter_upwards [Lp.coeFn_mul (blaschkeFactorLp (a 0)) (finiteBlaschkeLp (Fin.tail a)),
      coeFn_blaschkeFactorLp (a 0), ih (Fin.tail a)] with t hmul h0 htail
    rw [hmul, Pi.mul_apply, h0, blaschkeFactorCircle_apply, htail, finiteBlaschkeDisk_cons]

/-- Every finite Blaschke product is an inner multiplier. -/
theorem isInnerMultiplier_finiteBlaschkeLp {n : ℕ} (a : Fin n → Metric.ball (0 : ℂ) 1) :
    IsInnerMultiplier (finiteBlaschkeLp a) := by
  induction n with
  | zero =>
    rw [finiteBlaschkeLp_zero]
    exact isInnerMultiplier_one
  | succ n ih =>
    rw [← Fin.cons_self_tail a, finiteBlaschkeLp_cons]
    exact (isInnerMultiplier_blaschkeFactorLp (a 0)).mul (ih (Fin.tail a))

/-- Multiplying a Hardy function by `finiteBlaschkeLp a` multiplies its disc function by
`finiteBlaschkeDisk a`. -/
theorem diskFunction_toeplitz_finiteBlaschkeLp {n : ℕ} (a : Fin n → Metric.ball (0 : ℂ) 1)
    (f : HardySpace) {w : ℂ} (hw : ‖w‖ < 1) :
    (toeplitz (finiteBlaschkeLp a) f).diskFunction w =
      finiteBlaschkeDisk a w * f.diskFunction w := by
  induction n generalizing f with
  | zero =>
    rw [finiteBlaschkeLp_zero, toeplitz_one_eq_id, ContinuousLinearMap.id_apply,
      finiteBlaschkeDisk_zero, one_mul]
  | succ n ih =>
    rw [← Fin.cons_self_tail a, finiteBlaschkeLp_cons,
      toeplitz_mul_analytic
        (isInnerMultiplier_finiteBlaschkeLp (Fin.tail a)).mem_hardyMultiplierAlgebra,
      diskFunction_toeplitz_blaschkeFactorLp _ _ hw, ih (Fin.tail a) f,
      finiteBlaschkeDisk_cons, mul_assoc]

end BlaschkeFactors

/-! ### Szegő Cauchy-denominator multiplier and Blaschke zero removal -/

section SzegoAndZeroRemoval

/-- The continuous Cauchy-denominator function $t \mapsto (1 - \bar{w} e^{2\pi i t})^{-1}$ on
the unit circle for $w \in B(0, 1)$. -/
def invOneSubConjMulCircle (w : Metric.ball (0 : ℂ) 1) : C(UnitAddCircle, ℂ) where
  toFun t := (1 - starRingEnd ℂ (w : ℂ) * (AddCircle.toCircle t : ℂ))⁻¹
  continuous_toFun := by
    have hcont : Continuous (fun t : UnitAddCircle ↦ (AddCircle.toCircle t : ℂ)) :=
      continuous_subtypeVal.comp AddCircle.continuous_toCircle
    refine (continuous_const.sub (continuous_const.mul hcont)).inv₀ fun t ↦ ?_
    exact one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one (Circle.norm_coe _).le
      (mem_ball_zero_iff.mp w.property)

/-- Defining formula for `TauCeti.invOneSubConjMulCircle`. -/
theorem invOneSubConjMulCircle_def (w : Metric.ball (0 : ℂ) 1) :
    (invOneSubConjMulCircle w : UnitAddCircle → ℂ) =
      fun t ↦ (1 - starRingEnd ℂ (w : ℂ) * (AddCircle.toCircle t : ℂ))⁻¹ := by
  rfl

/-- Pointwise evaluation of `TauCeti.invOneSubConjMulCircle`. -/
@[simp, grind =]
theorem invOneSubConjMulCircle_apply (w : Metric.ball (0 : ℂ) 1) (t : UnitAddCircle) :
    invOneSubConjMulCircle w t =
      (1 - starRingEnd ℂ (w : ℂ) * (AddCircle.toCircle t : ℂ))⁻¹ := by
  rfl

/-- The Szegő Cauchy-denominator symbol $(1 - \bar{w} e_1)^{-1}$ in `L∞`. -/
def invOneSubConjMulLp (w : Metric.ball (0 : ℂ) 1) :
    Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)) :=
  ContinuousMap.toLp (E := ℂ) ∞ AddCircle.haarAddCircle ℂ (invOneSubConjMulCircle w)

/-- Defining formula for `TauCeti.invOneSubConjMulLp`. -/
theorem invOneSubConjMulLp_def (w : Metric.ball (0 : ℂ) 1) :
    invOneSubConjMulLp w =
      ContinuousMap.toLp (E := ℂ) ∞ AddCircle.haarAddCircle ℂ (invOneSubConjMulCircle w) := by
  rfl

/-- Almost-everywhere evaluation of `TauCeti.invOneSubConjMulLp`. -/
theorem coeFn_invOneSubConjMulLp (w : Metric.ball (0 : ℂ) 1) :
    (invOneSubConjMulLp w : UnitAddCircle → ℂ) =ᵐ[AddCircle.haarAddCircle]
      invOneSubConjMulCircle w := by
  rw [invOneSubConjMulLp_def]
  exact ContinuousMap.coeFn_toLp AddCircle.haarAddCircle (invOneSubConjMulCircle w)

private lemma invOneSubConjMulLp_spec (w : Metric.ball (0 : ℂ) 1) :
    invOneSubConjMulLp w ∈ hardyMultiplierAlgebra ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        (toeplitz (invOneSubConjMulLp w) (hardyBasis 0)).diskFunction z =
          (1 - starRingEnd ℂ (w : ℂ) * z)⁻¹ := by
  have hw : ‖(w : ℂ)‖ < 1 := mem_ball_zero_iff.mp w.property
  have hden : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, 1 - starRingEnd ℂ (w : ℂ) * z ≠ 0 :=
    fun z hz ↦ one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
      (mem_closedBall_zero_iff.mp hz) hw
  have hFc : ContinuousOn (fun z : ℂ ↦ (1 - starRingEnd ℂ (w : ℂ) * z)⁻¹)
      (Metric.closedBall 0 1) :=
    (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn.inv₀ hden
  have hFd : DifferentiableOn ℂ (fun z : ℂ ↦ (1 - starRingEnd ℂ (w : ℂ) * z)⁻¹)
      (Metric.ball 0 1) := fun z hz ↦
    (((differentiableAt_const (1 : ℂ)).sub
      ((differentiableAt_const (starRingEnd ℂ (w : ℂ))).mul differentiableAt_id)).inv
        (hden z (Metric.ball_subset_closedBall hz))).differentiableWithinAt
  have hM : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖(1 - starRingEnd ℂ (w : ℂ) * z)⁻¹‖ ≤
      (1 - ‖(w : ℂ)‖)⁻¹ := fun z hz ↦ by
    have hlow : 1 - ‖(w : ℂ)‖ ≤ ‖1 - starRingEnd ℂ (w : ℂ) * z‖ := by
      have htri := norm_add_le (1 - starRingEnd ℂ (w : ℂ) * z) (starRingEnd ℂ (w : ℂ) * z)
      rw [sub_add_cancel, norm_one, norm_mul, Complex.norm_conj] at htri
      have hmul : ‖(w : ℂ)‖ * ‖z‖ ≤ ‖(w : ℂ)‖ :=
        mul_le_of_le_one_right (norm_nonneg _) (mem_ball_zero_iff.mp hz).le
      linarith
    rw [norm_inv]
    exact inv_anti₀ (sub_pos.mpr hw) hlow
  exact mem_hardyMultiplierAlgebra_and_diskFunction_of_continuousOn hFc hFd hM
    (coeFn_invOneSubConjMulLp w)

/-- The Szegő Cauchy-denominator multiplier `invOneSubConjMulLp w` belongs to the analytic
multiplier algebra `hardyMultiplierAlgebra`. -/
theorem invOneSubConjMulLp_mem_hardyMultiplierAlgebra (w : Metric.ball (0 : ℂ) 1) :
    invOneSubConjMulLp w ∈ hardyMultiplierAlgebra :=
  (invOneSubConjMulLp_spec w).1

/-- Multiplying a Hardy function by `invOneSubConjMulLp w` divides its disc function by
`1 - w̄ z`. -/
theorem diskFunction_toeplitz_invOneSubConjMulLp (w : Metric.ball (0 : ℂ) 1) (f : HardySpace)
    {z : ℂ} (hz : ‖z‖ < 1) :
    (toeplitz (invOneSubConjMulLp w) f).diskFunction z =
      (1 - starRingEnd ℂ (w : ℂ) * z)⁻¹ * f.diskFunction z := by
  have hspec := invOneSubConjMulLp_spec w
  rw [diskFunction_toeplitz_apply hspec.1 f hz, hspec.2 z (mem_ball_zero_iff.mpr hz)]

/-- In `L²(UnitAddCircle)`, the Szegő reproducing kernel at `w` equals the `L²` class of the
continuous function `invOneSubConjMulCircle w`. -/
theorem coe_reproducingKernel_eq_toLp (w : Metric.ball (0 : ℂ) 1) :
    ((HardySpace.reproducingKernel w : HardySpace) : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =
      ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ (invOneSubConjMulCircle w) := by
  have hspec := invOneSubConjMulLp_spec w
  have heq : HardySpace.reproducingKernel w = toeplitz (invOneSubConjMulLp w) (hardyBasis 0) := by
    rw [← sub_eq_zero, ← HardySpace.eqOn_diskFunction_zero_iff]
    intro z hz
    rw [sub_eq_add_neg, HardySpace.diskFunction_add _ _ (mem_ball_zero_iff.mp hz),
      ← neg_one_smul ℂ (toeplitz (invOneSubConjMulLp w) (hardyBasis 0)),
      HardySpace.diskFunction_smul,
      HardySpace.diskFunction_reproducingKernel w (mem_ball_zero_iff.mp hz),
      hspec.2 z hz, Pi.zero_apply]
    ring
  rw [heq, invOneSubConjMulLp_def]
  exact coe_toeplitz_toLp_hardyBasis_zero (invOneSubConjMulLp_def w ▸ hspec.1)

/-- Almost everywhere on the circle, the normalized Szegő kernel at `w` equals
`√(1 - ‖w‖ ^ 2) * (1 - w̄ e(t))⁻¹`. -/
theorem coe_normalize_reproducingKernel_ae (w : Metric.ball (0 : ℂ) 1) :
    ((NormedSpace.normalize (HardySpace.reproducingKernel w) : HardySpace) :
      Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =ᵐ[AddCircle.haarAddCircle]
      fun t ↦ (√(1 - ‖(w : ℂ)‖ ^ 2) : ℂ) *
        (1 - starRingEnd ℂ (w : ℂ) * (AddCircle.toCircle t : ℂ))⁻¹ := by
  rw [HardySpace.normalize_reproducingKernel, Submodule.coe_smul]
  filter_upwards [Lp.coeFn_smul ((√(1 - ‖(w : ℂ)‖ ^ 2) : ℝ) : ℂ)
      ((HardySpace.reproducingKernel w : HardySpace) : L2T),
    coe_reproducingKernel_eq_toLp w ▸ ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (𝕜 := ℂ) μT
      (invOneSubConjMulCircle w)] with t hsmul hcoe
  rw [hsmul, Pi.smul_apply, hcoe, invOneSubConjMulCircle_apply, smul_eq_mul]

/-- The operator identity $(S - w I) g = T_{b_w} (I - \bar{w} S) g$ on `HardySpace`. -/
theorem hardyShift_sub_smul_eq_toeplitz_blaschkeFactorLp (w : Metric.ball (0 : ℂ) 1)
    (g : HardySpace) :
    hardyShift g - (w : ℂ) • g =
      toeplitz (blaschkeFactorLp w) (g - starRingEnd ℂ (w : ℂ) • hardyShift g) := by
  have hf1 : (AddCircle.fourierLp (T := 1) ∞ 1 : LinfT) ∈ hardyMultiplierAlgebra := by
    simpa only [Nat.cast_one] using
      (isInnerMultiplier_fourierLp_natCast 1).mem_hardyMultiplierAlgebra
  have h1 : (1 : LinfT) - starRingEnd ℂ (w : ℂ) • AddCircle.fourierLp (T := 1) ∞ 1 ∈
      hardyMultiplierAlgebra :=
    Subalgebra.sub_mem _ (one_mem _) (Subalgebra.smul_mem _ hf1 _)
  have hprod : blaschkeFactorLp w * ((1 : LinfT) -
      starRingEnd ℂ (w : ℂ) • AddCircle.fourierLp (T := 1) ∞ 1) =
      AddCircle.fourierLp (T := 1) ∞ 1 - (w : ℂ) • (1 : LinfT) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_mul (blaschkeFactorLp w)
        ((1 : LinfT) - starRingEnd ℂ (w : ℂ) • AddCircle.fourierLp (T := 1) ∞ 1),
      coeFn_blaschkeFactorLp w,
      Lp.coeFn_sub (1 : LinfT) (starRingEnd ℂ (w : ℂ) • AddCircle.fourierLp (T := 1) ∞ 1),
      Lp.coeFn_one (E := ℂ) (μ := μT),
      Lp.coeFn_smul (starRingEnd ℂ (w : ℂ)) (AddCircle.fourierLp (T := 1) ∞ 1),
      AddCircle.coeFn_fourierLp (T := 1) ∞ 1,
      Lp.coeFn_sub (AddCircle.fourierLp (T := 1) ∞ 1) ((w : ℂ) • (1 : LinfT)),
      Lp.coeFn_smul (w : ℂ) (1 : LinfT)] with t hm hb hsub1 h1' hsm1 hf1' hsub2 hsm2
    have hden : 1 - starRingEnd ℂ (w : ℂ) * toC t ≠ 0 :=
      one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one (Circle.norm_coe _).le
        (mem_ball_zero_iff.mp w.property)
    rw [hm, Pi.mul_apply, hb, blaschkeFactorCircle_apply, blaschkeFactorDisk_def, hsub1,
      Pi.sub_apply, h1', Pi.one_apply, hsm1, Pi.smul_apply, hf1', AddCircle.fourier_one,
          smul_eq_mul,
      hsub2, Pi.sub_apply, hf1', AddCircle.fourier_one, hsm2, Pi.smul_apply, h1', Pi.one_apply,
      smul_eq_mul, mul_one, div_mul_cancel₀ _ hden]
  have hrhs : toeplitz (blaschkeFactorLp w) (g - starRingEnd ℂ (w : ℂ) • hardyShift g) =
      toeplitz (blaschkeFactorLp w *
        ((1 : LinfT) - starRingEnd ℂ (w : ℂ) • AddCircle.fourierLp (T := 1) ∞ 1)) g := by
    rw [toeplitz_mul_analytic h1 g]
    simp only [map_sub, map_smul, sub_apply, smul_apply, toeplitz_one_eq_id,
      ContinuousLinearMap.id_apply, hardyShift_def]
  rw [hrhs, hprod]
  simp only [map_sub, map_smul, sub_apply, smul_apply, toeplitz_one_eq_id,
    ContinuousLinearMap.id_apply, hardyShift_def]

/-- A Hardy function lies in the range of multiplication by `blaschkeFactorLp w` if and only if
its disc function vanishes at `w`. -/
theorem mem_range_toeplitz_blaschkeFactorLp_iff (w : Metric.ball (0 : ℂ) 1) (r : HardySpace) :
    r ∈ (toeplitz (blaschkeFactorLp w)).range ↔ r.diskFunction (w : ℂ) = 0 := by
  constructor
  · rintro ⟨g, hg⟩
    have hg' : toeplitz (blaschkeFactorLp w) g = r := hg
    rw [← hg', diskFunction_toeplitz_blaschkeFactorLp w g (mem_ball_zero_iff.mp w.property),
      blaschkeFactorDisk_self, zero_mul]
  · intro hr
    obtain ⟨h, hh, -⟩ :=
        exists_unique_hardyShift_sub_smul_eq_of_diskFunction_eq_zero r w.property hr
    refine ⟨h - starRingEnd ℂ (w : ℂ) • hardyShift h, ?_⟩
    change toeplitz (blaschkeFactorLp w) (h - starRingEnd ℂ (w : ℂ) • hardyShift h) = r
    rw [← hardyShift_sub_smul_eq_toeplitz_blaschkeFactorLp, hh]

/-- Whenever `r.diskFunction (w : ℂ) = 0`, there is a unique `g : HardySpace` with
`toeplitz (blaschkeFactorLp w) g = r`. -/
theorem existsUnique_toeplitz_blaschkeFactorLp_eq_of_diskFunction_eq_zero
    {w : Metric.ball (0 : ℂ) 1} {r : HardySpace} (hr : r.diskFunction (w : ℂ) = 0) :
    ∃! g : HardySpace, toeplitz (blaschkeFactorLp w) g = r := by
  obtain ⟨g, hg⟩ := (mem_range_toeplitz_blaschkeFactorLp_iff w r).mpr hr
  refine ⟨g, hg, fun g' hg' ↦ ?_⟩
  exact (isometry_toeplitz_of_isInnerMultiplier (isInnerMultiplier_blaschkeFactorLp w)).injective
    (hg'.trans hg.symm)

end SzegoAndZeroRemoval

/-! ### The Takenaka–Malmquist orthonormal system and continuity -/

section TakenakaMalmquistSystem

/-- The $k$-th Takenaka–Malmquist vector associated with a finite pole tuple
`a : Fin n → Metric.ball (0 : ℂ) 1` (allowing repeated poles), obtained by applying the prefix
finite Blaschke product to the normalized Szegő kernel at `a k`. -/
def takenakaMalmquist {n : ℕ} (a : Fin n → Metric.ball (0 : ℂ) 1) (k : Fin n) : HardySpace :=
  toeplitz (finiteBlaschkeLp fun j : Fin k.val ↦ a (Fin.castLE k.isLt.le j))
    (NormedSpace.normalize (HardySpace.reproducingKernel (a k)))

/-- Defining formula for `TauCeti.takenakaMalmquist`. -/
theorem takenakaMalmquist_def {n : ℕ} (a : Fin n → Metric.ball (0 : ℂ) 1) (k : Fin n) :
    takenakaMalmquist a k =
      toeplitz (finiteBlaschkeLp fun j : Fin k.val ↦ a (Fin.castLE k.isLt.le j))
        (NormedSpace.normalize (HardySpace.reproducingKernel (a k))) := by
  rfl

/-- The `0`-th Takenaka–Malmquist vector is the normalized Szegő kernel at `a 0`. -/
@[simp]
theorem takenakaMalmquist_zero_index {m : ℕ} (a : Fin (m + 1) → Metric.ball (0 : ℂ) 1) :
    takenakaMalmquist a 0 = NormedSpace.normalize (HardySpace.reproducingKernel (a 0)) := by
  rw [takenakaMalmquist_def]
  change toeplitz (finiteBlaschkeLp (fun j : Fin 0 ↦ a (Fin.castLE _ j))) _ = _
  rw [finiteBlaschkeLp_zero, toeplitz_one_eq_id, ContinuousLinearMap.id_apply]

/-- Appending a pole at the right preserves all earlier Takenaka–Malmquist vectors. -/
theorem takenakaMalmquist_castSucc {n : ℕ} (a : Fin n → Metric.ball (0 : ℂ) 1)
    (b : Metric.ball (0 : ℂ) 1) (k : Fin n) :
    takenakaMalmquist (Fin.snoc a b) k.castSucc = takenakaMalmquist a k := by
  rw [takenakaMalmquist_def, takenakaMalmquist_def, Fin.snoc_castSucc]
  refine congrArg (fun x ↦ toeplitz x
    (NormedSpace.normalize (HardySpace.reproducingKernel (a k)))) ?_
  rw [finiteBlaschkeLp_def, finiteBlaschkeLp_def]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  congr 1
  have hidx : Fin.castLE k.castSucc.isLt.le j = (Fin.castLE k.isLt.le j).castSucc := Fin.ext rfl
  rw [hidx]
  exact Fin.snoc_castSucc _ _ _

/-- The last vector of the Takenaka–Malmquist system for `Fin.snoc a b` is `T_{B_a} e_b`. -/
theorem takenakaMalmquist_last {n : ℕ} (a : Fin n → Metric.ball (0 : ℂ) 1)
    (b : Metric.ball (0 : ℂ) 1) :
    takenakaMalmquist (Fin.snoc a b) (Fin.last n) =
      toeplitz (finiteBlaschkeLp a) (NormedSpace.normalize (HardySpace.reproducingKernel b)) := by
  rw [takenakaMalmquist_def, Fin.snoc_last]
  refine congrArg (fun x ↦ toeplitz x
    (NormedSpace.normalize (HardySpace.reproducingKernel b))) ?_
  rw [finiteBlaschkeLp_def, finiteBlaschkeLp_def]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  congr 1
  exact Fin.snoc_castSucc _ _ _

/-- The `0`-th Takenaka–Malmquist vector of `Fin.cons b a` is the normalized Szegő kernel `e_b`. -/
theorem takenakaMalmquist_cons_zero {n : ℕ} (b : Metric.ball (0 : ℂ) 1)
    (a : Fin n → Metric.ball (0 : ℂ) 1) :
    takenakaMalmquist (Fin.cons b a) 0 =
      NormedSpace.normalize (HardySpace.reproducingKernel b) := by
  rw [takenakaMalmquist_zero_index, Fin.cons_zero]

/-- Shifting the index by `1` in `Fin.cons b a` applies the scalar Blaschke Toeplitz operator
`T_{b_b}`. -/
theorem takenakaMalmquist_cons_succ {n : ℕ} (b : Metric.ball (0 : ℂ) 1)
    (a : Fin n → Metric.ball (0 : ℂ) 1) (k : Fin n) :
    takenakaMalmquist (Fin.cons b a) k.succ =
      toeplitz (blaschkeFactorLp b) (takenakaMalmquist a k) := by
  rw [takenakaMalmquist_def, takenakaMalmquist_def, Fin.cons_succ,
    ← toeplitz_mul_analytic (isInnerMultiplier_finiteBlaschkeLp _).mem_hardyMultiplierAlgebra,
    ← finiteBlaschkeLp_cons]
  refine congrArg (fun x ↦ toeplitz x
    (NormedSpace.normalize (HardySpace.reproducingKernel (a k)))) ?_
  rw [finiteBlaschkeLp_def, finiteBlaschkeLp_def]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  congr 1
  induction j using Fin.cases with
  | zero => simp
  | succ i =>
    have hidx : Fin.castLE k.succ.isLt.le i.succ = (Fin.castLE k.isLt.le i).succ := Fin.ext rfl
    rw [hidx]
    exact Fin.cons_succ (α := fun _ ↦ Metric.ball (0 : ℂ) 1) b a (Fin.castLE k.isLt.le i)

/-- Disc function formula for `TauCeti.takenakaMalmquist`. -/
theorem diskFunction_takenakaMalmquist {n : ℕ} (a : Fin n → Metric.ball (0 : ℂ) 1) (k : Fin n)
    {z : ℂ} (hz : ‖z‖ < 1) :
    (takenakaMalmquist a k).diskFunction z =
      finiteBlaschkeDisk (fun j : Fin k.val ↦ a (Fin.castLE k.isLt.le j)) z *
        ((√(1 - ‖(a k : ℂ)‖ ^ 2) : ℂ) * (1 - starRingEnd ℂ (a k : ℂ) * z)⁻¹) := by
  rw [takenakaMalmquist_def, diskFunction_toeplitz_finiteBlaschkeLp _ _ hz,
    HardySpace.diskFunction_normalize_reproducingKernel (a k) hz]

/-- The continuous circle representative of the $k$-th Takenaka–Malmquist vector. -/
def takenakaMalmquistCircle {n : ℕ} (a : Fin n → Metric.ball (0 : ℂ) 1) (k : Fin n) :
    C(UnitAddCircle, ℂ) where
  toFun t :=
    finiteBlaschkeDisk (fun j : Fin k.val ↦ a (Fin.castLE k.isLt.le j)) (AddCircle.toCircle t : ℂ) *
      ((√(1 - ‖(a k : ℂ)‖ ^ 2) : ℂ) *
        (1 - starRingEnd ℂ (a k : ℂ) * (AddCircle.toCircle t : ℂ))⁻¹)
  continuous_toFun := by
    let p : Fin k.val → Metric.ball (0 : ℂ) 1 := fun j ↦ a (Fin.castLE k.isLt.le j)
    have hcont : Continuous (fun t : UnitAddCircle ↦ (AddCircle.toCircle t : ℂ)) :=
      continuous_subtypeVal.comp AddCircle.continuous_toCircle
    have h1 : Continuous (fun t : UnitAddCircle ↦
        finiteBlaschkeDisk p (AddCircle.toCircle t : ℂ)) :=
      (analyticOnNhd_finiteBlaschkeDisk_closedBall p).continuousOn.comp_continuous hcont
        fun t ↦ mem_closedBall_zero_iff.mpr (Circle.norm_coe _).le
    have h2 : Continuous (fun t : UnitAddCircle ↦
        (√(1 - ‖(a k : ℂ)‖ ^ 2) : ℂ) *
          (1 - starRingEnd ℂ (a k : ℂ) * (AddCircle.toCircle t : ℂ))⁻¹) :=
      continuous_const.mul (invOneSubConjMulCircle (a k)).continuous
    exact h1.mul h2

/-- Defining formula for `TauCeti.takenakaMalmquistCircle`. -/
theorem takenakaMalmquistCircle_def {n : ℕ} (a : Fin n → Metric.ball (0 : ℂ) 1) (k : Fin n) :
    (takenakaMalmquistCircle a k : UnitAddCircle → ℂ) = fun t ↦
      finiteBlaschkeDisk (fun j : Fin k.val ↦ a (Fin.castLE k.isLt.le j))
          (AddCircle.toCircle t : ℂ) *
        ((√(1 - ‖(a k : ℂ)‖ ^ 2) : ℂ) *
          (1 - starRingEnd ℂ (a k : ℂ) * (AddCircle.toCircle t : ℂ))⁻¹) := by
  rfl

/-- Pointwise evaluation of `TauCeti.takenakaMalmquistCircle`. -/
@[simp, grind =]
theorem takenakaMalmquistCircle_apply {n : ℕ} (a : Fin n → Metric.ball (0 : ℂ) 1) (k : Fin n)
    (t : UnitAddCircle) :
    takenakaMalmquistCircle a k t =
      finiteBlaschkeDisk (fun j : Fin k.val ↦ a (Fin.castLE k.isLt.le j))
          (AddCircle.toCircle t : ℂ) *
        ((√(1 - ‖(a k : ℂ)‖ ^ 2) : ℂ) *
          (1 - starRingEnd ℂ (a k : ℂ) * (AddCircle.toCircle t : ℂ))⁻¹) := by
  rfl

/-- In `L²(UnitAddCircle)`, `takenakaMalmquist a k` equals the `L²` class of the continuous
circle function `takenakaMalmquistCircle a k`. -/
theorem coe_takenakaMalmquist {n : ℕ} (a : Fin n → Metric.ball (0 : ℂ) 1) (k : Fin n) :
    ((takenakaMalmquist a k : HardySpace) : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =
      ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ (takenakaMalmquistCircle a k) := by
  apply Lp.ext
  rw [takenakaMalmquist_def, coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra
    (isInnerMultiplier_finiteBlaschkeLp _).mem_hardyMultiplierAlgebra]
  filter_upwards [Lp.multiplicationOperator_ae
      (finiteBlaschkeLp fun j : Fin k.val ↦ a (Fin.castLE k.isLt.le j))
      ((NormedSpace.normalize (HardySpace.reproducingKernel (a k)) : HardySpace) : L2T),
    coeFn_finiteBlaschkeLp fun j : Fin k.val ↦ a (Fin.castLE k.isLt.le j),
    coe_normalize_reproducingKernel_ae (a k),
    ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (𝕜 := ℂ) μT (takenakaMalmquistCircle a k)]
    with t hmul hb hnorm htm
  rw [hmul, smul_eq_mul, hb, hnorm, htm, takenakaMalmquistCircle_apply]

/-- For fixed `n` and `k : Fin n`, the Takenaka–Malmquist vector `takenakaMalmquist a k`
depends continuously on the pole tuple `a : Fin n → Metric.ball (0 : ℂ) 1`. -/
theorem continuous_takenakaMalmquist (n : ℕ) (k : Fin n) :
    Continuous (fun a : Fin n → Metric.ball (0 : ℂ) 1 ↦ takenakaMalmquist a k) := by
  have hcircle : Continuous (fun a : Fin n → Metric.ball (0 : ℂ) 1 ↦
      takenakaMalmquistCircle a k) := by
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    change Continuous (fun p : (Fin n → Metric.ball (0 : ℂ) 1) × UnitAddCircle ↦
      takenakaMalmquistCircle p.1 k p.2)
    have htoC : Continuous (fun p : (Fin n → Metric.ball (0 : ℂ) 1) × UnitAddCircle ↦
        toC p.2) :=
      (continuous_subtypeVal.comp AddCircle.continuous_toCircle).comp continuous_snd
    have hcoord (i : Fin n) : Continuous
        (fun p : (Fin n → Metric.ball (0 : ℂ) 1) × UnitAddCircle ↦ (p.1 i : ℂ)) :=
      continuous_subtypeVal.comp ((continuous_apply i).comp continuous_fst)
    have hden (i : Fin n) : ∀ p : (Fin n → Metric.ball (0 : ℂ) 1) × UnitAddCircle,
        1 - starRingEnd ℂ (p.1 i : ℂ) * toC p.2 ≠ 0 := fun p ↦
      one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one (Circle.norm_coe _).le
        (mem_ball_zero_iff.mp (p.1 i).property)
    have hfac (i : Fin n) : Continuous
        (fun p : (Fin n → Metric.ball (0 : ℂ) 1) × UnitAddCircle ↦
          blaschkeFactorDisk (p.1 i : ℂ) (toC p.2)) := by
      simp_rw [blaschkeFactorDisk_def]
      exact (htoC.sub (hcoord i)).div
        (continuous_const.sub ((Complex.continuous_conj.comp (hcoord i)).mul htoC)) (hden i)
    have hprod : Continuous (fun p : (Fin n → Metric.ball (0 : ℂ) 1) × UnitAddCircle ↦
        finiteBlaschkeDisk (fun j : Fin k.val ↦ p.1 (Fin.castLE k.isLt.le j)) (toC p.2)) := by
      simp_rw [finiteBlaschkeDisk_def]
      exact continuous_finsetProd Finset.univ fun j _ ↦ hfac (Fin.castLE k.isLt.le j)
    have hsqrt : Continuous (fun p : (Fin n → Metric.ball (0 : ℂ) 1) × UnitAddCircle ↦
        (√(1 - ‖(p.1 k : ℂ)‖ ^ 2) : ℂ)) :=
      Complex.continuous_ofReal.comp
        ((continuous_const.sub ((hcoord k).norm.pow 2)).sqrt)
    have hinv : Continuous (fun p : (Fin n → Metric.ball (0 : ℂ) 1) × UnitAddCircle ↦
        (1 - starRingEnd ℂ (p.1 k : ℂ) * toC p.2)⁻¹) :=
      (continuous_const.sub ((Complex.continuous_conj.comp (hcoord k)).mul htoC)).inv₀ (hden k)
    have hmul : Continuous (fun p : (Fin n → Metric.ball (0 : ℂ) 1) × UnitAddCircle ↦
        finiteBlaschkeDisk (fun j : Fin k.val ↦ p.1 (Fin.castLE k.isLt.le j)) (toC p.2) *
          ((√(1 - ‖(p.1 k : ℂ)‖ ^ 2) : ℂ) *
            (1 - starRingEnd ℂ (p.1 k : ℂ) * toC p.2)⁻¹)) :=
      hprod.mul (hsqrt.mul hinv)
    simpa only [takenakaMalmquistCircle_apply] using hmul
  have hcoe : Continuous (fun a : Fin n → Metric.ball (0 : ℂ) 1 ↦
      ((takenakaMalmquist a k : HardySpace) : L2T)) := by
    have hcomp := (ContinuousMap.toLp (E := ℂ) 2 μT ℂ).continuous.comp hcircle
    simpa only [Function.comp_def, ← coe_takenakaMalmquist] using hcomp
  exact hcoe.subtype_mk _

/-- **Unconditional orthonormality of the Takenaka–Malmquist system.** For every `n : ℕ` and
every pole tuple `a : Fin n → Metric.ball (0 : ℂ) 1` (including tuples with repeated poles),
the family `takenakaMalmquist a` is orthonormal in `HardySpace`. -/
theorem orthonormal_takenakaMalmquist {n : ℕ} (a : Fin n → Metric.ball (0 : ℂ) 1) :
    Orthonormal ℂ (takenakaMalmquist a) := by
  induction n with
  | zero => exact orthonormal_iff_ite.mpr fun i ↦ i.elim0
  | succ n ih =>
    rw [← Fin.cons_self_tail a, orthonormal_iff_ite]
    set b := a 0
    set a' := Fin.tail a
    have hinner_succ (i j : Fin n) :
        ⟪takenakaMalmquist (Fin.cons b a') i.succ,
            takenakaMalmquist (Fin.cons b a') j.succ⟫_ℂ =
          if i = j then 1 else 0 := by
      rw [takenakaMalmquist_cons_succ, takenakaMalmquist_cons_succ,
        inner_toeplitz_eq_of_isInnerMultiplier (isInnerMultiplier_blaschkeFactorLp b),
        orthonormal_iff_ite.mp (ih a') i j]
    have hinner_zero_succ (j : Fin n) :
        ⟪takenakaMalmquist (Fin.cons b a') 0,
            takenakaMalmquist (Fin.cons b a') j.succ⟫_ℂ = 0 := by
      rw [takenakaMalmquist_cons_zero, takenakaMalmquist_cons_succ,
        HardySpace.inner_normalize_reproducingKernel,
        diskFunction_toeplitz_blaschkeFactorLp b _ (mem_ball_zero_iff.mp b.property),
        blaschkeFactorDisk_self, zero_mul, mul_zero]
    refine Fin.cases ?_ (fun i ↦ Fin.cases ?_ fun j ↦ ?_)
    · refine Fin.cases ?_ (fun j ↦ ?_)
      · rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), takenakaMalmquist_cons_zero,
          HardySpace.norm_normalize_reproducingKernel]
        simp
      · simp only [(Fin.succ_ne_zero j).symm, ↓reduceIte]
        exact hinner_zero_succ j
    · simp only [Fin.succ_ne_zero i, ↓reduceIte]
      rw [← inner_conj_symm, hinner_zero_succ i, map_zero]
    · simp only [Fin.succ_inj]
      exact hinner_succ i j

end TakenakaMalmquistSystem

/-! ### Takenaka–Malmquist model spaces, orthogonal complement, and quotients -/

section ModelSpaces

/-- The finite-dimensional Takenaka–Malmquist model space spanned by `takenakaMalmquist a`. -/
def takenakaMalmquistSpan {n : ℕ} (a : Fin n → Metric.ball (0 : ℂ) 1) :
    Submodule ℂ HardySpace :=
  Submodule.span ℂ (Set.range (takenakaMalmquist a))

/-- Defining formula for `TauCeti.takenakaMalmquistSpan`. -/
theorem takenakaMalmquistSpan_def {n : ℕ} (a : Fin n → Metric.ball (0 : ℂ) 1) :
    takenakaMalmquistSpan a = Submodule.span ℂ (Set.range (takenakaMalmquist a)) := by
  rfl

/-- Every Takenaka–Malmquist model space is closed in `HardySpace`. -/
theorem isClosed_takenakaMalmquistSpan {n : ℕ} (a : Fin n → Metric.ball (0 : ℂ) 1) :
    IsClosed (takenakaMalmquistSpan a : Set HardySpace) := by
  have : FiniteDimensional ℂ (takenakaMalmquistSpan a) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  exact Submodule.isClosed_of_finiteDimensional _

/-- Every Takenaka–Malmquist model space is complete, hence admits orthogonal projections. -/
instance completeSpace_takenakaMalmquistSpan {n : ℕ} (a : Fin n → Metric.ball (0 : ℂ) 1) :
    CompleteSpace (takenakaMalmquistSpan a) :=
  (isClosed_takenakaMalmquistSpan a).completeSpace_coe

/-- **Orthogonal complement of a Takenaka–Malmquist model space.** For every finite pole tuple
`a`, `(takenakaMalmquistSpan a)ᗮ` is the range of the analytic Toeplitz operator
`toeplitz (finiteBlaschkeLp a)`. -/
theorem orthogonal_takenakaMalmquistSpan_eq_range {n : ℕ} (a : Fin n → Metric.ball (0 : ℂ) 1) :
    (takenakaMalmquistSpan a)ᗮ = (toeplitz (finiteBlaschkeLp a)).range := by
  induction n with
  | zero =>
    have hempty : Set.range (takenakaMalmquist a) = ∅ := Set.range_eq_empty _
    rw [takenakaMalmquistSpan_def, hempty, Submodule.span_empty, Submodule.bot_orthogonal_eq_top,
      finiteBlaschkeLp_zero, toeplitz_one_eq_id]
    ext x
    simp
  | succ n ih =>
    rw [← Fin.cons_self_tail a]
    set b := a 0
    set a' := Fin.tail a
    ext f
    rw [Submodule.mem_orthogonal]
    constructor
    · intro hf
      have hf0 : ⟪NormedSpace.normalize (HardySpace.reproducingKernel b), f⟫_ℂ = 0 := by
        rw [← takenakaMalmquist_cons_zero b a']
        exact hf _ (Submodule.subset_span ⟨0, rfl⟩)
      rw [HardySpace.inner_normalize_reproducingKernel, mul_eq_zero] at hf0
      have hsq : (√(1 - ‖(b : ℂ)‖ ^ 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
        (Real.sqrt_pos.mpr (one_sub_sq_norm_pos_of_norm_lt_one
          (mem_ball_zero_iff.mp b.property))).ne'
      obtain ⟨h, hh⟩ := (mem_range_toeplitz_blaschkeFactorLp_iff b f).mpr (hf0.resolve_left hsq)
      have hh' : toeplitz (blaschkeFactorLp b) h = f := hh
      have hh_orth : h ∈ (takenakaMalmquistSpan a')ᗮ := by
        rw [Submodule.mem_orthogonal]
        intro u hu
        rw [takenakaMalmquistSpan_def] at hu
        induction hu using Submodule.span_induction with
        | mem y hy =>
          rcases hy with ⟨j, rfl⟩
          have hjmem : toeplitz (blaschkeFactorLp b) (takenakaMalmquist a' j) ∈
              takenakaMalmquistSpan (Fin.cons b a') := by
            rw [← takenakaMalmquist_cons_succ]
            exact Submodule.subset_span ⟨j.succ, rfl⟩
          have hinner := hf _ hjmem
          rwa [← hh', inner_toeplitz_eq_of_isInnerMultiplier
            (isInnerMultiplier_blaschkeFactorLp b)] at hinner
        | zero => simp
        | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
        | smul c x _ hx => rw [inner_smul_left, hx, mul_zero]
      rw [ih a'] at hh_orth
      obtain ⟨g, hg⟩ := hh_orth
      have hg' : toeplitz (finiteBlaschkeLp a') g = h := hg
      refine ⟨g, ?_⟩
      change toeplitz (finiteBlaschkeLp (Fin.cons b a')) g = f
      rw [finiteBlaschkeLp_cons,
        toeplitz_mul_analytic (isInnerMultiplier_finiteBlaschkeLp a').mem_hardyMultiplierAlgebra,
        hg', hh']
    · rintro ⟨g, rfl⟩
      change ∀ u ∈ takenakaMalmquistSpan (Fin.cons b a'),
        ⟪u, toeplitz (finiteBlaschkeLp (Fin.cons b a')) g⟫_ℂ = 0
      rw [finiteBlaschkeLp_cons,
        toeplitz_mul_analytic (isInnerMultiplier_finiteBlaschkeLp a').mem_hardyMultiplierAlgebra]
      intro u hu
      rw [takenakaMalmquistSpan_def] at hu
      induction hu using Submodule.span_induction with
      | mem y hy =>
        rcases hy with ⟨k, rfl⟩
        refine Fin.cases ?_ (fun j ↦ ?_) k
        · rw [takenakaMalmquist_cons_zero, HardySpace.inner_normalize_reproducingKernel,
            diskFunction_toeplitz_blaschkeFactorLp b _ (mem_ball_zero_iff.mp b.property),
            blaschkeFactorDisk_self, zero_mul, mul_zero]
        · rw [takenakaMalmquist_cons_succ,
            inner_toeplitz_eq_of_isInnerMultiplier (isInnerMultiplier_blaschkeFactorLp b)]
          have hmem : toeplitz (finiteBlaschkeLp a') g ∈ (takenakaMalmquistSpan a')ᗮ := by
            rw [ih a']
            exact ⟨g, rfl⟩
          exact (Submodule.mem_orthogonal _ _).mp hmem _ (Submodule.subset_span ⟨j, rfl⟩)
      | zero => simp
      | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
      | smul c x _ hx => rw [inner_smul_left, hx, mul_zero]

/-- **Permutation invariance of the Takenaka–Malmquist model space.** -/
theorem takenakaMalmquistSpan_comp_equiv {n : ℕ} (a : Fin n → Metric.ball (0 : ℂ) 1)
    (σ : Equiv.Perm (Fin n)) :
    takenakaMalmquistSpan (a ∘ σ) = takenakaMalmquistSpan a := by
  rw [← (takenakaMalmquistSpan (a ∘ σ)).orthogonal_orthogonal,
    ← (takenakaMalmquistSpan a).orthogonal_orthogonal,
    orthogonal_takenakaMalmquistSpan_eq_range,
    orthogonal_takenakaMalmquistSpan_eq_range,
    finiteBlaschkeLp_comp_equiv]

/-- Appending a pole enlarges the Takenaka–Malmquist model space. -/
theorem takenakaMalmquistSpan_snoc_ge {n : ℕ} (a : Fin n → Metric.ball (0 : ℂ) 1)
    (b : Metric.ball (0 : ℂ) 1) :
    takenakaMalmquistSpan a ≤ takenakaMalmquistSpan (Fin.snoc a b) := by
  rw [takenakaMalmquistSpan_def, Submodule.span_le]
  rintro _ ⟨k, rfl⟩
  rw [← takenakaMalmquist_castSucc a b k]
  exact Submodule.subset_span ⟨k.castSucc, rfl⟩

/-- **Canonical Blaschke quotient of the orthogonal projection.** For every `f : HardySpace`,
there exists a unique `g : HardySpace` such that `toeplitz (finiteBlaschkeLp a) g` equals the
orthogonal projection `(takenakaMalmquistSpan a)ᗮ.starProjection f`. -/
theorem existsUnique_toeplitz_finiteBlaschkeLp_eq_starProjection_orthogonal {n : ℕ}
    (a : Fin n → Metric.ball (0 : ℂ) 1) (f : HardySpace) :
    ∃! g : HardySpace,
      toeplitz (finiteBlaschkeLp a) g = (takenakaMalmquistSpan a)ᗮ.starProjection f := by
  have hmem : (takenakaMalmquistSpan a)ᗮ.starProjection f ∈
      (toeplitz (finiteBlaschkeLp a)).range := by
    rw [← orthogonal_takenakaMalmquistSpan_eq_range]
    exact Submodule.starProjection_apply_mem _ f
  obtain ⟨g, hg⟩ := hmem
  refine ⟨g, hg, fun g' hg' ↦ ?_⟩
  exact (isometry_toeplitz_of_isInnerMultiplier
    (isInnerMultiplier_finiteBlaschkeLp a)).injective (hg'.trans hg.symm)

/-- The canonical Blaschke quotient has the same `H²` norm as the orthogonal projection onto
`(takenakaMalmquistSpan a)ᗮ`. -/
theorem norm_quotient_eq_starProjection_orthogonal {n : ℕ} (a : Fin n → Metric.ball (0 : ℂ) 1)
    {f g : HardySpace}
    (hg : toeplitz (finiteBlaschkeLp a) g = (takenakaMalmquistSpan a)ᗮ.starProjection f) :
    ‖g‖ = ‖(takenakaMalmquistSpan a)ᗮ.starProjection f‖ := by
  rw [← hg,
    norm_toeplitz_apply_eq_of_isInnerMultiplier (isInnerMultiplier_finiteBlaschkeLp a) g]

/-- The Takenaka–Malmquist expansion coefficient at the appended pole `b` equals
`√(1 - ‖b‖ ^ 2)` times the disc function of the canonical quotient `g` evaluated at `b`. -/
theorem inner_takenakaMalmquist_snoc_last_eq {n : ℕ} (a : Fin n → Metric.ball (0 : ℂ) 1)
    (b : Metric.ball (0 : ℂ) 1) {f g : HardySpace}
    (hg : toeplitz (finiteBlaschkeLp a) g = (takenakaMalmquistSpan a)ᗮ.starProjection f) :
    ⟪takenakaMalmquist (Fin.snoc a b) (Fin.last n), f⟫_ℂ =
      (√(1 - ‖(b : ℂ)‖ ^ 2) : ℂ) * g.diskFunction (b : ℂ) := by
  have hE : takenakaMalmquist (Fin.snoc a b) (Fin.last n) ∈ (takenakaMalmquistSpan a)ᗮ := by
    rw [takenakaMalmquist_last, orthogonal_takenakaMalmquistSpan_eq_range]
    exact ⟨NormedSpace.normalize (HardySpace.reproducingKernel b), rfl⟩
  have hdiff : f - (takenakaMalmquistSpan a)ᗮ.starProjection f ∈ takenakaMalmquistSpan a := by
    have hsplit := Submodule.starProjection_add_starProjection_orthogonal
      (K := takenakaMalmquistSpan a) f
    have hsub : f - (takenakaMalmquistSpan a)ᗮ.starProjection f =
        (takenakaMalmquistSpan a).starProjection f := by
      rw [sub_eq_iff_eq_add]
      exact hsplit.symm
    rw [hsub]
    exact Submodule.starProjection_apply_mem _ f
  have hzero : ⟪takenakaMalmquist (Fin.snoc a b) (Fin.last n),
      f - (takenakaMalmquistSpan a)ᗮ.starProjection f⟫_ℂ = 0 :=
    inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp hE _ hdiff)
  have hproj : ⟪takenakaMalmquist (Fin.snoc a b) (Fin.last n), f⟫_ℂ =
      ⟪takenakaMalmquist (Fin.snoc a b) (Fin.last n),
        (takenakaMalmquistSpan a)ᗮ.starProjection f⟫_ℂ := by
    rwa [inner_sub_right, sub_eq_zero] at hzero
  rw [hproj, ← hg, takenakaMalmquist_last,
    inner_toeplitz_eq_of_isInnerMultiplier (isInnerMultiplier_finiteBlaschkeLp a),
    HardySpace.inner_normalize_reproducingKernel]

/-- The orthogonal projection `(takenakaMalmquistSpan a)ᗮ.starProjection f` vanishes at every
pole `a k` on the open unit disc. -/
theorem diskFunction_starProjection_orthogonal_eq_zero {n : ℕ}
    (a : Fin n → Metric.ball (0 : ℂ) 1) (f : HardySpace) (k : Fin n) :
    ((takenakaMalmquistSpan a)ᗮ.starProjection f).diskFunction (a k : ℂ) = 0 := by
  obtain ⟨g, hg, -⟩ := existsUnique_toeplitz_finiteBlaschkeLp_eq_starProjection_orthogonal a f
  rw [← hg, diskFunction_toeplitz_finiteBlaschkeLp a g (mem_ball_zero_iff.mp (a k).property),
    finiteBlaschkeDisk_def,
    Finset.prod_eq_zero (Finset.mem_univ k) (blaschkeFactorDisk_self (a k : ℂ)), zero_mul]

/-- **Szegő kernel projection formula.** Projecting the normalized Szegő kernel `e_b` onto
`(takenakaMalmquistSpan a)ᗮ` produces `conj (finiteBlaschkeDisk a b)` times the next
Takenaka–Malmquist vector `takenakaMalmquist (Fin.snoc a b) (Fin.last n)`. -/
theorem starProjection_orthogonal_normalize_reproducingKernel_eq {n : ℕ}
    (a : Fin n → Metric.ball (0 : ℂ) 1) (b : Metric.ball (0 : ℂ) 1) :
    (takenakaMalmquistSpan a)ᗮ.starProjection
        (NormedSpace.normalize (HardySpace.reproducingKernel b)) =
      starRingEnd ℂ (finiteBlaschkeDisk a b) •
        takenakaMalmquist (Fin.snoc a b) (Fin.last n) := by
  set eb := NormedSpace.normalize (HardySpace.reproducingKernel b)
  set Q := (takenakaMalmquistSpan a)ᗮ.starProjection eb
  set R := starRingEnd ℂ (finiteBlaschkeDisk a b) •
    takenakaMalmquist (Fin.snoc a b) (Fin.last n)
  have hQmem : Q ∈ (takenakaMalmquistSpan a)ᗮ := Submodule.starProjection_apply_mem _ eb
  have hRmem : R ∈ (takenakaMalmquistSpan a)ᗮ := by
    refine Submodule.smul_mem _ _ ?_
    rw [takenakaMalmquist_last, orthogonal_takenakaMalmquistSpan_eq_range]
    exact ⟨eb, rfl⟩
  have hdiff : Q - R ∈ (takenakaMalmquistSpan a)ᗮ := Submodule.sub_mem _ hQmem hRmem
  rw [orthogonal_takenakaMalmquistSpan_eq_range] at hdiff
  obtain ⟨h, hh⟩ := hdiff
  have hh' : toeplitz (finiteBlaschkeLp a) h = Q - R := hh
  have hinner_diff : ⟪toeplitz (finiteBlaschkeLp a) h, Q - R⟫_ℂ = 0 := by
    have hy_orth : toeplitz (finiteBlaschkeLp a) h ∈ (takenakaMalmquistSpan a)ᗮ := by
      rw [orthogonal_takenakaMalmquistSpan_eq_range]
      exact ⟨h, rfl⟩
    have hQeq : ⟪toeplitz (finiteBlaschkeLp a) h, Q⟫_ℂ =
        ⟪toeplitz (finiteBlaschkeLp a) h, eb⟫_ℂ := by
      rw [← sub_eq_zero, ← inner_sub_right]
      have hsub : eb - Q = (takenakaMalmquistSpan a).starProjection eb := by
        rw [sub_eq_iff_eq_add]
        exact (Submodule.starProjection_add_starProjection_orthogonal
          (K := takenakaMalmquistSpan a) eb).symm
      rw [← neg_sub eb Q, inner_neg_right, hsub, neg_eq_zero]
      exact inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp hy_orth _
        (Submodule.starProjection_apply_mem _ eb))
    have hQval : ⟪toeplitz (finiteBlaschkeLp a) h, Q⟫_ℂ =
        starRingEnd ℂ (finiteBlaschkeDisk a b) * ⟪h, eb⟫_ℂ := by
      rw [hQeq, ← inner_conj_symm _ eb, HardySpace.inner_normalize_reproducingKernel,
        diskFunction_toeplitz_finiteBlaschkeLp a h (mem_ball_zero_iff.mp b.property),
        map_mul, map_mul, Complex.conj_ofReal, mul_left_comm,
        ← Complex.conj_ofReal √(1 - ‖(b : ℂ)‖ ^ 2), ← map_mul,
        ← HardySpace.inner_normalize_reproducingKernel, inner_conj_symm]
    have hRval : ⟪toeplitz (finiteBlaschkeLp a) h, R⟫_ℂ =
        starRingEnd ℂ (finiteBlaschkeDisk a b) * ⟪h, eb⟫_ℂ := by
      dsimp only [R]
      rw [inner_smul_right (toeplitz (finiteBlaschkeLp a) h)
          (takenakaMalmquist (Fin.snoc a b) (Fin.last n)) (starRingEnd ℂ (finiteBlaschkeDisk a b)),
        takenakaMalmquist_last,
        inner_toeplitz_eq_of_isInnerMultiplier (isInnerMultiplier_finiteBlaschkeLp a)]
    rw [inner_sub_right, hQval, hRval, sub_self]
  rw [hh', inner_self_eq_zero] at hinner_diff
  exact sub_eq_zero.mp hinner_diff

private lemma mem_range_toeplitz_finiteBlaschkeLp_iff_of_injective {n : ℕ}
    {a : Fin n → Metric.ball (0 : ℂ) 1} (ha : Function.Injective a) (f : HardySpace) :
    f ∈ (toeplitz (finiteBlaschkeLp a)).range ↔ ∀ k : Fin n, f.diskFunction (a k : ℂ) = 0 := by
  induction n generalizing f with
  | zero =>
    rw [finiteBlaschkeLp_zero, toeplitz_one_eq_id]
    refine ⟨fun _ k ↦ k.elim0, fun _ ↦ ?_⟩
    simp
  | succ n ih =>
    rw [← Fin.cons_self_tail a] at ha ⊢
    set b := a 0
    set a' := Fin.tail a
    have ha' : Function.Injective a' := ha.comp (Fin.succ_injective (n := n))
    have hne : ∀ k : Fin n, (a' k : ℂ) ≠ (b : ℂ) := fun k hk ↦ by
      have hk' : a' k = b := Subtype.ext hk
      have hinj : k.succ = (0 : Fin (n + 1)) := ha (by simpa [b, a'] using hk')
      exact Fin.succ_ne_zero k hinj
    constructor
    · rintro ⟨g, hg⟩ k
      have hg' : toeplitz (finiteBlaschkeLp (Fin.cons b a')) g = f := hg
      have hk : ‖(((Fin.cons b a' : Fin (n + 1) → Metric.ball (0 : ℂ) 1) k :
          Metric.ball (0 : ℂ) 1) : ℂ)‖ < 1 :=
        mem_ball_zero_iff.mp ((Fin.cons b a' : Fin (n + 1) → Metric.ball (0 : ℂ) 1) k).property
      rw [← hg', diskFunction_toeplitz_finiteBlaschkeLp (Fin.cons b a') g hk,
        finiteBlaschkeDisk_def,
        Finset.prod_eq_zero (Finset.mem_univ k) (blaschkeFactorDisk_self _), zero_mul]
    · intro hf
      have hf0 : f.diskFunction (b : ℂ) = 0 := by simpa using hf 0
      obtain ⟨h, hh⟩ := (mem_range_toeplitz_blaschkeFactorLp_iff b f).mpr hf0
      have hh' : toeplitz (blaschkeFactorLp b) h = f := hh
      have hh_zeros : ∀ k : Fin n, h.diskFunction (a' k : ℂ) = 0 := fun k ↦ by
        have hfk := hf k.succ
        rw [Fin.cons_succ, ← hh', diskFunction_toeplitz_blaschkeFactorLp b h
          (mem_ball_zero_iff.mp (a' k).property), mul_eq_zero] at hfk
        refine hfk.resolve_left ?_
        change blaschkeFactorDisk (b : ℂ) (a' k : ℂ) ≠ 0
        rw [blaschkeFactorDisk_def, div_ne_zero_iff]
        exact ⟨sub_ne_zero.mpr (hne k),
          one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
            (mem_ball_zero_iff.mp (a' k).property).le (mem_ball_zero_iff.mp b.property)⟩
      obtain ⟨g, hg⟩ := (ih ha' h).mpr hh_zeros
      have hg' : toeplitz (finiteBlaschkeLp a') g = h := hg
      refine ⟨g, ?_⟩
      change toeplitz (finiteBlaschkeLp (Fin.cons b a')) g = f
      rw [finiteBlaschkeLp_cons,
        toeplitz_mul_analytic (isInnerMultiplier_finiteBlaschkeLp a').mem_hardyMultiplierAlgebra,
        hg', hh']

/-- When all poles of `a` are distinct, the Takenaka–Malmquist model space coincides with the
span of the corresponding Szegő reproducing kernels. -/
theorem takenakaMalmquistSpan_eq_span_reproducingKernel_of_injective {n : ℕ}
    {a : Fin n → Metric.ball (0 : ℂ) 1} (ha : Function.Injective a) :
    takenakaMalmquistSpan a =
      Submodule.span ℂ (Set.range (fun k : Fin n ↦ HardySpace.reproducingKernel (a k))) := by
  set K := Submodule.span ℂ (Set.range (fun k : Fin n ↦ HardySpace.reproducingKernel (a k)))
  have hK_fd : FiniteDimensional ℂ K := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have hK_closed : IsClosed (K : Set HardySpace) := Submodule.isClosed_of_finiteDimensional _
  have : CompleteSpace K := hK_closed.completeSpace_coe
  have hK_orth : Kᗮ = (toeplitz (finiteBlaschkeLp a)).range := by
    ext f
    rw [mem_range_toeplitz_finiteBlaschkeLp_iff_of_injective ha, Submodule.mem_orthogonal]
    constructor
    · intro hf k
      rw [← HardySpace.inner_reproducingKernel (a k) f]
      exact hf _ (Submodule.subset_span ⟨k, rfl⟩)
    · intro hf u hu
      induction hu using Submodule.span_induction with
      | mem y hy =>
        rcases hy with ⟨k, rfl⟩
        rw [HardySpace.inner_reproducingKernel]
        exact hf k
      | zero => simp
      | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
      | smul c x _ hx => rw [inner_smul_left, hx, mul_zero]
  rw [← (takenakaMalmquistSpan a).orthogonal_orthogonal, ← K.orthogonal_orthogonal,
    orthogonal_takenakaMalmquistSpan_eq_range, hK_orth]

end ModelSpaces

/-! ### Non-degenerate and repeated-pole separation witnesses -/

section Witnesses

private lemma reproducingKernel_zero_eq_hardyBasis_zero :
    HardySpace.reproducingKernel (0 : Metric.ball (0 : ℂ) 1) = hardyBasis 0 := by
  refine hardyBasis.repr.injective (lp.ext (funext fun n ↦ ?_))
  rw [HardySpace.hardyBasis_repr_reproducingKernel, Metric.unitBall.coe_zero, map_zero]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [HilbertBasis.repr_self]
  · simp [zero_pow hn, HilbertBasis.repr_self, hn.symm]

/-- Positive witness on `(0, 1/2)`: the two-element Takenaka–Malmquist system is orthonormal. -/
theorem orthonormal_takenakaMalmquist_zero_half :
    Orthonormal ℂ (takenakaMalmquist ![0, ⟨(1 / 2 : ℂ), by
      rw [mem_ball_zero_iff]; norm_num⟩]) :=
  orthonormal_takenakaMalmquist _

/-- Positive witness on `(0, 1/2)`: projecting `e_{1/2}` orthogonally onto
`(takenakaMalmquistSpan ![0])ᗮ` scales `takenakaMalmquist ![0, 1/2] 1` by the Blaschke value
`1 / 2`. -/
theorem starProjection_orthogonal_normalize_reproducingKernel_half_eq :
    (takenakaMalmquistSpan (![0] : Fin 1 → Metric.ball (0 : ℂ) 1))ᗮ.starProjection
        (NormedSpace.normalize (HardySpace.reproducingKernel
          ⟨(1 / 2 : ℂ), by rw [mem_ball_zero_iff]; norm_num⟩)) =
      (1 / 2 : ℂ) • takenakaMalmquist (![0,
          ⟨(1 / 2 : ℂ), by rw [mem_ball_zero_iff]; norm_num⟩] :
          Fin 2 → Metric.ball (0 : ℂ) 1) 1 := by
  let w : Metric.ball (0 : ℂ) 1 := ⟨(1 / 2 : ℂ), by rw [mem_ball_zero_iff]; norm_num⟩
  change (takenakaMalmquistSpan (![0] : Fin 1 → Metric.ball (0 : ℂ) 1))ᗮ.starProjection
      (NormedSpace.normalize (HardySpace.reproducingKernel w)) =
    (1 / 2 : ℂ) • takenakaMalmquist (![0, w] : Fin 2 → Metric.ball (0 : ℂ) 1) 1
  have hsnoc : (![0, w] : Fin 2 → Metric.ball (0 : ℂ) 1) =
      Fin.snoc (![0] : Fin 1 → Metric.ball (0 : ℂ) 1) w := by
    ext i
    fin_cases i <;> rfl
  have hlast : (1 : Fin 2) = Fin.last 1 := rfl
  rw [hsnoc, hlast, starProjection_orthogonal_normalize_reproducingKernel_eq]
  have hB : finiteBlaschkeDisk (![0] : Fin 1 → Metric.ball (0 : ℂ) 1) (w : ℂ) = (1 / 2 : ℂ) := by
    rw [finiteBlaschkeDisk_def, Fin.prod_univ_one]
    simp [w]
  have hconj : starRingEnd ℂ (1 / 2 : ℂ) = 1 / 2 := by
    rw [map_div₀, map_one, map_ofNat]
  rw [hB, hconj, ← hsnoc, ← hlast]

/-- Non-degeneracy witness: `Q_0(e_{1/2}) ≠ takenakaMalmquist ![0, 1/2] 1`. -/
theorem starProjection_orthogonal_normalize_reproducingKernel_half_ne :
    (takenakaMalmquistSpan (![0] : Fin 1 → Metric.ball (0 : ℂ) 1))ᗮ.starProjection
        (NormedSpace.normalize (HardySpace.reproducingKernel
          ⟨(1 / 2 : ℂ), by rw [mem_ball_zero_iff]; norm_num⟩)) ≠
      takenakaMalmquist (![0,
          ⟨(1 / 2 : ℂ), by rw [mem_ball_zero_iff]; norm_num⟩] :
          Fin 2 → Metric.ball (0 : ℂ) 1) 1 := by
  let w : Metric.ball (0 : ℂ) 1 := ⟨(1 / 2 : ℂ), by rw [mem_ball_zero_iff]; norm_num⟩
  change (takenakaMalmquistSpan (![0] : Fin 1 → Metric.ball (0 : ℂ) 1))ᗮ.starProjection
      (NormedSpace.normalize (HardySpace.reproducingKernel w)) ≠
    takenakaMalmquist (![0, w] : Fin 2 → Metric.ball (0 : ℂ) 1) 1
  rw [starProjection_orthogonal_normalize_reproducingKernel_half_eq]
  intro heq
  have hnorm : ‖takenakaMalmquist (![0, w] : Fin 2 → Metric.ball (0 : ℂ) 1) 1‖ = 1 :=
    (orthonormal_takenakaMalmquist _).1 1
  have hnorm_eq := congrArg norm heq
  rw [norm_smul, hnorm] at hnorm_eq
  norm_num at hnorm_eq

/-- Repeated-pole witness on `(0, 0)`: the second Takenaka–Malmquist vector is `hardyBasis 1`. -/
theorem takenakaMalmquist_zero_zero_one_eq_hardyBasis_one :
    takenakaMalmquist (![0, 0] : Fin 2 → Metric.ball (0 : ℂ) 1) 1 = hardyBasis 1 := by
  have hsnoc : (![0, 0] : Fin 2 → Metric.ball (0 : ℂ) 1) =
      Fin.snoc (![0] : Fin 1 → Metric.ball (0 : ℂ) 1) 0 := by
    ext i
    fin_cases i <;> rfl
  have hlast : (1 : Fin 2) = Fin.last 1 := rfl
  have hnorm0 : NormedSpace.normalize (HardySpace.reproducingKernel (0 : Metric.ball (0 : ℂ) 1)) =
      hardyBasis 0 := by
    rw [HardySpace.normalize_reproducingKernel, Metric.unitBall.coe_zero, norm_zero]
    norm_num [reproducingKernel_zero_eq_hardyBasis_zero]
  rw [hsnoc, hlast, takenakaMalmquist_last, hnorm0, finiteBlaschkeLp_def, Fin.prod_univ_one]
  simp only [Matrix.cons_val_zero, blaschkeFactorLp_zero]
  exact toeplitz_fourierLp_one_hardyBasis 0

/-- Repeated-pole witness on `(0, 0)`: `takenakaMalmquist ![0, 0] 1` does not lie in
`span {hardyBasis 0}`. -/
theorem takenakaMalmquist_zero_zero_one_notMem_span_singleton :
    takenakaMalmquist (![0, 0] : Fin 2 → Metric.ball (0 : ℂ) 1) 1 ∉
      Submodule.span ℂ ({hardyBasis 0} : Set HardySpace) := by
  rw [takenakaMalmquist_zero_zero_one_eq_hardyBasis_one, Submodule.mem_span_singleton]
  rintro ⟨c, hc⟩
  have hinner := congrArg (fun x ↦ ⟪hardyBasis 1, x⟫_ℂ) hc
  have h01 : ⟪hardyBasis 1, hardyBasis 0⟫_ℂ = 0 := by
    rw [orthonormal_iff_ite.mp hardyBasis.orthonormal 1 0]
    simp
  have h11 : ⟪hardyBasis 1, hardyBasis 1⟫_ℂ = 1 := by
    rw [orthonormal_iff_ite.mp hardyBasis.orthonormal 1 1]
    simp
  rw [inner_smul_right, h01, h11, mul_zero] at hinner
  exact zero_ne_one hinner

/-- Sharpness witness: without injectivity, `takenakaMalmquistSpan ![0, 0]` strictly contains the
span of the reproducing kernels `{reproducingKernel 0}`. -/
theorem takenakaMalmquistSpan_zero_zero_ne_span_reproducingKernel :
    takenakaMalmquistSpan (![0, 0] : Fin 2 → Metric.ball (0 : ℂ) 1) ≠
      Submodule.span ℂ (Set.range (fun k : Fin 2 ↦
        HardySpace.reproducingKernel ((![0, 0] : Fin 2 → Metric.ball (0 : ℂ) 1) k))) := by
  intro heq
  have hmem : takenakaMalmquist (![0, 0] : Fin 2 → Metric.ball (0 : ℂ) 1) 1 ∈
      Submodule.span ℂ (Set.range (fun k : Fin 2 ↦
        HardySpace.reproducingKernel ((![0, 0] : Fin 2 → Metric.ball (0 : ℂ) 1) k))) := by
    rw [← heq]
    exact Submodule.subset_span ⟨1, rfl⟩
  have hspan : Submodule.span ℂ (Set.range (fun k : Fin 2 ↦
      HardySpace.reproducingKernel ((![0, 0] : Fin 2 → Metric.ball (0 : ℂ) 1) k))) =
      Submodule.span ℂ ({hardyBasis 0} : Set HardySpace) := by
    congr 1
    ext x
    simp only [Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨k, rfl⟩
      fin_cases k <;> exact reproducingKernel_zero_eq_hardyBasis_zero
    · rintro rfl
      exact ⟨0, reproducingKernel_zero_eq_hardyBasis_zero⟩
  rw [hspan] at hmem
  exact takenakaMalmquist_zero_zero_one_notMem_span_singleton hmem

end Witnesses

end TauCeti
