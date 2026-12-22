/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Algebra.Logarithm
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

import Mathlib.Analysis.Analytic.Uniqueness
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Algebra.Logarithm.Inverse

/-!
# Exponential and Logarithm on the Open Unit Ball and Unit Component

This module develops the global open-unit-ball inverse identity for the Banach-algebra logarithm
`NormedSpace.log`, its Mercator series representation and absolute convergence on `‖1 - f‖ < 1`,
scalar-shift criteria for membership in `Set.range NormedSpace.exp` over `ℝ` and `ℂ`, and the
topological structure of the exponential image and the identity connected component in the unit
group of a commutative Banach algebra.

## Main declarations

* `NormedSpace.log_eq_neg_tsum_inv_mul_one_sub_pow`,
  `NormedSpace.summable_norm_inv_add_one_smul_one_sub_pow`,
  `NormedSpace.summable_inv_add_one_smul_one_sub_pow`: Mercator series identity
  `log f = -∑' j, (j + 1)⁻¹ • (1 - f) ^ (j + 1)` and absolute/unconditional convergence for
  `‖1 - f‖ < 1`.
* `NormedSpace.exp_log_of_mem_ball`: `exp (log f) = f` on `Metric.ball (1 : A) 1` in any
  complete normed `ℚ`-algebra.
* `NormedSpace.smul_one_sub_eq_exp`, `NormedSpace.smul_one_sub_mem_range_exp`,
  `NormedSpace.add_smul_one_mem_range_exp`, `NormedSpace.neg_one_notMem_range_exp_real`:
  real scalar shifts `M • 1 - g` and `g + M • 1` into `Set.range exp` for `‖g‖ < M`, with
  real sign-sharpness witness `-(1 : ℝ) ∉ Set.range exp`.
* `NormedSpace.sub_smul_one_eq_exp`, `NormedSpace.sub_smul_one_mem_range_exp`:
  complex scalar shifts `g - c • 1` into `Set.range exp` for `‖g‖ < ‖c‖`.
* `NormedSpace.isOpen_range_exp`, `NormedSpace.isClopen_preimage_coe_range_exp`,
  `NormedSpace.connectedComponent_one_subset_preimage_range_exp`,
  `NormedSpace.isPathConnected_preimage_range_exp`,
  `NormedSpace.connectedComponent_one_eq_preimage_range_exp`,
  `NormedSpace.pathComponent_one_eq_preimage_range_exp`: openness of `Set.range exp`,
  clopenness of its unit preimage, and equality with the identity component in commutative real
  Banach algebras.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology

namespace NormedSpace

/-! ### Mercator series and open unit ball inverse -/

section Mercator

private lemma logSeries_term_succ_eq {A : Type*} [Ring A] [Algebra ℚ A] (f : A) (j : ℕ) :
    ((-1 : ℚ) ^ (j + 1 + 1) / ((j + 1 : ℕ) : ℚ)) • (f - 1) ^ (j + 1) =
      -(((j + 1 : ℚ)⁻¹) • (1 - f) ^ (j + 1)) := by
  have hsub : f - 1 = -(1 - f) := by rw [neg_sub]
  have hpow : (f - 1) ^ (j + 1) = ((-1 : ℚ) ^ (j + 1)) • (1 - f) ^ (j + 1) := by
    rw [hsub, neg_pow]
    simp [Algebra.smul_def]
  have hcoeff : (-1 : ℚ) ^ (j + 1 + 1) / ((j + 1 : ℕ) : ℚ) * (-1) ^ (j + 1) =
      -((j + 1 : ℚ)⁻¹) := by
    rw [div_mul_eq_mul_div, ← pow_add]
    have hodd : Odd (j + 1 + 1 + (j + 1)) := ⟨j + 1, by ring⟩
    rw [hodd.neg_one_pow, neg_div, one_div]
    norm_cast
  rw [hpow, smul_smul, hcoeff, neg_smul]

/-- In a Hausdorff topological `ℚ`-algebra, `NormedSpace.log f` agrees with the Mercator series
`-∑' j, (j + 1)⁻¹ • (1 - f) ^ (j + 1)`. -/
theorem log_eq_neg_tsum_inv_mul_one_sub_pow {A : Type*} [Ring A] [Algebra ℚ A]
    [TopologicalSpace A] [IsTopologicalRing A] [T2Space A] (f : A) :
    log f = -∑' j : ℕ, ((j + 1 : ℚ)⁻¹) • (1 - f) ^ (j + 1) := by
  rw [log_eq_tsum ℚ]
  let g : ℕ → A := fun n ↦ ((-1 : ℚ) ^ (n + 1) / n) • (f - 1) ^ n
  let h : ℕ → A := fun j ↦ ((j + 1 : ℚ)⁻¹) • (1 - f) ^ (j + 1)
  have hg_succ (j : ℕ) : g (j + 1) = -h j := logSeries_term_succ_eq f j
  have hsum_iff : Summable g ↔ Summable h := by
    rw [← summable_nat_add_iff (f := g) 1]
    simp_rw [hg_succ, summable_neg_iff]
  by_cases hh : Summable h
  · have hg : Summable g := hsum_iff.mpr hh
    change ∑' n : ℕ, g n = -∑' j : ℕ, h j
    rw [hg.tsum_eq_zero_add]
    have hg0 : g 0 = 0 := by simp [g]
    rw [hg0, zero_add]
    simp_rw [hg_succ, tsum_neg]
  · have hng : ¬Summable g := mt hsum_iff.mp hh
    change ∑' n : ℕ, g n = -∑' j : ℕ, h j
    rw [tsum_eq_zero_of_not_summable hng, tsum_eq_zero_of_not_summable hh, neg_zero]

/-- The Mercator series for `log f` is absolutely convergent whenever `‖1 - f‖ < 1`. -/
theorem summable_norm_inv_add_one_smul_one_sub_pow {A : Type*} [NormedRing A]
    [NormedAlgebra ℚ A] {f : A} (hf : ‖1 - f‖ < 1) :
    Summable fun j : ℕ ↦ ‖((j + 1 : ℚ)⁻¹) • (1 - f) ^ (j + 1)‖ := by
  have hgeom : Summable fun j : ℕ ↦ ‖1 - f‖ ^ (j + 1) :=
    (summable_geometric_of_lt_one (norm_nonneg _) hf).comp_injective Nat.succ_injective
  refine .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) hgeom
  have hq : ‖((j + 1 : ℚ)⁻¹)‖ ≤ 1 := by
    have hpos : (1 : ℝ) ≤ j + 1 := by
      exact_mod_cast Nat.succ_pos j
    rw [norm_inv, ← Rat.norm_cast_real]
    push_cast
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ hpos
  calc
    ‖((j + 1 : ℚ)⁻¹) • (1 - f) ^ (j + 1)‖
        ≤ ‖((j + 1 : ℚ)⁻¹)‖ * ‖(1 - f) ^ (j + 1)‖ := norm_smul_le _ _
    _ ≤ 1 * ‖(1 - f) ^ (j + 1)‖ := mul_le_mul_of_nonneg_right hq (norm_nonneg _)
    _ = ‖(1 - f) ^ (j + 1)‖ := one_mul _
    _ ≤ ‖1 - f‖ ^ (j + 1) := norm_pow_le' _ (Nat.succ_pos j)

/-- In a complete normed `ℚ`-algebra, the Mercator series for `log f` converges whenever
`‖1 - f‖ < 1`. -/
theorem summable_inv_add_one_smul_one_sub_pow {A : Type*} [NormedRing A] [NormedAlgebra ℚ A]
    [CompleteSpace A] {f : A} (hf : ‖1 - f‖ < 1) :
    Summable fun j : ℕ ↦ ((j + 1 : ℚ)⁻¹) • (1 - f) ^ (j + 1) :=
  (summable_norm_inv_add_one_smul_one_sub_pow hf).of_norm

end Mercator

section BallInverse

private lemma isPreconnected_ball_of_normedSpace_rat {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℚ E] [CompleteSpace E] (x₀ : E) (r : ℝ) : IsPreconnected (ball x₀ r) := by
  rcases le_or_gt r 0 with hr | hr
  · rw [ball_eq_empty.mpr hr]
    exact isPreconnected_empty
  · suffices hpc : IsPathConnected (ball x₀ r) from hpc.isConnected.isPreconnected
    refine ⟨x₀, mem_ball_self hr, fun {y} hy ↦ ?_⟩
    have hv : ‖y - x₀‖ < r := by simpa [mem_ball, dist_eq_norm] using hy
    let φ : ℚ → E := fun q ↦ q • (y - x₀)
    have hφ_lip : LipschitzWith ‖y - x₀‖₊ φ := by
      refine LipschitzWith.of_dist_le_mul fun q₁ q₂ ↦ ?_
      rw [dist_eq_norm, ← sub_smul, norm_smul, coe_nnNorm, ← dist_eq_norm, mul_comm]
    have hφ_uc : UniformContinuous φ := hφ_lip.uniformContinuous
    let de := Rat.isDenseEmbedding_coe_real
    let ue := Rat.isUniformEmbedding_coe_real
    let γ : ℝ → E := de.isDenseInducing.extend φ
    have hγ_uc : UniformContinuous γ :=
      uniformContinuous_uniformly_extend ue.isUniformInducing Rat.denseRange_cast hφ_uc
    have hγ_cont : Continuous γ := hγ_uc.continuous
    have hγ_rat (q : ℚ) : γ (q : ℝ) = q • (y - x₀) :=
      de.isDenseInducing.extend_eq hφ_uc.continuous q
    have hγ_bound (t : ℝ) : ‖γ t‖ ≤ |t| * ‖y - x₀‖ := by
      refine Rat.denseRange_cast.induction_on t ?_ fun q ↦ ?_
      · exact isClosed_le hγ_cont.norm (continuous_abs.mul continuous_const)
      · rw [hγ_rat q, norm_smul, ← Rat.norm_cast_real, Real.norm_eq_abs]
    refine ⟨{
      toFun := fun t ↦ x₀ + γ t
      continuous_toFun := continuous_const.add (hγ_cont.comp continuous_subtypeVal)
      source' := by
        have h0 : γ 0 = 0 := by simpa using hγ_rat 0
        simp [h0]
      target' := by
        have h1 : γ 1 = y - x₀ := by simpa using hγ_rat 1
        simp [h1] }, fun t ↦ ?_⟩
    have ht0 : 0 ≤ (t : ℝ) := t.property.1
    have ht1 : (t : ℝ) ≤ 1 := t.property.2
    rw [mem_ball, dist_eq_norm]
    change ‖x₀ + γ t - x₀‖ < r
    rw [add_sub_cancel_left]
    calc
      ‖γ t‖ ≤ |(t : ℝ)| * ‖y - x₀‖ := hγ_bound t
      _ = (t : ℝ) * ‖y - x₀‖ := by rw [abs_of_nonneg ht0]
      _ ≤ 1 * ‖y - x₀‖ := mul_le_mul_of_nonneg_right ht1 (norm_nonneg _)
      _ = ‖y - x₀‖ := one_mul _
      _ < r := hv

/-- On the open unit ball around `1` in a complete normed `ℚ`-algebra, `exp (log f) = f`. -/
theorem exp_log_of_mem_ball {A : Type*} [NormedRing A] [NormedAlgebra ℚ A] [CompleteSpace A]
    {f : A} (hf : f ∈ ball (1 : A) 1) : exp (log f) = f := by
  have hexp_log : AnalyticOnNhd ℚ (fun x : A ↦ exp (log x)) (ball (1 : A) 1) := by
    intro x hx
    have hx' : x ∈ eball (1 : A) 1 := by
      simpa [mem_eball, mem_ball, edist_dist] using ENNReal.ofReal_lt_one.mpr hx
    exact (exp_analytic (𝕂 := ℚ) (log x)).comp
      ((log_hasFPowerSeriesOnBall ℚ A).analyticAt_of_mem hx')
  have hid : AnalyticOnNhd ℚ (id : A → A) (ball (1 : A) 1) := fun x _ ↦ analyticAt_id
  exact hexp_log.eqOn_of_preconnected_of_eventuallyEq hid
    (isPreconnected_ball_of_normedSpace_rat (1 : A) 1) (mem_ball_self zero_lt_one)
    (eventually_exp_log A) hf

end BallInverse

/-! ### Scalar shifts into the exponential image -/

section RealShifts

attribute [local instance] TauCeti.normedAlgebraRatOfReal

/-- In a real Banach algebra `R`, if `‖g‖ < M`, then
`exp (Real.log M • 1 + log (1 - M⁻¹ • g)) = M • 1 - g`. -/
theorem smul_one_sub_eq_exp {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    {g : R} {M : ℝ} (hM : ‖g‖ < M) :
    exp (Real.log M • (1 : R) + log (1 - M⁻¹ • g)) = M • 1 - g := by
  have hM_pos : 0 < M := (norm_nonneg g).trans_lt hM
  have hM_ne : M ≠ 0 := hM_pos.ne'
  have hcomm : Commute (Real.log M • (1 : R)) (log (1 - M⁻¹ • g)) :=
    (Commute.one_left _).smul_left _
  have hball : 1 - M⁻¹ • g ∈ ball (1 : R) 1 := by
    rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg
      (inv_nonneg.mpr hM_pos.le), ← div_eq_inv_mul]
    exact (div_lt_one hM_pos).mpr hM
  rw [exp_add_of_commute hcomm, exp_real_smul_one, Real.exp_log hM_pos,
    exp_log_of_mem_ball hball, smul_mul_assoc, one_mul, smul_sub, smul_smul,
    mul_inv_cancel₀ hM_ne, one_smul]

/-- In a real Banach algebra `R`, if `‖g‖ < M`, then `M • 1 - g` lies in `Set.range exp`. -/
theorem smul_one_sub_mem_range_exp {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    [CompleteSpace R] {g : R} {M : ℝ} (hM : ‖g‖ < M) :
    M • (1 : R) - g ∈ Set.range (exp : R → R) :=
  ⟨Real.log M • (1 : R) + log (1 - M⁻¹ • g), smul_one_sub_eq_exp hM⟩

/-- In a real Banach algebra `R`, if `‖g‖ < M`, then `g + M • 1` lies in `Set.range exp`. -/
theorem add_smul_one_mem_range_exp {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    [CompleteSpace R] {g : R} {M : ℝ} (hM : ‖g‖ < M) :
    g + M • (1 : R) ∈ Set.range (exp : R → R) := by
  have hneg : ‖-g‖ < M := by simpa only [norm_neg] using hM
  simpa only [sub_neg_eq_add, add_comm] using smul_one_sub_mem_range_exp hneg

/-- Real sign-sharpness witness: `-(1 : ℝ)` is not in `Set.range (exp : ℝ → ℝ)`, showing that
`g - M • 1` need not lie in the exponential image of a real Banach algebra when `‖g‖ < M`. -/
theorem neg_one_notMem_range_exp_real : -(1 : ℝ) ∉ Set.range (exp : ℝ → ℝ) := by
  rintro ⟨x, hx⟩
  rw [← Real.exp_eq_exp_ℝ] at hx
  have hpos : (0 : ℝ) < -1 := hx ▸ Real.exp_pos x
  norm_num at hpos

end RealShifts

section ComplexShifts

/-- In a complex Banach algebra `A`, if `‖g‖ < ‖c‖`, then
`exp ((Real.pi * Complex.I + Complex.log c) • 1 + log (1 - c⁻¹ • g)) = g - c • 1`. -/
theorem sub_smul_one_eq_exp {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {g : A} {c : ℂ} (hc : ‖g‖ < ‖c‖) :
    exp ((Real.pi * Complex.I + Complex.log c) • (1 : A) + log (1 - c⁻¹ • g)) =
      g - c • (1 : A) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  have hc_pos : 0 < ‖c‖ := (norm_nonneg g).trans_lt hc
  have hc_ne : c ≠ 0 := norm_pos_iff.mp hc_pos
  have hcomm : Commute ((Real.pi * Complex.I + Complex.log c) • (1 : A)) (log (1 - c⁻¹ • g)) :=
    (Commute.one_left _).smul_left _
  have hball : 1 - c⁻¹ • g ∈ ball (1 : A) 1 := by
    rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, norm_inv,
      ← div_eq_inv_mul]
    exact (div_lt_one hc_pos).mpr hc
  have hscalar : exp ((Real.pi * Complex.I + Complex.log c) • (1 : A)) = (-c) • (1 : A) := by
    rw [← Algebra.algebraMap_eq_smul_one, ← algebraMap_exp_comm, ← Complex.exp_eq_exp_ℂ,
      Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_log hc_ne, neg_one_mul,
      Algebra.algebraMap_eq_smul_one]
  rw [exp_add_of_commute hcomm, hscalar, exp_log_of_mem_ball hball, smul_mul_assoc, one_mul,
    smul_sub, neg_smul, smul_smul, neg_mul, mul_inv_cancel₀ hc_ne, neg_smul, one_smul,
    sub_neg_eq_add, add_comm, sub_eq_add_neg]

/-- In a complex Banach algebra `A`, if `‖g‖ < ‖c‖`, then `g - c • 1` lies in
`Set.range exp`. -/
theorem sub_smul_one_mem_range_exp {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] {g : A} {c : ℂ} (hc : ‖g‖ < ‖c‖) :
    g - c • (1 : A) ∈ Set.range (exp : A → A) :=
  ⟨(Real.pi * Complex.I + Complex.log c) • (1 : A) + log (1 - c⁻¹ • g), sub_smul_one_eq_exp hc⟩

end ComplexShifts

/-! ### Clopenness and connected component of the identity -/

section CommutativeUnits

/-- In a commutative complete normed `ℚ`-algebra `B`, `Set.range (exp : B → B)` is open. -/
theorem isOpen_range_exp {B : Type*} [NormedCommRing B] [NormedAlgebra ℚ B] [CompleteSpace B] :
    IsOpen (Set.range (exp : B → B)) := by
  rw [isOpen_iff_forall_mem_open]
  rintro _ ⟨x, rfl⟩
  refine ⟨(fun z : B ↦ exp (-x) * z) ⁻¹' ball (1 : B) 1, ?_, ?_, ?_⟩
  · rintro z hz
    have hexp : exp (log (exp (-x) * z)) = exp (-x) * z := exp_log_of_mem_ball hz
    refine ⟨x + log (exp (-x) * z), ?_⟩
    rw [exp_add, hexp, ← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
  · exact isOpen_ball.preimage (continuous_const.mul continuous_id)
  · simp only [mem_preimage, ← exp_add, neg_add_cancel, exp_zero, mem_ball_self zero_lt_one]

/-- In a commutative complete normed `ℚ`-algebra `B`, the preimage of `Set.range exp` in `Bˣ`
is clopen. -/
theorem isClopen_preimage_coe_range_exp {B : Type*} [NormedCommRing B] [NormedAlgebra ℚ B]
    [CompleteSpace B] : IsClopen {u : Bˣ | (u : B) ∈ Set.range (exp : B → B)} := by
  let H : OpenSubgroup Bˣ :=
    { carrier := {u : Bˣ | (u : B) ∈ Set.range (exp : B → B)}
      one_mem' := ⟨0, exp_zero⟩
      mul_mem' := by
        rintro u v ⟨x, hx⟩ ⟨y, hy⟩
        exact ⟨x + y, by rw [Units.val_mul, ← hx, ← hy, exp_add]⟩
      inv_mem' := by
        rintro u ⟨x, hx⟩
        refine ⟨-x, ?_⟩
        calc
          exp (-x) = (u⁻¹ : Bˣ) * ((u : B) * exp (-x)) := by
            rw [← mul_assoc, Units.inv_mul, one_mul]
          _ = (u⁻¹ : Bˣ) := by rw [← hx, ← exp_add, add_neg_cancel, exp_zero, mul_one]
      isOpen' := isOpen_range_exp.preimage Units.continuous_val }
  exact H.isClopen

/-- In a commutative complete normed `ℚ`-algebra `B`, the connected component of `1` in `Bˣ` is
contained in the preimage of `Set.range exp`. -/
theorem connectedComponent_one_subset_preimage_range_exp {B : Type*} [NormedCommRing B]
    [NormedAlgebra ℚ B] [CompleteSpace B] :
    connectedComponent (1 : Bˣ) ⊆ {u : Bˣ | (u : B) ∈ Set.range (exp : B → B)} :=
  isClopen_preimage_coe_range_exp.connectedComponent_subset ⟨0, exp_zero⟩

end CommutativeUnits

section RealUnitsComponent

attribute [local instance] TauCeti.normedAlgebraRatOfReal

/-- In a real Banach algebra `B`, the preimage of `Set.range exp` in `Bˣ` is path-connected. -/
theorem isPathConnected_preimage_range_exp {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    [CompleteSpace B] :
    IsPathConnected {u : Bˣ | (u : B) ∈ Set.range (exp : B → B)} := by
  refine ⟨1, ⟨0, exp_zero⟩, fun {u} ⟨x, hx⟩ ↦ ?_⟩
  let γ : Path (1 : Bˣ) u :=
    { toFun := fun t ↦
        { val := exp ((t : ℝ) • x)
          inv := exp (-((t : ℝ) • x))
          val_inv := by
            rw [← exp_add_of_commute (Commute.neg_right (Commute.refl _)), add_neg_cancel,
              exp_zero]
          inv_val := by
            rw [← exp_add_of_commute (Commute.neg_left (Commute.refl _)), neg_add_cancel,
              exp_zero] }
      continuous_toFun := Units.continuous_iff.mpr
        ⟨exp_continuous.comp (continuous_subtypeVal.smul continuous_const),
          exp_continuous.comp (continuous_subtypeVal.smul continuous_const).neg⟩
      source' := Units.ext (by simp)
      target' := Units.ext (by simpa using hx) }
  exact ⟨γ, fun t ↦ ⟨(t : ℝ) • x, rfl⟩⟩

/-- In a commutative real Banach algebra `B`, the connected component of `1` in `Bˣ` equals the
preimage of `Set.range exp`. -/
theorem connectedComponent_one_eq_preimage_range_exp {B : Type*} [NormedCommRing B]
    [NormedAlgebra ℝ B] [CompleteSpace B] :
    connectedComponent (1 : Bˣ) = {u : Bˣ | (u : B) ∈ Set.range (exp : B → B)} :=
  Subset.antisymm connectedComponent_one_subset_preimage_range_exp
    (isPathConnected_preimage_range_exp.isConnected.isPreconnected.subset_connectedComponent
      ⟨0, exp_zero⟩)

/-- In a commutative real Banach algebra `B`, the path component of `1` in `Bˣ` equals the
preimage of `Set.range exp`. -/
theorem pathComponent_one_eq_preimage_range_exp {B : Type*} [NormedCommRing B]
    [NormedAlgebra ℝ B] [CompleteSpace B] :
    pathComponent (1 : Bˣ) = {u : Bˣ | (u : B) ∈ Set.range (exp : B → B)} :=
  Subset.antisymm
    ((pathComponent_subset_component (1 : Bˣ)).trans_eq
      connectedComponent_one_eq_preimage_range_exp)
    (isPathConnected_preimage_range_exp.subset_pathComponent ⟨0, exp_zero⟩)

end RealUnitsComponent

end NormedSpace
