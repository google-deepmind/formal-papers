/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Hamiltonian.AnalyticStrip
public import PaperLib.Dynamics.Hamiltonian.Diophantine

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Complex-Strip Fourier Analysis and Diophantine Homological Solver

This module develops periodic Fourier analysis on complex strips
`complexStrip ι s = {z : ι → ℂ | ∀ i, |(z i).im| < s}` and proves the quantitative
analytic Diophantine homological solver used in the Lagrangian-graph KAM Newton scheme.

## Main definitions
* `Dynamics.unitCube` — the unit cube `(0, 1]^ι ⊆ ℝ^ι`.
* `Dynamics.fourierMode` — the exponential mode `z ↦ exp (i ∑ j, k_j z_j)`.
* `Dynamics.stripFourierCoeff` — the `k`-th Fourier coefficient over `(0, 1]^ι`.
* `Dynamics.fourierSum` — the complex-strip Fourier series `∑' k, c_k e^{i k · z}`.
* `Dynamics.stripHomologicalSol` — the Fourier homological solution on a complex strip.

## Main results
* `Dynamics.norm_stripFourierCoeff_le` — contour-shift exponential decay
  `‖ĝ_k‖ ≤ M e^{-s |k|_1}` on `complexStrip ι s`.
* `Dynamics.analyticOnNhd_fourierSum` and `Dynamics.fderiv_fourierSum_apply` — power-series
  analyticity and termwise Fréchet differentiation of exponentially weighted Fourier series.
* `Dynamics.eq_fourierSum_of_differentiableOn_complexStrip` — Fourier reconstruction and free
  analyticity of bounded `2π`-periodic holomorphic maps on `complexStrip ι s`.
* `Dynamics.stripFourierCoeff_fderiv` — exact Fourier multiplier formula for directional
  derivatives (giving exact zero mean for all partial and directional derivatives).
* `Dynamics.stripHomologicalSol_spec` — existence, analyticity, periodicity, reality
  preservation, and Rüssmann quantitative norm bound on `complexStrip ι (s - σ)`.
* `Dynamics.eq_stripHomologicalSol_of_dirDeriv_eq` and `Dynamics.eq_zero_of_dirDeriv_eq_zero` —
  uniqueness of zero-mean periodic holomorphic solutions to `∂_ω w = g`.
-/

@[expose] public section

open scoped ComplexConjugate Topology ENNReal Matrix Interval
open MeasureTheory Set Filter

namespace Dynamics

section BasicDefs

/-- The half-open unit cube `(0, 1]^ι ⊆ ℝ^ι` used as a fundamental domain for `2π`-periodic
functions scaled by `2π`. -/
def unitCube (ι : Type*) : Set (ι → ℝ) :=
  Set.univ.pi fun _ ↦ Set.Ioc (0 : ℝ) 1

/-- Definitional formula for `Dynamics.unitCube`. -/
lemma unitCube_def (ι : Type*) :
    unitCube ι = Set.univ.pi fun _ ↦ Set.Ioc (0 : ℝ) 1 :=
  rfl

/-- Membership characterization for `Dynamics.unitCube`. -/
@[simp]
lemma mem_unitCube_iff {ι : Type*} {x : ι → ℝ} :
    x ∈ unitCube ι ↔ ∀ i : ι, x i ∈ Set.Ioc (0 : ℝ) 1 := by
  simp [unitCube]

/-- The unit cube has Lebesgue measure `1`. -/
lemma volume_unitCube (ι : Type*) [Fintype ι] :
    (volume : Measure (ι → ℝ)) (unitCube ι) = 1 := by
  rw [unitCube_def, MeasureTheory.volume_pi_pi]
  simp [Real.volume_Ioc]

/-- The unit cube has real Lebesgue measure `1`. -/
@[simp]
lemma volume_real_unitCube (ι : Type*) [Fintype ι] :
    (volume : Measure (ι → ℝ)).real (unitCube ι) = 1 := by
  simp [Measure.real, volume_unitCube]

/-- The complex exponential Fourier mode `z ↦ exp (i ∑ j, k_j z_j)`. -/
noncomputable def fourierMode {ι : Type*} [Fintype ι] (k : ι → ℤ) (z : ι → ℂ) : ℂ :=
  Complex.exp (Complex.I * ∑ i : ι, (k i : ℂ) * z i)

/-- Definitional formula for `Dynamics.fourierMode`. -/
lemma fourierMode_def {ι : Type*} [Fintype ι] (k : ι → ℤ) (z : ι → ℂ) :
    fourierMode k z = Complex.exp (Complex.I * ∑ i : ι, (k i : ℂ) * z i) :=
  rfl

/-- The zeroth Fourier mode is identically `1`. -/
@[simp]
lemma fourierMode_zero {ι : Type*} [Fintype ι] (z : ι → ℂ) :
    fourierMode (0 : ι → ℤ) z = 1 := by
  simp [fourierMode]

/-- Multiplicativity of `Dynamics.fourierMode` in the frequency index. -/
lemma fourierMode_add {ι : Type*} [Fintype ι] (k l : ι → ℤ) (z : ι → ℂ) :
    fourierMode (k + l) z = fourierMode k z * fourierMode l z := by
  simp only [fourierMode, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib,
    mul_add, Complex.exp_add]

/-- Negating the frequency index inverts `Dynamics.fourierMode`. -/
lemma fourierMode_neg {ι : Type*} [Fintype ι] (k : ι → ℤ) (z : ι → ℂ) :
    fourierMode (-k) z = (fourierMode k z)⁻¹ := by
  simp only [fourierMode, Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib,
    mul_neg, Complex.exp_neg]

/-- Multiplicativity of `Dynamics.fourierMode` in the spatial argument. -/
lemma fourierMode_add_right {ι : Type*} [Fintype ι] (k : ι → ℤ) (z w : ι → ℂ) :
    fourierMode k (z + w) = fourierMode k z * fourierMode k w := by
  simp only [fourierMode, Pi.add_apply, mul_add, Finset.sum_add_distrib, Complex.exp_add]

/-- Every Fourier mode is `2π`-periodic in each coordinate. -/
lemma fourierMode_add_twoPiLatticeComplex {ι : Type*} [Fintype ι] (k l : ι → ℤ) (z : ι → ℂ) :
    fourierMode k (z + twoPiLatticeComplex l) = fourierMode k z := by
  rw [fourierMode_add_right]
  have hexp : fourierMode k (twoPiLatticeComplex l) = 1 := by
    rw [fourierMode_def]
    have hsum : Complex.I * ∑ i : ι, (k i : ℂ) * twoPiLatticeComplex l i =
        ((∑ i : ι, k i * l i : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      simp only [twoPiLatticeComplex_apply, Int.cast_sum, Int.cast_mul, Finset.sum_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      push_cast; ring
    rw [hsum]
    exact Complex.exp_int_mul_two_pi_mul_I _
  rw [hexp, mul_one]

/-- Exact norm formula for `Dynamics.fourierMode`. -/
lemma norm_fourierMode {ι : Type*} [Fintype ι] (k : ι → ℤ) (z : ι → ℂ) :
    ‖fourierMode k z‖ = Real.exp (-∑ i : ι, (k i : ℝ) * (z i).im) := by
  rw [fourierMode_def, Complex.norm_exp]
  congr 1
  simp only [Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, one_mul, zero_sub,
    Complex.im_sum, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul, add_zero]

/-- On real vectors, every Fourier mode has unit norm. -/
@[simp]
lemma norm_fourierMode_ofRealVec {ι : Type*} [Fintype ι] (k : ι → ℤ) (x : ι → ℝ) :
    ‖fourierMode k (ofRealVec x)‖ = 1 := by
  rw [norm_fourierMode]
  simp [ofRealVec_apply]

/-- Exponential norm bound for `Dynamics.fourierMode` on a strip of half-width `r`. -/
lemma norm_fourierMode_le {ι : Type*} [Fintype ι] (k : ι → ℤ) {z : ι → ℂ} {r : ℝ}
    (hz : ∀ i : ι, |(z i).im| ≤ r) :
    ‖fourierMode k z‖ ≤ Real.exp (r * intL1Norm k) := by
  rw [norm_fourierMode]
  refine Real.exp_le_exp.mpr ?_
  rw [cast_intL1Norm, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h1 : -((k i : ℝ) * (z i).im) ≤ |(k i : ℝ) * (z i).im| := neg_le_abs _
  rw [abs_mul] at h1
  calc
    -((k i : ℝ) * (z i).im) ≤ |(k i : ℝ)| * |(z i).im| := h1
    _ ≤ |(k i : ℝ)| * r := mul_le_mul_of_nonneg_left (hz i) (abs_nonneg _)
    _ = r * |(k i : ℝ)| := mul_comm _ _

/-- Complex conjugation negates the frequency index of `Dynamics.fourierMode` on real inputs. -/
lemma conj_fourierMode_ofRealVec {ι : Type*} [Fintype ι] (k : ι → ℤ) (x : ι → ℝ) :
    conj (fourierMode k (ofRealVec x)) = fourierMode (-k) (ofRealVec x) := by
  rw [fourierMode_def, fourierMode_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_I, map_sum, map_intCast, ofRealVec_apply,
    Complex.conj_ofReal, Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib, mul_neg]

private lemma fourierMode_twoPi_eq_mFourier {ι : Type*} [Fintype ι] (k : ι → ℤ) (x : ι → ℝ) :
    fourierMode k (fun i ↦ ((2 * Real.pi * x i : ℝ) : ℂ)) =
      UnitAddTorus.mFourier k (fun i ↦ (x i : AddCircle (1 : ℝ))) := by
  rw [fourierMode_def, UnitAddTorus.mFourier, ContinuousMap.coe_mk, Finset.mul_sum,
    Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [AddCircle.fourier_coe_apply]
  congr 1
  push_cast; ring

/-- The `k`-th Fourier coefficient of a `2π`-periodic function `g : (ι → ℂ) → ℂ`, computed over
the unit cube `(0, 1]^ι`. -/
noncomputable def stripFourierCoeff {ι : Type*} [Fintype ι]
    (g : (ι → ℂ) → ℂ) (k : ι → ℤ) : ℂ :=
  ∫ x in unitCube ι,
    g (fun i ↦ ((2 * Real.pi * x i : ℝ) : ℂ)) *
      fourierMode (-k) (fun i ↦ ((2 * Real.pi * x i : ℝ) : ℂ))

/-- Definitional formula for `Dynamics.stripFourierCoeff`. -/
lemma stripFourierCoeff_def {ι : Type*} [Fintype ι] (g : (ι → ℂ) → ℂ) (k : ι → ℤ) :
    stripFourierCoeff g k =
      ∫ x in unitCube ι,
        g (fun i ↦ ((2 * Real.pi * x i : ℝ) : ℂ)) *
          fourierMode (-k) (fun i ↦ ((2 * Real.pi * x i : ℝ) : ℂ)) :=
  rfl

/-- All Fourier coefficients of the zero function vanish. -/
@[simp]
lemma stripFourierCoeff_zero_fun {ι : Type*} [Fintype ι] (k : ι → ℤ) :
    stripFourierCoeff (fun _ : ι → ℂ ↦ (0 : ℂ)) k = 0 := by
  simp [stripFourierCoeff]

/-- The zeroth Fourier coefficient of a constant function equals that constant. -/
@[simp]
lemma stripFourierCoeff_const_zero {ι : Type*} [Fintype ι] (c : ℂ) :
    stripFourierCoeff (fun _ : ι → ℂ ↦ c) 0 = c := by
  simp [stripFourierCoeff]

/-- Complex-strip Fourier series `z ↦ ∑' k, c k * fourierMode k z`. -/
noncomputable def fourierSum {ι : Type*} [Fintype ι]
    (c : (ι → ℤ) → ℂ) (z : ι → ℂ) : ℂ :=
  ∑' k : ι → ℤ, c k * fourierMode k z

/-- Definitional formula for `Dynamics.fourierSum`. -/
lemma fourierSum_def {ι : Type*} [Fintype ι] (c : (ι → ℤ) → ℂ) (z : ι → ℂ) :
    fourierSum c z = ∑' k : ι → ℤ, c k * fourierMode k z :=
  rfl

/-- The Fourier series with zero coefficients vanishes identically. -/
@[simp]
lemma fourierSum_zero {ι : Type*} [Fintype ι] (z : ι → ℂ) :
    fourierSum (fun _ : ι → ℤ ↦ (0 : ℂ)) z = 0 := by
  simp [fourierSum]

/-- Every Fourier series is `2π`-periodic on every set `U`. -/
lemma isTwoPiPeriodicOnC_fourierSum {ι : Type*} [Fintype ι]
    (c : (ι → ℤ) → ℂ) (U : Set (ι → ℂ)) :
    IsTwoPiPeriodicOnC (fourierSum c) U := by
  intro z _ l
  simp only [fourierSum, fourierMode_add_twoPiLatticeComplex]

/-- The complex-strip homological solution associated to frequency vector `ω` and right-hand
side `g`: the Fourier series with coefficients `homologicalFourierSol ω (stripFourierCoeff g)`. -/
noncomputable def stripHomologicalSol {ι : Type*} [Fintype ι]
    (ω : ι → ℝ) (g : (ι → ℂ) → ℂ) (z : ι → ℂ) : ℂ :=
  fourierSum (homologicalFourierSol ω (stripFourierCoeff g)) z

/-- Definitional formula for `Dynamics.stripHomologicalSol`. -/
lemma stripHomologicalSol_def {ι : Type*} [Fintype ι]
    (ω : ι → ℝ) (g : (ι → ℂ) → ℂ) (z : ι → ℂ) :
    stripHomologicalSol ω g z = fourierSum (homologicalFourierSol ω (stripFourierCoeff g)) z :=
  rfl

/-- The strip homological solution of the zero function vanishes identically. -/
@[simp]
lemma stripHomologicalSol_zero {ι : Type*} [Fintype ι] (ω : ι → ℝ) (z : ι → ℂ) :
    stripHomologicalSol ω (fun _ ↦ 0) z = 0 := by
  have hzero : stripFourierCoeff (fun _ : ι → ℂ ↦ (0 : ℂ)) = fun _ ↦ 0 :=
    funext stripFourierCoeff_zero_fun
  have hhom : homologicalFourierSol ω (fun _ : ι → ℤ ↦ (0 : ℂ)) = fun _ ↦ 0 :=
    funext (homologicalFourierSol_zero_fun ω)
  simp [stripHomologicalSol, hzero, hhom]

end BasicDefs

section ContourShift

private lemma summable_int_pow_natAbs {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℤ ↦ r ^ n.natAbs) := by
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨by simpa only [Int.natAbs_natCast] using summable_geometric_of_lt_one hr0 hr1,
    by simpa only [Int.natAbs_neg, Int.natAbs_natCast] using summable_geometric_of_lt_one hr0 hr1⟩

private def optionIntEquiv (α : Type*) : (Option α → ℤ) ≃ ℤ × (α → ℤ) where
  toFun k := (k none, fun a ↦ k (some a))
  invFun p x := match x with
    | none => p.1
    | some a => p.2 a
  left_inv k := by ext x; cases x <;> rfl
  right_inv p := by ext <;> rfl

/-- Summability of `k ↦ r ^ intL1Norm k` over `ι → ℤ` for `0 ≤ r < 1`. -/
theorem summable_pow_intL1Norm {ι : Type*} [Fintype ι] {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun k : ι → ℤ ↦ r ^ intL1Norm k) := by
  refine Fintype.induction_empty_option
    (P := fun α _ ↦ Summable (fun k : α → ℤ ↦ r ^ intL1Norm k)) ?_ ?_ ?_ ι
  · intro α β _ e ih
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    let E : (β → ℤ) ≃ (α → ℤ) :=
      { toFun k := k ∘ e
        invFun k := k ∘ e.symm
        left_inv k := by ext b; simp
        right_inv k := by ext a; simp }
    have hfun : (fun k : β → ℤ ↦ r ^ intL1Norm k) = (fun k : α → ℤ ↦ r ^ intL1Norm k) ∘ E := by
      ext k; simp [E, intL1Norm_comp_equiv e k]
    rw [hfun]; exact E.summable_iff.mpr ih
  · exact Summable.of_finite
  · intro α _ ih
    let E := optionIntEquiv α
    let prodFn : ℤ × (α → ℤ) → ℝ := fun p ↦ r ^ p.1.natAbs * r ^ intL1Norm p.2
    have hprod : Summable prodFn :=
      (summable_int_pow_natAbs hr0 hr1).mul_of_nonneg ih
        (fun _ ↦ pow_nonneg hr0 _) (fun _ ↦ pow_nonneg hr0 _)
    have hfun : (fun k : Option α → ℤ ↦ r ^ intL1Norm k) = prodFn ∘ E := by
      ext k
      change r ^ intL1Norm k = r ^ (k none).natAbs * r ^ intL1Norm (fun a ↦ k (some a))
      rw [intL1Norm_def, Fintype.sum_option, pow_add]; rfl
    rw [hfun]; exact E.summable_iff.mpr hprod

@[instance_reducible]
private def uniqueSubtypeEq {ι : Type*} (i : ι) : Unique {j : ι // j = i} where
  default := ⟨i, rfl⟩
  uniq := fun ⟨_, hj⟩ ↦ Subtype.ext hj

private def splitCoordEquiv {ι : Type*} [DecidableEq ι] (i : ι) :
    (ι → ℝ) ≃ᵐ ({j : ι // j ≠ i} → ℝ) × ℝ :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ ℝ) (fun j ↦ j = i)).trans
    (((@MeasurableEquiv.funUnique {j : ι // j = i} ℝ (uniqueSubtypeEq i) _).prodCongr
      (MeasurableEquiv.refl _)).trans MeasurableEquiv.prodComm)

private lemma splitCoordEquiv_apply {ι : Type*} [DecidableEq ι] (i : ι) (x : ι → ℝ) :
    splitCoordEquiv i x = (fun j : {j : ι // j ≠ i} ↦ x j.val, x i) := rfl

private lemma splitCoordEquiv_symm_apply {ι : Type*} [DecidableEq ι] (i : ι)
    (y : {j : ι // j ≠ i} → ℝ) (t : ℝ) (j : ι) :
    (splitCoordEquiv i).symm (y, t) j = if hj : j = i then t else y ⟨j, hj⟩ := by
  by_cases hj : j = i
  · subst hj
    simp [splitCoordEquiv, MeasurableEquiv.piEquivPiSubtypeProd, MeasurableEquiv.funUnique,
      MeasurableEquiv.prodCongr, MeasurableEquiv.prodComm]
  · simp [splitCoordEquiv, MeasurableEquiv.piEquivPiSubtypeProd, MeasurableEquiv.funUnique,
      MeasurableEquiv.prodCongr, MeasurableEquiv.prodComm, hj]

private lemma volume_preserving_splitCoordEquiv {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    MeasurePreserving (splitCoordEquiv i)
      (volume : Measure (ι → ℝ))
      ((volume : Measure ({j : ι // j ≠ i} → ℝ)).prod (volume : Measure ℝ)) := by
  have h1 := MeasureTheory.measurePreserving_piEquivPiSubtypeProd
    (fun _ : ι ↦ (volume : Measure ℝ)) (fun j ↦ j = i)
  have h2 : MeasurePreserving
      (@MeasurableEquiv.funUnique {j : ι // j = i} ℝ (uniqueSubtypeEq i) _)
      (@Measure.pi {j : ι // j = i} (fun _ ↦ ℝ) (Subtype.fintype fun j : ι ↦ j = i) _
        (fun _ ↦ volume)) volume := by
    have h2' := @MeasureTheory.measurePreserving_funUnique ℝ _ volume {j : ι // j = i}
      (uniqueSubtypeEq i)
    convert h2' using 1
    exact congrArg (fun inst ↦ @Measure.pi {j : ι // j = i} (fun _ ↦ ℝ) inst _ (fun _ ↦ volume))
      (Subsingleton.elim _ _)
  have h3 := h2.prod (MeasurePreserving.id (volume : Measure ({j : ι // j ≠ i} → ℝ)))
  have h4 : MeasurePreserving
      (MeasurableEquiv.prodComm :
        ℝ × ({j : ι // j ≠ i} → ℝ) ≃ᵐ ({j : ι // j ≠ i} → ℝ) × ℝ)
      ((volume : Measure ℝ).prod (volume : Measure ({j : ι // j ≠ i} → ℝ)))
      ((volume : Measure ({j : ι // j ≠ i} → ℝ)).prod (volume : Measure ℝ)) :=
    Measure.measurePreserving_swap
  exact h4.comp (h3.comp h1)

private lemma setIntegral_unitCube_split {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι)
    {F : (ι → ℝ) → ℂ} (hF : Continuous F) :
    ∫ x in unitCube ι, F x =
      ∫ y in unitCube {j : ι // j ≠ i},
        ∫ t in (0 : ℝ)..1, F (fun j ↦ if hj : j = i then t else y ⟨j, hj⟩) := by
  let e := splitCoordEquiv i
  have hmp : MeasurePreserving e (volume : Measure (ι → ℝ))
      ((volume : Measure ({j : ι // j ≠ i} → ℝ)).prod (volume : Measure ℝ)) :=
    volume_preserving_splitCoordEquiv i
  have hpre : e ⁻¹' (unitCube {j : ι // j ≠ i} ×ˢ Set.Ioc (0 : ℝ) 1) = unitCube ι := by
    ext x
    simp only [Set.mem_preimage, Set.mem_prod, mem_unitCube_iff, e, splitCoordEquiv_apply]
    constructor
    · rintro ⟨h1, h2⟩ j; by_cases hj : j = i
      · subst hj; exact h2
      · exact h1 ⟨j, hj⟩
    · intro h; exact ⟨fun ⟨j, _⟩ ↦ h j, h i⟩
  have hFcomp : Continuous (F ∘ e.symm) := by
    refine hF.comp (continuous_pi fun j ↦ ?_)
    have hfun : (fun p : ({j : ι // j ≠ i} → ℝ) × ℝ ↦ e.symm p j) =
        fun p ↦ if hj : j = i then p.2 else p.1 ⟨j, hj⟩ := by
      ext ⟨y, t⟩; exact splitCoordEquiv_symm_apply i y t j
    rw [hfun]
    by_cases hj : j = i
    · simp only [hj, ↓reduceDIte]; exact continuous_snd
    · simp only [hj, ↓reduceDIte]
      exact (continuous_apply (⟨j, hj⟩ : {j : ι // j ≠ i})).comp continuous_fst
  have hint : IntegrableOn (F ∘ e.symm)
      (unitCube {j : ι // j ≠ i} ×ˢ Set.Ioc (0 : ℝ) 1) (volume.prod volume) := by
    have hsub : unitCube {j : ι // j ≠ i} ×ˢ Set.Ioc (0 : ℝ) 1 ⊆
        (Set.univ.pi fun _ : {j : ι // j ≠ i} ↦ Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc (0 : ℝ) 1 :=
      Set.prod_mono (Set.pi_mono fun _ _ ↦ Set.Ioc_subset_Icc_self) Set.Ioc_subset_Icc_self
    have hcomp_set : IsCompact
        ((Set.univ.pi fun _ : {j : ι // j ≠ i} ↦ Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc (0 : ℝ) 1) :=
      (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod isCompact_Icc
    exact (hFcomp.continuousOn.integrableOn_compact hcomp_set).mono_set hsub
  have hmap : ∫ p in unitCube {j : ι // j ≠ i} ×ˢ Set.Ioc (0 : ℝ) 1, (F ∘ e.symm) p
      ∂((volume : Measure ({j : ι // j ≠ i} → ℝ)).prod (volume : Measure ℝ)) =
      ∫ x in unitCube ι, F x := by
    have h1 := MeasureTheory.setIntegral_map_equiv (μ := (volume : Measure (ι → ℝ))) e
      (F ∘ e.symm) (unitCube {j : ι // j ≠ i} ×ˢ Set.Ioc (0 : ℝ) 1)
    rw [hmp.map_eq, hpre] at h1
    simpa only [Function.comp_apply, MeasurableEquiv.symm_apply_apply] using h1
  rw [← hmap, MeasureTheory.setIntegral_prod (F ∘ e.symm) hint]
  refine MeasureTheory.setIntegral_congr_fun
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) fun y _ ↦ ?_
  rw [intervalIntegral.integral_of_le zero_le_one]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
  exact congrArg F (funext (splitCoordEquiv_symm_apply i y t))

private lemma abs_le_of_mem_uIcc_zero {b y : ℝ} (hy : y ∈ [[(0 : ℝ), b]]) : |y| ≤ |b| := by
  rcases le_total 0 b with h0 | h0
  · rw [Set.uIcc_of_le h0] at hy; rw [abs_of_nonneg hy.1, abs_of_nonneg h0]; exact hy.2
  · rw [Set.uIcc_of_ge h0] at hy; rw [abs_of_nonpos hy.2, abs_of_nonpos h0]; linarith [hy.1]

private lemma intervalIntegral_shift_im_of_periodic {s a : ℝ} (ha : |a| < s)
    {Φ : ℂ → ℂ} (hΦ : DifferentiableOn ℂ Φ {ζ : ℂ | |ζ.im| < s})
    (hper : ∀ ζ : ℂ, |ζ.im| < s → Φ (ζ + (2 * Real.pi : ℂ)) = Φ ζ) :
    ∫ t in (0 : ℝ)..1, Φ ((2 * Real.pi * t : ℝ) : ℂ) =
      ∫ t in (0 : ℝ)..1, Φ (((2 * Real.pi * t : ℝ) : ℂ) + (a : ℂ) * Complex.I) := by
  let Ψ : ℂ → ℂ := fun ζ ↦ Φ ((2 * Real.pi : ℂ) * ζ)
  let c : ℝ := a / (2 * Real.pi)
  let w : ℂ := 1 + (c : ℂ) * Complex.I
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hwre : w.re = 1 := by simp [w, Complex.add_re, Complex.mul_re]
  have hwim : w.im = c := by simp [w, Complex.add_im, Complex.mul_im]
  have him_lt_of_uIcc : ∀ y : ℝ, y ∈ [[(0 : ℝ), c]] → 2 * Real.pi * |y| < s := by
    intro y hy
    have hle : |y| ≤ |c| := abs_le_of_mem_uIcc_zero hy
    have hc_abs : |c| = |a| / (2 * Real.pi) := by simp [c, abs_div, abs_of_pos h2pi_pos]
    calc
      2 * Real.pi * |y| ≤ 2 * Real.pi * (|a| / (2 * Real.pi)) := by
        rw [← hc_abs]; exact mul_le_mul_of_nonneg_left hle h2pi_pos.le
      _ = |a| := mul_div_cancel₀ _ h2pi_pos.ne'
      _ < s := ha
  have hdiff : DifferentiableOn ℂ Ψ ([[(0 : ℂ).re, w.re]] ×ℂ [[(0 : ℂ).im, w.im]]) := by
    intro ζ hζ
    have him_mem : ζ.im ∈ [[(0 : ℝ), c]] := by simpa [hwim] using hζ.2
    have him_lt : |((2 * Real.pi : ℂ) * ζ).im| < s := by
      have him_eq : ((2 * Real.pi : ℂ) * ζ).im = 2 * Real.pi * ζ.im := by
        have hcast : (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
        rw [hcast, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      rw [him_eq, abs_mul, abs_of_pos h2pi_pos]
      exact him_lt_of_uIcc ζ.im him_mem
    have hopen : IsOpen {z : ℂ | |z.im| < s} :=
      isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
    exact (((hΦ _ him_lt).differentiableAt (hopen.mem_nhds him_lt)).comp ζ
      (differentiableAt_id.const_mul _)).differentiableWithinAt
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn Ψ 0 w hdiff
  have hvert :
      (∫ y : ℝ in (0 : ℝ)..w.im, Ψ ((1 : ℝ) + (y : ℂ) * Complex.I)) =
        ∫ y : ℝ in (0 : ℝ)..w.im, Ψ (0 + (y : ℂ) * Complex.I) := by
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [hwim] at hy
    have him_lt : |((2 * Real.pi : ℂ) * ((y : ℂ) * Complex.I)).im| < s := by
      have him_eq : ((2 * Real.pi : ℂ) * ((y : ℂ) * Complex.I)).im = 2 * Real.pi * y := by
        have hcast : (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
        rw [hcast]; simp [Complex.mul_im]
      rw [him_eq, abs_mul, abs_of_pos h2pi_pos]
      exact him_lt_of_uIcc y hy
    have hmul : (2 * Real.pi : ℂ) * ((1 : ℝ) + (y : ℂ) * Complex.I) =
        (2 * Real.pi : ℂ) * ((y : ℂ) * Complex.I) + (2 * Real.pi : ℂ) := by push_cast; ring
    have hmul0 : (2 * Real.pi : ℂ) * (0 + (y : ℂ) * Complex.I) =
        (2 * Real.pi : ℂ) * ((y : ℂ) * Complex.I) := by ring
    change Φ ((2 * Real.pi : ℂ) * ((1 : ℝ) + (y : ℂ) * Complex.I)) =
      Φ ((2 * Real.pi : ℂ) * (0 + (y : ℂ) * Complex.I))
    rw [hmul, hmul0]; exact hper _ him_lt
  simp only [Complex.zero_re, Complex.zero_im, hwre, Complex.ofReal_zero, zero_mul,
    add_zero] at hrect
  rw [hvert, add_sub_cancel_right] at hrect
  have heq : (∫ x : ℝ in (0 : ℝ)..1, Ψ (x : ℂ)) =
      ∫ x : ℝ in (0 : ℝ)..1, Ψ ((x : ℂ) + (w.im : ℂ) * Complex.I) := sub_eq_zero.mp hrect
  refine Eq.trans ?_ (heq.trans ?_)
  · refine intervalIntegral.integral_congr fun t _ ↦ ?_
    change Φ ((2 * Real.pi * t : ℝ) : ℂ) = Φ ((2 * Real.pi : ℂ) * (t : ℂ)); push_cast; rfl
  · refine intervalIntegral.integral_congr fun t _ ↦ ?_
    change Φ ((2 * Real.pi : ℂ) * ((t : ℂ) + (w.im : ℂ) * Complex.I)) =
      Φ (((2 * Real.pi * t : ℝ) : ℂ) + (a : ℂ) * Complex.I)
    rw [hwim]; congr 1
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast h2pi_pos.ne'
    simp only [c]; push_cast; field_simp [hpi]

private lemma stripFourierCoeff_shift_im {ι : Type*} [Fintype ι] {s : ℝ} (hs : 0 < s)
    {g : (ι → ℂ) → ℂ} (hg_diff : DifferentiableOn ℂ g (complexStrip ι s))
    (hg_per : IsTwoPiPeriodicOnC g (complexStrip ι s))
    (k : ι → ℤ) {η : ι → ℝ} (hη : ∀ i : ι, |η i| < s) :
    stripFourierCoeff g k =
      ∫ x in unitCube ι,
        g (fun i ↦ ((2 * Real.pi * x i : ℝ) : ℂ) + (η i : ℂ) * Complex.I) *
          fourierMode (-k) (fun i ↦ ((2 * Real.pi * x i : ℝ) : ℂ) + (η i : ℂ) * Complex.I) := by
  classical
  let shiftVec : Finset ι → (ι → ℝ) → (ι → ℂ) := fun S x j ↦
    ((2 * Real.pi * x j : ℝ) : ℂ) + (if j ∈ S then (η j : ℂ) * Complex.I else 0)
  have hmem : ∀ (S : Finset ι) (x : ι → ℝ), shiftVec S x ∈ complexStrip ι s := by
    intro S x; rw [mem_complexStrip_iff]; intro i
    by_cases hi : i ∈ S
    · simp only [shiftVec, hi, ↓reduceIte, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
      exact hη i
    · simp only [shiftVec, hi, ↓reduceIte, add_zero, Complex.ofReal_im, abs_zero]; exact hs
  have hcont : ∀ S : Finset ι, Continuous (fun x : ι → ℝ ↦
      g (shiftVec S x) * fourierMode (-k) (shiftVec S x)) := by
    intro S
    have hshift_cont : Continuous (shiftVec S) :=
      continuous_pi fun j ↦
        (Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_apply j))).add continuous_const
    have hg_cont : Continuous (fun x ↦ g (shiftVec S x)) :=
      hg_diff.continuousOn.comp_continuous hshift_cont (hmem S)
    have hm_cont : Continuous (fun x ↦ fourierMode (-k) (shiftVec S x)) := by
      unfold fourierMode; fun_prop
    exact hg_cont.mul hm_cont
  suffices hstep : ∀ S : Finset ι,
      stripFourierCoeff g k =
        ∫ x in unitCube ι, g (shiftVec S x) * fourierMode (-k) (shiftVec S x) by
    simpa [shiftVec] using hstep Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp [stripFourierCoeff, shiftVec]
  | @insert i S hi ih =>
    rw [ih, setIntegral_unitCube_split i (hcont S),
      setIntegral_unitCube_split i (hcont (insert i S))]
    refine MeasureTheory.setIntegral_congr_fun
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) fun y _ ↦ ?_
    let base : ℂ → (ι → ℂ) := fun ζ j ↦
      if hj : j = i then ζ
      else ((2 * Real.pi * y ⟨j, hj⟩ : ℝ) : ℂ) + (if j ∈ S then (η j : ℂ) * Complex.I else 0)
    let Φ : ℂ → ℂ := fun ζ ↦ g (base ζ) * fourierMode (-k) (base ζ)
    have hbase_mem : ∀ ζ : ℂ, |ζ.im| < s → base ζ ∈ complexStrip ι s := by
      intro ζ hζ; rw [mem_complexStrip_iff]; intro j
      by_cases hj : j = i
      · simp only [base, hj, ↓reduceDIte]; exact hζ
      · simp only [base, hj, ↓reduceDIte]
        by_cases hjS : j ∈ S
        · simp only [hjS, ↓reduceIte, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
            Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
          exact hη j
        · simp only [hjS, ↓reduceIte, add_zero, Complex.ofReal_im, abs_zero]; exact hs
    have hbase_diff : ∀ ζ : ℂ, DifferentiableAt ℂ base ζ := fun ζ ↦
      differentiableAt_pi.mpr fun j ↦ by
        by_cases hj : j = i
        · simp only [base, hj, ↓reduceDIte]; exact differentiableAt_id
        · simp only [base, hj, ↓reduceDIte]; exact differentiableAt_const _
    have hΦ_diff : DifferentiableOn ℂ Φ {ζ : ℂ | |ζ.im| < s} := by
      intro ζ hζ
      have hg_at : DifferentiableAt ℂ (fun w ↦ g (base w)) ζ :=
        ((hg_diff _ (hbase_mem ζ hζ)).differentiableAt
          ((isOpen_complexStrip s).mem_nhds (hbase_mem ζ hζ))).comp ζ (hbase_diff ζ)
      have hm_at : DifferentiableAt ℂ (fun w ↦ fourierMode (-k) (base w)) ζ :=
        (DifferentiableAt.fun_sum fun j _ ↦
          ((differentiableAt_pi.mp (hbase_diff ζ)) j).const_mul _).const_mul _ |>.cexp
      exact (hg_at.mul hm_at).differentiableWithinAt
    have hΦ_per : ∀ ζ : ℂ, |ζ.im| < s → Φ (ζ + (2 * Real.pi : ℂ)) = Φ ζ := by
      intro ζ hζ
      have hbase_shift : base (ζ + (2 * Real.pi : ℂ)) =
          base ζ + twoPiLatticeComplex (Pi.single i 1) := by
        ext j; by_cases hj : j = i
        · subst hj; simp [base, twoPiLatticeComplex_apply]
        · simp [base, twoPiLatticeComplex_apply, hj]
      simp only [Φ, hbase_shift]
      rw [hg_per (base ζ) (hbase_mem ζ hζ) (Pi.single i 1),
        fourierMode_add_twoPiLatticeComplex]
    have hshift := intervalIntegral_shift_im_of_periodic (hη i) hΦ_diff hΦ_per
    refine Eq.trans ?_ (hshift.trans ?_)
    · refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have harg : shiftVec S (fun j ↦ if hj : j = i then t else y ⟨j, hj⟩) =
          base ((2 * Real.pi * t : ℝ) : ℂ) := by
        ext j; by_cases hj : j = i
        · subst hj; simp [shiftVec, base, hi]
        · simp [shiftVec, base, hj]
      change g (shiftVec S _) * fourierMode (-k) (shiftVec S _) = Φ _
      simp only [Φ, harg]
    · refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have harg : shiftVec (insert i S) (fun j ↦ if hj : j = i then t else y ⟨j, hj⟩) =
          base (((2 * Real.pi * t : ℝ) : ℂ) + (η i : ℂ) * Complex.I) := by
        ext j; by_cases hj : j = i
        · subst hj; simp [shiftVec, base]
        · simp [shiftVec, base, hj]
      change Φ _ = g (shiftVec (insert i S) _) * fourierMode (-k) (shiftVec (insert i S) _)
      simp only [Φ, harg]

/-- Exponential decay of Fourier coefficients on a complex strip: if `g` is holomorphic,
`2π`-periodic, and bounded by `M` on `complexStrip ι s`, then
`‖stripFourierCoeff g k‖ ≤ M * exp (-s * |k|_1)`. -/
theorem norm_stripFourierCoeff_le {ι : Type*} [Fintype ι] {s M : ℝ} (hs : 0 < s)
    {g : (ι → ℂ) → ℂ} (hg_diff : DifferentiableOn ℂ g (complexStrip ι s))
    (hg_per : IsTwoPiPeriodicOnC g (complexStrip ι s))
    (hg_bd : ∀ z ∈ complexStrip ι s, ‖g z‖ ≤ M) (k : ι → ℤ) :
    ‖stripFourierCoeff g k‖ ≤ M * Real.exp (-s * intL1Norm k) := by
  have hbound : ∀ r : ℝ, 0 < r → r < s →
      ‖stripFourierCoeff g k‖ ≤ M * Real.exp (-r * intL1Norm k) := by
    intro r hr0 hrs
    let η : ι → ℝ := fun i ↦ if 0 ≤ k i then -r else r
    have hη : ∀ i : ι, |η i| < s := fun i ↦ by
      by_cases hi : 0 ≤ k i
      · simp [η, hi, abs_neg, abs_of_pos hr0, hrs]
      · simp [η, hi, abs_of_pos hr0, hrs]
    rw [stripFourierCoeff_shift_im hs hg_diff hg_per k hη]
    have hvol : (volume : Measure (ι → ℝ)) (unitCube ι) < ⊤ := by
      rw [volume_unitCube]; exact ENNReal.one_lt_top
    have hae : ∀ᵐ x ∂(volume : Measure (ι → ℝ)).restrict (unitCube ι),
        ‖g (fun i ↦ ((2 * Real.pi * x i : ℝ) : ℂ) + (η i : ℂ) * Complex.I) *
          fourierMode (-k) (fun i ↦ ((2 * Real.pi * x i : ℝ) : ℂ) + (η i : ℂ) * Complex.I)‖ ≤
          M * Real.exp (-r * intL1Norm k) := by
      refine Filter.Eventually.of_forall fun x ↦ ?_
      set z : ι → ℂ := fun i ↦ ((2 * Real.pi * x i : ℝ) : ℂ) + (η i : ℂ) * Complex.I
      have hz_im : ∀ i : ι, (z i).im = η i := fun i ↦ by simp [z, Complex.add_im, Complex.mul_im]
      have hz_mem : z ∈ complexStrip ι s := by
        rw [mem_complexStrip_iff]; intro i; rw [hz_im i]; exact hη i
      have hmode : ‖fourierMode (-k) z‖ = Real.exp (-r * intL1Norm k) := by
        rw [norm_fourierMode]; congr 1
        rw [cast_intL1Norm, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Pi.neg_apply, Int.cast_neg, neg_mul, neg_neg, hz_im i]
        by_cases hi : 0 ≤ k i
        · have hi' : (0 : ℝ) ≤ (k i : ℝ) := by exact_mod_cast hi
          simp only [η, hi, ↓reduceIte, abs_of_nonneg hi']; ring
        · have hi' : (k i : ℝ) < 0 := by
            have hlt : k i < 0 := not_le.mp hi
            exact_mod_cast hlt
          simp only [η, hi, ↓reduceIte, abs_of_neg hi']; ring
      rw [norm_mul, hmode]
      exact mul_le_mul_of_nonneg_right (hg_bd z hz_mem) (Real.exp_nonneg _)
    simpa [volume_real_unitCube] using
      MeasureTheory.norm_setIntegral_le_of_norm_le_const_ae hvol hae
  let seq : ℕ → ℝ := fun n ↦ s * (1 - 1 / ((n : ℝ) + 2))
  have hseq_tendsto : Tendsto seq atTop (𝓝 s) := by
    have hinv0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have hcomp := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (tendsto_add_atTop_nat 1)
      refine hcomp.congr fun n ↦ ?_
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
      ring_nf
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hinv0
    simpa [seq] using h1.const_mul s
  have htend : Tendsto (fun n : ℕ ↦ M * Real.exp (-seq n * intL1Norm k)) atTop
      (𝓝 (M * Real.exp (-s * intL1Norm k))) :=
    (Real.continuous_exp.continuousAt.tendsto.comp
      (hseq_tendsto.neg.mul_const (intL1Norm k : ℝ))).const_mul M
  refine ge_of_tendsto htend (Filter.Eventually.of_forall fun n ↦ ?_)
  have hn2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hdiv_lt : (1 : ℝ) / ((n : ℝ) + 2) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hdiv_pos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
  exact hbound (seq n) (mul_pos hs (by linarith)) (by nlinarith)

end ContourShift

section FourierSeriesAnalytic

/-- Uniform bound on a Fourier series on any closed strip `∀ i, |(z i).im| ≤ r`. -/
theorem norm_fourierSum_le {ι : Type*} [Fintype ι] {c : (ι → ℤ) → ℂ} {r : ℝ}
    (hc : Summable (fun k : ι → ℤ ↦ ‖c k‖ * Real.exp (r * intL1Norm k)))
    {z : ι → ℂ} (hz : ∀ i : ι, |(z i).im| ≤ r) :
    ‖fourierSum c z‖ ≤ ∑' k : ι → ℤ, ‖c k‖ * Real.exp (r * intL1Norm k) := by
  have hterm : ∀ k : ι → ℤ, ‖c k * fourierMode k z‖ ≤ ‖c k‖ * Real.exp (r * intL1Norm k) := by
    intro k
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_fourierMode_le k hz) (norm_nonneg _)
  have hsum_norm : Summable (fun k : ι → ℤ ↦ ‖c k * fourierMode k z‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hc
  exact (norm_tsum_le_tsum_norm hsum_norm).trans (hsum_norm.tsum_le_tsum hterm hc)

private noncomputable def modeLinearMap {ι : Type*} [Fintype ι] (k : ι → ℤ) :
    (ι → ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ Complex.I * ∑ i : ι, (k i : ℂ) * v i
      map_add' := fun u v ↦ by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun a v ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring }
    (intL1Norm k : ℝ)
    fun v ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, norm_mul, Complex.norm_I, one_mul]
      calc
        ‖∑ i : ι, (k i : ℂ) * v i‖ ≤ ∑ i : ι, ‖(k i : ℂ) * v i‖ := norm_sum_le _ _
        _ ≤ ∑ i : ι, |(k i : ℝ)| * ‖v‖ := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [norm_mul, Complex.norm_intCast]
          exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v i) (abs_nonneg _)
        _ = (intL1Norm k : ℝ) * ‖v‖ := by
          rw [← Finset.sum_mul, ← cast_intL1Norm]

private lemma modeLinearMap_apply {ι : Type*} [Fintype ι] (k : ι → ℤ) (v : ι → ℂ) :
    modeLinearMap k v = Complex.I * ∑ i : ι, (k i : ℂ) * v i :=
  rfl

private lemma norm_modeLinearMap_le {ι : Type*} [Fintype ι] (k : ι → ℤ) :
    ‖modeLinearMap k‖ ≤ (intL1Norm k : ℝ) :=
  LinearMap.mkContinuous_norm_le _ (Nat.cast_nonneg _) _

private noncomputable def fourierTermCMM {ι : Type*} [Fintype ι]
    (c : (ι → ℤ) → ℂ) (z₀ : ι → ℂ) (k : ι → ℤ) (n : ℕ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin n ↦ (ι → ℂ)) ℂ :=
  (ContinuousMultilinearMap.mkPiRing ℂ (Fin n)
    (c k * fourierMode k z₀ / (n.factorial : ℂ))).compContinuousLinearMap
    (fun _ ↦ modeLinearMap k)

private lemma fourierTermCMM_apply {ι : Type*} [Fintype ι]
    (c : (ι → ℤ) → ℂ) (z₀ : ι → ℂ) (k : ι → ℤ) (n : ℕ) (v : ι → ℂ) :
    fourierTermCMM c z₀ k n (fun _ ↦ v) =
      c k * fourierMode k z₀ * ((modeLinearMap k v) ^ n / (n.factorial : ℂ)) := by
  simp only [fourierTermCMM, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiRing_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]
  ring

private lemma norm_fourierTermCMM_le {ι : Type*} [Fintype ι]
    (c : (ι → ℤ) → ℂ) {z₀ : ι → ℂ} {s₀ : ℝ} (hz₀ : ∀ i : ι, |(z₀ i).im| ≤ s₀)
    (k : ι → ℤ) (n : ℕ) :
    ‖fourierTermCMM c z₀ k n‖ ≤
      ‖c k‖ * Real.exp (s₀ * intL1Norm k) * ((intL1Norm k : ℝ) ^ n / (n.factorial : ℝ)) := by
  have h1 := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (c k * fourierMode k z₀ / (n.factorial : ℂ)))
    (fun _ ↦ modeLinearMap k)
  rw [ContinuousMultilinearMap.norm_mkPiRing, norm_div, norm_mul, Complex.norm_natCast,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
  have hpow : ‖modeLinearMap k‖ ^ n ≤ (intL1Norm k : ℝ) ^ n :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_modeLinearMap_le k) n
  have hmode := norm_fourierMode_le k hz₀
  calc
    ‖fourierTermCMM c z₀ k n‖
      ≤ (‖c k‖ * ‖fourierMode k z₀‖ / (n.factorial : ℝ)) * ‖modeLinearMap k‖ ^ n := h1
    _ ≤ (‖c k‖ * Real.exp (s₀ * intL1Norm k) / (n.factorial : ℝ)) * (intL1Norm k : ℝ) ^ n := by
      gcongr
    _ = ‖c k‖ * Real.exp (s₀ * intL1Norm k) * ((intL1Norm k : ℝ) ^ n / (n.factorial : ℝ)) := by
      ring

private noncomputable def cmmEvalCLM {ι : Type*} [Fintype ι] {n : ℕ} (m : Fin n → (ι → ℂ)) :
    ContinuousMultilinearMap ℂ (fun _ : Fin n ↦ (ι → ℂ)) ℂ →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f m
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (∏ j : Fin n, ‖m j‖)
    fun f ↦ by
      change ‖f m‖ ≤ (∏ j : Fin n, ‖m j‖) * ‖f‖
      rw [mul_comm]
      exact f.le_opNorm m

private lemma exists_im_bound_lt {ι : Type*} [Finite ι] {r : ℝ} {z : ι → ℂ}
    (hz : z ∈ complexStrip ι r) :
    ∃ s₀ : ℝ, s₀ < r ∧ ∀ i : ι, |(z i).im| ≤ s₀ := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  by_cases hne : Nonempty ι
  · refine ⟨Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |(z i).im|), ?_, fun i ↦
      Finset.le_sup' (fun j ↦ |(z j).im|) (Finset.mem_univ i)⟩
    rw [Finset.sup'_lt_iff]
    exact fun i _ ↦ hz i
  · exact ⟨r - 1, by linarith, fun i ↦ (hne ⟨i⟩).elim⟩

private lemma exists_subStrip_mem {ι : Type*} [Finite ι] {s : ℝ} (hs : 0 < s) {z : ι → ℂ}
    (hz : z ∈ complexStrip ι s) :
    ∃ s' : ℝ, 0 < s' ∧ s' < s ∧ z ∈ complexStrip ι s' := by
  obtain ⟨s₀, hs₀_lt, hs₀_ge⟩ := exists_im_bound_lt hz
  refine ⟨(max s₀ 0 + s) / 2, by linarith [le_max_right s₀ 0],
    by linarith [max_lt hs₀_lt hs], ?_⟩
  rw [mem_complexStrip_iff]
  intro i
  linarith [hs₀_ge i, le_max_left s₀ 0, max_lt hs₀_lt hs]

private lemma hasFPowerSeriesAt_fourierSum {ι : Type*} [Fintype ι] {c : (ι → ℤ) → ℂ} {r : ℝ}
    (hc : Summable (fun k : ι → ℤ ↦ ‖c k‖ * Real.exp (r * intL1Norm k)))
    {z₀ : ι → ℂ} (hz₀ : z₀ ∈ complexStrip ι r) :
    ∃ p : FormalMultilinearSeries ℂ (ι → ℂ) ℂ,
      HasFPowerSeriesAt (fourierSum c) p z₀ ∧
        ∀ v : ι → ℂ, p 1 (fun _ ↦ v) =
          fourierSum (fun k ↦ Complex.I * (∑ i : ι, (k i : ℂ) * v i) * c k) z₀ := by
  obtain ⟨s₀, hs₀_lt, hs₀_ge⟩ := exists_im_bound_lt hz₀
  set ρ : ℝ := r - s₀
  have hρ_pos : 0 < ρ := sub_pos.mpr hs₀_lt
  let maj : (ι → ℤ) × ℕ → ℝ := fun kn ↦
    ‖c kn.1‖ * Real.exp (s₀ * intL1Norm kn.1) *
      ((ρ * (intL1Norm kn.1 : ℝ)) ^ kn.2 / (kn.2.factorial : ℝ))
  have hmaj_nonneg : ∀ kn, 0 ≤ maj kn := fun kn ↦ by
    have h1 : 0 ≤ ρ * (intL1Norm kn.1 : ℝ) := mul_nonneg hρ_pos.le (Nat.cast_nonneg _)
    positivity
  have hmaj_inner : ∀ k : ι → ℤ,
      HasSum (fun n : ℕ ↦ maj (k, n)) (‖c k‖ * Real.exp (r * intL1Norm k)) := by
    intro k
    have hexp : HasSum (fun n : ℕ ↦ (ρ * (intL1Norm k : ℝ)) ^ n / (n.factorial : ℝ))
        (Real.exp (ρ * (intL1Norm k : ℝ))) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp (ρ * (intL1Norm k : ℝ))
    have hmul := hexp.mul_left (‖c k‖ * Real.exp (s₀ * intL1Norm k))
    have heq : ‖c k‖ * Real.exp (s₀ * intL1Norm k) * Real.exp (ρ * (intL1Norm k : ℝ)) =
        ‖c k‖ * Real.exp (r * intL1Norm k) := by
      rw [mul_assoc, ← Real.exp_add]; congr 2; simp only [ρ]; ring
    rwa [heq] at hmul
  have hmaj_prod : Summable maj := by
    rw [summable_prod_of_nonneg hmaj_nonneg]
    refine ⟨fun k ↦ (hmaj_inner k).summable, ?_⟩
    simpa only [fun k ↦ (hmaj_inner k).tsum_eq] using hc
  have hswap_maj : Summable (fun q : ℕ × (ι → ℤ) ↦ maj (q.2, q.1)) :=
    hmaj_prod.comp_injective Prod.swap_injective
  have houter : Summable (fun m : ℕ ↦ ∑' k : ι → ℤ, maj (k, m)) :=
    ((summable_prod_of_nonneg (fun q : ℕ × (ι → ℤ) ↦ hmaj_nonneg (q.2, q.1))).mp hswap_maj).2
  have hterm_le : ∀ (k : ι → ℤ) (n : ℕ), ‖fourierTermCMM c z₀ k n‖ * ρ ^ n ≤ maj (k, n) := by
    intro k n
    calc
      ‖fourierTermCMM c z₀ k n‖ * ρ ^ n
        ≤ (‖c k‖ * Real.exp (s₀ * intL1Norm k) * ((intL1Norm k : ℝ) ^ n / (n.factorial : ℝ))) *
            ρ ^ n :=
          mul_le_mul_of_nonneg_right (norm_fourierTermCMM_le c hs₀_ge k n) (pow_nonneg hρ_pos.le n)
      _ = maj (k, n) := by simp only [maj, mul_pow]; ring
  have hsum_k : ∀ n : ℕ, Summable (fun k : ι → ℤ ↦ ‖fourierTermCMM c z₀ k n‖) := by
    intro n
    have hmaj_n : Summable (fun k : ι → ℤ ↦ maj (k, n)) :=
      hmaj_prod.comp_injective (fun _ _ h ↦ (Prod.mk.inj h).1)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (hmaj_n.div_const (ρ ^ n))
    exact (le_div_iff₀ (pow_pos hρ_pos n)).mpr (hterm_le k n)
  let p : FormalMultilinearSeries ℂ (ι → ℂ) ℂ :=
    fun n ↦ ∑' k : ι → ℤ, fourierTermCMM c z₀ k n
  refine ⟨p, ?_, ?_⟩
  · refine ⟨ENNReal.ofReal ρ, ?_⟩
    refine
      { r_le := ?_
        r_pos := ENNReal.ofReal_pos.mpr hρ_pos
        hasSum := ?_ }
    · set ρnn : NNReal := ⟨ρ, hρ_pos.le⟩
      have hρ_eq : ENNReal.ofReal ρ = (ρnn : ℝ≥0∞) := by
        rw [ENNReal.ofReal_eq_coe_nnreal hρ_pos.le]; rfl
      rw [hρ_eq]
      refine p.le_radius_of_bound (∑' kn : (ι → ℤ) × ℕ, maj kn) fun n ↦ ?_
      have hp_norm : ‖p n‖ ≤ ∑' k : ι → ℤ, ‖fourierTermCMM c z₀ k n‖ :=
        norm_tsum_le_tsum_norm (hsum_k n)
      have hmaj_n : Summable (fun k : ι → ℤ ↦ maj (k, n)) :=
        hmaj_prod.comp_injective (fun _ _ h ↦ (Prod.mk.inj h).1)
      have hsum_kn : Summable (fun k : ι → ℤ ↦ ‖fourierTermCMM c z₀ k n‖ * ρ ^ n) :=
        (hsum_k n).mul_right (ρ ^ n)
      have hsum_eq : (∑' kn : (ι → ℤ) × ℕ, maj kn) = ∑' m : ℕ, ∑' k : ι → ℤ, maj (k, m) := by
        rw [← (Equiv.prodComm ℕ (ι → ℤ)).tsum_eq maj]
        exact hswap_maj.tsum_prod
      calc
        ‖p n‖ * (ρnn : ℝ) ^ n ≤ (∑' k : ι → ℤ, ‖fourierTermCMM c z₀ k n‖) * ρ ^ n :=
          mul_le_mul_of_nonneg_right hp_norm (pow_nonneg hρ_pos.le n)
        _ = ∑' k : ι → ℤ, ‖fourierTermCMM c z₀ k n‖ * ρ ^ n := tsum_mul_right.symm
        _ ≤ ∑' k : ι → ℤ, maj (k, n) := hsum_kn.tsum_le_tsum (fun k ↦ hterm_le k n) hmaj_n
        _ ≤ ∑' kn : (ι → ℤ) × ℕ, maj kn := by
          rw [hsum_eq]
          exact houter.le_tsum n fun m _ ↦ tsum_nonneg fun k ↦ hmaj_nonneg (k, m)
    · intro y hy
      rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm,
        ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff hρ_pos] at hy
      have hy_le : ‖y‖ ≤ ρ := hy.le
      let F : (ι → ℤ) × ℕ → ℂ := fun kn ↦ fourierTermCMM c z₀ kn.1 kn.2 (fun _ ↦ y)
      have hF_norm : ∀ kn : (ι → ℤ) × ℕ, ‖F kn‖ ≤ maj kn := by
        intro ⟨k, n⟩
        calc
          ‖F (k, n)‖ ≤ ‖fourierTermCMM c z₀ k n‖ * ∏ _ : Fin n, ‖y‖ :=
            (fourierTermCMM c z₀ k n).le_opNorm (fun _ ↦ y)
          _ = ‖fourierTermCMM c z₀ k n‖ * ‖y‖ ^ n := by simp
          _ ≤ ‖fourierTermCMM c z₀ k n‖ * ρ ^ n :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy_le n) (norm_nonneg _)
          _ ≤ maj (k, n) := hterm_le k n
      have hF_sum : Summable F := Summable.of_norm_bounded hmaj_prod hF_norm
      have hp_eval : ∀ n : ℕ, p n (fun _ ↦ y) = ∑' k : ι → ℤ, F (k, n) := by
        intro n
        have hsum_cmm : Summable (fun k : ι → ℤ ↦ fourierTermCMM c z₀ k n) :=
          Summable.of_norm (hsum_k n)
        simpa [p, F, cmmEvalCLM] using
          (cmmEvalCLM (fun _ : Fin n ↦ y)).map_tsum hsum_cmm
      have hsum_n : Summable (fun n : ℕ ↦ p n (fun _ ↦ y)) := by
        refine Summable.of_norm_bounded houter fun n ↦ ?_
        rw [hp_eval n]
        have hmaj_n : Summable (fun k : ι → ℤ ↦ maj (k, n)) :=
          hmaj_prod.comp_injective (fun _ _ h ↦ (Prod.mk.inj h).1)
        have hFn_norm : Summable (fun k : ι → ℤ ↦ ‖F (k, n)‖) :=
          Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ hF_norm (k, n)) hmaj_n
        exact (norm_tsum_le_tsum_norm hFn_norm).trans
          (hFn_norm.tsum_le_tsum (fun k ↦ hF_norm (k, n)) hmaj_n)
      have htsum_eq : (∑' n : ℕ, p n (fun _ ↦ y)) = fourierSum c (z₀ + y) := by
        simp_rw [hp_eval]
        rw [hF_sum.tsum_comm]
        refine tsum_congr fun k ↦ ?_
        have hexp_k : HasSum (fun n : ℕ ↦ (modeLinearMap k y) ^ n / (n.factorial : ℂ))
            (Complex.exp (modeLinearMap k y)) := by
          rw [Complex.exp_eq_exp_ℂ]
          exact NormedSpace.expSeries_div_hasSum_exp (modeLinearMap k y)
        have htsum_k : (∑' n : ℕ, F (k, n)) =
            c k * fourierMode k z₀ * Complex.exp (modeLinearMap k y) := by
          simp_rw [F, fourierTermCMM_apply]
          exact (hexp_k.mul_left (c k * fourierMode k z₀)).tsum_eq
        rw [htsum_k, mul_assoc]
        exact congrArg (c k * ·) (fourierMode_add_right k z₀ y).symm
      rw [← htsum_eq]
      exact hsum_n.hasSum
  · intro v
    have hsum1 : Summable (fun k : ι → ℤ ↦ fourierTermCMM c z₀ k 1) :=
      Summable.of_norm (hsum_k 1)
    have heval := (cmmEvalCLM (fun _ : Fin 1 ↦ v)).map_tsum hsum1
    change (cmmEvalCLM (fun _ : Fin 1 ↦ v)) (∑' k : ι → ℤ, fourierTermCMM c z₀ k 1) = _
    rw [heval]
    refine tsum_congr fun k ↦ ?_
    change fourierTermCMM c z₀ k 1 (fun _ ↦ v) = _
    rw [fourierTermCMM_apply, modeLinearMap_apply]
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one]
    ring

/-- Every exponentially weighted Fourier series is complex-analytic on `complexStrip ι r`. -/
theorem analyticOnNhd_fourierSum {ι : Type*} [Fintype ι] {c : (ι → ℤ) → ℂ} {r : ℝ}
    (hc : Summable (fun k : ι → ℤ ↦ ‖c k‖ * Real.exp (r * intL1Norm k))) :
    AnalyticOnNhd ℂ (fourierSum c) (complexStrip ι r) := by
  intro z₀ hz₀
  obtain ⟨p, hp, _⟩ := hasFPowerSeriesAt_fourierSum hc hz₀
  exact ⟨p, hp⟩

/-- Exact termwise Fréchet derivative of an exponentially weighted Fourier series on
`complexStrip ι r`. -/
theorem fderiv_fourierSum_apply {ι : Type*} [Fintype ι] {c : (ι → ℤ) → ℂ} {r : ℝ}
    (hc : Summable (fun k : ι → ℤ ↦ ‖c k‖ * Real.exp (r * intL1Norm k)))
    {z : ι → ℂ} (hz : z ∈ complexStrip ι r) (v : ι → ℂ) :
    fderiv ℂ (fourierSum c) z v =
      fourierSum (fun k ↦ Complex.I * (∑ i : ι, (k i : ℂ) * v i) * c k) z := by
  obtain ⟨p, hp, hp1⟩ := hasFPowerSeriesAt_fourierSum hc hz
  rw [hp.hasFDerivAt.fderiv]
  have hfun : (![v] : Fin 1 → (ι → ℂ)) = fun _ ↦ v := by
    ext j; fin_cases j; rfl
  simpa [hfun] using hp1 v

/-- Directional derivative of `Dynamics.fourierSum` along a real vector `ofRealVec ω`. -/
theorem fderiv_fourierSum_ofRealVec {ι : Type*} [Fintype ι] {c : (ι → ℤ) → ℂ} {r : ℝ}
    (hc : Summable (fun k : ι → ℤ ↦ ‖c k‖ * Real.exp (r * intL1Norm k)))
    {z : ι → ℂ} (hz : z ∈ complexStrip ι r) (ω : ι → ℝ) :
    fderiv ℂ (fourierSum c) z (ofRealVec ω) =
      fourierSum (fun k ↦ Complex.I * (freqPairing k ω : ℂ) * c k) z := by
  rw [fderiv_fourierSum_apply hc hz (ofRealVec ω)]
  refine tsum_congr fun k ↦ ?_
  dsimp only
  have hpair : ∑ i : ι, (k i : ℂ) * ofRealVec ω i = (freqPairing k ω : ℂ) := by
    simp [freqPairing_def, ofRealVec_apply]
  rw [hpair]

end FourierSeriesAnalytic

section Reconstruction

private lemma isOpenQuotientMap_piAddCircle (ι : Type*) [Finite ι] :
    IsOpenQuotientMap (fun x : ι → ℝ ↦ (fun i ↦ (x i : AddCircle (1 : ℝ)) : UnitAddTorus ι)) := by
  classical
  let q : (ι → ℝ) → UnitAddTorus ι := fun x i ↦ (x i : AddCircle (1 : ℝ))
  refine ⟨?_, ?_, ?_⟩
  · intro y
    exact ⟨fun i ↦ Quotient.out (y i), by ext i; exact Quotient.out_eq (y i)⟩
  · exact continuous_pi fun i ↦ QuotientAddGroup.continuous_mk.comp (continuous_apply i)
  · intro U hU
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨x, hxU, rfl⟩
    rw [isOpen_pi_iff] at hU
    obtain ⟨I, s, hs, hsub⟩ := hU x hxU
    let t : ι → Set (AddCircle (1 : ℝ)) := fun i ↦
      if i ∈ I then QuotientAddGroup.mk '' s i else Set.univ
    have ht_open : IsOpen (Set.univ.pi t) := by
      refine isOpen_set_pi Set.finite_univ fun i _ ↦ ?_
      by_cases hi : i ∈ I
      · simp only [t, hi, ↓reduceIte]
        exact QuotientAddGroup.isOpenQuotientMap_mk.isOpenMap _ (hs i hi).1
      · simp only [t, hi, ↓reduceIte]; exact isOpen_univ
    have hy_mem : q x ∈ Set.univ.pi t := by
      intro i _
      by_cases hi : i ∈ I
      · simp only [t, hi, ↓reduceIte]; exact ⟨x i, (hs i hi).2, rfl⟩
      · simp only [t, hi, ↓reduceIte, Set.mem_univ]
    have htsub : Set.univ.pi t ⊆ q '' U := by
      intro z hz
      have hchoose : ∀ i : ι, ∃ r : ℝ, (r : AddCircle (1 : ℝ)) = z i ∧ (i ∈ I → r ∈ s i) := by
        intro i
        by_cases hi : i ∈ I
        · rcases (by simpa [t, hi] using hz i (Set.mem_univ i) :
              z i ∈ QuotientAddGroup.mk '' s i) with ⟨r, hr, hrz⟩
          exact ⟨r, hrz, fun _ ↦ hr⟩
        · exact ⟨Quotient.out (z i), Quotient.out_eq (z i), fun h ↦ absurd h hi⟩
      choose r hrq hrs using hchoose
      exact ⟨r, hsub fun i hi ↦ hrs i hi, by ext i; exact hrq i⟩
    exact Filter.mem_of_superset (ht_open.mem_nhds hy_mem) htsub

private lemma eq_of_addCircle_out_shift {ι : Type*} {s : ℝ} (hs : 0 < s)
    {g : (ι → ℂ) → ℂ} (hg_per : IsTwoPiPeriodicOnC g (complexStrip ι s)) (x : ι → ℝ) :
    g (fun i ↦ ((2 * Real.pi * Quotient.out (x i : AddCircle (1 : ℝ)) : ℝ) : ℂ)) =
      g (fun i ↦ ((2 * Real.pi * x i : ℝ) : ℂ)) := by
  have hdiff : ∀ i : ι, ∃ k : ℤ, Quotient.out (x i : AddCircle (1 : ℝ)) = x i + k := by
    intro i
    have hmk : ((Quotient.out (x i : AddCircle (1 : ℝ)) : ℝ) : AddCircle (1 : ℝ)) =
        (x i : AddCircle (1 : ℝ)) := Quotient.out_eq _
    rw [QuotientAddGroup.eq] at hmk
    rcases AddSubgroup.mem_zmultiples_iff.mp hmk with ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    simp only [zsmul_eq_mul, mul_one, Int.cast_neg] at hk ⊢
    linarith
  choose k hk using hdiff
  have harg : (fun i ↦ ((2 * Real.pi * Quotient.out (x i : AddCircle (1 : ℝ)) : ℝ) : ℂ)) =
      (fun i ↦ ((2 * Real.pi * x i : ℝ) : ℂ)) + twoPiLatticeComplex k := by
    ext i
    rw [hk i]
    simp only [Pi.add_apply, twoPiLatticeComplex_apply]
    push_cast; ring
  rw [harg]
  exact hg_per _ (ofRealVec_mem_complexStrip hs (fun i ↦ 2 * Real.pi * x i)) k

private noncomputable def liftToUnitAddTorus {ι : Type*} [Fintype ι] {s : ℝ} (hs : 0 < s)
    {g : (ι → ℂ) → ℂ} (hg_cont : ContinuousOn g (complexStrip ι s))
    (hg_per : IsTwoPiPeriodicOnC g (complexStrip ι s)) : C(UnitAddTorus ι, ℂ) where
  toFun y := g (fun i ↦ ((2 * Real.pi * Quotient.out (y i) : ℝ) : ℂ))
  continuous_toFun := by
    let q : (ι → ℝ) → UnitAddTorus ι := fun x i ↦ (x i : AddCircle (1 : ℝ))
    let f : UnitAddTorus ι → ℂ := fun y ↦
      g (fun i ↦ ((2 * Real.pi * Quotient.out (y i) : ℝ) : ℂ))
    rw [← (isOpenQuotientMap_piAddCircle ι).continuous_comp_iff]
    have hfun : f ∘ q = fun x : ι → ℝ ↦ g (ofRealVec (fun i ↦ 2 * Real.pi * x i)) := by
      ext x
      exact eq_of_addCircle_out_shift hs hg_per x
    rw [hfun]
    exact hg_cont.comp_continuous
      (continuous_pi fun i ↦ Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_apply i)))
      fun x ↦ ofRealVec_mem_complexStrip hs _

private lemma mFourierCoeff_liftToUnitAddTorus {ι : Type*} [Fintype ι] {s : ℝ} (hs : 0 < s)
    {g : (ι → ℂ) → ℂ} (hg_cont : ContinuousOn g (complexStrip ι s))
    (hg_per : IsTwoPiPeriodicOnC g (complexStrip ι s)) (k : ι → ℤ) :
    UnitAddTorus.mFourierCoeff (liftToUnitAddTorus hs hg_cont hg_per) k =
      stripFourierCoeff g k := by
  rw [UnitAddTorus.mFourierCoeff_eq_integral _ k 0]
  have hset : {x : ι → ℝ | ∀ i : ι, x i ∈ Set.Ioc ((0 : ι → ℝ) i) ((0 : ι → ℝ) i + 1)} =
      unitCube ι := by
    ext x; simp [unitCube]
  rw [hset, stripFourierCoeff_def]
  refine MeasureTheory.setIntegral_congr_fun
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) fun x _ ↦ ?_
  rw [smul_eq_mul, ← fourierMode_twoPi_eq_mFourier, mul_comm]
  exact congrArg (· * fourierMode (-k) _) (eq_of_addCircle_out_shift hs hg_per x)

private lemma summable_stripFourierCoeff_mul_exp {ι : Type*} [Fintype ι] {s s' M : ℝ}
    (hs : 0 < s) (hs' : s' < s) {g : (ι → ℂ) → ℂ}
    (hg_diff : DifferentiableOn ℂ g (complexStrip ι s))
    (hg_per : IsTwoPiPeriodicOnC g (complexStrip ι s))
    (hg_bd : ∀ z ∈ complexStrip ι s, ‖g z‖ ≤ M) :
    Summable (fun k : ι → ℤ ↦ ‖stripFourierCoeff g k‖ * Real.exp (s' * intL1Norm k)) := by
  have hcoeff := norm_stripFourierCoeff_le hs hg_diff hg_per hg_bd
  have hr0 : 0 ≤ Real.exp (-(s - s')) := Real.exp_nonneg _
  have hr1 : Real.exp (-(s - s')) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))
    (fun k ↦ ?_) ((summable_pow_intL1Norm (ι := ι) hr0 hr1).mul_left M)
  calc
    ‖stripFourierCoeff g k‖ * Real.exp (s' * intL1Norm k)
      ≤ M * Real.exp (-s * intL1Norm k) * Real.exp (s' * intL1Norm k) :=
        mul_le_mul_of_nonneg_right (hcoeff k) (Real.exp_nonneg _)
    _ = M * (Real.exp (-(s - s'))) ^ intL1Norm k := by
        rw [mul_assoc, ← Real.exp_add, ← Real.exp_natCast_mul]; congr 2; ring

/-- Fourier reconstruction on a complex strip: every bounded `2π`-periodic holomorphic function on
`complexStrip ι s` equals its Fourier series on the entire strip. -/
theorem eq_fourierSum_of_differentiableOn_complexStrip {ι : Type*} [Fintype ι] {s M : ℝ}
    (hs : 0 < s) {g : (ι → ℂ) → ℂ}
    (hg_diff : DifferentiableOn ℂ g (complexStrip ι s))
    (hg_per : IsTwoPiPeriodicOnC g (complexStrip ι s))
    (hg_bd : ∀ z ∈ complexStrip ι s, ‖g z‖ ≤ M) :
    ∀ z ∈ complexStrip ι s, g z = fourierSum (stripFourierCoeff g) z := by
  let gT := liftToUnitAddTorus hs hg_diff.continuousOn hg_per
  have hsum_coeff : Summable (UnitAddTorus.mFourierCoeff gT) := by
    refine Summable.of_norm ?_
    have h0 := summable_stripFourierCoeff_mul_exp hs hs hg_diff hg_per hg_bd
    simpa only [gT, mFourierCoeff_liftToUnitAddTorus, zero_mul, Real.exp_zero, mul_one] using h0
  have hreal : ∀ x : ι → ℝ, g (ofRealVec x) = fourierSum (stripFourierCoeff g) (ofRealVec x) := by
    intro x
    let y : ι → ℝ := fun i ↦ x i / (2 * Real.pi)
    have h2pi : (fun i ↦ ((2 * Real.pi * y i : ℝ) : ℂ)) = ofRealVec x := by
      ext i; simp only [y, ofRealVec_apply]; congr 1; field_simp [Real.pi_ne_zero]
    have hhs := UnitAddTorus.hasSum_mFourier_series_apply_of_summable hsum_coeff
      (fun i ↦ (y i : AddCircle (1 : ℝ)))
    have hgt_eq : gT (fun i ↦ (y i : AddCircle (1 : ℝ))) = g (ofRealVec x) := by
      rw [← h2pi]
      exact eq_of_addCircle_out_shift hs hg_per y
    rw [hgt_eq] at hhs
    have hterms : (fun k : ι → ℤ ↦
        UnitAddTorus.mFourierCoeff gT k •
          UnitAddTorus.mFourier k (fun i ↦ (y i : AddCircle (1 : ℝ)))) =
        fun k : ι → ℤ ↦ stripFourierCoeff g k * fourierMode k (ofRealVec x) := by
      ext k
      rw [smul_eq_mul, mFourierCoeff_liftToUnitAddTorus, ← fourierMode_twoPi_eq_mFourier, h2pi]
    rw [hterms] at hhs
    exact hhs.tsum_eq.symm
  intro z hz
  obtain ⟨s', hs'_pos, hs'_lt, hz_mem⟩ := exists_subStrip_mem hs hz
  have hsum' := summable_stripFourierCoeff_mul_exp hs hs'_lt hg_diff hg_per hg_bd
  have hdiff_sub : DifferentiableOn ℂ (fun w ↦ g w - fourierSum (stripFourierCoeff g) w)
      (complexStrip ι s') :=
    (hg_diff.mono (complexStrip_mono hs'_lt.le)).sub
      (analyticOnNhd_fourierSum hsum').differentiableOn
  exact sub_eq_zero.mp
    (eq_zero_on_complexStrip_of_real_zero hs'_pos hdiff_sub (fun x ↦ by simp [hreal x]) z hz_mem)

/-- Every bounded `2π`-periodic holomorphic function on `complexStrip ι s` is complex-analytic on
`complexStrip ι s`. -/
theorem analyticOnNhd_of_differentiableOn_complexStrip {ι : Type*} [Fintype ι] {s M : ℝ}
    (hs : 0 < s) {g : (ι → ℂ) → ℂ}
    (hg_diff : DifferentiableOn ℂ g (complexStrip ι s))
    (hg_per : IsTwoPiPeriodicOnC g (complexStrip ι s))
    (hg_bd : ∀ z ∈ complexStrip ι s, ‖g z‖ ≤ M) :
    AnalyticOnNhd ℂ g (complexStrip ι s) := by
  intro z hz
  obtain ⟨s', _, hs'_lt, hz_mem⟩ := exists_subStrip_mem hs hz
  have han := analyticOnNhd_fourierSum
    (summable_stripFourierCoeff_mul_exp hs hs'_lt hg_diff hg_per hg_bd) z hz_mem
  have heq : fourierSum (stripFourierCoeff g) =ᶠ[𝓝 z] g := by
    refine Filter.eventually_of_mem ((isOpen_complexStrip s').mem_nhds hz_mem) fun w hw ↦ ?_
    exact (eq_fourierSum_of_differentiableOn_complexStrip hs hg_diff hg_per hg_bd w
      (complexStrip_mono hs'_lt.le hw)).symm
  exact han.congr heq

/-- Real-analytic restriction of a bounded `2π`-periodic holomorphic function on a complex strip. -/
theorem analyticOnNhd_real_of_differentiableOn_complexStrip {ι : Type*} [Fintype ι] {s M : ℝ}
    (hs : 0 < s) {g : (ι → ℂ) → ℂ}
    (hg_diff : DifferentiableOn ℂ g (complexStrip ι s))
    (hg_per : IsTwoPiPeriodicOnC g (complexStrip ι s))
    (hg_bd : ∀ z ∈ complexStrip ι s, ‖g z‖ ≤ M) :
    AnalyticOnNhd ℝ (fun x : ι → ℝ ↦ (g (ofRealVec x)).re) Set.univ := by
  have hg_an := analyticOnNhd_of_differentiableOn_complexStrip hs hg_diff hg_per hg_bd
  intro x _
  have h1 : AnalyticAt ℝ g (ofRealVec x) :=
    (hg_an (ofRealVec x) (ofRealVec_mem_complexStrip hs x)).restrictScalars
  have h2 : AnalyticAt ℝ (ofRealVecCLM ι) x := (ofRealVecCLM ι).analyticAt x
  have h3 : AnalyticAt ℝ Complex.reCLM (g (ofRealVec x)) := Complex.reCLM.analyticAt _
  exact h3.comp_of_eq (h1.comp h2) rfl

/-- Orthogonality of Fourier modes on `unitCube ι`. -/
theorem stripFourierCoeff_fourierMode {ι : Type*} [Fintype ι] (j k : ι → ℤ) :
    stripFourierCoeff (fourierMode j) k = if j = k then 1 else 0 := by
  classical
  have h1d : ∀ n : ℤ,
      (∫ t in Set.Ioc (0 : ℝ) 1, Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ))) =
        if n = 0 then 1 else 0 := by
    intro n
    rw [← intervalIntegral.integral_of_le zero_le_one]
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, ↓reduceIte]
      have hc : (2 * Real.pi * Complex.I * (n : ℂ)) ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero) ?_
        · exact_mod_cast Real.pi_ne_zero
        · exact_mod_cast hn
      have h := integral_exp_mul_complex hc (a := (0 : ℝ)) (b := (1 : ℝ))
      simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero] at h
      have hexp1 : Complex.exp (2 * Real.pi * Complex.I * (n : ℂ)) = 1 := by
        rw [show 2 * Real.pi * Complex.I * (n : ℂ) = (n : ℂ) * (2 * Real.pi * Complex.I) by ring]
        exact Complex.exp_int_mul_two_pi_mul_I n
      rw [hexp1, sub_self, zero_div] at h
      exact h
  rw [stripFourierCoeff_def]
  have hmeas : (volume : Measure (ι → ℝ)).restrict (unitCube ι) =
      Measure.pi (fun _ : ι ↦ (volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)) := by
    change (Measure.pi fun _ : ι ↦ (volume : Measure ℝ)).restrict
      (Set.univ.pi fun _ ↦ Set.Ioc (0 : ℝ) 1) = _
    rw [Measure.restrict_pi_pi]
  rw [hmeas]
  have hprod : (fun x : ι → ℝ ↦
      fourierMode j (fun i ↦ ((2 * Real.pi * x i : ℝ) : ℂ)) *
        fourierMode (-k) (fun i ↦ ((2 * Real.pi * x i : ℝ) : ℂ))) =
      fun x : ι → ℝ ↦ ∏ i : ι, Complex.exp
        (2 * Real.pi * Complex.I * ((j i - k i : ℤ) : ℂ) * (x i : ℂ)) := by
    ext x
    rw [← fourierMode_add, fourierMode_def, Finset.mul_sum, Complex.exp_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    congr 1
    simp only [Pi.add_apply, Pi.neg_apply, Int.cast_add, Int.cast_neg, Int.cast_sub]
    push_cast; ring
  rw [hprod]
  have hpi := MeasureTheory.integral_fintype_prod_eq_prod
    (μ := fun _ : ι ↦ (volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1))
    (fun (i : ι) (t : ℝ) ↦ Complex.exp
      (2 * Real.pi * Complex.I * ((j i - k i : ℤ) : ℂ) * (t : ℂ)))
  rw [hpi]
  simp_rw [h1d]
  by_cases hjk : j = k
  · subst hjk; simp
  · simp only [hjk, ↓reduceIte]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hjk
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [sub_ne_zero.mpr hi])

/-- Extracting the `k`-th Fourier coefficient of an absolutely convergent Fourier series recovers
`c k`. -/
theorem stripFourierCoeff_fourierSum {ι : Type*} [Fintype ι] {c : (ι → ℤ) → ℂ}
    (hc : Summable c) (k : ι → ℤ) :
    stripFourierCoeff (fourierSum c) k = c k := by
  classical
  rw [stripFourierCoeff_def]
  let F : (ι → ℤ) → (ι → ℝ) → ℂ := fun j x ↦
    c j * fourierMode j (fun i ↦ ((2 * Real.pi * x i : ℝ) : ℂ)) *
      fourierMode (-k) (fun i ↦ ((2 * Real.pi * x i : ℝ) : ℂ))
  have hsum_fn : (fun x : ι → ℝ ↦
      fourierSum c (fun i ↦ ((2 * Real.pi * x i : ℝ) : ℂ)) *
        fourierMode (-k) (fun i ↦ ((2 * Real.pi * x i : ℝ) : ℂ))) =
      fun x : ι → ℝ ↦ ∑' j : ι → ℤ, F j x := by
    ext x; simp only [fourierSum_def, F, tsum_mul_right]
  rw [hsum_fn]
  have hF_cont : ∀ j : ι → ℤ, Continuous (F j) := fun j ↦ by unfold F fourierMode; fun_prop
  have hF_int : ∀ j : ι → ℤ,
      Integrable (F j) ((volume : Measure (ι → ℝ)).restrict (unitCube ι)) := by
    intro j
    have hsub : unitCube ι ⊆ Set.univ.pi fun _ : ι ↦ Set.Icc (0 : ℝ) 1 :=
      Set.pi_mono fun _ _ ↦ Set.Ioc_subset_Icc_self
    exact ((hF_cont j).continuousOn.integrableOn_compact
      (isCompact_univ_pi fun _ ↦ isCompact_Icc)).mono_set hsub
  have hF_norm : ∀ j : ι → ℤ, (∫ x in unitCube ι, ‖F j x‖) = ‖c j‖ := by
    intro j
    have hpt : ∀ x : ι → ℝ, ‖F j x‖ = ‖c j‖ := by
      intro x
      simp only [F, norm_mul]
      have h1 := norm_fourierMode_ofRealVec j (fun i ↦ 2 * Real.pi * x i)
      have h2 := norm_fourierMode_ofRealVec (-k) (fun i ↦ 2 * Real.pi * x i)
      simp only [ofRealVec_def] at h1 h2
      rw [h1, h2, mul_one, mul_one]
    simp_rw [hpt, MeasureTheory.setIntegral_const, smul_eq_mul, volume_real_unitCube, one_mul]
  have hsum_int : Summable (fun j : ι → ℤ ↦ ∫ x in unitCube ι, ‖F j x‖) := by
    simp_rw [hF_norm]; exact hc.norm
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hsum_int]
  have hterm : ∀ j : ι → ℤ, (∫ x in unitCube ι, F j x) = if j = k then c j else 0 := by
    intro j
    have hpull : (fun x : ι → ℝ ↦ F j x) = fun x : ι → ℝ ↦
        c j * (fourierMode j (fun i ↦ ((2 * Real.pi * x i : ℝ) : ℂ)) *
          fourierMode (-k) (fun i ↦ ((2 * Real.pi * x i : ℝ) : ℂ))) := by
      ext x; simp [F, mul_assoc]
    rw [hpull, MeasureTheory.integral_const_mul, ← stripFourierCoeff_def,
      stripFourierCoeff_fourierMode]
    split_ifs <;> simp
  simp_rw [hterm]; simp

/-- Exact Fourier multiplier identity for directional Fréchet derivatives on a complex strip. -/
theorem stripFourierCoeff_fderiv {ι : Type*} [Fintype ι] {s M : ℝ} (hs : 0 < s) (hM : 0 ≤ M)
    {g : (ι → ℂ) → ℂ} (hg_diff : DifferentiableOn ℂ g (complexStrip ι s))
    (hg_per : IsTwoPiPeriodicOnC g (complexStrip ι s))
    (hg_bd : ∀ z ∈ complexStrip ι s, ‖g z‖ ≤ M) (v : ι → ℂ) (k : ι → ℤ) :
    stripFourierCoeff (fun z ↦ fderiv ℂ g z v) k =
      Complex.I * (∑ i : ι, (k i : ℂ) * v i) * stripFourierCoeff g k := by
  have hcoeff := norm_stripFourierCoeff_le hs hg_diff hg_per hg_bd
  have hsum_half := summable_stripFourierCoeff_mul_exp hs (half_lt_self hs) hg_diff hg_per hg_bd
  let cv : (ι → ℤ) → ℂ := fun j ↦ Complex.I * (∑ i : ι, (j i : ℂ) * v i) * stripFourierCoeff g j
  have hcv_sum : Summable cv := by
    refine Summable.of_norm ?_
    have hr0 : 0 ≤ Real.exp (-(s / 2)) := Real.exp_nonneg _
    have hr1 : Real.exp (-(s / 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    let C : ℝ := ‖v‖ * M * (2 / (Real.exp 1 * s))
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
      ((summable_pow_intL1Norm (ι := ι) hr0 hr1).mul_left C)
    by_cases hj : j = 0
    · subst hj
      simp only [cv, Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero, mul_zero,
        norm_zero, intL1Norm_zero, pow_zero, mul_one]
      have hC : 0 ≤ C := by simp only [C]; positivity
      exact hC
    · have hj_pos : (0 : ℝ) < intL1Norm j := by exact_mod_cast intL1Norm_pos_iff.mpr hj
      have hlin : ‖Complex.I * ∑ i : ι, (j i : ℂ) * v i‖ ≤ (intL1Norm j : ℝ) * ‖v‖ := by
        simpa [modeLinearMap_apply] using (modeLinearMap j).le_opNorm v |>.trans
          (mul_le_mul_of_nonneg_right (norm_modeLinearMap_le j) (norm_nonneg v))
      have hrpow := rpow_mul_exp_neg_le zero_le_one (half_pos hs) hj_pos
      simp only [Real.rpow_one] at hrpow
      have hdiv_eq : (1 : ℝ) / (Real.exp 1 * (s / 2)) = 2 / (Real.exp 1 * s) := by
        field_simp [hs.ne', (Real.exp_pos 1).ne']
      rw [hdiv_eq] at hrpow
      have hexp_split : Real.exp (-s * intL1Norm j) =
          Real.exp (-(s / 2) * intL1Norm j) * (Real.exp (-(s / 2))) ^ intL1Norm j := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; ring
      calc
        ‖cv j‖ = ‖Complex.I * ∑ i : ι, (j i : ℂ) * v i‖ * ‖stripFourierCoeff g j‖ := norm_mul _ _
        _ ≤ ((intL1Norm j : ℝ) * ‖v‖) * (M * Real.exp (-s * intL1Norm j)) :=
          mul_le_mul hlin (hcoeff j) (norm_nonneg _)
            (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))
        _ = ‖v‖ * M * ((intL1Norm j : ℝ) * Real.exp (-(s / 2) * intL1Norm j)) *
            (Real.exp (-(s / 2))) ^ intL1Norm j := by rw [hexp_split]; ring
        _ ≤ C * (Real.exp (-(s / 2))) ^ intL1Norm j := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (Real.exp_nonneg _) _)
          exact mul_le_mul_of_nonneg_left hrpow (mul_nonneg (norm_nonneg _) hM)
  have hfderiv_eq : ∀ x : ι → ℝ,
      fderiv ℂ g (ofRealVec x) v = fourierSum cv (ofRealVec x) := by
    intro x
    have hx_mem : ofRealVec x ∈ complexStrip ι (s / 2) := ofRealVec_mem_complexStrip (half_pos hs) x
    have hev : g =ᶠ[𝓝 (ofRealVec x)] fourierSum (stripFourierCoeff g) := by
      refine Filter.eventually_of_mem ((isOpen_complexStrip (s / 2)).mem_nhds hx_mem) fun w hw ↦ ?_
      exact eq_fourierSum_of_differentiableOn_complexStrip hs hg_diff hg_per hg_bd w
        (complexStrip_mono (by linarith) hw)
    rw [hev.fderiv_eq, fderiv_fourierSum_apply hsum_half hx_mem v]
  have hcoeff_eq : stripFourierCoeff (fun z ↦ fderiv ℂ g z v) k =
      stripFourierCoeff (fourierSum cv) k := by
    rw [stripFourierCoeff_def, stripFourierCoeff_def]
    refine MeasureTheory.setIntegral_congr_fun
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) fun x _ ↦ ?_
    exact congrArg (· * fourierMode (-k) _) (hfderiv_eq (fun i ↦ 2 * Real.pi * x i))
  rw [hcoeff_eq, stripFourierCoeff_fourierSum hcv_sum k]

/-- Exact Fourier multiplier identity for directional derivatives along a real vector
`ofRealVec ω`. -/
theorem stripFourierCoeff_dirDeriv {ι : Type*} [Fintype ι] {s M : ℝ} (hs : 0 < s) (hM : 0 ≤ M)
    {g : (ι → ℂ) → ℂ} (hg_diff : DifferentiableOn ℂ g (complexStrip ι s))
    (hg_per : IsTwoPiPeriodicOnC g (complexStrip ι s))
    (hg_bd : ∀ z ∈ complexStrip ι s, ‖g z‖ ≤ M) (ω : ι → ℝ) (k : ι → ℤ) :
    stripFourierCoeff (fun z ↦ fderiv ℂ g z (ofRealVec ω)) k =
      Complex.I * (freqPairing k ω : ℂ) * stripFourierCoeff g k := by
  rw [stripFourierCoeff_fderiv hs hM hg_diff hg_per hg_bd (ofRealVec ω) k]
  have hpair : ∑ i : ι, (k i : ℂ) * ofRealVec ω i = (freqPairing k ω : ℂ) := by
    simp [freqPairing_def, ofRealVec_apply]
  rw [hpair]

/-- Every directional derivative of a bounded `2π`-periodic holomorphic function on a complex strip
has zero mean. -/
theorem stripFourierCoeff_fderiv_zero {ι : Type*} [Fintype ι] {s M : ℝ} (hs : 0 < s) (hM : 0 ≤ M)
    {g : (ι → ℂ) → ℂ} (hg_diff : DifferentiableOn ℂ g (complexStrip ι s))
    (hg_per : IsTwoPiPeriodicOnC g (complexStrip ι s))
    (hg_bd : ∀ z ∈ complexStrip ι s, ‖g z‖ ≤ M) (v : ι → ℂ) :
    stripFourierCoeff (fun z ↦ fderiv ℂ g z v) 0 = 0 := by
  rw [stripFourierCoeff_fderiv hs hM hg_diff hg_per hg_bd v 0]
  simp

end Reconstruction

section Reality

/-- Reality symmetry of Fourier coefficients: if `g` is real-valued on real vectors, then
`ĝ_{-k} = conj (ĝ_k)`. -/
theorem stripFourierCoeff_neg_of_isRealOnReal {ι : Type*} [Fintype ι] {g : (ι → ℂ) → ℂ}
    (hreal : IsRealOnReal g) (k : ι → ℤ) :
    stripFourierCoeff g (-k) = conj (stripFourierCoeff g k) := by
  rw [stripFourierCoeff_def, stripFourierCoeff_def, ← integral_conj]
  refine MeasureTheory.setIntegral_congr_fun
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) fun x _ ↦ ?_
  have hg_conj : conj (g (ofRealVec (fun i ↦ 2 * Real.pi * x i))) =
      g (ofRealVec (fun i ↦ 2 * Real.pi * x i)) :=
    Complex.conj_eq_iff_im.mpr (hreal (fun i ↦ 2 * Real.pi * x i))
  have hm_conj := conj_fourierMode_ofRealVec (-k) (fun i ↦ 2 * Real.pi * x i)
  rw [neg_neg] at hm_conj
  simp only [map_mul, ofRealVec_def] at hg_conj hm_conj ⊢
  rw [hg_conj, hm_conj, neg_neg]

/-- A Fourier series whose coefficients satisfy `c (-k) = conj (c k)` is real-valued on real
vectors. -/
theorem isRealOnReal_fourierSum {ι : Type*} [Fintype ι] {c : (ι → ℤ) → ℂ}
    (hconj : ∀ k : ι → ℤ, c (-k) = conj (c k)) :
    IsRealOnReal (fourierSum c) := by
  intro x
  rw [← Complex.conj_eq_iff_im, fourierSum_def]
  have hconj_tsum : conj (∑' k : ι → ℤ, c k * fourierMode k (ofRealVec x)) =
      ∑' k : ι → ℤ, conj (c k * fourierMode k (ofRealVec x)) :=
    Complex.conjCLE.map_tsum
  rw [hconj_tsum]
  have hneg : (fun k : ι → ℤ ↦ conj (c k * fourierMode k (ofRealVec x))) =
      fun k : ι → ℤ ↦ c (-k) * fourierMode (-k) (ofRealVec x) := by
    ext k; rw [map_mul, hconj k, conj_fourierMode_ofRealVec]
  rw [hneg]
  exact (Equiv.neg (ι → ℤ)).tsum_eq (fun k ↦ c k * fourierMode k (ofRealVec x))

/-- The Fourier homological solution preserves conjugate-reversal symmetry. -/
lemma homologicalFourierSol_neg_of_conj {ι : Type*} [Fintype ι] (ω : ι → ℝ) {c : (ι → ℤ) → ℂ}
    (hconj : ∀ k : ι → ℤ, c (-k) = conj (c k)) (k : ι → ℤ) :
    homologicalFourierSol ω c (-k) = conj (homologicalFourierSol ω c k) := by
  by_cases hk : k = 0
  · subst hk; simp
  · have hnk : -k ≠ 0 := neg_ne_zero.mpr hk
    rw [homologicalFourierSol_of_ne_zero ω c hnk, homologicalFourierSol_of_ne_zero ω c hk,
      hconj k, map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, freqPairing_neg_left]
    push_cast; ring

end Reality

section HomologicalSolver

/-- Main analytic Diophantine homological equation theorem on complex strips. -/
theorem stripHomologicalSol_spec {ι : Type*} [Fintype ι] {ω : ι → ℝ} {γ τ s σ M : ℝ}
    (hω : IsDiophantineVector ω γ τ) (hσ : 0 < σ) (hσs : σ < s) (hM : 0 ≤ M)
    {g : (ι → ℂ) → ℂ} (hg_diff : DifferentiableOn ℂ g (complexStrip ι s))
    (hg_per : IsTwoPiPeriodicOnC g (complexStrip ι s))
    (hg_bd : ∀ z ∈ complexStrip ι s, ‖g z‖ ≤ M)
    (hg0 : stripFourierCoeff g 0 = 0) :
    let u := stripHomologicalSol ω g
    AnalyticOnNhd ℂ u (complexStrip ι (s - σ)) ∧
      IsTwoPiPeriodicOnC u (complexStrip ι (s - σ)) ∧
      (∀ z ∈ complexStrip ι (s - σ),
        ‖u z‖ ≤ γ⁻¹ * M * (2 * τ / (Real.exp 1 * σ)) ^ τ * (1 + 4 / σ) ^ Fintype.card ι) ∧
      (∀ z ∈ complexStrip ι (s - σ), fderiv ℂ u z (ofRealVec ω) = g z) ∧
      stripFourierCoeff u 0 = 0 ∧
      (IsRealOnReal g → IsRealOnReal u) := by
  have hs : 0 < s := hσ.trans hσs
  have hcoeff := norm_stripFourierCoeff_le hs hg_diff hg_per hg_bd
  have hsum_u := summable_norm_homologicalFourierSol_mul_exp hω hσ hM (fun k _ ↦ hcoeff k)
  have htsum_u := tsum_norm_homologicalFourierSol_mul_exp_le hω hσ hM (fun k _ ↦ hcoeff k)
  have hsum_u0 : Summable (homologicalFourierSol ω (stripFourierCoeff g)) := by
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hsum_u)
    have hexp1 : 1 ≤ Real.exp ((s - σ) * intL1Norm k) :=
      Real.one_le_exp (mul_nonneg (sub_nonneg.mpr hσs.le) (Nat.cast_nonneg _))
    simpa using mul_le_mul_of_nonneg_left hexp1 (norm_nonneg (homologicalFourierSol ω _ k))
  refine ⟨analyticOnNhd_fourierSum hsum_u, isTwoPiPeriodicOnC_fourierSum _ _, ?_, ?_, ?_, ?_⟩
  · intro z hz
    exact (norm_fourierSum_le hsum_u (fun i ↦ (hz i).le)).trans htsum_u
  · intro z hz
    change fderiv ℂ (fourierSum (homologicalFourierSol ω (stripFourierCoeff g))) z
      (ofRealVec ω) = g z
    rw [fderiv_fourierSum_ofRealVec hsum_u hz ω]
    have heq_coeff : (fun k : ι → ℤ ↦
        Complex.I * (freqPairing k ω : ℂ) * homologicalFourierSol ω (stripFourierCoeff g) k) =
        stripFourierCoeff g := funext (mul_homologicalFourierSol_eq hω hg0)
    rw [heq_coeff]
    exact (eq_fourierSum_of_differentiableOn_complexStrip hs hg_diff hg_per hg_bd z
      (complexStrip_mono (by linarith) hz)).symm
  · change stripFourierCoeff (fourierSum (homologicalFourierSol ω (stripFourierCoeff g))) 0 = 0
    rw [stripFourierCoeff_fourierSum hsum_u0 0, homologicalFourierSol_zero]
  · intro hreal
    exact isRealOnReal_fourierSum
      (homologicalFourierSol_neg_of_conj ω (stripFourierCoeff_neg_of_isRealOnReal hreal))

/-- Uniqueness of zero-mean periodic holomorphic solutions to `∂_ω w = g` on a complex strip. -/
theorem eq_stripHomologicalSol_of_dirDeriv_eq {ι : Type*} [Fintype ι] {ω : ι → ℝ} {γ τ s Mw : ℝ}
    (hω : IsDiophantineVector ω γ τ) (hs : 0 < s) (hMw : 0 ≤ Mw)
    {w g : (ι → ℂ) → ℂ} (hw_diff : DifferentiableOn ℂ w (complexStrip ι s))
    (hw_per : IsTwoPiPeriodicOnC w (complexStrip ι s))
    (hw_bd : ∀ z ∈ complexStrip ι s, ‖w z‖ ≤ Mw)
    (hw0 : stripFourierCoeff w 0 = 0)
    (heq : ∀ z ∈ complexStrip ι s, fderiv ℂ w z (ofRealVec ω) = g z) :
    ∀ z ∈ complexStrip ι s, w z = stripHomologicalSol ω g z := by
  have hmul : ∀ k : ι → ℤ,
      (Complex.I * (freqPairing k ω : ℂ)) * stripFourierCoeff w k = stripFourierCoeff g k := by
    intro k
    rw [← stripFourierCoeff_dirDeriv hs hMw hw_diff hw_per hw_bd ω k,
      stripFourierCoeff_def, stripFourierCoeff_def]
    refine MeasureTheory.setIntegral_congr_fun
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) fun x _ ↦ ?_
    exact congrArg (· * fourierMode (-k) _)
      (heq (ofRealVec (fun i ↦ 2 * Real.pi * x i)) (ofRealVec_mem_complexStrip hs _))
  have hcoeff_eq := eq_homologicalFourierSol_of_mul_eq hω hw0 hmul
  intro z hz
  rw [eq_fourierSum_of_differentiableOn_complexStrip hs hw_diff hw_per hw_bd z hz,
    hcoeff_eq, stripHomologicalSol_def]

/-- Any bounded `2π`-periodic holomorphic function on a complex strip with zero mean and
`∂_ω w = 0` vanishes identically on the strip. -/
theorem eq_zero_of_dirDeriv_eq_zero {ι : Type*} [Fintype ι] {ω : ι → ℝ} {γ τ s Mw : ℝ}
    (hω : IsDiophantineVector ω γ τ) (hs : 0 < s) (hMw : 0 ≤ Mw)
    {w : (ι → ℂ) → ℂ} (hw_diff : DifferentiableOn ℂ w (complexStrip ι s))
    (hw_per : IsTwoPiPeriodicOnC w (complexStrip ι s))
    (hw_bd : ∀ z ∈ complexStrip ι s, ‖w z‖ ≤ Mw)
    (hw0 : stripFourierCoeff w 0 = 0)
    (hzero : ∀ z ∈ complexStrip ι s, fderiv ℂ w z (ofRealVec ω) = 0) :
    ∀ z ∈ complexStrip ι s, w z = 0 := by
  intro z hz
  rw [eq_stripHomologicalSol_of_dirDeriv_eq hω hs hMw hw_diff hw_per hw_bd hw0 hzero z hz,
    stripHomologicalSol_zero]

/-- Quantitative Rüssmann bound for an arbitrary zero-mean periodic holomorphic function `w`
whose directional derivative `∂_ω w = g` is bounded by `Mg` on `complexStrip ι s`. -/
theorem norm_le_of_dirDeriv_eq {ι : Type*} [Fintype ι] {ω : ι → ℝ} {γ τ s σ Mw Mg : ℝ}
    (hω : IsDiophantineVector ω γ τ) (hσ : 0 < σ) (hσs : σ < s) (hMw : 0 ≤ Mw) (hMg : 0 ≤ Mg)
    {w g : (ι → ℂ) → ℂ} (hw_diff : DifferentiableOn ℂ w (complexStrip ι s))
    (hw_per : IsTwoPiPeriodicOnC w (complexStrip ι s))
    (hw_bd : ∀ z ∈ complexStrip ι s, ‖w z‖ ≤ Mw)
    (hw0 : stripFourierCoeff w 0 = 0)
    (hg_diff : DifferentiableOn ℂ g (complexStrip ι s))
    (hg_per : IsTwoPiPeriodicOnC g (complexStrip ι s))
    (hg_bd : ∀ z ∈ complexStrip ι s, ‖g z‖ ≤ Mg)
    (heq : ∀ z ∈ complexStrip ι s, fderiv ℂ w z (ofRealVec ω) = g z) :
    ∀ z ∈ complexStrip ι (s - σ),
      ‖w z‖ ≤ γ⁻¹ * Mg * (2 * τ / (Real.exp 1 * σ)) ^ τ * (1 + 4 / σ) ^ Fintype.card ι := by
  have hs : 0 < s := hσ.trans hσs
  have hg0 : stripFourierCoeff g 0 = 0 := by
    have h0 := stripFourierCoeff_fderiv_zero hs hMw hw_diff hw_per hw_bd (ofRealVec ω)
    rw [stripFourierCoeff_def] at h0 ⊢
    rw [← h0]
    refine MeasureTheory.setIntegral_congr_fun
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) fun x _ ↦ ?_
    exact congrArg (· * fourierMode (-0) _)
      (heq (ofRealVec (fun i ↦ 2 * Real.pi * x i)) (ofRealVec_mem_complexStrip hs _)).symm
  have hspec := stripHomologicalSol_spec hω hσ hσs hMg hg_diff hg_per hg_bd hg0
  intro z hz
  rw [eq_stripHomologicalSol_of_dirDeriv_eq hω hs hMw hw_diff hw_per hw_bd hw0 heq z
    (complexStrip_mono (by linarith) hz)]
  exact hspec.2.2.1 z hz

end HomologicalSolver

end Dynamics
