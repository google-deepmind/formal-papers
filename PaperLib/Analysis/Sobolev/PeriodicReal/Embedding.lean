/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Sobolev.PeriodicReal.Basic
public import TauCeti.Analysis.Sobolev.Circle.OfContinuousMap

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Sobolev.Circle.LinearODE.DeterminantLine
import TauCeti.Analysis.Sobolev.Circle.LinearODE.Eigenbasis
import TauCeti.Analysis.Sobolev.Circle.LinearODE.Family
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.MeasureTheory.Measure.AddCircle

/-!
# Sobolev Embeddings and Elliptic Regularity for `PeriodicH`

This module develops the Sobolev embedding, compactness, weak sequential extraction, modulus
contraction, zero-boundary periodic gluing, and classical `C²` elliptic regularity theory for the
real periodic Sobolev spaces `AddCircle.PeriodicH L m` on `AddCircle L`.

## Main declarations

* **Continuous representative (`1 ≤ m`)**:
  `AddCircle.PeriodicH.toContinuousMap`, `AddCircle.PeriodicH.liftRealL2_toContinuousMap`,
  `AddCircle.PeriodicH.toContinuousMap_eq_of_liftRealL2_eq`,
  `AddCircle.PeriodicH.toContinuousMap_toLower`, `AddCircle.PeriodicH.periodic_toContinuousMap_coe`.
* **Compact embeddings**:
  `AddCircle.isCompactOperator_toContinuousMap`, `AddCircle.isCompactOperator_toL2`.
* **Weak-strong sequential extraction in `H¹_per`**:
  `AddCircle.PeriodicH.exists_subseq_weak_and_uniform_tendsto`.
* **Modulus contraction in `H¹_per`**:
  `AddCircle.PeriodicH.abs`, `AddCircle.PeriodicH.toContinuousMap_abs`,
  `AddCircle.PeriodicH.norm_val_abs`, `AddCircle.PeriodicH.norm_deriv_abs_le`,
  `AddCircle.PeriodicH.norm_abs_le`.
* **Zero-boundary periodic gluing**:
  `AddCircle.PeriodicH.periodicGlue`,
  `AddCircle.PeriodicH.toContinuousMap_periodicGlue_of_mem_Icc`,
  `AddCircle.PeriodicH.toContinuousMap_periodicGlue_of_mem_Ioo`,
  `AddCircle.PeriodicH.norm_sq_val_periodicGlue`,
  `AddCircle.PeriodicH.norm_sq_deriv_periodicGlue`.
* **Classical `C²` elliptic regularity**:
  `AddCircle.PeriodicH.contDiff_two_of_hill_eq`, `AddCircle.PeriodicH.ofContDiffTwo`.

## References

* Giovana Alves, Fábio Natali, *Monotonicity of the period map for the equation
  $-\varphi''+\varphi-\varphi^{k}=0$*, arXiv:2212.07561 (2022) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace Real Topology

namespace AddCircle

private noncomputable def liftComplexOfReal (L : ℝ) {f : ℝ → ℝ} (hf : Continuous f)
    (hper : Function.Periodic f L) : C(AddCircle L, ℂ) :=
  ⟨fun x ↦ (liftContinuous L hf hper x : ℂ),
    Complex.continuous_ofReal.comp (liftContinuous L hf hper).continuous⟩

private lemma liftComplexOfReal_coe (L : ℝ) {f : ℝ → ℝ} (hf : Continuous f)
    (hper : Function.Periodic f L) (x : ℝ) :
    liftComplexOfReal L hf hper (x : AddCircle L) = (f x : ℂ) := by
  simp [liftComplexOfReal, liftContinuous_coe]

private lemma norm_two_pi_I_mul_intCast_div_sq (L : ℝ) [hL : Fact (0 < L)] (n : ℤ) :
    ‖(2 * Real.pi * I * n / L : ℂ)‖ ^ 2 = (2 * Real.pi * |(n : ℝ)| / L) ^ 2 := by
  simp only [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, abs_of_pos hL.out, Complex.norm_I, mul_one, Complex.norm_intCast]

/-! ### 1. Continuous representative for `1 ≤ m` -/

namespace PeriodicH

private lemma liftContinuous_comp_mk (L : ℝ) (g : C(AddCircle L, ℝ)) :
    liftContinuous L (g.continuous.comp (AddCircle.continuous_mk' L)) (fun x ↦ by simp) = g := by
  ext x; obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x; exact liftContinuous_coe L _ _ y

section ContinuousRep

variable (L : ℝ) [hL : Fact (0 < L)]

private lemma coeFn_liftRealL2_haar {f : ℝ → ℝ} (hf : Continuous f)
    (hper : Function.Periodic f L) :
    (liftRealL2 L hf hper : AddCircle L → ℝ) =ᵐ[AddCircle.haarAddCircle]
      liftContinuous L hf hper := by
  have hae : Filter.EventuallyEq (MeasureTheory.ae (ENNReal.ofReal L • AddCircle.haarAddCircle))
      (liftRealL2 L hf hper) (liftContinuous L hf hper) := by
    rw [← AddCircle.volume_eq_smul_haarAddCircle (T := L)]; exact coeFn_liftRealL2 L hf hper
  exact (Measure.ae_ennreal_smul_measure_iff
    (p := fun x ↦ liftRealL2 L hf hper x = liftContinuous L hf hper x)
    (ENNReal.ofReal_pos.2 hL.out).ne').1 hae

private lemma fourierCoeff_liftRealL2 {f : ℝ → ℝ} (hf : Continuous f)
    (hper : Function.Periodic f L) (n : ℤ) :
    fourierCoeff (fun x : AddCircle L ↦ (liftRealL2 L hf hper x : ℂ)) n =
      fourierCoeff (liftComplexOfReal L hf hper) n := by
  refine congrFun (fourierCoeff_congr_ae (T := L) ?_) n
  filter_upwards [coeFn_liftRealL2_haar L hf hper] with x hx
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [hx, liftContinuous_coe, liftComplexOfReal_coe]

omit hL in
private lemma hasDerivAt_liftComplexOfReal {f f' : ℝ → ℝ} (hf : Continuous f)
    (hper : Function.Periodic f L) (hf' : Continuous f') (hper' : Function.Periodic f' L)
    (hderiv : ∀ x : ℝ, HasDerivAt f (f' x) x) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ liftComplexOfReal L hf hper (y : AddCircle L))
      (liftComplexOfReal L hf' hper' (x : AddCircle L)) x := by
  simp_rw [liftComplexOfReal_coe]; exact (hderiv x).ofReal_comp

private lemma toLp_eq_liftRealL2 {f : ℝ → ℝ} (hf : Continuous f)
    (hper : Function.Periodic f L) :
    ContinuousMap.toLp 2 (volume : Measure (AddCircle L)) ℝ (liftContinuous L hf hper) =
      liftRealL2 L hf hper := by
  apply Lp.ext
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) volume (liftContinuous L hf hper),
    coeFn_liftRealL2 L hf hper] with x hx₁ hx₂
  rw [hx₁, hx₂]

/-- The continuous representative of an element `u : PeriodicH L m` (`1 ≤ m`), given by the real
part of the continuous representative of `u.toCircleSobolev L m`. -/
@[expose]
def toContinuousMap {m : ℕ} (hm : 1 ≤ m) : PeriodicH L m →L[ℝ] C(AddCircle L, ℝ) :=
  (ContinuousLinearMap.compLeftContinuous ℝ (AddCircle L) Complex.reCLM) ∘L
    ((TauCeti.CircleSobolev.toContinuousMap L
      (by have : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm; linarith)).restrictScalars ℝ) ∘L
    (toCircleSobolev L m)

@[grind =]
theorem toContinuousMap_apply {m : ℕ} (hm : 1 ≤ m) (u : PeriodicH L m) (x : AddCircle L) :
    toContinuousMap L hm u x =
      (TauCeti.CircleSobolev.toContinuousMap L
        (by have : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm; linarith)
        (u.toCircleSobolev L m) x).re := rfl

/-- The complex continuous representative of `u.toCircleSobolev L m` is real-valued everywhere. -/
theorem ofReal_toContinuousMap {m : ℕ} (hm : 1 ≤ m) (u : PeriodicH L m) (x : AddCircle L) :
    ((u.toContinuousMap L hm x : ℝ) : ℂ) =
      TauCeti.CircleSobolev.toContinuousMap L
        (by have : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm; linarith)
        (u.toCircleSobolev L m) x := by
  have hconj : starRingEnd ℂ (TauCeti.CircleSobolev.toContinuousMap L
      (by have : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm; linarith) (u.toCircleSobolev L m) x) =
      TauCeti.CircleSobolev.toContinuousMap L
        (by have : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm; linarith)
        (u.toCircleSobolev L m) x := by
    rw [TauCeti.CircleSobolev.toContinuousMap_apply, Complex.conj_tsum]
    refine (tsum_congr fun n ↦ ?_).trans (Equiv.tsum_eq (Equiv.neg ℤ)
      (fun n : ℤ ↦ fourier n x • (u.toCircleSobolev L m).coeff n))
    simp only [Equiv.neg_apply, smul_eq_mul, map_mul, coeff_toCircleSobolev,
      coeff_realL2ToCircleSobolev0_neg, fourier_neg]
  exact Complex.ext rfl (Complex.conj_eq_iff_im.1 hconj).symm

/-- The pullback to `ℝ` of `u.toContinuousMap L hm` is `L`-periodic. -/
theorem periodic_toContinuousMap_coe {m : ℕ} (u : PeriodicH L m) (hm : 1 ≤ m) :
    Function.Periodic (fun x : ℝ ↦ u.toContinuousMap L hm x) L := fun x ↦ by simp

/-- Lifting `u.toContinuousMap L hm` back to `Lp ℝ 2 (volume : Measure (AddCircle L))` recovers
`u.val`. -/
@[simp, grind =]
theorem liftRealL2_toContinuousMap {m : ℕ} (hm : 1 ≤ m) (u : PeriodicH L m) :
    liftRealL2 L ((u.toContinuousMap L hm).continuous.comp (AddCircle.continuous_mk' L))
      (by exact periodic_toContinuousMap_coe L u hm) = u.val := by
  have hm' : (1 : ℝ) / 2 < (m : ℝ) := by have : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm; linarith
  apply realL2ToCircleSobolev0_injective L
  apply (TauCeti.CircleSobolev.toLpₗᵢ L).injective
  rw [← inclusion_toCircleSobolev L m u]
  have hcast : TauCeti.CircleSobolev.inclusion (Nat.cast_nonneg m) (u.toCircleSobolev L m) =
      TauCeti.CircleSobolev.inclusion (by linarith : (0 : ℝ) ≤ (m : ℝ))
        (u.toCircleSobolev L m) := rfl
  have hae : (realL2ToCircleSobolev0 L (liftRealL2 L
      ((u.toContinuousMap L hm).continuous.comp (AddCircle.continuous_mk' L))
      (by exact periodic_toContinuousMap_coe L u hm)) : TauCeti.CircleSobolev 0 ℂ) =
      TauCeti.CircleSobolev.ofContinuousMap L
        (TauCeti.CircleSobolev.toContinuousMap L hm' (u.toCircleSobolev L m)) := by
    apply TauCeti.CircleSobolev.ext; ext n
    rw [TauCeti.CircleSobolev.coeff_ofContinuousMap, coeff_realL2ToCircleSobolev0]
    refine congrFun (fourierCoeff_congr_ae ?_) n
    filter_upwards [coeFn_liftRealL2_haar L
      ((u.toContinuousMap L hm).continuous.comp (AddCircle.continuous_mk' L))
      (by exact periodic_toContinuousMap_coe L u hm)] with x hx
    rw [hx, liftContinuous_comp_mk]; exact ofReal_toContinuousMap L hm u x
  rw [hae, TauCeti.CircleSobolev.ofContinuousMap_toContinuousMap, hcast,
    TauCeti.CircleSobolev.toLpₗᵢ_inclusion_eq_toLp_toContinuousMap L hm' (u.toCircleSobolev L m)]

/-- Uniqueness of the continuous `L`-periodic representative of `u.val`. -/
theorem toContinuousMap_eq_liftContinuous_of_liftRealL2_eq {m : ℕ} (hm : 1 ≤ m)
    (u : PeriodicH L m) {f : ℝ → ℝ} (hf : Continuous f) (hper : Function.Periodic f L)
    (h : liftRealL2 L hf hper = u.val) : u.toContinuousMap L hm = liftContinuous L hf hper := by
  have hae' : (u.toContinuousMap L hm : AddCircle L → ℝ) =ᵐ[AddCircle.haarAddCircle]
      liftContinuous L hf hper := by
    filter_upwards [coeFn_liftRealL2_haar L
      ((u.toContinuousMap L hm).continuous.comp (AddCircle.continuous_mk' L))
      (by exact periodic_toContinuousMap_coe L u hm),
      coeFn_liftRealL2_haar L hf hper] with x hx₁ hx₂
    rw [← liftContinuous_comp_mk L (u.toContinuousMap L hm), ← hx₁, ← hx₂,
      liftRealL2_toContinuousMap L hm u, h]
  exact ContinuousMap.ext
    (congrFun ((u.toContinuousMap L hm).continuous.ae_eq_iff_eq AddCircle.haarAddCircle
      (liftContinuous L hf hper).continuous |>.1 hae'))

/-- Uniqueness of the pointwise `L`-periodic representative of `u.val` on `ℝ`. -/
theorem toContinuousMap_eq_of_liftRealL2_eq {m : ℕ} (hm : 1 ≤ m) (u : PeriodicH L m)
    {f : ℝ → ℝ} (hf : Continuous f) (hper : Function.Periodic f L)
    (h : liftRealL2 L hf hper = u.val) (x : ℝ) : u.toContinuousMap L hm x = f x := by
  rw [toContinuousMap_eq_liftContinuous_of_liftRealL2_eq L hm u hf hper h, liftContinuous_coe]

/-- Compatibility of `toContinuousMap` with the canonical Sobolev inclusion `toLower`. -/
@[simp, grind =]
theorem toContinuousMap_toLower {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (hm₁ : 1 ≤ m₁) (u : PeriodicH L m₂) :
    (toLower L h u).toContinuousMap L hm₁ = u.toContinuousMap L (hm₁.trans h) := by
  rw [toContinuousMap_eq_liftContinuous_of_liftRealL2_eq L hm₁ (toLower L h u)
    ((u.toContinuousMap L (hm₁.trans h)).continuous.comp (AddCircle.continuous_mk' L))
    (by exact periodic_toContinuousMap_coe L u (hm₁.trans h))
    (by rw [liftRealL2_toContinuousMap, val_toLower]), liftContinuous_comp_mk]

/-- `PeriodicH.toContinuousMap L hm` is injective. -/
theorem toContinuousMap_injective {m : ℕ} (hm : 1 ≤ m) :
    Function.Injective (toContinuousMap L hm) := by
  intro u v huv; apply PeriodicH.ext
  rw [← liftRealL2_toContinuousMap L hm u, ← liftRealL2_toContinuousMap L hm v]
  congr 1; ext x; exact congrFun (congrArg DFunLike.coe huv) (x : AddCircle L)

end ContinuousRep

end PeriodicH

/-! ### 2. Compact embeddings `H^1_per → C` and `H^1_per → L^2` -/

section Compact

variable (L : ℝ) [hL : Fact (0 < L)]

/-- **Rellich–Kondrachov compact embedding into continuous functions**: the inclusion
`PeriodicH L 1 →L[ℝ] C(AddCircle L, ℝ)` is a compact operator. -/
theorem isCompactOperator_toContinuousMap :
    IsCompactOperator (PeriodicH.toContinuousMap L (le_rfl : 1 ≤ 1)) := by
  have hlt : (3 / 4 : ℝ) < (1 : ℕ) := by norm_num
  have hcomp : PeriodicH.toContinuousMap L (le_rfl : 1 ≤ 1) =
      ((ContinuousLinearMap.compLeftContinuous ℝ (AddCircle L) Complex.reCLM) ∘L
        ((TauCeti.CircleSobolev.toContinuousMap L (by norm_num)).restrictScalars ℝ)) ∘L
      (((TauCeti.CircleSobolev.inclusion (E := ℂ) hlt.le).restrictScalars ℝ) ∘L
        (PeriodicH.toCircleSobolev L 1)) := by
    ext u x
    simp only [PeriodicH.toContinuousMap_apply, ContinuousLinearMap.coe_comp,
      Function.comp_apply, ContinuousLinearMap.coe_restrictScalars']
    rw [TauCeti.CircleSobolev.toContinuousMap_inclusion]; rfl
  rw [hcomp, ContinuousLinearMap.coe_comp]
  exact ((TauCeti.CircleSobolev.isCompactOperator_inclusion (E := ℂ) hlt).comp_clm
    (PeriodicH.toCircleSobolev L 1)).clm_comp _

/-- **Rellich–Kondrachov compact embedding into `L²`**: the inclusion
`PeriodicH L 1 →L[ℝ] Lp ℝ 2 (volume : Measure (AddCircle L))` is a compact operator. -/
theorem isCompactOperator_toL2 : IsCompactOperator (PeriodicH.toL2 L 1) := by
  have hlt : (0 : ℝ) < (1 : ℕ) := by norm_num
  have hcomp : PeriodicH.toL2 L 1 =
      (circleSobolev0ToRealL2 L) ∘L
        (((TauCeti.CircleSobolev.inclusion (E := ℂ) hlt.le).restrictScalars ℝ) ∘L
          (PeriodicH.toCircleSobolev L 1)) := by
    ext u
    simp only [PeriodicH.toL2_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.coe_restrictScalars']
    rw [PeriodicH.inclusion_toCircleSobolev, circleSobolev0ToRealL2_realL2ToCircleSobolev0]
  rw [hcomp, ContinuousLinearMap.coe_comp]
  exact ((TauCeti.CircleSobolev.isCompactOperator_inclusion (E := ℂ) hlt).comp_clm
    (PeriodicH.toCircleSobolev L 1)).clm_comp (circleSobolev0ToRealL2 L)

end Compact

/-! ### 3. Weak-strong sequential extraction in `PeriodicH L 1` -/

namespace PeriodicH

section WeakStrong

variable (L : ℝ) [hL : Fact (0 < L)]

private theorem isInducing_toℓ2 :
    IsInducing (fun u : PeriodicH L 1 ↦ TauCeti.CircleSobolev.toℓ2ₗᵢ (u.toCircleSobolev L 1)) := by
  have hL0 : 0 < L := hL.out
  let C : ℝ := Real.sqrt (L * max 1 ((2 * Real.pi / L) ^ 2))
  have hC : 0 < C := Real.sqrt_pos.2 (by positivity)
  have hbound : ∀ u : PeriodicH L 1, ‖u‖ ≤ C * ‖u.toCircleSobolev L 1‖ := fun u ↦ by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, Real.sq_sqrt (by positivity), norm_sq_eq, Finset.Icc_self, Finset.sum_singleton,
      deriv_of_le le_rfl, norm_sq_eq_mul_norm_sq_realL2ToCircleSobolev0 L,
      norm_sq_periodicIterDeriv L 1 u.mem le_rfl, TauCeti.CircleSobolev.norm_sq_eq_tsum,
      TauCeti.CircleSobolev.norm_sq_eq_tsum]
    have hsum1 := (TauCeti.CircleSobolev.hasSum_norm_sq (realL2ToCircleSobolev0 L u.val)).summable
    have hsum2 : Summable fun k : ℤ ↦
        ((2 * Real.pi * (k : ℝ) / L) ^ 2) ^ 1 *
          ‖(realL2ToCircleSobolev0 L u.val).coeff k‖ ^ 2 := (memPeriodicH_iff L 1 u.val).1 u.mem
    have hsum3 := (TauCeti.CircleSobolev.hasSum_norm_sq (u.toCircleSobolev L 1)).summable
    rw [← mul_add, ← Summable.tsum_add hsum1 hsum2, mul_assoc,
      ← hsum3.tsum_mul_left (max 1 ((2 * Real.pi / L) ^ 2))]
    refine mul_le_mul_of_nonneg_left (Summable.tsum_le_tsum (fun n ↦ ?_) (hsum1.add hsum2)
      (hsum3.mul_left _)) hL0.le
    simp only [mul_zero, TauCeti.CircleSobolev.weight_def, pow_one, coeff_toCircleSobolev]
    have hw2 : (1 + |(n : ℝ)|) ^ (2 * ((1 : ℕ) : ℝ)) = (1 + |(n : ℝ)|) ^ 2 := by norm_num
    rw [Real.rpow_zero, hw2, one_mul]
    have hsq : (2 * Real.pi * (n : ℝ) / L) ^ 2 = (2 * Real.pi / L) ^ 2 * |(n : ℝ)| ^ 2 := by
      rw [sq_abs]; ring
    have hpoly : 1 + |(n : ℝ)| ^ 2 ≤ (1 + |(n : ℝ)|) ^ 2 := by nlinarith [abs_nonneg (n : ℝ)]
    have h1 : 1 + (2 * Real.pi * (n : ℝ) / L) ^ 2 ≤
        max 1 ((2 * Real.pi / L) ^ 2) * (1 + |(n : ℝ)|) ^ 2 := by
      calc 1 + (2 * Real.pi * (n : ℝ) / L) ^ 2
          = 1 * 1 + (2 * Real.pi / L) ^ 2 * |(n : ℝ)| ^ 2 := by rw [hsq, one_mul]
        _ ≤ max 1 ((2 * Real.pi / L) ^ 2) * 1 +
              max 1 ((2 * Real.pi / L) ^ 2) * |(n : ℝ)| ^ 2 := by
            gcongr; exacts [le_max_left _ _, le_max_right _ _]
        _ = max 1 ((2 * Real.pi / L) ^ 2) * (1 + |(n : ℝ)| ^ 2) := by ring
        _ ≤ max 1 ((2 * Real.pi / L) ^ 2) * (1 + |(n : ℝ)|) ^ 2 :=
            mul_le_mul_of_nonneg_left hpoly (le_trans zero_le_one (le_max_left _ _))
    nlinarith [sq_nonneg ‖(realL2ToCircleSobolev0 L u.val).coeff n‖]
  rw [isInducing_iff_nhds]; intro u
  rw [(Metric.nhds_basis_ball.comap _).eq_biInf, Metric.nhds_basis_ball.eq_biInf]
  refine le_antisymm ?_ ?_
  · let M := ‖toCircleSobolev L 1‖ + 1
    have hM : 0 < M := by positivity
    refine le_iInf₂ fun ε hε ↦ iInf₂_le_of_le (ε / M) (div_pos hε hM) fun v hv ↦ ?_
    rw [Filter.mem_principal] at hv ⊢
    refine fun x hx ↦ hv ?_
    rw [Metric.mem_ball, dist_eq_norm] at hx
    rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm, ← TauCeti.CircleSobolev.toℓ2ₗᵢ.map_sub,
      ← (toCircleSobolev L 1).map_sub, TauCeti.CircleSobolev.toℓ2ₗᵢ.norm_map]
    calc ‖(x - u).toCircleSobolev L 1‖ ≤ ‖toCircleSobolev L 1‖ * ‖x - u‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ M * ‖x - u‖ := mul_le_mul_of_nonneg_right (lt_add_one _).le (norm_nonneg _)
      _ < M * (ε / M) := mul_lt_mul_of_pos_left hx hM
      _ = ε := mul_div_cancel₀ ε hM.ne'
  · refine le_iInf₂ fun ε hε ↦ iInf₂_le_of_le (ε / C) (div_pos hε hC) fun v hv ↦ ?_
    rw [Filter.mem_principal] at hv ⊢
    refine fun x hx ↦ hv ?_
    rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm, ← TauCeti.CircleSobolev.toℓ2ₗᵢ.map_sub,
      ← (toCircleSobolev L 1).map_sub, TauCeti.CircleSobolev.toℓ2ₗᵢ.norm_map] at hx
    rw [Metric.mem_ball, dist_eq_norm]
    calc ‖x - u‖ ≤ C * ‖(x - u).toCircleSobolev L 1‖ := hbound (x - u)
      _ < C * (ε / C) := mul_lt_mul_of_pos_left hx hC
      _ = ε := mul_div_cancel₀ ε hC.ne'

private instance instSecondCountablePeriodicH1 : SecondCountableTopology (PeriodicH L 1) :=
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have : TopologicalSpace.SeparableSpace (lp (fun _ : ℤ ↦ ℂ) 2) :=
    lp.separableSpace (by norm_num)
  have : SecondCountableTopology (lp (fun _ : ℤ ↦ ℂ) 2) :=
    UniformSpace.secondCountable_of_separable (lp (fun _ : ℤ ↦ ℂ) 2)
  (isInducing_toℓ2 L).secondCountableTopology

private instance instSeparableSpacePeriodicH1 :
    TopologicalSpace.SeparableSpace (PeriodicH L 1) :=
  TopologicalSpace.SecondCountableTopology.to_separableSpace

private lemma periodicH1_inner_eq (x y : PeriodicH L 1) :
    ⟪x, y⟫_ℝ = ⟪x.val, y.val⟫_ℝ + ⟪x.deriv 1, y.deriv 1⟫_ℝ := by simp [inner_def]

private lemma periodicH1_inner_add_right (x y z : PeriodicH L 1) :
    ⟪x, y + z⟫_ℝ = ⟪x, y⟫_ℝ + ⟪x, z⟫_ℝ := by
  simp only [periodicH1_inner_eq, val_add, deriv_add, inner_add_right]; ring

private lemma periodicH1_inner_sub_right (x y z : PeriodicH L 1) :
    ⟪x, y - z⟫_ℝ = ⟪x, y⟫_ℝ - ⟪x, z⟫_ℝ := by
  simp only [periodicH1_inner_eq, val_sub, deriv_sub, inner_sub_right]; ring

private lemma periodicH1_inner_smul_right (x y : PeriodicH L 1) (r : ℝ) :
    ⟪x, r • y⟫_ℝ = r * ⟪x, y⟫_ℝ := by
  simp only [periodicH1_inner_eq, val_smul, deriv_smul, inner_smul_right]; ring

private lemma periodicH1_inner_toDual_eq (x y : PeriodicH L 1) :
    ⟪x, y⟫_ℝ = (InnerProductSpace.toDual ℝ (PeriodicH L 1) x) y := by
  have hpol {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a b : E) :
      4 * ⟪a, b⟫_ℝ = ‖a + b‖ ^ 2 - ‖a - b‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq (a + b), ← real_inner_self_eq_norm_sq (a - b),
      inner_add_left, inner_add_right, inner_add_right,
      inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm b a]; ring
  rw [InnerProductSpace.toDual_apply_apply (𝕜 := ℝ)]
  have h1 := hpol (E := PeriodicH L 1) x y
  have h2 := hpol x.val y.val
  have h3 := hpol (x.deriv 1) (y.deriv 1)
  have h4 := periodicH1_inner_eq L x y
  have hadd := norm_sq_eq (x + y); have hsub := norm_sq_eq (x - y)
  rw [Finset.Icc_self, Finset.sum_singleton] at hadd hsub
  rw [val_add, deriv_add] at hadd; rw [val_sub, deriv_sub] at hsub; linarith

private lemma abs_inner_le_mul_norm (x y : PeriodicH L 1) : |⟪x, y⟫_ℝ| ≤ ‖x‖ * ‖y‖ := by
  have h1 : |⟪x, y⟫_ℝ| ≤ ‖x.val‖ * ‖y.val‖ + ‖x.deriv 1‖ * ‖y.deriv 1‖ := by
    rw [periodicH1_inner_eq]
    exact (abs_add_le _ _).trans
      (add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _))
  refine h1.trans ((pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_)
  rw [mul_pow, norm_sq_eq x, norm_sq_eq y, Finset.Icc_self, Finset.sum_singleton,
    Finset.sum_singleton]
  nlinarith [sq_nonneg (‖x.val‖ * ‖y.deriv 1‖ - ‖x.deriv 1‖ * ‖y.val‖)]

private theorem exists_weak_tendsto_subseq (u : ℕ → PeriodicH L 1)
    {C : ℝ} (hC : ∀ n : ℕ, ‖u n‖ ≤ C) (hC_nonneg : 0 ≤ C) :
    ∃ (φ₁ : ℕ → ℕ) (u₀ : PeriodicH L 1), StrictMono φ₁ ∧
      ∀ w : PeriodicH L 1, Tendsto (fun k ↦ ⟪u (φ₁ k), w⟫_ℝ) atTop (𝓝 ⟪u₀, w⟫_ℝ) := by
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq (PeriodicH L 1)
  let K : Set (ℕ → ℝ) := Set.pi Set.univ fun m : ℕ ↦ Set.Icc (-C * ‖d m‖) (C * ‖d m‖)
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hfK : ∀ n : ℕ, (fun m : ℕ ↦ ⟪u n, d m⟫_ℝ) ∈ K := fun n m _ ↦ by
    rw [Set.mem_Icc, neg_mul]
    exact abs_le.1 ((abs_inner_le_mul_norm L (u n) (d m)).trans
      (mul_le_mul_of_nonneg_right (hC n) (norm_nonneg _)))
  obtain ⟨α, _, φ₁, hφ₁, hα⟩ := hK.tendsto_subseq hfK
  have hα_pt : ∀ m : ℕ, Tendsto (fun k ↦ ⟪u (φ₁ k), d m⟫_ℝ) atTop (𝓝 (α m)) :=
    fun m ↦ (continuous_apply m).continuousAt.tendsto.comp hα
  have hlim_exists : ∀ w : PeriodicH L 1,
      ∃ l : ℝ, Tendsto (fun k ↦ ⟪u (φ₁ k), w⟫_ℝ) atTop (𝓝 l) := by
    intro w
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε ↦ ?_)
    obtain ⟨m, hm⟩ := Metric.denseRange_iff.1 hd w (ε / (3 * (C + 1))) (by positivity)
    rw [dist_eq_norm] at hm
    obtain ⟨K₀, hK₀⟩ := Metric.cauchySeq_iff.1 (hα_pt m).cauchySeq (ε / 3) (by positivity)
    refine ⟨K₀, fun k hk l hl ↦ ?_⟩
    have hbound_k (j : ℕ) : |⟪u (φ₁ j), w - d m⟫_ℝ| < ε / 3 := by
      have hCpos : C + 1 ≠ 0 := by positivity
      calc |⟪u (φ₁ j), w - d m⟫_ℝ|
          ≤ ‖u (φ₁ j)‖ * ‖w - d m‖ := abs_inner_le_mul_norm L _ _
        _ ≤ (C + 1) * ‖w - d m‖ := mul_le_mul_of_nonneg_right
            ((hC _).trans (lt_add_one C).le) (norm_nonneg _)
        _ < (C + 1) * (ε / (3 * (C + 1))) := mul_lt_mul_of_pos_left hm (by positivity)
        _ = ε / 3 := by field_simp
    have h3 : |⟪u (φ₁ k), d m⟫_ℝ - ⟪u (φ₁ l), d m⟫_ℝ| < ε / 3 := by
      simpa [Real.dist_eq] using hK₀ k hk l hl
    have hdiff : ⟪u (φ₁ k), w⟫_ℝ - ⟪u (φ₁ l), w⟫_ℝ =
        ⟪u (φ₁ k), w - d m⟫_ℝ + (⟪u (φ₁ k), d m⟫_ℝ - ⟪u (φ₁ l), d m⟫_ℝ) -
          ⟪u (φ₁ l), w - d m⟫_ℝ := by
      rw [periodicH1_inner_sub_right, periodicH1_inner_sub_right]; ring
    rw [Real.dist_eq, hdiff]
    have htri1 := abs_sub (⟪u (φ₁ k), w - d m⟫_ℝ + (⟪u (φ₁ k), d m⟫_ℝ - ⟪u (φ₁ l), d m⟫_ℝ))
      (⟪u (φ₁ l), w - d m⟫_ℝ)
    have htri2 := abs_add_le (⟪u (φ₁ k), w - d m⟫_ℝ) (⟪u (φ₁ k), d m⟫_ℝ - ⟪u (φ₁ l), d m⟫_ℝ)
    linarith [hbound_k k, hbound_k l, h3]
  choose Λ hΛ using hlim_exists
  let ΛCLM : PeriodicH L 1 →L[ℝ] ℝ := LinearMap.mkContinuous
    { toFun := Λ
      map_add' := fun w₁ w₂ ↦ tendsto_nhds_unique (hΛ (w₁ + w₂))
        (by simpa [periodicH1_inner_add_right] using (hΛ w₁).add (hΛ w₂))
      map_smul' := fun r w ↦ tendsto_nhds_unique (hΛ (r • w))
        (by simpa [periodicH1_inner_smul_right] using (hΛ w).const_mul r) }
    C fun w ↦ by
      rw [Real.norm_eq_abs]
      refine le_of_tendsto_of_tendsto (hΛ w).abs tendsto_const_nhds
        (Eventually.of_forall fun k ↦ ?_)
      exact (abs_inner_le_mul_norm L (u (φ₁ k)) w).trans
        (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))
  let u₀ : PeriodicH L 1 := (InnerProductSpace.toDual ℝ (PeriodicH L 1)).symm ΛCLM
  refine ⟨φ₁, u₀, hφ₁, fun w ↦ ?_⟩
  have hinner : ⟪u₀, w⟫_ℝ = Λ w := by
    rw [periodicH1_inner_toDual_eq]
    exact congrArg (fun f : PeriodicH L 1 →L[ℝ] ℝ ↦ f w)
      ((InnerProductSpace.toDual ℝ (PeriodicH L 1)).apply_symm_apply ΛCLM)
  rw [hinner]; exact hΛ w

private noncomputable def circleContinuousToL2 :
    C(AddCircle L, ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure (AddCircle L)) :=
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  ContinuousMap.toLp 2 volume ℝ

private lemma circleContinuousToL2_toContinuousMap (x : PeriodicH L 1) :
    circleContinuousToL2 L (x.toContinuousMap L le_rfl) = x.val := by
  have h2 := liftRealL2_toContinuousMap L (le_rfl : 1 ≤ 1) x
  rwa [← toLp_eq_liftRealL2, liftContinuous_comp_mk] at h2

private lemma weak_and_unif_limit_eq (v : ℕ → PeriodicH L 1) (u₀ : PeriodicH L 1)
    (g₀ : C(AddCircle L, ℝ))
    (hweak : ∀ w : PeriodicH L 1, Tendsto (fun k ↦ ⟪v k, w⟫_ℝ) atTop (𝓝 ⟪u₀, w⟫_ℝ))
    (hunif : Tendsto (fun k ↦ (v k).toContinuousMap L le_rfl) atTop (𝓝 g₀)) :
    g₀ = u₀.toContinuousMap L le_rfl := by
  have hLp_conv : Tendsto (fun k ↦ (v k).val) atTop (𝓝 (circleContinuousToL2 L g₀)) := by
    simpa only [Function.comp_def, circleContinuousToL2_toContinuousMap L] using
      (circleContinuousToL2 L).continuous.continuousAt.tendsto.comp hunif
  have hL2_eq : u₀.val = circleContinuousToL2 L g₀ := by
    refine ext_inner_left ℝ fun ψ ↦ ?_
    let fΨ : Lp ℝ 2 (volume : Measure (AddCircle L)) →L[ℝ] ℝ := innerSL ℝ ψ
    let Fψ : PeriodicH L 1 →L[ℝ] ℝ := fΨ.comp (toL2 L 1)
    let wψ : PeriodicH L 1 := (InnerProductSpace.toDual ℝ (PeriodicH L 1)).symm Fψ
    have hweak_ψ : Tendsto (fun k ↦ ⟪ψ, (v k).val⟫_ℝ) atTop (𝓝 ⟪ψ, u₀.val⟫_ℝ) := by
      have hw : ∀ x : PeriodicH L 1, ⟪ψ, x.val⟫_ℝ = ⟪wψ, x⟫_ℝ := fun x ↦ by
        rw [periodicH1_inner_toDual_eq]
        have hF : Fψ x = ⟪ψ, x.val⟫_ℝ := by
          dsimp only [Fψ, fΨ]; simp [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
        rw [← hF]
        exact (congrArg (fun f : PeriodicH L 1 →L[ℝ] ℝ ↦ f x)
          ((InnerProductSpace.toDual ℝ (PeriodicH L 1)).apply_symm_apply Fψ)).symm
      have hweak' : Tendsto (fun k ↦ ⟪wψ, v k⟫_ℝ) atTop (𝓝 ⟪wψ, u₀⟫_ℝ) := by
        have hcomm (a b : PeriodicH L 1) : ⟪a, b⟫_ℝ = ⟪b, a⟫_ℝ := by
          simp only [periodicH1_inner_eq]; rw [real_inner_comm a.val b.val,
            real_inner_comm (a.deriv 1) (b.deriv 1)]
        have hfn : (fun k ↦ ⟪wψ, v k⟫_ℝ) = fun k ↦ ⟪v k, wψ⟫_ℝ := funext fun k ↦ hcomm wψ (v k)
        rw [hfn, hcomm wψ u₀]; exact hweak wψ
      simpa only [hw] using hweak'
    have hstrong_ψ :
        Tendsto (fun k ↦ ⟪ψ, (v k).val⟫_ℝ) atTop (𝓝 ⟪ψ, circleContinuousToL2 L g₀⟫_ℝ) := by
      simpa only [Function.comp_def, fΨ, innerSL_apply_apply] using
        fΨ.continuous.continuousAt.tendsto.comp hLp_conv
    exact tendsto_nhds_unique hweak_ψ hstrong_ψ
  have hglift : liftRealL2 L (g₀.continuous.comp (AddCircle.continuous_mk' L))
      (fun x ↦ by simp) = u₀.val := by
    refine (toLp_eq_liftRealL2 L (g₀.continuous.comp (AddCircle.continuous_mk' L))
      (fun x ↦ by simp)).symm.trans ?_
    rw [liftContinuous_comp_mk]; exact hL2_eq.symm
  have huniq := toContinuousMap_eq_liftContinuous_of_liftRealL2_eq L (le_rfl : 1 ≤ 1) u₀
    (g₀.continuous.comp (AddCircle.continuous_mk' L)) (fun x ↦ by simp) hglift
  rw [liftContinuous_comp_mk] at huniq; exact huniq.symm

private lemma weak_liminf_norm_le (v : ℕ → PeriodicH L 1) (u₀ : PeriodicH L 1)
    {C : ℝ} (hC : ∀ k : ℕ, ‖v k‖ ≤ C)
    (hweak : ∀ w : PeriodicH L 1, Tendsto (fun k ↦ ⟪v k, w⟫_ℝ) atTop (𝓝 ⟪u₀, w⟫_ℝ)) :
    ‖u₀‖ ≤ Filter.liminf (fun k ↦ ‖v k‖) Filter.atTop := by
  have hcobdd : Filter.IsCoboundedUnder (· ≥ ·) atTop (fun k ↦ ‖v k‖) :=
    ⟨C, fun a ha ↦ by
      rw [Filter.eventually_map] at ha; obtain ⟨k, hk⟩ := ha.exists; exact hk.trans (hC k)⟩
  rcases eq_or_ne u₀ 0 with hu₀_eq | hu₀_ne
  · rw [hu₀_eq, norm_zero]
    exact Filter.le_liminf_of_le (Eventually.of_forall fun _ ↦ norm_nonneg _) (hf := hcobdd)
  · have hu₀_pos : 0 < ‖u₀‖ := norm_pos_iff.2 hu₀_ne
    have htend : Tendsto (fun k ↦ ⟪v k, u₀⟫_ℝ / ‖u₀‖) atTop (𝓝 ‖u₀‖) := by
      have h1 := (hweak u₀).div_const ‖u₀‖
      have hself : ⟪u₀, u₀⟫_ℝ = ‖u₀‖ ^ 2 := by
        rw [inner_def, norm_sq_eq]; simp only [real_inner_self_eq_norm_sq]
      rw [hself, sq, mul_div_cancel_right₀ _ hu₀_pos.ne'] at h1; exact h1
    rw [← htend.liminf_eq]
    refine Filter.liminf_le_liminf (Eventually.of_forall fun k ↦ ?_)
      (hv := htend.isBoundedUnder_ge) (hu := hcobdd)
    rw [div_le_iff₀ hu₀_pos]
    exact (le_abs_self _).trans (abs_inner_le_mul_norm L (v k) u₀)

/-- **Sequential weak-strong compactness in `H¹_per([0, L])`**: every norm-bounded sequence in
`PeriodicH L 1` admits a subsequence converging weakly in `H¹_per`, uniformly in
`C(AddCircle L, ℝ)`, and strongly in `L²(AddCircle L)`, with weak lower semicontinuity of the
`H¹_per` norm. -/
theorem exists_subseq_weak_and_uniform_tendsto (u : ℕ → PeriodicH L 1)
    (hbdd : ∃ C : ℝ, ∀ n : ℕ, ‖u n‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (u₀ : PeriodicH L 1),
      StrictMono φ ∧
      (∀ w : PeriodicH L 1,
        Filter.Tendsto (fun k ↦ ⟪u (φ k), w⟫_ℝ) Filter.atTop (nhds ⟪u₀, w⟫_ℝ)) ∧
      Filter.Tendsto (fun k ↦ (u (φ k)).toContinuousMap L le_rfl) Filter.atTop
        (nhds (u₀.toContinuousMap L le_rfl)) ∧
      Filter.Tendsto (fun k ↦ (u (φ k)).val) Filter.atTop (nhds u₀.val) ∧
      ‖u₀‖ ≤ Filter.liminf (fun k ↦ ‖u (φ k)‖) Filter.atTop := by
  obtain ⟨C₀, hC₀⟩ := hbdd
  set C := max C₀ 0
  have hC : ∀ n : ℕ, ‖u n‖ ≤ C := fun n ↦ (hC₀ n).trans (le_max_left _ _)
  obtain ⟨φ₁, u₀, hφ₁, hu₀_weak₁⟩ := exists_weak_tendsto_subseq L u hC (le_max_right _ _)
  have hcompT : IsCompact (closure ((toContinuousMap L (le_rfl : 1 ≤ 1)) ''
      Metric.closedBall 0 (C + 1))) :=
    (isCompactOperator_iff_isCompact_closure_image_closedBall _ (by positivity)).1
      (isCompactOperator_toContinuousMap L)
  have hmemT : ∀ k : ℕ, (u (φ₁ k)).toContinuousMap L le_rfl ∈
      closure ((toContinuousMap L (le_rfl : 1 ≤ 1)) '' Metric.closedBall 0 (C + 1)) := fun k ↦
    subset_closure ⟨u (φ₁ k), mem_closedBall_zero_iff.2 ((hC _).trans (lt_add_one C).le), rfl⟩
  obtain ⟨g₀, _, φ₂, hφ₂, hg₀⟩ := hcompT.tendsto_subseq hmemT
  have hu₀_weak : ∀ w : PeriodicH L 1,
      Tendsto (fun k ↦ ⟪u (φ₁ (φ₂ k)), w⟫_ℝ) atTop (𝓝 ⟪u₀, w⟫_ℝ) :=
    fun w ↦ (hu₀_weak₁ w).comp hφ₂.tendsto_atTop
  have hg₀_eq : g₀ = u₀.toContinuousMap L le_rfl :=
    weak_and_unif_limit_eq L (fun k ↦ u (φ₁ (φ₂ k))) u₀ g₀ hu₀_weak hg₀
  have hunif : Tendsto (fun k ↦ (u (φ₁ (φ₂ k))).toContinuousMap L le_rfl) atTop
      (𝓝 (u₀.toContinuousMap L le_rfl)) := hg₀_eq ▸ hg₀
  have hL2 : Tendsto (fun k ↦ (u (φ₁ (φ₂ k))).val) atTop (𝓝 u₀.val) := by
    simpa only [Function.comp_def, circleContinuousToL2_toContinuousMap L] using
      (circleContinuousToL2 L).continuous.continuousAt.tendsto.comp hunif
  exact ⟨fun k ↦ φ₁ (φ₂ k), u₀, hφ₁.comp hφ₂, hu₀_weak, hunif, hL2,
    weak_liminf_norm_le L (fun k ↦ u (φ₁ (φ₂ k))) u₀ (fun k ↦ hC _) hu₀_weak⟩

end WeakStrong

/-! ### 4. Modulus contraction `u ↦ |u|` in `PeriodicH L 1` -/

section ModulusContraction

variable (L : ℝ) [hL : Fact (0 < L)]

private def fourierApprox (u : PeriodicH L 1) (m : ℕ) (x : ℝ) : ℝ :=
  (∑ n ∈ Finset.Icc (-(m : ℤ)) m,
    (u.toCircleSobolev L 1).coeff n * fourier (T := L) n (x : AddCircle L)).re

private def fourierApproxDeriv (u : PeriodicH L 1) (m : ℕ) (x : ℝ) : ℝ :=
  (∑ n ∈ Finset.Icc (-(m : ℤ)) m,
    (2 * Real.pi * I * n / L) * (u.toCircleSobolev L 1).coeff n *
      fourier (T := L) n (x : AddCircle L)).re

private lemma periodic_fourierApprox (u : PeriodicH L 1) (m : ℕ) :
    Function.Periodic (fourierApprox L u m) L := fun x ↦ by simp [fourierApprox]

private lemma periodic_fourierApproxDeriv (u : PeriodicH L 1) (m : ℕ) :
    Function.Periodic (fourierApproxDeriv L u m) L := fun x ↦ by simp [fourierApproxDeriv]

private lemma hasDerivAt_fourierApprox (u : PeriodicH L 1) (m : ℕ) (x : ℝ) :
    HasDerivAt (fourierApprox L u m) (fourierApproxDeriv L u m x) x := by
  have hsum : HasDerivAt
      (fun y : ℝ ↦ ∑ n ∈ Finset.Icc (-(m : ℤ)) m,
        (u.toCircleSobolev L 1).coeff n * fourier (T := L) n (y : AddCircle L))
      (∑ n ∈ Finset.Icc (-(m : ℤ)) m,
        (2 * Real.pi * I * n / L) * (u.toCircleSobolev L 1).coeff n *
          fourier (T := L) n (x : AddCircle L)) x := by
    refine HasDerivAt.fun_sum fun n _ ↦ ?_
    have hf : HasDerivAt (fun y : ℝ ↦ fourier (T := L) n (y : AddCircle L))
        ((2 * Real.pi * I * n / L) * fourier (T := L) n (x : AddCircle L)) x := by
      simpa [smul_eq_mul] using hasDerivAt_fourier L n x
    simpa [mul_left_comm, mul_assoc] using hf.const_mul ((u.toCircleSobolev L 1).coeff n)
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hsum

private lemma continuous_fourierApprox (u : PeriodicH L 1) (m : ℕ) :
    Continuous (fourierApprox L u m) :=
  continuous_iff_continuousAt.2 fun x ↦ (hasDerivAt_fourierApprox L u m x).continuousAt

private lemma continuous_fourierApproxDeriv (u : PeriodicH L 1) (m : ℕ) :
    Continuous (fourierApproxDeriv L u m) := by unfold fourierApproxDeriv; fun_prop

private lemma ofReal_fourierApprox (u : PeriodicH L 1) (m : ℕ) (x : ℝ) :
    ((fourierApprox L u m x : ℝ) : ℂ) =
      ∑ n ∈ Finset.Icc (-(m : ℤ)) m,
        (u.toCircleSobolev L 1).coeff n * fourier (T := L) n (x : AddCircle L) := by
  have hconj : starRingEnd ℂ (∑ n ∈ Finset.Icc (-(m : ℤ)) m,
      (u.toCircleSobolev L 1).coeff n * fourier (T := L) n (x : AddCircle L)) =
      ∑ n ∈ Finset.Icc (-(m : ℤ)) m,
        (u.toCircleSobolev L 1).coeff n * fourier (T := L) n (x : AddCircle L) := by
    rw [map_sum]
    refine Finset.sum_bij (fun n _ ↦ -n) (fun n hn ↦ ?_) (fun _ _ _ _ h ↦ by omega)
      (fun n hn ↦ ⟨-n, ?_, neg_neg n⟩) (fun n _ ↦ ?_)
    · rw [Finset.mem_Icc] at hn ⊢; omega
    · rw [Finset.mem_Icc] at hn ⊢; omega
    · simp only [map_mul, coeff_toCircleSobolev, coeff_realL2ToCircleSobolev0_neg, fourier_neg]
  exact Complex.ext rfl (Complex.conj_eq_iff_im.1 hconj).symm

private lemma exists_lift_of_hasDerivAt {f f' : ℝ → ℝ} (hf : Continuous f)
    (hperf : Function.Periodic f L) (hf' : Continuous f') (hperf' : Function.Periodic f' L)
    (hderiv : ∀ x : ℝ, HasDerivAt f (f' x) x) :
    ∃ w : PeriodicH L 1,
      (∀ x : ℝ, w.toContinuousMap L le_rfl (x : AddCircle L) = f x) ∧
      w.val = liftRealL2 L hf hperf ∧
      w.deriv 1 = liftRealL2 L hf' hperf' := by
  obtain ⟨a, haF, had⟩ := TauCeti.CircleSobolev.exists_toContinuousMap_eq_and_derivative_eq L
    (liftComplexOfReal L hf hperf) (liftComplexOfReal L hf' hperf')
    (hasDerivAt_liftComplexOfReal L hf hperf hf' hperf' hderiv)
  let v₀ := liftRealL2 L hf hperf
  let v₁ := liftRealL2 L hf' hperf'
  have hv₀_coeff (n : ℤ) : (realL2ToCircleSobolev0 L v₀).coeff n = a.coeff n := by
    rw [coeff_realL2ToCircleSobolev0, ← TauCeti.CircleSobolev.fourierCoeff_toContinuousMap L
      (by norm_num) a n, haF, fourierCoeff_liftRealL2]
  have hv₁_coeff (n : ℤ) :
      (realL2ToCircleSobolev0 L v₁).coeff n = (2 * Real.pi * I * n / L) * a.coeff n := by
    rw [coeff_realL2ToCircleSobolev0, ← smul_eq_mul,
      ← TauCeti.CircleSobolev.coeff_derivative L (show (0 : ℝ) + 1 ≤ 1 by norm_num) a n, had,
      TauCeti.CircleSobolev.coeff_ofContinuousMap, fourierCoeff_liftRealL2]
  have hmem : MemPeriodicH L 1 v₀ := by
    rw [memPeriodicH_iff]
    convert (TauCeti.CircleSobolev.hasSum_norm_sq (realL2ToCircleSobolev0 L v₁)).summable using 1
    ext n; have hsq : |(n : ℝ)| ^ 2 = (n : ℝ) ^ 2 := sq_abs _
    simp only [mul_zero, TauCeti.CircleSobolev.weight_zero_left, one_mul, hv₁_coeff n, norm_mul,
      mul_pow, norm_two_pi_I_mul_intCast_div_sq L n, pow_one, hv₀_coeff n, div_pow, hsq]
  let w : PeriodicH L 1 := ⟨v₀, hmem⟩
  have hw_deriv : w.deriv 1 = v₁ := by
    rw [deriv_of_le le_rfl]; apply realL2ToCircleSobolev0_injective L; ext n
    rw [coeff_realL2ToCircleSobolev0_periodicIterDeriv, pow_one, hv₁_coeff n, hv₀_coeff n]
  exact ⟨w, fun x ↦ toContinuousMap_eq_of_liftRealL2_eq L le_rfl w hf hperf rfl x, rfl, hw_deriv⟩

private theorem exists_abs_witness (u : PeriodicH L 1) :
    ∃ u_abs : PeriodicH L 1,
      (∀ x : AddCircle L, u_abs.toContinuousMap L le_rfl x = |u.toContinuousMap L le_rfl x|) ∧
      ‖u_abs.val‖ = ‖u.val‖ ∧
      ‖u_abs.deriv 1‖ ≤ ‖u.deriv 1‖ ∧
      ‖u_abs‖ ≤ ‖u‖ := by
  choose U hU_cont hU_val hU_deriv using fun m : ℕ ↦
    exists_lift_of_hasDerivAt L (continuous_fourierApprox L u m) (periodic_fourierApprox L u m)
      (continuous_fourierApproxDeriv L u m) (periodic_fourierApproxDeriv L u m)
      (hasDerivAt_fourierApprox L u m)
  have hU_coeff (m : ℕ) (k : ℤ) :
      (realL2ToCircleSobolev0 L (U m).val).coeff k =
        if k ∈ Finset.Icc (-(m : ℤ)) m then (u.toCircleSobolev L 1).coeff k else 0 := by
    rw [hU_val m, coeff_realL2ToCircleSobolev0]
    have hae : fourierCoeff (fun x : AddCircle L ↦
        (liftRealL2 L (continuous_fourierApprox L u m) (periodic_fourierApprox L u m) x : ℂ)) k =
        fourierCoeff (fun x : AddCircle L ↦
          ∑ n ∈ Finset.Icc (-(m : ℤ)) m,
            (u.toCircleSobolev L 1).coeff n * fourier (T := L) n x) k := by
      refine congrFun (fourierCoeff_congr_ae (E := ℂ) ?_) k
      filter_upwards [coeFn_liftRealL2_haar L (continuous_fourierApprox L u m)
        (periodic_fourierApprox L u m)] with x hx
      obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
      rw [hx, liftContinuous_coe, ofReal_fourierApprox]
    rw [hae]
    have hint : ∀ n ∈ Finset.Icc (-(m : ℤ)) m,
        Integrable (fun x : AddCircle L ↦
          (u.toCircleSobolev L 1).coeff n * fourier (T := L) n x) AddCircle.haarAddCircle :=
      fun n _ ↦ ((continuous_const.mul
        (fourier (T := L) n).continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
    rw [← Finset.sum_fn, fourierCoeff_sum (Finset.Icc (-(m : ℤ)) m)
      (fun n x ↦ (u.toCircleSobolev L 1).coeff n * fourier (T := L) n x) hint]
    simp_rw [← smul_eq_mul, ← Pi.smul_def]
    simp only [Finset.sum_apply, fourierCoeff_const_smul, smul_eq_mul, fourierCoeff_fourier,
      Pi.single_apply]
    by_cases hk : k ∈ Finset.Icc (-(m : ℤ)) m
    · rw [ite_eq_left_iff.2 fun h ↦ absurd hk h, Finset.sum_eq_single k]
      · simp
      · intro n _ hnk; simp [Ne.symm hnk]
      · intro hk'; exact absurd hk hk'
    · rw [ite_eq_right_iff.2 fun h ↦ absurd h hk]
      exact Finset.sum_eq_zero fun n hn ↦ by simp [show k ≠ n from fun h ↦ hk (h ▸ hn)]
  have hU_tendsto : Tendsto U atTop (𝓝 u) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    let f : ℤ → ℝ := fun k ↦
      (1 + (2 * Real.pi * (k : ℝ) / L) ^ 2) * ‖(u.toCircleSobolev L 1).coeff k‖ ^ 2
    have hf_sum : Summable f := by
      have h0 : Summable fun k : ℤ ↦ ‖(realL2ToCircleSobolev0 L u.val).coeff k‖ ^ 2 := by
        simpa using (TauCeti.CircleSobolev.hasSum_norm_sq (realL2ToCircleSobolev0 L u.val)).summable
      have h1 : Summable fun k : ℤ ↦
          ((2 * Real.pi * (k : ℝ) / L) ^ 2) ^ 1 * ‖(realL2ToCircleSobolev0 L u.val).coeff k‖ ^ 2 :=
        (memPeriodicH_iff L 1 u.val).1 u.mem
      convert h0.add h1 using 1; ext k; simp only [f, coeff_toCircleSobolev]; ring
    have hL0 : 0 < L := hL.out
    obtain ⟨s₀, hs₀⟩ := Metric.tendsto_atTop.1 hf_sum.hasSum (ε ^ 2 / L) (by positivity)
    refine ⟨s₀.sup Int.natAbs, fun m hm ↦ ?_⟩
    have hsub : s₀ ⊆ Finset.Icc (-(m : ℤ)) m := fun k hk ↦ Finset.mem_Icc.2 (by
      have := (Finset.le_sup hk).trans hm; omega)
    have htail : ∑' k : ℤ, (if k ∈ Finset.Icc (-(m : ℤ)) m then (0 : ℝ) else f k) < ε ^ 2 / L := by
      let s := Finset.Icc (-(m : ℤ)) m
      have hsum_in : (∑' k : ℤ, if k ∈ s then f k else 0) = ∑ k ∈ s, f k := by
        rw [tsum_eq_sum (s := s) (fun k hk ↦ ite_eq_right_iff.2 fun h ↦ absurd h hk)]
        exact Finset.sum_congr rfl fun k hk ↦ ite_eq_left_iff.2 fun h ↦ absurd hk h
      have htot : (∑ k ∈ s, f k) + (∑' k : ℤ, if k ∈ s then (0 : ℝ) else f k) = ∑' k : ℤ, f k := by
        rw [← hsum_in, ← Summable.tsum_add
          (hf_sum.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
            (fun k ↦ by split_ifs <;> [exact le_rfl; positivity]))
          (hf_sum.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
            (fun k ↦ by split_ifs <;> [positivity; exact le_rfl]))]
        exact tsum_congr fun k ↦ by by_cases hk : k ∈ s <;> simp [hk]
      have hdist := hs₀ s hsub; rw [Real.dist_eq, abs_sub_lt_iff] at hdist; linarith
    rw [dist_eq_norm]
    refine (pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le two_ne_zero).1 ?_
    rw [norm_sq_eq, Finset.Icc_self, Finset.sum_singleton, deriv_of_le le_rfl (U m - u),
      norm_sq_eq_mul_norm_sq_realL2ToCircleSobolev0 L,
      norm_sq_periodicIterDeriv L 1 (U m - u).mem le_rfl,
      TauCeti.CircleSobolev.norm_sq_eq_tsum]
    have hs1 := (TauCeti.CircleSobolev.hasSum_norm_sq
      (realL2ToCircleSobolev0 L (U m - u).val)).summable
    have hs2 : Summable fun k : ℤ ↦
        ((2 * Real.pi * (k : ℝ) / L) ^ 2) ^ 1 *
          ‖(realL2ToCircleSobolev0 L (U m - u).val).coeff k‖ ^ 2 :=
      (memPeriodicH_iff L 1 (U m - u).val).1 (U m - u).mem
    rw [← mul_add, ← Summable.tsum_add hs1 hs2]
    have htsum_eq : (∑' k : ℤ, (TauCeti.CircleSobolev.weight (2 * (0 : ℝ)) k *
        ‖(realL2ToCircleSobolev0 L (U m - u).val).coeff k‖ ^ 2 +
        ((2 * Real.pi * (k : ℝ) / L) ^ 2) ^ 1 *
        ‖(realL2ToCircleSobolev0 L (U m - u).val).coeff k‖ ^ 2)) =
        ∑' k : ℤ, (if k ∈ Finset.Icc (-(m : ℤ)) m then (0 : ℝ) else f k) := by
      refine tsum_congr fun k ↦ ?_
      simp only [mul_zero, TauCeti.CircleSobolev.weight_zero_left, one_mul, val_sub, map_sub,
        TauCeti.CircleSobolev.coeff_sub, Pi.sub_apply, hU_coeff m k, coeff_toCircleSobolev,
        pow_one, f]
      by_cases hk : k ∈ Finset.Icc (-(m : ℤ)) m
      · simp [hk]
      · simp [hk]; ring
    rw [htsum_eq]
    calc L * ∑' k : ℤ, (if k ∈ Finset.Icc (-(m : ℤ)) m then (0 : ℝ) else f k)
        < L * (ε ^ 2 / L) := mul_lt_mul_of_pos_left htail hL0
      _ = ε ^ 2 := mul_div_cancel₀ (ε ^ 2) hL0.ne'
  let δ : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 1)
  have hδ_pos : ∀ m : ℕ, 0 < δ m := fun m ↦ by positivity
  let wFn : ℕ → ℝ → ℝ := fun m x ↦ Real.sqrt ((fourierApprox L u m x) ^ 2 + (δ m) ^ 2) - δ m
  let wFn' : ℕ → ℝ → ℝ := fun m x ↦
    (fourierApprox L u m x / Real.sqrt ((fourierApprox L u m x) ^ 2 + (δ m) ^ 2)) *
      fourierApproxDeriv L u m x
  have hw_deriv : ∀ m : ℕ, ∀ x : ℝ, HasDerivAt (wFn m) (wFn' m x) x := fun m x ↦ by
    have hinner : HasDerivAt (fun z : ℝ ↦ (fourierApprox L u m z) ^ 2 + (δ m) ^ 2)
        (2 * fourierApprox L u m x * fourierApproxDeriv L u m x) x := by
      simpa [pow_two] using ((hasDerivAt_fourierApprox L u m x).pow 2).add_const ((δ m) ^ 2)
    have hpos : 0 < (fourierApprox L u m x) ^ 2 + (δ m) ^ 2 :=
      add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos (hδ_pos m) 2)
    have hsq_deriv : HasDerivAt (fun t : ℝ ↦ t ^ 2)
        (2 * Real.sqrt ((fourierApprox L u m x) ^ 2 + (δ m) ^ 2))
        (Real.sqrt ((fourierApprox L u m x) ^ 2 + (δ m) ^ 2)) := by
      simpa using hasDerivAt_pow 2 (Real.sqrt ((fourierApprox L u m x) ^ 2 + (δ m) ^ 2))
    have hsqrt : HasDerivAt (fun y : ℝ ↦ Real.sqrt ((fourierApprox L u m y) ^ 2 + (δ m) ^ 2))
        ((2 * Real.sqrt ((fourierApprox L u m x) ^ 2 + (δ m) ^ 2))⁻¹ *
          (2 * fourierApprox L u m x * fourierApproxDeriv L u m x)) x :=
      (hsq_deriv.of_local_left_inverse Real.continuous_sqrt.continuousAt (by positivity)
        (Filter.Eventually.mono (Ioi_mem_nhds hpos) fun _ hz ↦ Real.sq_sqrt hz.le)).comp x hinner
    refine (hsqrt.sub_const (δ m)).congr_deriv ?_
    simp only [wFn']; field_simp
  have hw_cont : ∀ m : ℕ, Continuous (wFn m) := fun m ↦
    continuous_iff_continuousAt.2 fun x ↦ (hw_deriv m x).continuousAt
  have hw'_cont : ∀ m : ℕ, Continuous (wFn' m) := fun m ↦
    ((continuous_fourierApprox L u m).div
      (Continuous.sqrt (((continuous_fourierApprox L u m).pow 2).add continuous_const))
      fun _ ↦ Real.sqrt_ne_zero'.2 (add_pos_of_nonneg_of_pos (sq_nonneg _)
        (pow_pos (hδ_pos m) 2))).mul (continuous_fourierApproxDeriv L u m)
  have hw_per : ∀ m : ℕ, Function.Periodic (wFn m) L := fun m x ↦ by
    simp [wFn, periodic_fourierApprox L u m x]
  have hw'_per : ∀ m : ℕ, Function.Periodic (wFn' m) L := fun m x ↦ by
    simp [wFn', periodic_fourierApprox L u m x, periodic_fourierApproxDeriv L u m x]
  choose W hW_cont hW_val hW_deriv using fun m : ℕ ↦
    exists_lift_of_hasDerivAt L (hw_cont m) (hw_per m) (hw'_cont m) (hw'_per m) (hw_deriv m)
  have hsqrt_le (a b : ℝ) (hb : 0 ≤ b) : Real.sqrt (a ^ 2 + b ^ 2) ≤ |a| + b := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [add_sq, sq_abs]; nlinarith [abs_nonneg a]
  have hW_val_le : ∀ m : ℕ, ‖(W m).val‖ ≤ ‖(U m).val‖ := fun m ↦ by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [hW_val m, hU_val m, norm_sq_liftRealL2, norm_sq_liftRealL2]
    refine intervalIntegral.integral_mono_on hL.out.le
      (((hw_cont m).pow 2).intervalIntegrable 0 L)
      (((continuous_fourierApprox L u m).pow 2).intervalIntegrable 0 L) fun x _ ↦ ?_
    have hnonneg : 0 ≤ wFn m x := by
      simp only [wFn, sub_nonneg]; nth_rw 1 [← Real.sqrt_sq (hδ_pos m).le]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
    have hle_abs : wFn m x ≤ |fourierApprox L u m x| := by
      have h1 := hsqrt_le (fourierApprox L u m x) (δ m) (hδ_pos m).le; dsimp only [wFn]; linarith
    calc (wFn m x) ^ 2 ≤ |fourierApprox L u m x| ^ 2 := pow_le_pow_left₀ hnonneg hle_abs 2
      _ = (fourierApprox L u m x) ^ 2 := sq_abs _
  have hW_deriv_le : ∀ m : ℕ, ‖(W m).deriv 1‖ ≤ ‖(U m).deriv 1‖ := fun m ↦ by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [hW_deriv m, hU_deriv m, norm_sq_liftRealL2, norm_sq_liftRealL2]
    refine intervalIntegral.integral_mono_on hL.out.le
      (((hw'_cont m).pow 2).intervalIntegrable 0 L)
      (((continuous_fourierApproxDeriv L u m).pow 2).intervalIntegrable 0 L) fun x _ ↦ ?_
    have hden_pos : 0 < Real.sqrt ((fourierApprox L u m x) ^ 2 + (δ m) ^ 2) :=
      Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos (hδ_pos m) 2))
    have hratio :
        |fourierApprox L u m x / Real.sqrt ((fourierApprox L u m x) ^ 2 + (δ m) ^ 2)| ≤ 1 := by
      rw [abs_div, abs_of_pos hden_pos, div_le_one hden_pos, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    calc (wFn' m x) ^ 2 = |wFn' m x| ^ 2 := (sq_abs _).symm
      _ ≤ (1 * |fourierApproxDeriv L u m x|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _)
            (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hratio (abs_nonneg _)) 2
      _ = (fourierApproxDeriv L u m x) ^ 2 := by rw [one_mul, sq_abs]
  have hW_norm_le : ∀ m : ℕ, ‖W m‖ ≤ ‖U m‖ := fun m ↦ by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [norm_sq_eq, Finset.Icc_self, Finset.sum_singleton,
      norm_sq_eq, Finset.Icc_self, Finset.sum_singleton]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hW_val_le m) 2)
      (pow_le_pow_left₀ (norm_nonneg _) (hW_deriv_le m) 2)
  have hW_bdd : ∃ C : ℝ, ∀ m : ℕ, ‖W m‖ ≤ C := by
    obtain ⟨C, hC⟩ := (hU_tendsto.norm.cauchySeq.isBounded_range).exists_norm_le
    refine ⟨C, fun m ↦ (hW_norm_le m).trans ?_⟩
    simpa [Real.norm_of_nonneg (norm_nonneg _)] using hC (‖U m‖) ⟨m, rfl⟩
  obtain ⟨φ, u_abs, hφ, _, hW_unif, _, hW_liminf⟩ :=
    exists_subseq_weak_and_uniform_tendsto L W hW_bdd
  have hu_abs_pt : ∀ x : AddCircle L,
      u_abs.toContinuousMap L le_rfl x = |u.toContinuousMap L le_rfl x| := by
    intro x; obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    let evY : C(AddCircle L, ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ (y : AddCircle L)
    have h1 : Tendsto (fun k ↦ wFn (φ k) y) atTop
        (𝓝 (u_abs.toContinuousMap L le_rfl (y : AddCircle L))) := by
      simpa only [Function.comp_def, evY, ContinuousMap.evalCLM_apply, hW_cont] using
        evY.continuous.continuousAt.tendsto.comp hW_unif
    have h2 : Tendsto (fun k ↦ wFn (φ k) y) atTop
        (𝓝 |u.toContinuousMap L le_rfl (y : AddCircle L)|) := by
      have hU_y : Tendsto (fun k ↦ fourierApprox L u (φ k) y) atTop
          (𝓝 (u.toContinuousMap L le_rfl (y : AddCircle L))) := by
        simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, evY,
          ContinuousMap.evalCLM_apply, hU_cont] using
          (evY.comp (toContinuousMap L le_rfl)).continuous.continuousAt.tendsto.comp
            (hU_tendsto.comp hφ.tendsto_atTop)
      have hδ_y : Tendsto (fun k ↦ δ (φ k)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
      have hcont : Continuous fun p : ℝ × ℝ ↦ Real.sqrt (p.1 ^ 2 + p.2 ^ 2) - p.2 := by fun_prop
      have hlim := hcont.continuousAt.tendsto.comp (hU_y.prodMk_nhds hδ_y)
      have hval : Real.sqrt ((u.toContinuousMap L le_rfl (y : AddCircle L)) ^ 2 + (0 : ℝ) ^ 2) - 0 =
          |u.toContinuousMap L le_rfl (y : AddCircle L)| := by simp [Real.sqrt_sq_eq_abs]
      rwa [hval] at hlim
    exact tendsto_nhds_unique h1 h2
  have hu_abs_val : ‖u_abs.val‖ = ‖u.val‖ := by
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [← liftRealL2_toContinuousMap L le_rfl u_abs, ← liftRealL2_toContinuousMap L le_rfl u,
      norm_sq_liftRealL2, norm_sq_liftRealL2]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [Function.comp_apply, hu_abs_pt, sq_abs]
  have hu_abs_norm : ‖u_abs‖ ≤ ‖u‖ := by
    have hU_lim : Tendsto (fun k ↦ ‖U (φ k)‖) atTop (𝓝 ‖u‖) :=
      (hU_tendsto.norm).comp hφ.tendsto_atTop
    have hW_bdd' : Filter.IsBoundedUnder (· ≥ ·) atTop (fun k ↦ ‖W (φ k)‖) :=
      ⟨0, Filter.eventually_map.2 (Eventually.of_forall fun _ ↦ norm_nonneg _)⟩
    calc ‖u_abs‖ ≤ Filter.liminf (fun k ↦ ‖W (φ k)‖) atTop := hW_liminf
      _ ≤ Filter.liminf (fun k ↦ ‖U (φ k)‖) atTop :=
          Filter.liminf_le_liminf (Eventually.of_forall fun k ↦ hW_norm_le (φ k))
            (hu := hU_lim.isBoundedUnder_le.isCoboundedUnder_ge) (hv := hW_bdd')
      _ = ‖u‖ := hU_lim.liminf_eq
  have hu_abs_deriv : ‖u_abs.deriv 1‖ ≤ ‖u.deriv 1‖ := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    have h1 := norm_sq_eq u_abs; have h2 := norm_sq_eq u
    rw [Finset.Icc_self, Finset.sum_singleton] at h1 h2
    have h3 : ‖u_abs‖ ^ 2 ≤ ‖u‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu_abs_norm 2
    rw [hu_abs_val] at h1; linarith
  exact ⟨u_abs, hu_abs_pt, hu_abs_val, hu_abs_deriv, hu_abs_norm⟩

/-- Pointwise modulus contraction `u ↦ |u|` on `PeriodicH L 1`. -/
def abs (u : PeriodicH L 1) : PeriodicH L 1 := (exists_abs_witness L u).choose

/-- The continuous representative of `u.abs L` is `|u|` pointwise. -/
@[simp, grind =]
theorem toContinuousMap_abs (u : PeriodicH L 1) (x : AddCircle L) :
    (u.abs L).toContinuousMap L le_rfl x = |u.toContinuousMap L le_rfl x| :=
  (exists_abs_witness L u).choose_spec.1 x

/-- Taking the modulus preserves the `L²` norm: `‖(u.abs L).val‖ = ‖u.val‖`. -/
@[simp, grind =]
theorem norm_val_abs (u : PeriodicH L 1) : ‖(u.abs L).val‖ = ‖u.val‖ :=
  (exists_abs_witness L u).choose_spec.2.1

/-- Taking the modulus does not increase the `L²` norm of the weak derivative:
`‖(u.abs L).deriv 1‖ ≤ ‖u.deriv 1‖`. -/
theorem norm_deriv_abs_le (u : PeriodicH L 1) : ‖(u.abs L).deriv 1‖ ≤ ‖u.deriv 1‖ :=
  (exists_abs_witness L u).choose_spec.2.2.1

/-- Taking the modulus is a contraction on `PeriodicH L 1`: `‖u.abs L‖ ≤ ‖u‖`. -/
theorem norm_abs_le (u : PeriodicH L 1) : ‖u.abs L‖ ≤ ‖u‖ :=
  (exists_abs_witness L u).choose_spec.2.2.2

end ModulusContraction

/-! ### 5. Zero-boundary periodic gluing (`PeriodicH.periodicGlue`) -/
section PeriodicGlue
variable (L : ℝ) [hL : Fact (0 < L)]

private def glueFun (b : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ := if x ≤ b then g x else 0

private lemma glueFun_eq_indicator (b : ℝ) (g : ℝ → ℝ) :
    glueFun b g = (Set.Iic b).indicator g := by
  ext x; by_cases hxb : x ≤ b <;> simp [glueFun, hxb]

private lemma memLp_liftIoc_glueFun {a b : ℝ} (habL : b - a ≤ L)
    {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Set.Icc a b)) :
    MemLp (AddCircle.liftIoc L a (glueFun b g)) 2 (volume : Measure (AddCircle L)) := by
  have hbL : b ≤ a + L := by linarith
  have hmeas_on : AEStronglyMeasurable (glueFun b g) (volume.restrict (Set.Ioc a (a + L))) := by
    rw [glueFun_eq_indicator, aestronglyMeasurable_indicator_iff measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic]
    have hinter : Set.Iic b ∩ Set.Ioc a (a + L) = Set.Ioc a b := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hbL⟩⟩
    rw [hinter]
    exact (hg_cont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
  have hbound : ∀ x ∈ Set.Ioc a (a + L), ‖glueFun b g x‖ ≤ max M 0 := fun x hx ↦ by
    by_cases hxb : x ≤ b
    · simp only [glueFun, hxb, ↓reduceIte]; exact (hM x ⟨hx.1.le, hxb⟩).trans (le_max_left _ _)
    · simp [glueFun, hxb]
  have hgL2 : MemLp (glueFun b g) 2 (volume.restrict (Set.Ioc a (a + L))) :=
    MemLp.of_bound hmeas_on (max M 0) (ae_restrict_of_forall_mem measurableSet_Ioc hbound)
  simp only [AddCircle.liftIoc, Set.domRestrict_def, Function.comp_def]
  exact hgL2.comp_measurePreserving ((MeasureTheory.measurePreserving_subtypeVal
    measurableSet_Ioc).comp (AddCircle.measurePreserving_equivIoc L))

private lemma liftIoc_glueFun_coe_of_mem_Icc {a b x : ℝ} (habL : b - a ≤ L)
    {g : ℝ → ℝ} (hga : g a = 0) (hgb : g b = 0) (hx : x ∈ Set.Icc a b) :
    AddCircle.liftIoc L a (glueFun b g) (x : AddCircle L) = g x := by
  have hbL : b ≤ a + L := by linarith
  rcases eq_or_lt_of_le hx.1 with rfl | hxa
  · have haL : ((a : ℝ) : AddCircle L) = ((a + L : ℝ) : AddCircle L) := by simp
    rw [haL, AddCircle.liftIoc_coe_apply ⟨lt_add_of_pos_right a hL.out, le_rfl⟩]
    by_cases hbaL : a + L ≤ b
    · have hbeq : b = a + L := le_antisymm hbL hbaL; simp [glueFun, ← hbeq, hgb, hga]
    · simp [glueFun, hbaL, hga]
  · rw [AddCircle.liftIoc_coe_apply ⟨hxa, hx.2.trans hbL⟩]; simp [glueFun, hx.2]

private lemma continuousOn_liftIoc_glueFun {a b : ℝ} (hab : a < b) (habL : b - a ≤ L)
    {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Set.Icc a b)) (hga : g a = 0) (hgb : g b = 0) :
    ContinuousOn (fun x : ℝ ↦ AddCircle.liftIoc L a (glueFun b g) (x : AddCircle L))
      (Set.Icc a (a + L)) := by
  have hbL : b ≤ a + L := by linarith
  have h_left : ContinuousOn (fun x : ℝ ↦ AddCircle.liftIoc L a (glueFun b g) (x : AddCircle L))
      (Set.Icc a b) := hg_cont.congr fun _ hx ↦ liftIoc_glueFun_coe_of_mem_Icc L habL hga hgb hx
  have h_right : ContinuousOn (fun x : ℝ ↦ AddCircle.liftIoc L a (glueFun b g) (x : AddCircle L))
      (Set.Icc b (a + L)) := by
    refine (continuousOn_const (c := (0 : ℝ))).congr fun x hx ↦ ?_
    rcases eq_or_lt_of_le hx.1 with rfl | hxb
    · rw [AddCircle.liftIoc_coe_apply ⟨hab, hbL⟩]; simp [glueFun, hgb]
    · rw [AddCircle.liftIoc_coe_apply ⟨hab.trans hxb, hx.2⟩]; simp [glueFun, not_le.2 hxb]
  rw [← Set.Icc_union_Icc_eq_Icc hab.le hbL]
  exact h_left.union_of_isClosed h_right isClosed_Icc isClosed_Icc

private lemma continuous_liftIoc_glueFun {a b : ℝ} (hab : a < b) (habL : b - a ≤ L)
    {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Set.Icc a b)) (hga : g a = 0) (hgb : g b = 0) :
    Continuous (fun x : ℝ ↦ AddCircle.liftIoc L a (glueFun b g) (x : AddCircle L)) := by
  let G : ℝ → ℝ := fun x ↦ AddCircle.liftIoc L a (glueFun b g) (x : AddCircle L)
  have hG_per : Function.Periodic G L := fun x ↦ by simp [G]
  have hG_Icc : ContinuousOn G (Set.Icc a (a + L)) :=
    continuousOn_liftIoc_glueFun L hab habL hg_cont hga hgb
  have hG_shift (k : ℤ) : ContinuousOn G (Set.Icc (a + k * L) (a + (k + 1) * L)) := by
    have hcomp : ContinuousOn (G ∘ fun y : ℝ ↦ y - k * L)
        (Set.Icc (a + k * L) (a + (k + 1) * L)) :=
      hG_Icc.comp (continuous_id.sub continuous_const).continuousOn fun y hy ↦ by
        rw [Set.mem_Icc] at hy ⊢; constructor <;> linarith
    refine hcomp.congr fun y _ ↦ ?_
    have hper_k := hG_per.zsmul k (y - k * L)
    rw [zsmul_eq_mul, sub_add_cancel] at hper_k; exact hper_k
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  let k : ℤ := ⌊(x - a) / L⌋
  have hL0 : 0 < L := hL.out
  have hx1 : a + k * L ≤ x := by
    have := (le_div_iff₀ hL0).1 (Int.floor_le ((x - a) / L)); linarith
  have hx2 : x < a + (k + 1) * L := by
    have := (div_lt_iff₀ hL0).1 (Int.lt_floor_add_one ((x - a) / L)); linarith
  rcases eq_or_lt_of_le hx1 with hxeq | hx1'
  · have hx2' : a + k * L < a + (k + 1) * L := hxeq ▸ hx2
    rw [← hxeq]
    have hleft : ContinuousWithinAt G (Set.Icc (a + (k - 1) * L) (a + k * L)) (a + k * L) := by
      have hs := hG_shift (k - 1) (a + k * L)
        ⟨by push_cast; nlinarith [hL.out], by push_cast; nlinarith [hL.out]⟩
      convert hs using 2 <;> · push_cast; ring
    have hunion := hleft.union (hG_shift k (a + k * L) ⟨le_rfl, hx2'.le⟩)
    rw [Set.Icc_union_Icc_eq_Icc (by nlinarith [hL.out]) hx2'.le] at hunion
    exact hunion.continuousAt (Icc_mem_nhds (by nlinarith [hL.out]) hx2')
  · exact (hG_shift k).continuousAt (Icc_mem_nhds hx1' hx2)

omit hL in
private lemma intervalIntegral_glueFun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a < b) (habL : b - a ≤ L) {φ : ℝ → E}
    (hφ : ContinuousOn φ (Set.Icc a b)) :
    (∫ x in a..(a + L), if x ≤ b then φ x else 0) = ∫ x in a..b, φ x := by
  have hbL : b ≤ a + L := by linarith
  have hint1 : IntervalIntegrable (fun x : ℝ ↦ if x ≤ b then φ x else 0) volume a b :=
    (hφ.intervalIntegrable_of_Icc hab.le).congr fun x hx ↦ by
      rw [Set.uIoc_of_le hab.le] at hx; simp [hx.2]
  have hint2 : IntervalIntegrable (fun x : ℝ ↦ if x ≤ b then φ x else 0) volume b (a + L) :=
    (intervalIntegrable_const (c := (0 : E))).congr fun x hx ↦ by
      rw [Set.uIoc_of_le hbL] at hx; simp [not_le.2 hx.1]
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hi1 : (∫ x in a..b, if x ≤ b then φ x else 0) = ∫ x in a..b, φ x :=
    intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx ↦ by
      rw [Set.uIoc_of_le hab.le] at hx; simp [hx.2])
  have hi2 : (∫ x in b..(a + L), if x ≤ b then φ x else 0) = 0 := by
    rw [← intervalIntegral.integral_zero (a := b) (b := a + L) (μ := volume) (E := E)]
    exact intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx ↦ by
      rw [Set.uIoc_of_le hbL] at hx; simp [not_le.2 hx.1])
  rw [hi1, hi2, add_zero]

private lemma norm_sq_toLp_liftIoc_glueFun {a b : ℝ} (hab : a < b) (habL : b - a ≤ L)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Icc a b)) :
    ‖(memLp_liftIoc_glueFun L habL hf_cont).toLp‖ ^ 2 = ∫ x in a..b, (f x) ^ 2 := by
  have hmem := memLp_liftIoc_glueFun L habL hf_cont
  let lpF : Lp ℝ 2 (volume : Measure (AddCircle L)) := hmem.toLp
  change ‖lpF‖ ^ 2 = _
  have hinner := L2.inner_def (𝕜 := ℝ) lpF lpF
  rw [real_inner_self_eq_norm_sq] at hinner; rw [hinner]
  have hae : (fun x : AddCircle L ↦ ⟪lpF x, lpF x⟫_ℝ) =ᵐ[volume]
      fun x : AddCircle L ↦ (AddCircle.liftIoc L a (glueFun b f) x) ^ 2 := by
    filter_upwards [hmem.coeFn_toLp] with x hx; change lpF x * lpF x = _; rw [hx, sq]
  rw [integral_congr_ae hae, ← AddCircle.intervalIntegral_preimage L a]
  have hcongr : ∫ x in a..(a + L), (AddCircle.liftIoc L a (glueFun b f) (x : AddCircle L)) ^ 2 =
      ∫ x in a..(a + L), if x ≤ b then (f x) ^ 2 else 0 := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx ↦ ?_)
    rw [Set.uIoc_of_le (le_add_of_nonneg_right hL.out.le)] at hx
    rw [AddCircle.liftIoc_coe_apply hx]; by_cases hxb : x ≤ b <;> simp [glueFun, hxb]
  rw [hcongr]; exact intervalIntegral_glueFun L hab habL (hf_cont.pow 2)

private lemma coeff_liftIoc_glueFun {a b : ℝ} (hab : a < b) (habL : b - a ≤ L)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Icc a b)) (n : ℤ) :
    (realL2ToCircleSobolev0 L
      (MemLp.toLp (AddCircle.liftIoc L a (glueFun b f))
        (memLp_liftIoc_glueFun L habL hf_cont))).coeff n =
      (1 / L : ℂ) * ∫ x in a..b, fourier (-n) (x : AddCircle L) * (f x : ℂ) := by
  have hmem := memLp_liftIoc_glueFun L habL hf_cont
  let lpVal : Lp ℝ 2 (volume : Measure (AddCircle L)) :=
    MemLp.toLp (AddCircle.liftIoc L a (glueFun b f)) hmem
  change (realL2ToCircleSobolev0 L lpVal).coeff n = _
  rw [coeff_realL2ToCircleSobolev0]
  have hae : fourierCoeff (fun x : AddCircle L ↦ (lpVal x : ℂ)) n =
      fourierCoeff (fun x : AddCircle L ↦ ((AddCircle.liftIoc L a (glueFun b f) x : ℝ) : ℂ)) n := by
    refine congrFun (fourierCoeff_congr_ae (E := ℂ) ?_) n
    have h0 : (lpVal : AddCircle L → ℝ) =ᵐ[ENNReal.ofReal L • AddCircle.haarAddCircle]
        AddCircle.liftIoc L a (glueFun b f) := by
      rw [← AddCircle.volume_eq_smul_haarAddCircle (T := L)]; exact hmem.coeFn_toLp
    have h0' := (Measure.ae_ennreal_smul_measure_iff
      (p := fun x ↦ lpVal x = AddCircle.liftIoc L a (glueFun b f) x)
      (ENNReal.ofReal_pos.2 hL.out).ne').1 h0
    exact h0'.mono fun x hx ↦ congrArg Complex.ofReal hx
  rw [hae, TauCeti.fourierCoeff_eq_fourierCoeffOn a, fourierCoeffOn_eq_integral,
    add_sub_cancel_left]
  simp only [Complex.real_smul, Complex.ofReal_inv, one_div, smul_eq_mul]
  congr 1
  have hcongr : ∫ x in a..(a + L), fourier (-n) (x : AddCircle L) *
      ((AddCircle.liftIoc L a (glueFun b f) (x : AddCircle L) : ℝ) : ℂ) =
      ∫ x in a..(a + L), if x ≤ b then fourier (-n) (x : AddCircle L) * (f x : ℂ) else 0 := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx ↦ ?_)
    rw [Set.uIoc_of_le (le_add_of_nonneg_right hL.out.le)] at hx
    rw [AddCircle.liftIoc_coe_apply hx]; by_cases hxb : x ≤ b <;> simp [glueFun, hxb]
  rw [hcongr]
  exact intervalIntegral_glueFun L hab habL
    (((fourier (-n)).continuous.comp (AddCircle.continuous_mk' L)).continuousOn.mul
      (Complex.continuous_ofReal.comp_continuousOn hf_cont))

private theorem exists_periodicGlue_witness {a b : ℝ} (hab : a < b) (habL : b - a ≤ L)
    {g g' : ℝ → ℝ} (hg_cont : ContinuousOn g (Set.Icc a b))
    (hg'_cont : ContinuousOn g' (Set.Icc a b))
    (hg_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt g (g' x) x) (hga : g a = 0) (hgb : g b = 0) :
    ∃ gu : PeriodicH L 1,
      (∀ x ∈ Set.Icc a b, gu.toContinuousMap L le_rfl (x : AddCircle L) = g x) ∧
      (∀ x ∈ Set.Ioo b (a + L), gu.toContinuousMap L le_rfl (x : AddCircle L) = 0) ∧
      ‖gu.val‖ ^ 2 = ∫ x in a..b, (g x) ^ 2 ∧
      ‖gu.deriv 1‖ ^ 2 = ∫ x in a..b, (g' x) ^ 2 := by
  have hmem0 := memLp_liftIoc_glueFun L habL hg_cont
  have hmem1 := memLp_liftIoc_glueFun L habL hg'_cont
  let u₀ : Lp ℝ 2 (volume : Measure (AddCircle L)) := hmem0.toLp
  let v₀ : Lp ℝ 2 (volume : Measure (AddCircle L)) := hmem1.toLp
  have hG_cont := continuous_liftIoc_glueFun L hab habL hg_cont hga hgb
  have hG_per : Function.Periodic
      (fun x : ℝ ↦ AddCircle.liftIoc L a (glueFun b g) (x : AddCircle L)) L := fun x ↦ by simp
  have hu₀_lift : u₀ = liftRealL2 L hG_cont hG_per := by
    apply Lp.ext
    filter_upwards [hmem0.coeFn_toLp, coeFn_liftRealL2 L hG_cont hG_per] with x hx₁ hx₂
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x; rw [hx₁, hx₂, liftContinuous_coe]
  have hibp (n : ℤ) :
      (realL2ToCircleSobolev0 L v₀).coeff n =
        (2 * Real.pi * I * n / L) * (realL2ToCircleSobolev0 L u₀).coeff n := by
    rw [coeff_liftIoc_glueFun L hab habL hg'_cont n, coeff_liftIoc_glueFun L hab habL hg_cont n]
    have hu_deriv : ∀ x ∈ Set.uIoo a b, HasDerivAt
        (fun y : ℝ ↦ fourier (-n) (y : AddCircle L))
        (-(2 * Real.pi * I * n / L) * fourier (-n) (x : AddCircle L)) x := by
      intro x _; have h := hasDerivAt_fourier L (-n) x
      simp only [Int.cast_neg] at h; convert h using 2; ring
    have hv_deriv : ∀ x ∈ Set.uIoo a b, HasDerivAt (fun y : ℝ ↦ (g y : ℂ)) (g' x : ℂ) x :=
      fun x hx ↦ (hg_deriv x (Set.uIoo_of_le hab.le ▸ hx)).ofReal_comp
    have hcont_u : ContinuousOn (fun y : ℝ ↦ fourier (-n) (y : AddCircle L)) (Set.uIcc a b) :=
      ((fourier (-n)).continuous.comp (AddCircle.continuous_mk' L)).continuousOn
    have hcont_v : ContinuousOn (fun y : ℝ ↦ (g y : ℂ)) (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab.le]; exact Complex.continuous_ofReal.comp_continuousOn hg_cont
    have hint_u' : IntervalIntegrable
        (fun x : ℝ ↦ -(2 * Real.pi * I * n / L) * fourier (-n) (x : AddCircle L)) volume a b :=
      (continuous_const.mul
        ((fourier (-n)).continuous.comp (AddCircle.continuous_mk' L))).intervalIntegrable a b
    have hint_v' : IntervalIntegrable (fun x : ℝ ↦ (g' x : ℂ)) volume a b :=
      (Complex.continuous_ofReal.comp_continuousOn hg'_cont).intervalIntegrable_of_Icc hab.le
    have hpart := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      hcont_u hcont_v hu_deriv hv_deriv hint_u' hint_v'
    simp only [hga, hgb, Complex.ofReal_zero, mul_zero, sub_self, zero_sub] at hpart
    rw [hpart]; simp only [neg_mul, intervalIntegral.integral_neg, neg_neg]
    have hconst :
        ∫ x in a..b, (2 * Real.pi * I * n / L) * fourier (-n) (x : AddCircle L) * (g x : ℂ) =
        (2 * Real.pi * I * n / L) * ∫ x in a..b, fourier (-n) (x : AddCircle L) * (g x : ℂ) := by
      simp_rw [mul_assoc]; exact intervalIntegral.integral_const_mul _ _
    rw [hconst]; have hL0 : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hL.out.ne'; field_simp
  have hmem_u₀ : MemPeriodicH L 1 u₀ := by
    rw [memPeriodicH_iff]
    convert (TauCeti.CircleSobolev.hasSum_norm_sq (realL2ToCircleSobolev0 L v₀)).summable using 1
    ext n; have hsq : |(n : ℝ)| ^ 2 = (n : ℝ) ^ 2 := sq_abs _
    simp only [mul_zero, TauCeti.CircleSobolev.weight_zero_left, one_mul, hibp n, norm_mul,
      mul_pow, norm_two_pi_I_mul_intCast_div_sq L n, pow_one, div_pow, hsq]
  let gu : PeriodicH L 1 := ⟨u₀, hmem_u₀⟩
  have hgu_deriv : gu.deriv 1 = v₀ := by
    rw [deriv_of_le le_rfl]; apply realL2ToCircleSobolev0_injective L; ext n
    rw [coeff_realL2ToCircleSobolev0_periodicIterDeriv, pow_one, hibp n]
  have hgu_Icc : ∀ x ∈ Set.Icc a b, gu.toContinuousMap L le_rfl (x : AddCircle L) = g x :=
    fun x hx ↦ by
      rw [toContinuousMap_eq_of_liftRealL2_eq L le_rfl gu hG_cont hG_per hu₀_lift.symm x]
      exact liftIoc_glueFun_coe_of_mem_Icc L habL hga hgb hx
  have hgu_Ioo : ∀ x ∈ Set.Ioo b (a + L), gu.toContinuousMap L le_rfl (x : AddCircle L) = 0 :=
    fun x hx ↦ by
      rw [toContinuousMap_eq_of_liftRealL2_eq L le_rfl gu hG_cont hG_per hu₀_lift.symm x,
        AddCircle.liftIoc_coe_apply ⟨hab.trans hx.1, hx.2.le⟩]
      simp [glueFun, not_le.2 hx.1]
  refine ⟨gu, hgu_Icc, hgu_Ioo, norm_sq_toLp_liftIoc_glueFun L hab habL hg_cont, ?_⟩
  rw [hgu_deriv]; exact norm_sq_toLp_liftIoc_glueFun L hab habL hg'_cont

/-- Zero-boundary periodic gluing of a `C¹` function `g` on `[a, b]` (`b - a ≤ L`) into
`PeriodicH L 1`. -/
def periodicGlue {a b : ℝ} (hab : a < b) (habL : b - a ≤ L) {g g' : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Icc a b)) (hg'_cont : ContinuousOn g' (Set.Icc a b))
    (hg_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt g (g' x) x) (hga : g a = 0) (hgb : g b = 0) :
    PeriodicH L 1 :=
  (exists_periodicGlue_witness L hab habL hg_cont hg'_cont hg_deriv hga hgb).choose

@[simp, grind =]
theorem toContinuousMap_periodicGlue_of_mem_Icc {a b : ℝ} (hab : a < b) (habL : b - a ≤ L)
    {g g' : ℝ → ℝ} (hg_cont : ContinuousOn g (Set.Icc a b))
    (hg'_cont : ContinuousOn g' (Set.Icc a b)) (hg_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt g (g' x) x)
    (hga : g a = 0) (hgb : g b = 0) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    (periodicGlue L hab habL hg_cont hg'_cont hg_deriv hga hgb).toContinuousMap L le_rfl
      (x : AddCircle L) = g x :=
  (exists_periodicGlue_witness L hab habL hg_cont hg'_cont hg_deriv hga hgb).choose_spec.1 x hx

@[simp, grind =]
theorem toContinuousMap_periodicGlue_of_mem_Ioo {a b : ℝ} (hab : a < b) (habL : b - a ≤ L)
    {g g' : ℝ → ℝ} (hg_cont : ContinuousOn g (Set.Icc a b))
    (hg'_cont : ContinuousOn g' (Set.Icc a b)) (hg_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt g (g' x) x)
    (hga : g a = 0) (hgb : g b = 0) {x : ℝ} (hx : x ∈ Set.Ioo b (a + L)) :
    (periodicGlue L hab habL hg_cont hg'_cont hg_deriv hga hgb).toContinuousMap L le_rfl
      (x : AddCircle L) = 0 :=
  (exists_periodicGlue_witness L hab habL hg_cont hg'_cont hg_deriv hga hgb).choose_spec.2.1 x hx

@[simp, grind =]
theorem norm_sq_val_periodicGlue {a b : ℝ} (hab : a < b) (habL : b - a ≤ L) {g g' : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Icc a b)) (hg'_cont : ContinuousOn g' (Set.Icc a b))
    (hg_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt g (g' x) x) (hga : g a = 0) (hgb : g b = 0) :
    ‖(periodicGlue L hab habL hg_cont hg'_cont hg_deriv hga hgb).val‖ ^ 2 =
      ∫ x in a..b, (g x) ^ 2 :=
  (exists_periodicGlue_witness L hab habL hg_cont hg'_cont hg_deriv hga hgb).choose_spec.2.2.1

@[simp, grind =]
theorem norm_sq_deriv_periodicGlue {a b : ℝ} (hab : a < b) (habL : b - a ≤ L) {g g' : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Icc a b)) (hg'_cont : ContinuousOn g' (Set.Icc a b))
    (hg_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt g (g' x) x) (hga : g a = 0) (hgb : g b = 0) :
    ‖(periodicGlue L hab habL hg_cont hg'_cont hg_deriv hga hgb).deriv 1‖ ^ 2 =
      ∫ x in a..b, (g' x) ^ 2 :=
  (exists_periodicGlue_witness L hab habL hg_cont hg'_cont hg_deriv hga hgb).choose_spec.2.2.2

end PeriodicGlue

/-! ### 6. Classical `C²` elliptic regularity -/

section Regularity

variable (L : ℝ) [hL : Fact (0 < L)]

omit hL in
private lemma periodic_deriv_of_periodic {f : ℝ → ℝ} (hper : Function.Periodic f L) :
    Function.Periodic (_root_.deriv f) L := fun x ↦ by
  simpa [deriv_comp_add_const] using congrFun (congrArg _root_.deriv (funext hper)) x

omit hL in
private lemma continuous_deriv_of_contDiffTwo {v : ℝ → ℝ} (hv : ContDiff ℝ 2 v) :
    Continuous (_root_.deriv v) := by
  simpa [iteratedDeriv_one] using hv.continuous_iteratedDeriv 1 (by norm_num)

omit hL in
private lemma continuous_iteratedDerivTwo_of_contDiffTwo {v : ℝ → ℝ} (hv : ContDiff ℝ 2 v) :
    Continuous (iteratedDeriv 2 v) := hv.continuous_iteratedDeriv 2 le_rfl

omit hL in
private lemma periodic_iteratedDerivTwo_of_contDiffTwo {v : ℝ → ℝ}
    (hper : Function.Periodic v L) : Function.Periodic (iteratedDeriv 2 v) L := by
  rw [show iteratedDeriv 2 v = _root_.deriv (_root_.deriv v) by
    rw [iteratedDeriv_succ, iteratedDeriv_one]]
  exact periodic_deriv_of_periodic L (periodic_deriv_of_periodic L hper)

omit hL in
private lemma hasDerivAt_of_contDiffTwo {v : ℝ → ℝ} (hv : ContDiff ℝ 2 v) (x : ℝ) :
    HasDerivAt v (_root_.deriv v x) x := (hv.differentiable (by norm_num) x).hasDerivAt

omit hL in
private lemma hasDerivAt_deriv_of_contDiffTwo {v : ℝ → ℝ} (hv : ContDiff ℝ 2 v) (x : ℝ) :
    HasDerivAt (_root_.deriv v) (iteratedDeriv 2 v x) x := by
  have hdiff : Differentiable ℝ (_root_.deriv v) := by
    simpa [iteratedDeriv_one] using hv.differentiable_iteratedDeriv 1 (by norm_num)
  rw [← show _root_.deriv (_root_.deriv v) x = iteratedDeriv 2 v x by
    rw [iteratedDeriv_succ, iteratedDeriv_one]]
  exact (hdiff x).hasDerivAt

private lemma coeff_liftRealL2_deriv {f f' : ℝ → ℝ} (hf : Continuous f)
    (hper : Function.Periodic f L) (hf' : Continuous f') (hper' : Function.Periodic f' L)
    (hderiv : ∀ x : ℝ, HasDerivAt f (f' x) x) (n : ℤ) :
    (realL2ToCircleSobolev0 L (liftRealL2 L hf' hper')).coeff n =
      (2 * Real.pi * I * n / L) * (realL2ToCircleSobolev0 L (liftRealL2 L hf hper)).coeff n := by
  rw [coeff_realL2ToCircleSobolev0, coeff_realL2ToCircleSobolev0,
    fourierCoeff_liftRealL2, fourierCoeff_liftRealL2]
  simpa [smul_eq_mul] using TauCeti.fourierCoeff_of_hasDerivAt
    (hasDerivAt_liftComplexOfReal L hf hper hf' hper' hderiv)
    (liftComplexOfReal L hf' hper').continuous n

private lemma hasDerivAt_toContinuousMap_of_deriv_one_eq (w : PeriodicH L 1)
    {g : ℝ → ℝ} (hg : Continuous g) (hper : Function.Periodic g L)
    (hderiv : w.deriv 1 = liftRealL2 L hg hper) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ w.toContinuousMap L le_rfl (y : AddCircle L)) (g x) x := by
  let gc := liftComplexOfReal L hg hper
  let aw : TauCeti.CircleSobolev (1 : ℝ) ℂ :=
    TauCeti.CircleSobolev.inclusion (Nat.cast_one (R := ℝ)).ge (w.toCircleSobolev L 1)
  have hsob : TauCeti.CircleSobolev.derivative L (show (0 : ℝ) + 1 ≤ 1 by norm_num) aw =
      TauCeti.CircleSobolev.ofContinuousMap L gc := by
    apply TauCeti.CircleSobolev.ext; ext n
    rw [TauCeti.CircleSobolev.coeff_derivative, TauCeti.CircleSobolev.coeff_ofContinuousMap,
      TauCeti.CircleSobolev.coeff_inclusion, coeff_toCircleSobolev, smul_eq_mul,
      ← pow_one (2 * Real.pi * I * n / L),
      ← coeff_realL2ToCircleSobolev0_periodicIterDeriv L 1 w.mem le_rfl n, ← deriv_of_le le_rfl,
      hderiv, coeff_realL2ToCircleSobolev0, fourierCoeff_liftRealL2]
  have hc := TauCeti.CircleSobolev.hasDerivAt_toContinuousMap_of_derivative_eq L aw gc hsob x
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hc
  have hfun : (Complex.reCLM ∘ fun y : ℝ ↦
      TauCeti.CircleSobolev.toContinuousMap L (by norm_num) aw y) =
      fun y : ℝ ↦ w.toContinuousMap L le_rfl (y : AddCircle L) := by
    ext y; simp only [Function.comp_apply, Complex.reCLM_apply, aw,
      TauCeti.CircleSobolev.toContinuousMap_inclusion, toContinuousMap_apply]
  rw [hfun] at hre
  have hgx : Complex.reCLM (gc (x : AddCircle L)) = g x := by
    change Complex.reCLM (liftComplexOfReal L hg hper (x : AddCircle L)) = g x
    rw [liftComplexOfReal_coe]; rfl
  rwa [hgx] at hre

/-- **Classical `C²` elliptic regularity** for Hill's equation on `AddCircle L`: any weak solution
`u ∈ H²_per([0, L])` to `-u'' + Q u = f` with continuous `L`-periodic `Q` and `f` has a `C²`
`L`-periodic representative solving the ODE classically everywhere on `ℝ`. -/
theorem contDiff_two_of_hill_eq {Q f : ℝ → ℝ} (hQ : Continuous Q) (hperQ : Function.Periodic Q L)
    (hf : Continuous f) (hperf : Function.Periodic f L) (u : PeriodicH L 2)
    (heq : -(u.deriv 2) + mulContL2 L (liftContinuous L hQ hperQ) u.val = liftRealL2 L hf hperf) :
    ContDiff ℝ 2 (fun x : ℝ ↦ u.toContinuousMap L (by decide) x) ∧
      Function.Periodic (fun x : ℝ ↦ u.toContinuousMap L (by decide) x) L ∧
      ∀ x : ℝ, -iteratedDeriv 2 (fun y : ℝ ↦ u.toContinuousMap L (by decide) y) x +
        Q x * u.toContinuousMap L (by decide) x = f x := by
  let u₀ : ℝ → ℝ := fun x : ℝ ↦ u.toContinuousMap L (by decide) x
  have hu₀_cont : Continuous u₀ :=
    (u.toContinuousMap L (by decide)).continuous.comp (AddCircle.continuous_mk' L)
  have hu₀_per : Function.Periodic u₀ L := periodic_toContinuousMap_coe L u (by decide)
  let g₂ : ℝ → ℝ := fun x ↦ Q x * u₀ x - f x
  have hg₂_cont : Continuous g₂ := (hQ.mul hu₀_cont).sub hf
  have hg₂_per : Function.Periodic g₂ L := fun x ↦ by simp only [g₂, hperQ x, hu₀_per x, hperf x]
  have hu₂_eq : u.deriv 2 = liftRealL2 L hg₂_cont hg₂_per := by
    have hsub :
        u.deriv 2 = mulContL2 L (liftContinuous L hQ hperQ) u.val - liftRealL2 L hf hperf := by
      have h1 := eq_sub_of_add_eq heq; rw [neg_eq_iff_eq_neg, neg_sub] at h1; exact h1
    rw [hsub]
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (mulContL2 L (liftContinuous L hQ hperQ) u.val)
        (liftRealL2 L hf hperf),
      coeFn_mulContL2 L (liftContinuous L hQ hperQ) u.val,
      coeFn_liftRealL2 L ((u.toContinuousMap L (by decide)).continuous.comp
        (AddCircle.continuous_mk' L)) (periodic_toContinuousMap_coe L u (by decide)),
      coeFn_liftRealL2 L hf hperf,
      coeFn_liftRealL2 L hg₂_cont hg₂_per] with x hxsub hmul huval hfx hx₃
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [liftRealL2_toContinuousMap L (by decide) u] at huval
    rw [hxsub, Pi.sub_apply, hmul, huval, hfx, hx₃, liftContinuous_coe, liftContinuous_coe,
      liftContinuous_coe]; simp [g₂, u₀]
  have hV_mem : MemPeriodicH L 1 (u.deriv 1) := by
    rw [deriv_of_le (by decide)]
    exact memPeriodicH_periodicIterDeriv L u.mem (by decide : 1 + 1 ≤ 2)
  let V : PeriodicH L 1 := ⟨u.deriv 1, hV_mem⟩
  have hV_deriv1 : V.deriv 1 = liftRealL2 L hg₂_cont hg₂_per := by
    rw [← hu₂_eq]; apply realL2ToCircleSobolev0_injective L; ext n
    rw [deriv_of_le le_rfl]
    change (realL2ToCircleSobolev0 L (periodicIterDeriv L 1 hV_mem le_rfl)).coeff n =
      (realL2ToCircleSobolev0 L (u.deriv 2)).coeff n
    rw [coeff_realL2ToCircleSobolev0_periodicIterDeriv, deriv_of_le (by decide),
      coeff_realL2ToCircleSobolev0_periodicIterDeriv]
    conv_rhs => rw [deriv_of_le (by decide), coeff_realL2ToCircleSobolev0_periodicIterDeriv]
    simp [pow_two]; ring
  let V_fn : ℝ → ℝ := fun x : ℝ ↦ V.toContinuousMap L le_rfl x
  have hV_deriv : ∀ x : ℝ, HasDerivAt V_fn (g₂ x) x :=
    hasDerivAt_toContinuousMap_of_deriv_one_eq L V hg₂_cont hg₂_per hV_deriv1
  let u₁ : PeriodicH L 1 := toLower L (by decide) u
  have hu₁_deriv1 : u₁.deriv 1 = liftRealL2 L
      ((V.toContinuousMap L le_rfl).continuous.comp (AddCircle.continuous_mk' L))
      (periodic_toContinuousMap_coe L V le_rfl) := by
    rw [liftRealL2_toContinuousMap]; apply realL2ToCircleSobolev0_injective L; ext n
    dsimp only [u₁, V]; rw [deriv_of_le le_rfl, deriv_of_le (by decide)]; simp
  have hu₀_deriv : ∀ x : ℝ, HasDerivAt u₀ (V_fn x) x := fun x ↦ by
    have h := hasDerivAt_toContinuousMap_of_deriv_one_eq L u₁
      ((V.toContinuousMap L le_rfl).continuous.comp (AddCircle.continuous_mk' L))
      (periodic_toContinuousMap_coe L V le_rfl) hu₁_deriv1 x
    have hfun : (fun y : ℝ ↦ u₁.toContinuousMap L le_rfl (y : AddCircle L)) = u₀ :=
      funext fun y ↦ by simp only [u₁, toContinuousMap_toLower, u₀]
    rwa [hfun] at h
  have hderiv_u₀ : _root_.deriv u₀ = V_fn := funext fun x ↦ (hu₀_deriv x).deriv
  have hderiv_V : _root_.deriv V_fn = g₂ := funext fun x ↦ (hV_deriv x).deriv
  have hu₀_cd2 : ContDiff ℝ 2 u₀ := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (hu₀_deriv x).differentiableAt, fun h ↦ absurd h (by decide), ?_⟩
    rw [hderiv_u₀, contDiff_one_iff_deriv, hderiv_V]
    exact ⟨fun x ↦ (hV_deriv x).differentiableAt, hg₂_cont⟩
  refine ⟨hu₀_cd2, hu₀_per, fun x ↦ ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_u₀, hderiv_V]; simp [g₂, u₀]

/-- Lift a classical `C²` `L`-periodic function `v : ℝ → ℝ` into `PeriodicH L 2`. -/
@[expose]
def ofContDiffTwo {v : ℝ → ℝ} (hv : ContDiff ℝ 2 v) (hper : Function.Periodic v L) :
    PeriodicH L 2 :=
  ⟨liftRealL2 L hv.continuous hper, by
    let w₀ := liftRealL2 L hv.continuous hper
    let w₁ := liftRealL2 L (continuous_deriv_of_contDiffTwo hv) (periodic_deriv_of_periodic L hper)
    let w₂ := liftRealL2 L (continuous_iteratedDerivTwo_of_contDiffTwo hv)
      (periodic_iteratedDerivTwo_of_contDiffTwo L hper)
    have hcoeff1 (n : ℤ) : (realL2ToCircleSobolev0 L w₁).coeff n =
        (2 * Real.pi * I * n / L) * (realL2ToCircleSobolev0 L w₀).coeff n :=
      coeff_liftRealL2_deriv L hv.continuous hper (continuous_deriv_of_contDiffTwo hv)
        (periodic_deriv_of_periodic L hper) (hasDerivAt_of_contDiffTwo hv) n
    have hcoeff2 (n : ℤ) : (realL2ToCircleSobolev0 L w₂).coeff n =
        (2 * Real.pi * I * n / L) ^ 2 * (realL2ToCircleSobolev0 L w₀).coeff n := by
      rw [coeff_liftRealL2_deriv L (continuous_deriv_of_contDiffTwo hv)
        (periodic_deriv_of_periodic L hper) (continuous_iteratedDerivTwo_of_contDiffTwo hv)
        (periodic_iteratedDerivTwo_of_contDiffTwo L hper) (hasDerivAt_deriv_of_contDiffTwo hv) n,
        hcoeff1 n]; ring
    rw [memPeriodicH_iff]
    convert (TauCeti.CircleSobolev.hasSum_norm_sq (realL2ToCircleSobolev0 L w₂)).summable using 1
    ext n
    have h1 : (2 * Real.pi * (n : ℝ) / L) ^ 2 = (2 * Real.pi * |(n : ℝ)| / L) ^ 2 := by
      simp only [div_pow, mul_pow, sq_abs]
    rw [mul_zero, TauCeti.CircleSobolev.weight_zero_left, one_mul, hcoeff2 n, norm_mul, norm_pow,
      mul_pow, norm_two_pi_I_mul_intCast_div_sq L n, ← pow_mul, mul_comm 2 2, pow_mul, h1]⟩

@[simp, grind =]
theorem val_ofContDiffTwo {v : ℝ → ℝ} (hv : ContDiff ℝ 2 v) (hper : Function.Periodic v L) :
    (ofContDiffTwo L hv hper).val = liftRealL2 L hv.continuous hper := rfl

@[simp, grind =]
theorem toContinuousMap_ofContDiffTwo {v : ℝ → ℝ} (hv : ContDiff ℝ 2 v)
    (hper : Function.Periodic v L) (x : ℝ) :
    (ofContDiffTwo L hv hper).toContinuousMap L (by decide) x = v x :=
  toContinuousMap_eq_of_liftRealL2_eq L (by decide) (ofContDiffTwo L hv hper)
    hv.continuous hper (val_ofContDiffTwo L hv hper).symm x

@[simp, grind =]
theorem deriv_one_ofContDiffTwo {v : ℝ → ℝ} (hv : ContDiff ℝ 2 v) (hper : Function.Periodic v L) :
    (ofContDiffTwo L hv hper).deriv 1 =
      liftRealL2 (f := _root_.deriv v) L (by exact continuous_deriv_of_contDiffTwo hv)
        (by exact periodic_deriv_of_periodic L hper) := by
  rw [deriv_of_le (by decide)]; apply realL2ToCircleSobolev0_injective L; ext n
  rw [coeff_realL2ToCircleSobolev0_periodicIterDeriv, val_ofContDiffTwo, pow_one]
  exact (coeff_liftRealL2_deriv L hv.continuous hper (continuous_deriv_of_contDiffTwo hv)
    (periodic_deriv_of_periodic L hper) (hasDerivAt_of_contDiffTwo hv) n).symm

@[simp, grind =]
theorem deriv_two_ofContDiffTwo {v : ℝ → ℝ} (hv : ContDiff ℝ 2 v) (hper : Function.Periodic v L) :
    (ofContDiffTwo L hv hper).deriv 2 =
      liftRealL2 (f := iteratedDeriv 2 v) L (by exact continuous_iteratedDerivTwo_of_contDiffTwo hv)
        (by exact periodic_iteratedDerivTwo_of_contDiffTwo L hper) := by
  rw [deriv_of_le le_rfl]; apply realL2ToCircleSobolev0_injective L; ext n
  rw [coeff_realL2ToCircleSobolev0_periodicIterDeriv, val_ofContDiffTwo]
  have hstep1 := coeff_liftRealL2_deriv L hv.continuous hper (continuous_deriv_of_contDiffTwo hv)
    (periodic_deriv_of_periodic L hper) (hasDerivAt_of_contDiffTwo hv) n
  have hstep2 := coeff_liftRealL2_deriv L (continuous_deriv_of_contDiffTwo hv)
    (periodic_deriv_of_periodic L hper) (continuous_iteratedDerivTwo_of_contDiffTwo hv)
    (periodic_iteratedDerivTwo_of_contDiffTwo L hper) (hasDerivAt_deriv_of_contDiffTwo hv) n
  rw [hstep2, hstep1]; ring

end Regularity
end PeriodicH
end AddCircle
