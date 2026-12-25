/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.HeckeCharacterL
public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.UnitaryHeckeWeight
public import PaperLib.NumberTheory.ClassFieldHecke.HeckeIntegral
public import TauCeti.Analysis.Meromorphic.Continuation
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.Psi
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.VonMangoldt
public import TauCeti.NumberTheory.LFunctions.DedekindZeta.Basic
public import TauCeti.NumberTheory.LFunctions.Hecke.Basic
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Shift
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.One

import PaperLib.NumberTheory.HeckeAnalytic.SecB_1.UnitaryHeckeMellin
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.NumberTheory.LSeries.Deriv
import TauCeti.Analysis.Meromorphic.Conj
import TauCeti.Geometry.Lie.Exponential.Units.Complex
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.VonMangoldtCoeff
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.DedekindZeta
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Trivial
import TauCeti.NumberTheory.LFunctions.DedekindZeta.UnitQuotient
import TauCeti.NumberTheory.LFunctions.Mertens
import TauCeti.NumberTheory.LSeries.Twist
import TauCeti.NumberTheory.LocalField.Uniformizer
import TauCeti.NumberTheory.NumberField.DedekindZeta
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.FundamentalCone
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Splitting
import TauCeti.NumberTheory.NumberField.Global.RayClass.Basic
import TauCeti.NumberTheory.NumberField.Global.RayClass.Exact
import TauCeti.NumberTheory.NumberField.ResidueDegree

/-!
# Canonical Finite Hecke L-Functions, Boundary of `-L_f'/L_f`, and Mertens' Estimate

For any number field `K` (universe-polymorphic) and any continuous Hecke character
`χ : HeckeCharacter K`, this module establishes the norm-one classification, von Mangoldt Dirichlet
polynomial bounds, the single canonical global finite Hecke L-function
`PaperLib.NumberTheory.Hecke.finiteHeckeL χ : ℂ → ℂ` (via `TauCeti.meromorphicContinuation 1` of
the Dirichlet series of `χ.unitaryPart` shifted by `χ.shift`), its unitary specialization
`unitaryHeckeLFunctionMeromorphic`, analyticity of `-L_f'/L_f` along `Re s ≥ 1`, and Mertens'
estimate for norm characters. All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.NumberTheory.Hecke.heckeCharVonMangoldt`:
  ideal von Mangoldt transform `Λ_K · χ` twisted by a Hecke character `χ`.
* `PaperLib.NumberTheory.Hecke.heckeCharVonMangoldtPoly`:
  partial Dirichlet polynomial `∑_{N(I) ≤ x} Λ_K(I) χ(I) / N(I)^s`.
* `PaperLib.NumberTheory.Hecke.finiteHeckeL`:
  canonical whole-plane meromorphic normal-form continuation of `L_f(s, χ)` for general continuous
  Hecke characters `χ : HeckeCharacter K`.
* `PaperLib.NumberTheory.Hecke.unitaryHeckeLFunctionMeromorphic`:
  unitary specialization `finiteHeckeL χ` for `χ.shift = 0`.

## Main results

1. **Classification on `C_K¹`**: `heckeCharacter_normPow_injective`,
   `heckeCharacter_trivial_on_normOne_iff`, `unitaryHeckeCharacter_trivial_on_normOne_iff`,
   `unitaryHeckeCharacter_nontrivial_on_normOne_iff`.
2. **Coefficient and absolute-convergence majorants**:
   `norm_normCoeff_heckeCharVonMangoldt_le_primeVonMangoldtCoeff`,
   `primeVonMangoldtCoeff_le_finrank_mul_log`, `norm_normCoeff_heckeCharVonMangoldt_le`,
   `exists_tsum_norm_LSeries_term_heckeCharVonMangoldt_le`.
3. **Canonical finite Hecke L-function (`finiteHeckeL`)**: global entire pole-cleared continuation
   (`exists_entire_sub_one_mul_LSeries_normalized`), meromorphic normal-form continuation
   (`exists_meromorphic_eqOn_LSeries_unitary`, `meromorphicNFOn_finiteHeckeL`,
   `meromorphic_finiteHeckeL`, `analyticOnNhd_finiteHeckeL_of_lt_re`), L-series agreement and shift
   laws (`finiteHeckeL_eq_unitaryPart`, `finiteHeckeL_eq_LSeries_of_shift_eq_zero`,
   `finiteHeckeL_eq_LSeries_unitaryPart`, `finiteHeckeL_eq_LSeries`, `finiteHeckeL_mul_normPow`,
   `finiteHeckeL_one`, `finiteHeckeL_normPow`, `finiteHeckeL_inv_conj_of_shift_eq_zero`,
   `finiteHeckeL_ofRayClassCharacter`), holomorphy/entireness (`analyticAt_finiteHeckeL_of_ne_pole`,
   `differentiable_finiteHeckeL_of_forall_ne_normPow`,
   `differentiable_finiteHeckeL_of_shift_eq_zero`, `analyticAt_finiteHeckeL_of_ne_normPow_pole`),
   and boundary nonvanishing (`finiteHeckeL_ne_zero_of_one_le_re`,
   `finiteHeckeL_ne_zero_of_one_le_re_of_shift_eq_zero`).
4. **Analytic boundary of `-L_f'/L_f` and Mertens' estimate**:
   `unitaryHeckeLFunction_eq_LSeries`, `analyticAt_neg_logDeriv_unitaryHeckeLFunction`,
   `LSeriesHasSum_heckeCharVonMangoldt`, `unitaryHeckeLFunction_normPow_neg_I_eq_dedekindZetaC`,
   `dedekindZetaMulSubOne_ne_zero_of_one_le_re`, `neg_logDeriv_dedekindZetaC_eq_add_pole`,
   `LSeriesHasSum_heckeCharVonMangoldt_normPow_neg_I`,
   `isBigO_heckeCharVonMangoldtPoly_normPow_sub_log`.

## References

* E. Hecke, *Eine neue Art von Zetafunktionen und ihre Beziehungen zur Verteilung der Primzahlen*,
  Math. Z. **6** (1920), 11--51, doi:10.1007/bf01202991.
* J. Neukirch, *Algebraic Number Theory*, Grundlehren der mathematischen Wissenschaften **322**,
  Springer-Verlag, Berlin (1999), doi:10.1007/978-3-662-03983-0.
* H. Davenport, *Multiplicative Number Theory*, 2nd ed., Graduate Texts in Mathematics **74**,
  Springer-Verlag, New York (1980), doi:10.1007/978-1-4757-5927-3.
-/

public noncomputable section

open Asymptotics Complex Filter IsDedekindDomain MeasureTheory NumberField NumberField.InfinitePlace
  NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone NumberField.Units Set
  Submodule TauCeti TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
  TauCeti.LFunctions TauCeti.NumberField.mixedEmbedding Topology
open scoped BigOperators ComplexConjugate NNReal NumberField nonZeroDivisors Pointwise

namespace PaperLib.NumberTheory.Hecke

variable {K : Type*} [Field K] [NumberField K]

/-! ### 1. Classification of Hecke characters trivial on `IdeleClassGroup.normOne K` -/

/-- The exponential homomorphism `Multiplicative ℝ →ₜ* ℝ≥0ˣ`, `t ↦ exp t`. -/
private def expNNRealUnitsHom : Multiplicative ℝ →ₜ* ℝ≥0ˣ where
  toFun t := Units.mk0 ⟨Real.exp (Multiplicative.toAdd t), (Real.exp_pos _).le⟩
    (NNReal.coe_ne_zero.mp (Real.exp_pos _).ne')
  map_one' := Units.ext (NNReal.eq (by change Real.exp 0 = 1; exact Real.exp_zero))
  map_mul' x y := Units.ext (NNReal.eq (by
    change Real.exp (Multiplicative.toAdd (x * y)) =
      Real.exp (Multiplicative.toAdd x) * Real.exp (Multiplicative.toAdd y)
    rw [toAdd_mul, Real.exp_add]))
  continuous_toFun := Units.isEmbedding_val₀.continuous_iff.mpr <|
    (continuous_induced_rng.mpr (Real.continuous_exp.comp continuous_toAdd))

/-- The map `z ↦ HeckeCharacter.normPow K z` from `ℂ` into `HeckeCharacter K` is injective. -/
theorem heckeCharacter_normPow_injective :
    Function.Injective (HeckeCharacter.normPow K) := by
  intro z₁ z₂ h
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  have hcomp (z : ℂ) :
      (HeckeCharacter.normPow K z).comp ((ideleClassNormSection K w).comp expNNRealUnitsHom) =
        expUnitHom z := by
    refine ContinuousMonoidHom.ext fun t ↦ Units.ext ?_
    obtain ⟨r, rfl⟩ := Multiplicative.ofAdd.surjective t
    rw [ContinuousMonoidHom.comp_toFun, ContinuousMonoidHom.comp_toFun,
      HeckeCharacter.normPow_apply, ideleClassNorm_ideleClassNormSection,
      coe_expUnitHom_complex]
    change (((Real.exp r : ℝ) : ℂ) ^ z) = Complex.exp ((r : ℂ) * z)
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos r).ne'),
      ← Complex.ofReal_log (Real.exp_pos r).le, Real.log_exp]
  exact expUnitHom_injective (by rw [← hcomp z₁, ← hcomp z₂, h])

/-- A Hecke character is trivial on the norm-one idele class group `C_K¹` if and only if it is a
complex power `HeckeCharacter.normPow K z` of the idele class norm. -/
theorem heckeCharacter_trivial_on_normOne_iff (χ : HeckeCharacter K) :
    (∀ c ∈ IdeleClassGroup.normOne K, χ c = 1) ↔
      ∃ z : ℂ, χ = HeckeCharacter.normPow K z := by
  constructor
  · intro htriv
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
    obtain ⟨z, hz, -⟩ :=
      existsUnique_eq_expUnitHom_complex
        (χ.comp ((ideleClassNormSection K w).comp expNNRealUnitsHom))
    refine ⟨z, ContinuousMonoidHom.ext fun c ↦ ?_⟩
    set r : ℝ := Real.log ((ideleClassNorm c : ℝ≥0) : ℝ)
    have hsec : expNNRealUnitsHom (.ofAdd r) = ideleClassNorm c :=
      Units.ext (NNReal.eq (Real.exp_log (coe_ideleClassNorm_pos c)))
    have hmem : c * (ideleClassNormSection K w (ideleClassNorm c))⁻¹ ∈
        IdeleClassGroup.normOne K := by
      rw [IdeleClassGroup.mem_normOne_iff, map_mul, map_inv,
        ideleClassNorm_ideleClassNormSection, mul_inv_cancel]
    have hc_eq : χ c = χ (ideleClassNormSection K w (ideleClassNorm c)) := by
      have h1 := htriv _ hmem
      rw [map_mul, map_inv, mul_inv_eq_one] at h1
      exact h1
    apply Units.ext
    rw [hc_eq, ← hsec]
    have hval := congrArg (fun f : Multiplicative ℝ →ₜ* ℂˣ ↦ (f (.ofAdd r) : ℂ)) hz
    rw [ContinuousMonoidHom.comp_toFun, ContinuousMonoidHom.comp_toFun,
      coe_expUnitHom_complex] at hval
    rw [hval, HeckeCharacter.normPow_apply,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (coe_ideleClassNorm_pos c).ne'),
      ← Complex.ofReal_log (coe_ideleClassNorm_pos c).le]
  · rintro ⟨z, rfl⟩ c hc
    apply Units.ext
    rw [HeckeCharacter.normPow_apply, IdeleClassGroup.mem_normOne_iff.mp hc]
    simp

/-- A unitary Hecke character (`χ.shift = 0`) is trivial on `C_K¹` if and only if it equals
`HeckeCharacter.normPow K (-(I * t₀))` for some `t₀ : ℝ`. -/
theorem unitaryHeckeCharacter_trivial_on_normOne_iff {χ : HeckeCharacter K} (hχ : χ.shift = 0) :
    (∀ c ∈ IdeleClassGroup.normOne K, χ c = 1) ↔
      ∃ t₀ : ℝ, χ = HeckeCharacter.normPow K (-(Complex.I * t₀)) := by
  rw [heckeCharacter_trivial_on_normOne_iff]
  constructor
  · rintro ⟨z, rfl⟩
    have hre : z.re = 0 := by simpa [HeckeCharacter.shift_normPow] using hχ
    refine ⟨-z.im, ?_⟩
    congr 1
    apply Complex.ext <;> simp [hre]
  · rintro ⟨t₀, rfl⟩
    exact ⟨-(Complex.I * t₀), rfl⟩

/-- A unitary Hecke character (`χ.shift = 0`) is nontrivial on `C_K¹` if and only if it is not a
purely imaginary power of the idele class norm. -/
theorem unitaryHeckeCharacter_nontrivial_on_normOne_iff {χ : HeckeCharacter K}
    (hχ : χ.shift = 0) :
    (∃ c ∈ IdeleClassGroup.normOne K, χ c ≠ 1) ↔
      ∀ t : ℝ, χ ≠ HeckeCharacter.normPow K (Complex.I * t) := by
  have hnot := (unitaryHeckeCharacter_trivial_on_normOne_iff hχ).not
  push Not at hnot
  rw [hnot]
  constructor
  · intro h t
    have hneg := h (-t)
    rwa [show -(Complex.I * ((-t : ℝ) : ℂ)) = Complex.I * (t : ℂ) by push_cast; ring] at hneg
  · intro h t₀
    have hneg := h (-t₀)
    rwa [show Complex.I * ((-t₀ : ℝ) : ℂ) = -(Complex.I * (t₀ : ℂ)) by push_cast; ring] at hneg

/-! ### 2. Hecke von Mangoldt function, Dirichlet polynomial, and coefficient bounds -/

/-- The Hecke von Mangoldt function `I ↦ χ(I) Λ_K(I)` attached to a Hecke character `χ`. -/
def heckeCharVonMangoldt (χ : HeckeCharacter K) : IdealArithmeticFunction K :=
  (heckeMultiplicativeWeight χ).toIdealArithmeticFunction.vonMangoldtTransform

/-- Defining equation of `PaperLib.NumberTheory.Hecke.heckeCharVonMangoldt`. -/
theorem heckeCharVonMangoldt_def (χ : HeckeCharacter K) :
    heckeCharVonMangoldt χ =
      (heckeMultiplicativeWeight χ).toIdealArithmeticFunction.vonMangoldtTransform := (rfl)

/-- `heckeCharVonMangoldt χ` vanishes on ideals that are not prime powers. -/
@[simp]
theorem heckeCharVonMangoldt_eq_zero_of_not_isPrimePow (χ : HeckeCharacter K) {I : (Ideal (𝓞 K))⁰}
    (hI : ¬ IsPrimePow (I : Ideal (𝓞 K))) : heckeCharVonMangoldt χ I = 0 := by
  rw [heckeCharVonMangoldt_def, IdealArithmeticFunction.vonMangoldtTransform_apply,
    IdealArithmeticFunction.vonMangoldt_eq_zero_of_not_isPrimePow hI, mul_zero]

/-- `heckeCharVonMangoldt χ` vanishes on ideals not coprime to `χ.finiteConductor`. -/
theorem heckeCharVonMangoldt_eq_zero_of_not_isCoprimeTo (χ : HeckeCharacter K) {I : (Ideal (𝓞 K))⁰}
    (hI : ¬ (finiteConductorModulus χ).IsCoprimeTo (I : Ideal (𝓞 K))) :
    heckeCharVonMangoldt χ I = 0 := by
  rw [heckeCharVonMangoldt_def, IdealArithmeticFunction.vonMangoldtTransform_apply,
    MultiplicativeIdealWeight.toIdealArithmeticFunction_apply,
    heckeMultiplicativeWeight_apply_of_not_isCoprimeTo χ hI, zero_mul]

/-- The partial Hecke von Mangoldt Dirichlet polynomial
`∑_{N(I) ≤ x} heckeCharVonMangoldt χ I / N(I)^s`. -/
def heckeCharVonMangoldtPoly (χ : HeckeCharacter K) (s : ℂ) (x : ℝ) : ℂ :=
  ∑ I ∈ idealsLE K x, heckeCharVonMangoldt χ I / (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ s

/-- Defining equation of `PaperLib.NumberTheory.Hecke.heckeCharVonMangoldtPoly`. -/
theorem heckeCharVonMangoldtPoly_def (χ : HeckeCharacter K) (s : ℂ) (x : ℝ) :
    heckeCharVonMangoldtPoly χ s x =
      ∑ I ∈ idealsLE K x, heckeCharVonMangoldt χ I / (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ s :=
  (rfl)

/-- For cutoffs `x < 1`, the partial Hecke von Mangoldt Dirichlet polynomial vanishes. -/
@[simp]
theorem heckeCharVonMangoldtPoly_eq_zero_of_lt_one (χ : HeckeCharacter K) (s : ℂ) {x : ℝ}
    (hx : x < 1) : heckeCharVonMangoldtPoly χ s x = 0 := by
  rw [heckeCharVonMangoldtPoly_def, idealsLE_eq_empty_of_lt_one hx, Finset.sum_empty]

/-- Regrouping `heckeCharVonMangoldtPoly χ s x` by absolute norm into a partial Dirichlet polynomial
over `n ∈ Finset.Icc 1 ⌊x⌋₊`. -/
theorem heckeCharVonMangoldtPoly_eq_sum_Icc_normCoeff (χ : HeckeCharacter K) (s : ℂ) (x : ℝ) :
    heckeCharVonMangoldtPoly χ s x =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, normCoeff K (heckeCharVonMangoldt χ) n / (n : ℂ) ^ s := by
  let f : IdealArithmeticFunction K :=
    fun I ↦ heckeCharVonMangoldt χ I * ((Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ s)⁻¹
  have hpoly : heckeCharVonMangoldtPoly χ s x = idealSummatory K f x := by
    rw [heckeCharVonMangoldtPoly_def, idealSummatory_apply]
    exact Finset.sum_congr rfl fun I _ ↦ by simp [f, div_eq_mul_inv]
  rw [hpoly, idealSummatory_eq_sum_Icc_normCoeff]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simpa [f, div_eq_mul_inv] using
    normCoeff_fun_mul_comp_absNorm K (heckeCharVonMangoldt χ) (fun m ↦ ((m : ℂ) ^ s)⁻¹) n

/-- Evaluation of `heckeMultiplicativeWeight` on `HeckeCharacter.normPow K (-(I * t₀))`. -/
private theorem heckeMultiplicativeWeight_normPow_neg_I (t₀ : ℝ) (I : (Ideal (𝓞 K))⁰) :
    heckeMultiplicativeWeight (HeckeCharacter.normPow K (-(Complex.I * t₀)))
        (I : Ideal (𝓞 K)) =
      (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (Complex.I * t₀) := by
  have hshift1 : (1 : HeckeCharacter K).shift = 0 := HeckeCharacter.shift_one
  have hcast : -(Complex.I * (t₀ : ℂ)) = Complex.I * ((-t₀ : ℝ) : ℂ) := by push_cast; ring
  have hw := unitaryHeckeWeight_mul_normPow (1 : HeckeCharacter K) hshift1 (-t₀)
  rw [unitaryHeckeWeight_one] at hw
  have hval := congrArg (fun w : UnitaryIdealWeight K ↦ w.val (I : Ideal (𝓞 K))) hw
  have hne : (I : Ideal (𝓞 K)) ≠ ⊥ := by
    simpa [Ideal.zero_eq_bot] using nonZeroDivisors.coe_ne_zero I
  rw [val_unitaryHeckeWeight, UnitaryIdealWeight.val_normTwist,
    MultiplicativeIdealWeight.normTwist_apply, UnitaryIdealWeight.val_one,
    MultiplicativeIdealWeight.one_apply, ite_eq_right hne, one_mul, one_mul] at hval
  have hneg : -(Complex.I * ((-t₀ : ℝ) : ℂ)) = Complex.I * (t₀ : ℂ) := by push_cast; ring
  rw [hcast, hval, hneg]

/-- For the purely imaginary norm character `normPow K (-(I * t₀))`, the Hecke von Mangoldt
Dirichlet polynomial at `s` equals the untwisted ideal von Mangoldt Dirichlet polynomial at
`s - I * t₀`. -/
theorem heckeCharVonMangoldtPoly_normPow_neg_I (t₀ : ℝ) (s : ℂ) (x : ℝ) :
    heckeCharVonMangoldtPoly (HeckeCharacter.normPow K (-(Complex.I * t₀))) s x =
      ∑ I ∈ idealsLE K x,
        IdealArithmeticFunction.vonMangoldt I /
          (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (s - Complex.I * t₀) := by
  rw [heckeCharVonMangoldtPoly_def]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  have hN0 : (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Ideal.absNorm_ne_zero_of_nonZeroDivisors I)
  rw [heckeCharVonMangoldt_def, IdealArithmeticFunction.vonMangoldtTransform_apply,
    MultiplicativeIdealWeight.toIdealArithmeticFunction_apply,
    heckeMultiplicativeWeight_normPow_neg_I t₀ I,
    sub_eq_add_neg, Complex.cpow_add _ _ hN0, Complex.cpow_neg]
  have hcpow0 : (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (Complex.I * t₀) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl hN0)
  field_simp [hcpow0]

/-- For any unitary Hecke character `χ`, the norm of `normCoeff K (heckeCharVonMangoldt χ) n` is
bounded by `primeVonMangoldtCoeff K Set.univ n`. -/
theorem norm_normCoeff_heckeCharVonMangoldt_le_primeVonMangoldtCoeff {χ : HeckeCharacter K}
    (hχ : χ.shift = 0) (n : ℕ) :
    ‖normCoeff K (heckeCharVonMangoldt χ) n‖ ≤ primeVonMangoldtCoeff K Set.univ n := by
  rw [normCoeff_eq_sum_absNormFiber, primeVonMangoldtCoeff_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun I _ ↦ ?_)
  rw [heckeCharVonMangoldt_def, IdealArithmeticFunction.vonMangoldtTransform_apply,
    MultiplicativeIdealWeight.toIdealArithmeticFunction_apply, norm_mul,
    primeVonMangoldtWeight_univ]
  have hw : ‖heckeMultiplicativeWeight χ (I : Ideal (𝓞 K))‖ ≤ 1 := by
    simpa only [val_unitaryHeckeWeight] using
      (unitaryHeckeWeight χ hχ).norm_le_one (I : Ideal (𝓞 K))
  have hΛ : ‖(IdealArithmeticFunction.vonMangoldt : IdealArithmeticFunction K) I‖ =
      ((IdealArithmeticFunction.vonMangoldt : IdealArithmeticFunction K) I).re := by
    have hre := IdealArithmeticFunction.vonMangoldt_re_nonneg (K := K) (A := I)
    have him := IdealArithmeticFunction.vonMangoldt_im (K := K) (A := I)
    have hcoe : (IdealArithmeticFunction.vonMangoldt : IdealArithmeticFunction K) I =
        (((IdealArithmeticFunction.vonMangoldt : IdealArithmeticFunction K) I).re : ℂ) :=
      Complex.ext rfl (by simp [him])
    conv_lhs => rw [hcoe]
    rw [Complex.norm_real, Real.norm_of_nonneg hre]
  rw [hΛ]
  exact mul_le_of_le_one_left (IdealArithmeticFunction.vonMangoldt_re_nonneg (K := K)) hw

/-- Every von Mangoldt coefficient `primeVonMangoldtCoeff K Set.univ n` for `1 ≤ n` is bounded by
`[K : ℚ] * log n`. -/
theorem primeVonMangoldtCoeff_le_finrank_mul_log {n : ℕ} (hn : 1 ≤ n) :
    primeVonMangoldtCoeff K Set.univ n ≤ (Module.finrank ℚ K : ℝ) * Real.log n := by
  classical
  by_cases hpp : IsPrimePow n
  · obtain ⟨p, m, hp_nat, hm_pos, rfl⟩ := (isPrimePow_nat_iff n).mp hpp
    have hlogp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp_nat.one_le)
    let F : Finset ((Ideal (𝓞 K))⁰) :=
      (Ideal.absNormFiber (𝓞 K) (p ^ m)).filter fun I ↦ IsPrimePow (I : Ideal (𝓞 K))
    have hsum_eq : primeVonMangoldtCoeff K Set.univ (p ^ m) =
        ∑ I ∈ F, primeVonMangoldtWeight K Set.univ I := by
      rw [primeVonMangoldtCoeff_apply]
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun I hI hnot ↦ ?_).symm
      exact primeVonMangoldtWeight_eq_zero_of_not_isPrimePow fun hpp ↦
        hnot (Finset.mem_filter.mpr ⟨hI, hpp⟩)
    rcases F.eq_empty_or_nonempty with hFempty | ⟨I₀, hI₀⟩
    · rw [hsum_eq, hFempty, Finset.sum_empty]
      rw [Nat.cast_pow, Real.log_pow]
      exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hlogp)
    · have hI₀pp : IsPrimePow (I₀ : Ideal (𝓞 K)) := (Finset.mem_filter.mp hI₀).2
      let P₀ : HeightOneSpectrum (𝓞 K) := primePowerBase ⟨I₀, hI₀pp⟩
      let baseOf : ((Ideal (𝓞 K))⁰) → HeightOneSpectrum (𝓞 K) := fun I ↦
        if h : IsPrimePow (I : Ideal (𝓞 K)) then primePowerBase ⟨I, h⟩ else P₀
      have hbase_inj : Set.InjOn baseOf (F : Set ((Ideal (𝓞 K))⁰)) := by
        intro I hI J hJ hEq
        obtain ⟨hIN, hIpp⟩ := Finset.mem_filter.mp hI
        obtain ⟨hJN, hJpp⟩ := Finset.mem_filter.mp hJ
        have hNI : Ideal.absNorm (I : Ideal (𝓞 K)) = p ^ m := Ideal.mem_absNormFiber.mp hIN
        have hNJ : Ideal.absNorm (J : Ideal (𝓞 K)) = p ^ m := Ideal.mem_absNormFiber.mp hJN
        have hbase_eq : primePowerBase ⟨I, hIpp⟩ = primePowerBase ⟨J, hJpp⟩ := by
          simpa [baseOf, hIpp, hJpp] using hEq
        have hpow_eq : Ideal.absNorm (primePowerBase ⟨I, hIpp⟩).asIdeal ^
              primePowerExponent ⟨I, hIpp⟩ =
            Ideal.absNorm (primePowerBase ⟨I, hIpp⟩).asIdeal ^
              primePowerExponent ⟨J, hJpp⟩ := by
          rw [← absNorm_eq_absNorm_primePowerBase_pow ⟨I, hIpp⟩, hbase_eq,
            ← absNorm_eq_absNorm_primePowerBase_pow ⟨J, hJpp⟩, hNI, hNJ]
        have hexp_eq : primePowerExponent ⟨I, hIpp⟩ = primePowerExponent ⟨J, hJpp⟩ :=
          Nat.pow_right_injective (by exact_mod_cast two_le_absNorm_asIdeal_real _) hpow_eq
        exact congrArg Subtype.val
          (idealPrimePower_eq_of_base_eq_of_exponent_eq hbase_eq hexp_eq)
      have hbase_below (I : (Ideal (𝓞 K))⁰) (hI : I ∈ F) :
          rationalPrimeBelow (baseOf I) = p := by
        obtain ⟨hIN, hIpp⟩ := Finset.mem_filter.mp hI
        have hNI : Ideal.absNorm (I : Ideal (𝓞 K)) = p ^ m := Ideal.mem_absNormFiber.mp hIN
        set P : HeightOneSpectrum (𝓞 K) := primePowerBase ⟨I, hIpp⟩
        have hbase_val : baseOf I = P := dite_eq_left hIpp
        rw [hbase_val]
        have hpow : rationalPrimeBelow P ^
            (Ideal.inertiaDeg P.asIdeal ℤ * primePowerExponent ⟨I, hIpp⟩) = p ^ m := by
          rw [pow_mul, ← absNorm_eq_rationalPrimeBelow_pow,
            ← absNorm_eq_absNorm_primePowerBase_pow ⟨I, hIpp⟩, hNI]
        have hdvd : rationalPrimeBelow P ∣ p := by
          have hpos : 0 < Ideal.inertiaDeg P.asIdeal ℤ * primePowerExponent ⟨I, hIpp⟩ :=
            Nat.mul_pos (Ideal.inertiaDeg_pos P.asIdeal ℤ) (primePowerExponent_pos ⟨I, hIpp⟩)
          have h1 : rationalPrimeBelow P ∣ p ^ m := by
            rw [← hpow]; exact dvd_pow_self _ hpos.ne'
          exact (prime_rationalPrimeBelow P).dvd_of_dvd_pow h1
        exact ((Nat.dvd_prime hp_nat).mp hdvd).resolve_left (prime_rationalPrimeBelow P).ne_one
      have hterm_le (I : (Ideal (𝓞 K))⁰) (hI : I ∈ F) :
          primeVonMangoldtWeight K Set.univ I ≤ Real.log ((p ^ m : ℕ) : ℝ) := by
        obtain ⟨hIN, _⟩ := Finset.mem_filter.mp hI
        have hNI : Ideal.absNorm (I : Ideal (𝓞 K)) = p ^ m := Ideal.mem_absNormFiber.mp hIN
        rw [primeVonMangoldtWeight_univ]
        have h1 := IdealArithmeticFunction.norm_vonMangoldt_le_log I
        rw [hNI] at h1
        exact (Complex.re_le_norm _).trans h1
      have hcard_le : F.card ≤ Module.finrank ℚ K := by
        have himg : (F.image baseOf).card = F.card := Finset.card_image_of_injOn hbase_inj
        rw [← himg]
        have hfilt : (F.image baseOf).filter (fun 𝔮 ↦ rationalPrimeBelow 𝔮 = p) =
            F.image baseOf := by
          rw [Finset.filter_eq_self]
          intro 𝔮 h𝔮
          obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp h𝔮
          exact hbase_below I hI
        rw [← hfilt]
        exact card_filter_rationalPrimeBelow_le_finrank (F.image baseOf) p
      rw [hsum_eq]
      calc ∑ I ∈ F, primeVonMangoldtWeight K Set.univ I
          ≤ ∑ _I ∈ F, Real.log ((p ^ m : ℕ) : ℝ) := Finset.sum_le_sum hterm_le
        _ = (F.card : ℝ) * Real.log ((p ^ m : ℕ) : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Module.finrank ℚ K : ℝ) * Real.log ((p ^ m : ℕ) : ℝ) := by
            refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_le) ?_
            rw [Nat.cast_pow, Real.log_pow]
            exact mul_nonneg (Nat.cast_nonneg _) hlogp
  · rw [primeVonMangoldtCoeff_eq_zero_of_not_isPrimePow Set.univ hpp]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hn))

/-- For any unitary Hecke character `χ` and `1 ≤ n`,
`‖normCoeff K (heckeCharVonMangoldt χ) n‖ ≤ [K : ℚ] * log n`. -/
theorem norm_normCoeff_heckeCharVonMangoldt_le {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖normCoeff K (heckeCharVonMangoldt χ) n‖ ≤ (Module.finrank ℚ K : ℝ) * Real.log n :=
  (norm_normCoeff_heckeCharVonMangoldt_le_primeVonMangoldtCoeff hχ n).trans
    (primeVonMangoldtCoeff_le_finrank_mul_log hn)

/-- Absolute-convergence pole bound on `(1, 2]` for the Dirichlet series of
`heckeCharVonMangoldt χ`: there exists `C > 0` such that for all `σ ∈ (1, 2]`, the series is
`LSeriesSummable` at `σ` and
`∑' n, ‖LSeries.term (normCoeff K (heckeCharVonMangoldt χ)) σ n‖ ≤ C / (σ - 1)`. -/
theorem exists_tsum_norm_LSeries_term_heckeCharVonMangoldt_le {χ : HeckeCharacter K}
    (hχ : χ.shift = 0) :
    ∃ C > 0, ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
      LSeriesSummable (normCoeff K (heckeCharVonMangoldt χ)) (σ : ℂ) ∧
        ∑' n : ℕ, ‖LSeries.term (normCoeff K (heckeCharVonMangoldt χ)) (σ : ℂ) n‖ ≤
          C / (σ - 1) := by
  obtain ⟨G, hG_cont, hG_eq⟩ := exists_continuousOn_eq_neg_deriv_dedekindZeta_div_sub K
  have hcomp : IsCompact (Set.Icc (1 : ℝ) 2) := isCompact_Icc
  have hcont_real : ContinuousOn (fun σ : ℝ ↦ ‖G (σ : ℂ)‖) (Set.Icc 1 2) := by
    refine ContinuousOn.norm (hG_cont.comp Complex.continuous_ofReal.continuousOn fun σ hσ ↦ ?_)
    simpa using hσ.1
  obtain ⟨M, hM⟩ := (hcomp.image_of_continuousOn hcont_real).bddAbove
  set M₀ : ℝ := max M 0
  refine ⟨1 + M₀, by positivity, fun σ hσ1 hσ2 ↦ ?_⟩
  have hσ_re : 1 < (σ : ℂ).re := by simpa using hσ1
  have hsum_univ := LSeriesHasSum_primeVonMangoldtCoeff_univ (K := K) hσ_re
  have hterm_le (n : ℕ) :
      ‖LSeries.term (normCoeff K (heckeCharVonMangoldt χ)) (σ : ℂ) n‖ ≤
        (primeVonMangoldtCoeff K Set.univ n : ℝ) / (n : ℝ) ^ σ := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [LSeries.term_of_ne_zero hn, norm_div,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), Complex.ofReal_re]
      exact div_le_div_of_nonneg_right
        (norm_normCoeff_heckeCharVonMangoldt_le_primeVonMangoldtCoeff hχ n)
        (Real.rpow_nonneg (Nat.cast_nonneg n) σ)
  have hsum_real :
      HasSum (fun n : ℕ ↦ (primeVonMangoldtCoeff K Set.univ n : ℝ) / (n : ℝ) ^ σ)
        ((-deriv (dedekindZeta K) (σ : ℂ) / dedekindZeta K (σ : ℂ)).re) := by
    have hre := Complex.reCLM.hasSum hsum_univ
    refine hre.congr_fun fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [LSeries.term_of_ne_zero hn, ← Complex.ofReal_natCast,
        ← Complex.ofReal_cpow (Nat.cast_nonneg n), ← Complex.ofReal_div]
      simp
  have hsum_norm : Summable (fun n : ℕ ↦
      ‖LSeries.term (normCoeff K (heckeCharVonMangoldt χ)) (σ : ℂ) n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hsum_real.summable
  refine ⟨hsum_norm.of_norm, ?_⟩
  have hG_le : ‖G (σ : ℂ)‖ ≤ M₀ := (hM ⟨σ, ⟨hσ1.le, hσ2⟩, rfl⟩).trans (le_max_left M 0)
  have hre_eq : (-deriv (dedekindZeta K) (σ : ℂ) / dedekindZeta K (σ : ℂ)).re =
      1 / (σ - 1) + (G (σ : ℂ)).re := by
    have h1 := hG_eq (σ : ℂ) hσ_re
    have h2 : -deriv (dedekindZeta K) (σ : ℂ) / dedekindZeta K (σ : ℂ) =
        1 / ((σ : ℂ) - 1) + G (σ : ℂ) := by linear_combination -h1
    rw [h2, Complex.add_re]
    congr 1
    rw [show (1 : ℂ) / ((σ : ℂ) - 1) = ((1 / (σ - 1) : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re]
  have htsum_le :
      ∑' n : ℕ, ‖LSeries.term (normCoeff K (heckeCharVonMangoldt χ)) (σ : ℂ) n‖ ≤
        ∑' n : ℕ, (primeVonMangoldtCoeff K Set.univ n : ℝ) / (n : ℝ) ^ σ :=
    hsum_norm.tsum_le_tsum hterm_le hsum_real.summable
  rw [hsum_real.tsum_eq, hre_eq] at htsum_le
  have hσ_sub_pos : 0 < σ - 1 := sub_pos.mpr hσ1
  have hσ_sub_le : σ - 1 ≤ 1 := by linarith
  have hM_le : M₀ ≤ M₀ / (σ - 1) := by
    rw [le_div_iff₀ hσ_sub_pos]
    exact mul_le_of_le_one_right (le_max_right M 0) hσ_sub_le
  calc ∑' n : ℕ, ‖LSeries.term (normCoeff K (heckeCharVonMangoldt χ)) (σ : ℂ) n‖
      ≤ 1 / (σ - 1) + (G (σ : ℂ)).re := htsum_le
    _ ≤ 1 / (σ - 1) + ‖G (σ : ℂ)‖ := add_le_add_right (Complex.re_le_norm _) _
    _ ≤ 1 / (σ - 1) + M₀ := add_le_add_right hG_le _
    _ ≤ 1 / (σ - 1) + M₀ / (σ - 1) := add_le_add_right hM_le _
    _ = (1 + M₀) / (σ - 1) := by ring

/-! ### 3. Canonical finite Hecke L-function for general `HeckeCharacter K` -/

private theorem exists_rep_coprime (χ : HeckeCharacter K) (c : ClassGroup (𝓞 K)) :
    ∃ J : (Ideal (𝓞 K))⁰, (finiteConductorModulus χ).IsCoprimeTo (J : Ideal (𝓞 K)) ∧
      ClassGroup.mk0 J = c := by
  obtain ⟨r, rfl⟩ := rayClassToClassGroup_surjective (finiteConductorModulus χ) c
  obtain ⟨J, rfl⟩ := idealClass_surjective (finiteConductorModulus χ) r
  have hcop : (finiteConductorModulus χ).IsCoprimeTo (J : Ideal (𝓞 K)) :=
    Modulus.mem_integralIdealsPrimeTo.mp J.property
  refine ⟨⟨J.val, mem_nonZeroDivisors_of_ne_zero (Modulus.isCoprimeTo_iff.mp hcop).1⟩, hcop, ?_⟩
  rw [idealClass_apply, rayClassToClassGroup_rayClassMk, ← ClassGroup.mk_mk0 (K := K)]
  exact congrArg _ (Units.ext
    (NumberFieldArithmetic.coe_integralIdealsAwayHom (finiteConductorModulus χ).support J).symm)

private theorem weightedMellinConst_eq_zero_of_deg_or_v
    {χ : HeckeCharacter K} (hχ : χ.shift = 0) (havg : heckeAvgImShift χ = 0)
    (J : (Ideal (𝓞 K))⁰)
    (hne : harmonicDeg (heckeRealParity χ) (heckeComplexFreq χ) ≠ 0 ∨ heckeImagExp χ ≠ 0) :
    weightedMellinConst (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
      (unitFundamentalDomain K) (idealLattice K (FractionalIdeal.mk0 K J))
      (finiteCondLatticeWeight χ J) = 0 := by
  classical
  set p := heckeRealParity χ; set m := heckeComplexFreq χ; set v := heckeImagExp χ
  rw [weightedMellinConst_def]
  by_cases hdeg : harmonicDeg p m = 0
  · rw [ite_eq_left hdeg]
    by_cases h𝔣 : χ.finiteConductor ≠ ⊤
    · obtain ⟨𝔪, h𝔪, hle⟩ := Ideal.exists_le_maximal χ.finiteConductor h𝔣
      let w : HeightOneSpectrum (𝓞 K) :=
        ⟨𝔪, h𝔪.isPrime, fun hb ↦ χ.finiteConductor_ne_bot (le_bot_iff.mp (hb ▸ hle))⟩
      rw [finiteCondLatticeWeight_eq χ J 0 (a := (0 : 𝓞 K)) (by simp),
        finiteCondWeightRing_apply_of_not_coprime χ fun hall ↦ hall w
          ((mem_support_finiteConductorModulus_iff χ w).mpr (Ideal.dvd_iff_le.mpr hle))
          w.asIdeal.zero_mem, zero_mul]
    · have hv0 : v ≠ 0 := hne.resolve_left (not_not.mpr hdeg)
      push Not at h𝔣
      have hsupp : (finiteConductorModulus χ).support = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦ w.isPrime.ne_top (top_unique
          (Ideal.le_of_dvd ((mem_support_finiteConductorModulus_iff χ w).mp hw |>.trans h𝔣.dvd)))
      have hinv_u (u : (𝓞 K)ˣ) (x : normOneSurface K) :
          archWeight p m v (unitScale u x.val) = archWeight p m v x.val := by
        rw [archWeight_unitScale p m v u (mem_normOneSurface.mp x.property).1]
        set uK : Kˣ := Units.mk0 ((u : 𝓞 K) : K) (by exact_mod_cast Units.ne_zero u)
        have hprin_u : toPrincipalIdeal (𝓞 K) K uK = 1 := Units.ext <| by
          rw [Units.val_one, coe_toPrincipalIdeal]
          change FractionalIdeal.spanSingleton (𝓞 K)⁰ ((u : 𝓞 K) : K) = 1
          rw [← FractionalIdeal.coeIdeal_span_singleton,
            Ideal.span_singleton_eq_top.mpr u.isUnit, FractionalIdeal.coeIdeal_top]
        have hu_mem : toPrincipalIdeal (𝓞 K) K uK ∈ idealsPrimeTo (finiteConductorModulus χ) :=
          hprin_u.symm ▸ Subgroup.one_mem _
        have harch1 : archChar p m v (mixedEmbedding K (uK : K)) = 1 := by
          have hu_id := idealCharacter_apply_toPrincipalIdeal_general χ uK hu_mem
          rw [hsupp, Finset.prod_empty, inv_one, one_mul] at hu_id
          rw [← prod_infiniteComponent_inv_eq_archChar hχ havg uK, ← hu_id,
            show (⟨toPrincipalIdeal (𝓞 K) K uK, hu_mem⟩ :
              idealsPrimeTo (finiteConductorModulus χ)) = 1 from Subtype.ext hprin_u, map_one]; rfl
        rw [archChar_def, HeckeAnalytic.harmonicPoly_eq_one_of_harmonicDeg_eq_zero hdeg,
          one_mul] at harch1
        have hprod1 : (∏ w : InfinitePlace K, (normAtPlace w (mixedEmbedding K (uK : K)) : ℂ) ^
            ((harmonicPlaceDeg p m w : ℂ) - Complex.I * (mult w : ℂ) * (v w : ℂ))) = 1 := by
          rw [← inv_one, ← harch1, ← Finset.prod_inv_distrib]
          exact Finset.prod_congr rfl fun w _ ↦ by
            rw [← Complex.cpow_neg, harmonicPlaceDeg_eq_zero_of_harmonicDeg_eq_zero hdeg w]; simp
        change (∏ w : InfinitePlace K, (normAtPlace w (mixedEmbedding K (uK : K)) : ℂ) ^ _) * _ = _
        rw [hprod1, one_mul]
      rw [integral_archWeight_eq_zero_of_ne_zero hdeg (sum_mult_heckeImagExp_eq_zero χ) hv0
        hinv_u isUnitFundamentalDomain_unitFundamentalDomain, mul_zero]
  · exact ite_eq_right hdeg

private theorem unfold_class_mellin_eq {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (havg : heckeAvgImShift χ = 0) (c : ClassGroup (𝓞 K)) (J : (Ideal (𝓞 K))⁰)
    (hJ_cop : (finiteConductorModulus χ).IsCoprimeTo (J : Ideal (𝓞 K)))
    (hJ_cls : ClassGroup.mk0 J = c⁻¹) {s : ℂ} (hs : 1 < s.re) :
    (((χ.idealCharacter ⟨FractionalIdeal.mk0 K J, coe_mk0_mem_idealsPrimeTo hJ_cop⟩)⁻¹ : ℂˣ) : ℂ) *
      ((Ideal.absNorm (J : Ideal (𝓞 K)) : ℂ) ^ s) *
      mellin (fun u ↦ weightedMellinKernel (heckeRealParity χ) (heckeComplexFreq χ)
          (heckeImagExp χ) (unitFundamentalDomain K) (idealLattice K (FractionalIdeal.mk0 K J))
          (finiteCondLatticeWeight χ J) u -
        weightedMellinConst (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
          (unitFundamentalDomain K) (idealLattice K (FractionalIdeal.mk0 K J))
          (finiteCondLatticeWeight χ J)) (s / 2) =
    ((torsionOrder K : ℂ) * heckeGammaFactor (heckeRealParity χ) (heckeComplexFreq χ)
      (heckeImagExp χ) s) *
      ∑' 𝔟 : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = c},
        (unitaryHeckeWeight χ hχ).val (𝔟 : Ideal (𝓞 K)) *
          (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s) := by
  classical
  set p := heckeRealParity χ; set m := heckeComplexFreq χ; set v := heckeImagExp χ
  set classCoeff : ℂ :=
    (((χ.idealCharacter ⟨FractionalIdeal.mk0 K J, coe_mk0_mem_idealsPrimeTo hJ_cop⟩)⁻¹ : ℂˣ) : ℂ)
  rw [mellin_weightedMellinKernel_sub_const p m v (sum_mult_heckeImagExp_eq_zero χ)
      isUnitFundamentalDomain_unitFundamentalDomain J zero_le_one
      (norm_finiteCondLatticeWeight_le_one hχ J) (finiteCondLatticeWeight_unit_compat hχ havg J) hs]
  let B := {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = c}
  set Ic : (FractionalIdeal (𝓞 K)⁰ K)ˣ := FractionalIdeal.mk0 K J
  let e_cls : B ≃ {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = (ClassGroup.mk K Ic)⁻¹} :=
    Equiv.subtypeEquivRight fun _ ↦ by rw [ClassGroup.mk_mk0, hJ_cls, inv_inv]
  let e_cone : B × torsion K ≃ idealSet K J :=
    (Equiv.prodCongr e_cls (Equiv.refl _)).trans <|
      (idealLatticeFundamentalConeEquiv Ic).trans
        (idealSetEquivIdealLatticeFundamentalCone K J).symm
  have he_cone_val (𝔟 : B) (ζ : torsion K) : ((e_cone (𝔟, ζ) : idealSet K J) : mixedSpace K) =
      (ζ : (𝓞 K)ˣ) • mixedEmbedding K (coneGen Ic (e_cls 𝔟)) := by
    rw [← coe_idealSetEquivIdealLatticeFundamentalCone (K := K) (J := J) (e_cone (𝔟, ζ)),
      show idealSetEquivIdealLatticeFundamentalCone K J (e_cone (𝔟, ζ)) =
        idealLatticeFundamentalConeEquiv Ic (e_cls 𝔟, ζ) by simp [e_cone],
      coe_idealLatticeFundamentalConeEquiv]
  have ha_val (𝔟 : B) (ζ : torsion K) : let a := e_cone (𝔟, ζ)
      finiteCondLatticeWeight χ J ⟨a.val, a.property.2⟩ * archChar p m v a.val =
        (unitaryHeckeWeight χ hχ).val (J : Ideal (𝓞 K)) *
          (unitaryHeckeWeight χ hχ).val (𝔟 : Ideal (𝓞 K)) := by
    dsimp only
    set a : idealSet K J := e_cone (𝔟, ζ)
    set x0 : 𝓞 K := idealLatticePreimage J ⟨a.val, a.property.2⟩
    have hx0 := idealLatticePreimage_spec J ⟨a.val, a.property.2⟩
    have hx0K_eq : (x0 : K) = ((ζ.val : 𝓞 K) : K) * coneGen Ic (e_cls 𝔟) :=
      mixedEmbedding_injective K <| by rw [hx0.2, he_cone_val 𝔟 ζ, unitSMul_smul, ← map_mul]
    have hI_eq : Ideal.span ({x0} : Set (𝓞 K)) = (J : Ideal (𝓞 K)) * (𝔟 : Ideal (𝓞 K)) := by
      apply FractionalIdeal.coeIdeal_injective (K := K); dsimp only
      rw [FractionalIdeal.coeIdeal_span_singleton,
        show algebraMap (𝓞 K) K x0 = (x0 : K) from rfl, hx0K_eq, map_mul,
        ← FractionalIdeal.coeIdeal_span_singleton, Ideal.span_singleton_eq_top.mpr ζ.val.isUnit,
        FractionalIdeal.coeIdeal_top, one_mul, ← mul_eq_spanSingleton_coneGen Ic (e_cls 𝔟),
        FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_mul, mul_comm]; rfl
    have hx0_ne : x0 ≠ 0 := fun h0 ↦ mul_ne_zero (nonZeroDivisors.coe_ne_zero J)
      (nonZeroDivisors.coe_ne_zero 𝔟.val)
      (by rw [← hI_eq, h0, Ideal.span_singleton_zero, Ideal.zero_eq_bot])
    rw [finiteCondLatticeWeight_eq χ J ⟨a.val, a.property.2⟩ hx0.2, ← map_mul, ← hI_eq]
    have hcop_iff : (finiteConductorModulus χ).IsCoprimeTo (Ideal.span ({x0} : Set (𝓞 K))) ↔
        ∀ v ∈ (finiteConductorModulus χ).support, x0 ∉ v.asIdeal := by
      rw [Modulus.isCoprimeTo_iff]
      exact ⟨fun h v hv hmem ↦ h.2 v hv (Ideal.dvd_iff_le.mpr
          ((Ideal.span_singleton_le_iff_mem v.asIdeal).mpr hmem)),
        fun h ↦ ⟨by simpa [Ideal.span_singleton_eq_bot] using hx0_ne, fun v hv hdvd ↦
          h v hv ((Ideal.span_singleton_le_iff_mem v.asIdeal).mp (Ideal.le_of_dvd hdvd))⟩⟩
    by_cases hcop : (finiteConductorModulus χ).IsCoprimeTo (Ideal.span ({x0} : Set (𝓞 K)))
    · set xK : Kˣ := Units.mk0 (x0 : K) (by exact_mod_cast hx0_ne)
      have hprin : toPrincipalIdeal (𝓞 K) K xK = FractionalIdeal.mk0 K ⟨Ideal.span {x0},
          mem_nonZeroDivisors_of_ne_zero (Modulus.isCoprimeTo_iff.mp hcop).1⟩ :=
        Units.ext <| by rw [coe_toPrincipalIdeal]; simp [xK]
      rw [val_unitaryHeckeWeight, heckeMultiplicativeWeight_apply_of_isCoprimeTo χ hcop,
        finiteCondWeightRing_apply_of_ne_zero χ hx0_ne (hcop_iff.mp hcop), ← hx0.2]
      change _ * archChar (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
          (mixedEmbedding K (xK : K)) = _
      rw [← prod_infiniteComponent_inv_eq_archChar hχ havg xK, ← Units.val_mul,
        ← idealCharacter_apply_toPrincipalIdeal_general χ xK
          (hprin ▸ coe_mk0_mem_idealsPrimeTo hcop)]
      congr 2; exact Subtype.ext hprin
    · rw [val_unitaryHeckeWeight, heckeMultiplicativeWeight_apply_of_not_isCoprimeTo χ hcop,
        finiteCondWeightRing_apply_of_not_coprime χ (fun h ↦ hcop (hcop_iff.mpr h)), zero_mul]
  set G_b : B → ℂ := fun 𝔟 ↦ (unitaryHeckeWeight χ hχ).val (J : Ideal (𝓞 K)) *
    (Ideal.absNorm (J : Ideal (𝓞 K)) : ℂ) ^ (-s) *
    ((unitaryHeckeWeight χ hχ).val (𝔟 : Ideal (𝓞 K)) * (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s))
  have hGn : Summable fun 𝔟 ↦ ‖G_b 𝔟‖ :=
    (((summable_idealTerm_of_unitary_of_one_lt_re (unitaryHeckeWeight χ hχ) hs).norm.subtype
      _).mul_left ‖(unitaryHeckeWeight χ hχ).val (J : Ideal (𝓞 K)) *
        (Ideal.absNorm (J : Ideal (𝓞 K)) : ℂ) ^ (-s)‖).congr fun 𝔟 ↦ by
      simp [G_b, idealTerm_def, cpow_neg, div_eq_mul_inv]
  have hcongr : (∑' q : B × torsion K,
        finiteCondLatticeWeight χ J ⟨(e_cone q).val, (e_cone q).property.2⟩ *
          archChar p m v (e_cone q).val * ((mixedEmbedding.norm (e_cone q).val : ℝ) : ℂ) ^ (-s)) =
      ∑' q : B × torsion K, G_b q.1 * 1 := by
    refine tsum_congr fun ⟨𝔟, ζ⟩ ↦ ?_
    dsimp only [G_b]
    rw [ha_val 𝔟 ζ, he_cone_val 𝔟 ζ, norm_unit_smul, norm_mixedEmbedding_coneGen,
      FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_absNorm, Rat.cast_natCast,
      Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_natCast, Complex.natCast_mul_cpow,
      show (e_cls 𝔟 : (Ideal (𝓞 K))⁰) = 𝔟 from rfl]; ring
  rw [← e_cone.tsum_eq, hcongr, ← tsum_mul_tsum_of_summable_norm hGn
      (Summable.of_finite : Summable fun _ : torsion K ↦ ‖(1 : ℂ)‖),
    tsum_const, nsmul_eq_mul, mul_one, mul_comm, tsum_mul_left]
  dsimp only [torsionOrder]
  have hcoeff_mul : classCoeff * (unitaryHeckeWeight χ hχ).val (J : Ideal (𝓞 K)) = 1 := by
    rw [val_unitaryHeckeWeight, heckeMultiplicativeWeight_apply_of_isCoprimeTo χ hJ_cop]
    exact congrArg Units.val (inv_mul_cancel _)
  have hN_mul : (Ideal.absNorm (J : Ideal (𝓞 K)) : ℂ) ^ s *
      (Ideal.absNorm (J : Ideal (𝓞 K)) : ℂ) ^ (-s) = 1 := by
    rw [← cpow_add _ _ (Nat.cast_ne_zero.mpr (Ideal.absNorm_ne_zero_of_nonZeroDivisors J)),
      add_neg_cancel, cpow_zero]
  linear_combination heckeGammaFactor p m v s * (Nat.card (torsion K) : ℂ) *
    (∑' 𝔟 : B, (unitaryHeckeWeight χ hχ).val (𝔟 : Ideal (𝓞 K)) *
      (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s)) *
    ((Ideal.absNorm (J : Ideal (𝓞 K)) : ℂ) ^ s * (Ideal.absNorm (J : Ideal (𝓞 K)) : ℂ) ^ (-s) *
      hcoeff_mul + hN_mul)

/-- **Global entire continuation for pole-cleared normalized unitary Hecke L-series.**
For every unitary Hecke character `χ` (`χ.shift = 0`) with `heckeAvgImShift χ = 0`, there exists
an entire function `G : ℂ → ℂ` agreeing with `(s - 1) * L(s, χ)` on `{s : ℂ | 1 < s.re}` and
satisfying `G 1 = 0` whenever `χ ≠ 1`. -/
theorem exists_entire_sub_one_mul_LSeries_normalized
    {χ : HeckeCharacter K} (hχ : χ.shift = 0) (havg : heckeAvgImShift χ = 0) :
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧
      (∀ s : ℂ, 1 < s.re →
        G s = (s - 1) *
          LSeries (normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction) s) ∧
      (χ ≠ 1 → G 1 = 0) := by
  classical
  set p := heckeRealParity χ; set m := heckeComplexFreq χ; set v := heckeImagExp χ
  set D := unitFundamentalDomain K
  have hD := isUnitFundamentalDomain_unitFundamentalDomain (K := K)
  choose J hJ_cop hJ_cls using fun c : ClassGroup (𝓞 K) ↦ exists_rep_coprime χ c⁻¹
  set 𝔣0 : (Ideal (𝓞 K))⁰ := ⟨χ.finiteConductor,
    mem_nonZeroDivisors_of_ne_zero χ.finiteConductor_ne_bot⟩
  let M (c : ClassGroup (𝓞 K)) := idealLattice K (FractionalIdeal.mk0 K (J c))
  let L (c : ClassGroup (𝓞 K)) := idealLattice K (FractionalIdeal.mk0 K (J c * 𝔣0))
  have hLM (c : ClassGroup (𝓞 K)) : L c ≤ M c := idealLattice_mul_le (J c) 𝔣0
  have hfinQ (c : ClassGroup (𝓞 K)) : Finite (M c ⧸ (L c).comap (M c).subtype) := by
    have _ : Finite (𝓞 K ⧸ χ.finiteConductor) :=
      Ring.HasFiniteQuotients.finiteQuotient χ.finiteConductor_ne_bot
    exact Finite.of_equiv (𝓞 K ⧸ χ.finiteConductor)
      (latticeQuotientEquivQuotient χ (J c) (hJ_cop c)).symm.toEquiv
  choose fePair κ hfe_spec using fun c : ClassGroup (𝓞 K) ↦
    let _ : Fintype (M c ⧸ (L c).comap (M c).subtype) := Fintype.ofFinite _
    HeckeAnalytic.exists_weightedMellinFEPair p m v (sum_mult_heckeImagExp_eq_zero χ) hD
      IsZLattice.span_top (hLM c) (finiteCondLatticeWeight_add_mem χ (J c))
  let classCoeff (c : ClassGroup (𝓞 K)) : ℂ :=
    ((χ.idealCharacter ⟨FractionalIdeal.mk0 K (J c), coe_mk0_mem_idealsPrimeTo (hJ_cop c)⟩)⁻¹ : ℂˣ)
  let G (s : ℂ) : ℂ := (torsionOrder K : ℂ)⁻¹ * ∑ c : ClassGroup (𝓞 K),
    classCoeff c * ((Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ s) *
      (HeckeAnalytic.invHeckeGammaFactor p m v s *
          ((s - 1) * (fePair c).Λ₀ (s / 2) + 2 * (fePair c).g₀) -
        2 * (s - 1) * (fePair c).f₀ * dslope (HeckeAnalytic.invHeckeGammaFactor p m v) 0 s)
  have hG_diff : Differentiable ℂ G := by
    have hinv := HeckeAnalytic.differentiable_invHeckeGammaFactor p m v
    have hdsl : Differentiable ℂ (dslope (HeckeAnalytic.invHeckeGammaFactor p m v) 0) :=
      differentiableOn_univ.mp <|
        (Complex.differentiableOn_dslope univ_mem).mpr hinv.differentiableOn
    refine (Differentiable.fun_sum fun c _ ↦ ?_).const_mul _
    refine ((differentiable_const _).mul fun s ↦ differentiableAt_id.const_cpow
      (.inl (Nat.cast_ne_zero.mpr (Ideal.absNorm_ne_zero_of_nonZeroDivisors (J c))))).mul ?_
    exact (hinv.mul (((differentiable_id.sub (differentiable_const 1)).mul
      ((fePair c).differentiable_Λ₀.comp (differentiable_id.div_const 2))).add
      (differentiable_const _))).sub
      ((((differentiable_const (2 : ℂ)).mul
        (differentiable_id.sub (differentiable_const 1))).mul (differentiable_const _)).mul hdsl)
  have hG_eq (s : ℂ) (hs : 1 < s.re) :
      G s = (s - 1) *
        LSeries (normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction) s := by
    have hs_pos : 0 < s.re := zero_lt_one.trans hs
    have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs_pos
    have hs1 : s ≠ 1 := fun h ↦ by simp [h] at hs
    have ht0 : (torsionOrder K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (torsionOrder_pos K).ne'
    have hγ0 : heckeGammaFactor p m v s ≠ 0 := heckeGammaFactor_ne_zero_of_re_pos p m v hs_pos
    have h1s : (1 / 2 : ℂ) - s / 2 ≠ 0 := fun h ↦ hs1 (by linear_combination -2 * h)
    have hterm_eq (c : ClassGroup (𝓞 K)) :
        HeckeAnalytic.invHeckeGammaFactor p m v s *
            ((s - 1) * (fePair c).Λ₀ (s / 2) + 2 * (fePair c).g₀) -
          2 * (s - 1) * (fePair c).f₀ * dslope (HeckeAnalytic.invHeckeGammaFactor p m v) 0 s =
        HeckeAnalytic.invHeckeGammaFactor p m v s *
          ((s - 1) * mellin (fun u ↦ (fePair c).f u - (fePair c).f₀) (s / 2)) := by
      have hhalf : (fePair c).k < (s / 2).re := by rw [(hfe_spec c).2.1, div_ofNat_re]; linarith
      rw [show (s - 1) * mellin (fun u ↦ (fePair c).f u - (fePair c).f₀) (s / 2) =
          (s - 1) * (fePair c).Λ₀ (s / 2) - (2 * (s - 1) / s) * (fePair c).f₀ +
            2 * (fePair c).g₀ by
        rw [((fePair c).hasMellin hhalf).2, WeakFEPair.Λ, (hfe_spec c).2.2.1, (hfe_spec c).2.1]
        simp only [smul_eq_mul]; push_cast; field_simp [hs0, h1s]; ring]
      by_cases hf0 : (fePair c).f₀ = 0
      · rw [hf0]; ring
      · have hdeg : harmonicDeg p m = 0 := by_contra fun hne ↦ hf0 <|
          (hfe_spec c).2.2.2.2.1 ▸ weightedMellinConst_eq_zero_of_deg_or_v hχ havg (J c) (.inl hne)
        have hv0 : v = 0 := by_contra fun hne ↦ hf0 <|
          (hfe_spec c).2.2.2.2.1 ▸ weightedMellinConst_eq_zero_of_deg_or_v hχ havg (J c) (.inr hne)
        rw [dslope_of_ne _ hs0, slope_def_field,
          HeckeAnalytic.invHeckeGammaFactor_zero_eq_zero hdeg hv0, sub_zero, sub_zero]
        field_simp [hs0]; ring
    have hL_eq : LSeries (normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction) s =
        ∑ c : ClassGroup (𝓞 K), ∑' 𝔟 : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = c},
          (unitaryHeckeWeight χ hχ).val (𝔟 : Ideal (𝓞 K)) *
            (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s) := by
      have hsum_all := summable_idealTerm_of_unitary_of_one_lt_re (unitaryHeckeWeight χ hχ) hs
      let e_fib := Equiv.sigmaFiberEquiv (f := ClassGroup.mk0 (R := 𝓞 K))
      have hsum_sig := e_fib.summable_iff.mpr hsum_all
      rw [LSeries_normCoeff K hsum_all, ← e_fib.tsum_eq]
      change (∑' q, (idealTerm K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction s ∘ e_fib) q)
        = _
      rw [Summable.tsum_sigma' (fun _ ↦ hsum_sig.comp_injective sigma_mk_injective) hsum_sig,
        tsum_fintype]
      exact Finset.sum_congr rfl fun _ _ ↦ tsum_congr fun _ ↦ by
        simp [e_fib, idealTerm_def, cpow_neg, div_eq_mul_inv]
    dsimp only [G]
    simp_rw [hterm_eq, (hfe_spec _).2.2.2.1, (hfe_spec _).2.2.2.2.1]
    rw [show (∑ c : ClassGroup (𝓞 K), classCoeff c *
          (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ s *
          (HeckeAnalytic.invHeckeGammaFactor p m v s * ((s - 1) *
            mellin (fun u ↦ weightedMellinKernel p m v D (M c) (finiteCondLatticeWeight χ (J c)) u -
              weightedMellinConst p m v D (M c) (finiteCondLatticeWeight χ (J c))) (s / 2)))) =
        (s - 1) * (torsionOrder K : ℂ) *
          LSeries (normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction) s by
      rw [hL_eq, Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [HeckeAnalytic.invHeckeGammaFactor_def]
      have hu := unfold_class_mellin_eq hχ havg c (J c) (hJ_cop c) (hJ_cls c) hs
      have h1 : (heckeGammaFactor p m v s)⁻¹ * heckeGammaFactor p m v s = 1 := inv_mul_cancel₀ hγ0
      linear_combination (heckeGammaFactor p m v s)⁻¹ * (s - 1) * hu +
        ((s - 1) * (torsionOrder K : ℂ) *
          ∑' 𝔟 : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = c},
            (unitaryHeckeWeight χ hχ).val (𝔟 : Ideal (𝓞 K)) *
              (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s)) * h1]
    field_simp [ht0]
  refine ⟨G, hG_diff, hG_eq, fun hχ_ne ↦ ?_⟩
  obtain ⟨G₀, hG₀_an, hG₀_eq, hG₀_1⟩ :=
    exists_analyticOnNhd_sub_one_mul_LSeries_normalized hχ havg
  have hG_an : AnalyticOnNhd ℂ G {s : ℂ | 0 < s.re} := fun z _ ↦ hG_diff.analyticAt z
  have hev : G =ᶠ[𝓝 (2 : ℂ)] G₀ := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
        (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
    rw [hG_eq z hz, hG₀_eq z hz]
  rw [hG_an.eqOn_of_preconnected_of_eventuallyEq hG₀_an (convex_halfSpace_re_gt 0).isPreconnected
    (by norm_num : (2 : ℂ) ∈ {s : ℂ | 0 < s.re}) hev (by norm_num : (1 : ℂ) ∈ {s : ℂ | 0 < s.re}),
    hG₀_1 hχ_ne]

private theorem heckeMultiplicativeWeight_mul_normPow_eq_normTwist (χ : HeckeCharacter K) (z : ℂ) :
    heckeMultiplicativeWeight (χ * HeckeCharacter.normPow K z) =
      MultiplicativeIdealWeight.normTwist z (heckeMultiplicativeWeight χ) := by
  refine MultiplicativeIdealWeight.ext_heightOneSpectrum fun v ↦ ?_
  rw [MultiplicativeIdealWeight.normTwist_apply]
  by_cases hv : v.asIdeal ∣ χ.finiteConductor
  · have hv' : v.asIdeal ∣ (χ * HeckeCharacter.normPow K z).finiteConductor := by
      rwa [finiteConductor_mul_normPow]
    rw [heckeMultiplicativeWeight_apply_of_not_isCoprimeTo _ (fun hcop ↦
          (Modulus.isCoprimeTo_iff.mp hcop).2 v ((Modulus.mem_support_iff _ v).mpr hv') dvd_rfl),
      heckeMultiplicativeWeight_apply_of_not_isCoprimeTo _ (fun hcop ↦
          (Modulus.isCoprimeTo_iff.mp hcop).2 v ((Modulus.mem_support_iff _ v).mpr hv) dvd_rfl),
      zero_mul]
  · have hv' : ¬ v.asIdeal ∣ (χ * HeckeCharacter.normPow K z).finiteConductor := by
      rwa [finiteConductor_mul_normPow]
    obtain ⟨u, hu⟩ := TauCeti.exists_isUniformizer (v.adicCompletion K)
    have hu' := v.isUniformizer_iff_valued_eq_exp_neg_one.mp hu
    rw [heckeMultiplicativeWeight_apply_prime _ hv' u hu',
      heckeMultiplicativeWeight_apply_prime _ hv u hu',
      HeckeCharacter.finiteComponent_mul, mul_apply, Units.val_mul]
    congr 1
    have harg : (v.asIdeal.absNorm : ℂ).arg ≠ Real.pi := by
      rw [Complex.natCast_arg]; exact Real.pi_ne_zero.symm
    rw [HeckeCharacter.finiteComponent_apply, HeckeCharacter.normPow_apply,
      IdeleClassGroup.ofAdicCompletion_apply, ideleClassNorm_mk,
      coe_ideleNorm_ofAdicCompletion_of_valued_eq_exp_neg_one v hu']
    simp [Complex.inv_cpow _ _ harg, Complex.cpow_neg]

private theorem LSeries_heckeMultiplicativeWeight_mul_normPow (χ : HeckeCharacter K) (z s : ℂ) :
    LSeries (normCoeff K
        (heckeMultiplicativeWeight (χ * HeckeCharacter.normPow K z)).toIdealArithmeticFunction) s =
      LSeries (normCoeff K (heckeMultiplicativeWeight χ).toIdealArithmeticFunction) (s + z) := by
  have hcoeff : ⇑(normCoeff K
      (heckeMultiplicativeWeight (χ * HeckeCharacter.normPow K z)).toIdealArithmeticFunction) =
      fun n : ℕ ↦ normCoeff K (heckeMultiplicativeWeight χ).toIdealArithmeticFunction n *
        (n : ℂ) ^ (-z) := funext fun n ↦ by
    rw [heckeMultiplicativeWeight_mul_normPow_eq_normTwist,
      MultiplicativeIdealWeight.normCoeff_normTwist]
  rw [hcoeff, TauCeti.LSeries.LSeries_mul_natCast_cpow_neg]

/-- **Global meromorphic continuation of any unitary Hecke L-series.** For every unitary Hecke
character `χ` (`χ.shift = 0`), there is a globally meromorphic function on `ℂ`, analytic on
`{s : ℂ | 1 < s.re}`, agreeing with the L-series of `unitaryHeckeWeight χ hχ` on
`{s : ℂ | 1 < s.re}`. -/
theorem exists_meromorphic_eqOn_LSeries_unitary {χ : HeckeCharacter K} (hχ : χ.shift = 0) :
    ∃ g : ℂ → ℂ, Meromorphic g ∧ AnalyticOnNhd ℂ g {s : ℂ | 1 < s.re} ∧
      Set.EqOn g (LSeries (normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction))
        {s : ℂ | 1 < s.re} := by
  set t₀ : ℝ := heckeAvgImShift χ
  set χ₀ : HeckeCharacter K := χ * HeckeCharacter.normPow K (-(I * (t₀ : ℂ)))
  have hχ₀_shift : χ₀.shift = 0 := by simp [χ₀, shift_mul, shift_normPow, hχ]
  obtain ⟨G, hG_diff, hG_eq, -⟩ :=
    exists_entire_sub_one_mul_LSeries_normalized hχ₀_shift (heckeAvgImShift_mul_normPow_neg χ)
  refine ⟨fun s ↦ G (s + I * (t₀ : ℂ)) / (s + I * (t₀ : ℂ) - 1), ?_, ?_, ?_⟩
  · intro s
    exact ((hG_diff.comp (differentiable_id.add (differentiable_const _))).analyticAt
      s).meromorphicAt.div ((analyticAt_id.add analyticAt_const).sub analyticAt_const).meromorphicAt
  · intro s hs
    have hs1 : s + I * (t₀ : ℂ) - 1 ≠ 0 := fun h ↦ by
      have hre := congrArg Complex.re h; have : 1 < s.re := hs; simp at hre; linarith
    exact ((hG_diff.comp (differentiable_id.add (differentiable_const _))).analyticAt s).div
      ((analyticAt_id.add analyticAt_const).sub analyticAt_const) hs1
  · intro s hs
    have hs_gt : 1 < s.re := hs
    have hs' : 1 < (s + I * (t₀ : ℂ)).re := by simpa using hs_gt
    have hs1 : s + I * (t₀ : ℂ) - 1 ≠ 0 := fun h ↦ by
      have hre := congrArg Complex.re h; simp at hre; linarith
    dsimp only [χ₀]
    rw [hG_eq _ hs', mul_div_cancel_left₀ _ hs1,
      UnitaryIdealWeight.toIdealArithmeticFunction_eq_val, val_unitaryHeckeWeight,
      UnitaryIdealWeight.toIdealArithmeticFunction_eq_val, val_unitaryHeckeWeight,
      LSeries_heckeMultiplicativeWeight_mul_normPow, add_neg_cancel_right]

/-- **The canonical finite Hecke L-function** `L_f(s, χ)` of a continuous Hecke character
`χ : HeckeCharacter K`: the canonical whole-plane meromorphic normal-form continuation from
`Re z > 1` of the L-series of `χ.unitaryPart`, evaluated at `s + χ.shift`. -/
def finiteHeckeL (χ : HeckeCharacter K) (s : ℂ) : ℂ :=
  TauCeti.meromorphicContinuation 1
    (LSeries (normCoeff K
      (unitaryHeckeWeight χ.unitaryPart χ.shift_unitaryPart).toIdealArithmeticFunction))
    (s + (χ.shift : ℂ))

/-- Definitional unfolding of `PaperLib.NumberTheory.Hecke.finiteHeckeL`. -/
theorem finiteHeckeL_def (χ : HeckeCharacter K) (s : ℂ) :
    finiteHeckeL χ s =
      TauCeti.meromorphicContinuation 1
        (LSeries (normCoeff K
          (unitaryHeckeWeight χ.unitaryPart χ.shift_unitaryPart).toIdealArithmeticFunction))
        (s + (χ.shift : ℂ)) := (rfl)

/-- For a unitary Hecke character (`χ.shift = 0`), `finiteHeckeL χ` coincides directly with
`meromorphicContinuation 1` of the L-series of `unitaryHeckeWeight χ hχ`. -/
theorem finiteHeckeL_eq_meromorphicContinuation_of_shift_eq_zero
    {χ : HeckeCharacter K} (hχ : χ.shift = 0) :
    finiteHeckeL χ =
      TauCeti.meromorphicContinuation 1
        (LSeries (normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction)) := by
  funext s
  have hunit : χ.unitaryPart = χ := (HeckeCharacter.unitaryPart_eq_self_iff χ).mpr hχ
  have hwt : unitaryHeckeWeight χ.unitaryPart χ.shift_unitaryPart = unitaryHeckeWeight χ hχ := by
    congr 1
  rw [finiteHeckeL_def, hχ, ofReal_zero, add_zero, hwt]

private theorem meromorphicNFOn_comp_add_right {g : ℂ → ℂ} (hg : MeromorphicNFOn g Set.univ)
    (z : ℂ) : MeromorphicNFOn (fun w ↦ g (w + z)) Set.univ := fun x _ ↦ by
  have ht : Tendsto (fun w : ℂ ↦ w + z) (𝓝 x) (𝓝 (x + z)) :=
    (continuous_add_const z).continuousAt.tendsto
  rcases hg (Set.mem_univ (x + z)) with h0 | ⟨n, h, hh_an, hh_ne, h_eq⟩
  · exact Or.inl (h0.comp_tendsto ht)
  · refine Or.inr ⟨n, fun w ↦ h (w + z),
      hh_an.comp (f := fun w ↦ w + z) (analyticAt_id.add analyticAt_const), hh_ne, ?_⟩
    filter_upwards [h_eq.comp_tendsto ht] with w hw
    simpa [add_sub_add_right_eq_sub] using hw

private theorem meromorphicContinuation_comp_add_right (σ : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    TauCeti.meromorphicContinuation (σ - z.re) (fun s ↦ f (s + z)) =
      fun s ↦ TauCeti.meromorphicContinuation σ f (s + z) := by
  by_cases h : ∃ g : ℂ → ℂ, MeromorphicNFOn g Set.univ ∧ Set.EqOn g f {s | σ < s.re}
  · refine TauCeti.meromorphicContinuation_eq
      (meromorphicNFOn_comp_add_right (TauCeti.meromorphicNFOn_meromorphicContinuation σ f) z) ?_
    intro s hs
    exact TauCeti.meromorphicContinuation_eqOn h
      (by simp only [Set.mem_ofPred_eq, Complex.add_re] at hs ⊢; linarith)
  · have h' : ¬ ∃ g : ℂ → ℂ, MeromorphicNFOn g Set.univ ∧
        Set.EqOn g (fun s ↦ f (s + z)) {s | σ - z.re < s.re} := by
      rintro ⟨g, hg, hgf⟩
      refine h ⟨fun s ↦ g (s + (-z)), meromorphicNFOn_comp_add_right hg (-z), fun s hs ↦ ?_⟩
      simpa using hgf (x := s + (-z))
        (by simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.neg_re] at hs ⊢; linarith)
    rw [TauCeti.meromorphicContinuation_of_not_exists h,
      TauCeti.meromorphicContinuation_of_not_exists h']; rfl

private theorem LSeries_heckeMultiplicativeWeight_eq_unitaryPart (χ : HeckeCharacter K) (s : ℂ) :
    LSeries (normCoeff K (heckeMultiplicativeWeight χ).toIdealArithmeticFunction) s =
      LSeries (normCoeff K
        (unitaryHeckeWeight χ.unitaryPart χ.shift_unitaryPart).toIdealArithmeticFunction)
        (s + (χ.shift : ℂ)) := by
  conv_lhs => rw [← χ.unitaryPart_mul_normPow_shift]
  rw [LSeries_heckeMultiplicativeWeight_mul_normPow,
    UnitaryIdealWeight.toIdealArithmeticFunction_eq_val, val_unitaryHeckeWeight]

/-- For any continuous Hecke character `χ`, `finiteHeckeL χ` coincides with the canonical
meromorphic continuation from `Re s > 1 - χ.shift` of the L-series of
`heckeMultiplicativeWeight χ`. -/
theorem finiteHeckeL_eq_meromorphicContinuation_heckeMultiplicativeWeight (χ : HeckeCharacter K) :
    finiteHeckeL χ =
      TauCeti.meromorphicContinuation (1 - χ.shift)
        (LSeries (normCoeff K (heckeMultiplicativeWeight χ).toIdealArithmeticFunction)) := by
  rw [funext (LSeries_heckeMultiplicativeWeight_eq_unitaryPart χ)]
  simpa only [Complex.ofReal_re] using (show finiteHeckeL χ = _ from rfl).trans
    (meromorphicContinuation_comp_add_right 1 _ (χ.shift : ℂ)).symm

/-- `finiteHeckeL χ` is in meromorphic normal form on all of `ℂ`. -/
theorem meromorphicNFOn_finiteHeckeL (χ : HeckeCharacter K) :
    MeromorphicNFOn (finiteHeckeL χ) Set.univ :=
  meromorphicNFOn_comp_add_right (meromorphicNFOn_meromorphicContinuation 1 _) (χ.shift : ℂ)

/-- `finiteHeckeL χ` is globally meromorphic on `ℂ`. -/
theorem meromorphic_finiteHeckeL (χ : HeckeCharacter K) :
    Meromorphic (finiteHeckeL χ) :=
  meromorphicOn_univ.mp (meromorphicNFOn_finiteHeckeL χ).meromorphicOn

/-- `finiteHeckeL χ` is complex-analytic on the open half-plane `{s : ℂ | 1 - χ.shift < s.re}`. -/
theorem analyticOnNhd_finiteHeckeL_of_lt_re (χ : HeckeCharacter K) :
    AnalyticOnNhd ℂ (finiteHeckeL χ) {s : ℂ | 1 - χ.shift < s.re} :=
  (analyticOnNhd_meromorphicContinuation (analyticOnNhd_LSeries_of_unitary
    (unitaryHeckeWeight χ.unitaryPart χ.shift_unitaryPart))).comp
    (analyticOnNhd_id.add analyticOnNhd_const) fun _ hs ↦ by
      simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.ofReal_re] at hs ⊢; linarith

/-- Reduction of `finiteHeckeL χ` to its unitary part `χ.unitaryPart` shifted by `χ.shift`. -/
theorem finiteHeckeL_eq_unitaryPart (χ : HeckeCharacter K) (s : ℂ) :
    finiteHeckeL χ s = finiteHeckeL χ.unitaryPart (s + (χ.shift : ℂ)) := by
  have hu : χ.unitaryPart.unitaryPart = χ.unitaryPart :=
    (HeckeCharacter.unitaryPart_eq_self_iff χ.unitaryPart).mpr χ.shift_unitaryPart
  have hwt : unitaryHeckeWeight χ.unitaryPart.unitaryPart χ.unitaryPart.shift_unitaryPart =
      unitaryHeckeWeight χ.unitaryPart χ.shift_unitaryPart := by congr 1
  rw [finiteHeckeL_def, finiteHeckeL_def, χ.shift_unitaryPart, ofReal_zero, add_zero, hwt]

/-- On `{s : ℂ | 1 < s.re}`, for a unitary Hecke character `χ` (`χ.shift = 0`), `finiteHeckeL χ s`
agrees with the Dirichlet series of `unitaryHeckeWeight χ hχ`. -/
theorem finiteHeckeL_eq_LSeries_of_shift_eq_zero {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    {s : ℂ} (hs : 1 < s.re) :
    finiteHeckeL χ s =
      LSeries (normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction) s := by
  obtain ⟨g, hg_mer, hg_an, hg_eq⟩ := exists_meromorphic_eqOn_LSeries_unitary hχ
  rw [finiteHeckeL_eq_meromorphicContinuation_of_shift_eq_zero hχ,
    meromorphicContinuation_apply hg_mer hg_an hg_eq (hg_an s hs), hg_eq hs]

/-- On `{s : ℂ | 1 < s.re + χ.shift}`, `finiteHeckeL χ s` agrees with the Dirichlet series of
`χ.unitaryPart` evaluated at `s + χ.shift`. -/
theorem finiteHeckeL_eq_LSeries_unitaryPart (χ : HeckeCharacter K) {s : ℂ}
    (hs : 1 < s.re + χ.shift) :
    finiteHeckeL χ s =
      LSeries (normCoeff K
        (unitaryHeckeWeight χ.unitaryPart χ.shift_unitaryPart).toIdealArithmeticFunction)
        (s + (χ.shift : ℂ)) := by
  rw [finiteHeckeL_eq_unitaryPart]
  exact finiteHeckeL_eq_LSeries_of_shift_eq_zero χ.shift_unitaryPart (by simpa using hs)

/-- On `{s : ℂ | 1 - χ.shift < s.re}`, `finiteHeckeL χ s` agrees with the Dirichlet series of
`heckeMultiplicativeWeight χ`. -/
theorem finiteHeckeL_eq_LSeries (χ : HeckeCharacter K) {s : ℂ} (hs : 1 - χ.shift < s.re) :
    finiteHeckeL χ s =
      LSeries (normCoeff K (heckeMultiplicativeWeight χ).toIdealArithmeticFunction) s := by
  rw [LSeries_heckeMultiplicativeWeight_eq_unitaryPart]
  exact finiteHeckeL_eq_LSeries_unitaryPart χ (by linarith)

/-- **Complex norm-power shift law**: twisting any continuous Hecke character `χ` by
`HeckeCharacter.normPow K z` translates `finiteHeckeL` by `+z` on all of `ℂ`. -/
theorem finiteHeckeL_mul_normPow (χ : HeckeCharacter K) (z s : ℂ) :
    finiteHeckeL (χ * HeckeCharacter.normPow K z) s = finiteHeckeL χ (s + z) := by
  have hfun : finiteHeckeL (χ * HeckeCharacter.normPow K z) = fun w ↦ finiteHeckeL χ (w + z) := by
    rw [finiteHeckeL_eq_meromorphicContinuation_heckeMultiplicativeWeight]
    refine meromorphicContinuation_eq (meromorphicNFOn_comp_add_right
      (meromorphicNFOn_finiteHeckeL χ) z) fun w hw ↦ ?_
    have hw' : 1 - χ.shift < (w + z).re := by
      have hsh : (χ * HeckeCharacter.normPow K z).shift = χ.shift + z.re := by
        rw [HeckeCharacter.shift_mul, HeckeCharacter.shift_normPow]
      simp only [Set.mem_ofPred_eq, hsh, Complex.add_re] at hw ⊢; linarith
    rw [finiteHeckeL_eq_LSeries χ hw', LSeries_heckeMultiplicativeWeight_mul_normPow]
  exact congrFun hfun s

/-- For the trivial Hecke character `1`, `finiteHeckeL 1` equals the canonical continued Dedekind
zeta function `dedekindZetaC K`. -/
theorem finiteHeckeL_one : finiteHeckeL (1 : HeckeCharacter K) = dedekindZetaC K := by
  rw [finiteHeckeL_eq_meromorphicContinuation_of_shift_eq_zero HeckeCharacter.shift_one,
    dedekindZetaC_def, unitaryHeckeWeight_one, UnitaryIdealWeight.toIdealArithmeticFunction_one]
  exact meromorphicContinuation_congr fun s _ ↦ (dedekindZeta_eq_LSeries_normCoeff_one K s).symm

/-- For every complex norm power `normPow K z`, `finiteHeckeL` equals the shifted Dedekind zeta
function `s ↦ dedekindZetaC K (s + z)`. -/
theorem finiteHeckeL_normPow (z s : ℂ) :
    finiteHeckeL (HeckeCharacter.normPow K z) s = dedekindZetaC K (s + z) := by
  have h := finiteHeckeL_mul_normPow (1 : HeckeCharacter K) z s
  rwa [one_mul, finiteHeckeL_one] at h

/-- **Conjugation symmetry for unitary Hecke characters**: for every unitary `χ` (`χ.shift = 0`)
and every `s : ℂ`, `finiteHeckeL χ⁻¹ (conj s) = conj (finiteHeckeL χ s)`. -/
theorem finiteHeckeL_inv_conj_of_shift_eq_zero {χ : HeckeCharacter K} (hχ : χ.shift = 0) (s : ℂ) :
    finiteHeckeL χ⁻¹ (starRingEnd ℂ s) = starRingEnd ℂ (finiteHeckeL χ s) := by
  have hχ_inv : χ⁻¹.shift = 0 := by rw [shift_inv, hχ, neg_zero]
  suffices hfun : finiteHeckeL χ⁻¹ = conj ∘ finiteHeckeL χ ∘ conj by
    simpa [Function.comp_def] using congrFun hfun (conj s)
  have hnf_conj : MeromorphicNFOn (conj ∘ finiteHeckeL χ ∘ conj) Set.univ := fun x _ ↦ by
    rw [meromorphicNFAt_iff_analyticAt_or]
    rcases (meromorphicNFAt_iff_analyticAt_or).mp
        (meromorphicNFOn_finiteHeckeL χ (Set.mem_univ (conj x))) with
      han | ⟨hmero, hord, hval⟩
    · exact Or.inl (TauCeti.analyticAt_conj_conj_iff.mpr han)
    · exact Or.inr ⟨TauCeti.meromorphicAt_conj_conj_iff.mpr hmero,
        by rwa [TauCeti.meromorphicOrderAt_conj_conj], by simp [Function.comp_def, hval]⟩
  rw [finiteHeckeL_eq_meromorphicContinuation_of_shift_eq_zero hχ_inv]
  refine meromorphicContinuation_eq hnf_conj fun z hz ↦ ?_
  simp only [Function.comp_def]
  rw [finiteHeckeL_eq_LSeries_of_shift_eq_zero hχ (by simpa using hz),
    show (unitaryHeckeWeight χ⁻¹ hχ_inv).toIdealArithmeticFunction =
      star (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction from funext fun I ↦ by
      rw [UnitaryIdealWeight.toIdealArithmeticFunction_apply, Pi.star_apply,
        UnitaryIdealWeight.toIdealArithmeticFunction_apply, unitaryHeckeWeight_inv χ hχ]
      simp [UnitaryIdealWeight.val_conj, MultiplicativeIdealWeight.conj_apply]]
  simpa using (LSeries_normCoeff_star K
    (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction (conj z)).symm

/-- **Agreement with primitive ray class L-functions**: for any ray class character `η` of modulus
`𝔪`, `finiteHeckeL (ofRayClassCharacter 𝔪 η)` equals `heckeLFunctionC` of the underlying primitive
ray class character `PrimitiveRayClassCharacter.of η`. -/
theorem finiteHeckeL_ofRayClassCharacter {𝔪 : Modulus K} (η : RayClassCharacter 𝔪) :
    finiteHeckeL (HeckeCharacter.ofRayClassCharacter 𝔪 η) =
      heckeLFunctionC (PrimitiveRayClassCharacter.of η).character := by
  classical
  set ψ := PrimitiveRayClassCharacter.of η
  set χ := HeckeCharacter.ofRayClassCharacter 𝔪 η
  have hχ : χ.shift = 0 := HeckeCharacter.shift_ofRayClassCharacter η
  have hχ_eq : χ = HeckeCharacter.ofRayClassCharacter ψ.conductor ψ.character := by
    conv_lhs => rw [show χ = HeckeCharacter.ofRayClassCharacter 𝔪 η from rfl,
      ← PrimitiveRayClassCharacter.induced_character_of η]
    exact HeckeCharacter.ofRayClassCharacter_induced _ _
  have hfin := HeckeCharacter.isFiniteOrder_ofRayClassCharacter η
  have hcond_eq : χ.finiteConductor = ψ.conductor.finitePart := by
    rw [← HeckeCharacter.finitePart_conductor hfin,
      HeckeCharacter.conductor_ofRayClassCharacter η hfin,
      PrimitiveRayClassCharacter.conductor_of η]
  have hsupp_eq : (finiteConductorModulus χ).support = ψ.conductor.support := by
    ext v; rw [mem_support_finiteConductorModulus_iff, Modulus.mem_support_iff, hcond_eq]
  have hw_eq : unitaryHeckeWeight χ hχ = ψ.character.toUnitaryIdealWeight := by
    apply Subtype.ext; apply MultiplicativeIdealWeight.ext_heightOneSpectrum; intro v
    rw [val_unitaryHeckeWeight, RayClassCharacter.val_toUnitaryIdealWeight]
    by_cases hv : v ∈ ψ.conductor.support
    · rw [heckeMultiplicativeWeight_apply_of_not_isCoprimeTo χ fun hcop ↦
          (Modulus.isCoprimeTo_iff.mp hcop).2 v (hsupp_eq ▸ hv) dvd_rfl,
        RayClassCharacter.toMultiplicativeIdealWeight_apply_of_not_isPrimeTo ψ.character
          fun h ↦ (Ideal.isPrimeTo_asIdeal_iff.mp h) hv]
    · obtain ⟨ϖ, hϖ⟩ := TauCeti.exists_isUniformizer (v.adicCompletion K)
      rw [heckeMultiplicativeWeight_apply_prime χ (fun hdvd ↦
            hv (hsupp_eq ▸ (mem_support_finiteConductorModulus_iff χ v).mpr hdvd)) ϖ
          (v.isUniformizer_iff_valued_eq_exp_neg_one.mp hϖ),
        RayClassCharacter.toMultiplicativeIdealWeight_apply_of_isPrimeTo ψ.character
          (Ideal.isPrimeTo_asIdeal_iff.mpr hv), hχ_eq,
        HeckeCharacter.finiteComponent_ofRayClassCharacter_of_isUniformizer ψ.character hv hϖ]
  rw [finiteHeckeL_eq_meromorphicContinuation_of_shift_eq_zero hχ, heckeLFunctionC_def, hw_eq]

private theorem finiteHeckeL_eq_normalized_shift (χ : HeckeCharacter K) (z : ℂ) :
    finiteHeckeL χ z =
      finiteHeckeL (χ.unitaryPart * HeckeCharacter.normPow K
        (-(I * (heckeAvgImShift χ.unitaryPart : ℂ))))
        (z + (χ.shift : ℂ) + I * (heckeAvgImShift χ.unitaryPart : ℂ)) := by
  rw [finiteHeckeL_eq_unitaryPart, finiteHeckeL_mul_normPow,
    show z + (χ.shift : ℂ) + I * (heckeAvgImShift χ.unitaryPart : ℂ) +
      -(I * (heckeAvgImShift χ.unitaryPart : ℂ)) = z + (χ.shift : ℂ) by ring]

/-- `finiteHeckeL χ` is analytic at every point `s` away from the single potential pole
`1 - χ.shift - I * heckeAvgImShift χ.unitaryPart`. -/
theorem analyticAt_finiteHeckeL_of_ne_pole (χ : HeckeCharacter K) {s : ℂ}
    (hs : s + (χ.shift : ℂ) + I * (heckeAvgImShift χ.unitaryPart : ℂ) ≠ 1) :
    AnalyticAt ℂ (finiteHeckeL χ) s := by
  set t₀ : ℝ := heckeAvgImShift χ.unitaryPart
  set χ₀ : HeckeCharacter K := χ.unitaryPart * HeckeCharacter.normPow K (-(I * (t₀ : ℂ)))
  have hχ₀ : χ₀.shift = 0 := by simp [χ₀, shift_mul, shift_normPow, χ.shift_unitaryPart]
  obtain ⟨G, hG_diff, hG_eq, -⟩ :=
    exists_entire_sub_one_mul_LSeries_normalized hχ₀ (heckeAvgImShift_mul_normPow_neg χ.unitaryPart)
  have hm (w : ℂ) : MeromorphicAt (fun u ↦ G u / (u - 1)) w :=
    (hG_diff.analyticAt w).meromorphicAt.div (analyticAt_id.sub analyticAt_const).meromorphicAt
  have hdiv : finiteHeckeL χ₀ = toMeromorphicNFOn (fun u ↦ G u / (u - 1)) Set.univ := by
    rw [finiteHeckeL_eq_meromorphicContinuation_of_shift_eq_zero hχ₀]
    exact meromorphicContinuation_eq_toMeromorphicNFOn hm
      (fun u hu ↦ (hG_diff.analyticAt u).div (analyticAt_id.sub analyticAt_const)
        (sub_ne_zero.mpr fun h ↦ by simp [h] at hu))
      (fun u hu ↦ by
        rw [hG_eq u hu, mul_div_cancel_left₀ _ (sub_ne_zero.mpr fun h ↦ by simp [h] at hu)])
  rw [funext (finiteHeckeL_eq_normalized_shift χ)]
  refine AnalyticAt.comp (g := finiteHeckeL χ₀)
    (f := fun z : ℂ ↦ z + (χ.shift : ℂ) + I * (t₀ : ℂ)) ?_
    ((analyticAt_id.add analyticAt_const).add analyticAt_const)
  refine ((hG_diff.analyticAt _).div (analyticAt_id.sub analyticAt_const)
    (sub_ne_zero.mpr hs)).congr ?_
  filter_upwards [isOpen_ne.mem_nhds hs] with z hz
  rw [hdiv, toMeromorphicNFOn_apply_of_analyticAt hm
    ((hG_diff.analyticAt z).div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hz))]; rfl

/-- **Entireness for non-norm-power Hecke characters**: if `χ` is not of the form `normPow K z`,
then `finiteHeckeL χ` is differentiable on all of `ℂ`. -/
theorem differentiable_finiteHeckeL_of_forall_ne_normPow
    {χ : HeckeCharacter K} (hnt : ∀ z : ℂ, χ ≠ HeckeCharacter.normPow K z) :
    Differentiable ℂ (finiteHeckeL χ) := by
  set t₀ : ℝ := heckeAvgImShift χ.unitaryPart
  set χ₀ : HeckeCharacter K := χ.unitaryPart * HeckeCharacter.normPow K (-(I * (t₀ : ℂ)))
  have hχ₀ : χ₀.shift = 0 := by simp [χ₀, shift_mul, shift_normPow, χ.shift_unitaryPart]
  have hχ₀_ne : χ₀ ≠ 1 := fun h1 ↦ hnt ((χ.shift : ℂ) + I * (t₀ : ℂ)) <| by
    have hmul := congrArg (· * HeckeCharacter.normPow K (I * (t₀ : ℂ))) h1
    dsimp only [χ₀] at hmul
    rw [mul_assoc, ← HeckeCharacter.normPow_add, neg_add_cancel, HeckeCharacter.normPow_zero,
      mul_one, one_mul] at hmul
    conv_lhs => rw [← χ.unitaryPart_mul_normPow_shift]
    rw [hmul, ← HeckeCharacter.normPow_add, add_comm]
  obtain ⟨G, hG_diff, hG_eq, hG1⟩ :=
    exists_entire_sub_one_mul_LSeries_normalized hχ₀ (heckeAvgImShift_mul_normPow_neg χ.unitaryPart)
  have hdsl_diff : Differentiable ℂ (dslope G 1) := differentiableOn_univ.mp <|
    (Complex.differentiableOn_dslope univ_mem).mpr hG_diff.differentiableOn
  have hdsl_eq : finiteHeckeL χ₀ = dslope G 1 := by
    rw [finiteHeckeL_eq_meromorphicContinuation_of_shift_eq_zero hχ₀]
    refine meromorphicContinuation_eq (fun z _ ↦ (hdsl_diff.analyticAt z).meromorphicNFAt)
      fun s hs ↦ ?_
    have hs1 : s ≠ 1 := fun h ↦ by simp [h] at hs
    rw [dslope_of_ne _ hs1, slope_def_field, hG1 hχ₀_ne, sub_zero, hG_eq s hs,
      mul_div_cancel_left₀ _ (sub_ne_zero.mpr hs1)]
  rw [funext (finiteHeckeL_eq_normalized_shift χ), hdsl_eq]
  exact hdsl_diff.comp
    ((differentiable_id.add (differentiable_const _)).add (differentiable_const _))

/-- **Entireness for non-norm-power unitary Hecke characters**: if `χ` is unitary (`χ.shift = 0`)
and not of the form `normPow K (I * t)`, then `finiteHeckeL χ` is entire on `ℂ`. -/
theorem differentiable_finiteHeckeL_of_shift_eq_zero
    {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (hnt : ∀ t : ℝ, χ ≠ HeckeCharacter.normPow K (I * (t : ℂ))) :
    Differentiable ℂ (finiteHeckeL χ) :=
  differentiable_finiteHeckeL_of_forall_ne_normPow fun z hz ↦ hnt z.im <| by
    have hz_re : z.re = 0 := by
      have hsh := congrArg HeckeCharacter.shift hz
      rw [hχ, HeckeCharacter.shift_normPow] at hsh; exact hsh.symm
    rw [hz]; congr 1; apply Complex.ext <;> simp [hz_re]

/-- `finiteHeckeL χ` is analytic at `s` whenever `s ≠ 1 - z` for every `z : ℂ` with
`χ = normPow K z`. -/
theorem analyticAt_finiteHeckeL_of_ne_normPow_pole (χ : HeckeCharacter K) {s : ℂ}
    (hs : ∀ z : ℂ, χ = HeckeCharacter.normPow K z → s ≠ 1 - z) :
    AnalyticAt ℂ (finiteHeckeL χ) s := by
  by_cases hnt : ∀ z : ℂ, χ ≠ HeckeCharacter.normPow K z
  · exact (differentiable_finiteHeckeL_of_forall_ne_normPow hnt).analyticAt s
  · push Not at hnt; obtain ⟨z, hz⟩ := hnt
    rw [show finiteHeckeL χ = fun w ↦ finiteHeckeL (1 : HeckeCharacter K) (w + z) from
      funext fun w ↦ by rw [hz, finiteHeckeL_normPow, finiteHeckeL_one]]
    refine AnalyticAt.comp (g := finiteHeckeL (1 : HeckeCharacter K)) (f := fun w ↦ w + z) ?_
      (analyticAt_id.add analyticAt_const)
    refine analyticAt_finiteHeckeL_of_ne_pole (1 : HeckeCharacter K) ?_
    simpa [HeckeCharacter.shift_one, HeckeCharacter.unitaryPart_one, heckeAvgImShift_one] using
      fun h ↦ hs z hz (eq_sub_of_add_eq h)

/-- **Boundary nonvanishing on `Re s ≥ 1 - χ.shift`**: if `χ` is not a complex norm power
`normPow K z`, then `finiteHeckeL χ s ≠ 0` for all `s` with `1 - χ.shift ≤ s.re`. -/
theorem finiteHeckeL_ne_zero_of_one_le_re
    {χ : HeckeCharacter K} (hnt : ∀ z : ℂ, χ ≠ HeckeCharacter.normPow K z)
    {s : ℂ} (hs : 1 - χ.shift ≤ s.re) :
    finiteHeckeL χ s ≠ 0 := by
  have hnt_u : ∀ t : ℝ, χ.unitaryPart ≠ HeckeCharacter.normPow K (I * (t : ℂ)) := fun t ht ↦
    hnt (I * (t : ℂ) + (χ.shift : ℂ)) <| by
      conv_lhs => rw [← χ.unitaryPart_mul_normPow_shift]
      rw [ht, ← HeckeCharacter.normPow_add]
  rw [finiteHeckeL_eq_unitaryPart]
  exact unitaryHeckeLFunction_ne_zero_of_one_le_re χ.shift_unitaryPart hnt_u
    (fun z _ ↦
      (differentiable_finiteHeckeL_of_shift_eq_zero χ.shift_unitaryPart hnt_u).analyticAt z)
    (fun _ hz ↦ finiteHeckeL_eq_LSeries_of_shift_eq_zero χ.shift_unitaryPart hz) (by simp; linarith)

/-- **Boundary nonvanishing for unitary Hecke characters**: if `χ` is unitary (`χ.shift = 0`) and
not of the form `normPow K (I * t)`, then `finiteHeckeL χ s ≠ 0` for all `s` with `1 ≤ s.re`. -/
theorem finiteHeckeL_ne_zero_of_one_le_re_of_shift_eq_zero
    {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (hnt : ∀ t : ℝ, χ ≠ HeckeCharacter.normPow K (I * (t : ℂ)))
    {s : ℂ} (hs : 1 ≤ s.re) :
    finiteHeckeL χ s ≠ 0 :=
  unitaryHeckeLFunction_ne_zero_of_one_le_re hχ hnt
    (fun z _ ↦ (differentiable_finiteHeckeL_of_shift_eq_zero hχ hnt).analyticAt z)
    (fun _ hz ↦ finiteHeckeL_eq_LSeries_of_shift_eq_zero hχ hz) hs

/-! ### 4. Unitary specialization and analytic boundary of `-L_f'/L_f` -/

/-- The canonical finite Hecke L-function of a unitary Hecke character `χ`, specialized from
`PaperLib.NumberTheory.Hecke.finiteHeckeL`. -/
def unitaryHeckeLFunctionMeromorphic (χ : HeckeCharacter K) (_hχ : χ.shift = 0) : ℂ → ℂ :=
  finiteHeckeL χ

/-- Identification of `unitaryHeckeLFunctionMeromorphic` with the canonical general carrier
`PaperLib.NumberTheory.Hecke.finiteHeckeL`. -/
theorem unitaryHeckeLFunctionMeromorphic_eq_finiteHeckeL
    (χ : HeckeCharacter K) (hχ : χ.shift = 0) :
    unitaryHeckeLFunctionMeromorphic χ hχ = finiteHeckeL χ := by
  rfl

/-- Defining equation of `PaperLib.NumberTheory.Hecke.unitaryHeckeLFunctionMeromorphic`. -/
theorem unitaryHeckeLFunction_def (χ : HeckeCharacter K) (hχ : χ.shift = 0) :
    unitaryHeckeLFunctionMeromorphic χ hχ =
      meromorphicContinuation 1
        (LSeries (normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction)) :=
  finiteHeckeL_eq_meromorphicContinuation_of_shift_eq_zero hχ

/-- For any unitary Hecke character `χ`, `unitaryHeckeLFunctionMeromorphic χ hχ` agrees with its
L-series on `{s | 1 < s.re}`. -/
theorem unitaryHeckeLFunction_eq_LSeries
    {χ : HeckeCharacter K} (hχ : χ.shift = 0) {s : ℂ} (hs : 1 < s.re) :
    unitaryHeckeLFunctionMeromorphic χ hχ s =
      LSeries (normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction) s :=
  finiteHeckeL_eq_LSeries_of_shift_eq_zero hχ hs

/-- For a unitary Hecke character `χ` nontrivial on `C_K¹`, `unitaryHeckeLFunctionMeromorphic χ hχ`
is analytic on `{s : ℂ | 0 < s.re}`. -/
theorem analyticOnNhd_unitaryHeckeLFunction_of_nontrivial_on_normOne
    {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (hnt : ∃ c ∈ IdeleClassGroup.normOne K, χ c ≠ 1) :
    AnalyticOnNhd ℂ (unitaryHeckeLFunctionMeromorphic χ hχ) {s : ℂ | 0 < s.re} :=
  fun s _ ↦
    (differentiable_finiteHeckeL_of_shift_eq_zero hχ
      ((unitaryHeckeCharacter_nontrivial_on_normOne_iff hχ).mp hnt)).analyticAt s

/-- For a unitary Hecke character `χ` nontrivial on `C_K¹`, `unitaryHeckeLFunctionMeromorphic χ hχ`
does not vanish on `{s : ℂ | 1 ≤ s.re}`. -/
theorem unitaryHeckeLFunction_ne_zero_of_one_le_re_of_nontrivial_on_normOne
    {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (hnt : ∃ c ∈ IdeleClassGroup.normOne K, χ c ≠ 1) {s : ℂ} (hs : 1 ≤ s.re) :
    unitaryHeckeLFunctionMeromorphic χ hχ s ≠ 0 :=
  finiteHeckeL_ne_zero_of_one_le_re_of_shift_eq_zero hχ
    ((unitaryHeckeCharacter_nontrivial_on_normOne_iff hχ).mp hnt) hs

/-- For a unitary Hecke character `χ` nontrivial on `C_K¹`,
`-logDeriv (unitaryHeckeLFunctionMeromorphic χ hχ)` is analytic at every point `s` with
`1 ≤ s.re`. -/
theorem analyticAt_neg_logDeriv_unitaryHeckeLFunction
    {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (hnt : ∃ c ∈ IdeleClassGroup.normOne K, χ c ≠ 1) {s : ℂ} (hs : 1 ≤ s.re) :
    AnalyticAt ℂ (fun z ↦ -logDeriv (unitaryHeckeLFunctionMeromorphic χ hχ) z) s := by
  have han : AnalyticAt ℂ (unitaryHeckeLFunctionMeromorphic χ hχ) s :=
    analyticOnNhd_unitaryHeckeLFunction_of_nontrivial_on_normOne hχ hnt s
      (zero_lt_one.trans_le hs)
  have hne : unitaryHeckeLFunctionMeromorphic χ hχ s ≠ 0 :=
    unitaryHeckeLFunction_ne_zero_of_one_le_re_of_nontrivial_on_normOne hχ hnt hs
  change AnalyticAt ℂ (fun z ↦ -(deriv (unitaryHeckeLFunctionMeromorphic χ hχ) z /
    unitaryHeckeLFunctionMeromorphic χ hχ z)) s
  exact (han.deriv.div han hne).neg

/-- On `Re s > 1`, the ideal-indexed von Mangoldt series of a unitary Hecke character sums to
`-logDeriv (unitaryHeckeLFunctionMeromorphic χ hχ) s`. -/
theorem hasSum_idealTerm_heckeCharVonMangoldt
    {χ : HeckeCharacter K} (hχ : χ.shift = 0) {s : ℂ} (hs : 1 < s.re) :
    HasSum (idealTerm K (heckeCharVonMangoldt χ) s)
      (-logDeriv (unitaryHeckeLFunctionMeromorphic χ hχ) s) := by
  set w := unitaryHeckeWeight χ hχ
  have habs : idealAbscissaOfAbsConv K w.val.toIdealArithmeticFunction < s.re :=
    idealAbscissaOfAbsConv_lt_re_of_bounded (C := 1) (fun I ↦ by
      simpa [UnitaryIdealWeight.toIdealArithmeticFunction_eq_val] using w.norm_le_one I) hs
  have hsum := IdealArithmeticFunction.summable_idealTerm_vonMangoldtTransform habs
  have hlog := MultiplicativeIdealWeight.logDeriv_LSeries_eq_neg_tsum_vonMangoldtTransform w.val
      habs
  have hopen : {z : ℂ | 1 < z.re} ∈ 𝓝 s :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs
  have hderiv_eq : deriv (unitaryHeckeLFunctionMeromorphic χ hχ) s =
      deriv (LSeries (normCoeff K w.val.toIdealArithmeticFunction)) s := by
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [hopen] with z hz
    rw [unitaryHeckeLFunction_eq_LSeries hχ hz, UnitaryIdealWeight.toIdealArithmeticFunction_eq_val]
  have hf_val : unitaryHeckeLFunctionMeromorphic χ hχ s =
      LSeries (normCoeff K w.val.toIdealArithmeticFunction) s := by
    rw [unitaryHeckeLFunction_eq_LSeries hχ hs, UnitaryIdealWeight.toIdealArithmeticFunction_eq_val]
  have hw_eq : w.val.toIdealArithmeticFunction.vonMangoldtTransform = heckeCharVonMangoldt χ := by
    rw [heckeCharVonMangoldt_def,
      show w.val = heckeMultiplicativeWeight χ from val_unitaryHeckeWeight χ hχ]
  have hval : -logDeriv (unitaryHeckeLFunctionMeromorphic χ hχ) s =
      ∑' I, idealTerm K w.val.toIdealArithmeticFunction.vonMangoldtTransform s I := by
    rw [logDeriv_apply, hderiv_eq, hf_val, ← logDeriv_apply, hlog, neg_neg]
  rw [hval, ← hw_eq]
  exact hsum.hasSum

/-- On `Re s > 1`, the norm-regrouped von Mangoldt L-series of a unitary Hecke character has sum
`-logDeriv (unitaryHeckeLFunctionMeromorphic χ hχ) s`. -/
theorem LSeriesHasSum_heckeCharVonMangoldt
    {χ : HeckeCharacter K} (hχ : χ.shift = 0) {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (normCoeff K (heckeCharVonMangoldt χ)) s
      (-logDeriv (unitaryHeckeLFunctionMeromorphic χ hχ) s) :=
  regroupByNorm K (hasSum_idealTerm_heckeCharVonMangoldt hχ hs)

/-! ### 5. Case 1 (`χ = normPow K (-(I * t₀))`): Dedekind zeta identification and pole -/

/-- For the purely imaginary norm character `normPow K (-(I * t₀))`,
`unitaryHeckeLFunctionMeromorphic` equals `dedekindZetaC K (s - I * t₀)` on `{s | 0 < s.re}` away
from `1 + I * t₀`. -/
theorem unitaryHeckeLFunction_normPow_neg_I_eq_dedekindZetaC (t₀ : ℝ)
    (hχ : (HeckeCharacter.normPow K (-(Complex.I * t₀))).shift = 0)
    {s : ℂ} (_hs : 0 < s.re) (_hne : s ≠ 1 + Complex.I * t₀) :
    unitaryHeckeLFunctionMeromorphic (HeckeCharacter.normPow K (-(Complex.I * t₀))) hχ s =
      dedekindZetaC K (s - Complex.I * t₀) := by
  rw [unitaryHeckeLFunctionMeromorphic_eq_finiteHeckeL, finiteHeckeL_normPow, sub_eq_add_neg]

/-- `NumberField.Hecke.dedekindZetaMulSubOne K` does not vanish on `{z : ℂ | 1 ≤ z.re}`. -/
theorem dedekindZetaMulSubOne_ne_zero_of_one_le_re {z : ℂ} (hz : 1 ≤ z.re) :
    NumberField.Hecke.dedekindZetaMulSubOne K z ≠ 0 := by
  rcases hz.lt_or_eq with hlt | heq
  · have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hlt; linarith
    have hz1 : z ≠ 1 := fun h ↦ by simp [h] at hlt
    rw [NumberField.Hecke.dedekindZetaMulSubOne_eq_mul hz0 hz1,
      NumberField.Hecke.dedekindZetaCont_eq_dedekindZeta_of_one_lt_re hlt]
    exact mul_ne_zero (sub_ne_zero.mpr hz1) (dedekindZeta_ne_zero_of_one_lt_re hlt)
  · rcases eq_or_ne z 1 with rfl | hz1
    · rw [NumberField.Hecke.dedekindZetaMulSubOne_one]
      exact Complex.ofReal_ne_zero.mpr (dedekindZeta_residue_ne_zero K)
    · have hz_pos : 0 < z.re := by linarith
      have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz_pos
      have hcont_ne : NumberField.Hecke.dedekindZetaCont K z ≠ 0 :=
        ne_zero_of_eqOn_dedekindZeta (K := K) heq.symm hz1
          (NumberField.Hecke.analyticOnNhd_dedekindZetaCont_re_pos_ne_one z
            ⟨hz_pos, hz1⟩).differentiableAt
          (fun _ hw ↦ NumberField.Hecke.dedekindZetaCont_eq_dedekindZeta_of_one_lt_re hw)
      rw [NumberField.Hecke.dedekindZetaMulSubOne_eq_mul hz0 hz1]
      exact mul_ne_zero (sub_ne_zero.mpr hz1) hcont_ne

/-- `-logDeriv (NumberField.Hecke.dedekindZetaMulSubOne K)` is analytic at every point `z` with
`1 ≤ z.re`. -/
theorem analyticAt_neg_logDeriv_dedekindZetaMulSubOne {z : ℂ} (hz : 1 ≤ z.re) :
    AnalyticAt ℂ (fun w ↦ -logDeriv (NumberField.Hecke.dedekindZetaMulSubOne K) w) z := by
  have han : AnalyticAt ℂ (NumberField.Hecke.dedekindZetaMulSubOne K) z :=
    NumberField.Hecke.analyticOnNhd_dedekindZetaMulSubOne z (zero_lt_one.trans_le hz)
  have hne : NumberField.Hecke.dedekindZetaMulSubOne K z ≠ 0 :=
    dedekindZetaMulSubOne_ne_zero_of_one_le_re hz
  change AnalyticAt ℂ (fun w ↦ -(deriv (NumberField.Hecke.dedekindZetaMulSubOne K) w /
    NumberField.Hecke.dedekindZetaMulSubOne K w)) z
  exact (han.deriv.div han hne).neg

/-- Pole decomposition of `-logDeriv (dedekindZetaC K)` on `{z | 1 ≤ z.re}` away from `z = 1`:
`-logDeriv (dedekindZetaC K) z = -logDeriv (dedekindZetaMulSubOne K) z + 1 / (z - 1)`. -/
theorem neg_logDeriv_dedekindZetaC_eq_add_pole {z : ℂ} (hz : 1 ≤ z.re) (hz1 : z ≠ 1) :
    -logDeriv (dedekindZetaC K) z =
      -logDeriv (NumberField.Hecke.dedekindZetaMulSubOne K) z + 1 / (z - 1) := by
  have hz_pos : 0 < z.re := zero_lt_one.trans_le hz
  have hopen : IsOpen {w : ℂ | 0 < w.re ∧ w ≠ 1} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne
  have hev : dedekindZetaC K =ᶠ[𝓝 z]
      (NumberField.Hecke.dedekindZetaMulSubOne K / fun w : ℂ ↦ w - 1) := by
    filter_upwards [hopen.mem_nhds ⟨hz_pos, hz1⟩] with w hw
    have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
    rw [Pi.div_apply, NumberField.Hecke.dedekindZetaC_eq_dedekindZetaCont hw.1 hw.2,
      NumberField.Hecke.dedekindZetaMulSubOne_eq_mul hw0 hw.2,
      mul_div_cancel_left₀ _ (sub_ne_zero.mpr hw.2)]
  have hL : logDeriv (dedekindZetaC K) z =
      logDeriv (NumberField.Hecke.dedekindZetaMulSubOne K / fun w : ℂ ↦ w - 1) z :=
    (logDeriv_congr_nhds hev).eq_of_nhds
  rw [hL, logDeriv_div (g := fun w : ℂ ↦ w - 1) z
    (dedekindZetaMulSubOne_ne_zero_of_one_le_re hz) (sub_ne_zero.mpr hz1)
    (NumberField.Hecke.analyticOnNhd_dedekindZetaMulSubOne z hz_pos).differentiableAt
    (differentiableAt_id.sub_const 1),
    logDeriv_apply (· - 1), deriv_sub_const, deriv_id'']
  ring

/-- On `Re z > 1`, the norm-regrouped ideal von Mangoldt series sums to
`-logDeriv (dedekindZetaC K) z`. -/
theorem LSeriesHasSum_vonMangoldt_eq_neg_logDeriv_dedekindZetaC {z : ℂ} (hz : 1 < z.re) :
    LSeriesHasSum (normCoeff K IdealArithmeticFunction.vonMangoldt) z
      (-logDeriv (dedekindZetaC K) z) := by
  have hopen : {w : ℂ | 1 < w.re} ∈ 𝓝 z :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz
  have hev : dedekindZetaC K =ᶠ[𝓝 z] NumberField.dedekindZeta K := by
    filter_upwards [hopen] with w hw
    have hw0 : 0 < w.re := zero_lt_one.trans hw
    have hw1 : w ≠ 1 := fun h ↦ by simp [h] at hw
    rw [NumberField.Hecke.dedekindZetaC_eq_dedekindZetaCont hw0 hw1,
      NumberField.Hecke.dedekindZetaCont_eq_dedekindZeta_of_one_lt_re hw]
  have hL : -logDeriv (dedekindZetaC K) z =
      -deriv (NumberField.dedekindZeta K) z / NumberField.dedekindZeta K z := by
    rw [(logDeriv_congr_nhds hev).eq_of_nhds, logDeriv_apply, neg_div]
  rw [hL]
  simpa only [← funext (normCoeff_vonMangoldt (K := K))] using
    LSeriesHasSum_primeVonMangoldtCoeff_univ (K := K) hz

/-- On `Re s > 1`, the norm-regrouped von Mangoldt series of `normPow K (-(I * t₀))` sums to
`-logDeriv (dedekindZetaC K) (s - I * t₀)`. -/
theorem LSeriesHasSum_heckeCharVonMangoldt_normPow_neg_I (t₀ : ℝ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum
      (normCoeff K (heckeCharVonMangoldt (HeckeCharacter.normPow K (-(Complex.I * t₀))))) s
      (-logDeriv (dedekindZetaC K) (s - Complex.I * t₀)) := by
  have hs' : 1 < (s - Complex.I * t₀).re := by simpa using hs
  have hbase := LSeriesHasSum_vonMangoldt_eq_neg_logDeriv_dedekindZetaC (K := K) hs'
  have hcoeff (n : ℕ) :
      normCoeff K (heckeCharVonMangoldt (HeckeCharacter.normPow K (-(Complex.I * t₀)))) n =
        normCoeff K IdealArithmeticFunction.vonMangoldt n * (n : ℂ) ^ (Complex.I * t₀) := by
    have hfun : heckeCharVonMangoldt (HeckeCharacter.normPow K (-(Complex.I * t₀))) =
        fun I ↦ IdealArithmeticFunction.vonMangoldt I *
          (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (Complex.I * t₀) := by
      funext I
      rw [heckeCharVonMangoldt_def, IdealArithmeticFunction.vonMangoldtTransform_apply,
        MultiplicativeIdealWeight.toIdealArithmeticFunction_apply,
        heckeMultiplicativeWeight_normPow_neg_I t₀ I, mul_comm]
    rw [hfun]
    exact normCoeff_fun_mul_comp_absNorm K IdealArithmeticFunction.vonMangoldt
      (fun m ↦ (m : ℂ) ^ (Complex.I * t₀)) n
  refine hbase.congr_fun fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, hcoeff n,
      sub_eq_add_neg, Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn), Complex.cpow_neg]
    have hcpow0 : (n : ℂ) ^ (Complex.I * t₀) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr hn))
    field_simp [hcpow0]

/-! ### 6. Mertens' estimate -/

/-- **Mertens' estimate for `normPow K (-(I * t₀))`**:
`heckeCharVonMangoldtPoly (normPow K (-(I * t₀))) (1 + I * t₀) x - log x = O(1)` as `x → ∞`. -/
theorem isBigO_heckeCharVonMangoldtPoly_normPow_sub_log (t₀ : ℝ) :
    (fun x : ℝ ↦
        heckeCharVonMangoldtPoly (HeckeCharacter.normPow K (-(Complex.I * t₀)))
          (1 + Complex.I * t₀) x - (Real.log x : ℂ)) =O[atTop]
      fun _ ↦ (1 : ℝ) := by
  have heq (x : ℝ) :
      heckeCharVonMangoldtPoly (HeckeCharacter.normPow K (-(Complex.I * t₀)))
          (1 + Complex.I * t₀) x - (Real.log x : ℂ) =
        ((primePowerSummatory K
          (fun A ↦ primePowerWeight A / Ideal.absNorm (A : Ideal (𝓞 K))) x -
          Real.log x : ℝ) : ℂ) := by
    rw [heckeCharVonMangoldtPoly_normPow_neg_I, add_sub_cancel_right, Complex.ofReal_sub]
    congr 1
    have hsum : (∑ I ∈ idealsLE K x,
          IdealArithmeticFunction.vonMangoldt I /
            (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (1 : ℂ)) =
        idealSummatory K (fun I ↦ IdealArithmeticFunction.vonMangoldt I /
          (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ)) x := by
      rw [idealSummatory_apply]
      refine Finset.sum_congr rfl fun I _ ↦ by rw [Complex.cpow_one]
    rw [hsum, idealSummatory_eq_primePowerSummatory K _
      (fun A ↦ ((primePowerWeight A / Ideal.absNorm (A : Ideal (𝓞 K)) : ℝ) : ℂ))
      (fun A ↦ by rw [vonMangoldt_eq_primePowerWeight, Complex.ofReal_div, Complex.ofReal_natCast])
      (fun I hI ↦ by rw [IdealArithmeticFunction.vonMangoldt_eq_zero_of_not_isPrimePow hI,
        zero_div]),
      primePowerSummatory_apply, primePowerSummatory_apply, Complex.ofReal_sum]
  simp_rw [heq]
  exact Complex.isBigO_ofReal_left.mpr (isBigO_primePowerSummatory_div_sub_log K)

end PaperLib.NumberTheory.Hecke
