/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.UnitaryHeckeWeight
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Counting

import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.HeckeCharacterL
import Mathlib.NumberTheory.NumberField.Ideal.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Geometry.Lie.Exponential.Units.Complex
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Estimates
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Trivial
import TauCeti.NumberTheory.LSeries.WienerIkehara.SharpCutoff
import TauCeti.NumberTheory.NumberField.DedekindZeta
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Splitting

/-!
# Summatory asymptotics for unitary Hecke characters

For a number field `K` (universe-polymorphic `K : Type*`) and a unitary Hecke character
`χ : HeckeCharacter K` (`χ.shift = 0`), this file proves:

1. **Classification of unitary characters trivial on `C_K¹`**:
   - `normPow_I_mul_injective`: `t ↦ normPow K (Complex.I * t)` is injective on `ℝ`.
   - `trivial_on_normOne_iff_existsUnique_normPow`: `χ` is trivial on `IdeleClassGroup.normOne K`
     if and only if there is a unique `t₀ : ℝ` with `χ = normPow K (-(Complex.I * t₀))`.
   - `nontrivial_on_normOne_iff_forall_ne_normPow`: `χ` is nontrivial on
     `IdeleClassGroup.normOne K` if and only if `χ ≠ normPow K (Complex.I * t)` for all `t : ℝ`.

2. **Summatory asymptotic in the trivial-on-`C_K¹` case**:
   - `tendsto_idealSummatory_unitaryHeckeWeight_one_div`: for `χ = 1`, the summatory function
     divided by `x` converges to `NumberField.dedekindZeta_residue K`.
   - `tendsto_idealSummatory_mul_normPow_div`: twisting `χ = normPow K (-(I * t₀))` by
     `normPow K (I * t₀)` yields the same limit `NumberField.dedekindZeta_residue K`.
   - `existsUnique_normPow_and_tendsto_idealSummatory_div`: if `χ` is trivial on `C_K¹`, then
     there is a unique `t₀ : ℝ` with `χ = normPow K (-(I * t₀))` and the twisted ideal summatory
     function divided by `x` tends to `NumberField.dedekindZeta_residue K`.

3. **Summatory cancellation in the nontrivial-on-`C_K¹` case**:
   - `tendsto_idealSummatory_unitaryHeckeWeight_div_zero`: if `χ` is nontrivial on `C_K¹`, then
     the ideal summatory function of `unitaryHeckeWeight χ hχ` divided by `x` tends to `0`.
   - `isLittleO_idealSummatory_unitaryHeckeWeight`: equivalently, the ideal summatory function is
     `o(x)` as `x → ∞`.

## Main declarations

* `HeckeAnalytic.normPow_I_mul_injective`
* `HeckeAnalytic.trivial_on_normOne_iff_existsUnique_normPow`
* `HeckeAnalytic.nontrivial_on_normOne_iff_forall_ne_normPow`
* `HeckeAnalytic.tendsto_idealSummatory_unitaryHeckeWeight_one_div`
* `HeckeAnalytic.tendsto_idealSummatory_mul_normPow_div`
* `HeckeAnalytic.existsUnique_normPow_and_tendsto_idealSummatory_div`
* `HeckeAnalytic.tendsto_idealSummatory_unitaryHeckeWeight_div_zero`
* `HeckeAnalytic.isLittleO_idealSummatory_unitaryHeckeWeight`
-/

public noncomputable section

open Asymptotics Complex Filter IsDedekindDomain NumberField Set
  TauCeti TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
  TauCeti.LFunctions Topology
open scoped BigOperators NNReal NumberField nonZeroDivisors

namespace HeckeAnalytic

attribute [local instance] Classical.propDecidable

variable {K : Type*} [Field K] [NumberField K]

/-! ### 1. Classification of unitary Hecke characters trivial on `C_K¹` -/

/-- The exponential homomorphism `t ↦ exp(t)` from `Multiplicative ℝ` to `ℝ≥0ˣ`. -/
private def expNNRealUnitsHom : ContinuousMonoidHom (Multiplicative ℝ) ℝ≥0ˣ where
  toFun t := Units.mk0 (⟨Real.exp (Multiplicative.toAdd t), (Real.exp_pos _).le⟩ : ℝ≥0)
    (NNReal.coe_ne_zero.mp (Real.exp_pos _).ne')
  map_one' := Units.ext <| NNReal.eq <| by
    change Real.exp (Multiplicative.toAdd (1 : Multiplicative ℝ)) = 1
    rw [toAdd_one, Real.exp_zero]
  map_mul' x y := Units.ext <| NNReal.eq <| by
    change Real.exp (Multiplicative.toAdd (x * y)) =
      Real.exp (Multiplicative.toAdd x) * Real.exp (Multiplicative.toAdd y)
    rw [toAdd_mul, Real.exp_add]
  continuous_toFun := Units.isEmbedding_val₀.continuous_iff.mpr <|
    Continuous.nonnegMk (Real.continuous_exp.comp continuous_toAdd) _

private theorem coe_expNNRealUnitsHom (t : ℝ) :
    ((expNNRealUnitsHom (Multiplicative.ofAdd t) : ℝ≥0) : ℝ) = Real.exp t :=
  rfl

/-- Purely imaginary norm powers `t ↦ ‖·‖ ^ (i t)` are injective on `ℝ`. -/
theorem normPow_I_mul_injective :
    Function.Injective (fun t : ℝ ↦ HeckeCharacter.normPow K (Complex.I * (t : ℂ))) := by
  intro t₁ t₂ h
  dsimp only at h
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  have hcomp :
      (HeckeCharacter.normPow K (Complex.I * (t₁ : ℂ))).comp
          ((ideleClassNormSection K w).comp expNNRealUnitsHom) =
        (HeckeCharacter.normPow K (Complex.I * (t₂ : ℂ))).comp
          ((ideleClassNormSection K w).comp expNNRealUnitsHom) := by
    rw [h]
  have heq (t : ℝ) :
      (HeckeCharacter.normPow K (Complex.I * (t : ℂ))).comp
          ((ideleClassNormSection K w).comp expNNRealUnitsHom) =
        expUnitHom (Complex.I * (t : ℂ)) := by
    refine ContinuousMonoidHom.ext fun x ↦ Units.ext ?_
    obtain ⟨u, rfl⟩ := Multiplicative.ofAdd.surjective x
    change ((HeckeCharacter.normPow K (Complex.I * (t : ℂ))
      (ideleClassNormSection K w (expNNRealUnitsHom (Multiplicative.ofAdd u))) : ℂˣ) : ℂ) = _
    rw [HeckeCharacter.normPow_apply, ideleClassNorm_ideleClassNormSection,
      coe_expNNRealUnitsHom, coe_expUnitHom_complex, ofReal_exp_cpow]
  rw [heq t₁, heq t₂] at hcomp
  have hI : Complex.I * (t₁ : ℂ) = Complex.I * (t₂ : ℂ) := expUnitHom_injective hcomp
  have hcast : (t₁ : ℂ) = (t₂ : ℂ) := mul_left_cancel₀ Complex.I_ne_zero hI
  exact Complex.ofReal_injective hcast

/-- A unitary Hecke character `χ` is trivial on the norm-one idele class group `C_K¹` if and only
if there exists a unique `t₀ : ℝ` such that `χ = ‖·‖ ^ (-i t₀)`. -/
theorem trivial_on_normOne_iff_existsUnique_normPow
    {χ : HeckeCharacter K} (hχ : χ.shift = 0) :
    (∀ c ∈ IdeleClassGroup.normOne K, χ c = 1) ↔
      ∃! t₀ : ℝ, χ = HeckeCharacter.normPow K (-(Complex.I * (t₀ : ℂ))) := by
  constructor
  · intro htriv
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
    let ψ : ContinuousMonoidHom (Multiplicative ℝ) ℂˣ :=
      χ.comp ((ideleClassNormSection K w).comp expNNRealUnitsHom)
    obtain ⟨s, hs, -⟩ := existsUnique_eq_expUnitHom_complex ψ
    have hs_re : s.re = 0 := by
      have h1 := congrArg (fun u : ℂˣ ↦ ‖(u : ℂ)‖) (DFunLike.congr_fun hs (Multiplicative.ofAdd 1))
      have hnorm_lhs : ‖(ψ (Multiplicative.ofAdd 1) : ℂ)‖ = 1 := by
        change ‖(χ (ideleClassNormSection K w
          (expNNRealUnitsHom (Multiplicative.ofAdd 1))) : ℂ)‖ = 1
        rw [HeckeCharacter.norm_apply_eq_rpow_shift, hχ, Real.rpow_zero]
      rw [hnorm_lhs, coe_expUnitHom_complex, Complex.ofReal_one, one_mul, Complex.norm_exp] at h1
      exact Real.exp_injective (h1.symm.trans Real.exp_zero.symm)
    set t₀ : ℝ := -s.im
    have hs_eq : s = -(Complex.I * (t₀ : ℂ)) := by
      apply Complex.ext
      · simp [hs_re]
      · simp [t₀]
    have hχ_eq : χ = HeckeCharacter.normPow K (-(Complex.I * (t₀ : ℂ))) := by
      refine ContinuousMonoidHom.ext fun c ↦ ?_
      have hsplit : c = ((normOneProdEquiv w c).1 : IdeleClassGroup (𝓞 K) K) *
          ideleClassNormSection K w (ideleClassNorm c) := by
        have hsymm := (normOneProdEquiv w).symm_apply_apply c
        rw [normOneProdEquiv_symm_apply, normOneProdEquiv_snd] at hsymm
        exact hsymm.symm
      have hfst : χ ((normOneProdEquiv w c).1 : IdeleClassGroup (𝓞 K) K) = 1 :=
        htriv _ (normOneProdEquiv w c).1.property
      have hlog : expNNRealUnitsHom (Multiplicative.ofAdd
          (Real.log ((ideleClassNorm c : ℝ≥0) : ℝ))) = ideleClassNorm c := by
        apply Units.ext
        apply NNReal.eq
        rw [coe_expNNRealUnitsHom, Real.exp_log (coe_ideleClassNorm_pos c)]
      conv_lhs => rw [hsplit]
      rw [map_mul, hfst, one_mul, ← hlog]
      have hval : χ (ideleClassNormSection K w (expNNRealUnitsHom
          (Multiplicative.ofAdd (Real.log ((ideleClassNorm c : ℝ≥0) : ℝ))))) =
            expUnitHom s (Multiplicative.ofAdd (Real.log ((ideleClassNorm c : ℝ≥0) : ℝ))) :=
        DFunLike.congr_fun hs _
      rw [hval]
      apply Units.ext
      rw [coe_expUnitHom_complex, HeckeCharacter.normPow_apply, hs_eq,
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (coe_ideleClassNorm_pos c).ne'),
        Complex.ofReal_log (coe_ideleClassNorm_pos c).le]
    refine ⟨t₀, hχ_eq, fun t₁ ht₁ ↦ ?_⟩
    have hneg : HeckeCharacter.normPow K (Complex.I * ((-t₁ : ℝ) : ℂ)) =
        HeckeCharacter.normPow K (Complex.I * ((-t₀ : ℝ) : ℂ)) := by
      have h1 : Complex.I * ((-t₁ : ℝ) : ℂ) = -(Complex.I * (t₁ : ℂ)) := by push_cast; ring
      have h0 : Complex.I * ((-t₀ : ℝ) : ℂ) = -(Complex.I * (t₀ : ℂ)) := by push_cast; ring
      rw [h1, h0, ← ht₁, hχ_eq]
    have := normPow_I_mul_injective (K := K) hneg
    linarith
  · rintro ⟨t₀, rfl, -⟩ c hc
    apply Units.ext
    rw [HeckeCharacter.normPow_apply, IdeleClassGroup.mem_normOne_iff.mp hc]
    simp

/-- A unitary Hecke character `χ` is nontrivial on `C_K¹` if and only if it is not a purely
imaginary norm power `‖·‖ ^ (i t)`. -/
theorem nontrivial_on_normOne_iff_forall_ne_normPow
    {χ : HeckeCharacter K} (hχ : χ.shift = 0) :
    (¬ ∀ c ∈ IdeleClassGroup.normOne K, χ c = 1) ↔
      ∀ t : ℝ, χ ≠ HeckeCharacter.normPow K (Complex.I * (t : ℂ)) := by
  rw [trivial_on_normOne_iff_existsUnique_normPow hχ]
  constructor
  · intro h t ht
    apply h
    refine ⟨-t, ?_, fun t₁ ht₁ ↦ ?_⟩
    · dsimp only
      have hcast : -(Complex.I * ((-t : ℝ) : ℂ)) = Complex.I * (t : ℂ) := by push_cast; ring
      rw [hcast]
      exact ht
    · have hneg : HeckeCharacter.normPow K (Complex.I * ((-t₁ : ℝ) : ℂ)) =
          HeckeCharacter.normPow K (Complex.I * (t : ℂ)) := by
        have h1 : Complex.I * ((-t₁ : ℝ) : ℂ) = -(Complex.I * (t₁ : ℂ)) := by push_cast; ring
        rw [h1, ← ht₁, ht]
      have := normPow_I_mul_injective (K := K) hneg
      linarith
  · rintro h ⟨t₀, ht₀, -⟩
    have hcast : -(Complex.I * (t₀ : ℂ)) = Complex.I * ((-t₀ : ℝ) : ℂ) := by push_cast; ring
    exact h (-t₀) (hcast ▸ ht₀)

/-! ### 2. Summatory asymptotic for characters trivial on `C_K¹` -/

/-- For the trivial ideal weight, `idealSummatory K 1 x` equals the cardinality of the nonzero
integral ideals of absolute norm at most `x`. -/
private theorem idealSummatory_one_eq_natCard (x : ℝ) :
    TauCeti.idealSummatory K (1 : IdealArithmeticFunction K) x =
      (Nat.card {I : (Ideal (𝓞 K))⁰ // (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ x} : ℂ) := by
  rw [idealSummatory_apply]
  have hsum : ∑ _I ∈ idealsLE K x, (1 : IdealArithmeticFunction K) _I =
      ((idealsLE K x).card : ℂ) := by
    simp
  rw [hsum, ← Nat.card_eq_finsetCard]
  congr 1
  exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ mem_normLE _)

/-- The number of nonzero integral ideals of norm at most `x`, divided by `x`, converges to
`NumberField.dedekindZeta_residue K`. -/
private theorem tendsto_natCard_norm_le_div :
    Tendsto (fun x : ℝ ↦
        (Nat.card {I : (Ideal (𝓞 K))⁰ // (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ x} : ℝ) / x)
      atTop (𝓝 (NumberField.dedekindZeta_residue K)) := by
  rw [NumberField.dedekindZeta_residue_def]
  exact NumberField.Ideal.tendsto_norm_le_div_atTop₀ K

/-- For the trivial Hecke character `1`, the ideal summatory function divided by `x` converges to
the Dedekind zeta residue `NumberField.dedekindZeta_residue K`. -/
theorem tendsto_idealSummatory_unitaryHeckeWeight_one_div :
    Tendsto (fun x : ℝ ↦
        TauCeti.idealSummatory K
          (unitaryHeckeWeight (1 : HeckeCharacter K)
            HeckeCharacter.shift_one).toIdealArithmeticFunction x / (x : ℂ))
      atTop (𝓝 (NumberField.dedekindZeta_residue K : ℂ)) := by
  have hreal : Tendsto (fun x : ℝ ↦
      (((Nat.card {I : (Ideal (𝓞 K))⁰ //
          (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ x} : ℝ) / x : ℝ) : ℂ))
      atTop (𝓝 (NumberField.dedekindZeta_residue K : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp (tendsto_natCard_norm_le_div (K := K))
  refine hreal.congr fun x ↦ ?_
  rw [unitaryHeckeWeight_one, UnitaryIdealWeight.toIdealArithmeticFunction_one,
    idealSummatory_one_eq_natCard, Complex.ofReal_div, Complex.ofReal_natCast]

/-- If `χ = normPow K (-(I * t₀))`, then twisting `χ` by `normPow K (I * t₀)` yields the trivial
character, so its ideal summatory function divided by `x` converges to
`NumberField.dedekindZeta_residue K`. -/
theorem tendsto_idealSummatory_mul_normPow_div
    {χ : HeckeCharacter K} (hχ : χ.shift = 0) {t₀ : ℝ}
    (ht₀ : χ = HeckeCharacter.normPow K (-(Complex.I * (t₀ : ℂ)))) :
    Tendsto (fun x : ℝ ↦
        TauCeti.idealSummatory K
          (unitaryHeckeWeight (χ * HeckeCharacter.normPow K (Complex.I * (t₀ : ℂ)))
            (shift_mul_normPow_I_mul hχ t₀)).toIdealArithmeticFunction x / (x : ℂ))
      atTop (𝓝 (NumberField.dedekindZeta_residue K : ℂ)) := by
  have hmul : χ * HeckeCharacter.normPow K (Complex.I * (t₀ : ℂ)) = 1 := by
    rw [ht₀, ← HeckeCharacter.normPow_add, neg_add_cancel, HeckeCharacter.normPow_zero]
  have heq :
      unitaryHeckeWeight (χ * HeckeCharacter.normPow K (Complex.I * (t₀ : ℂ)))
        (shift_mul_normPow_I_mul hχ t₀) =
      unitaryHeckeWeight (1 : HeckeCharacter K) HeckeCharacter.shift_one := by
    apply Subtype.ext
    rw [val_unitaryHeckeWeight, val_unitaryHeckeWeight, hmul]
  simpa only [heq] using tendsto_idealSummatory_unitaryHeckeWeight_one_div (K := K)

/-- For a unitary Hecke character `χ` trivial on `C_K¹`, there is a unique `t₀ : ℝ` such that
`χ = ‖·‖ ^ (-i t₀)` and the ideal summatory function of `χ * ‖·‖ ^ (i t₀)` divided by `x`
converges to `NumberField.dedekindZeta_residue K`. -/
theorem existsUnique_normPow_and_tendsto_idealSummatory_div
    {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (htriv : ∀ c ∈ IdeleClassGroup.normOne K, χ c = 1) :
    ∃! t₀ : ℝ,
      χ = HeckeCharacter.normPow K (-(Complex.I * (t₀ : ℂ))) ∧
      Tendsto (fun x : ℝ ↦
          TauCeti.idealSummatory K
            (unitaryHeckeWeight (χ * HeckeCharacter.normPow K (Complex.I * (t₀ : ℂ)))
              (shift_mul_normPow_I_mul hχ t₀)).toIdealArithmeticFunction x / (x : ℂ))
        atTop (𝓝 (NumberField.dedekindZeta_residue K : ℂ)) := by
  obtain ⟨t₀, ht₀, huniq⟩ := (trivial_on_normOne_iff_existsUnique_normPow hχ).mp htriv
  exact ⟨t₀, ⟨ht₀, tendsto_idealSummatory_mul_normPow_div hχ ht₀⟩, fun t₁ ht₁ ↦ huniq t₁ ht₁.1⟩

/-! ### 3. Summatory cancellation for characters nontrivial on `C_K¹` -/

/-- Directional Wiener–Ikehara step for a unitary Hecke character `χ` nontrivial on `C_K¹`:
for every complex unit `c` (`‖c‖ = 1`),
`x⁻¹ * Re (c * S_{K,χ}(x)) → 0` as `x → ∞`. -/
private lemma tendsto_idealSummatory_re_dir_zero
    {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (hnt : ∀ t : ℝ, χ ≠ HeckeCharacter.normPow K (Complex.I * (t : ℂ)))
    (c : ℂ) (hc : ‖c‖ = 1) :
    Tendsto (fun x : ℝ ↦
        x⁻¹ * (c * TauCeti.idealSummatory K
          (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction x).re)
      atTop (𝓝 0) := by
  set w := unitaryHeckeWeight χ hχ
  have hχ_inv : χ⁻¹.shift = 0 := by rw [HeckeCharacter.shift_inv, hχ, neg_zero]
  have hnt_inv : ∀ t : ℝ, χ⁻¹ ≠ HeckeCharacter.normPow K (Complex.I * (t : ℂ)) := by
    intro t ht
    apply hnt (-t)
    have hinv := congrArg Inv.inv ht
    rw [inv_inv, ← HeckeCharacter.normPow_neg] at hinv
    rwa [show -(Complex.I * (t : ℂ)) = Complex.I * ((-t : ℝ) : ℂ) by push_cast; ring] at hinv
  obtain ⟨f, hf_an, hf_eq⟩ := exists_analyticOnNhd_eqOn_LSeries_unitaryHeckeCharacter hχ hnt
  obtain ⟨f_inv, hf_inv_an, hf_inv_eq⟩ :=
    exists_analyticOnNhd_eqOn_LSeries_unitaryHeckeCharacter hχ_inv hnt_inv
  obtain ⟨Gζ, hGζ_diff, hGζ_eq⟩ := TauCeti.exists_differentiableOn_eq_dedekindZeta_sub K
  have hw_inv_eq (I : (Ideal (𝓞 K))⁰) :
      (unitaryHeckeWeight χ⁻¹ hχ_inv).val (I : Ideal (𝓞 K)) =
        starRingEnd ℂ (w.val (I : Ideal (𝓞 K))) := by
    rw [unitaryHeckeWeight_inv χ hχ, UnitaryIdealWeight.val_conj,
      MultiplicativeIdealWeight.conj_apply]
  have hcount :
      Tendsto (fun x : ℝ ↦
          x⁻¹ * (Nat.card {I : (Ideal (𝓞 K))⁰ //
            (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ x} : ℝ))
        atTop (𝓝 (NumberField.dedekindZeta_residue K)) :=
    (tendsto_natCard_norm_le_div (K := K)).congr fun x ↦ by ring
  let a : ℕ → ℝ := fun n ↦
    ∑ I ∈ Ideal.absNormFiber (𝓞 K) n, (1 + (c * w.val (I : Ideal (𝓞 K))).re)
  have ha_nonneg : 0 ≤ a := fun n ↦ by
    refine Finset.sum_nonneg fun I _ ↦ ?_
    have hle : |(c * w.val (I : Ideal (𝓞 K))).re| ≤ 1 := by
      calc |(c * w.val (I : Ideal (𝓞 K))).re|
          ≤ ‖c * w.val (I : Ideal (𝓞 K))‖ := Complex.abs_re_le_norm _
        _ = ‖c‖ * ‖w.val (I : Ideal (𝓞 K))‖ := norm_mul _ _
        _ ≤ 1 * 1 := by rw [hc]; exact mul_le_mul_of_nonneg_left (w.norm_le_one I) zero_le_one
        _ = 1 := one_mul 1
    linarith [(abs_le.mp hle).1]
  let comb : IdealArithmeticFunction K := fun I ↦
    (1 : ℂ) + (c / 2) * w.toIdealArithmeticFunction I +
      (starRingEnd ℂ c / 2) * (unitaryHeckeWeight χ⁻¹ hχ_inv).toIdealArithmeticFunction I
  have ha_eq_normCoeff (n : ℕ) : (a n : ℂ) = normCoeff K comb n := by
    dsimp only [a]
    rw [Complex.ofReal_sum, normCoeff_eq_sum_absNormFiber]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [Complex.ofReal_add, Complex.ofReal_one]
    have hre_conj : ((c * w.val (I : Ideal (𝓞 K))).re : ℂ) =
        (c * w.val (I : Ideal (𝓞 K)) + starRingEnd ℂ (c * w.val (I : Ideal (𝓞 K)))) / 2 := by
      rw [Complex.add_conj]; push_cast; ring
    rw [hre_conj, map_mul, ← hw_inv_eq I]
    simp only [comb, UnitaryIdealWeight.toIdealArithmeticFunction_eq_val,
      MultiplicativeIdealWeight.toIdealArithmeticFunction_apply]
    ring
  let F : ℂ → ℂ := fun s ↦
    dedekindZeta K s + (c / 2) * f s + (starRingEnd ℂ c / 2) * f_inv s
  let G : ℂ → ℂ := fun s ↦
    Gζ s + (c / 2) * f s + (starRingEnd ℂ c / 2) * f_inv s
  have hF : ∀ s : ℂ, 1 < s.re → LSeriesHasSum (fun n ↦ (a n : ℂ)) s (F s) := by
    intro s hs
    have h1_sum := summable_idealTerm_one_iff (K := K).mpr hs
    have h1_has : HasSum (idealTerm K (1 : IdealArithmeticFunction K) s) (dedekindZeta K s) := by
      rw [dedekindZeta_eq_LSeries_normCoeff_one K s, (regroupByNorm K h1_sum.hasSum).LSeries_eq]
      exact h1_sum.hasSum
    have h2_sum := summable_idealTerm_of_unitary_of_one_lt_re w hs
    have h2_has : HasSum (idealTerm K w.toIdealArithmeticFunction s) (f s) := by
      rw [hf_eq hs, (regroupByNorm K h2_sum.hasSum).LSeries_eq]; exact h2_sum.hasSum
    have h3_sum := summable_idealTerm_of_unitary_of_one_lt_re (unitaryHeckeWeight χ⁻¹ hχ_inv) hs
    have h3_has :
        HasSum (idealTerm K (unitaryHeckeWeight χ⁻¹ hχ_inv).toIdealArithmeticFunction s)
          (f_inv s) := by
      rw [hf_inv_eq hs, (regroupByNorm K h3_sum.hasSum).LSeries_eq]; exact h3_sum.hasSum
    have hcomb : HasSum (idealTerm K comb s) (F s) := by
      refine ((h1_has.add (h2_has.mul_left (c / 2))).add
        (h3_has.mul_left (starRingEnd ℂ c / 2))).congr_fun fun I ↦ ?_
      simp only [comb, idealTerm_def, Pi.one_apply]; ring
    have hreg := regroupByNorm K hcomb
    rwa [show (fun n ↦ (a n : ℂ)) = ⇑(normCoeff K comb) from funext ha_eq_normCoeff]
  have hG_cont : ContinuousOn G {s : ℂ | 1 ≤ s.re} := by
    have hsub : {s : ℂ | 1 ≤ s.re} ⊆ {s : ℂ | 0 < s.re} :=
      fun _ (hs : 1 ≤ _) ↦ (zero_lt_one (α := ℝ)).trans_le hs
    exact ((hGζ_diff.continuousOn.mono
        (setOf_one_le_re_subset_setOf_one_sub_one_div_finrank_lt_re K)).add
      (continuousOn_const.mul (hf_an.continuousOn.mono hsub))).add
      (continuousOn_const.mul (hf_inv_an.continuousOn.mono hsub))
  have hGF : ∀ s : ℂ, 1 < s.re →
      G s = F s - (NumberField.dedekindZeta_residue K : ℝ) / (s - 1) := by
    intro s hs; dsimp only [G, F]; rw [hGζ_eq s hs]; ring
  have hwi := LSeries.wienerIkehara (a := a) (F := F) (G := G)
    (κ := NumberField.dedekindZeta_residue K) ha_nonneg hF hG_cont hGF
  have hsum_split (x : ℝ) :
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n) =
        (Nat.card {I : (Ideal (𝓞 K))⁰ // (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ x} : ℝ) +
          (c * TauCeti.idealSummatory K w.toIdealArithmeticFunction x).re := by
    have hre_comb :
        ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n : ℝ) : ℂ) =
          (Nat.card {I : (Ideal (𝓞 K))⁰ // (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ x} : ℂ) +
            (c / 2) * TauCeti.idealSummatory K w.toIdealArithmeticFunction x +
            (starRingEnd ℂ c / 2) *
              TauCeti.idealSummatory K
                (unitaryHeckeWeight χ⁻¹ hχ_inv).toIdealArithmeticFunction x := by
      rw [Complex.ofReal_sum]; simp_rw [ha_eq_normCoeff]
      rw [← idealSummatory_eq_sum_Icc_normCoeff, ← idealSummatory_one_eq_natCard]
      simp only [idealSummatory_apply, comb, Pi.one_apply, Finset.sum_add_distrib, Finset.mul_sum]
    have hconj_sum :
        TauCeti.idealSummatory K (unitaryHeckeWeight χ⁻¹ hχ_inv).toIdealArithmeticFunction x =
          starRingEnd ℂ (TauCeti.idealSummatory K w.toIdealArithmeticFunction x) := by
      rw [idealSummatory_apply, idealSummatory_apply, map_sum]
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      simp only [UnitaryIdealWeight.toIdealArithmeticFunction_eq_val,
        MultiplicativeIdealWeight.toIdealArithmeticFunction_apply, hw_inv_eq I]
    rw [hconj_sum] at hre_comb
    have hre := congrArg Complex.re hre_comb
    have haux (z : ℂ) :
        ((c / 2) * z + (starRingEnd ℂ c / 2) * starRingEnd ℂ z).re = (c * z).re := by
      have hcz : (c / 2) * z + (starRingEnd ℂ c / 2) * starRingEnd ℂ z = ((c * z).re : ℂ) := by
        rw [show (c / 2) * z + (starRingEnd ℂ c / 2) * starRingEnd ℂ z =
            (c * z + starRingEnd ℂ c * starRingEnd ℂ z) / 2 by ring,
          ← map_mul, Complex.add_conj]; push_cast; ring
      rw [hcz, Complex.ofReal_re]
    rw [Complex.ofReal_re, Complex.add_re, Complex.add_re, Complex.natCast_re, add_assoc,
      ← Complex.add_re, haux] at hre
    exact hre
  have hdiff := hwi.sub hcount
  rw [sub_self] at hdiff
  exact hdiff.congr fun x ↦ by rw [hsum_split x]; ring

/-- For a unitary Hecke character `χ` nontrivial on `C_K¹`, the ideal summatory function of
`unitaryHeckeWeight χ hχ` divided by `x` converges to `0`. -/
theorem tendsto_idealSummatory_unitaryHeckeWeight_div_zero
    {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (hntriv : ¬ ∀ c ∈ IdeleClassGroup.normOne K, χ c = 1) :
    Tendsto (fun x : ℝ ↦
        TauCeti.idealSummatory K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction x / (x : ℂ))
      atTop (𝓝 0) := by
  set w := unitaryHeckeWeight χ hχ
  have hnt : ∀ t : ℝ, χ ≠ HeckeCharacter.normPow K (Complex.I * (t : ℂ)) :=
    (nontrivial_on_normOne_iff_forall_ne_normPow hχ).mp hntriv
  have h0_re : Tendsto (fun x : ℝ ↦
      x⁻¹ * (TauCeti.idealSummatory K w.toIdealArithmeticFunction x).re) atTop (𝓝 0) := by
    simpa using tendsto_idealSummatory_re_dir_zero hχ hnt 1 (by simp)
  have h0_im : Tendsto (fun x : ℝ ↦
      x⁻¹ * (TauCeti.idealSummatory K w.toIdealArithmeticFunction x).im) atTop (𝓝 0) := by
    simpa using tendsto_idealSummatory_re_dir_zero hχ hnt (-Complex.I) (by simp)
  have hsum_lim : Tendsto (fun x : ℝ ↦
      |x⁻¹ * (TauCeti.idealSummatory K w.toIdealArithmeticFunction x).re| +
        |x⁻¹ * (TauCeti.idealSummatory K w.toIdealArithmeticFunction x).im|)
      atTop (𝓝 0) := by
    simpa using h0_re.abs.add h0_im.abs
  have h0_norm : Tendsto (fun x : ℝ ↦
      ‖TauCeti.idealSummatory K w.toIdealArithmeticFunction x / (x : ℂ)‖) atTop (𝓝 0) := by
    refine squeeze_zero' (by
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x _; positivity)
      (by
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hx.le]
        have hle := Complex.norm_le_abs_re_add_abs_im
          (TauCeti.idealSummatory K w.toIdealArithmeticFunction x)
        calc ‖TauCeti.idealSummatory K w.toIdealArithmeticFunction x‖ / x
            ≤ (|(TauCeti.idealSummatory K w.toIdealArithmeticFunction x).re| +
                |(TauCeti.idealSummatory K w.toIdealArithmeticFunction x).im|) / x :=
              div_le_div_of_nonneg_right hle hx.le
          _ = |x⁻¹ * (TauCeti.idealSummatory K w.toIdealArithmeticFunction x).re| +
              |x⁻¹ * (TauCeti.idealSummatory K w.toIdealArithmeticFunction x).im| := by
            rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hx)]; ring)
      hsum_lim
  exact tendsto_zero_iff_norm_tendsto_zero.mpr h0_norm

/-- For a unitary Hecke character `χ` nontrivial on `C_K¹`, the ideal summatory function of
`unitaryHeckeWeight χ hχ` is `o(x)` as `x → ∞`. -/
theorem isLittleO_idealSummatory_unitaryHeckeWeight
    {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (hntriv : ¬ ∀ c ∈ IdeleClassGroup.normOne K, χ c = 1) :
    (fun x : ℝ ↦
        TauCeti.idealSummatory K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction x) =o[atTop]
      fun x : ℝ ↦ x := by
  have hnorm : Tendsto (fun x : ℝ ↦
      ‖TauCeti.idealSummatory K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction x‖ / x)
      atTop (𝓝 0) := by
    refine (tendsto_zero_iff_norm_tendsto_zero.mp
      (tendsto_idealSummatory_unitaryHeckeWeight_div_zero hχ hntriv)).congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hx.le]
  exact Asymptotics.isLittleO_norm_left.mp
    ((Asymptotics.isLittleO_iff_tendsto' (by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx h0; linarith)).mpr hnorm)

end HeckeAnalytic
