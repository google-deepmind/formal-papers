/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved. Released under Apache 2.0 license
as described in the file LICENSE. Authors: The PaperLib contributors -/
module

public import PaperLib.NumberTheory.Cyclotomic.PowerSeriesRoot
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.Analysis.Complex.Fuchsian.Arithmetic.Basic
public import TauCeti.Analysis.Complex.Fuchsian.Arithmetic.Meromorphic
public import TauCeti.Analysis.Complex.Fuchsian.Arithmetic.ModularInvariant
public import TauCeti.Analysis.Complex.Fuchsian.Arithmetic.NielsenCore
public import TauCeti.NumberTheory.ModularForms.QExpansion.FunctionField
public import TauCeti.NumberTheory.ModularForms.SiegelFunction.Basic

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.UpperHalfPlane.Exp
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Polynomial.Basic
import TauCeti.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.Complex.IteratedDeriv
import TauCeti.Analysis.Complex.ModularForms.LevelOne.JInputs
import TauCeti.Analysis.Complex.UpperHalfPlane.CuspCoordinate
import TauCeti.Analysis.Complex.UpperHalfPlane.Exp
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Action
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Translation
import TauCeti.Analysis.SpecialFunctions.QPochhammer
import TauCeti.Data.Setoid.Basic
import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
import TauCeti.NumberTheory.Modular.ConjugateTranslation
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Fuchsian
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.Basic
import TauCeti.NumberTheory.ModularForms.LevelOne.FunctionField
import TauCeti.NumberTheory.ModularForms.QExpansion.Basic
import TauCeti.NumberTheory.ModularForms.QExpansion.Laurent
import TauCeti.RingTheory.HahnSeries.Map

/-!
# Analytic `q`-Expansions and Function-Field Descent on `X₁(N)`

This module develops normalized cusp data at `∞` for `X₁(N)`, analytic `q`-expansions of level-`p`
Siegel blocks matching the formal cyclotomic Siegel series, and Galois/Lagrange descent over `ℂ(j)`
to integral power-series relations over rings of integers of number fields.

## Main definitions

* `PaperLib.CongruenceSubgroup.cuspDatumInftyGamma1`: normalized cusp datum at `∞` for `Γ₁(N)`.

## Main results

* `PaperLib.CongruenceSubgroup.exists_const_mul_siegelF_qSeries`,
  `PaperLib.CongruenceSubgroup.exists_const_mul_siegelE_qSeries`: analytic `q`-series matching
  `siegelFSeries` and `siegelEIntSeries`.
* `PaperLib.CongruenceSubgroup.exists_const_laurentQExpansion_siegelEF`: combined Laurent
  `q`-expansion at `∞` on `X₁(p)` of level-`p` Siegel `E`/`F`-products.
* `PaperLib.CongruenceSubgroup.exists_mul_eq_ringOfIntegers_of_stabilizer_Gamma1`: descent of a
  meromorphic function on `X₁(p)` with `K`-rational `q`-expansion to `A * U = B` over `(𝓞 K)⟦X⟧`.

## References

* D. S. Kubert and S. Lang, *Modular Units*, Grundlehren 244, Springer-Verlag, 1981.
* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Princeton, 1971.
-/

public noncomputable section

open Complex hiding Gamma
open CongruenceSubgroup Matrix Matrix.ProjectiveSpecialLinearGroup MulAction OnePoint PaperLib
open Subgroup Filter Topology
open scoped MatrixGroups Real UpperHalfPlane Polynomial

namespace PaperLib.CongruenceSubgroup

/-! ### Normalized Cusp Datum at `∞` for `Γ₁(N)` -/

/-- The normalized cusp datum at `∞` of the effective image of `Γ₁(N)` in `PSL(2, ℝ)`: identity
scaling, width `1`, and the image of `T` as generator of the stabilizer of `∞`. -/
def cuspDatumInftyGamma1 (N : ℕ) : ((Gamma1 N).map sl2zToPSL2R).CuspDatum := by
  let γ : (Gamma1 N).map sl2zToPSL2R := ⟨sl2zToPSL2R ModularGroup.T,
    Subgroup.mem_map_of_mem _ (by simp)⟩
  have hpow (m : ℤ) :
      ((γ ^ m : (Gamma1 N).map sl2zToPSL2R) : PSL(2, ℝ)) = sl2zToPSL2R (ModularGroup.T ^ m) := by
    rw [Subgroup.coe_zpow, map_zpow]
  have hγ : (γ : PSL(2, ℝ)) = upperRightHom (1 : ℝ) := by
    simpa using (hpow 1).trans (TauCeti.UpperHalfPlane.sl2zToPSL2R_T_zpow 1)
  refine ⟨∞, 1, γ, 1, zero_lt_one, le_antisymm ?_ ?_, by simpa using hγ⟩
  · rw [zpowers_le, mem_stabilizer_iff, Subgroup.smul_def, hγ]
    exact upperRightHom_smul_infty 1
  · rintro ⟨_, a, ha, rfl⟩ hg
    have hc : a 1 0 = 0 :=
      (TauCeti.sl2zToPSL2R_smul_infty_eq_infty_iff a).mp (mem_stabilizer_iff.mp hg)
    refine mem_zpowers_iff.mpr ?_
    rcases TauCeti.ModularGroup.eq_T_zpow_or_eq_neg_T_zpow_of_c_eq_zero hc with ha' | ha'
    · have h : sl2zToPSL2R a = sl2zToPSL2R (ModularGroup.T ^ a 0 1) := by conv_lhs => rw [ha']
      exact ⟨a 0 1, Subtype.ext ((hpow (a 0 1)).trans h.symm)⟩
    · have h : sl2zToPSL2R a = sl2zToPSL2R (ModularGroup.T ^ (-a 0 1)) := by
        conv_lhs => rw [ha', sl2zToPSL2R_neg]
      exact ⟨-a 0 1, Subtype.ext ((hpow (-a 0 1)).trans h.symm)⟩

/-- The cusp of the normalized datum of `Γ₁(N)` at `∞` is `∞`. -/
@[simp]
theorem cuspDatumInftyGamma1_cusp (N : ℕ) :
    (cuspDatumInftyGamma1 N).cusp = (∞ : OnePoint ℝ) := (rfl)

/-- The normalized datum of `Γ₁(N)` at `∞` has the identity scaling. -/
@[simp]
theorem cuspDatumInftyGamma1_scaling (N : ℕ) :
    (cuspDatumInftyGamma1 N).scaling = 1 := (rfl)

/-- The cusp `∞` of `Γ₁(N)` has width `1` in the identity scaling. -/
@[simp]
theorem cuspDatumInftyGamma1_width (N : ℕ) :
    (cuspDatumInftyGamma1 N).width = 1 := (rfl)

/-- The stabilizer of `∞` in the effective image of `Γ₁(N)` is generated by the image of `T`. -/
@[simp]
theorem cuspDatumInftyGamma1_generator (N : ℕ) :
    ((cuspDatumInftyGamma1 N).generator : PSL(2, ℝ)) = sl2zToPSL2R ModularGroup.T := (rfl)

/-! ### Analytic `q`-Expansions of Level-`p` Siegel Blocks -/

private lemma hasProdLocallyUniformlyOn_one_sub_const_mul_pow
    {r s : ℕ} (hr : 1 ≤ r) (c : ℂ) :
    HasProdLocallyUniformlyOn (fun (n : ℕ) (q : ℂ) ↦ 1 - c * q ^ (r * n + s))
      (fun q ↦ ∏' n : ℕ, (1 - c * q ^ (r * n + s))) (Metric.ball (0 : ℂ) 1) := by
  simp_rw [sub_eq_add_neg]
  refine hasProdLocallyUniformlyOn_of_forall_compact Metric.isOpen_ball fun K hKU hK ↦ ?_
  obtain ⟨ρ, hρ₀, hρ₁, hρ⟩ : ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ q ∈ K, ‖q‖ ≤ ρ := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, le_rfl, one_pos, by simp⟩
    obtain ⟨q₀, hq₀, hmax⟩ := hK.exists_isMaxOn hne continuousOn_id.norm
    have hq₀' : ‖q₀‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hKU hq₀
    exact ⟨‖q₀‖, norm_nonneg _, hq₀', hmax⟩
  refine ((summable_geometric_of_lt_one (pow_nonneg hρ₀ r)
    (pow_lt_one₀ hρ₀ hρ₁ (by omega))).mul_left (‖c‖ * ρ ^ s)).hasProdUniformlyOn_nat_one_add
    hK (.of_forall fun n q hq ↦ ?_) fun n ↦ by fun_prop
  calc ‖-(c * q ^ (r * n + s))‖
      = ‖c‖ * ‖q‖ ^ (r * n + s) := by simp [norm_pow]
    _ ≤ ‖c‖ * ρ ^ (r * n + s) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hρ q hq) _) (norm_nonneg _)
    _ = ‖c‖ * ρ ^ s * (ρ ^ r) ^ n := by rw [pow_add, pow_mul]; ring

private lemma multipliable_one_sub_const_mul_pow
    {r s : ℕ} (hr : 1 ≤ r) (c : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    Multipliable (fun n : ℕ ↦ 1 - c * q ^ (r * n + s)) :=
  ((hasProdLocallyUniformlyOn_one_sub_const_mul_pow hr c).hasProd
    (by simpa [Metric.mem_ball, dist_zero_right] using hq)).multipliable

private lemma differentiableOn_tprod_one_sub_const_mul_pow
    {r s : ℕ} (hr : 1 ≤ r) (c : ℂ) :
    DifferentiableOn ℂ (fun q ↦ ∏' n : ℕ, (1 - c * q ^ (r * n + s))) (Metric.ball (0 : ℂ) 1) :=
  (hasProdLocallyUniformlyOn_one_sub_const_mul_pow hr c).differentiableOn
    (.of_forall fun t ↦ by
      simpa [Finset.prod_fn] using DifferentiableOn.finsetProd fun _ _ ↦ by fun_prop)
    Metric.isOpen_ball

private lemma hasProdLocallyUniformlyOn_pair_one_sub
    {r s₁ s₂ : ℕ} (hr : 1 ≤ r) (c₁ c₂ : ℂ) :
    HasProdLocallyUniformlyOn
      (fun (n : ℕ) (q : ℂ) ↦ (1 - c₁ * q ^ (r * n + s₁)) * (1 - c₂ * q ^ (r * n + s₂)))
      (fun q ↦ ∏' n : ℕ, (1 - c₁ * q ^ (r * n + s₁)) * (1 - c₂ * q ^ (r * n + s₂)))
      (Metric.ball (0 : ℂ) 1) := by
  have h1 := hasProdLocallyUniformlyOn_one_sub_const_mul_pow (r := r) (s := s₁) hr c₁
  have h2 := hasProdLocallyUniformlyOn_one_sub_const_mul_pow (r := r) (s := s₂) hr c₂
  have hd1 := differentiableOn_tprod_one_sub_const_mul_pow (r := r) (s := s₁) hr c₁
  have hd2 := differentiableOn_tprod_one_sub_const_mul_pow (r := r) (s := s₂) hr c₂
  refine ((h1.mul₀ h2 hd1.continuousOn hd2.continuousOn).congr fun t q _ ↦ ?_).congr_right
    fun q hq ↦ ?_
  · simp [Finset.prod_mul_distrib]
  · have hq' : ‖q‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hq
    exact ((multipliable_one_sub_const_mul_pow hr c₁ hq').tprod_mul
      (multipliable_one_sub_const_mul_pow hr c₂ hq')).symm

private lemma taylor_coeff_eq_of_tendstoLocallyUniformlyOn_poly
    {P : ℕ → ℂ[X]} {f : ℂ → ℂ} {S : PowerSeries ℂ}
    (hconv : TendstoLocallyUniformlyOn (fun M q ↦ (P M).eval q) f atTop (Metric.ball (0 : ℂ) 1))
    (hcoeff : ∀ n : ℕ, ∀ᶠ M in atTop, (P M).coeff n = S.coeff n) :
    AnalyticAt ℂ f 0 ∧
      PowerSeries.mk (fun n ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0) = S := by
  have hdiffP : ∀ M : ℕ, DifferentiableOn ℂ (fun q ↦ (P M).eval q) (Metric.ball (0 : ℂ) 1) :=
    fun M ↦ (P M).differentiable.differentiableOn
  refine ⟨(hconv.differentiableOn (.of_forall hdiffP) Metric.isOpen_ball).analyticAt
    (Metric.ball_mem_nhds 0 zero_lt_one), ?_⟩
  ext n
  rw [PowerSeries.coeff_mk]
  have hderiv : Tendsto (fun M ↦ iteratedDeriv n (fun q ↦ (P M).eval q) 0) atTop
      (𝓝 (iteratedDeriv n f 0)) :=
    (hconv.iteratedDeriv (.of_forall hdiffP) Metric.isOpen_ball n).tendsto_at
      (Metric.mem_ball_self zero_lt_one)
  have hev : (fun M ↦ iteratedDeriv n (fun q ↦ (P M).eval q) 0) =ᶠ[atTop]
      fun _ ↦ (n.factorial : ℂ) * S.coeff n := by
    filter_upwards [hcoeff n] with M hM
    rw [Polynomial.iteratedDeriv_eval_zero, hM]
  rw [tendsto_nhds_unique hderiv (tendsto_const_nhds.congr' hev.symm),
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

private lemma prod_fin_one_sub_mul_exp_eq {p : ℕ} (hp : p ≠ 0) (s : ℂ) :
    ∏ k : Fin p, (1 - s * Complex.exp (2 * Real.pi * Complex.I / p) ^ k.val) = 1 - s ^ p := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / p)
  have hζ : IsPrimitiveRoot ζ p := Complex.isPrimitiveRoot_exp p hp
  have hpoly : (Polynomial.X ^ p - 1 : ℂ[X]) =
      ∏ k ∈ Finset.range p, (Polynomial.X - Polynomial.C (ζ ^ k)) := by
    let P : ℂ[X] := Polynomial.X ^ p - Polynomial.C 1
    let Q : ℂ[X] := ∏ k ∈ Finset.range p, (Polynomial.X - Polynomial.C (ζ ^ k))
    rw [show (Polynomial.X ^ p - 1 : ℂ[X]) = P by simp [P]]
    have hP_deg : P.natDegree = p := Polynomial.natDegree_X_pow_sub_C (1 : ℂ)
    have hQ_deg : Q.natDegree = p := by
      simpa [Q] using Polynomial.natDegree_finsetProd_X_sub_C_eq_card (Finset.range p) (ζ ^ ·)
    have hsub_deg : (P - Q).natDegree < p := by
      by_cases h0 : P - Q = 0
      · simp [h0, Nat.pos_of_ne_zero hp]
      · refine lt_of_le_of_ne (le_trans (Polynomial.natDegree_sub_le P Q)
          (by simp [hP_deg, hQ_deg])) fun hdeg ↦ ?_
        have hlc : (P - Q).coeff p = 0 := by
          rw [Polynomial.coeff_sub, ← hP_deg, ← Polynomial.leadingCoeff,
            (Polynomial.monic_X_pow_sub_C (1 : ℂ) hp).leadingCoeff, hP_deg, ← hQ_deg,
            ← Polynomial.leadingCoeff,
            (Polynomial.monic_prod_X_sub_C (ζ ^ ·) (Finset.range p)).leadingCoeff, sub_self]
        exact Polynomial.leadingCoeff_ne_zero.mpr h0 (by rw [Polynomial.leadingCoeff, hdeg, hlc])
    by_contra hne
    have hsub0 : P - Q ≠ 0 := sub_ne_zero.mpr hne
    let roots : Finset ℂ := (Finset.range p).image (ζ ^ ·)
    have hcard : roots.card = p := by
      rw [Finset.card_image_of_injOn (fun _ ha _ hb hab ↦ hζ.injOn_pow ha hb hab),
        Finset.card_range]
    have hcard_le : roots.card ≤ (P - Q).roots.card :=
      Multiset.card_le_card (Finset.val_le_iff_val_subset.mpr fun x hx ↦ by
        rcases Finset.mem_image.mp (Finset.mem_val.mp hx) with ⟨k, hk, rfl⟩
        rw [Polynomial.mem_roots hsub0, Polynomial.IsRoot, Polynomial.eval_sub, sub_eq_zero]
        have hP0 : P.eval (ζ ^ k) = 0 := by
          simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
            Polynomial.eval_C]
          rw [← pow_mul, mul_comm k p, pow_mul, hζ.pow_eq_one, one_pow, sub_self]
        have hQ0 : Q.eval (ζ ^ k) = 0 := by
          simp only [Q, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
            Polynomial.eval_C]; exact Finset.prod_eq_zero hk (sub_self _)
        rw [hP0, hQ0])
    have := Polynomial.card_roots' (P - Q); omega
  by_cases hs : s = 0
  · subst hs; simp [hp]
  · have hev := congr_arg (Polynomial.eval s⁻¹) hpoly
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_prod, Polynomial.eval_C] at hev
    have hprod : ∏ k : Fin p, (1 - s * ζ ^ k.val) =
        s ^ p * ∏ k ∈ Finset.range p, (s⁻¹ - ζ ^ k) := by
      rw [← Fin.prod_univ_eq_prod_range (fun k ↦ s⁻¹ - ζ ^ k),
        show s ^ p = ∏ _k : Fin p, s by simp, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun k _ ↦ by rw [mul_sub, mul_inv_cancel₀ hs]
    rw [hprod, ← hev, mul_sub, ← mul_pow, mul_inv_cancel₀ hs, one_pow, mul_one]

private lemma prod_fin_one_sub_mul_exp_inv_eq {p : ℕ} (hp : p ≠ 0) (s : ℂ) :
    ∏ k : Fin p, (1 - s * (Complex.exp (2 * Real.pi * Complex.I / p) ^ k.val)⁻¹) = 1 - s ^ p := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / p)
  have hζp : ζ ^ p = 1 := (Complex.isPrimitiveRoot_exp p hp).pow_eq_one
  have hbij : ∏ k : Fin p, (1 - s * (ζ ^ k.val)⁻¹) = ∏ k : Fin p, (1 - s * ζ ^ k.val) := by
    refine Finset.prod_bij
      (fun (k : Fin p) _ ↦ ⟨(p - k.val) % p, Nat.mod_lt _ (Nat.pos_of_ne_zero hp)⟩)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro a _ b _ hab
      have hval : (p - a.val) % p = (p - b.val) % p := congr_arg Fin.val hab
      have ha_lt := a.isLt; have hb_lt := b.isLt; apply Fin.ext
      by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
      · omega
      · rw [ha0, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hval; omega
      · rw [hb0, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hval; omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
    · intro k _
      have hk_lt := k.isLt
      refine ⟨⟨(p - k.val) % p, Nat.mod_lt _
          (Nat.pos_of_ne_zero hp)⟩, Finset.mem_univ _, Fin.ext ?_⟩
      by_cases hk0 : k.val = 0
      · simp [hk0]
      · dsimp only
        have h1 : (p - k.val) % p = p - k.val := Nat.mod_eq_of_lt (by omega)
        rw [h1, Nat.sub_sub_self (le_of_lt hk_lt), Nat.mod_eq_of_lt hk_lt]
    · intro k _
      have hk_lt := k.isLt; congr 2
      by_cases hk0 : k.val = 0
      · simp [hk0]
      · dsimp only; rw [Nat.mod_eq_of_lt (by omega)]
        apply inv_eq_of_mul_eq_one_right
        rw [← pow_add, Nat.add_sub_of_le (le_of_lt hk_lt), hζp]
  rw [hbij, prod_fin_one_sub_mul_exp_eq hp s]

/-- Analytic `q`-expansion of the level-`p` Siegel `F`-block `g_{(0, a/p)}(τ)`: it equals a
nonzero constant times `exp(π i τ / 6)` times a holomorphic infinite product on the open unit disk
whose Taylor series at `0` coincides with `NumberField.Cyclotomic.siegelFSeries p ζ_p a`. -/
theorem exists_const_mul_siegelF_qSeries {p a : ℕ} (ha1 : 1 ≤ a) (hap : a < p) :
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / p)
    let F : ℂ → ℂ := fun q ↦
      ∏' n : ℕ, (1 - ζ ^ a * q ^ (n + 1)) * (1 - ζ ^ (p - a) * q ^ (n + 1))
    ∃ c : ℂ, c ≠ 0 ∧
      (∀ τ : ℍ,
        TauCeti.ModularForm.siegelFunction ![0, (a : ℝ) / p] τ =
          c * Complex.exp (Real.pi * Complex.I * τ / 6) *
            F (Complex.exp (2 * Real.pi * Complex.I * τ))) ∧
      AnalyticAt ℂ F 0 ∧
      PowerSeries.mk (fun n ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n F 0) =
        NumberField.Cyclotomic.siegelFSeries p ζ a := by
  intro ζ F
  have hp0 : p ≠ 0 := by omega
  have hζ : IsPrimitiveRoot ζ p := Complex.isPrimitiveRoot_exp p hp0
  have hζa : Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) / p)) = ζ ^ a := by
    rw [← exp_natCast_mul]; congr 1; ring
  have hζpa : Complex.exp (-(2 * Real.pi * Complex.I * ((a : ℂ) / p))) = ζ ^ (p - a) := by
    rw [Complex.exp_neg, hζa]
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_add, Nat.add_sub_of_le (le_of_lt hap), hζ.pow_eq_one]
  refine ⟨-Complex.exp (-(Real.pi * Complex.I * ((a : ℂ) / p))) * (1 - ζ ^ a), ?_, ?_, ?_⟩
  · refine mul_ne_zero (neg_ne_zero.mpr (Complex.exp_ne_zero _)) (sub_ne_zero.mpr fun h1 ↦ ?_)
    have := Nat.le_of_dvd (by omega) ((hζ.pow_eq_one_iff_dvd a).mp h1.symm)
    omega
  · intro τ
    rw [TauCeti.ModularForm.siegelFunction_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      bernoulliFun_two, zero_pow two_ne_zero, sub_self, zero_add, Complex.ofReal_inv,
      Complex.ofReal_ofNat, Complex.ofReal_zero, zero_mul, zero_add, zero_sub, mul_neg, mul_one,
      Complex.ofReal_div, Complex.ofReal_natCast]
    rw [hζa, hζpa]
    have hprod :
        (∏' n : ℕ, (1 - Complex.exp (2 * Real.pi * Complex.I * τ) ^ (n + 1) * ζ ^ a) *
          (1 - Complex.exp (2 * Real.pi * Complex.I * τ) ^ (n + 1) * ζ ^ (p - a))) =
        F (Complex.exp (2 * Real.pi * Complex.I * τ)) := by congr 1; ext n; ring
    rw [hprod, show (Real.pi : ℂ) * Complex.I * (6 : ℂ)⁻¹ * (τ : ℂ) =
      Real.pi * Complex.I * τ / 6 by ring]
    ring
  · have hpair := hasProdLocallyUniformlyOn_pair_one_sub (r := 1) (s₁ := 1) (s₂ := 1)
      le_rfl (ζ ^ a) (ζ ^ (p - a))
    have hF_eq : F = fun q ↦
        ∏' n : ℕ, (1 - ζ ^ a * q ^ (1 * n + 1)) * (1 - ζ ^ (p - a) * q ^ (1 * n + 1)) := by
      ext q; simp [F]
    have hconv : TendstoLocallyUniformlyOn
        (fun M q ↦ (NumberField.Cyclotomic.siegelFTruncPoly p ζ a M).eval q) F atTop
        (Metric.ball (0 : ℂ) 1) := by
      rw [hF_eq]
      refine hpair.tendstoLocallyUniformlyOn_finsetRange.congr fun M q _ ↦ ?_
      rw [NumberField.Cyclotomic.siegelFTruncPoly_def, Polynomial.eval_prod]
      refine Finset.prod_bij (fun n _ ↦ n + 1)
        (fun n hn ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hn; omega⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun m hm ↦ ⟨m - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hm; omega),
          by have := Finset.mem_Icc.mp hm; omega⟩)
        (fun n _ ↦ by simp [one_mul])
    refine taylor_coeff_eq_of_tendstoLocallyUniformlyOn_poly hconv fun n ↦ ?_
    filter_upwards [Filter.eventually_ge_atTop n] with M hM
    exact (NumberField.Cyclotomic.siegelFSeries_coeff_eq_trunc p ζ a hM).symm

private lemma siegelE_tprod_combine {p a : ℕ} (hp1 : 1 ≤ p) {q : ℂ} (hq : ‖q‖ < 1) :
    ((1 - q ^ a) * (∏' n : ℕ, (1 - q ^ (p * (n + 1) + a)))) *
      (∏' n : ℕ, (1 - q ^ (p * n + (p - a)))) =
      ∏' n : ℕ, (1 - q ^ (p * n + a)) * (1 - q ^ (p * n + (p - a))) := by
  have hm1 : Multipliable (fun n : ℕ ↦ 1 - q ^ (p * n + a)) := by
    simpa only [one_mul] using multipliable_one_sub_const_mul_pow (r := p) (s := a) hp1 (1 : ℂ) hq
  have hm2 : Multipliable (fun n : ℕ ↦ 1 - q ^ (p * n + (p - a))) := by
    simpa only [one_mul] using
      multipliable_one_sub_const_mul_pow (r := p) (s := p - a) hp1 (1 : ℂ) hq
  have hm1' : Multipliable (fun n : ℕ ↦ 1 - q ^ (p * (n + 1) + a)) := by
    simpa only [one_mul, Nat.mul_add, mul_one, add_assoc] using
      multipliable_one_sub_const_mul_pow (r := p) (s := p + a) hp1 (1 : ℂ) hq
  have h1 : (1 - q ^ a) * (∏' n : ℕ, (1 - q ^ (p * (n + 1) + a))) =
      ∏' n : ℕ, (1 - q ^ (p * n + a)) := by
    have hR : Tendsto (fun N : ℕ ↦ (1 - q ^ a) * ∏ n ∈ Finset.range N, (1 - q ^ (p * (n + 1) + a)))
        atTop (𝓝 ((1 - q ^ a) * ∏' n : ℕ, (1 - q ^ (p * (n + 1) + a)))) :=
      tendsto_const_nhds.mul hm1'.hasProd.tendsto_prod_nat
    have hshift : Tendsto (fun N : ℕ ↦ ∏ n ∈ Finset.range (N + 1), (1 - q ^ (p * n + a))) atTop
        (𝓝 (∏' n : ℕ, (1 - q ^ (p * n + a)))) :=
      hm1.hasProd.tendsto_prod_nat.comp (tendsto_add_atTop_nat 1)
    have heq : (fun N : ℕ ↦ (1 - q ^ a) * ∏ n ∈ Finset.range N, (1 - q ^ (p * (n + 1) + a))) =
        fun N : ℕ ↦ ∏ n ∈ Finset.range (N + 1), (1 - q ^ (p * n + a)) := by
      funext N; rw [Finset.prod_range_succ', mul_zero, zero_add, mul_comm]
    exact tendsto_nhds_unique (heq ▸ hR) hshift
  rw [h1]
  exact (hm1.tprod_mul hm2).symm

private lemma siegelE_prod_eq {p a : ℕ} (ha1 : 1 ≤ a) (ha2 : 2 * a < p) (τ : ℍ) :
    (∏ k : Fin p, TauCeti.ModularForm.siegelFunction ![(a : ℝ) / p, (k.val : ℝ) / p] τ) =
      ((-1 : ℂ) ^ p *
        ∏ k : Fin p, Complex.exp (Real.pi * Complex.I * ((k.val : ℝ) / p) * ((a : ℝ) / p - 1))) *
      Complex.exp (p * Real.pi * Complex.I * bernoulliFun 2 ((a : ℝ) / p) * τ) *
      (∏' n : ℕ, (1 - Complex.exp (2 * Real.pi * Complex.I * τ) ^ (p * n + a)) *
        (1 - Complex.exp (2 * Real.pi * Complex.I * τ) ^ (p * n + (p - a)))) := by
  have hp0 : p ≠ 0 := by omega
  have hp1 : 1 ≤ p := by omega
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / p)
  let q : ℂ := Complex.exp (2 * Real.pi * Complex.I * τ)
  let s : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((a : ℝ) / p * τ))
  have hq_lt : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
  have hq_ne : q ≠ 0 := Complex.exp_ne_zero _
  have hsp : s ^ p = q ^ a := by
    simp only [s, q, ← exp_natCast_mul]; congr 1; push_cast
    have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp0
    field_simp [hpC]
  have hw : ∀ k : Fin p,
      Complex.exp (2 * Real.pi * Complex.I * (((a : ℝ) / p : ℝ) * (τ : ℂ) +
          ((k.val : ℝ) / p : ℝ))) =
        s * ζ ^ k.val := fun k ↦ by
    simp only [s, ζ, ← exp_natCast_mul, ← Complex.exp_add]; congr 1; push_cast; ring
  have hstep : ∀ k : Fin p,
      TauCeti.ModularForm.siegelFunction ![(a : ℝ) / p, (k.val : ℝ) / p] τ =
        ((-1 : ℂ) * Complex.exp (Real.pi * Complex.I * ((k.val : ℝ) / p) * ((a : ℝ) / p - 1))) *
          Complex.exp (Real.pi * Complex.I * bernoulliFun 2 ((a : ℝ) / p) * τ) *
          (1 - s * ζ ^ k.val) *
          (∏' n : ℕ, (1 - q ^ (n + 1) * (s * ζ ^ k.val))) *
          (∏' n : ℕ, (1 - q ^ (n + 1) * (s⁻¹ * (ζ ^ k.val)⁻¹))) := fun k ↦ by
    rw [TauCeti.ModularForm.siegelFunction_eq_mul_tprod_mul_tprod _ τ.im_pos]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [Complex.exp_neg, hw k, mul_inv]; push_cast; ring
  simp_rw [hstep, Finset.prod_mul_distrib]
  have hneg : (∏ _k : Fin p, (-1 : ℂ)) = (-1 : ℂ) ^ p := by simp
  have hexp : ∏ _k : Fin p, Complex.exp (Real.pi * Complex.I * bernoulliFun 2 ((a : ℝ) / p) * τ) =
      Complex.exp (p * Real.pi * Complex.I * bernoulliFun 2 ((a : ℝ) / p) * τ) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← exp_natCast_mul]; congr 1; ring
  have hfac1 : ∏ k : Fin p, (1 - s * ζ ^ k.val) = 1 - q ^ a := by
    rw [prod_fin_one_sub_mul_exp_eq hp0 s, hsp]
  have hfac2 : ∏ k : Fin p, (∏' n : ℕ, (1 - q ^ (n + 1) * (s * ζ ^ k.val))) =
      ∏' n : ℕ, (1 - q ^ (p * (n + 1) + a)) := by
    rw [← Multipliable.tprod_finsetProd
      (fun k _ ↦ TauCeti.multipliable_one_sub_pow_mul hq_lt _)]
    refine tprod_congr fun n ↦ ?_
    have hcomm : ∏ k : Fin p, (1 - q ^ (n + 1) * (s * ζ ^ k.val)) =
        ∏ k : Fin p, (1 - (q ^ (n + 1) * s) * ζ ^ k.val) :=
      Finset.prod_congr rfl fun k _ ↦ by ring
    rw [hcomm, prod_fin_one_sub_mul_exp_eq hp0, mul_pow, ← pow_mul, hsp, ← pow_add,
      mul_comm (n + 1) p]
  have hfac3 : ∏ k : Fin p, (∏' n : ℕ, (1 - q ^ (n + 1) * (s⁻¹ * (ζ ^ k.val)⁻¹))) =
      ∏' n : ℕ, (1 - q ^ (p * n + (p - a))) := by
    rw [← Multipliable.tprod_finsetProd
      (fun k _ ↦ TauCeti.multipliable_one_sub_pow_mul hq_lt _)]
    refine tprod_congr fun n ↦ ?_
    have hcomm : ∏ k : Fin p, (1 - q ^ (n + 1) * (s⁻¹ * (ζ ^ k.val)⁻¹)) =
        ∏ k : Fin p, (1 - (q ^ (n + 1) * s⁻¹) * (ζ ^ k.val)⁻¹) :=
      Finset.prod_congr rfl fun k _ ↦ by ring
    rw [hcomm, prod_fin_one_sub_mul_exp_inv_eq hp0, mul_pow, inv_pow, hsp, ← pow_mul,
      mul_comm (n + 1) p]
    congr 1
    have hexp_eq : p * (n + 1) = (p * n + (p - a)) + a := by rw [Nat.mul_succ]; omega
    rw [hexp_eq, pow_add, mul_inv_cancel_right₀ (pow_ne_zero a hq_ne)]
  rw [hneg, hexp, hfac1, hfac2, hfac3]
  set C₀ : ℂ := (-1 : ℂ) ^ p *
    ∏ k : Fin p, Complex.exp (Real.pi * Complex.I * ((k.val : ℝ) / p) * ((a : ℝ) / p - 1))
  set E₀ : ℂ := Complex.exp (p * Real.pi * Complex.I * bernoulliFun 2 ((a : ℝ) / p) * τ)
  set P1 : ℂ := ∏' n : ℕ, (1 - q ^ (p * (n + 1) + a))
  set P2 : ℂ := ∏' n : ℕ, (1 - q ^ (p * n + (p - a)))
  calc C₀ * E₀ * (1 - q ^ a) * P1 * P2 = C₀ * E₀ * (((1 - q ^ a) * P1) * P2) := by ring
    _ = _ := by rw [siegelE_tprod_combine hp1 hq_lt]

/-- Analytic `q`-expansion of the level-`p` Siegel `E`-block `∏_{k < p} g_{(a/p, k/p)}(τ)`: it
equals a nonzero constant times `exp(p π i B₂(a/p) τ)` times a holomorphic infinite product on the
open unit disk whose Taylor series at `0` coincides with
`(NumberField.Cyclotomic.siegelEIntSeries p a).map (Int.castRingHom ℂ)`. -/
theorem exists_const_mul_siegelE_qSeries {p a : ℕ} (ha1 : 1 ≤ a) (ha2 : 2 * a < p) :
    let E : ℂ → ℂ := fun q ↦
      ∏' n : ℕ, (1 - q ^ (p * n + a)) * (1 - q ^ (p * n + (p - a)))
    ∃ c : ℂ, c ≠ 0 ∧
      (∀ τ : ℍ,
        (∏ k : Fin p,
            TauCeti.ModularForm.siegelFunction ![(a : ℝ) / p, (k.val : ℝ) / p] τ) =
          c * Complex.exp (p * Real.pi * Complex.I * bernoulliFun 2 ((a : ℝ) / p) * τ) *
            E (Complex.exp (2 * Real.pi * Complex.I * τ))) ∧
      AnalyticAt ℂ E 0 ∧
      PowerSeries.mk (fun n ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n E 0) =
        (NumberField.Cyclotomic.siegelEIntSeries p a).map (Int.castRingHom ℂ) := by
  intro E
  have hp0 : p ≠ 0 := by omega
  have hp1 : 1 ≤ p := by omega
  let c : ℂ := (-1 : ℂ) ^ p *
    ∏ k : Fin p, Complex.exp (Real.pi * Complex.I * ((k.val : ℝ) / p) * ((a : ℝ) / p - 1))
  refine ⟨c, mul_ne_zero (pow_ne_zero p (neg_ne_zero.mpr one_ne_zero))
    (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Complex.exp_ne_zero _),
    fun τ ↦ siegelE_prod_eq ha1 ha2 τ, ?_⟩
  have hpair := hasProdLocallyUniformlyOn_pair_one_sub (r := p) (s₁ := a) (s₂ := p - a)
    hp1 (1 : ℂ) (1 : ℂ)
  have hE_eq : E = fun q ↦
      ∏' n : ℕ, (1 - 1 * q ^ (p * n + a)) * (1 - 1 * q ^ (p * n + (p - a))) := by
    ext q; simp [E]
  have hconv : TendstoLocallyUniformlyOn
      (fun M q ↦ ((NumberField.Cyclotomic.siegelETruncPoly p a (p * M)).map
        (Int.castRingHom ℂ)).eval q) E atTop (Metric.ball (0 : ℂ) 1) := by
    rw [hE_eq]
    refine hpair.tendstoLocallyUniformlyOn_finsetRange.congr fun M q _ ↦ ?_
    rw [NumberField.Cyclotomic.siegelETruncPoly_def, Polynomial.map_prod, Polynomial.eval_prod]
    have hsplit : (Finset.Icc 1 (p * M)).filter (fun m ↦ m % p = a ∨ m % p = p - a) =
        (Finset.range M).image (fun n ↦ p * n + a) ∪
          (Finset.range M).image (fun n ↦ p * n + (p - a)) := by
      ext m; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_image,
        Finset.mem_range]
      constructor
      · rintro ⟨⟨hm1, hmM⟩, hmod | hmod⟩
        · refine Or.inl ⟨m / p, ?_, by rw [← hmod]; exact Nat.div_add_mod m p⟩
          have hdiv := Nat.div_add_mod m p
          have hlt : p * (m / p) < p * M := by omega
          exact lt_of_mul_lt_mul_left hlt (Nat.zero_le p)
        · refine Or.inr ⟨m / p, ?_, by rw [← hmod]; exact Nat.div_add_mod m p⟩
          have hdiv := Nat.div_add_mod m p
          have hlt : p * (m / p) < p * M := by omega
          exact lt_of_mul_lt_mul_left hlt (Nat.zero_le p)
      · rintro (⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩)
        · refine ⟨⟨by omega, ?_⟩, Or.inl (by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)])⟩
          have hle : p * (n + 1) ≤ p * M := Nat.mul_le_mul_left p hn
          rw [Nat.mul_succ] at hle; omega
        · refine ⟨⟨by omega, ?_⟩, Or.inr (by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)])⟩
          have hle : p * (n + 1) ≤ p * M := Nat.mul_le_mul_left p hn
          rw [Nat.mul_succ] at hle; omega
    have hdisj : Disjoint ((Finset.range M).image (fun n ↦ p * n + a))
        ((Finset.range M).image (fun n ↦ p * n + (p - a))) := by
      rw [Finset.disjoint_left]; intro m hm1 hm2
      rcases Finset.mem_image.mp hm1 with ⟨n₁, _, rfl⟩
      rcases Finset.mem_image.mp hm2 with ⟨n₂, _, heq⟩
      have hmod := congr_arg (· % p) heq
      rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at hmod; omega
    rw [hsplit, Finset.prod_union hdisj,
      Finset.prod_image (fun _ _ _ _ h ↦ mul_left_cancel₀ hp0 (by omega)),
      Finset.prod_image (fun _ _ _ _ h ↦ mul_left_cancel₀ hp0 (by omega)),
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun n _ ↦ by simp
  refine taylor_coeff_eq_of_tendstoLocallyUniformlyOn_poly hconv fun n ↦ ?_
  filter_upwards [Filter.eventually_ge_atTop n] with M hM
  rw [Polynomial.coeff_map, PowerSeries.coeff_map,
    NumberField.Cyclotomic.siegelEIntSeries_coeff_eq_trunc
      (le_trans hM (Nat.le_mul_of_pos_left M (Nat.pos_of_ne_zero hp0)))]

private lemma cuspFunction_comp_qParam_eventuallyEq {h : ℂ → ℂ} (hh : AnalyticAt ℂ h 0) :
    UpperHalfPlane.cuspFunction 1 (fun τ : ℍ ↦ h (Function.Periodic.qParam 1 τ)) =ᶠ[𝓝 0] h := by
  have hq : UpperHalfPlane.cuspFunction 1 (fun τ : ℍ ↦ Function.Periodic.qParam 1 τ) =ᶠ[𝓝[≠] 0]
      id := by
    filter_upwards [TauCeti.UpperHalfPlane.cuspFunction_qParam_pow_mul_eventuallyEq one_pos 1
      (1 : ℍ → ℂ)] with q hq
    simpa [TauCeti.UpperHalfPlane.cuspFunction_one] using hq
  refine TauCeti.UpperHalfPlane.cuspFunction_eventuallyEq_nhds_of_continuousAt ?_ hh.continuousAt
  filter_upwards [TauCeti.UpperHalfPlane.cuspFunction_map_eventuallyEq (h := 1) h
    (fun τ : ℍ ↦ Function.Periodic.qParam 1 τ), hq] with q h1 h2
  rw [h1, h2]; rfl

private lemma laurentQExpansion_comp_qParam_of_analyticAt {h : ℂ → ℂ} (hh : AnalyticAt ℂ h 0) :
    TauCeti.UpperHalfPlane.laurentQExpansion 1 (fun τ : ℍ ↦ h (Function.Periodic.qParam 1 τ)) =
      (PowerSeries.mk (fun n ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n h 0) : LaurentSeries ℂ) := by
  have hcf := cuspFunction_comp_qParam_eventuallyEq hh
  rw [TauCeti.UpperHalfPlane.laurentQExpansion_of_analyticAt (hh.congr hcf.symm)]
  congr 1; ext n
  rw [UpperHalfPlane.qExpansion_coeff, PowerSeries.coeff_mk, hcf.iteratedDeriv_eq n]

private lemma meromorphicAt_cuspFunction_zpow {f : ℍ → ℂ}
    (hf : _root_.MeromorphicAt (UpperHalfPlane.cuspFunction 1 f) 0) (k : ℤ) :
    _root_.MeromorphicAt (UpperHalfPlane.cuspFunction 1 (fun τ ↦ f τ ^ k)) 0 := by
  cases k with
  | ofNat n => exact TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_pow hf n
  | negSucc n =>
    rw [show (fun τ ↦ f τ ^ Int.negSucc n) = (f ^ (n + 1))⁻¹ by ext τ; simp [zpow_negSucc]]
    exact TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_inv
      (TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_pow hf (n + 1))

private lemma laurentQExpansion_zpow {f : ℍ → ℂ}
    (hf : _root_.MeromorphicAt (UpperHalfPlane.cuspFunction 1 f) 0) (k : ℤ) :
    TauCeti.UpperHalfPlane.laurentQExpansion 1 (fun τ ↦ f τ ^ k) =
      TauCeti.UpperHalfPlane.laurentQExpansion 1 f ^ k := by
  cases k with
  | ofNat n => exact TauCeti.UpperHalfPlane.laurentQExpansion_pow hf n
  | negSucc n =>
    rw [show (fun τ ↦ f τ ^ Int.negSucc n) = (f ^ (n + 1))⁻¹ by ext τ; simp [zpow_negSucc],
      zpow_negSucc]
    exact (TauCeti.UpperHalfPlane.laurentQExpansion_inv
        (TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_pow hf (n + 1))).trans
      (congr_arg Inv.inv (TauCeti.UpperHalfPlane.laurentQExpansion_pow hf (n + 1)))

private lemma meromorphicAt_cuspFunction_finsetProd {ι : Type*} (s : Finset ι) (f : ι → ℍ → ℂ)
    (hf : ∀ i ∈ s, _root_.MeromorphicAt (UpperHalfPlane.cuspFunction 1 (f i)) 0) :
    _root_.MeromorphicAt (UpperHalfPlane.cuspFunction 1 (fun τ ↦ ∏ i ∈ s, f i τ)) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.prod_empty] using
      TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_const (h := 1) (1 : ℂ)
  | insert a s ha ih =>
    rw [show (fun τ ↦ ∏ i ∈ insert a s, f i τ) = f a * (fun τ ↦ ∏ i ∈ s, f i τ) by
      ext τ; simp [Finset.prod_insert ha]]
    exact TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_mul
      (hf a (Finset.mem_insert_self a s)) (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma laurentQExpansion_finsetProd {ι : Type*} (s : Finset ι) (f : ι → ℍ → ℂ)
    (hf : ∀ i ∈ s, _root_.MeromorphicAt (UpperHalfPlane.cuspFunction 1 (f i)) 0) :
    TauCeti.UpperHalfPlane.laurentQExpansion 1 (fun τ ↦ ∏ i ∈ s, f i τ) =
      ∏ i ∈ s, TauCeti.UpperHalfPlane.laurentQExpansion 1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact TauCeti.UpperHalfPlane.laurentQExpansion_one 1
  | insert a s ha ih =>
    rw [show (fun τ ↦ ∏ i ∈ insert a s, f i τ) = f a * (fun τ ↦ ∏ i ∈ s, f i τ) by
      ext τ; simp [Finset.prod_insert ha], Finset.prod_insert ha,
      TauCeti.UpperHalfPlane.laurentQExpansion_mul (hf a (Finset.mem_insert_self a s))
        (meromorphicAt_cuspFunction_finsetProd s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma exists_int_of_T_invariant {p : ℕ}
    {F : TauCeti.RiemannSurface.MeromorphicFunction
      ((Gamma1 p).map sl2zToPSL2R).CompactifiedQuotient}
    {C : ℂ} (hC0 : C ≠ 0) {α : ℝ} {G : ℂ → ℂ} (hG_an : AnalyticAt ℂ G 0) (hG0 : G 0 = 1)
    (hval : ∀ τ : ℍ,
      F.finitePart (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk _ τ)) =
        C * Complex.exp (2 * Real.pi * Complex.I * α * τ) * G (Function.Periodic.qParam 1 τ)) :
    ∃ d : ℤ, α = (d : ℝ) := by
  have hq_tendsto : Tendsto (fun τ : ℍ ↦ Function.Periodic.qParam 1 τ)
      UpperHalfPlane.atImInfty (𝓝 0) :=
    (TauCeti.UpperHalfPlane.tendsto_qParam_atImInfty one_pos).mono_right nhdsWithin_le_nhds
  have hG_ev : ∀ᶠ τ : ℍ in UpperHalfPlane.atImInfty, G (Function.Periodic.qParam 1 τ) ≠ 0 :=
    hq_tendsto.eventually (hG_an.continuousAt.eventually_ne (by rw [hG0]; exact one_ne_zero))
  obtain ⟨τ₀, hτ₀⟩ := hG_ev.exists
  have hT_mem : sl2zToPSL2R ModularGroup.T ∈ (Gamma1 p).map sl2zToPSL2R :=
    Subgroup.mem_map_of_mem _ (by simp)
  have hinv : F.finitePart (Subgroup.CompactifiedQuotient.ofQuotient
        (Quotient.mk _ (ModularGroup.T • τ₀))) =
      F.finitePart (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk _ τ₀)) := by
    congr 2; apply Quotient.sound
    exact MulAction.orbitRel_apply.mpr ⟨⟨sl2zToPSL2R ModularGroup.T, hT_mem⟩,
      UpperHalfPlane.sl2zToPSL2R_smul ModularGroup.T τ₀⟩
  rw [hval, hval] at hinv
  have hTτ : ((ModularGroup.T • τ₀ : ℍ) : ℂ) = (τ₀ : ℂ) + 1 := by
    have h1 := congr_arg UpperHalfPlane.coe (UpperHalfPlane.modular_T_smul τ₀)
    simpa [UpperHalfPlane.coe_vadd, add_comm] using h1
  have hqT : Function.Periodic.qParam 1 (ModularGroup.T • τ₀ : ℍ) =
      Function.Periodic.qParam 1 τ₀ := by
    rw [Function.Periodic.qParam, Function.Periodic.qParam, hTτ, Complex.ofReal_one, div_one,
      div_one, mul_add, mul_one, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  rw [hqT, hTτ, mul_add, mul_one, Complex.exp_add] at hinv
  have hexp1 : Complex.exp (2 * Real.pi * Complex.I * α) = 1 := by
    have hfac : (C * Complex.exp (2 * Real.pi * Complex.I * α * τ₀) *
          G (Function.Periodic.qParam 1 τ₀)) * Complex.exp (2 * Real.pi * Complex.I * α) =
        (C * Complex.exp (2 * Real.pi * Complex.I * α * τ₀) *
          G (Function.Periodic.qParam 1 τ₀)) * 1 := by
      linear_combination hinv
    exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hC0 (Complex.exp_ne_zero _)) hτ₀) hfac
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hexp1
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  exact ⟨n, by exact_mod_cast (mul_left_cancel₀ h2pi (by linear_combination hn) : (α : ℂ) =
    (n : ℂ))⟩

/-- Combined Laurent `q`-expansion at `∞` on `X₁(p)` of any meromorphic function whose values on
`ℍ` equal a product of integer powers of the level-`p` Siegel `E`-blocks and `F`-blocks. -/
theorem exists_const_laurentQExpansion_siegelEF
    {p : ℕ} (e f : Fin ((p - 1) / 2) → ℤ)
    (F : TauCeti.RiemannSurface.MeromorphicFunction
      ((Gamma1 p).map sl2zToPSL2R).CompactifiedQuotient)
    (hF : ∀ τ : ℍ,
      F (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk _ τ)) =
        (((∏ a : Fin ((p - 1) / 2),
            (∏ k : Fin p,
              TauCeti.ModularForm.siegelFunction
                ![(a.val + 1 : ℝ) / p, (k.val : ℝ) / p] τ) ^ e a) *
          (∏ a : Fin ((p - 1) / 2),
            TauCeti.ModularForm.siegelFunction
              ![0, (a.val + 1 : ℝ) / p] τ ^ f a) : ℂ) : OnePoint ℂ)) :
    ∃ (c : ℂ) (d : ℤ), c ≠ 0 ∧
      Subgroup.CompactifiedQuotient.laurentQExpansion (cuspDatumInftyGamma1 p) F =
        HahnSeries.single d c *
          ((∏ a : Fin ((p - 1) / 2),
              (((NumberField.Cyclotomic.siegelEIntSeries p (a.val + 1)).map
                (Int.castRingHom ℂ) : LaurentSeries ℂ) ^ e a)) *
           (∏ a : Fin ((p - 1) / 2),
              ((NumberField.Cyclotomic.siegelFSeries p
                (Complex.exp (2 * Real.pi * Complex.I / p)) (a.val + 1) :
                  LaurentSeries ℂ) ^ f a))) := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / p)
  let E_an : Fin ((p - 1) / 2) → ℂ → ℂ := fun a q ↦
    ∏' n : ℕ, (1 - q ^ (p * n + (a.val + 1))) * (1 - q ^ (p * n + (p - (a.val + 1))))
  let F_an : Fin ((p - 1) / 2) → ℂ → ℂ := fun a q ↦
    ∏' n : ℕ, (1 - ζ ^ (a.val + 1) * q ^ (n + 1)) * (1 - ζ ^ (p - (a.val + 1)) * q ^ (n + 1))
  choose cE hcE0 hE_val hE_an hE_ser using fun a : Fin ((p - 1) / 2) ↦
    exists_const_mul_siegelE_qSeries (p := p) (a := a.val + 1) (Nat.succ_pos _)
      (by have := a.isLt; omega)
  choose cF hcF0 hF_val hF_an hF_ser using fun a : Fin ((p - 1) / 2) ↦
    exists_const_mul_siegelF_qSeries (p := p) (a := a.val + 1) (Nat.succ_pos _)
      (by have := a.isLt; omega)
  let C : ℂ := (∏ a : Fin ((p - 1) / 2), cE a ^ e a) * (∏ a : Fin ((p - 1) / 2), cF a ^ f a)
  have hC0 : C ≠ 0 := mul_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun a _ ↦ zpow_ne_zero _ (hcE0 a))
    (Finset.prod_ne_zero_iff.mpr fun a _ ↦ zpow_ne_zero _ (hcF0 a))
  let α : ℝ :=
    (∑ a : Fin ((p - 1) / 2), (e a : ℝ) * (p * bernoulliFun 2 ((a.val + 1 : ℝ) / p) / 2)) +
      (∑ a : Fin ((p - 1) / 2), (f a : ℝ) * (1 / 12))
  let G : ℂ → ℂ := fun q ↦
    (∏ a : Fin ((p - 1) / 2), E_an a q ^ e a) * (∏ a : Fin ((p - 1) / 2), F_an a q ^ f a)
  have hval : ∀ τ : ℍ,
      F.finitePart (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk _ τ)) =
        C * Complex.exp (2 * Real.pi * Complex.I * α * τ) * G (Function.Periodic.qParam 1 τ) := by
    intro τ
    rw [TauCeti.RiemannSurface.MeromorphicFunction.finitePart_def, hF τ, OnePoint.affineChart_coe]
    have hqeq : Complex.exp (2 * Real.pi * Complex.I * τ) = Function.Periodic.qParam 1 τ := by
      rw [Function.Periodic.qParam, Complex.ofReal_one, div_one]
    have hE' : ∀ a : Fin ((p - 1) / 2),
        (∏ k : Fin p,
            TauCeti.ModularForm.siegelFunction ![(a.val + 1 : ℝ) / p, (k.val : ℝ) / p] τ) =
          cE a * Complex.exp (p * Real.pi * Complex.I * bernoulliFun 2 ((a.val + 1 : ℝ) / p) * τ) *
            E_an a (Function.Periodic.qParam 1 τ) := fun a ↦ by
      simpa only [Nat.cast_add, Nat.cast_one, hqeq] using hE_val a τ
    have hF' : ∀ a : Fin ((p - 1) / 2),
        TauCeti.ModularForm.siegelFunction ![0, (a.val + 1 : ℝ) / p] τ =
          cF a * Complex.exp (Real.pi * Complex.I * τ / 6) *
            F_an a (Function.Periodic.qParam 1 τ) := fun a ↦ by
      simpa only [Nat.cast_add, Nat.cast_one, hqeq] using hF_val a τ
    simp_rw [hE', hF', mul_zpow, Finset.prod_mul_distrib, ← exp_intCast_mul, ← Complex.exp_sum]
    have hexp_add :
        Complex.exp (∑ a : Fin ((p - 1) / 2),
            (e a : ℂ) * (p * Real.pi * Complex.I * bernoulliFun 2 ((a.val + 1 : ℝ) / p) * τ)) *
          Complex.exp (∑ a : Fin ((p - 1) / 2), (f a : ℂ) * (Real.pi * Complex.I * τ / 6)) =
          Complex.exp (2 * Real.pi * Complex.I * α * τ) := by
      rw [← Complex.exp_add]; congr 1
      simp only [α, Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul,
        Complex.ofReal_intCast, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_one,
        Complex.ofReal_ofNat, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
      congr 1 <;> refine Finset.sum_congr rfl fun a _ ↦ by ring
    simp only [C, G]
    calc
      _ = ((∏ a, cE a ^ e a) * (∏ a, cF a ^ f a)) *
            (Complex.exp (∑ a,
                (e a : ℂ) * (p * Real.pi * Complex.I * bernoulliFun 2 ((a.val + 1 : ℝ) / p) * τ)) *
              Complex.exp (∑ a, (f a : ℂ) * (Real.pi * Complex.I * τ / 6))) *
            ((∏ a, E_an a (Function.Periodic.qParam 1 τ) ^ e a) *
              (∏ a, F_an a (Function.Periodic.qParam 1 τ) ^ f a)) := by ring
      _ = _ := by rw [hexp_add]
  have hE0 : ∀ a, E_an a 0 = 1 := fun a ↦ by
    have h0 := congr_arg (fun s : PowerSeries ℂ ↦ s.coeff 0) (hE_ser a)
    rw [PowerSeries.coeff_mk, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul,
      iteratedDeriv_zero, PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff,
      NumberField.Cyclotomic.siegelEIntSeries_constantCoeff, map_one] at h0
    exact h0
  have hF0 : ∀ a, F_an a 0 = 1 := fun a ↦ by
    have h0 := congr_arg (fun s : PowerSeries ℂ ↦ s.coeff 0) (hF_ser a)
    rw [PowerSeries.coeff_mk, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul,
      iteratedDeriv_zero, PowerSeries.coeff_zero_eq_constantCoeff,
      NumberField.Cyclotomic.siegelFSeries_constantCoeff] at h0
    exact h0
  have hG_an : AnalyticAt ℂ G 0 := by
    have hzpow : ∀ {h : ℂ → ℂ}, AnalyticAt ℂ h 0 → h 0 = 1 → ∀ k : ℤ,
        AnalyticAt ℂ (fun q ↦ h q ^ k) 0 := fun {h} hh h0 k ↦ by
      cases k with
      | ofNat n =>
        change AnalyticAt ℂ (h ^ n) 0
        exact hh.pow n
      | negSucc n =>
        have heq : (fun q ↦ h q ^ Int.negSucc n) = (h ^ (n + 1))⁻¹ := by
          ext q; simp [zpow_negSucc]
        rw [heq]
        exact (hh.pow (n + 1)).inv (by simp [Pi.pow_apply, h0])
    exact (Finset.analyticAt_fun_prod Finset.univ fun a _ ↦ hzpow (hE_an a) (hE0 a) (e a)).mul
      (Finset.analyticAt_fun_prod Finset.univ fun a _ ↦ hzpow (hF_an a) (hF0 a) (f a))
  have hG0 : G 0 = 1 := by
    simp only [G, hE0, hF0, _root_.one_zpow, Finset.prod_const_one, mul_one]
  obtain ⟨d, hd⟩ := exists_int_of_T_invariant hC0 hG_an hG0 hval
  refine ⟨C, d, hC0, ?_⟩
  rw [Subgroup.CompactifiedQuotient.laurentQExpansion_apply, cuspDatumInftyGamma1_width,
    cuspDatumInftyGamma1_scaling, inv_one]
  simp only [one_smul]
  have hfun : (fun z : ℍ ↦
        F.finitePart (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk _ z))) =
      ((fun _ : ℍ ↦ C) * (fun z : ℍ ↦ Function.Periodic.qParam 1 z ^ d)) *
        ((fun z : ℍ ↦ ∏ a : Fin ((p - 1) / 2), E_an a (Function.Periodic.qParam 1 z) ^ e a) *
          (fun z : ℍ ↦ ∏ a : Fin ((p - 1) / 2), F_an a (Function.Periodic.qParam 1 z) ^ f a)) := by
    ext τ; rw [hval τ, hd]
    change _ = C * Function.Periodic.qParam 1 τ ^ d * G (Function.Periodic.qParam 1 τ)
    congr 2; rw [Function.Periodic.qParam, Complex.ofReal_one, div_one, ← exp_intCast_mul]
    congr 1; push_cast; ring
  have hmero_q := meromorphicAt_cuspFunction_zpow
    (TauCeti.UpperHalfPlane.analyticAt_cuspFunction_qParam 1).meromorphicAt d
  have hmero_C := TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_const (h := 1) C
  have hmero_E0 : ∀ a : Fin ((p - 1) / 2), _root_.MeromorphicAt (UpperHalfPlane.cuspFunction 1
      (fun z : ℍ ↦ E_an a (Function.Periodic.qParam 1 z))) 0 := fun a ↦
    ((hE_an a).congr (cuspFunction_comp_qParam_eventuallyEq (hE_an a)).symm).meromorphicAt
  have hmero_F0 : ∀ a : Fin ((p - 1) / 2), _root_.MeromorphicAt (UpperHalfPlane.cuspFunction 1
      (fun z : ℍ ↦ F_an a (Function.Periodic.qParam 1 z))) 0 := fun a ↦
    ((hF_an a).congr (cuspFunction_comp_qParam_eventuallyEq (hF_an a)).symm).meromorphicAt
  have hmero_E : ∀ a : Fin ((p - 1) / 2), _root_.MeromorphicAt (UpperHalfPlane.cuspFunction 1
      (fun z : ℍ ↦ E_an a (Function.Periodic.qParam 1 z) ^ e a)) 0 := fun a ↦
    meromorphicAt_cuspFunction_zpow (hmero_E0 a) (e a)
  have hmero_F : ∀ a : Fin ((p - 1) / 2), _root_.MeromorphicAt (UpperHalfPlane.cuspFunction 1
      (fun z : ℍ ↦ F_an a (Function.Periodic.qParam 1 z) ^ f a)) 0 := fun a ↦
    meromorphicAt_cuspFunction_zpow (hmero_F0 a) (f a)
  have hmero_Ep := meromorphicAt_cuspFunction_finsetProd Finset.univ _ fun a _ ↦ hmero_E a
  have hmero_Fp := meromorphicAt_cuspFunction_finsetProd Finset.univ _ fun a _ ↦ hmero_F a
  rw [hfun,
    TauCeti.UpperHalfPlane.laurentQExpansion_mul
      (TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_mul hmero_C hmero_q)
      (TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_mul hmero_Ep hmero_Fp),
    TauCeti.UpperHalfPlane.laurentQExpansion_mul hmero_C hmero_q,
    TauCeti.UpperHalfPlane.laurentQExpansion_mul hmero_Ep hmero_Fp,
    TauCeti.UpperHalfPlane.laurentQExpansion_const 1 C,
    laurentQExpansion_zpow
      (TauCeti.UpperHalfPlane.analyticAt_cuspFunction_qParam 1).meromorphicAt d,
    TauCeti.UpperHalfPlane.laurentQExpansion_of_analyticAt
      (TauCeti.UpperHalfPlane.analyticAt_cuspFunction_qParam 1),
    TauCeti.UpperHalfPlane.qExpansion_qParam one_pos,
    laurentQExpansion_finsetProd Finset.univ _ fun a _ ↦ hmero_E a,
    laurentQExpansion_finsetProd Finset.univ _ fun a _ ↦ hmero_F a]
  rw [show HahnSeries.C C * ((PowerSeries.X : PowerSeries ℂ) : LaurentSeries ℂ) ^ d =
      HahnSeries.single d C by
    rw [HahnSeries.ofPowerSeries_X, ← RatFunc.single_zpow d, HahnSeries.C_apply,
      HahnSeries.single_mul_single, zero_add, mul_one]]
  congr 1; congr 1
  · refine Finset.prod_congr rfl fun a _ ↦ ?_
    rw [laurentQExpansion_zpow (hmero_E0 a) (e a),
      laurentQExpansion_comp_qParam_of_analyticAt (hE_an a), hE_ser a]
  · refine Finset.prod_congr rfl fun a _ ↦ ?_
    rw [laurentQExpansion_zpow (hmero_F0 a) (f a),
      laurentQExpansion_comp_qParam_of_analyticAt (hF_an a), hF_ser a]

/-! ### Galois / Lagrange Descent over `ℂ(j)` to `(𝓞 K)⟦X⟧` -/

private lemma linearIndependent_map_of_linearIndependent_laurentSeries
    {K : Type*} [Field K] (φ : K →+* ℂ) {k : ℕ} {v : Fin k → LaurentSeries K}
    (hv : LinearIndependent K v) :
    LinearIndependent ℂ (fun i ↦ HahnSeries.mapRingHom φ (v i)) := by
  classical
  let W : Submodule K (LaurentSeries K) := Submodule.span K (Set.range v)
  have : FiniteDimensional K W := FiniteDimensional.span_of_finite K (Set.finite_range v)
  let restrict (S : Finset ℤ) : W →ₗ[K] (S → K) :=
    { toFun := fun x s ↦ x.val.coeff s.val
      map_add' := fun _ _ ↦ by ext s; simp
      map_smul' := fun _ _ ↦ by ext s; simp }
  let dims : Set ℕ := Set.range (fun S : Finset ℤ ↦ Module.finrank K (LinearMap.ker (restrict S)))
  have hdims_ne : dims.Nonempty := ⟨_, ∅, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : Finset ℤ,
      Module.finrank K (LinearMap.ker (restrict S)) =
        WellFounded.min Nat.lt_wfRel.wf dims hdims_ne :=
    WellFounded.min_mem Nat.lt_wfRel.wf dims hdims_ne
  have hker_bot : LinearMap.ker (restrict S) = ⊥ := by
    by_contra hne
    obtain ⟨x, hxker, hxne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨n, hn⟩ : ∃ n : ℤ, x.val.coeff n ≠ 0 := by
      by_contra hall; push Not at hall; exact hxne (Subtype.ext (HahnSeries.ext (funext hall)))
    have hlt : LinearMap.ker (restrict (insert n S)) < LinearMap.ker (restrict S) := by
      refine lt_of_le_of_ne (fun y hy ↦ ?_) (fun heq ↦ ?_)
      · rw [LinearMap.mem_ker] at hy ⊢; ext ⟨s, hs⟩
        exact congr_fun hy ⟨s, Finset.mem_insert_of_mem hs⟩
      · have hxmem : x ∈ LinearMap.ker (restrict (insert n S)) := heq ▸ hxker
        rw [LinearMap.mem_ker] at hxmem
        exact hn (congr_fun hxmem ⟨n, Finset.mem_insert_self n S⟩)
    have hdim_lt := Submodule.finrank_lt_finrank_of_lt hlt; rw [hS] at hdim_lt
    exact Nat.lt_wfRel.wf.not_lt_min dims (x := _) ⟨insert n S, rfl⟩ hdim_lt
  let T : (Fin k → K) →ₗ[K] (S → K) :=
    { toFun := fun c s ↦ ∑ i : Fin k, c i * (v i).coeff s.val
      map_add' := fun _ _ ↦ by ext s; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by ext s; simp [mul_assoc, Finset.mul_sum] }
  have hT_ker : LinearMap.ker T = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro c hc; rw [LinearMap.mem_ker] at hc
    let x : W := ⟨∑ i : Fin k, c i • v i,
      Submodule.sum_mem W fun i _ ↦ Submodule.smul_mem W _ (Submodule.subset_span ⟨i, rfl⟩)⟩
    have hx_ker : x ∈ LinearMap.ker (restrict S) := by
      rw [LinearMap.mem_ker]; ext s
      have hcoeff : (∑ i : Fin k, c i • v i).coeff s.val =
          ∑ i : Fin k, c i * (v i).coeff s.val := by
        simp [HahnSeries.coeff_sum, HahnSeries.coeff_smul]
      exact hcoeff.trans (congr_fun hc s)
    rw [hker_bot, Submodule.mem_bot] at hx_ker
    ext i; exact Fintype.linearIndependent_iff.mp hv c (congr_arg Subtype.val hx_ker) i
  obtain ⟨L, hLT⟩ := LinearMap.exists_leftInverse_of_injective T hT_ker
  let M_L : Matrix (Fin k) S K := LinearMap.toMatrix' L
  let M_T : Matrix S (Fin k) K := LinearMap.toMatrix' T
  have hMLT_C : (M_L.map φ) * (M_T.map φ) = 1 := by
    rw [← Matrix.map_mul, ← LinearMap.toMatrix'_comp, hLT, LinearMap.toMatrix'_id,
      Matrix.map_one φ (map_zero φ) (map_one φ)]
  have hMT_entry : ∀ (s : S) (i : Fin k), M_T s i = (v i).coeff s.val := fun s i ↦ by
    simp [M_T, LinearMap.toMatrix'_apply, T, Pi.single_apply]
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hc_vec : (M_T.map φ).mulVec c = 0 := by
    ext s
    have hcs := congr_arg (fun f : LaurentSeries ℂ ↦ f.coeff s.val) hc
    simp only [HahnSeries.coeff_zero, HahnSeries.coeff_sum, HahnSeries.coeff_smul,
      smul_eq_mul, HahnSeries.coeff_mapRingHom] at hcs
    simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply, hMT_entry, mul_comm,
      Pi.zero_apply] using hcs
  have hc0 : c = 0 :=
    calc c = (1 : Matrix (Fin k) (Fin k) ℂ).mulVec c := (Matrix.one_mulVec c).symm
      _ = ((M_L.map φ) * (M_T.map φ)).mulVec c := by rw [hMLT_C]
      _ = (M_L.map φ).mulVec ((M_T.map φ).mulVec c) := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hc_vec, Matrix.mulVec_zero]
  intro i; exact congr_fun hc0 i

private lemma exists_shift_powerSeries {R : Type*} [CommRing R] (f g : LaurentSeries R) :
    ∃ (M : ℤ) (A B : PowerSeries R),
      (A : LaurentSeries R) = HahnSeries.single M 1 * f ∧
      (B : LaurentSeries R) = HahnSeries.single M 1 * g := by
  classical
  let M : ℤ := max (-(if f = 0 then 0 else f.order)) (-(if g = 0 then 0 else g.order))
  have hzero : ∀ {h : LaurentSeries R}, (-(if h = 0 then 0 else h.order)) ≤ M →
      ∀ k : ℤ, k < 0 → (HahnSeries.single M 1 * h).coeff k = 0 := fun {h} hM k hk ↦ by
    rw [HahnSeries.coeff_single_mul, one_mul]
    by_cases h0 : h = 0
    · simp [h0]
    · simp only [h0, ite_false] at hM; exact HahnSeries.coeff_eq_zero_of_lt_order (by omega)
  refine ⟨M, PowerSeries.mk (fun n : ℕ ↦ (HahnSeries.single M 1 * f).coeff (n : ℤ)),
    PowerSeries.mk (fun n : ℕ ↦ (HahnSeries.single M 1 * g).coeff (n : ℤ)), ?_, ?_⟩ <;>
  · ext k
    cases k with
    | ofNat n =>
      rw [Int.ofNat_eq_natCast, HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk]
    | negSucc n =>
      rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
      · exact (hzero (by omega) (Int.negSucc n) (Int.negSucc_lt_zero n)).symm
      · rintro ⟨m, hm⟩; exact absurd hm (by simp)

private lemma exists_clear_denominators {K : Type*} [Field K] [NumberField K]
    {ι : Type*} (s : Finset ι) (cA cB : ι → K) :
    ∃ (D : NumberField.RingOfIntegers K) (aO bO : ι → NumberField.RingOfIntegers K), D ≠ 0 ∧
      (∀ i ∈ s, algebraMap (NumberField.RingOfIntegers K) K D * cA i =
        algebraMap (NumberField.RingOfIntegers K) K (aO i)) ∧
      (∀ i ∈ s, algebraMap (NumberField.RingOfIntegers K) K D * cB i =
        algebraMap (NumberField.RingOfIntegers K) K (bO i)) := by
  classical
  let ιK : NumberField.RingOfIntegers K →+* K := algebraMap (NumberField.RingOfIntegers K) K
  have hex : ∀ x : K, ∃ (r a : NumberField.RingOfIntegers K), r ≠ 0 ∧ ιK r * x = ιK a := fun x ↦ by
    obtain ⟨⟨a, r⟩, hr⟩ := IsLocalization.surj (nonZeroDivisors (NumberField.RingOfIntegers K)) x
    exact ⟨r.val, a, nonZeroDivisors.ne_zero r.property, by simpa [ιK, mul_comm] using hr⟩
  choose rA aA hrA0 haA using fun i ↦ hex (cA i)
  choose rB aB hrB0 haB using fun i ↦ hex (cB i)
  refine ⟨(∏ i ∈ s, rA i) * (∏ i ∈ s, rB i),
    fun i ↦ aA i * (∏ j ∈ s.erase i, rA j) * (∏ j ∈ s, rB j),
    fun i ↦ aB i * (∏ j ∈ s, rA j) * (∏ j ∈ s.erase i, rB j),
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hrA0 i)
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hrB0 i), ?_, ?_⟩
  · intro i hi; simp only [map_mul, map_prod]
    rw [← Finset.mul_prod_erase s (fun j ↦ ιK (rA j)) hi]
    calc _ = (ιK (rA i) * cA i) * (∏ j ∈ s.erase i, ιK (rA j)) * (∏ j ∈ s, ιK (rB j)) := by ring
      _ = _ := by rw [haA i]
  · intro i hi; simp only [map_mul, map_prod]
    rw [← Finset.mul_prod_erase s (fun j ↦ ιK (rB j)) hi]
    calc _ = (ιK (rB i) * cB i) * (∏ j ∈ s, ιK (rA j)) * (∏ j ∈ s.erase i, ιK (rB j)) := by ring
      _ = _ := by rw [haB i]

private lemma linearIndependent_j_mul_g_of_orbit {p : ℕ}
    {g : TauCeti.RiemannSurface.MeromorphicFunction
      ((Gamma p).map sl2zToPSL2R).CompactifiedQuotient}
    (S : Finset (TauCeti.RiemannSurface.MeromorphicFunction
      ((Gamma p).map sl2zToPSL2R).CompactifiedQuotient))
    (hg_mem : g ∈ S)
    (hS_orb : ∀ x ∈ S, ∃ σ : SL(2, ZMod p),
      MulOpposite.unop (TauCeti.modularFunctionActionZMod p σ) g = x)
    (N : ℕ) :
    let jtilde := Subgroup.compactifiedQuotientComap
      (Gamma p).map_sl2zToPSL2R_le_range_psl2zToPSL2R TauCeti.ModularGroup.jMeromorphicFunction
    LinearIndependent ℂ (fun ab : Fin N × Fin S.card ↦ jtilde ^ ab.1.val * g ^ ab.2.val) := by
  classical
  intro jtilde
  let act : SL(2, ZMod p) → _ := fun σ ↦ MulOpposite.unop (TauCeti.modularFunctionActionZMod p σ)
  have hact_j : ∀ σ : SL(2, ZMod p), act σ jtilde = jtilde := fun σ ↦
    TauCeti.unop_modularFunctionActionZMod_compactifiedQuotientComap σ _
  rw [Fintype.linearIndependent_iff]; intro c hc
  let Cpoly : Fin S.card → ℂ[X] :=
    fun b ↦ ∑ a : Fin N, Polynomial.C (c (a, b)) * Polynomial.X ^ a.val
  let H : Polynomial (TauCeti.RiemannSurface.MeromorphicFunction
      ((Gamma p).map sl2zToPSL2R).CompactifiedQuotient) :=
    ∑ b : Fin S.card, Polynomial.C (Polynomial.aeval jtilde (Cpoly b)) * Polynomial.X ^ b.val
  have hH_eval0 : H.eval g = 0 := by
    simp only [H, Cpoly]
    rw [show Polynomial.eval g _ = _ from map_sum (Polynomial.evalRingHom g) _ _]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X, map_sum,
      map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, Finset.sum_mul]
    rw [Fintype.sum_prod_type_right] at hc
    simpa only [Algebra.smul_def, mul_assoc] using hc
  have hH_map : ∀ σ : SL(2, ZMod p), H.map (act σ).toRingEquiv.toRingHom = H := fun σ ↦ by
    simp only [H, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    change Polynomial.C (act σ (Polynomial.aeval jtilde (Cpoly b))) * Polynomial.X ^ b.val = _
    rw [← Polynomial.aeval_algHom_apply, hact_j σ]
  have hH0 : H = 0 := by
    by_contra hne
    have hcard_le : S.card ≤ H.roots.card :=
      Multiset.card_le_card (Finset.val_le_iff_val_subset.mpr fun x hx ↦ by
        rcases hS_orb x (Finset.mem_val.mp hx) with ⟨σ, rfl⟩
        rw [Polynomial.mem_roots hne, Polynomial.IsRoot]
        have h1 : (H.map (act σ).toRingEquiv.toRingHom).eval (act σ g) = act σ (H.eval g) :=
          Polynomial.eval_map_apply (act σ).toRingEquiv.toRingHom g
        rwa [hH_map σ, hH_eval0, map_zero] at h1)
    have hdeg_lt : H.natDegree < S.card := by
      refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
      change Finset.univ.sup (fun b : Fin S.card ↦
        (Polynomial.C (Polynomial.aeval jtilde (Cpoly b)) * Polynomial.X ^ b.val).natDegree)
          < S.card
      rw [Finset.sup_lt_iff (Finset.card_pos.mpr ⟨g, hg_mem⟩)]
      exact fun b _ ↦ lt_of_le_of_lt (Polynomial.natDegree_C_mul_X_pow_le _ _) b.isLt
    have := Polynomial.card_roots' H
    omega
  intro ⟨a, b⟩
  have hCb_eval0 : Polynomial.aeval jtilde (Cpoly b) = 0 := by
    have hHb := congr_arg (fun q ↦ q.coeff b.val) hH0
    simp only [H, Polynomial.coeff_zero] at hHb
    have hsum : (∑ b' : Fin S.card,
        Polynomial.C (Polynomial.aeval jtilde (Cpoly b')) * Polynomial.X ^ b'.val).coeff b.val =
        ∑ b' : Fin S.card,
          (Polynomial.C (Polynomial.aeval jtilde (Cpoly b')) * Polynomial.X ^ b'.val).coeff b.val :=
      map_sum (Polynomial.lcoeff _ b.val) _ _
    rw [hsum] at hHb
    simp only [Polynomial.coeff_C_mul_X_pow] at hHb
    rw [Finset.sum_eq_single b] at hHb
    · simpa using hHb
    · intro b' _ hb'
      exact ite_eq_right_iff.mpr fun (h : b.val = b'.val) ↦ absurd (Fin.ext h.symm) hb'
    · intro hnot; exact absurd (Finset.mem_univ b) hnot
  have hCb0 : Cpoly b = 0 := by
    by_contra hne
    apply TauCeti.ModularGroup.aeval_jMeromorphicFunction_ne_zero hne
    apply Subgroup.compactifiedQuotientComap_injective
      (Gamma p).map_sl2zToPSL2R_le_range_psl2zToPSL2R
    simpa only [Polynomial.aeval_algHom_apply, map_zero, jtilde] using hCb_eval0
  have hca := congr_arg (fun q : ℂ[X] ↦ q.coeff a.val) hCb0
  simp only [Cpoly, Polynomial.coeff_zero] at hca
  have hsum_a : (∑ a' : Fin N, Polynomial.C (c (a', b)) * Polynomial.X ^ a'.val).coeff a.val =
      ∑ a' : Fin N, (Polynomial.C (c (a', b)) * Polynomial.X ^ a'.val).coeff a.val :=
    map_sum (Polynomial.lcoeff ℂ a.val) _ _
  rw [hsum_a] at hca
  simp only [Polynomial.coeff_C_mul_X_pow] at hca
  rw [Finset.sum_eq_single a] at hca
  · simpa using hca
  · intro a' _ ha'
    exact ite_eq_right_iff.mpr fun (h : a.val = a'.val) ↦ absurd (Fin.ext h.symm) ha'
  · intro hnot; exact absurd (Finset.mem_univ a) hnot

private lemma exists_poly_relation_over_j_of_stabilizer_Gamma1 {p : ℕ} [NeZero p]
    {g u : TauCeti.RiemannSurface.MeromorphicFunction
      ((Gamma1 p).map sl2zToPSL2R).CompactifiedQuotient}
    (hg_stab : ∀ γ : SL(2, ℤ),
      (∀ τ : ℍ, g (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk _ (γ • τ))) =
        g (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk _ τ))) →
      γ ∈ Gamma1 p ∨ -γ ∈ Gamma1 p) :
    let j₁ := Subgroup.compactifiedQuotientComap
      (Gamma1 p).map_sl2zToPSL2R_le_range_psl2zToPSL2R TauCeti.ModularGroup.jMeromorphicFunction
    ∃ (m N : ℕ) (A B : Fin m → ℂ[X]),
      (∀ b, (A b).natDegree < N ∧ (B b).natDegree < N) ∧
      (∃ b, A b ≠ 0) ∧
      ((∑ b : Fin m, Polynomial.aeval j₁ (A b) * g ^ b.val) * u =
        ∑ b : Fin m, Polynomial.aeval j₁ (B b) * g ^ b.val) ∧
      LinearIndependent ℂ (fun ab : Fin N × Fin m ↦ j₁ ^ ab.1.val * g ^ ab.2.val) := by
  classical
  intro j₁
  let hle : (Gamma p).map sl2zToPSL2R ≤ (Gamma1 p).map sl2zToPSL2R :=
    Subgroup.map_mono (CongruenceSubgroup.Gamma_le_Gamma1 p)
  let ι₁ := Subgroup.compactifiedQuotientComap hle
  let gtilde := ι₁ g
  let utilde := ι₁ u
  let jtilde := Subgroup.compactifiedQuotientComap
    (Gamma p).map_sl2zToPSL2R_le_range_psl2zToPSL2R TauCeti.ModularGroup.jMeromorphicFunction
  have hι₁_j : ι₁ j₁ = jtilde :=
    (Subgroup.compactifiedQuotientComap_trans hle
      (Gamma1 p).map_sl2zToPSL2R_le_range_psl2zToPSL2R _).symm
  let act : SL(2, ZMod p) → _ := fun σ ↦ MulOpposite.unop (TauCeti.modularFunctionActionZMod p σ)
  have hact_mul : ∀ σ τ : SL(2, ZMod p), ∀ F, act (σ * τ) F = act τ (act σ F) := fun σ τ F ↦ by
    simp only [act, map_mul, MulOpposite.unop_mul, AlgEquiv.mul_apply]
  have hact_one : ∀ F, act 1 F = F := fun F ↦ by simp [act]
  have hstab_u : ∀ σ : SL(2, ZMod p), act σ gtilde = gtilde → act σ utilde = utilde := by
    intro σ hσ
    obtain ⟨γ, rfl⟩ := Matrix.SpecialLinearGroup.map_intCast_zmod_surjective (d := p) σ
    have hγ_g : ∀ τ : ℍ, g (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk _ (γ • τ))) =
        g (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk _ τ)) := fun τ ↦ by
      have h1 :=
        congr_arg (fun F ↦ F (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk _ τ))) hσ
      simpa only [act, TauCeti.modularFunctionActionZMod_map,
        TauCeti.modularFunctionAction_apply_ofQuotient, gtilde, ι₁,
        Subgroup.compactifiedQuotientComap_apply, Subgroup.compactifiedQuotientMap_ofQuotient,
        TauCeti.Setoid.map_of_le_mk] using h1
    have hγ_mem : sl2zToPSL2R γ ∈ (Gamma1 p).map sl2zToPSL2R := by
      rcases hg_stab γ hγ_g with h | h
      · exact Subgroup.mem_map_of_mem _ h
      · rw [← sl2zToPSL2R_neg]; exact Subgroup.mem_map_of_mem _ h
    apply Subgroup.CompactifiedQuotient.meromorphicFunction_ext; intro τ
    simp only [act, TauCeti.modularFunctionActionZMod_map,
      TauCeti.modularFunctionAction_apply_ofQuotient, utilde, ι₁,
      Subgroup.compactifiedQuotientComap_apply, Subgroup.compactifiedQuotientMap_ofQuotient,
      TauCeti.Setoid.map_of_le_mk]
    congr 2; apply Quotient.sound
    exact MulAction.orbitRel_apply.mpr ⟨⟨sl2zToPSL2R γ, hγ_mem⟩,
      UpperHalfPlane.sl2zToPSL2R_smul γ τ⟩
  have horb_u : ∀ σ τ : SL(2, ZMod p), act σ gtilde = act τ gtilde →
    act σ utilde = act τ utilde := by
    intro σ τ hστ
    have h1 : act (σ * τ⁻¹) gtilde = gtilde := by
      rw [hact_mul, hστ, ← hact_mul, mul_inv_cancel, hact_one]
    calc act σ utilde = act (σ * τ⁻¹ * τ) utilde := by simp
      _ = act τ (act (σ * τ⁻¹) utilde) := hact_mul _ _ _
      _ = act τ utilde := by rw [hstab_u _ h1]
  let S := Finset.univ.image (fun σ : SL(2, ZMod p) ↦ act σ gtilde)
  have hgtilde_mem : gtilde ∈ S :=
    Finset.mem_image.mpr ⟨(1 : SL(2, ZMod p)), Finset.mem_univ _, hact_one gtilde⟩
  let valU : _ → _ := fun x ↦
    if hx : ∃ σ : SL(2, ZMod p), act σ gtilde = x then act hx.choose utilde else 0
  have hvalU_eq : ∀ σ : SL(2, ZMod p), valU (act σ gtilde) = act σ utilde := fun σ ↦ by
    have hex : ∃ τ : SL(2, ZMod p), act τ gtilde = act σ gtilde := ⟨σ, rfl⟩
    simp only [valU]; split_ifs
    exact horb_u hex.choose σ hex.choose_spec
  have hvalU_act : ∀ (σ : SL(2, ZMod p)) x, x ∈ S → valU (act σ x) = act σ (valU x) := by
    intro σ x hx; rcases Finset.mem_image.mp hx with ⟨τ, _, rfl⟩
    rw [← hact_mul, hvalU_eq, hvalU_eq, hact_mul]
  have hS_act : ∀ σ : SL(2, ZMod p), S.image (act σ) = S := fun σ ↦ by
    ext x; simp only [S, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨by rintro ⟨_, ⟨τ, rfl⟩, rfl⟩; exact ⟨τ * σ, hact_mul τ σ gtilde⟩,
      by rintro ⟨τ, rfl⟩
         exact ⟨act (τ * σ⁻¹) gtilde, ⟨τ * σ⁻¹, rfl⟩, by rw [← hact_mul, inv_mul_cancel_right]⟩⟩
  let P' := ∑ x ∈ S, ∏ y ∈ S.erase x, (Polynomial.X - Polynomial.C y)
  let R := ∑ x ∈ S, Polynomial.C (valU x) * ∏ y ∈ S.erase x, (Polynomial.X - Polynomial.C y)
  have hprod_map : ∀ (σ : SL(2, ZMod p)) x,
      ∏ y ∈ S.erase x, (Polynomial.X - Polynomial.C (act σ y)) =
        ∏ y ∈ S.erase (act σ x), (Polynomial.X - Polynomial.C y) := fun σ x ↦
    Finset.prod_bij (fun y _ ↦ act σ y)
      (fun y hy ↦ Finset.mem_erase.mpr
        ⟨fun h ↦ (Finset.mem_erase.mp hy).1 ((act σ).injective h),
          hS_act σ ▸ Finset.mem_image_of_mem (act σ) (Finset.mem_erase.mp hy).2⟩)
      (fun _ _ _ _ h ↦ (act σ).injective h)
      (fun z hz ↦ by
        rcases Finset.mem_image.mp (hS_act σ ▸ (Finset.mem_erase.mp hz).2) with ⟨y, hy, rfl⟩
        exact ⟨y, Finset.mem_erase.mpr
          ⟨fun h ↦ (Finset.mem_erase.mp hz).1 (congr_arg (act σ) h), hy⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  have hP'_map : ∀ σ : SL(2, ZMod p), P'.map (act σ).toRingEquiv.toRingHom = P' := fun σ ↦ by
    simp only [P', Polynomial.map_sum, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C]
    exact Finset.sum_bij (fun x _ ↦ act σ x)
      (fun x hx ↦ hS_act σ ▸ Finset.mem_image_of_mem (act σ) hx)
      (fun _ _ _ _ h ↦ (act σ).injective h)
      (fun y hy ↦ by
        rcases Finset.mem_image.mp (hS_act σ ▸ hy) with ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩)
      (fun x _ ↦ hprod_map σ x)
  have hR_map : ∀ σ : SL(2, ZMod p), R.map (act σ).toRingEquiv.toRingHom = R := fun σ ↦ by
    simp only [R, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_C]
    exact Finset.sum_bij (fun x _ ↦ act σ x)
      (fun x hx ↦ hS_act σ ▸ Finset.mem_image_of_mem (act σ) hx)
      (fun _ _ _ _ h ↦ (act σ).injective h)
      (fun y hy ↦ by
        rcases Finset.mem_image.mp (hS_act σ ▸ hy) with ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩)
      (fun x hx ↦ by
        change Polynomial.C (act σ (valU x)) *
            ∏ y ∈ S.erase x, (Polynomial.X - Polynomial.C (act σ y)) = _
        rw [← hvalU_act σ x hx, hprod_map σ x])
  have hP'_ev_eq : P'.eval gtilde = ∑ x ∈ S, ∏ y ∈ S.erase x, (gtilde - y) := by
    simp only [P']
    rw [show Polynomial.eval gtilde _ = _ from map_sum (Polynomial.evalRingHom gtilde) _ _]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C]
  have hP'_eval : P'.eval gtilde ≠ 0 := by
    rw [hP'_ev_eq, Finset.sum_eq_single gtilde]
    · exact Finset.prod_ne_zero_iff.mpr fun y hy ↦ sub_ne_zero.mpr (Finset.mem_erase.mp hy).1.symm
    · intro x _ hne
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne.symm, hgtilde_mem⟩) (sub_self gtilde)
    · exact fun h ↦ absurd hgtilde_mem h
  have hR_eval : P'.eval gtilde * utilde = R.eval gtilde := by
    have hR_ev_eq : R.eval gtilde = ∑ x ∈ S, valU x * ∏ y ∈ S.erase x, (gtilde - y) := by
      simp only [R]
      rw [show Polynomial.eval gtilde _ = _ from map_sum (Polynomial.evalRingHom gtilde) _ _]
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_prod,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [hP'_ev_eq, hR_ev_eq, Finset.sum_eq_single gtilde, Finset.sum_eq_single gtilde]
    · rw [show valU gtilde = utilde by simpa [hact_one] using hvalU_eq 1, mul_comm]
    · intro x _ hne
      rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne.symm, hgtilde_mem⟩) (sub_self gtilde),
        mul_zero]
    · exact fun h ↦ absurd hgtilde_mem h
    · intro x _ hne
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne.symm, hgtilde_mem⟩) (sub_self gtilde)
    · exact fun h ↦ absurd hgtilde_mem h
  have hprod_deg : ∀ x ∈ S,
      (∏ y ∈ S.erase x, (Polynomial.X - Polynomial.C y)).natDegree < S.card := fun x hx ↦
    calc (∏ y ∈ S.erase x, (Polynomial.X - Polynomial.C y)).natDegree
        ≤ ∑ y ∈ S.erase x, (Polynomial.X - Polynomial.C y).natDegree :=
          Polynomial.natDegree_prod_le _ _
      _ = (S.erase x).card := by simp
      _ < S.card := Finset.card_erase_lt_of_mem hx
  have hP'_deg : P'.natDegree < S.card := by
    refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
    change S.sup (fun x ↦ (∏ y ∈ S.erase x, (Polynomial.X - Polynomial.C y)).natDegree) < S.card
    rw [Finset.sup_lt_iff (Finset.card_pos.mpr ⟨gtilde, hgtilde_mem⟩)]
    exact hprod_deg
  have hR_deg : R.natDegree < S.card := by
    refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
    change S.sup (fun x ↦ (Polynomial.C (valU x) *
      ∏ y ∈ S.erase x, (Polynomial.X - Polynomial.C y)).natDegree) < S.card
    rw [Finset.sup_lt_iff (Finset.card_pos.mpr ⟨gtilde, hgtilde_mem⟩)]
    exact fun x hx ↦ lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) (hprod_deg x hx)
  have hfixed_rat : ∀ F, (∀ σ : SL(2, ZMod p), act σ F = F) →
      ∃ num den : ℂ[X], den ≠ 0 ∧
        F * Polynomial.aeval jtilde den = Polynomial.aeval jtilde num := by
    intro F hFfix
    obtain ⟨G, rfl⟩ := TauCeti.forall_unop_modularFunctionActionZMod_apply_eq_iff.mp hFfix
    let r : RatFunc ℂ := TauCeti.ModularGroup.jRatFuncEquiv.symm G
    have hG : G = Polynomial.aeval TauCeti.ModularGroup.jMeromorphicFunction r.num /
        Polynomial.aeval TauCeti.ModularGroup.jMeromorphicFunction r.denom := by
      have := TauCeti.ModularGroup.jRatFuncEquiv_apply r
      rwa [AlgEquiv.apply_symm_apply] at this
    refine ⟨r.num, r.denom, r.denom_ne_zero, ?_⟩
    have hGmul : G * Polynomial.aeval TauCeti.ModularGroup.jMeromorphicFunction r.denom =
        Polynomial.aeval TauCeti.ModularGroup.jMeromorphicFunction r.num := by
      rw [hG, div_mul_cancel₀ _
        (TauCeti.ModularGroup.aeval_jMeromorphicFunction_ne_zero r.denom_ne_zero)]
    simpa only [map_mul, Polynomial.aeval_algHom_apply, jtilde] using congr_arg
      (Subgroup.compactifiedQuotientComap (Gamma p).map_sl2zToPSL2R_le_range_psl2zToPSL2R) hGmul
  choose numP denP hdenP0 hP_eq using fun b : Fin S.card ↦ hfixed_rat (P'.coeff b.val) fun σ ↦ by
    have h1 := congr_arg (fun q ↦ q.coeff b.val) (hP'_map σ); rwa [Polynomial.coeff_map] at h1
  choose numR denR hdenR0 hR_eq using fun b : Fin S.card ↦ hfixed_rat (R.coeff b.val) fun σ ↦ by
    have h1 := congr_arg (fun q ↦ q.coeff b.val) (hR_map σ); rwa [Polynomial.coeff_map] at h1
  let Q : ℂ[X] := (∏ b : Fin S.card, denP b) * (∏ b : Fin S.card, denR b)
  let A_poly : Fin S.card → ℂ[X] := fun b ↦
    numP b * (∏ b' ∈ Finset.univ.erase b, denP b') * (∏ b' : Fin S.card, denR b')
  let B_poly : Fin S.card → ℂ[X] := fun b ↦
    numR b * (∏ b' : Fin S.card, denP b') * (∏ b' ∈ Finset.univ.erase b, denR b')
  have hA_eq : ∀ b : Fin S.card,
      Polynomial.aeval jtilde Q * P'.coeff b.val = Polynomial.aeval jtilde (A_poly b) := fun b ↦ by
    simp only [Q, A_poly, map_mul, map_prod]
    rw [← Finset.mul_prod_erase Finset.univ (fun b' ↦ Polynomial.aeval jtilde (denP b'))
      (Finset.mem_univ b)]
    calc _ = (P'.coeff b.val * Polynomial.aeval jtilde (denP b)) *
              (∏ b' ∈ Finset.univ.erase b, Polynomial.aeval jtilde (denP b')) *
              (∏ b' : Fin S.card, Polynomial.aeval jtilde (denR b')) := by ring
      _ = _ := by rw [hP_eq b]
  have hB_eq : ∀ b : Fin S.card,
      Polynomial.aeval jtilde Q * R.coeff b.val = Polynomial.aeval jtilde (B_poly b) := fun b ↦ by
    simp only [Q, B_poly, map_mul, map_prod]
    rw [← Finset.mul_prod_erase Finset.univ (fun b' ↦ Polynomial.aeval jtilde (denR b'))
      (Finset.mem_univ b)]
    calc _ = (R.coeff b.val * Polynomial.aeval jtilde (denR b)) *
              (∏ b' : Fin S.card, Polynomial.aeval jtilde (denP b')) *
              (∏ b' ∈ Finset.univ.erase b, Polynomial.aeval jtilde (denR b')) := by ring
      _ = _ := by rw [hR_eq b]
  have hsumA : ∑ b : Fin S.card, Polynomial.aeval jtilde (A_poly b) * gtilde ^ b.val =
      Polynomial.aeval jtilde Q * P'.eval gtilde := by
    rw [Polynomial.eval_eq_sum_range' hP'_deg, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [← mul_assoc, hA_eq b]
  have hsumB : ∑ b : Fin S.card, Polynomial.aeval jtilde (B_poly b) * gtilde ^ b.val =
      Polynomial.aeval jtilde Q * R.eval gtilde := by
    rw [Polynomial.eval_eq_sum_range' hR_deg, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [← mul_assoc, hB_eq b]
  let N : ℕ := 1 +
    Finset.univ.sup (fun b : Fin S.card ↦ max (A_poly b).natDegree (B_poly b).natDegree)
  refine ⟨S.card, N, A_poly, B_poly, ?_, ?_, ?_, ?_⟩
  · intro b
    have hsup := Finset.le_sup (f := fun b : Fin S.card ↦
      max (A_poly b).natDegree (B_poly b).natDegree) (Finset.mem_univ b)
    exact ⟨lt_of_le_of_lt (le_trans (le_max_left _ _) hsup) (by omega),
      lt_of_le_of_lt (le_trans (le_max_right _ _) hsup) (by omega)⟩
  · by_contra hall; push Not at hall
    have hQ0 : Q ≠ 0 := mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun b _ ↦ hdenP0 b)
      (Finset.prod_ne_zero_iff.mpr fun b _ ↦ hdenR0 b)
    have hQj0 : Polynomial.aeval jtilde Q ≠ 0 := fun h0 ↦
      TauCeti.ModularGroup.aeval_jMeromorphicFunction_ne_zero hQ0
        (Subgroup.compactifiedQuotientComap_injective
          (Gamma p).map_sl2zToPSL2R_le_range_psl2zToPSL2R
          (by simpa only [Polynomial.aeval_algHom_apply, map_zero, jtilde] using h0))
    have h0 : Polynomial.aeval jtilde Q * P'.eval gtilde = 0 := by
      rw [← hsumA]; exact Finset.sum_eq_zero fun b _ ↦ by rw [hall b, map_zero, zero_mul]
    exact (mul_ne_zero hQj0 hP'_eval) h0
  · apply Subgroup.compactifiedQuotientComap_injective hle
    change ι₁ ((∑ b : Fin S.card, Polynomial.aeval j₁ (A_poly b) * g ^ b.val) * u) =
      ι₁ (∑ b : Fin S.card, Polynomial.aeval j₁ (B_poly b) * g ^ b.val)
    simp only [map_mul, map_sum, map_pow, ← Polynomial.aeval_algHom_apply, hι₁_j]
    change (∑ b : Fin S.card, Polynomial.aeval jtilde (A_poly b) * gtilde ^ b.val) * utilde =
      ∑ b : Fin S.card, Polynomial.aeval jtilde (B_poly b) * gtilde ^ b.val
    rw [hsumA, hsumB, mul_assoc]
    exact congr_arg (Polynomial.aeval jtilde Q * ·) hR_eval
  · rw [Fintype.linearIndependent_iff]; intro c hc
    have hE0 : ∑ ab : Fin N × Fin S.card, c ab • (jtilde ^ ab.1.val * gtilde ^ ab.2.val) = 0 := by
      simpa only [map_sum, _root_.map_smul, map_mul, map_pow, map_zero, hι₁_j, gtilde] using
        congr_arg ι₁ hc
    have hS_orb : ∀ x ∈ S, ∃ σ : SL(2, ZMod p), act σ gtilde = x := fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨σ, _, rfl⟩; exact ⟨σ, rfl⟩
    exact Fintype.linearIndependent_iff.mp
      (linearIndependent_j_mul_g_of_orbit S hgtilde_mem hS_orb N) c hE0

private lemma mapRingHom_smul {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (r : R)
    (x : LaurentSeries R) :
    HahnSeries.mapRingHom f (r • x) = f r • HahnSeries.mapRingHom f x := by
  ext n; simp only [HahnSeries.coeff_mapRingHom, HahnSeries.coeff_smul, smul_eq_mul, map_mul]

private lemma hahn_smul_mul_assoc {R : Type*} [CommRing R] (r : R) (x y : LaurentSeries R) :
    (r • x) * y = r • (x * y) := by
  rw [← HahnSeries.C_mul_eq_smul, ← HahnSeries.C_mul_eq_smul, mul_assoc]

private lemma laurentQExpansion_smul {p : ℕ} (c : ℂ)
    (F : TauCeti.RiemannSurface.MeromorphicFunction
      ((Gamma1 p).map sl2zToPSL2R).CompactifiedQuotient) :
    Subgroup.CompactifiedQuotient.laurentQExpansion (cuspDatumInftyGamma1 p) (c • F) =
      c • Subgroup.CompactifiedQuotient.laurentQExpansion (cuspDatumInftyGamma1 p) F := by
  rw [Algebra.smul_def, map_mul, AlgHom.commutes, LaurentSeries.algebraMap_apply,
    HahnSeries.C_mul_eq_smul]

/-- Galois/Lagrange descent over `ℂ(j)` on `X₁(p)`: if `g` has `SL(2, ℤ)`-stabilizer `±Γ₁(p)` and
`𝓞 K`-integral `q`-expansion at `∞`, and `u` has `q`-expansion `q^d · U(q)` with `U ∈ K⟦X⟧`, then
`U` lies in the fraction field of `(𝓞 K)⟦X⟧`, i.e., there exist `A, B ∈ (𝓞 K)⟦X⟧` with `A ≠ 0`
such that `A · U = B` in `K⟦X⟧`. -/
theorem exists_mul_eq_ringOfIntegers_of_stabilizer_Gamma1
    {p : ℕ} [NeZero p]
    {K : Type*} [Field K] [NumberField K] (φ : K →+* ℂ)
    {g u : TauCeti.RiemannSurface.MeromorphicFunction
      ((Gamma1 p).map sl2zToPSL2R).CompactifiedQuotient}
    (hg_stab : ∀ γ : SL(2, ℤ),
      (∀ τ : ℍ, g (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk _ (γ • τ))) =
        g (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk _ τ))) →
      γ ∈ Gamma1 p ∨ -γ ∈ Gamma1 p)
    (hg_int : ∀ n : ℤ,
      (Subgroup.CompactifiedQuotient.laurentQExpansion (cuspDatumInftyGamma1 p) g).coeff n ∈
        (φ.comp (algebraMap (NumberField.RingOfIntegers K) K)).range)
    {d : ℤ} {U : PowerSeries K}
    (hu : Subgroup.CompactifiedQuotient.laurentQExpansion (cuspDatumInftyGamma1 p) u =
      HahnSeries.single d (1 : ℂ) * (U.map φ : LaurentSeries ℂ)) :
    ∃ A B : PowerSeries (NumberField.RingOfIntegers K), A ≠ 0 ∧
      A.map (algebraMap (NumberField.RingOfIntegers K) K) * U =
        B.map (algebraMap (NumberField.RingOfIntegers K) K) := by
  classical
  let j₁ := Subgroup.compactifiedQuotientComap
    (Gamma1 p).map_sl2zToPSL2R_le_range_psl2zToPSL2R TauCeti.ModularGroup.jMeromorphicFunction
  obtain ⟨m, N, A_poly, B_poly, hdeg, hA_ne_zero, hrel_E₁, hlinIndep_E₁⟩ :=
    exists_poly_relation_over_j_of_stabilizer_Gamma1 (u := u) hg_stab
  let Lq := Subgroup.CompactifiedQuotient.laurentQExpansion (cuspDatumInftyGamma1 p)
  let J : LaurentSeries ℂ := Lq j₁
  let G : LaurentSeries ℂ := Lq g
  let UL : LaurentSeries ℂ := Lq u
  let ιK : NumberField.RingOfIntegers K →+* K := algebraMap (NumberField.RingOfIntegers K) K
  have hJ_int : ∀ n : ℤ, J.coeff n ∈ (φ.comp ιK).range := fun n ↦ by
    have hJ_eq : J = TauCeti.UpperHalfPlane.laurentQExpansion 1 TauCeti.ModularForm.j := by
      have hcomap := Subgroup.CompactifiedQuotient.laurentQExpansion_compactifiedQuotientComap
        (h := (Gamma1 p).map_sl2zToPSL2R_le_range_psl2zToPSL2R)
        (D := cuspDatumInftyGamma1 p) (E := TauCeti.ModularGroup.cuspDatumInfty)
        (d := 1) (by simp) (by simp) TauCeti.ModularGroup.jMeromorphicFunction
      simpa [J, Lq, j₁, TauCeti.ModularGroup.laurentQExpansion_jMeromorphicFunction] using hcomap
    rw [hJ_eq]
    obtain ⟨k, hk⟩ := TauCeti.ModularForm.exists_laurentQExpansion_j_coeff_eq_intCast n
    exact ⟨(k : NumberField.RingOfIntegers K), by simp [hk]⟩
  obtain ⟨JO, hJO⟩ : ∃ T : LaurentSeries (NumberField.RingOfIntegers K),
      HahnSeries.mapRingHom (φ.comp ιK) T = J :=
    HahnSeries.mem_map_rangeS.mpr fun n ↦ by rcases hJ_int n with ⟨r, hr⟩; exact ⟨r, hr⟩
  obtain ⟨GO, hGO⟩ : ∃ T : LaurentSeries (NumberField.RingOfIntegers K),
      HahnSeries.mapRingHom (φ.comp ιK) T = G :=
    HahnSeries.mem_map_rangeS.mpr fun n ↦ by rcases hg_int n with ⟨r, hr⟩; exact ⟨r, hr⟩
  let JK : LaurentSeries K := HahnSeries.mapRingHom ιK JO
  let GK : LaurentSeries K := HahnSeries.mapRingHom ιK GO
  let UK : LaurentSeries K := HahnSeries.single d (1 : K) * (U : LaurentSeries K)
  have hJK_map : HahnSeries.mapRingHom φ JK = J := by
    rw [← RingHom.comp_apply, ← HahnSeries.mapRingHom_comp]; exact hJO
  have hGK_map : HahnSeries.mapRingHom φ GK = G := by
    rw [← RingHom.comp_apply, ← HahnSeries.mapRingHom_comp]; exact hGO
  have hUK_map : HahnSeries.mapRingHom φ UK = UL := by
    rw [show UL = HahnSeries.single d (1 : ℂ) * (U.map φ : LaurentSeries ℂ) from hu,
      map_mul, HahnSeries.mapRingHom_single, map_one, HahnSeries.mapRingHom_apply,
      HahnSeries.map_ofPowerSeries]
  have hlinIndep_C : LinearIndependent ℂ
      (fun ab : Fin N × Fin m ↦ J ^ ab.1.val * G ^ ab.2.val) := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have h1 : Lq (∑ ab : Fin N × Fin m, c ab • (j₁ ^ ab.1.val * g ^ ab.2.val)) = 0 := by
      simpa only [map_sum, laurentQExpansion_smul, map_mul, map_pow, Lq, J, G] using hc
    exact Fintype.linearIndependent_iff.mp hlinIndep_E₁ c
      (Subgroup.CompactifiedQuotient.laurentQExpansion_injective (cuspDatumInftyGamma1 p)
        (h1.trans (map_zero Lq).symm))
  let fam : (Fin N × Fin m) ⊕ (Fin N × Fin m) → LaurentSeries K
    | Sum.inl ab => JK ^ ab.1.val * GK ^ ab.2.val * UK
    | Sum.inr ab => -(JK ^ ab.1.val * GK ^ ab.2.val)
  have hdep_C : ¬ LinearIndependent ℂ (fun i ↦ HahnSeries.mapRingHom φ (fam i)) := by
    intro hind
    let coeff : (Fin N × Fin m) ⊕ (Fin N × Fin m) → ℂ
      | Sum.inl ab => (A_poly ab.2).coeff ab.1.val
      | Sum.inr ab => (B_poly ab.2).coeff ab.1.val
    have hpoly_exp : ∀ (P : Fin m → ℂ[X]), (∀ b, (P b).natDegree < N) →
        Lq (∑ b : Fin m, Polynomial.aeval j₁ (P b) * g ^ b.val) =
          ∑ ab : Fin N × Fin m, (P ab.2).coeff ab.1.val • (J ^ ab.1.val * G ^ ab.2.val) :=
              fun P hP ↦ by
      rw [map_sum, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [map_mul, map_pow, Polynomial.aeval_eq_sum_range' (hP b), map_sum,
        ← Fin.sum_univ_eq_sum_range, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [laurentQExpansion_smul, map_pow, hahn_smul_mul_assoc]
    have hsum0 : ∑ i, coeff i • HahnSeries.mapRingHom φ (fam i) = 0 := by
      have hrel_L := congr_arg Lq hrel_E₁
      rw [map_mul, hpoly_exp A_poly (fun b ↦ (hdeg b).1),
        hpoly_exp B_poly (fun b ↦ (hdeg b).2)] at hrel_L
      rw [Fintype.sum_sum_type]
      simp only [coeff, fam, map_mul, map_pow, map_neg, hJK_map, hGK_map, hUK_map, smul_neg,
        Finset.sum_neg_distrib]
      rw [← sub_eq_add_neg, sub_eq_zero]
      have hlhs : ∑ x : Fin N × Fin m, (A_poly x.2).coeff x.1.val •
          (J ^ x.1.val * G ^ x.2.val * UL) =
          (∑ x : Fin N × Fin m, (A_poly x.2).coeff x.1.val • (J ^ x.1.val * G ^ x.2.val)) * UL := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ ↦ (hahn_smul_mul_assoc _ _ _).symm
      rw [hlhs]; exact hrel_L
    have hall0 := Fintype.linearIndependent_iff.mp hind coeff hsum0
    rcases hA_ne_zero with ⟨b, hb⟩
    exact Polynomial.leadingCoeff_ne_zero.mpr hb
      (hall0 (Sum.inl (⟨(A_poly b).natDegree, (hdeg b).1⟩, b)))
  have hdep_K : ¬ LinearIndependent K fam := fun hk ↦ by
    let e := Fintype.equivFin ((Fin N × Fin m) ⊕ (Fin N × Fin m))
    have hc' := linearIndependent_map_of_linearIndependent_laurentSeries φ
      (hk.comp e.symm e.symm.injective)
    exact hdep_C (by simpa [Function.comp_def] using hc'.comp e e.injective)
  rw [Fintype.linearIndependent_iff] at hdep_K; push Not at hdep_K
  rcases hdep_K with ⟨cK, hcK_sum, i₀, hi₀⟩
  let cA : Fin N × Fin m → K := fun ab ↦ cK (Sum.inl ab)
  let cB : Fin N × Fin m → K := fun ab ↦ cK (Sum.inr ab)
  let AK : LaurentSeries K := ∑ ab : Fin N × Fin m, cA ab • (JK ^ ab.1.val * GK ^ ab.2.val)
  let BK : LaurentSeries K := ∑ ab : Fin N × Fin m, cB ab • (JK ^ ab.1.val * GK ^ ab.2.val)
  have hAK_mul : AK * UK = BK := by
    rw [Fintype.sum_sum_type] at hcK_sum
    simp only [fam, smul_neg, Finset.sum_neg_distrib, ← sub_eq_add_neg, sub_eq_zero] at hcK_sum
    have hlhs : AK * UK =
        ∑ x : Fin N × Fin m, cK (Sum.inl x) • (JK ^ x.1.val * GK ^ x.2.val * UK) := by
      simp only [AK, cA, Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ ↦ hahn_smul_mul_assoc _ _ _
    rw [hlhs]; exact hcK_sum
  have hAK_ne : AK ≠ 0 := by
    intro h0
    have hBK0 : BK = 0 := by rw [← hAK_mul, h0, zero_mul]
    have hzero_coeff : ∀ (c : Fin N × Fin m → K),
        (∑ p : Fin N × Fin m, c p • (JK ^ p.1.val * GK ^ p.2.val) = 0) → ∀ ab, c ab = 0 :=
          fun c hc ab ↦ by
      have hmap0 : ∑ p : Fin N × Fin m, φ (c p) • (J ^ p.1.val * G ^ p.2.val) = 0 := by
        simpa only [map_sum, mapRingHom_smul, map_mul, map_pow, map_zero, hJK_map, hGK_map] using
          congr_arg (HahnSeries.mapRingHom φ) hc
      exact φ.injective (by simpa using Fintype.linearIndependent_iff.mp hlinIndep_C _ hmap0 ab)
    rcases i₀ with ab | ab
    · exact hi₀ (hzero_coeff cA h0 ab)
    · exact hi₀ (hzero_coeff cB hBK0 ab)
  obtain ⟨D, aO, bO, hD0, haO, hbO⟩ := exists_clear_denominators Finset.univ cA cB
  let AO : LaurentSeries (NumberField.RingOfIntegers K) :=
    (∑ ab : Fin N × Fin m, aO ab • (JO ^ ab.1.val * GO ^ ab.2.val)) * HahnSeries.single d 1
  let BO : LaurentSeries (NumberField.RingOfIntegers K) :=
    ∑ ab : Fin N × Fin m, bO ab • (JO ^ ab.1.val * GO ^ ab.2.val)
  have hAO_map : HahnSeries.mapRingHom ιK AO = (ιK D • AK) * HahnSeries.single d (1 : K) := by
    simp only [AO, AK, map_mul, map_sum, mapRingHom_smul, HahnSeries.mapRingHom_single, map_pow,
      map_one, Finset.smul_sum, smul_smul]
    congr 1; refine Finset.sum_congr rfl fun ab _ ↦ ?_
    rw [← haO ab (Finset.mem_univ ab)]
  have hBO_map : HahnSeries.mapRingHom ιK BO = ιK D • BK := by
    simp only [BO, BK, map_sum, mapRingHom_smul, map_mul, map_pow, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun ab _ ↦ ?_
    rw [← hbO ab (Finset.mem_univ ab)]
  have hAO_ne : AO ≠ 0 := by
    intro h0
    have h1 := congr_arg (HahnSeries.mapRingHom ιK) h0
    rw [map_zero, hAO_map] at h1
    have h2 : ιK D • AK = 0 := by
      simpa only [mul_assoc, HahnSeries.single_mul_single, add_neg_cancel, mul_one,
        HahnSeries.single_zero_one, zero_mul] using
          congr_arg (· * HahnSeries.single (-d) (1 : K)) h1
    exact hAK_ne ((smul_eq_zero.mp h2).resolve_left fun h ↦
      hD0 (IsFractionRing.injective (NumberField.RingOfIntegers K) K (by simpa [ιK] using h)))
  obtain ⟨M, A, B, hA_eq, hB_eq⟩ := exists_shift_powerSeries AO BO
  refine ⟨A, B, fun hA0 ↦ ?_, ?_⟩
  · rw [hA0, map_zero] at hA_eq
    have h1 := congr_arg
      (HahnSeries.single (-M) (1 : NumberField.RingOfIntegers K) * ·) hA_eq.symm
    simp only [← mul_assoc, HahnSeries.single_mul_single, neg_add_cancel, mul_one,
      HahnSeries.single_zero_one, one_mul, mul_zero] at h1
    exact hAO_ne h1
  · apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K)
    change HahnSeries.ofPowerSeries ℤ K (A.map ιK * U) = HahnSeries.ofPowerSeries ℤ K (B.map ιK)
    rw [map_mul, ← HahnSeries.map_ofPowerSeries, ← HahnSeries.map_ofPowerSeries,
      ← HahnSeries.mapRingHom_apply, ← HahnSeries.mapRingHom_apply, hA_eq, hB_eq,
      map_mul (HahnSeries.mapRingHom ιK) (HahnSeries.single M 1) AO,
      map_mul (HahnSeries.mapRingHom ιK) (HahnSeries.single M 1) BO,
      hAO_map, hBO_map, mul_assoc, mul_assoc]
    congr 1
    calc (ιK D • AK) * (HahnSeries.single d (1 : K) * (U : LaurentSeries K))
        = ιK D • (AK * UK) := by rw [hahn_smul_mul_assoc]
      _ = ιK D • BK := by rw [hAK_mul]

end PaperLib.CongruenceSubgroup

end
