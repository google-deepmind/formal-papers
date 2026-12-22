/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved. Released under Apache 2.0 license
as described in the file LICENSE. Authors: The PaperLib contributors -/
module

public import PaperLib.AlgebraicGeometry.ModularCurve.CuspWidth
public import PaperLib.NumberTheory.ModularForms.ModularUnits
public import TauCeti.AlgebraicGeometry.WeilDivisor.Principal.Basic
public import TauCeti.NumberTheory.DirichletCharacter.GeneralizedBernoulli

import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.DirichletCharacter.GaussSum
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.MulChar.Duality
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.FreeModule.Int
import TauCeti.NumberTheory.DirichletCharacter.LValues
import TauCeti.NumberTheory.LSeries.ZMod
import TauCeti.NumberTheory.ModularForms.SiegelFunction.LevelThree

/-!
# Cuspidal Groups of Modular Curves, Takagi Formula, and Level-3 and Level-5 Triviality

For a finite-index subgroup $H \le \mathrm{SL}_2(\mathbb{Z})$ with compactified modular curve
$X(H) := (H.\mathrm{map}\;\mathrm{sl2zToPSL2R}).\mathrm{CompactifiedQuotient}$, the cuspidal group
$\mathcal{C}(H)$ is the quotient of the group of degree-zero cuspidal divisors by the subgroup of
principal divisors of modular units. It injects into the degree-zero Picard group
$\mathrm{Pic}^0(X(H))$, and any finite family of modular units indexed by all but one cusp
determines a lattice index bound via the absolute value of the cusp-order determinant.

We also establish nonvanishing of $B_{2, \chi}$ for primitive even Dirichlet characters (and
nontrivial even characters of prime conductor), define the Takagi cuspidal-order expression for
$\Gamma_1(p)$ and prove its nonvanishing at primes alongside exact evaluations at $p = 3, 5$, and
prove unconditionally under standard Lean axioms that the cuspidal groups of $X_1(3)$ and $X_1(5)$
are trivial.

## Main declarations

* `CongruenceSubgroup.principalCuspidalDivisors`, `CongruenceSubgroup.cuspidalGroup`,
  `CongruenceSubgroup.cuspidalGroupToPicZero`,
  `CongruenceSubgroup.cuspidalGroupToPicZero_injective`: the cuspidal group $\mathcal{C}(H)$ and
  its injective homomorphism into $\mathrm{Pic}^0(X(H))$.
* `CongruenceSubgroup.cuspDatum_width_Gamma1_eq`: exact cusp width and cusp orbit for
  $\Gamma_1(N)$ ($N = 3$ or $N \ge 5$).
* `CongruenceSubgroup.cuspidalDivisorsEquivFun`, `CongruenceSubgroup.cuspidalDivisorsBasis`,
  `CongruenceSubgroup.cuspidalDivisorsMap`,
  `CongruenceSubgroup.cuspidalDivisorsMap_injective_of_det_ne_zero`,
  `CongruenceSubgroup.index_range_cuspidalDivisorsMap_eq_natAbs_det`,
  `CongruenceSubgroup.finite_cuspidalGroup_of_det_ne_zero`,
  `CongruenceSubgroup.natCard_cuspidalGroup_dvd_natAbs_det`,
  `CongruenceSubgroup.subsingleton_cuspidalGroup_of_natAbs_det_eq_one`,
  `CongruenceSubgroup.range_cuspidalDivisorsMap_eq_of_natAbs_det_eq_natCard`: canonical
  $\mathbb{Z}$-basis of cuspidal divisors and lattice-index determinant bounds.
* `DirichletCharacter.generalizedBernoulli_two_ne_zero`,
  `DirichletCharacter.generalizedBernoulli_two_ne_zero_of_prime`: nonvanishing of $B_{2, \chi}$.
* `CongruenceSubgroup.takagiCuspidalFormula`,
  `CongruenceSubgroup.takagiCuspidalFormula_ne_zero_of_prime`,
  `CongruenceSubgroup.takagiCuspidalFormula_three`,
  `CongruenceSubgroup.takagiCuspidalFormula_five`: the Takagi cuspidal-order formula for
  $\Gamma_1(p)$.
* `CongruenceSubgroup.cuspidalGroup_Gamma1_three_trivial`,
  `CongruenceSubgroup.cuspidalGroup_Gamma1_five_trivial`: unconditional triviality of
  $\mathcal{C}(\Gamma_1(3))$ and $\mathcal{C}(\Gamma_1(5))$ via explicit Siegel products.

## References

* Elvira Lupoian, *Modular Units on $X_{1}( p)$ and Quotients of the Cuspidal Group*,
  arXiv:2502.04084 (2025) (source licensed under CC BY 4.0).
-/

public noncomputable section

open Complex CongruenceSubgroup Matrix Matrix.SpecialLinearGroup ModularForm MulAction
open OnePoint Set Subgroup Subgroup.CompactifiedQuotient TauCeti TauCeti.AlgebraicGeometry
open TauCeti.RiemannSurface UpperHalfPlane
open scoped MatrixGroups

namespace CongruenceSubgroup

/-! ### Cuspidal group, Pic⁰ embedding, and Γ₁(N) cusp widths -/

/-- The subgroup of principal cuspidal divisors on `X(H)`, defined as the range of
`ModularForm.modularUnitDivisorHom H`. -/
def principalCuspidalDivisors (H : Subgroup SL(2, ℤ)) [H.FiniteIndex] :
    AddSubgroup (ModularForm.cuspidalDivisors H) :=
  (ModularForm.modularUnitDivisorHom H).range

/-- Unfolding definition of `CongruenceSubgroup.principalCuspidalDivisors`. -/
theorem principalCuspidalDivisors_def (H : Subgroup SL(2, ℤ)) [H.FiniteIndex] :
    principalCuspidalDivisors H = (ModularForm.modularUnitDivisorHom H).range := by
  rfl

/-- Membership criterion in `CongruenceSubgroup.principalCuspidalDivisors`. -/
@[simp]
theorem mem_principalCuspidalDivisors {H : Subgroup SL(2, ℤ)} [H.FiniteIndex]
    {D : ModularForm.cuspidalDivisors H} :
    D ∈ principalCuspidalDivisors H ↔
      ∃ u : ModularForm.modularUnitSubgroup H,
        ModularForm.modularUnitDivisorHom H (Additive.ofMul u) = D := by
  rw [principalCuspidalDivisors_def, AddMonoidHom.mem_range]
  exact ⟨fun ⟨u, hu⟩ ↦ ⟨u.toMul, hu⟩, fun ⟨u, hu⟩ ↦ ⟨Additive.ofMul u, hu⟩⟩

/-- The cuspidal group of the modular curve `X(H)`: degree-zero cuspidal divisors modulo
principal divisors of modular units. -/
abbrev cuspidalGroup (H : Subgroup SL(2, ℤ)) [H.FiniteIndex] : Type :=
  ModularForm.cuspidalDivisors H ⧸ principalCuspidalDivisors H

private theorem coe_modularUnitDivisorHom_eq_principalDivisor (H : Subgroup SL(2, ℤ))
    [H.FiniteIndex] (u : ModularForm.modularUnitSubgroup H) :
    ((ModularForm.modularUnitDivisorHom H (Additive.ofMul u) :
        ModularForm.cuspidalDivisors H) :
        WeilDivisor (H.map sl2zToPSL2R).CompactifiedQuotient) =
      (MeromorphicFunction.orderSystem
        (H.map sl2zToPSL2R).CompactifiedQuotient).principalDivisor
        (Additive.ofMul u.val) := by
  apply WeilDivisor.ext
  intro x
  apply WithTop.coe_injective
  rw [ModularForm.coeff_modularUnitDivisorHom,
    MeromorphicFunction.coe_coeff_principalDivisor_orderSystem]
  rfl

private def cuspidalDivisorsToPicZeroHom (H : Subgroup SL(2, ℤ)) [H.FiniteIndex] :
    ModularForm.cuspidalDivisors H →+
      (MeromorphicFunction.orderSystem ((H.map sl2zToPSL2R).CompactifiedQuotient)).picZero
        (fun _ ↦ 1) MeromorphicFunction.orderSystem_isUnweightedDegreeZero where
  toFun D :=
    ⟨(MeromorphicFunction.orderSystem _).divisorClass (D : WeilDivisor _),
      (WeilDivisor.OrderSystem.divisorClass_mem_picZero _ _).mpr <| by
        rw [WeilDivisor.weightedDegree_one_eq_degree]
        exact (ModularForm.mem_cuspidalDivisors.mp D.property).1⟩
  map_zero' := Subtype.ext (by simp)
  map_add' D E := Subtype.ext (by simp)

/-- The canonical homomorphism from the cuspidal group of `X(H)` into the degree-zero Picard
group `Pic⁰(X(H))`. -/
def cuspidalGroupToPicZero (H : Subgroup SL(2, ℤ)) [H.FiniteIndex] :
    cuspidalGroup H →+
      (MeromorphicFunction.orderSystem ((H.map sl2zToPSL2R).CompactifiedQuotient)).picZero
        (fun _ ↦ 1) MeromorphicFunction.orderSystem_isUnweightedDegreeZero :=
  QuotientAddGroup.lift (principalCuspidalDivisors H) (cuspidalDivisorsToPicZeroHom H) <| by
    intro D hD
    rw [mem_principalCuspidalDivisors] at hD
    obtain ⟨u, rfl⟩ := hD
    apply Subtype.ext
    change (MeromorphicFunction.orderSystem
        ((H.map sl2zToPSL2R).CompactifiedQuotient)).divisorClass
      ((ModularForm.modularUnitDivisorHom H (Additive.ofMul u) :
        ModularForm.cuspidalDivisors H) :
        WeilDivisor ((H.map sl2zToPSL2R).CompactifiedQuotient)) = 0
    rw [coe_modularUnitDivisorHom_eq_principalDivisor H u,
      WeilDivisor.OrderSystem.divisorClass_principalDivisor]

/-- Evaluation of `CongruenceSubgroup.cuspidalGroupToPicZero` on a coset `[D]`. -/
@[simp]
theorem cuspidalGroupToPicZero_apply (H : Subgroup SL(2, ℤ)) [H.FiniteIndex]
    (D : ModularForm.cuspidalDivisors H) :
    ((cuspidalGroupToPicZero H (QuotientAddGroup.mk D) :
        (MeromorphicFunction.orderSystem
          ((H.map sl2zToPSL2R).CompactifiedQuotient)).ClassGroup)) =
      (MeromorphicFunction.orderSystem
        ((H.map sl2zToPSL2R).CompactifiedQuotient)).divisorClass (D : WeilDivisor _) := by
  rfl

/-- The canonical homomorphism `cuspidalGroup H →+ Pic⁰(X(H))` is injective. -/
theorem cuspidalGroupToPicZero_injective (H : Subgroup SL(2, ℤ)) [H.FiniteIndex] :
    Function.Injective (cuspidalGroupToPicZero H) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  induction x using QuotientAddGroup.induction_on with
  | H D =>
    have hcls : (MeromorphicFunction.orderSystem
        ((H.map sl2zToPSL2R).CompactifiedQuotient)).divisorClass (D : WeilDivisor _) = 0 := by
      simpa using congrArg Subtype.val hx
    rw [WeilDivisor.OrderSystem.divisorClass_eq_zero_iff,
      WeilDivisor.OrderSystem.mem_principalSubgroup] at hcls
    obtain ⟨g, hg⟩ := hcls
    have hsupp := (ModularForm.mem_cuspidalDivisors.mp D.property).2
    have hu_mem : g.toMul ∈ ModularForm.modularUnitSubgroup H := by
      rw [ModularForm.mem_modularUnitSubgroup]
      intro z
      have hz_not_mem : ofQuotient (Quotient.mk (orbitRel (H.map sl2zToPSL2R) ℍ) z) ∉
          (D : WeilDivisor _).support := by
        intro hmem
        obtain ⟨C, hC⟩ := hsupp hmem
        cases hC
      have hcoeff : WeilDivisor.coeff (D : WeilDivisor _)
          (ofQuotient (Quotient.mk (orbitRel (H.map sl2zToPSL2R) ℍ) z)) = 0 :=
        Finsupp.notMem_support_iff.mp hz_not_mem
      have hord : MeromorphicFunction.order
          (ofQuotient (Quotient.mk (orbitRel (H.map sl2zToPSL2R) ℍ) z))
          (g.toMul : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient) = 0 := by
        rw [← MeromorphicFunction.coe_coeff_principalDivisor_orderSystem g, hg, hcoeff,
          WithTop.coe_zero]
      exact MeromorphicFunction.order_eq_zero_iff.mp hord
    let u : ModularForm.modularUnitSubgroup H := ⟨g.toMul, hu_mem⟩
    have hu_eq : ModularForm.modularUnitDivisorHom H (Additive.ofMul u) = D := by
      apply Subtype.ext
      rw [coe_modularUnitDivisorHom_eq_principalDivisor]
      exact hg
    exact (QuotientAddGroup.eq_zero_iff D).mpr (mem_principalCuspidalDivisors.mpr ⟨u, hu_eq⟩)

/-- For `N = 3` or `N ≥ 5`, any cusp datum `D` for `Γ₁(N)` with scaling `(sl2zToPSL2R γ)⁻¹` has
width `N / gcd(N, |γ₁₀|)` and represents `(Gamma1 N).cuspOrbitOfSL2Z γ`. -/
theorem cuspDatum_width_Gamma1_eq {N : ℕ} [NeZero N] (hN : N = 3 ∨ 5 ≤ N) (γ : SL(2, ℤ))
    (D : ((Gamma1 N).map sl2zToPSL2R).CuspDatum) (hσ : D.scaling = (sl2zToPSL2R γ)⁻¹) :
    D.width = (N / Nat.gcd N (γ 1 0).natAbs : ℝ) ∧
      D.cuspOrbit = (Gamma1 N).cuspOrbitOfSL2Z γ := by
  have hcusp : D.cusp = sl2zToPSL2R γ • (∞ : OnePoint ℝ) := by
    have h1 := D.scaling_smul_cusp; rw [hσ, inv_smul_eq_iff] at h1; exact h1
  refine ⟨?_, Subtype.ext (by rw [D.cuspOrbit_val, Subgroup.cuspOrbitOfSL2Z_val, hcusp])⟩
  let w₀ : ℕ := N / Nat.gcd N (γ 1 0).natAbs
  have hw₀_pos : 0 < w₀ :=
    Nat.div_pos (Nat.gcd_le_left _ (NeZero.pos N)) (Nat.gcd_pos_of_pos_left _ (NeZero.pos N))
  let g₀ : ((Gamma1 N).map sl2zToPSL2R) :=
    ⟨sl2zToPSL2R (γ * ModularGroup.T ^ (w₀ : ℤ) * γ⁻¹),
      ⟨_, (TauCeti.conj_T_zpow_mem_Gamma1_iff_width_dvd N γ (w₀ : ℤ)).mpr dvd_rfl, rfl⟩⟩
  have hg₀_conj : D.scaling * (g₀ : PSL(2, ℝ)) * D.scaling⁻¹ =
      Matrix.ProjectiveSpecialLinearGroup.upperRightHom (w₀ : ℝ) := by
    have hconj_sl : γ⁻¹ * (γ * ModularGroup.T ^ (w₀ : ℤ) * γ⁻¹) * γ = ModularGroup.T ^ (w₀ : ℤ) :=
      by group
    calc D.scaling * (g₀ : PSL(2, ℝ)) * D.scaling⁻¹
        = sl2zToPSL2R (γ⁻¹ * (γ * ModularGroup.T ^ (w₀ : ℤ) * γ⁻¹) * γ) := by
          simp only [g₀, hσ, inv_inv, map_mul, map_inv]
      _ = Matrix.ProjectiveSpecialLinearGroup.upperRightHom (w₀ : ℝ) := by
          rw [hconj_sl, TauCeti.UpperHalfPlane.sl2zToPSL2R_T_zpow, Int.cast_natCast]
  have hg₀_stab : g₀ ∈ stabilizer ((Gamma1 N).map sl2zToPSL2R) D.cusp := by
    rw [mem_stabilizer_iff, Subgroup.smul_def, hcusp, show sl2zToPSL2R γ = D.scaling⁻¹ by
      rw [hσ, inv_inv]]
    calc (g₀ : PSL(2, ℝ)) • (D.scaling⁻¹ • (∞ : OnePoint ℝ))
        = (D.scaling⁻¹ * (D.scaling * (g₀ : PSL(2, ℝ)) * D.scaling⁻¹)) • (∞ : OnePoint ℝ) := by
          rw [← mul_smul]; congr 1; group
      _ = D.scaling⁻¹ • (∞ : OnePoint ℝ) := by
          rw [hg₀_conj, mul_smul, Matrix.ProjectiveSpecialLinearGroup.upperRightHom_smul_infty]
  obtain ⟨n, hn⟩ := D.mem_stabilizer_iff_conj.mp hg₀_stab
  rw [hg₀_conj] at hn
  have hnw : (w₀ : ℝ) = n * D.width :=
    Matrix.ProjectiveSpecialLinearGroup.upperRightHom_injective hn
  have hn_pos : 0 < n := by
    have h0 : (0 : ℝ) < (n : ℝ) * D.width := hnw ▸ (by exact_mod_cast hw₀_pos)
    exact_mod_cast pos_of_mul_pos_left h0 D.width_pos.le
  obtain ⟨h, hh, hgen⟩ := Subgroup.mem_map.mp D.generator.property
  have hconj_gen : sl2zToPSL2R (γ⁻¹ * h * γ) =
      Matrix.ProjectiveSpecialLinearGroup.upperRightHom D.width := by
    have h1 := D.scaling_mul_generator_mul_inv; rw [hσ, ← hgen] at h1
    simpa only [map_mul, map_inv, inv_inv] using h1
  have hc0 : (γ⁻¹ * h * γ) 1 0 = 0 := (TauCeti.sl2zToPSL2R_smul_infty_eq_infty_iff _).mp <| by
    rw [hconj_gen, Matrix.ProjectiveSpecialLinearGroup.upperRightHom_smul_infty]
  set m : ℤ := (γ⁻¹ * h * γ) 0 1
  have hm_eq : γ⁻¹ * h * γ = ModularGroup.T ^ m := by
    rcases TauCeti.ModularGroup.eq_T_zpow_or_eq_neg_T_zpow_of_c_eq_zero hc0 with hpos | hneg
    · exact hpos
    · exfalso
      have htr_conj : ((γ⁻¹ * h * γ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace =
          ((h : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace := by
        rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
          Matrix.trace_mul_cycle, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
          Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]
      have htr_h : (((h : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace : ZMod N) = 2 := by
        obtain ⟨h00, h11, -⟩ := (CongruenceSubgroup.Gamma1_mem N h).mp hh
        simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Int.cast_add, h00, h11]
        norm_num
      have htr_T : (((γ⁻¹ * h * γ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace : ZMod N) =
          -2 := by
        rw [hneg, Matrix.SpecialLinearGroup.coe_neg, Matrix.trace_neg, ModularGroup.coe_T_zpow]
        simp [Matrix.trace, Fin.sum_univ_two]
      have hdvd : N ∣ 4 := (ZMod.natCast_eq_zero_iff 4 N).mp <| by
        have : (2 : ZMod N) = -2 := htr_h.symm.trans (htr_conj ▸ htr_T)
        calc ((4 : ℕ) : ZMod N) = (2 : ZMod N) - (-2) := by norm_num
          _ = 0 := sub_eq_zero.mpr this
      rcases hN with rfl | hge
      · exact absurd hdvd (by decide)
      · have hle : N ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd; omega
  have hwm : D.width = (m : ℝ) := by
    rw [hm_eq, TauCeti.UpperHalfPlane.sl2zToPSL2R_T_zpow] at hconj_gen
    exact (Matrix.ProjectiveSpecialLinearGroup.upperRightHom_injective hconj_gen).symm
  have hdvd_m : (w₀ : ℤ) ∣ m :=
    (TauCeti.conj_T_zpow_mem_Gamma1_iff_width_dvd N γ m).mp <| by
      rw [show γ * ModularGroup.T ^ m * γ⁻¹ = h by rw [← hm_eq]; group]; exact hh
  have hnm_int : (w₀ : ℤ) = n * m := by
    exact_mod_cast (by rw [← hwm]; exact hnw : (w₀ : ℝ) = (n : ℝ) * (m : ℝ))
  obtain ⟨k, hk⟩ := hdvd_m
  have hnk : n * k = 1 :=
    mul_left_cancel₀ (by exact_mod_cast hw₀_pos.ne' : (w₀ : ℤ) ≠ 0) <| by
      calc (w₀ : ℤ) * (n * k) = n * ((w₀ : ℤ) * k) := by ring
        _ = (w₀ : ℤ) * 1 := by rw [← hk, ← hnm_int, mul_one]
  have hn1 : n = 1 := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hnk with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact h1
    · omega
  rw [hn1, Int.cast_one, one_mul] at hnw
  have hw₀_real : (w₀ : ℝ) = (N : ℝ) / (Nat.gcd N (γ 1 0).natAbs : ℝ) :=
    Nat.cast_div (Nat.gcd_dvd_left _ _)
      (Nat.cast_ne_zero.mpr (Nat.gcd_pos_of_pos_left _ (NeZero.pos N)).ne')
  exact hw₀_real ▸ hnw.symm

/-! ### Canonical ℤ-basis of cuspidal divisors and lattice-index determinant bounds -/

private theorem ofCusp_injective {Γ : Subgroup PSL(2, ℝ)} :
    Function.Injective (ofCusp : Γ.CuspOrbit → Γ.CompactifiedQuotient) := by
  intro a b hab
  exact Sum.inr.inj <|
    (equivSum_ofCusp a).symm.trans ((congrArg (equivSum Γ) hab).trans (equivSum_ofCusp b))

private theorem coe_sum_cuspidalDivisors {H : Subgroup SL(2, ℤ)} {ι : Type*} (s : Finset ι)
    (f : ι → ModularForm.cuspidalDivisors H) :
    ((∑ i ∈ s, f i : ModularForm.cuspidalDivisors H) :
        WeilDivisor (H.map sl2zToPSL2R).CompactifiedQuotient) =
      ∑ i ∈ s, (f i : WeilDivisor (H.map sl2zToPSL2R).CompactifiedQuotient) := by
  simp

private theorem basisDivisor_mem_cuspidalDivisors (H : Subgroup SL(2, ℤ))
    (c₀ c₁ : (H.map sl2zToPSL2R).CuspOrbit) :
    WeilDivisor.ofPoint (ofCusp c₁) - WeilDivisor.ofPoint (ofCusp c₀) ∈
      ModularForm.cuspidalDivisors H := by
  classical
  rw [ModularForm.mem_cuspidalDivisors]
  refine ⟨by simp [WeilDivisor.degree_ofPoint], fun x hx ↦ ?_⟩
  rw [SetLike.mem_coe, sub_eq_add_neg] at hx
  have hx' := Finsupp.support_add hx
  rw [Finset.mem_union, Finsupp.support_neg, WeilDivisor.support_ofPoint,
    WeilDivisor.support_ofPoint, Finset.mem_singleton, Finset.mem_singleton] at hx'
  rcases hx' with rfl | rfl
  · exact ⟨c₁, rfl⟩
  · exact ⟨c₀, rfl⟩

private theorem coeff_sum_basisDivisor {H : Subgroup SL(2, ℤ)} {ι : Type*} [Fintype ι]
    {c₀ : (H.map sl2zToPSL2R).CuspOrbit} {c : ι → (H.map sl2zToPSL2R).CuspOrbit}
    (hc_inj : Function.Injective (Sum.elim (fun _ : Unit ↦ c₀) c)) (v : ι → ℤ) (i : ι) :
    WeilDivisor.coeff ((∑ j : ι, v j • (⟨WeilDivisor.ofPoint (ofCusp (c j)) -
        WeilDivisor.ofPoint (ofCusp c₀), basisDivisor_mem_cuspidalDivisors H c₀ (c j)⟩ :
        ModularForm.cuspidalDivisors H) : ModularForm.cuspidalDivisors H) :
        WeilDivisor (H.map sl2zToPSL2R).CompactifiedQuotient) (ofCusp (c i)) = v i := by
  classical
  rw [coe_sum_cuspidalDivisors]
  simp only [WeilDivisor.coeff, sum_apply, AddSubgroup.coe_zsmul,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, FunLike.coe_sub, Pi.sub_apply]
  have hc_ne : ofCusp c₀ ≠ ofCusp (c i) := fun h ↦ by
    have h' : (Sum.inl () : Unit ⊕ ι) = Sum.inr i := hc_inj (by simpa using (ofCusp_injective h))
    cases h'
  have hc_eq_iff (j k : ι) : ofCusp (c j) = ofCusp (c k) ↔ j = k :=
    ⟨fun h ↦ Sum.inr.inj (hc_inj (by simpa using (ofCusp_injective h))), fun h ↦ h ▸ rfl⟩
  have hterm (j : ι) :
      v j * ((WeilDivisor.ofPoint (ofCusp (c j))) (ofCusp (c i)) -
        (WeilDivisor.ofPoint (ofCusp c₀)) (ofCusp (c i))) = if j = i then v i else 0 := by
    have h0 : WeilDivisor.coeff (WeilDivisor.ofPoint (ofCusp c₀)) (ofCusp (c i)) = 0 :=
      WeilDivisor.coeff_ofPoint_of_ne hc_ne.symm
    change v j * (WeilDivisor.coeff (WeilDivisor.ofPoint (ofCusp (c j))) (ofCusp (c i)) -
      WeilDivisor.coeff (WeilDivisor.ofPoint (ofCusp c₀)) (ofCusp (c i))) = _
    rw [h0, sub_zero]
    by_cases hji : j = i
    · subst hji
      rw [WeilDivisor.coeff_ofPoint_self, mul_one, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    · have hne : ofCusp (c i) ≠ ofCusp (c j) := fun h ↦ hji ((hc_eq_iff i j).mp h).symm
      rw [WeilDivisor.coeff_ofPoint_of_ne hne, mul_zero, ite_eq_right_iff.mpr fun h ↦ absurd h hji]
  simp_rw [hterm]; simp

/-- Canonical `ℤ`-linear equivalence between degree-zero cuspidal divisors on `X(H)` and
`(ι → ℤ)`, obtained by reading divisor coefficients at all cusps other than `c₀`. -/
def cuspidalDivisorsEquivFun {H : Subgroup SL(2, ℤ)} {ι : Type*} [Fintype ι]
    {c₀ : (H.map sl2zToPSL2R).CuspOrbit} {c : ι → (H.map sl2zToPSL2R).CuspOrbit}
    (hc_inj : Function.Injective (Sum.elim (fun _ : Unit ↦ c₀) c))
    (hc_surj : Function.Surjective (Sum.elim (fun _ : Unit ↦ c₀) c)) :
    ModularForm.cuspidalDivisors H ≃ₗ[ℤ] (ι → ℤ) where
  toFun D i := WeilDivisor.coeff (D : WeilDivisor _) (ofCusp (c i))
  map_add' D E := by ext i; simp [WeilDivisor.coeff_add]
  map_smul' r D := by ext i; simp [WeilDivisor.coeff_zsmul]
  invFun v := ∑ i : ι, v i • ⟨WeilDivisor.ofPoint (ofCusp (c i)) -
    WeilDivisor.ofPoint (ofCusp c₀), basisDivisor_mem_cuspidalDivisors H c₀ (c i)⟩
  left_inv D := by
    classical
    apply Subtype.ext; apply WeilDivisor.ext
    let E : ModularForm.cuspidalDivisors H := ∑ i : ι,
      WeilDivisor.coeff (D : WeilDivisor _) (ofCusp (c i)) •
        ⟨WeilDivisor.ofPoint (ofCusp (c i)) - WeilDivisor.ofPoint (ofCusp c₀),
          basisDivisor_mem_cuspidalDivisors H c₀ (c i)⟩
    have hdeg_eq (F : ModularForm.cuspidalDivisors H) :
        WeilDivisor.coeff (F : WeilDivisor ((H.map sl2zToPSL2R).CompactifiedQuotient))
            (ofCusp c₀) + ∑ i : ι, WeilDivisor.coeff
            (F : WeilDivisor ((H.map sl2zToPSL2R).CompactifiedQuotient)) (ofCusp (c i)) = 0 := by
      let S : Finset (H.map sl2zToPSL2R).CompactifiedQuotient :=
        Finset.image (ofCusp ∘ Sum.elim (fun _ : Unit ↦ c₀) c) Finset.univ
      have hsub : (F : WeilDivisor ((H.map sl2zToPSL2R).CompactifiedQuotient)).support ⊆ S := by
        intro x hx; obtain ⟨C, rfl⟩ := (ModularForm.mem_cuspidalDivisors.mp F.property).2 hx
        obtain ⟨a, rfl⟩ := hc_surj C; exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩
      have hsum : WeilDivisor.degree (F : WeilDivisor ((H.map sl2zToPSL2R).CompactifiedQuotient)) =
          ∑ x ∈ S, WeilDivisor.coeff
            (F : WeilDivisor ((H.map sl2zToPSL2R).CompactifiedQuotient)) x := by
        rw [WeilDivisor.degree_apply]
        exact Finset.sum_subset hsub fun x _ hx ↦ Finsupp.notMem_support_iff.mp hx
      have hinj : Function.Injective (ofCusp ∘ Sum.elim (fun _ : Unit ↦ c₀) c) :=
        ofCusp_injective.comp hc_inj
      rw [Finset.sum_image (fun a _ b _ h ↦ hinj h), Fintype.sum_sum_type, Fintype.sum_unique,
        (ModularForm.mem_cuspidalDivisors.mp F.property).1] at hsum
      exact hsum.symm
    intro x; cases x with
    | ofQuotient p =>
      have hx_not (F : ModularForm.cuspidalDivisors H) :
          WeilDivisor.coeff (F : WeilDivisor _) (ofQuotient p) = 0 :=
        Finsupp.notMem_support_iff.mp fun hmem ↦ by
          obtain ⟨C, hC⟩ := (ModularForm.mem_cuspidalDivisors.mp F.property).2 hmem; cases hC
      change WeilDivisor.coeff (E : WeilDivisor _) (ofQuotient p) = _; rw [hx_not E, hx_not D]
    | ofCusp C =>
      obtain ⟨a, rfl⟩ := hc_surj C; rcases a with ⟨⟩ | i
      · simp only [Sum.elim_inl]
        have hE0 := hdeg_eq E; have hD0 := hdeg_eq D
        have hE_i : ∀ i : ι, WeilDivisor.coeff (E : WeilDivisor _) (ofCusp (c i)) =
            WeilDivisor.coeff (D : WeilDivisor _) (ofCusp (c i)) :=
          fun i ↦ coeff_sum_basisDivisor hc_inj _ i
        simp_rw [hE_i] at hE0; linarith
      · simp only [Sum.elim_inr]; exact coeff_sum_basisDivisor hc_inj _ i
  right_inv v := by ext i; exact coeff_sum_basisDivisor hc_inj v i

/-- Evaluation of `CongruenceSubgroup.cuspidalDivisorsEquivFun`. -/
@[simp]
theorem cuspidalDivisorsEquivFun_apply {H : Subgroup SL(2, ℤ)} {ι : Type*} [Fintype ι]
    {c₀ : (H.map sl2zToPSL2R).CuspOrbit}
    {c : ι → (H.map sl2zToPSL2R).CuspOrbit}
    (hc_inj : Function.Injective (Sum.elim (fun _ : Unit ↦ c₀) c))
    (hc_surj : Function.Surjective (Sum.elim (fun _ : Unit ↦ c₀) c))
    (D : ModularForm.cuspidalDivisors H) (i : ι) :
    cuspidalDivisorsEquivFun hc_inj hc_surj D i =
      WeilDivisor.coeff (D : WeilDivisor _) (ofCusp (c i)) := by
  rfl

/-- Evaluation of the inverse of `CongruenceSubgroup.cuspidalDivisorsEquivFun`. -/
@[simp]
theorem cuspidalDivisorsEquivFun_symm_apply {H : Subgroup SL(2, ℤ)} {ι : Type*} [Fintype ι]
    {c₀ : (H.map sl2zToPSL2R).CuspOrbit}
    {c : ι → (H.map sl2zToPSL2R).CuspOrbit}
    (hc_inj : Function.Injective (Sum.elim (fun _ : Unit ↦ c₀) c))
    (hc_surj : Function.Surjective (Sum.elim (fun _ : Unit ↦ c₀) c)) (v : ι → ℤ) :
    ((cuspidalDivisorsEquivFun hc_inj hc_surj).symm v :
        WeilDivisor (H.map sl2zToPSL2R).CompactifiedQuotient) =
      ∑ i : ι, v i • (WeilDivisor.ofPoint (ofCusp (c i)) -
        WeilDivisor.ofPoint (ofCusp c₀)) := by
  change ((∑ i : ι, v i • (⟨WeilDivisor.ofPoint (ofCusp (c i)) - WeilDivisor.ofPoint (ofCusp c₀),
      basisDivisor_mem_cuspidalDivisors H c₀ (c i)⟩ : ModularForm.cuspidalDivisors H) :
      ModularForm.cuspidalDivisors H) : WeilDivisor (H.map sl2zToPSL2R).CompactifiedQuotient) = _
  rw [coe_sum_cuspidalDivisors]
  simp

/-- Canonical `ℤ`-basis of `ModularForm.cuspidalDivisors H` consisting of `[cᵢ] - [c₀]`. -/
def cuspidalDivisorsBasis {H : Subgroup SL(2, ℤ)} {ι : Type*} [Fintype ι]
    {c₀ : (H.map sl2zToPSL2R).CuspOrbit} {c : ι → (H.map sl2zToPSL2R).CuspOrbit}
    (hc_inj : Function.Injective (Sum.elim (fun _ : Unit ↦ c₀) c))
    (hc_surj : Function.Surjective (Sum.elim (fun _ : Unit ↦ c₀) c)) :
    Module.Basis ι ℤ (ModularForm.cuspidalDivisors H) :=
  (Pi.basisFun ℤ ι).map (cuspidalDivisorsEquivFun hc_inj hc_surj).symm

/-- Evaluation of `CongruenceSubgroup.cuspidalDivisorsBasis` on a basis index. -/
@[simp]
theorem cuspidalDivisorsBasis_apply {H : Subgroup SL(2, ℤ)} {ι : Type*} [Fintype ι]
    {c₀ : (H.map sl2zToPSL2R).CuspOrbit}
    {c : ι → (H.map sl2zToPSL2R).CuspOrbit}
    (hc_inj : Function.Injective (Sum.elim (fun _ : Unit ↦ c₀) c))
    (hc_surj : Function.Surjective (Sum.elim (fun _ : Unit ↦ c₀) c)) (i : ι) :
    ((cuspidalDivisorsBasis hc_inj hc_surj i : ModularForm.cuspidalDivisors H) : WeilDivisor _) =
      WeilDivisor.ofPoint (ofCusp (c i)) - WeilDivisor.ofPoint (ofCusp c₀) := by
  classical
  rw [cuspidalDivisorsBasis, Module.Basis.map_apply, Pi.basisFun_apply,
    cuspidalDivisorsEquivFun_symm_apply]
  simp [Pi.single_apply]

/-- Coordinates of a cuspidal divisor in `CongruenceSubgroup.cuspidalDivisorsBasis`. -/
@[simp]
theorem cuspidalDivisorsBasis_repr {H : Subgroup SL(2, ℤ)} {ι : Type*} [Fintype ι]
    {c₀ : (H.map sl2zToPSL2R).CuspOrbit}
    {c : ι → (H.map sl2zToPSL2R).CuspOrbit}
    (hc_inj : Function.Injective (Sum.elim (fun _ : Unit ↦ c₀) c))
    (hc_surj : Function.Surjective (Sum.elim (fun _ : Unit ↦ c₀) c))
    (D : ModularForm.cuspidalDivisors H) (i : ι) :
    (cuspidalDivisorsBasis hc_inj hc_surj).repr D i =
      WeilDivisor.coeff (D : WeilDivisor _) (ofCusp (c i)) := by
  rw [cuspidalDivisorsBasis, Module.Basis.map_repr, LinearEquiv.trans_apply,
    LinearEquiv.symm_symm, Pi.basisFun_repr]
  rfl

/-- The `ℤ`-linear map `(ι → ℤ) →ₗ[ℤ] ModularForm.cuspidalDivisors H` taking `v` to
`∑ j, v j • div(u j)`. -/
def cuspidalDivisorsMap {H : Subgroup SL(2, ℤ)} [H.FiniteIndex] {ι : Type*} [Fintype ι]
    (u : ι → ModularForm.modularUnitSubgroup H) :
    (ι → ℤ) →ₗ[ℤ] ModularForm.cuspidalDivisors H where
  toFun v := ∑ j : ι, v j • ModularForm.modularUnitDivisorHom H (Additive.ofMul (u j))
  map_add' v w := by simp only [Pi.add_apply, add_zsmul, Finset.sum_add_distrib]
  map_smul' r v := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_zsmul,
    Finset.smul_sum]

/-- Unfolding definition of `CongruenceSubgroup.cuspidalDivisorsMap`. -/
theorem cuspidalDivisorsMap_def {H : Subgroup SL(2, ℤ)} [H.FiniteIndex] {ι : Type*} [Fintype ι]
    (u : ι → ModularForm.modularUnitSubgroup H) (v : ι → ℤ) :
    cuspidalDivisorsMap u v =
      ∑ j : ι, v j • ModularForm.modularUnitDivisorHom H (Additive.ofMul (u j)) := by
  rfl

/-- Evaluation of `CongruenceSubgroup.cuspidalDivisorsMap`. -/
@[simp]
theorem cuspidalDivisorsMap_apply {H : Subgroup SL(2, ℤ)} [H.FiniteIndex] {ι : Type*} [Fintype ι]
    (u : ι → ModularForm.modularUnitSubgroup H) (v : ι → ℤ) :
    cuspidalDivisorsMap u v =
      ∑ j : ι, v j • ModularForm.modularUnitDivisorHom H (Additive.ofMul (u j)) := by
  rfl

/-- The image of `cuspidalDivisorsMap u` always lies in `principalCuspidalDivisors H`. -/
theorem range_cuspidalDivisorsMap_le_principalCuspidalDivisors (H : Subgroup SL(2, ℤ))
    [H.FiniteIndex] {ι : Type*} [Fintype ι] (u : ι → ModularForm.modularUnitSubgroup H) :
    (LinearMap.range (cuspidalDivisorsMap u)).toAddSubgroup ≤ principalCuspidalDivisors H := by
  rintro _ ⟨v, rfl⟩
  rw [cuspidalDivisorsMap_apply]
  refine AddSubgroup.sum_mem _ fun j _ ↦ AddSubgroup.zsmul_mem _ ?_ (v j)
  exact mem_principalCuspidalDivisors.mpr ⟨u j, rfl⟩

/-- If the cusp-order matrix of `u` at `c` has nonzero determinant, then `cuspidalDivisorsMap u`
is injective. -/
theorem cuspidalDivisorsMap_injective_of_det_ne_zero {H : Subgroup SL(2, ℤ)} [H.FiniteIndex]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → (H.map sl2zToPSL2R).CuspOrbit)
    (u : ι → ModularForm.modularUnitSubgroup H)
    (hdet : (Matrix.of fun i j : ι ↦ WeilDivisor.coeff
      ((ModularForm.modularUnitDivisorHom H (Additive.ofMul (u j)) :
        ModularForm.cuspidalDivisors H) : WeilDivisor _) (ofCusp (c i))).det ≠ 0) :
    Function.Injective (cuspidalDivisorsMap u) := by
  let M : Matrix ι ι ℤ := Matrix.of fun i j ↦ WeilDivisor.coeff
    ((ModularForm.modularUnitDivisorHom H (Additive.ofMul (u j)) :
      ModularForm.cuspidalDivisors H) : WeilDivisor _) (ofCusp (c i))
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hMv : M *ᵥ v = 0 := by
    ext i
    have hcoeff := congrArg (fun D : ModularForm.cuspidalDivisors H ↦
      WeilDivisor.coeff (D : WeilDivisor _) (ofCusp (c i))) hv
    rw [cuspidalDivisorsMap_apply] at hcoeff
    have hsum : WeilDivisor.coeff ((∑ j : ι, v j • ModularForm.modularUnitDivisorHom H
        (Additive.ofMul (u j)) : ModularForm.cuspidalDivisors H) :
        WeilDivisor (H.map sl2zToPSL2R).CompactifiedQuotient) (ofCusp (c i)) =
        (M *ᵥ v) i := by
      rw [coe_sum_cuspidalDivisors]
      simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply, WeilDivisor.coeff,
        sum_apply, AddSubgroup.coe_zsmul, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul, mul_comm]
    rw [hsum] at hcoeff
    exact hcoeff
  have hadj : (M.adjugate * M) *ᵥ v = 0 := by
    rw [← Matrix.mulVec_mulVec, hMv, Matrix.mulVec_zero]
  rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at hadj
  ext i
  have hi := congrFun hadj i
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
  exact (mul_eq_zero.mp hi).resolve_left hdet

/-- The index of `(LinearMap.range (cuspidalDivisorsMap u)).toAddSubgroup` in
`ModularForm.cuspidalDivisors H` equals `|det M|`. -/
theorem index_range_cuspidalDivisorsMap_eq_natAbs_det {H : Subgroup SL(2, ℤ)} [H.FiniteIndex]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {c₀ : (H.map sl2zToPSL2R).CuspOrbit}
    {c : ι → (H.map sl2zToPSL2R).CuspOrbit}
    (hc_inj : Function.Injective (Sum.elim (fun _ : Unit ↦ c₀) c))
    (hc_surj : Function.Surjective (Sum.elim (fun _ : Unit ↦ c₀) c))
    (u : ι → ModularForm.modularUnitSubgroup H)
    (hdet : (Matrix.of fun i j : ι ↦ WeilDivisor.coeff
      ((ModularForm.modularUnitDivisorHom H (Additive.ofMul (u j)) :
        ModularForm.cuspidalDivisors H) : WeilDivisor _) (ofCusp (c i))).det ≠ 0) :
    (LinearMap.range (cuspidalDivisorsMap u)).toAddSubgroup.index =
      (Matrix.of fun i j : ι ↦ WeilDivisor.coeff
        ((ModularForm.modularUnitDivisorHom H (Additive.ofMul (u j)) :
          ModularForm.cuspidalDivisors H) : WeilDivisor _) (ofCusp (c i))).det.natAbs := by
  have _ := hdet
  rw [LinearMap.index_range_eq_natAbs_det_toMatrix (Pi.basisFun ℤ ι)
    (cuspidalDivisorsBasis hc_inj hc_surj) (cuspidalDivisorsMap u)]
  congr 2
  ext i j
  simp [LinearMap.toMatrix_apply]

/-- Factorization of `|det M|` as the relative index times `Nat.card (cuspidalGroup H)`. -/
theorem relIndex_cuspidalDivisorsMap_mul_natCard {H : Subgroup SL(2, ℤ)} [H.FiniteIndex]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {c₀ : (H.map sl2zToPSL2R).CuspOrbit}
    {c : ι → (H.map sl2zToPSL2R).CuspOrbit}
    (hc_inj : Function.Injective (Sum.elim (fun _ : Unit ↦ c₀) c))
    (hc_surj : Function.Surjective (Sum.elim (fun _ : Unit ↦ c₀) c))
    (u : ι → ModularForm.modularUnitSubgroup H)
    (hdet : (Matrix.of fun i j : ι ↦ WeilDivisor.coeff
      ((ModularForm.modularUnitDivisorHom H (Additive.ofMul (u j)) :
        ModularForm.cuspidalDivisors H) : WeilDivisor _) (ofCusp (c i))).det ≠ 0) :
    (LinearMap.range (cuspidalDivisorsMap u)).toAddSubgroup.relIndex
        (principalCuspidalDivisors H) * Nat.card (cuspidalGroup H) =
      (Matrix.of fun i j : ι ↦ WeilDivisor.coeff
        ((ModularForm.modularUnitDivisorHom H (Additive.ofMul (u j)) :
          ModularForm.cuspidalDivisors H) : WeilDivisor _) (ofCusp (c i))).det.natAbs := by
  rw [← AddSubgroup.index_eq_card,
    AddSubgroup.relIndex_mul_index (range_cuspidalDivisorsMap_le_principalCuspidalDivisors H u),
    index_range_cuspidalDivisorsMap_eq_natAbs_det hc_inj hc_surj u hdet]

/-- If `u` gives a nonzero determinant of cusp orders, then `cuspidalGroup H` is finite. -/
theorem finite_cuspidalGroup_of_det_ne_zero {H : Subgroup SL(2, ℤ)} [H.FiniteIndex]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {c₀ : (H.map sl2zToPSL2R).CuspOrbit}
    {c : ι → (H.map sl2zToPSL2R).CuspOrbit}
    (hc_inj : Function.Injective (Sum.elim (fun _ : Unit ↦ c₀) c))
    (hc_surj : Function.Surjective (Sum.elim (fun _ : Unit ↦ c₀) c))
    (u : ι → ModularForm.modularUnitSubgroup H)
    (hdet : (Matrix.of fun i j : ι ↦ WeilDivisor.coeff
      ((ModularForm.modularUnitDivisorHom H (Additive.ofMul (u j)) :
        ModularForm.cuspidalDivisors H) : WeilDivisor _) (ofCusp (c i))).det ≠ 0) :
    Finite (cuspidalGroup H) := by
  have hmul := relIndex_cuspidalDivisorsMap_mul_natCard hc_inj hc_surj u hdet
  have hne0 : Nat.card (cuspidalGroup H) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hmul
    exact (Int.natAbs_ne_zero.mpr hdet) hmul.symm
  rw [← AddSubgroup.index_eq_card] at hne0
  have : (principalCuspidalDivisors H).FiniteIndex := ⟨hne0⟩
  infer_instance

/-- The cardinality of `cuspidalGroup H` divides `|det M|`. -/
theorem natCard_cuspidalGroup_dvd_natAbs_det {H : Subgroup SL(2, ℤ)} [H.FiniteIndex]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {c₀ : (H.map sl2zToPSL2R).CuspOrbit}
    {c : ι → (H.map sl2zToPSL2R).CuspOrbit}
    (hc_inj : Function.Injective (Sum.elim (fun _ : Unit ↦ c₀) c))
    (hc_surj : Function.Surjective (Sum.elim (fun _ : Unit ↦ c₀) c))
    (u : ι → ModularForm.modularUnitSubgroup H)
    (hdet : (Matrix.of fun i j : ι ↦ WeilDivisor.coeff
      ((ModularForm.modularUnitDivisorHom H (Additive.ofMul (u j)) :
        ModularForm.cuspidalDivisors H) : WeilDivisor _) (ofCusp (c i))).det ≠ 0) :
    Nat.card (cuspidalGroup H) ∣
      (Matrix.of fun i j : ι ↦ WeilDivisor.coeff
        ((ModularForm.modularUnitDivisorHom H (Additive.ofMul (u j)) :
          ModularForm.cuspidalDivisors H) : WeilDivisor _) (ofCusp (c i))).det.natAbs :=
  ⟨_, (relIndex_cuspidalDivisorsMap_mul_natCard hc_inj hc_surj u hdet).symm.trans (mul_comm _ _)⟩

/-- If `|det M| = 1`, then the cuspidal group `cuspidalGroup H` is trivial. -/
theorem subsingleton_cuspidalGroup_of_natAbs_det_eq_one {H : Subgroup SL(2, ℤ)} [H.FiniteIndex]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {c₀ : (H.map sl2zToPSL2R).CuspOrbit}
    {c : ι → (H.map sl2zToPSL2R).CuspOrbit}
    (hc_inj : Function.Injective (Sum.elim (fun _ : Unit ↦ c₀) c))
    (hc_surj : Function.Surjective (Sum.elim (fun _ : Unit ↦ c₀) c))
    (u : ι → ModularForm.modularUnitSubgroup H)
    (hdet1 : (Matrix.of fun i j : ι ↦ WeilDivisor.coeff
      ((ModularForm.modularUnitDivisorHom H (Additive.ofMul (u j)) :
        ModularForm.cuspidalDivisors H) : WeilDivisor _) (ofCusp (c i))).det.natAbs = 1) :
    Subsingleton (cuspidalGroup H) ∧ Nat.card (cuspidalGroup H) = 1 := by
  have hdet : (Matrix.of fun i j : ι ↦ WeilDivisor.coeff
      ((ModularForm.modularUnitDivisorHom H (Additive.ofMul (u j)) :
        ModularForm.cuspidalDivisors H) : WeilDivisor _) (ofCusp (c i))).det ≠ 0 := by
    intro h0
    simp [h0] at hdet1
  have hdvd : Nat.card (cuspidalGroup H) ∣ 1 :=
    hdet1 ▸ natCard_cuspidalGroup_dvd_natAbs_det hc_inj hc_surj u hdet
  have hcard : Nat.card (cuspidalGroup H) = 1 := Nat.dvd_one.mp hdvd
  exact ⟨(Nat.card_eq_one_iff_unique.mp hcard).1, hcard⟩

/-- If `M.det ≠ 0` and `|det M| = Nat.card (cuspidalGroup H)`, then the modular units `u`
generate the entire group of principal cuspidal divisors. -/
theorem range_cuspidalDivisorsMap_eq_of_natAbs_det_eq_natCard {H : Subgroup SL(2, ℤ)}
    [H.FiniteIndex] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c₀ : (H.map sl2zToPSL2R).CuspOrbit} {c : ι → (H.map sl2zToPSL2R).CuspOrbit}
    (hc_inj : Function.Injective (Sum.elim (fun _ : Unit ↦ c₀) c))
    (hc_surj : Function.Surjective (Sum.elim (fun _ : Unit ↦ c₀) c))
    (u : ι → ModularForm.modularUnitSubgroup H)
    (hdet : (Matrix.of fun i j : ι ↦ WeilDivisor.coeff
      ((ModularForm.modularUnitDivisorHom H (Additive.ofMul (u j)) :
        ModularForm.cuspidalDivisors H) : WeilDivisor _) (ofCusp (c i))).det ≠ 0)
    (hcard : (Matrix.of fun i j : ι ↦ WeilDivisor.coeff
      ((ModularForm.modularUnitDivisorHom H (Additive.ofMul (u j)) :
        ModularForm.cuspidalDivisors H) : WeilDivisor _) (ofCusp (c i))).det.natAbs =
      Nat.card (cuspidalGroup H)) :
    (LinearMap.range (cuspidalDivisorsMap u)).toAddSubgroup = principalCuspidalDivisors H := by
  have hmul := relIndex_cuspidalDivisorsMap_mul_natCard hc_inj hc_surj u hdet
  rw [hcard] at hmul
  have hpos : 0 < Nat.card (cuspidalGroup H) := by
    rw [← hcard]
    exact Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hdet)
  have hrel : (LinearMap.range (cuspidalDivisorsMap u)).toAddSubgroup.relIndex
      (principalCuspidalDivisors H) = 1 :=
    mul_right_cancel₀ hpos.ne' (hmul.trans (one_mul _).symm)
  exact le_antisymm (range_cuspidalDivisorsMap_le_principalCuspidalDivisors H u)
    (AddSubgroup.relIndex_eq_one.mp hrel)

end CongruenceSubgroup

/-! ### Nonvanishing of B_{2, χ} -/

namespace DirichletCharacter

/-- For a primitive even Dirichlet character `χ : DirichletCharacter ℂ N`,
`χ.generalizedBernoulli 2` is nonzero. -/
theorem generalizedBernoulli_two_ne_zero {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) (heven : χ.Even) :
    χ.generalizedBernoulli 2 ≠ 0 := by
  by_cases hχ1 : χ = 1
  · have hN1 : N = 1 := by
      have hc : χ.conductor = N := (isPrimitive_def χ).mp hχ
      rw [hχ1, conductor_one] at hc
      exact hc.symm
    subst hN1
    rw [generalizedBernoulli_modOne]
    norm_num [bernoulli'_two]
  · have hformula := gaussSum_mul_tsum_inv_pow_eq_generalizedBernoulli χ hχ (le_refl 2)
    have hinv_even : χ⁻¹ (-1) = 1 := by
      rw [MulChar.inv_apply_eq_inv', heven, inv_one]
    let f : ℤ → ℂ := fun n ↦ χ⁻¹ (n : ZMod N) * (n : ℂ) ^ (-((2 : ℕ) : ℤ))
    have hf_even : ∀ n : ℤ, f (-n) = f n := fun n ↦ by
      dsimp [f]
      have h1 : χ⁻¹ ((-n : ℤ) : ZMod N) = χ⁻¹ (n : ZMod N) := by
        rw [Int.cast_neg, neg_eq_neg_one_mul, map_mul, hinv_even, one_mul]
      have h2 : ((-n : ℤ) : ℂ) ^ (-2 : ℤ) = (n : ℂ) ^ (-2 : ℤ) := by
        rw [Int.cast_neg, neg_eq_neg_one_mul, mul_zpow, _root_.zpow_neg,
          show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, neg_one_sq, inv_one, one_mul]
      rw [h1, h2]
    have hf_sum : Summable f :=
      (ZMod.hasSum_mul_zpow_neg_bernoulli (fun a : ZMod N ↦ χ⁻¹ a) (le_refl 2)).summable
    have hf0 : f 0 = 0 := by simp [f]
    have htsum_split : ∑' n : ℤ, f n = 2 * LFunction χ⁻¹ 2 := by
      rw [tsum_int_eq_zero_add_two_mul_tsum_pnat hf_even hf_sum, hf0, zero_add, nsmul_eq_mul,
        Nat.cast_ofNat]
      congr 1
      rw [LFunction_eq_LSeries χ⁻¹ (by norm_num : 1 < (2 : ℂ).re), LSeries]
      have hLsum : LSeriesSummable (fun n : ℕ ↦ (χ⁻¹ n : ℂ)) 2 :=
        χ⁻¹.LSeriesSummable_of_one_lt_re (by norm_num)
      rw [Summable.tsum_eq_zero_add hLsum, LSeries.term_zero, zero_add,
        ← tsum_pnat_eq_tsum_succ (f := fun n ↦ LSeries.term (fun k : ℕ ↦ (χ⁻¹ k : ℂ)) 2 n)]
      refine tsum_congr fun n ↦ ?_
      have hn0 : (n : ℕ) ≠ 0 := n.pos.ne'
      simp only [f, LSeries.term_of_ne_zero hn0, Int.cast_natCast, div_eq_mul_inv]
      rw [_root_.zpow_neg, zpow_natCast, show (2 : ℂ) = ((2 : ℕ) : ℂ) by rfl,
        Complex.cpow_natCast]
    have hL_ne0 : LFunction χ⁻¹ 2 ≠ 0 :=
      LFunction_ne_zero_of_one_le_re χ⁻¹ (Or.inr (by norm_num)) (by norm_num)
    have hG_ne0 : gaussSum χ ZMod.stdAddChar ≠ 0 :=
      gaussSum_ne_zero_of_isPrimitive hχ (ZMod.isPrimitive_stdAddChar N)
    have hprod_ne0 : gaussSum χ ZMod.stdAddChar * (∑' n : ℤ, f n) ≠ 0 := by
      rw [htsum_split]
      exact mul_ne_zero hG_ne0 (mul_ne_zero two_ne_zero hL_ne0)
    have hformula' : gaussSum χ ZMod.stdAddChar * (∑' n : ℤ, f n) =
        -(2 * Real.pi * Complex.I) ^ 2 / (((2).factorial : ℂ) * (N : ℂ) ^ (2 - 1)) *
          χ.generalizedBernoulli 2 := hformula
    rw [hformula'] at hprod_ne0
    intro hB0
    apply hprod_ne0
    simp [hB0]

/-- For a prime `p` and a nontrivial even character `χ : DirichletCharacter ℂ p`,
`χ.generalizedBernoulli 2` is nonzero. -/
theorem generalizedBernoulli_two_ne_zero_of_prime {p : ℕ} (hp : p.Prime) [NeZero p]
    {χ : DirichletCharacter ℂ p} (hχ : χ ≠ 1) (heven : χ.Even) :
    χ.generalizedBernoulli 2 ≠ 0 := by
  have hprim : χ.IsPrimitive := by
    rw [isPrimitive_def]
    rcases hp.eq_one_or_self_of_dvd _ (conductor_dvd_level χ) with h1 | hp'
    · exact absurd (eq_one_iff_conductor_eq_one.mpr h1) hχ
    · exact hp'
  exact generalizedBernoulli_two_ne_zero hprim heven

end DirichletCharacter

/-! ### Takagi cuspidal-order formula and unconditional triviality at levels 3 and 5 -/

namespace CongruenceSubgroup

/-- The Takagi cuspidal-order formula expression at level `p`. -/
def takagiCuspidalFormula (p : ℕ) [NeZero p] : ℂ :=
  ((p : ℂ) * ∏ᶠ χ : {χ : DirichletCharacter ℂ p // χ.Even ∧ χ ≠ 1},
    (1 / 4 : ℂ) * χ.val.generalizedBernoulli 2) ^ 2

/-- Unfolding definition of `CongruenceSubgroup.takagiCuspidalFormula`. -/
theorem takagiCuspidalFormula_def (p : ℕ) [NeZero p] :
    takagiCuspidalFormula p =
      ((p : ℂ) * ∏ᶠ χ : {χ : DirichletCharacter ℂ p // χ.Even ∧ χ ≠ 1},
        (1 / 4 : ℂ) * χ.val.generalizedBernoulli 2) ^ 2 := by
  rfl

/-- For every prime `p`, the Takagi cuspidal-order formula `takagiCuspidalFormula p` is nonzero. -/
theorem takagiCuspidalFormula_ne_zero_of_prime {p : ℕ} (hp : p.Prime) [NeZero p] :
    takagiCuspidalFormula p ≠ 0 := by
  classical
  rw [takagiCuspidalFormula_def]
  have : Fintype {χ : DirichletCharacter ℂ p // χ.Even ∧ χ ≠ 1} := Fintype.ofFinite _
  rw [finprod_eq_prod_of_fintype]
  refine pow_ne_zero 2 (mul_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne p)) ?_)
  refine Finset.prod_ne_zero_iff.mpr fun χ _ ↦ mul_ne_zero (by norm_num) ?_
  exact DirichletCharacter.generalizedBernoulli_two_ne_zero_of_prime hp χ.property.2 χ.property.1

/-- Evaluation of the Takagi cuspidal-order formula at `p = 3`: `takagiCuspidalFormula 3 = 9`. -/
theorem takagiCuspidalFormula_three : takagiCuspidalFormula 3 = 9 := by
  have hempty : IsEmpty {χ : DirichletCharacter ℂ 3 // χ.Even ∧ χ ≠ 1} := by
    refine ⟨fun ⟨χ, heven, hne⟩ ↦ hne ?_⟩
    refine DFunLike.ext _ _ fun x ↦ ?_
    fin_cases x
    · change χ 0 = (1 : DirichletCharacter ℂ 3) 0
      rw [MulChar.map_nonunit _ (by decide), MulChar.map_nonunit _ (by decide)]
    · change χ 1 = (1 : DirichletCharacter ℂ 3) 1
      rw [MulChar.map_one, MulChar.map_one]
    · change χ 2 = (1 : DirichletCharacter ℂ 3) 2
      rw [show (2 : ZMod 3) = (-1 : ZMod 3) by decide, heven, MulChar.one_apply isUnit_one.neg]
  rw [takagiCuspidalFormula_def, finprod_of_isEmpty, mul_one]
  norm_num

private def quadCharFive : DirichletCharacter ℂ 5 :=
  MulChar.ofUnitHom
    { toFun := fun u ↦ if (u : ZMod 5) ^ 2 = 1 then 1 else -1
      map_one' := by simp
      map_mul' := fun u v ↦ by
        have hsq (w : (ZMod 5)ˣ) : (w : ZMod 5) ^ 2 = 1 ∨ (w : ZMod 5) ^ 2 = -1 := by
          obtain ⟨a, b, hab, _⟩ := w; revert a b hab; decide
        have hne : (-1 : ZMod 5) ≠ 1 := by decide
        rcases hsq u with hu | hu <;> rcases hsq v with hv | hv <;> simp [mul_pow, hu, hv, hne] }

private theorem quadCharFive_apply_unit (k : ZMod 5) (hk : IsUnit k) :
    quadCharFive k = if k ^ 2 = 1 then 1 else -1 := by
  obtain ⟨u, rfl⟩ := hk
  simp only [quadCharFive, MulChar.ofUnitHom_coe]
  by_cases h : (u : ZMod 5) ^ 2 = 1 <;> simp [h]

private theorem quadCharFive_two : quadCharFive 2 = -1 := by
  rw [quadCharFive_apply_unit 2 (by decide), ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)]

private theorem quadCharFive_three : quadCharFive 3 = -1 := by
  rw [quadCharFive_apply_unit 3 (by decide), ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)]

private theorem quadCharFive_four : quadCharFive 4 = 1 := by
  rw [quadCharFive_apply_unit 4 (by decide),
    ite_eq_left_iff.mpr fun h ↦ absurd (by decide : (4 : ZMod 5) ^ 2 = 1) h]

private theorem quadCharFive_even : quadCharFive.Even := by
  change quadCharFive (-1 : ZMod 5) = 1
  rw [show (-1 : ZMod 5) = 4 by decide, quadCharFive_four]

private theorem quadCharFive_ne_one : quadCharFive ≠ 1 := by
  intro h
  have h2 := congrArg (fun χ : DirichletCharacter ℂ 5 ↦ χ 2) h
  rw [quadCharFive_two, MulChar.one_apply (show IsUnit (2 : ZMod 5) by decide)] at h2
  norm_num at h2

/-- Evaluation of the Takagi cuspidal-order formula at `p = 5`: `takagiCuspidalFormula 5 = 1`. -/
theorem takagiCuspidalFormula_five : takagiCuspidalFormula 5 = 1 := by
  have : Unique {χ : DirichletCharacter ℂ 5 // χ.Even ∧ χ ≠ 1} := by
    refine ⟨⟨⟨quadCharFive, quadCharFive_even, quadCharFive_ne_one⟩⟩, fun ⟨χ, heven, hne⟩ ↦ ?_⟩
    apply Subtype.ext
    have h4 : χ 4 = 1 := by rw [show (4 : ZMod 5) = -1 by decide]; exact heven
    have h2_sq : χ 2 ^ 2 = 1 := by
      rw [← map_pow, show (2 : ZMod 5) ^ 2 = -1 by decide]; exact heven
    have h2 : χ 2 = -1 := by
      rcases sq_eq_one_iff.mp h2_sq with h21 | h2neg
      · exfalso; apply hne
        have h3 : χ 3 = 1 := by
          rw [show (3 : ZMod 5) = (-1 : ZMod 5) * 2 by decide, map_mul, heven, one_mul, h21]
        refine DFunLike.ext _ _ fun x ↦ ?_; fin_cases x
        · change χ 0 = (1 : DirichletCharacter ℂ 5) 0
          rw [MulChar.map_nonunit _ (by decide), MulChar.map_nonunit _ (by decide)]
        · change χ 1 = (1 : DirichletCharacter ℂ 5) 1; rw [MulChar.map_one, MulChar.map_one]
        · change χ 2 = (1 : DirichletCharacter ℂ 5) 2
          rw [h21, MulChar.one_apply (show IsUnit (2 : ZMod 5) by decide)]
        · change χ 3 = (1 : DirichletCharacter ℂ 5) 3
          rw [h3, MulChar.one_apply (show IsUnit (3 : ZMod 5) by decide)]
        · change χ 4 = (1 : DirichletCharacter ℂ 5) 4
          rw [h4, MulChar.one_apply (show IsUnit (4 : ZMod 5) by decide)]
      · exact h2neg
    have h3 : χ 3 = -1 := by
      rw [show (3 : ZMod 5) = (-1 : ZMod 5) * 2 by decide, map_mul, heven, one_mul, h2]
    refine DFunLike.ext _ _ fun x ↦ ?_; fin_cases x
    · change χ 0 = quadCharFive 0
      rw [MulChar.map_nonunit _ (by decide), MulChar.map_nonunit _ (by decide)]
    · change χ 1 = quadCharFive 1; rw [MulChar.map_one, MulChar.map_one]
    · change χ 2 = quadCharFive 2; rw [h2, quadCharFive_two]
    · change χ 3 = quadCharFive 3; rw [h3, quadCharFive_three]
    · change χ 4 = quadCharFive 4; rw [h4, quadCharFive_four]
  have hB : quadCharFive.generalizedBernoulli 2 = (4 / 5 : ℂ) := by
    rw [DirichletCharacter.generalizedBernoulli_eq_pow_mul_sum_bernoulli_eval _ (le_refl 2)]
    have hb (x : ℚ) : (Polynomial.bernoulli 2).eval x = x ^ 2 - x + 1 / 6 := by
      simp [Polynomial.bernoulli_def, Finset.sum_range_succ, Polynomial.eval_monomial]; ring
    have huniv : (Finset.univ : Finset (ZMod 5)) = {0, 1, 2, 3, 4} := by decide
    have hq0 : quadCharFive 0 = 0 := MulChar.map_nonunit _ (by decide)
    have hq1 : quadCharFive 1 = 1 := MulChar.map_one _
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      hq0, hq1, quadCharFive_two, quadCharFive_three, quadCharFive_four,
      show (0 : ZMod 5).val = 0 by decide, show (1 : ZMod 5).val = 1 by decide,
      show (2 : ZMod 5).val = 2 by decide, show (3 : ZMod 5).val = 3 by decide,
      show (4 : ZMod 5).val = 4 by decide, hb, hb, hb, hb, hb]
    norm_num
  have hdef : (default : {χ : DirichletCharacter ℂ 5 // χ.Even ∧ χ ≠ 1}).val = quadCharFive :=
    congrArg Subtype.val
      (Subsingleton.elim _ ⟨quadCharFive, quadCharFive_even, quadCharFive_ne_one⟩)
  rw [takagiCuspidalFormula_def, finprod_unique, hdef, hB]; norm_num

/-! ### Unconditional triviality at levels 3 and 5 -/

private theorem gamma1_eq_gamma_mul_T_zpow (N : ℕ) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma1 N) :
    ∃ h ∈ Gamma N, γ = h * ModularGroup.T ^ (γ 0 1) := by
  let b : ℤ := γ 0 1
  let h : SL(2, ℤ) := γ * ModularGroup.T ^ (-b)
  refine ⟨h, ?_, by dsimp [h, b]; group⟩
  rw [CongruenceSubgroup.Gamma_mem]
  have h1 := (CongruenceSubgroup.Gamma1_mem N γ).mp hγ
  simp only [h, Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, Int.cast_add, Int.cast_mul, Int.cast_neg,
    Int.cast_zero, Int.cast_one, h1.1, h1.2.1, h1.2.2, b]
  refine ⟨by ring, by ring, by ring, by ring⟩

private theorem smul_T_zpow_invariant {f : ℍ → ℂ}
    (hT : ∀ τ : ℍ, f (ModularGroup.T • τ) = f τ) (k : ℤ) (τ : ℍ) :
    f (ModularGroup.T ^ k • τ) = f τ := by
  induction k using Int.induction_on generalizing τ with
  | zero => simp
  | succ n ih => rw [add_comm (n : ℤ) 1, _root_.zpow_add, zpow_one, mul_smul, hT, ih]
  | pred n ih =>
    have hinv : ∀ w : ℍ, f (ModularGroup.T⁻¹ • w) = f w := fun w ↦ by
      simpa [inv_smul_smul] using (hT (ModularGroup.T⁻¹ • w)).symm
    rw [sub_eq_add_neg, add_comm (-(n : ℤ)) (-1), _root_.zpow_add, _root_.zpow_neg_one, mul_smul,
      hinv, ih]

/-- The cuspidal group of `X₁(3)` is trivial. -/
theorem cuspidalGroup_Gamma1_three_trivial :
    Subsingleton (cuspidalGroup (Gamma1 3)) ∧ Nat.card (cuspidalGroup (Gamma1 3)) = 1 := by
  let a : Fin 4 → Fin 2 → ℤ := ![![1, 0], ![1, 1], ![1, 2], ![0, 1]]
  let r : Fin 4 → Fin 2 → ℝ := fun i j ↦ (a i j : ℝ) / 3
  let m : Fin 4 → ℤ := ![6, 6, 6, -6]
  have hr : ∀ i ∈ (Finset.univ : Finset (Fin 4)), ∀ t : Fin 2 → ℤ,
      r i ≠ fun j ↦ (t j : ℝ) := by
    intro i _ t ht
    have hdiv (j : Fin 2) : (3 : ℤ) ∣ a i j := ⟨t j, by
      have hj := congrFun ht j
      exact_mod_cast (by dsimp [r] at hj; linarith : (a i j : ℝ) = 3 * (t j : ℝ))⟩
    fin_cases i <;> first | exact absurd (hdiv 0) (by decide) | exact absurd (hdiv 1) (by decide)
  let f : ℍ → ℂ := fun τ ↦ ∏ i : Fin 4, TauCeti.ModularForm.siegelFunction (r i) τ ^ m i
  have hf_gamma : ∀ h ∈ Gamma 3, ∀ τ : ℍ, f (h • τ) = f τ := fun h hh τ ↦
    TauCeti.ModularForm.prod_siegelFunction_div_zpow_smul_of_mem_Gamma Finset.univ a m
      (by decide) (by decide) (by decide) (by decide) hh τ
  have hr0 : r 0 = ![1 / 3, 0] := by ext j; fin_cases j <;> simp [r, a]
  have hr1 : r 1 = ![1 / 3, 1 / 3] := by ext j; fin_cases j <;> simp [r, a]
  have hr2 : r 2 = ![1 / 3, 2 / 3] := by ext j; fin_cases j <;> simp [r, a]
  have hr3 : r 3 = ![0, 1 / 3] := by ext j; fin_cases j <;> simp [r, a]
  have hf_T : ∀ τ : ℍ, f (ModularGroup.T • τ) = f τ := by
    intro τ
    have hsm : ((ModularGroup.T • τ : ℍ) : ℂ) = (τ : ℂ) + 1 := by
      rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd, Complex.ofReal_one, add_comm]
    change (∏ i : Fin 4,
        TauCeti.ModularForm.siegelFunction (r i) ((ModularGroup.T • τ : ℍ) : ℂ) ^ m i) =
      ∏ i : Fin 4, TauCeti.ModularForm.siegelFunction (r i) τ ^ m i
    rw [hsm, Fin.prod_univ_four, Fin.prod_univ_four, hr0, hr1, hr2, hr3,
      show m 0 = 6 by rfl, show m 1 = 6 by rfl, show m 2 = 6 by rfl, show m 3 = -6 by rfl,
      TauCeti.ModularForm.siegelFunction_third_zero_apply_add_one,
      TauCeti.ModularForm.siegelFunction_third_third_apply_add_one,
      TauCeti.ModularForm.siegelFunction_third_two_thirds_apply_add_one τ.im_pos,
      TauCeti.ModularForm.siegelFunction_zero_third_apply_add_one]
    have h6 : cexp (Real.pi * Complex.I / 6) ^ (6 : ℤ) = -1 := by
      rw [show (6 : ℤ) = (6 : ℕ) by rfl, zpow_natCast, ← exp_natCast_mul,
        show ((6 : ℕ) : ℂ) * (Real.pi * Complex.I / 6) = Real.pi * Complex.I by push_cast; ring,
        Complex.exp_pi_mul_I]
    have h6neg : cexp (Real.pi * Complex.I / 6) ^ (-6 : ℤ) = -1 := by
      rw [_root_.zpow_neg, h6, inv_neg_one]
    have hi6 : (-Complex.I) ^ (6 : ℤ) = -1 := by
      rw [show (6 : ℤ) = (6 : ℕ) by rfl, zpow_natCast]; norm_num
    simp only [mul_zpow, h6, h6neg, hi6]; ring
  have hf_inv : ∀ γ ∈ Gamma1 3, ∀ τ : ℍ, f (γ • τ) = f τ := fun γ hγ τ ↦ by
    obtain ⟨h, hh, hγ_eq⟩ := gamma1_eq_gamma_mul_T_zpow 3 hγ
    rw [hγ_eq, mul_smul, hf_gamma h hh, smul_T_zpow_invariant hf_T]
  obtain ⟨u, hu_mem, hu_eq⟩ := (ModularForm.isModularUnit_def (Gamma1 3) f).mp
    (ModularForm.exists_meromorphicFunction_siegelProd Finset.univ r m hr hf_inv)
  let c₀ : ((Gamma1 3).map sl2zToPSL2R).CuspOrbit := (Gamma1 3).cuspOrbitOfSL2Z ModularGroup.S
  let c : Unit → ((Gamma1 3).map sl2zToPSL2R).CuspOrbit := fun _ ↦ (Gamma1 3).cuspOrbitOfSL2Z 1
  have hc_ne : c () ≠ c₀ := fun h ↦ cuspInftyGamma1Three_ne_cuspZeroGamma1Three <| by
    rw [cuspInftyGamma1Three_def, cuspZeroGamma1Three_def]; exact congrArg ofCusp h
  have hc_inj : Function.Injective (Sum.elim (fun _ : Unit ↦ c₀) c) := by
    rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) h <;> first | rfl | exact absurd h hc_ne | exact absurd h.symm hc_ne
  have hc_surj : Function.Surjective (Sum.elim (fun _ : Unit ↦ c₀) c) := fun C ↦ by
    rcases cuspOrbit_Gamma1_three_eq_one_or_S C with rfl | rfl
    · exact ⟨Sum.inr (), rfl⟩
    · exact ⟨Sum.inl (), rfl⟩
  obtain ⟨D, hDc, hDσ⟩ :=
    ((Gamma1 3).isCuspPoint_map_sl2zToPSL2R_smul_infty 1).exists_cuspDatum
      (σ := (sl2zToPSL2R 1)⁻¹) (inv_smul_smul (sl2zToPSL2R 1) ∞)
  have hDw := cuspDatum_width_Gamma1_eq (Or.inl rfl) 1 D hDσ
  have hDw1 : D.width = 1 := by rw [hDw.1]; norm_num
  obtain ⟨k, hk_ord, hk_real⟩ :=
    ModularForm.order_ofCusp_siegelProd Finset.univ r m hr hu_eq 1 D hDσ
  have hk_eq : k = -1 := by
    rw [hDw1] at hk_real
    have hsum : (∑ i : Fin 4, (m i : ℝ) * bernoulliFun 2 (Int.fract
        ((r i ᵥ* ((1 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).map
          (Int.castRingHom ℝ)) 0))) = -2 := by
      rw [Fin.sum_univ_four, hr0, hr1, hr2, hr3,
        show m 0 = 6 by rfl, show m 1 = 6 by rfl, show m 2 = 6 by rfl, show m 3 = -6 by rfl]
      simp only [Matrix.SpecialLinearGroup.coe_one, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
        Matrix.map_apply, Matrix.one_apply, bernoulliFun_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      norm_num [Int.fract_eq_self]
    rw [hsum] at hk_real
    exact_mod_cast (by push_cast; linarith : (k : ℝ) = ((-1 : ℤ) : ℝ))
  have hcoeff : WeilDivisor.coeff ((ModularForm.modularUnitDivisorHom (Gamma1 3)
      (Additive.ofMul ⟨u, hu_mem⟩) : ModularForm.cuspidalDivisors (Gamma1 3)) : WeilDivisor _)
      (ofCusp (c ())) = -1 := by
    apply WithTop.coe_injective
    have hk_ord' : MeromorphicFunction.order (ofCusp D.cuspOrbit)
        (((Additive.ofMul (⟨u, hu_mem⟩ : ModularForm.modularUnitSubgroup (Gamma1 3))).toMul :
          (MeromorphicFunction ((Gamma1 3).map sl2zToPSL2R).CompactifiedQuotient)ˣ) :
          MeromorphicFunction _) = (k : WithTop ℤ) := hk_ord
    dsimp only [c]
    rw [ModularForm.coeff_modularUnitDivisorHom, ← hDw.2, hk_ord', hk_eq]
  refine subsingleton_cuspidalGroup_of_natAbs_det_eq_one hc_inj hc_surj (fun _ ↦ ⟨u, hu_mem⟩) ?_
  have hdet_eq : (Matrix.of fun i j : Unit ↦ WeilDivisor.coeff
      ((ModularForm.modularUnitDivisorHom (Gamma1 3) (Additive.ofMul (⟨u, hu_mem⟩ :
        ModularForm.modularUnitSubgroup (Gamma1 3))) :
        ModularForm.cuspidalDivisors (Gamma1 3)) : WeilDivisor _) (ofCusp (c i))).det = -1 := by
    rw [Matrix.det_unique]; exact hcoeff
  rw [hdet_eq]; rfl

private def gammaP1Matrix : SL(2, ℤ) :=
  ⟨!![2, 1; 5, 3], by simp [Matrix.det_fin_two_of]⟩

private def gammaQ1Matrix : SL(2, ℤ) :=
  ⟨!![1, 0; 2, 1], by simp [Matrix.det_fin_two_of]⟩

private def siegelFiveVec : Fin 5 ⊕ Fin 5 ⊕ Unit → Fin 2 → ℤ
  | Sum.inl k => ![1, (k : ℤ)]
  | Sum.inr (Sum.inl k) => ![2, (k : ℤ)]
  | Sum.inr (Sum.inr ()) => ![0, 2]

private def siegelFiveR (i : Fin 5 ⊕ Fin 5 ⊕ Unit) (j : Fin 2) : ℝ :=
  (siegelFiveVec i j : ℝ) / 5

private def siegelFiveExp (a b c : ℤ) : Fin 5 ⊕ Fin 5 ⊕ Unit → ℤ
  | Sum.inl _ => a
  | Sum.inr (Sum.inl _) => b
  | Sum.inr (Sum.inr ()) => c

private theorem siegelFiveR_inl (k : Fin 5) :
    siegelFiveR (Sum.inl k) = ![1 / 5, (k : ℝ) / 5] := by
  ext j
  fin_cases j <;> simp [siegelFiveR, siegelFiveVec]

private theorem siegelFiveR_inr_inl (k : Fin 5) :
    siegelFiveR (Sum.inr (Sum.inl k)) = ![2 / 5, (k : ℝ) / 5] := by
  ext j
  fin_cases j <;> simp [siegelFiveR, siegelFiveVec]

private theorem siegelFiveR_inr_inr (x : Unit) :
    siegelFiveR (Sum.inr (Sum.inr x)) = ![0, 2 / 5] := by
  ext j
  fin_cases j <;> simp [siegelFiveR, siegelFiveVec]

private theorem siegelFiveR_not_int (i : Fin 5 ⊕ Fin 5 ⊕ Unit) (t : Fin 2 → ℤ) :
    siegelFiveR i ≠ fun j ↦ (t j : ℝ) := by
  intro ht
  have hdiv (j : Fin 2) : (5 : ℤ) ∣ siegelFiveVec i j := ⟨t j, by
    have hj := congrFun ht j
    exact_mod_cast (by dsimp [siegelFiveR] at hj; linarith :
      (siegelFiveVec i j : ℝ) = 5 * (t j : ℝ))⟩
  rcases i with k | k | ⟨⟩
  · have h0 := hdiv 0; dsimp [siegelFiveVec] at h0; exact absurd h0 (by decide)
  · have h0 := hdiv 0; dsimp [siegelFiveVec] at h0; exact absurd h0 (by decide)
  · have h1 := hdiv 1; dsimp [siegelFiveVec] at h1; exact absurd h1 (by decide)

private theorem siegelFive_E1_add_one (τ : ℂ) (hτ : 0 < τ.im) :
    (∏ k : Fin 5, TauCeti.ModularForm.siegelFunction ![1 / 5, (k : ℝ) / 5] (τ + 1)) =
      cexp (5 * (Real.pi * Complex.I / 6)) * (-cexp (Real.pi * Complex.I / 5)) *
        ∏ k : Fin 5, TauCeti.ModularForm.siegelFunction ![1 / 5, (k : ℝ) / 5] τ := by
  rw [Fin.prod_univ_five, Fin.prod_univ_five,
    show ((0 : Fin 5) : ℝ) = 0 by simp, show ((1 : Fin 5) : ℝ) = 1 by simp,
    show ((2 : Fin 5) : ℝ) = 2 by simp, show ((3 : Fin 5) : ℝ) = 3 by norm_num,
    show ((4 : Fin 5) : ℝ) = 4 by norm_num]
  simp only [zero_div, TauCeti.ModularForm.siegelFunction_apply_add_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have h4 : ![(1 / 5 : ℝ), 1 / 5 + 4 / 5] =
      ![1 / 5, 0] + fun j ↦ ((![0, 1] : Fin 2 → ℤ) j : ℝ) := by ext j; fin_cases j <;> norm_num
  have h01 : ![(1 / 5 : ℝ), 1 / 5 + 0] = ![1 / 5, 1 / 5] := by ext j; fin_cases j <;> norm_num
  have h12 : ![(1 / 5 : ℝ), 1 / 5 + 1 / 5] = ![1 / 5, 2 / 5] := by ext j; fin_cases j <;> norm_num
  have h23 : ![(1 / 5 : ℝ), 1 / 5 + 2 / 5] = ![1 / 5, 3 / 5] := by ext j; fin_cases j <;> norm_num
  have h34 : ![(1 / 5 : ℝ), 1 / 5 + 3 / 5] = ![1 / 5, 4 / 5] := by ext j; fin_cases j <;> norm_num
  rw [h01, h12, h23, h34, h4, TauCeti.ModularForm.siegelFunction_add_intCast ![1 / 5, 0] ![0, 1] hτ]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_zero,
    Int.cast_one, zero_mul, zero_sub, one_mul, mul_neg, neg_neg]
  have h5 : cexp (Real.pi * Complex.I / 6) ^ 5 = cexp (5 * (Real.pi * Complex.I / 6)) := by
    rw [← exp_natCast_mul]; norm_num
  have h15 : cexp (Real.pi * Complex.I * ((1 / 5 : ℝ) : ℂ)) =
      cexp (Real.pi * Complex.I / 5) := by congr 1; push_cast; ring
  rw [h15]; norm_num [← h5]; ring

private theorem siegelFive_E2_add_one (τ : ℂ) (hτ : 0 < τ.im) :
    (∏ k : Fin 5, TauCeti.ModularForm.siegelFunction ![2 / 5, (k : ℝ) / 5] (τ + 1)) =
      cexp (5 * (Real.pi * Complex.I / 6)) * cexp (4 * Real.pi * Complex.I / 5) *
        ∏ k : Fin 5, TauCeti.ModularForm.siegelFunction ![2 / 5, (k : ℝ) / 5] τ := by
  rw [Fin.prod_univ_five, Fin.prod_univ_five,
    show ((0 : Fin 5) : ℝ) = 0 by simp, show ((1 : Fin 5) : ℝ) = 1 by simp,
    show ((2 : Fin 5) : ℝ) = 2 by simp, show ((3 : Fin 5) : ℝ) = 3 by norm_num,
    show ((4 : Fin 5) : ℝ) = 4 by norm_num]
  simp only [zero_div, TauCeti.ModularForm.siegelFunction_apply_add_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have h3 : ![(2 / 5 : ℝ), 2 / 5 + 3 / 5] =
      ![2 / 5, 0] + fun j ↦ ((![0, 1] : Fin 2 → ℤ) j : ℝ) := by ext j; fin_cases j <;> norm_num
  have h4 : ![(2 / 5 : ℝ), 2 / 5 + 4 / 5] =
      ![2 / 5, 1 / 5] + fun j ↦ ((![0, 1] : Fin 2 → ℤ) j : ℝ) := by ext j; fin_cases j <;> norm_num
  have h02 : ![(2 / 5 : ℝ), 2 / 5 + 0] = ![2 / 5, 2 / 5] := by ext j; fin_cases j <;> norm_num
  have h13 : ![(2 / 5 : ℝ), 2 / 5 + 1 / 5] = ![2 / 5, 3 / 5] := by ext j; fin_cases j <;> norm_num
  have h24 : ![(2 / 5 : ℝ), 2 / 5 + 2 / 5] = ![2 / 5, 4 / 5] := by ext j; fin_cases j <;> norm_num
  rw [h02, h13, h24, h3, h4,
    TauCeti.ModularForm.siegelFunction_add_intCast ![2 / 5, 0] ![0, 1] hτ,
    TauCeti.ModularForm.siegelFunction_add_intCast ![2 / 5, 1 / 5] ![0, 1] hτ]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_zero,
    Int.cast_one, zero_mul, zero_sub, one_mul, mul_neg, neg_neg]
  have h5 : cexp (Real.pi * Complex.I / 6) ^ 5 = cexp (5 * (Real.pi * Complex.I / 6)) := by
    rw [← exp_natCast_mul]; norm_num
  have h25 : cexp (Real.pi * Complex.I * ((2 / 5 : ℝ) : ℂ)) =
      cexp (2 * Real.pi * Complex.I / 5) := by congr 1; push_cast; ring
  have h45 : cexp (2 * Real.pi * Complex.I / 5) ^ 2 = cexp (4 * Real.pi * Complex.I / 5) := by
    rw [← exp_natCast_mul]; congr 1; push_cast; ring
  rw [h25]; norm_num [← h5, ← h45]; ring

private theorem siegelFive_F1_add_one (τ : ℂ) :
    TauCeti.ModularForm.siegelFunction ![0, 2 / 5] (τ + 1) =
      cexp (Real.pi * Complex.I / 6) * TauCeti.ModularForm.siegelFunction ![0, 2 / 5] τ := by
  rw [TauCeti.ModularForm.siegelFunction_apply_add_one]; norm_num

private theorem siegelFive_prod_split (a b c : ℤ) (τ : ℂ) :
    (∏ i : Fin 5 ⊕ Fin 5 ⊕ Unit,
        TauCeti.ModularForm.siegelFunction (siegelFiveR i) τ ^ siegelFiveExp a b c i) =
      (∏ k : Fin 5, TauCeti.ModularForm.siegelFunction ![1 / 5, (k : ℝ) / 5] τ) ^ a *
        (∏ k : Fin 5, TauCeti.ModularForm.siegelFunction ![2 / 5, (k : ℝ) / 5] τ) ^ b *
        TauCeti.ModularForm.siegelFunction ![0, 2 / 5] τ ^ c := by
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_unique (ι := Unit)]
  simp only [siegelFiveExp, siegelFiveR_inl, siegelFiveR_inr_inl, siegelFiveR_inr_inr,
    Finset.prod_zpow, mul_assoc]

private theorem siegelFiveProd_T_invariant (a b c : ℤ)
    (hmul : (cexp (5 * (Real.pi * Complex.I / 6)) * (-cexp (Real.pi * Complex.I / 5))) ^ a *
      (cexp (5 * (Real.pi * Complex.I / 6)) * cexp (4 * Real.pi * Complex.I / 5)) ^ b *
      cexp (Real.pi * Complex.I / 6) ^ c = 1) (τ : ℍ) :
    (∏ i : Fin 5 ⊕ Fin 5 ⊕ Unit, TauCeti.ModularForm.siegelFunction (siegelFiveR i)
        ((ModularGroup.T • τ : ℍ) : ℂ) ^ siegelFiveExp a b c i) =
      ∏ i : Fin 5 ⊕ Fin 5 ⊕ Unit,
        TauCeti.ModularForm.siegelFunction (siegelFiveR i) τ ^ siegelFiveExp a b c i := by
  have hsm : ((ModularGroup.T • τ : ℍ) : ℂ) = (τ : ℂ) + 1 := by
    rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd, Complex.ofReal_one, add_comm]
  rw [hsm, siegelFive_prod_split, siegelFive_prod_split,
    siegelFive_E1_add_one τ τ.im_pos, siegelFive_E2_add_one τ τ.im_pos,
    siegelFive_F1_add_one τ]
  calc _ = ((cexp (5 * (Real.pi * Complex.I / 6)) * (-cexp (Real.pi * Complex.I / 5))) ^ a *
        (cexp (5 * (Real.pi * Complex.I / 6)) * cexp (4 * Real.pi * Complex.I / 5)) ^ b *
        cexp (Real.pi * Complex.I / 6) ^ c) *
        ((∏ k : Fin 5, TauCeti.ModularForm.siegelFunction ![1 / 5, (k : ℝ) / 5] τ) ^ a *
        (∏ k : Fin 5, TauCeti.ModularForm.siegelFunction ![2 / 5, (k : ℝ) / 5] τ) ^ b *
        TauCeti.ModularForm.siegelFunction ![0, 2 / 5] τ ^ c) := by
          simp only [mul_zpow]
          ring
    _ = _ := by rw [hmul, one_mul]

private theorem siegelFiveProd_unit (a b c : ℤ)
    (h0 : (5 : ℤ) ∣ 5 * a + 20 * b) (h1 : (5 : ℤ) ∣ 30 * a + 30 * b + 4 * c)
    (h01 : (5 : ℤ) ∣ 10 * a + 20 * b) (h12 : (12 : ℤ) ∣ 5 * a + 5 * b + c)
    (hmul : (cexp (5 * (Real.pi * Complex.I / 6)) * (-cexp (Real.pi * Complex.I / 5))) ^ a *
      (cexp (5 * (Real.pi * Complex.I / 6)) * cexp (4 * Real.pi * Complex.I / 5)) ^ b *
      cexp (Real.pi * Complex.I / 6) ^ c = 1) :
    ∃ u ∈ ModularForm.modularUnitSubgroup (Gamma1 5), ∀ τ : ℍ,
      (u : MeromorphicFunction ((Gamma1 5).map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) =
        ((∏ i : Fin 5 ⊕ Fin 5 ⊕ Unit, TauCeti.ModularForm.siegelFunction (siegelFiveR i) τ ^
          siegelFiveExp a b c i : ℂ) : OnePoint ℂ) := by
  have hsum0 : (∑ i : Fin 5 ⊕ Fin 5 ⊕ Unit, siegelFiveExp a b c i * siegelFiveVec i 0 ^ 2) =
      5 * a + 20 * b := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
    simp [siegelFiveExp, siegelFiveVec]; ring
  have hsum1 : (∑ i : Fin 5 ⊕ Fin 5 ⊕ Unit, siegelFiveExp a b c i * siegelFiveVec i 1 ^ 2) =
      30 * a + 30 * b + 4 * c := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
    simp [siegelFiveExp, siegelFiveVec, Fin.sum_univ_five]; ring
  have hsum01 : (∑ i : Fin 5 ⊕ Fin 5 ⊕ Unit,
      siegelFiveExp a b c i * (siegelFiveVec i 0 * siegelFiveVec i 1)) = 10 * a + 20 * b := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
    simp [siegelFiveExp, siegelFiveVec, Fin.sum_univ_five]; ring
  have hsum12 : (∑ i : Fin 5 ⊕ Fin 5 ⊕ Unit, siegelFiveExp a b c i) = 5 * a + 5 * b + c := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
    simp [siegelFiveExp]; ring
  have hf_gamma : ∀ h ∈ Gamma 5, ∀ τ : ℍ,
      (∏ i : Fin 5 ⊕ Fin 5 ⊕ Unit, TauCeti.ModularForm.siegelFunction (siegelFiveR i)
          ((h • τ : ℍ) : ℂ) ^ siegelFiveExp a b c i) =
        ∏ i : Fin 5 ⊕ Fin 5 ⊕ Unit,
          TauCeti.ModularForm.siegelFunction (siegelFiveR i) τ ^ siegelFiveExp a b c i := by
    intro h hh τ
    exact TauCeti.ModularForm.prod_siegelFunction_div_zpow_smul_of_mem_Gamma Finset.univ
      siegelFiveVec (siegelFiveExp a b c) (by simpa [hsum0] using h0)
      (by simpa [hsum1] using h1) (by simpa [hsum01] using h01) (by simpa [hsum12] using h12) hh τ
  have hf_inv : ∀ γ ∈ Gamma1 5, ∀ τ : ℍ,
      (∏ i : Fin 5 ⊕ Fin 5 ⊕ Unit, TauCeti.ModularForm.siegelFunction (siegelFiveR i)
          ((γ • τ : ℍ) : ℂ) ^ siegelFiveExp a b c i) =
        ∏ i : Fin 5 ⊕ Fin 5 ⊕ Unit,
          TauCeti.ModularForm.siegelFunction (siegelFiveR i) τ ^ siegelFiveExp a b c i := by
    intro γ hγ τ
    obtain ⟨h, hh, hγ_eq⟩ := gamma1_eq_gamma_mul_T_zpow 5 hγ
    rw [hγ_eq, mul_smul, hf_gamma h hh, smul_T_zpow_invariant (f := fun w : ℍ ↦
      ∏ i : Fin 5 ⊕ Fin 5 ⊕ Unit, TauCeti.ModularForm.siegelFunction (siegelFiveR i) w ^
        siegelFiveExp a b c i) (siegelFiveProd_T_invariant a b c hmul)]
  exact (ModularForm.isModularUnit_def (Gamma1 5) _).mp
    (ModularForm.exists_meromorphicFunction_siegelProd Finset.univ siegelFiveR
      (siegelFiveExp a b c) (fun i _ t ↦ siegelFiveR_not_int i t) hf_inv)

private theorem siegelFiveProd_order_at (γ : SL(2, ℤ)) (a b c : ℤ)
    {u : (MeromorphicFunction ((Gamma1 5).map sl2zToPSL2R).CompactifiedQuotient)ˣ}
    (hu_mem : u ∈ ModularForm.modularUnitSubgroup (Gamma1 5))
    (hu_eq : ∀ τ : ℍ,
      (u : MeromorphicFunction ((Gamma1 5).map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) =
        ((∏ i : Fin 5 ⊕ Fin 5 ⊕ Unit, TauCeti.ModularForm.siegelFunction (siegelFiveR i) τ ^
          siegelFiveExp a b c i : ℂ) : OnePoint ℂ))
    {w sum_val expected : ℝ}
    (hw : (5 / Nat.gcd 5 (γ 1 0).natAbs : ℝ) = w)
    (hsum : (∑ i : Fin 5 ⊕ Fin 5 ⊕ Unit, (siegelFiveExp a b c i : ℝ) * bernoulliFun 2
      (Int.fract ((siegelFiveR i ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map
        (Int.castRingHom ℝ)) 0))) = sum_val)
    (hexp : w / 2 * sum_val = expected) :
    (WeilDivisor.coeff ((ModularForm.modularUnitDivisorHom (Gamma1 5)
        (Additive.ofMul ⟨u, hu_mem⟩) : ModularForm.cuspidalDivisors (Gamma1 5)) :
        WeilDivisor _) (ofCusp ((Gamma1 5).cuspOrbitOfSL2Z γ)) : ℝ) = expected := by
  obtain ⟨D, -, hDσ⟩ :=
    ((Gamma1 5).isCuspPoint_map_sl2zToPSL2R_smul_infty γ).exists_cuspDatum
      (σ := (sl2zToPSL2R γ)⁻¹) (inv_smul_smul (sl2zToPSL2R γ) ∞)
  have hDw := cuspDatum_width_Gamma1_eq (Or.inr le_rfl) γ D hDσ
  have hDw_eq : D.width = w := hDw.1.trans hw
  obtain ⟨k, hk_ord, hk_real⟩ := ModularForm.order_ofCusp_siegelProd Finset.univ siegelFiveR
    (siegelFiveExp a b c) (fun i _ t ↦ siegelFiveR_not_int i t) hu_eq γ D hDσ
  have hcoeff : WeilDivisor.coeff ((ModularForm.modularUnitDivisorHom (Gamma1 5)
      (Additive.ofMul ⟨u, hu_mem⟩) : ModularForm.cuspidalDivisors (Gamma1 5)) : WeilDivisor _)
      (ofCusp ((Gamma1 5).cuspOrbitOfSL2Z γ)) = k := by
    apply WithTop.coe_injective
    have hk_ord' : MeromorphicFunction.order (ofCusp D.cuspOrbit)
        (((Additive.ofMul (⟨u, hu_mem⟩ : ModularForm.modularUnitSubgroup (Gamma1 5))).toMul :
          (MeromorphicFunction ((Gamma1 5).map sl2zToPSL2R).CompactifiedQuotient)ˣ) :
          MeromorphicFunction _) = (k : WithTop ℤ) := hk_ord
    rw [ModularForm.coeff_modularUnitDivisorHom, ← hDw.2, hk_ord']
  rw [hcoeff, hk_real, hDw_eq, hsum, hexp]

private theorem siegelFiveProd_orders (a b c : ℤ)
    {u : (MeromorphicFunction ((Gamma1 5).map sl2zToPSL2R).CompactifiedQuotient)ˣ}
    (hu_mem : u ∈ ModularForm.modularUnitSubgroup (Gamma1 5))
    (hu_eq : ∀ τ : ℍ,
      (u : MeromorphicFunction ((Gamma1 5).map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) =
        ((∏ i : Fin 5 ⊕ Fin 5 ⊕ Unit, TauCeti.ModularForm.siegelFunction (siegelFiveR i) τ ^
          siegelFiveExp a b c i : ℂ) : OnePoint ℂ)) :
    (WeilDivisor.coeff ((ModularForm.modularUnitDivisorHom (Gamma1 5)
        (Additive.ofMul ⟨u, hu_mem⟩) : ModularForm.cuspidalDivisors (Gamma1 5)) :
        WeilDivisor _) (ofCusp ((Gamma1 5).cuspOrbitOfSL2Z 1)) : ℝ) =
      ((a : ℝ) - 11 * b + 5 * c) / 60 ∧
    (WeilDivisor.coeff ((ModularForm.modularUnitDivisorHom (Gamma1 5)
        (Additive.ofMul ⟨u, hu_mem⟩) : ModularForm.cuspidalDivisors (Gamma1 5)) :
        WeilDivisor _) (ofCusp ((Gamma1 5).cuspOrbitOfSL2Z gammaP1Matrix)) : ℝ) =
      (-11 * (a : ℝ) + b + 5 * c) / 60 ∧
    (WeilDivisor.coeff ((ModularForm.modularUnitDivisorHom (Gamma1 5)
        (Additive.ofMul ⟨u, hu_mem⟩) : ModularForm.cuspidalDivisors (Gamma1 5)) :
        WeilDivisor _) (ofCusp ((Gamma1 5).cuspOrbitOfSL2Z ModularGroup.S)) : ℝ) =
      (5 * (a : ℝ) + 5 * b - 11 * c) / 60 := by
  refine ⟨?_, ?_, ?_⟩
  · refine siegelFiveProd_order_at 1 a b c hu_mem hu_eq (w := 1)
      (sum_val := ((a : ℝ) - 11 * b + 5 * c) / 30) (by norm_num) ?_ (by ring)
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit),
      Fin.sum_univ_five, Fin.sum_univ_five]
    simp only [siegelFiveExp, siegelFiveR_inl, siegelFiveR_inr_inl, siegelFiveR_inr_inr,
      Matrix.SpecialLinearGroup.coe_one, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      Matrix.map_apply, Matrix.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, eq_intCast, bernoulliFun_two]
    norm_num [Int.fract_eq_self]; ring
  · refine siegelFiveProd_order_at gammaP1Matrix a b c hu_mem hu_eq (w := 1)
      (sum_val := (-11 * (a : ℝ) + b + 5 * c) / 30) (by simp [gammaP1Matrix]) ?_ (by ring)
    have h1 (k : Fin 5) : Int.fract ((siegelFiveR (Sum.inl k) ᵥ*
        (gammaP1Matrix : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) 0) = 2 / 5 := by
      simp only [siegelFiveR_inl, gammaP1Matrix, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
        Matrix.map_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, eq_intCast]
      rw [show (1 / 5 : ℝ) * ((2 : ℤ) : ℝ) + (k : ℝ) / 5 * ((5 : ℤ) : ℝ) =
          2 / 5 + ((k.val : ℤ) : ℝ) by push_cast; ring, Int.fract_add_intCast]
      norm_num [Int.fract_eq_self]
    have h2 (k : Fin 5) : Int.fract ((siegelFiveR (Sum.inr (Sum.inl k)) ᵥ*
        (gammaP1Matrix : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) 0) = 4 / 5 := by
      simp only [siegelFiveR_inr_inl, gammaP1Matrix, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
        Matrix.map_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, eq_intCast]
      rw [show (2 / 5 : ℝ) * ((2 : ℤ) : ℝ) + (k : ℝ) / 5 * ((5 : ℤ) : ℝ) =
          4 / 5 + ((k.val : ℤ) : ℝ) by push_cast; ring, Int.fract_add_intCast]
      norm_num [Int.fract_eq_self]
    have h3 : Int.fract ((siegelFiveR (Sum.inr (Sum.inr ())) ᵥ*
        (gammaP1Matrix : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) 0) = 0 := by
      simp only [siegelFiveR_inr_inr, gammaP1Matrix, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
        Matrix.map_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, eq_intCast]
      rw [show (0 : ℝ) * ((2 : ℤ) : ℝ) + 2 / 5 * ((5 : ℤ) : ℝ) = ((2 : ℤ) : ℝ) by norm_num]
      exact Int.fract_intCast 2
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
    simp only [siegelFiveExp, h1, h2, h3, bernoulliFun_two, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num; ring
  · refine siegelFiveProd_order_at ModularGroup.S a b c hu_mem hu_eq (w := 5)
      (sum_val := ((a : ℝ) + b) / 30 - 11 * c / 150) (by simp) ?_ (by ring)
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit),
      Fin.sum_univ_five, Fin.sum_univ_five]
    simp only [siegelFiveExp, siegelFiveR_inl, siegelFiveR_inr_inl, siegelFiveR_inr_inr,
      ModularGroup.coe_S, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, eq_intCast, Int.cast_zero, Int.cast_one,
      bernoulliFun_two]
    norm_num [Int.fract_eq_self]; ring

/-- The cuspidal group of `X₁(5)` is trivial. -/
theorem cuspidalGroup_Gamma1_five_trivial :
    Subsingleton (cuspidalGroup (Gamma1 5)) ∧ Nat.card (cuspidalGroup (Gamma1 5)) = 1 := by
  let c₀ : ((Gamma1 5).map sl2zToPSL2R).CuspOrbit := (Gamma1 5).cuspOrbitOfSL2Z gammaQ1Matrix
  let c : Fin 3 → ((Gamma1 5).map sl2zToPSL2R).CuspOrbit :=
    ![(Gamma1 5).cuspOrbitOfSL2Z 1, (Gamma1 5).cuspOrbitOfSL2Z gammaP1Matrix,
      (Gamma1 5).cuspOrbitOfSL2Z ModularGroup.S]
  have hne_pair : ∀ (A B : Fin 4), A ≠ B →
      let M : Fin 4 → SL(2, ℤ) := ![gammaQ1Matrix, 1, gammaP1Matrix, ModularGroup.S]
      (Gamma1 5).cuspOrbitOfSL2Z (M A) ≠ (Gamma1 5).cuspOrbitOfSL2Z (M B) := by
    intro A B hAB M h
    have hcval : ∀ X : Fin 4, ((M X 1 0 : ℤ) : ZMod 5) = ![2, 0, 0, 1] X
      | 0 => by simp [M, gammaQ1Matrix]
      | 1 => by simp [M]
      | 2 => by simp only [M, gammaP1Matrix, Fin.isValue, Nat.succ_eq_add_one, Nat.reduceAdd,
          Matrix.cons_val]; decide
      | 3 => by simp [M]
    have hdval : ∀ X : Fin 4, ((M X 1 1 : ℤ) : ZMod 5) = ![1, 1, 3, 0] X
      | 0 => by simp [M, gammaQ1Matrix]
      | 1 => by simp [M]
      | 2 => by simp [M, gammaP1Matrix]
      | 3 => by simp [M]
    rw [TauCeti.cuspOrbitOfSL2Z_Gamma1_eq_iff] at h
    rcases h with ⟨j, ⟨hc, hd⟩ | ⟨hc, hd⟩⟩ <;>
      · rw [hcval A, hcval B] at hc; rw [hcval A, hdval A, hdval B] at hd
        fin_cases A <;> fin_cases B <;> dsimp at hc hd
        all_goals first
          | exact absurd rfl hAB
          | exact absurd hc (by decide)
          | (simp only [mul_zero, add_zero, sub_zero] at hd; exact absurd hd (by decide))
  have hc_inj : Function.Injective (Sum.elim (fun _ : Unit ↦ c₀) c) := by
    intro x y h
    rcases x with ⟨⟩ | i <;> rcases y with ⟨⟩ | j
    · rfl
    · exfalso; apply hne_pair 0 j.succ (Fin.succ_ne_zero j).symm; fin_cases j <;> exact h
    · exfalso; apply hne_pair i.succ 0 (Fin.succ_ne_zero i); fin_cases i <;> exact h
    · by_cases hij : i = j
      · rw [hij]
      · exfalso; apply hne_pair i.succ j.succ (fun h' ↦ hij (Fin.succ_inj.mp h'))
        fin_cases i <;> fin_cases j <;> exact h
  have : Fintype ((Gamma1 5).map sl2zToPSL2R).CuspOrbit := Fintype.ofFinite _
  have hcard : Fintype.card ((Gamma1 5).map sl2zToPSL2R).CuspOrbit =
      Fintype.card (Unit ⊕ Fin 3) := by
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    rw [← Nat.card_eq_fintype_card, TauCeti.card_cuspOrbit_Gamma1_of_prime (p := 5) (by decide)]
    simp
  have hc_surj : Function.Surjective (Sum.elim (fun _ : Unit ↦ c₀) c) :=
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hc_inj, hcard.symm⟩).2
  have hmul0 :
      (cexp (5 * (Real.pi * Complex.I / 6)) * (-cexp (Real.pi * Complex.I / 5))) ^ (1 : ℤ) *
        (cexp (5 * (Real.pi * Complex.I / 6)) * cexp (4 * Real.pi * Complex.I / 5)) ^ (-4 : ℤ) *
        cexp (Real.pi * Complex.I / 6) ^ (15 : ℤ) = 1 := by
    have hexp : cexp (5 * (Real.pi * Complex.I / 6)) * cexp (Real.pi * Complex.I / 5) *
        (cexp (5 * (Real.pi * Complex.I / 6)) ^ (-4 : ℤ) *
          cexp (4 * Real.pi * Complex.I / 5) ^ (-4 : ℤ)) *
        cexp (Real.pi * Complex.I / 6) ^ (15 : ℤ) = -1 := by
      rw [← exp_intCast_mul, ← exp_intCast_mul, ← exp_intCast_mul, ← Complex.exp_add,
        ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
        show 5 * (Real.pi * Complex.I / 6) + Real.pi * Complex.I / 5 +
            (((-4 : ℤ) : ℂ) * (5 * (Real.pi * Complex.I / 6)) +
              ((-4 : ℤ) : ℂ) * (4 * Real.pi * Complex.I / 5)) +
            ((15 : ℤ) : ℂ) * (Real.pi * Complex.I / 6) =
          ((-3 : ℤ) : ℂ) * (Real.pi * Complex.I) by push_cast; ring,
        exp_intCast_mul, Complex.exp_pi_mul_I]
      norm_num
    simp only [mul_zpow, zpow_one]; linear_combination -hexp
  have hmul1 :
      (cexp (5 * (Real.pi * Complex.I / 6)) * (-cexp (Real.pi * Complex.I / 5))) ^ (0 : ℤ) *
        (cexp (5 * (Real.pi * Complex.I / 6)) * cexp (4 * Real.pi * Complex.I / 5)) ^ (5 : ℤ) *
        cexp (Real.pi * Complex.I / 6) ^ (-25 : ℤ) = 1 := by
    simp only [zpow_zero, one_mul, ← Complex.exp_add, ← exp_intCast_mul]
    rw [show ((5 : ℤ) : ℂ) * (5 * (Real.pi * Complex.I / 6) +
          4 * Real.pi * Complex.I / 5) + ((-25 : ℤ) : ℂ) * (Real.pi * Complex.I / 6) =
        ((2 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      exp_intCast_mul, Complex.exp_two_pi_mul_I, _root_.one_zpow]
  have hmul2 :
      (cexp (5 * (Real.pi * Complex.I / 6)) * (-cexp (Real.pi * Complex.I / 5))) ^ (0 : ℤ) *
        (cexp (5 * (Real.pi * Complex.I / 6)) * cexp (4 * Real.pi * Complex.I / 5)) ^ (0 : ℤ) *
        cexp (Real.pi * Complex.I / 6) ^ (60 : ℤ) = 1 := by
    simp only [zpow_zero, one_mul, ← exp_intCast_mul]
    rw [show ((60 : ℤ) : ℂ) * (Real.pi * Complex.I / 6) =
        ((5 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      exp_intCast_mul, Complex.exp_two_pi_mul_I, _root_.one_zpow]
  obtain ⟨u₀, hu₀_mem, hu₀_eq⟩ := siegelFiveProd_unit 1 (-4) 15
    (by decide) (by decide) (by decide) (by decide) hmul0
  obtain ⟨u₁, hu₁_mem, hu₁_eq⟩ := siegelFiveProd_unit 0 5 (-25)
    (by decide) (by decide) (by decide) (by decide) hmul1
  obtain ⟨u₂, hu₂_mem, hu₂_eq⟩ := siegelFiveProd_unit 0 0 60
    (by decide) (by decide) (by decide) (by decide) hmul2
  obtain ⟨ho00, ho10, ho20⟩ := siegelFiveProd_orders 1 (-4) 15 hu₀_mem hu₀_eq
  obtain ⟨ho01, ho11, ho21⟩ := siegelFiveProd_orders 0 5 (-25) hu₁_mem hu₁_eq
  obtain ⟨ho02, ho12, ho22⟩ := siegelFiveProd_orders 0 0 60 hu₂_mem hu₂_eq
  let us : Fin 3 → ModularForm.modularUnitSubgroup (Gamma1 5) :=
    ![⟨u₀, hu₀_mem⟩, ⟨u₁, hu₁_mem⟩, ⟨u₂, hu₂_mem⟩]
  have hm : ∀ i j : Fin 3, WeilDivisor.coeff ((ModularForm.modularUnitDivisorHom (Gamma1 5)
      (Additive.ofMul (us j)) : ModularForm.cuspidalDivisors (Gamma1 5)) : WeilDivisor _)
      (ofCusp (c i)) = ![![2, -3, 5], ![1, -2, 5], ![-3, 5, -11]] i j := by
    intro i j
    apply Int.cast_injective (α := ℝ)
    fin_cases i <;> fin_cases j <;> dsimp [us, c] <;>
      first | exact ho00.trans (by norm_num) | exact ho01.trans (by norm_num) |
        exact ho02.trans (by norm_num) | exact ho10.trans (by norm_num) |
        exact ho11.trans (by norm_num) | exact ho12.trans (by norm_num) |
        exact ho20.trans (by norm_num) | exact ho21.trans (by norm_num) |
        exact ho22.trans (by norm_num)
  refine subsingleton_cuspidalGroup_of_natAbs_det_eq_one hc_inj hc_surj us ?_
  have hdet1 : (Matrix.of fun i j : Fin 3 ↦ WeilDivisor.coeff
      ((ModularForm.modularUnitDivisorHom (Gamma1 5) (Additive.ofMul (us j)) :
        ModularForm.cuspidalDivisors (Gamma1 5)) : WeilDivisor _) (ofCusp (c i))).det = 1 := by
    rw [Matrix.det_fin_three]; simp only [Matrix.of_apply, hm]; norm_num
  rw [hdet1]; rfl

end CongruenceSubgroup

end
