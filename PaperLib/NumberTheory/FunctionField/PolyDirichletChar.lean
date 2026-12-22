/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.FunctionFieldL
public import PaperLib.NumberTheory.ClassFieldHecke.FunctionFieldPNT
public import PaperLib.NumberTheory.FunctionField.ClosedPoint
public import PaperLib.NumberTheory.FunctionField.PolyArith
public import PaperLib.NumberTheory.FunctionField.PowerResidue
public import Mathlib.NumberTheory.MulChar.Basic
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic

import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.Polynomial.DegreeLT
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.FunctionField.RiemannRoch.RatFunc
import TauCeti.RingTheory.ClassGroup.Basic

/-!
# Polynomial Dirichlet Characters, Quadratic Characters, $L$-Polynomials, and Idelic Bridge

This module develops polynomial Dirichlet characters modulo a nonzero polynomial
$F \in \mathbb{F}_q[X]$ over a finite field $\mathbb{F}_q$, quadratic residue characters
$\chi_D$, Dirichlet $L$-polynomials, degree-sum vanishing, and the idelic
Hecke character bridge on $\mathbb{F}_q(X)$:

1. **Polynomial Dirichlet characters (`Polynomial.DirichletChar`, `Polynomial.dirichletEval`,
   `Polynomial.IsPrimitiveDirichletChar`, `Polynomial.quadDirichletChar`)**: multiplicative
   characters on $(\mathbb{F}_q[X] / (F))^\times$, primitivity, existence of primitive lifts,
   and quadratic residue characters $\chi_D(f) = \left(\frac{f}{D_0}\right)_2$.
2. **Dirichlet $L$-polynomials (`Polynomial.dirichletLCoeff`, `Polynomial.dirichletCharLPoly`,
   `Polynomial.dirichletL`, `Polynomial.dirichletLRecipPoly`)**: character orthogonality forces
   $\sum_{\deg f = k,\, f\text{ monic}} \chi(f) = 0$ for all $k \ge \deg F$ when $\chi \neq 1$.
3. **Idelic Hecke bridge (`Polynomial.idelicHeckeCharOfDirichlet`)**: finite-order
   idelic lift $\xi_\chi : \mathbb{A}_{\mathbb{F}_q(X)}^\times \to^* \mathbb{T}$ with conductor
   dividing $(F)$, exact conductor $(F)$ when primitive, and never a norm twist for $\chi \neq 1$.

## References

* M. Rosen, *Number Theory in Function Fields*, GTM 210, Springer, 2002, Chapter 4.
* A. Weil, *Basic Number Theory*, 3rd ed., Springer, 1974.
* Allysa Lumley, *Complex Moments and the distribution of Values of $L(1,\chi_D)$ over Function
  Fields with Applications to Class Numbers*, arXiv:1804.09847 (2018) (source licensed under CC
  BY 4.0).
-/

open TauCeti AlgebraicGeometry IsDedekindDomain
open scoped BigOperators nonZeroDivisors WithZero ValuativeRel

public section

namespace Polynomial

/-! ### 1. Polynomial Dirichlet characters, primitivity, and `quadDirichletChar` -/

section Characters

/-- A polynomial Dirichlet character modulo `F : Fq[X]` with values in `R`. -/
abbrev DirichletChar {Fq : Type*} [Field Fq] (R : Type*) [CommMonoidWithZero R]
    (F : Fq[X]) :=
  MulChar (Fq[X] ⧸ Ideal.span {F}) R

variable {Fq : Type*} [Field Fq] {R : Type*} [CommMonoidWithZero R]

/-- Evaluation of `χ : DirichletChar R F` on `Fq[X]` as a multiplicative hom `Fq[X] →* R`. -/
@[expose] noncomputable def dirichletEval {F : Fq[X]} (χ : DirichletChar R F) : Fq[X] →* R :=
  χ.toMonoidHom.comp (Ideal.Quotient.mk (Ideal.span {F})).toMonoidHom

lemma dirichletEval_def {F : Fq[X]} (χ : DirichletChar R F) (f : Fq[X]) :
    dirichletEval χ f = χ (Ideal.Quotient.mk (Ideal.span {F}) f) := rfl

@[simp, grind =] lemma dirichletEval_one {F : Fq[X]} (χ : DirichletChar R F) :
    dirichletEval χ 1 = 1 := map_one _

@[simp, grind =] lemma dirichletEval_mul {F : Fq[X]} (χ : DirichletChar R F) (f g : Fq[X]) :
    dirichletEval χ (f * g) = dirichletEval χ f * dirichletEval χ g := map_mul _ f g

@[simp, grind =] lemma dirichletEval_pow {F : Fq[X]} (χ : DirichletChar R F) (f : Fq[X])
    (n : ℕ) : dirichletEval χ (f ^ n) = dirichletEval χ f ^ n := map_pow _ f n

lemma isUnit_quotient_mk_span_iff_isCoprime {F f : Fq[X]} :
    IsUnit (Ideal.Quotient.mk (Ideal.span {F}) f) ↔ IsCoprime f F := by
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (u⁻¹ : (Fq[X] ⧸ Ideal.span {F})ˣ).val
    have hmul : Ideal.Quotient.mk (Ideal.span {F}) (f * g) = 1 := by
      rw [map_mul, ← hu, hg, Units.mul_inv]
    rw [← map_one (Ideal.Quotient.mk (Ideal.span {F})), Ideal.Quotient.eq,
      Ideal.mem_span_singleton] at hmul
    obtain ⟨q, hq⟩ := hmul
    exact ⟨g, -q, by calc g * f + (-q) * F = 1 + (f * g - 1 - F * q) := by ring
      _ = 1 := by rw [hq, sub_self, add_zero]⟩
  · rintro ⟨a, b, hab⟩
    refine isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk (Ideal.span {F}) a, ?_⟩
    rw [← map_mul, ← map_one (Ideal.Quotient.mk (Ideal.span {F})), Ideal.Quotient.eq,
      Ideal.mem_span_singleton]
    exact ⟨-b, by linear_combination hab⟩

lemma nontrivial_quotient_span_of_natDegree_pos {F : Fq[X]} (hF : 1 ≤ F.natDegree) :
    Nontrivial (Fq[X] ⧸ Ideal.span {F}) := by
  rw [Ideal.Quotient.nontrivial_iff, ne_eq, Ideal.span_singleton_eq_top]
  intro hu; have := natDegree_eq_zero_of_isUnit hu; omega

@[simp, grind =] lemma dirichletEval_zero {F : Fq[X]} (hF : 1 ≤ F.natDegree)
    (χ : DirichletChar R F) : dirichletEval χ 0 = 0 := by
  have _ := nontrivial_quotient_span_of_natDegree_pos hF
  rw [dirichletEval_def, map_zero]; exact χ.map_zero

/-- When `1 ≤ F.natDegree`, `dirichletEval χ` as a `MonoidWithZeroHom Fq[X] R`. -/
@[expose] noncomputable def dirichletEvalHom {F : Fq[X]} (hF : 1 ≤ F.natDegree)
    (χ : DirichletChar R F) : Fq[X] →*₀ R where
  toFun := dirichletEval χ; map_zero' := dirichletEval_zero hF χ
  map_one' := dirichletEval_one χ; map_mul' := dirichletEval_mul χ

lemma dirichletEval_ne_zero_iff [Nontrivial R] {F : Fq[X]} (χ : DirichletChar R F)
    (f : Fq[X]) : dirichletEval χ f ≠ 0 ↔ IsCoprime f F := by
  rw [dirichletEval_def, MulChar.apply_ne_zero_iff, isUnit_quotient_mk_span_iff_isCoprime]

lemma dirichletEval_eq_zero_iff [Nontrivial R] {F : Fq[X]} (χ : DirichletChar R F)
    (f : Fq[X]) : dirichletEval χ f = 0 ↔ ¬ IsCoprime f F := by
  rw [← (dirichletEval_ne_zero_iff χ f).not, not_not]

/-- `χ` is trivial on constants if `χ(c) = 1` for all `c : Fqˣ`. -/
def IsTrivialOnConstants {F : Fq[X]} (χ : DirichletChar R F) : Prop :=
  ∀ c : Fqˣ, dirichletEval χ (C (c : Fq)) = 1

lemma isTrivialOnConstants_def {F : Fq[X]} (χ : DirichletChar R F) :
    IsTrivialOnConstants χ ↔ ∀ c : Fqˣ, dirichletEval χ (C (c : Fq)) = 1 := Iff.rfl

/-- Canonical quotient map `(Fq[X] ⧸ Ideal.span {F})ˣ →* (Fq[X] ⧸ Ideal.span {G})ˣ` for
`G ∣ F`. -/
@[expose] noncomputable def quotSpanUnitsMap {G F : Fq[X]} (h : G ∣ F) :
    (Fq[X] ⧸ Ideal.span {F})ˣ →* (Fq[X] ⧸ Ideal.span {G})ˣ :=
  Units.map (Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr h)).toMonoidHom

/-- Pull back a `DirichletChar R G` along `G ∣ F` to `DirichletChar R F`. -/
@[expose] noncomputable def changeDirichletLevel {G F : Fq[X]} (h : G ∣ F) :
    DirichletChar R G →* DirichletChar R F where
  toFun ψ := MulChar.ofUnitHom (ψ.toUnitHom.comp (quotSpanUnitsMap h))
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp

lemma changeDirichletLevel_apply_unit {G F : Fq[X]} (h : G ∣ F) (ψ : DirichletChar R G)
    (u : (Fq[X] ⧸ Ideal.span {F})ˣ) :
    changeDirichletLevel h ψ (u : Fq[X] ⧸ Ideal.span {F}) =
      ψ ((quotSpanUnitsMap h u : (Fq[X] ⧸ Ideal.span {G})ˣ) : Fq[X] ⧸ Ideal.span {G}) := by
  rw [changeDirichletLevel]; exact MulChar.ofUnitHom_coe _ _

lemma changeDirichletLevel_eval_of_isCoprime {G F : Fq[X]} (h : G ∣ F) (ψ : DirichletChar R G)
    {a : Fq[X]} (ha : IsCoprime a F) :
    dirichletEval (changeDirichletLevel h ψ) a = dirichletEval ψ a := by
  have haF := isUnit_quotient_mk_span_iff_isCoprime.mpr ha
  rw [dirichletEval_def, ← haF.unit_spec, changeDirichletLevel_apply_unit]; rfl

private lemma quotSpanUnitsMap_trans {A B C : Fq[X]} (hAB : A ∣ B) (hBC : B ∣ C)
    (u : (Fq[X] ⧸ Ideal.span {C})ˣ) :
    quotSpanUnitsMap (dvd_trans hAB hBC) u = quotSpanUnitsMap hAB (quotSpanUnitsMap hBC u) := by
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (u : Fq[X] ⧸ Ideal.span {C})
  apply Units.ext
  change Ideal.Quotient.factor _ (u : Fq[X] ⧸ Ideal.span {C}) =
    Ideal.Quotient.factor _ (Ideal.Quotient.factor _ (u : Fq[X] ⧸ Ideal.span {C}))
  rw [← hx, Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk]

lemma changeDirichletLevel_trans {H G F : Fq[X]} (hHG : H ∣ G) (hGF : G ∣ F)
    (ψ : DirichletChar R H) :
    changeDirichletLevel (dvd_trans hHG hGF) ψ =
      changeDirichletLevel hGF (changeDirichletLevel hHG ψ) := by
  ext u; simp only [changeDirichletLevel_apply_unit]; rw [quotSpanUnitsMap_trans]

/-- `χ` factors through `G` if `G ∣ F` and `χ` is induced from a character modulo `G`. -/
def FactorsThrough {F : Fq[X]} (χ : DirichletChar R F) (G : Fq[X]) : Prop :=
  ∃ (h : G ∣ F) (ψ : DirichletChar R G), χ = changeDirichletLevel h ψ

lemma factorsThrough_iff {F : Fq[X]} (χ : DirichletChar R F) (G : Fq[X]) :
    FactorsThrough χ G ↔ ∃ (h : G ∣ F) (ψ : DirichletChar R G), χ = changeDirichletLevel h ψ :=
  Iff.rfl

private lemma factorsThrough_of_associated {F : Fq[X]} (χ : DirichletChar R F)
    {G H : Fq[X]} (hGH : Associated G H) (hχ : FactorsThrough χ G) : FactorsThrough χ H := by
  obtain ⟨hGF, ψ, rfl⟩ := hχ
  refine ⟨dvd_trans hGH.symm.dvd hGF, changeDirichletLevel hGH.dvd ψ, ?_⟩
  ext u; simp only [changeDirichletLevel_apply_unit]; rw [← quotSpanUnitsMap_trans]

/-- A polynomial Dirichlet character modulo `F` is primitive if it does not factor through any
proper divisor of `F`. -/
def IsPrimitiveDirichletChar {F : Fq[X]} (χ : DirichletChar R F) : Prop :=
  ∀ G : Fq[X], FactorsThrough χ G → F ∣ G

lemma isPrimitiveDirichletChar_iff {F : Fq[X]} (χ : DirichletChar R F) :
    IsPrimitiveDirichletChar χ ↔ ∀ G : Fq[X], FactorsThrough χ G → F ∣ G := Iff.rfl

private lemma monic_inv_lc_mul {P : Fq[X]} (hP : P ≠ 0) :
    (C P.leadingCoeff⁻¹ * P).Monic ∧ Associated (C P.leadingCoeff⁻¹ * P) P := by
  refine ⟨by rw [mul_comm]; exact monic_mul_leadingCoeff_inv hP,
    associated_of_dvd_dvd ⟨C P.leadingCoeff, ?_⟩ ⟨C P.leadingCoeff⁻¹, by ring⟩⟩
  calc P = (C P.leadingCoeff * C P.leadingCoeff⁻¹) * P := by
        rw [← C.map_mul, mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr hP), C_1, one_mul]
    _ = C P.leadingCoeff⁻¹ * P * C P.leadingCoeff := by ring

/-- Every polynomial Dirichlet character modulo `F ≠ 0` is induced by a primitive character modulo
some monic divisor `G ∣ F`. -/
theorem exists_primitive_dirichletChar {F : Fq[X]} (hF : F ≠ 0) (χ : DirichletChar R F) :
    ∃ (G : Fq[X]) (hGF : G ∣ F) (ψ : DirichletChar R G),
      G.Monic ∧ IsPrimitiveDirichletChar ψ ∧ χ = changeDirichletLevel hGF ψ ∧
        (χ ≠ 1 → 1 ≤ G.natDegree ∧ ψ ≠ 1) := by
  let S : Set ℕ := {d : ℕ | ∃ G : Fq[X], G.Monic ∧ FactorsThrough χ G ∧ G.natDegree = d}
  have hS_ne : S.Nonempty := by
    obtain ⟨hF₀m, hF₀a⟩ := monic_inv_lc_mul hF
    refine ⟨_, _, hF₀m, factorsThrough_of_associated χ hF₀a.symm ⟨dvd_refl F, χ, ?_⟩, rfl⟩
    ext u; rw [changeDirichletLevel_apply_unit]
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (u : Fq[X] ⧸ Ideal.span {F})
    congr 1; change (u : Fq[X] ⧸ Ideal.span {F}) =
      Ideal.Quotient.factor _ (u : Fq[X] ⧸ Ideal.span {F}); rw [← hx, Ideal.Quotient.factor_mk]
  obtain ⟨G, hGm, ⟨hGF, ψ, hχ_eq⟩, hG_min⟩ := Nat.sInf_mem hS_ne
  have hG_prim : IsPrimitiveDirichletChar ψ := fun H ⟨hHG, η, hη⟩ ↦ by
    have hH0 : H ≠ 0 := fun h0 ↦ hF (zero_dvd_iff.mp (h0 ▸ dvd_trans hHG hGF))
    obtain ⟨hH₀m, hH₀a⟩ := monic_inv_lc_mul hH0
    have hd_le : G.natDegree ≤ (C H.leadingCoeff⁻¹ * H).natDegree := by
      rw [hG_min]
      exact Nat.sInf_le (s := S) (by
        dsimp only [S]
        exact ⟨_, hH₀m, factorsThrough_of_associated χ hH₀a.symm
          ⟨dvd_trans hHG hGF, η, by rw [hχ_eq, hη, ← changeDirichletLevel_trans hHG hGF η]⟩,
          rfl⟩)
    have hHdeg := natDegree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.mpr hH0)) (p := H)
    obtain ⟨Q, hQ⟩ := hHG
    have hQ0 : Q ≠ 0 := right_ne_zero_of_mul fun h0 ↦
      hF (zero_dvd_iff.mp (by rw [hQ, h0] at hGF; exact hGF))
    have hQdeg : Q.natDegree = 0 := by have := natDegree_mul hH0 hQ0; rw [← hQ] at this; omega
    obtain ⟨uQ, huQ⟩ := isUnit_iff_degree_eq_zero.mpr ((degree_eq_iff_natDegree_eq hQ0).mpr hQdeg)
    exact ⟨(uQ⁻¹ : Fq[X]ˣ), by
      rw [hQ, ← huQ, mul_assoc, Units.mul_inv, mul_one]⟩
  refine ⟨G, hGF, ψ, hGm, hG_prim, hχ_eq, fun hχ1 ↦ ?_⟩
  have hψ1 : ψ ≠ 1 := fun h1 ↦ hχ1 (by rw [hχ_eq, h1]; ext u; simp)
  refine ⟨Nat.pos_of_ne_zero fun hdeg0 ↦ hψ1 ?_, hψ1⟩
  have hG1 : G = 1 := eq_one_of_monic_natDegree_zero hGm hdeg0
  have _ : Subsingleton (Fq[X] ⧸ Ideal.span {G}) := by
    rw [hG1, Ideal.span_singleton_one]; exact Ideal.Quotient.subsingleton_iff.mpr rfl
  ext u; rw [MulChar.one_apply_coe, ← MulChar.coe_toUnitHom, Subsingleton.elim u 1, map_one,
    Units.val_one]

section ComplexFinite

/-- For `F ≠ 0` over a finite field `Fq`, `Fq[X] ⧸ Ideal.span {F}` is finite. -/
theorem finite_quotient_span_of_ne_zero [Finite Fq] {F : Fq[X]} (hF : F ≠ 0) :
    Finite (Fq[X] ⧸ Ideal.span {F}) := by
  have hpos : 0 < Nat.card (Fq[X] ⧸ Ideal.span {F}) := by
    rw [natCard_quotient_span_eq_polyNorm hF, polyNorm_of_ne_zero hF]
    exact pow_pos Nat.card_pos _
  exact Nat.finite_of_card_ne_zero hpos.ne'

/-- On any coprime polynomial `f`, `dirichletEval χ f` has norm `1`. -/
theorem norm_dirichletEval_eq_one_of_isCoprime [Finite Fq] {F : Fq[X]} (hF : F ≠ 0)
    (χ : DirichletChar ℂ F) {f : Fq[X]} (hf : IsCoprime f F) : ‖dirichletEval χ f‖ = 1 := by
  have _ := finite_quotient_span_of_ne_zero hF
  have _ : Fintype (Fq[X] ⧸ Ideal.span {F})ˣ := Fintype.ofFinite _
  have hu := isUnit_quotient_mk_span_iff_isCoprime.mpr hf
  have hpow : (dirichletEval χ f) ^ Fintype.card (Fq[X] ⧸ Ideal.span {F})ˣ = 1 := by
    rw [dirichletEval_def, ← hu.unit_spec, ← χ.pow_apply_coe, χ.pow_card_eq_one,
      MulChar.one_apply_coe]
  exact Complex.norm_eq_one_of_pow_eq_one hpow Fintype.card_ne_zero

/-- Every value of a complex polynomial Dirichlet character modulo `F ≠ 0` has norm `≤ 1`. -/
theorem norm_dirichletEval_le_one [Finite Fq] {F : Fq[X]} (hF : F ≠ 0) (χ : DirichletChar ℂ F)
    (f : Fq[X]) : ‖dirichletEval χ f‖ ≤ 1 := by
  by_cases hf : IsCoprime f F
  · exact (norm_dirichletEval_eq_one_of_isCoprime hF χ hf).le
  · rw [(dirichletEval_eq_zero_iff χ f).mpr hf, norm_zero]; exact zero_le_one

lemma norm_dirichletChar_unit_eq_one [Finite Fq] {F : Fq[X]} (hF : F ≠ 0)
    (χ : DirichletChar ℂ F) (u : (Fq[X] ⧸ Ideal.span {F})ˣ) :
    ‖χ (u : Fq[X] ⧸ Ideal.span {F})‖ = 1 := by
  obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (u : Fq[X] ⧸ Ideal.span {F})
  have h1 := norm_dirichletEval_eq_one_of_isCoprime hF χ
    (isUnit_quotient_mk_span_iff_isCoprime.mp (hf ▸ u.isUnit))
  rwa [dirichletEval_def, hf] at h1

/-- Restriction of `χ : DirichletChar ℂ F` (`F ≠ 0`) to `(Fq[X] ⧸ Ideal.span {F})ˣ →* Circle`.
-/
@[expose] noncomputable def dirichletToCircleUnitHom [Finite Fq] {F : Fq[X]} (hF : F ≠ 0)
    (χ : DirichletChar ℂ F) : (Fq[X] ⧸ Ideal.span {F})ˣ →* Circle where
  toFun u := ⟨χ (u : Fq[X] ⧸ Ideal.span {F}),
    mem_sphere_zero_iff_norm.mpr (norm_dirichletChar_unit_eq_one hF χ u)⟩
  map_one' := Circle.ext (by simp)
  map_mul' a b := Circle.ext (by
    change χ ((a * b : (Fq[X] ⧸ Ideal.span {F})ˣ) : Fq[X] ⧸ Ideal.span {F}) =
      χ (a : Fq[X] ⧸ Ideal.span {F}) * χ (b : Fq[X] ⧸ Ideal.span {F})
    simp [Units.val_mul, map_mul])

@[simp, grind =] lemma coe_dirichletToCircleUnitHom [Finite Fq] {F : Fq[X]} (hF : F ≠ 0)
    (χ : DirichletChar ℂ F) (u : (Fq[X] ⧸ Ideal.span {F})ˣ) :
    (dirichletToCircleUnitHom hF χ u : ℂ) = χ (u : Fq[X] ⧸ Ideal.span {F}) := rfl

lemma not_two_dvd_card_iff_two_ne_zero {F : Type*} [Field F] [Finite F] :
    ¬ 2 ∣ Nat.card F ↔ (2 : F) ≠ 0 := by
  let _ := Fintype.ofFinite F
  refine ⟨fun h h2 ↦ ?_, fun h2 hdvd ↦ ?_⟩
  · have hord : addOrderOf (1 : F) = 2 := (addOrderOf_eq_iff (by norm_num)).mpr
      ⟨by simpa [two_nsmul] using h2, fun m hm hm0 ↦ by interval_cases m; simp⟩
    exact h (hord ▸ addOrderOf_dvd_natCard (1 : F))
  · rw [Nat.card_eq_fintype_card] at hdvd
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card (G := F) 2 hdvd
    have h2x : (2 : F) * x = 0 := by
      simpa [two_nsmul] using ((addOrderOf_eq_iff (by norm_num)).mp hx).1
    exact (mul_eq_zero.mp h2x).elim h2 (by rintro rfl; simp at hx)

private noncomputable def fieldSignToComplexUnits {F : Type*} [Field F] (x : F) : ℂˣ := by
  classical exact if x = 1 then 1 else -1

private lemma fieldSignToComplexUnits_mul {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) {x y : F}
    (hx : x ^ 2 = 1) (hy : y ^ 2 = 1) :
    fieldSignToComplexUnits (x * y) =
      fieldSignToComplexUnits x * fieldSignToComplexUnits y := by
  have h1ne : (1 : F) ≠ -1 := fun h ↦ h2 (by
    rw [← one_add_one_eq_two]; nth_rw 2 [h]; exact add_neg_cancel 1)
  rcases sq_eq_one_iff.mp hx with rfl | rfl <;> rcases sq_eq_one_iff.mp hy with rfl | rfl <;>
    simp [fieldSignToComplexUnits, h1ne.symm]

private lemma monic_inv_lc_mul_dvd_of_mem_span {D p : Fq[X]} (hD : D ≠ 0)
    (hp : p ∈ Ideal.span {D}) : C D.leadingCoeff⁻¹ * D ∣ p := by
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hp
  exact ⟨C D.leadingCoeff * q, by
    calc p = (C D.leadingCoeff⁻¹ * C D.leadingCoeff) * D * q := by
          rw [← C.map_mul, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hD), C_1, one_mul, hq]
      _ = C D.leadingCoeff⁻¹ * D * (C D.leadingCoeff * q) := by ring⟩

private noncomputable def repMod {D : Fq[X]} (u : (Fq[X] ⧸ Ideal.span {D})ˣ) : Fq[X] :=
  (Ideal.Quotient.mk_surjective (u : Fq[X] ⧸ Ideal.span {D})).choose

private lemma mk_repMod {D : Fq[X]} (u : (Fq[X] ⧸ Ideal.span {D})ˣ) :
    Ideal.Quotient.mk (Ideal.span {D}) (repMod u) = u :=
  (Ideal.Quotient.mk_surjective (u : Fq[X] ⧸ Ideal.span {D})).choose_spec

/-- Canonical quadratic Dirichlet character $\chi_D$ modulo `D : Fq[X]` (in odd characteristic),
sending `f` to $\left(\frac{f}{D_0}\right)_2 \in \{0, 1, -1\} \subset \mathbb{C}$ where
$D_0 = \mathrm{lc}(D)^{-1} D$ is the monic associate of `D`. -/
noncomputable def quadDirichletChar [Finite Fq] (D : Fq[X]) : DirichletChar ℂ D := by
  classical
  exact if h : ¬ 2 ∣ Nat.card Fq ∧ D ≠ 0 then
    let D₀ := C D.leadingCoeff⁻¹ * D; have hD₀ : D₀.Monic := (monic_inv_lc_mul h.2).1
    have hd2 : 2 ∣ Nat.card Fq - 1 := by
      have h1 := Finite.one_lt_card (α := Fq)
      have hm := Nat.mod_two_ne_zero.mp (mt Nat.dvd_of_mod_eq_zero h.1); omega
    MulChar.ofUnitHom
      { toFun := fun u ↦ fieldSignToComplexUnits (powerResidueSym 2 (repMod u) D₀)
        map_one' := by
          have hq : repMod (1 : (Fq[X] ⧸ Ideal.span {D})ˣ) - 1 ∈ Ideal.span {D} := by
            rw [← Ideal.Quotient.eq, mk_repMod]; rfl
          rw [powerResidueSym_congr_of_dvd_sub hd2 hD₀ (monic_inv_lc_mul_dvd_of_mem_span h.2 hq),
            powerResidueSym_one_left hd2 hD₀]; simp [fieldSignToComplexUnits]
        map_mul' := fun u v ↦ by
          have hsub : repMod (u * v) - repMod u * repMod v ∈ Ideal.span {D} := by
            rw [← Ideal.Quotient.eq, mk_repMod, map_mul, mk_repMod, mk_repMod]; rfl
          rw [powerResidueSym_congr_of_dvd_sub hd2 hD₀
              (monic_inv_lc_mul_dvd_of_mem_span h.2 hsub), powerResidueSym_mul_left hd2 hD₀]
          have hcop : ∀ w : (Fq[X] ⧸ Ideal.span {D})ˣ, IsCoprime (repMod w) D₀ := fun w ↦ by
            obtain ⟨a, b, hab⟩ := isUnit_quotient_mk_span_iff_isCoprime.mp
              ((mk_repMod w).symm ▸ w.isUnit)
            refine ⟨a, b * C D.leadingCoeff, ?_⟩
            dsimp only [D₀]
            calc a * repMod w + b * C D.leadingCoeff * (C D.leadingCoeff⁻¹ * D)
                = a * repMod w + b * ((C D.leadingCoeff * C D.leadingCoeff⁻¹) * D) := by ring
              _ = 1 := by
                rw [← C.map_mul, mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr h.2), C_1, one_mul, hab]
          exact fieldSignToComplexUnits_mul (not_two_dvd_card_iff_two_ne_zero.mp h.1)
            (powerResidueSym_pow_eq_one hd2 hD₀ (hcop u))
            (powerResidueSym_pow_eq_one hd2 hD₀ (hcop v)) }
  else 1

theorem quadDirichletChar_eval [Finite Fq] {D : Fq[X]} (hq : ¬ 2 ∣ Nat.card Fq) (hD : D ≠ 0)
    (f : Fq[X]) :
    dirichletEval (quadDirichletChar D) f =
      let _ := Classical.decEq Fq
      if powerResidueSym 2 f (C D.leadingCoeff⁻¹ * D) = 0 then 0
      else if powerResidueSym 2 f (C D.leadingCoeff⁻¹ * D) = 1 then 1 else -1 := by
  classical
  have hd2 : 2 ∣ Nat.card Fq - 1 := by
    have := Finite.one_lt_card (α := Fq)
    have := Nat.mod_two_ne_zero.mp (mt Nat.dvd_of_mod_eq_zero hq); omega
  let D₀ := C D.leadingCoeff⁻¹ * D; have hD₀ : D₀.Monic := (monic_inv_lc_mul hD).1
  have hass := (monic_inv_lc_mul hD).2.symm
  have hcop_iff : IsCoprime f D ↔ IsCoprime f D₀ := by
    refine ⟨fun ⟨a, b, hab⟩ ↦ let ⟨u, hu⟩ := hass; ⟨a, b * (u⁻¹ : Fq[X]ˣ), ?_⟩,
      fun ⟨a, b, hab⟩ ↦ let ⟨u, hu⟩ := hass.symm; ⟨a, b * (u⁻¹ : Fq[X]ˣ), ?_⟩⟩
    · calc a * f + b * (u⁻¹ : Fq[X]ˣ) * D₀ = a * f + b * (u⁻¹ : Fq[X]ˣ) * (D * u) := by rw [hu]
        _ = a * f + b * ((↑(u⁻¹ * u : Fq[X]ˣ)) * D) := by rw [Units.val_mul]; ring
        _ = 1 := by rw [inv_mul_cancel, Units.val_one, one_mul, hab]
    · calc a * f + b * (u⁻¹ : Fq[X]ˣ) * D = a * f + b * (u⁻¹ : Fq[X]ˣ) * (D₀ * u) := by rw [hu]
        _ = a * f + b * ((↑(u⁻¹ * u : Fq[X]ˣ)) * D₀) := by rw [Units.val_mul]; ring
        _ = 1 := by rw [inv_mul_cancel, Units.val_one, one_mul, hab]
  by_cases hf : IsCoprime f D
  · have hsym0 := (powerResidueSym_ne_zero_iff hd2 hD₀ f).mpr (hcop_iff.mp hf)
    have hu := isUnit_quotient_mk_span_iff_isCoprime.mpr hf
    have hsub : repMod hu.unit - f ∈ Ideal.span {D} := by
      rw [← Ideal.Quotient.eq, mk_repMod, hu.unit_spec]
    rw [dirichletEval_def, ← hu.unit_spec, quadDirichletChar]
    simp only [hq, hD, not_false_eq_true, ne_eq, and_self, ↓reduceDIte, MulChar.ofUnitHom_coe]
    change (fieldSignToComplexUnits (powerResidueSym 2 (repMod hu.unit) D₀) : ℂ) = _
    rw [powerResidueSym_congr_of_dvd_sub hd2 hD₀ (monic_inv_lc_mul_dvd_of_mem_span hD hsub),
      ite_eq_right hsym0, fieldSignToComplexUnits]
    dsimp only [D₀]; by_cases h1 : powerResidueSym 2 f (C D.leadingCoeff⁻¹ * D) = 1 <;>
      simp [h1]
  · rw [ite_eq_left ((powerResidueSym_eq_zero_iff hd2 hD₀ f).mpr (mt hcop_iff.mpr hf)),
      (dirichletEval_eq_zero_iff (quadDirichletChar D) f).mpr hf]

theorem quadDirichletChar_eval_of_monic [Finite Fq] {D : Fq[X]} (hq : ¬ 2 ∣ Nat.card Fq)
    (hDm : D.Monic) (f : Fq[X]) :
    dirichletEval (quadDirichletChar D) f =
      let _ := Classical.decEq Fq
      if powerResidueSym 2 f D = 0 then 0
      else if powerResidueSym 2 f D = 1 then 1 else -1 := by
  have h := quadDirichletChar_eval hq hDm.ne_zero f
  rwa [hDm.leadingCoeff, inv_one, map_one, one_mul] at h

theorem quadDirichletChar_eval_C [Finite Fq] {D : Fq[X]} (hq : ¬ 2 ∣ Nat.card Fq) (hD : D ≠ 0)
    (c : Fqˣ) :
    dirichletEval (quadDirichletChar D) (C (c : Fq)) =
      let _ := Classical.decEq Fq
      if (c : Fq) ^ (((Nat.card Fq - 1) / 2) * D.natDegree) = 1 then 1 else -1 := by
  classical
  have hd2 : 2 ∣ Nat.card Fq - 1 := by
    have := Finite.one_lt_card (α := Fq)
    have := Nat.mod_two_ne_zero.mp (mt Nat.dvd_of_mod_eq_zero hq); omega
  rw [quadDirichletChar_eval hq hD, powerResidueSym_C_left hd2 (monic_inv_lc_mul hD).1 c.ne_zero,
    natDegree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.mpr hD)),
    ite_eq_right (pow_ne_zero _ c.ne_zero)]

theorem isTrivialOnConstants_quadDirichletChar_iff [Finite Fq] {D : Fq[X]}
    (hq : ¬ 2 ∣ Nat.card Fq) (hD : 1 ≤ D.natDegree) :
    IsTrivialOnConstants (quadDirichletChar D) ↔ Even D.natDegree := by
  classical
  have hD0 : D ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  rw [isTrivialOnConstants_def]; simp_rw [quadDirichletChar_eval_C hq hD0]
  have h1 := Finite.one_lt_card (α := Fq)
  have hm := Nat.mod_two_ne_zero.mp (mt Nat.dvd_of_mod_eq_zero hq)
  have hd2 : 2 ∣ Nat.card Fq - 1 := by omega
  let _ := Fintype.ofFinite Fq
  constructor
  · intro h; by_contra hodd; rw [Nat.not_even_iff_odd] at hodd
    obtain ⟨g, hg⟩ := (inferInstance : IsCyclic Fqˣ).exists_generator
    have hcu : Fintype.card Fqˣ = Nat.card Fq - 1 := by
      rw [Fintype.card_units, Nat.card_eq_fintype_card]
    have hgpow : (g : Fq) ^ ((Nat.card Fq - 1) / 2) ≠ 1 := fun h1' ↦ by
      have hdvd := orderOf_dvd_of_pow_eq_one
        (show g ^ ((Nat.card Fq - 1) / 2) = 1 from Units.ext h1')
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcu] at hdvd
      exact (Nat.le_of_dvd (by omega) hdvd).not_gt (by omega)
    have hpow1 : (g : Fq) ^ (((Nat.card Fq - 1) / 2) * D.natDegree) = 1 := by
      by_contra hne; have hc := h g; rw [ite_eq_right hne] at hc; norm_num at hc
    obtain ⟨k, hk⟩ := hodd
    have hg_sq : (g : Fq) ^ ((Nat.card Fq - 1) / 2 * 2) = 1 := by
      rw [Nat.div_mul_cancel hd2, Nat.card_eq_fintype_card]
      exact FiniteField.pow_card_sub_one_eq_one (g : Fq) g.ne_zero
    have hrem : ((g : Fq) ^ ((Nat.card Fq - 1) / 2 * 2)) ^ k *
        (g : Fq) ^ ((Nat.card Fq - 1) / 2) = 1 := by
      rw [← hpow1, hk, mul_add, mul_one, pow_add, ← pow_mul]; congr 2; ring
    rw [hg_sq, one_pow, one_mul] at hrem; exact hgpow hrem
  · rintro ⟨m, hm⟩ c
    have hpow : (c : Fq) ^ (((Nat.card Fq - 1) / 2) * D.natDegree) = 1 := by
      rw [hm, ← two_mul, ← mul_assoc, Nat.div_mul_cancel hd2, pow_mul, Nat.card_eq_fintype_card,
        FiniteField.pow_card_sub_one_eq_one (c : Fq) c.ne_zero, one_pow]
    rw [ite_eq_left hpow]

private lemma exists_coprime_quad_neg_one_of_dvd [Finite Fq] {D P : Fq[X]}
    (hq : ¬ 2 ∣ Nat.card Fq) (hD : Squarefree D) (hPm : P.Monic) (hPi : Irreducible P)
    (hPD : P ∣ D) :
    ∃ f : Fq[X], IsCoprime f D ∧ dirichletEval (quadDirichletChar D) f = -1 ∧
      ∀ Q : Fq[X], Q ∣ D → IsCoprime P Q → f - 1 ∈ Ideal.span {Q} := by
  classical
  have h1 := Finite.one_lt_card (α := Fq)
  have hm := Nat.mod_two_ne_zero.mp (mt Nat.dvd_of_mod_eq_zero hq)
  have hd2 : 2 ∣ Nat.card Fq - 1 := by omega
  let D₀ := C D.leadingCoeff⁻¹ * D; have hD₀ : D₀.Monic := (monic_inv_lc_mul hD.ne_zero).1
  obtain ⟨Q₀, hQ₀⟩ := dvd_mul_of_dvd_right hPD (C D.leadingCoeff⁻¹)
  have hQ₀m : Q₀.Monic := by
    have hlc := congrArg leadingCoeff hQ₀
    rw [hD₀.leadingCoeff, leadingCoeff_mul, hPm.leadingCoeff, one_mul] at hlc; exact hlc.symm
  have hPQ₀_cop : IsCoprime P Q₀ := hPi.coprime_iff_not_dvd.mpr fun ⟨r, hr⟩ ↦
    hPi.not_isUnit (hD P ⟨C D.leadingCoeff * r, by
      have h1' := congrArg (C D.leadingCoeff * ·) hQ₀
      rw [← mul_assoc, ← C.map_mul, mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr hD.ne_zero),
        C_1, one_mul, hr] at h1'
      linear_combination h1'⟩)
  have _ := PrincipalIdealRing.isMaximal_of_irreducible hPi
  let _ : Field (Fq[X] ⧸ Ideal.span {P}) := Ideal.Quotient.field _
  have _ := finite_quotient_span_of_ne_zero hPi.ne_zero
  let _ : Fintype (Fq[X] ⧸ Ideal.span {P}) := Fintype.ofFinite _
  obtain ⟨g, hg⟩ := (inferInstance : IsCyclic (Fq[X] ⧸ Ideal.span {P})ˣ).exists_generator
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (g : Fq[X] ⧸ Ideal.span {P})
  have hPa : ¬ P ∣ a := fun h ↦ g.ne_zero
    (by rw [← ha, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]; exact h)
  have ha_sym : primePowerResidueSym 2 a P ≠ 1 := fun h1' ↦ by
    obtain ⟨u, hu⟩ := (primePowerResidueSym_eq_one_iff hd2 hPm hPi hPa).mp h1'
    have hu0 : u ≠ 0 := fun h0 ↦ by rw [h0, zero_pow two_ne_zero, ha] at hu; exact g.ne_zero hu.symm
    have hgu : (Units.mk0 u hu0) ^ 2 = g := Units.ext (by simpa [← ha] using hu)
    have hcard_even : 2 ∣ Fintype.card (Fq[X] ⧸ Ideal.span {P})ˣ := by
      have hcardP : Fintype.card (Fq[X] ⧸ Ideal.span {P}) = Nat.card Fq ^ P.natDegree := by
        rw [← Nat.card_eq_fintype_card, natCard_quotient_span_eq_polyNorm hPi.ne_zero,
          polyNorm_of_ne_zero hPi.ne_zero]
      have hp_odd : Nat.card Fq ^ P.natDegree % 2 = 1 := by
        rw [Nat.pow_mod, hm, one_pow, Nat.one_mod]
      rw [Fintype.card_units, hcardP]; omega
    have hpow_half : g ^ (Fintype.card (Fq[X] ⧸ Ideal.span {P})ˣ / 2) = 1 := by
      rw [← hgu, ← pow_mul, Nat.mul_div_cancel' hcard_even, pow_card_eq_one]
    have hdvd_ord := orderOf_dvd_of_pow_eq_one hpow_half
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card] at hdvd_ord
    exact (Nat.div_lt_self Fintype.card_pos (by norm_num)).not_ge
      (Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd Fintype.card_pos hcard_even) (by norm_num))
        hdvd_ord)
  obtain ⟨u₀, v₀, huv⟩ := hPQ₀_cop; let f : Fq[X] := a * (v₀ * Q₀) + u₀ * P
  have hfa : P ∣ f - a := ⟨(1 - a) * u₀, by dsimp only [f]; linear_combination a * huv⟩
  have hf1 : Q₀ ∣ f - 1 := ⟨(a - 1) * v₀, by dsimp only [f]; linear_combination huv⟩
  have hnd : ¬ P ∣ f := fun h ↦ hPa (by have := dvd_sub h hfa; rwa [sub_sub_cancel] at this)
  have hfP_neg1 : powerResidueSym 2 f P = -1 := by
    have hfa2 : primePowerResidueSym 2 f P = primePowerResidueSym 2 a P := by
      simpa [powerResidueSym_of_irreducible _ _ hPm hPi] using
        powerResidueSym_congr_of_dvd_sub hd2 hPm hfa
    rw [powerResidueSym_of_irreducible 2 f hPm hPi]
    exact (sq_eq_one_iff.mp (primePowerResidueSym_pow_eq_one hd2 hPm hPi hnd)).resolve_left
      (fun h1' ↦ ha_sym (hfa2.symm.trans h1'))
  have hfD₀ : powerResidueSym 2 f D₀ = -1 := by
    rw [show D₀ = P * Q₀ from hQ₀, powerResidueSym_mul_right 2 hPm hQ₀m, hfP_neg1,
      (powerResidueSym_congr_of_dvd_sub hd2 hQ₀m hf1).trans (powerResidueSym_one_left hd2 hQ₀m),
      mul_one]
  have h1ne : (1 : Fq) ≠ -1 := fun h ↦ not_two_dvd_card_iff_two_ne_zero.mp hq (by
    rw [← one_add_one_eq_two]; nth_rw 2 [h]; exact add_neg_cancel 1)
  have hcop_D : IsCoprime f D :=
    let ⟨x, y, hxy⟩ := (powerResidueSym_ne_zero_iff hd2 hD₀ f).mp (by
      rw [hfD₀]; exact neg_ne_zero.mpr one_ne_zero)
    ⟨x, y * C D.leadingCoeff⁻¹, by dsimp only [D₀] at hxy; linear_combination hxy⟩
  refine ⟨f, hcop_D, ?_, fun Q hQD hPQ ↦ Ideal.mem_span_singleton.mpr
    ((hPQ.symm.dvd_of_dvd_mul_left (hQ₀ ▸ dvd_mul_of_dvd_right hQD _)).trans hf1)⟩
  rw [quadDirichletChar_eval hq hD.ne_zero f]
  change (if powerResidueSym 2 f D₀ = 0 then (0 : ℂ) else
    if powerResidueSym 2 f D₀ = 1 then 1 else -1) = -1
  rw [hfD₀, ite_eq_right (neg_ne_zero.mpr one_ne_zero), ite_eq_right h1ne.symm]

theorem quadDirichletChar_ne_one_of_squarefree [Finite Fq] {D : Fq[X]} (hq : ¬ 2 ∣ Nat.card Fq)
    (hD : Squarefree D) (hdeg : 1 ≤ D.natDegree) : quadDirichletChar D ≠ 1 := by
  obtain ⟨P₀, hPi₀, hPD⟩ :=
    WfDvdMonoid.exists_irreducible_factor (not_isUnit_of_natDegree_pos D hdeg) hD.ne_zero
  obtain ⟨hPm, hPass⟩ := monic_inv_lc_mul hPi₀.ne_zero
  obtain ⟨f, hf_cop, hf_val, _⟩ := exists_coprime_quad_neg_one_of_dvd hq hD hPm
    (hPass.symm.irreducible hPi₀) (dvd_trans hPass.dvd hPD)
  intro h1; have hv := congrArg (fun χ : DirichletChar ℂ D ↦ dirichletEval χ f) h1
  rw [hf_val, dirichletEval_def,
    MulChar.one_apply (isUnit_quotient_mk_span_iff_isCoprime.mpr hf_cop)] at hv
  norm_num at hv

theorem isPrimitiveDirichletChar_quadDirichletChar [Finite Fq] {D : Fq[X]}
    (hq : ¬ 2 ∣ Nat.card Fq) (hD : Squarefree D) :
    IsPrimitiveDirichletChar (quadDirichletChar D) := by
  intro G ⟨⟨H, hDH⟩, ψ, hψ⟩; by_contra hnot
  have hHu : ¬ IsUnit H := fun hu ↦ hnot ⟨(hu.unit⁻¹ : Fq[X]ˣ), by
    calc G = G * (↑hu.unit * (hu.unit⁻¹ : Fq[X]ˣ)) := by rw [Units.mul_inv, mul_one]
      _ = G * H * (hu.unit⁻¹ : Fq[X]ˣ) := by rw [hu.unit_spec]; ring
      _ = D * (hu.unit⁻¹ : Fq[X]ˣ) := by rw [hDH]⟩
  obtain ⟨P₀, hPi₀, hPH⟩ := WfDvdMonoid.exists_irreducible_factor hHu
    (fun h0 ↦ hD.ne_zero (by rw [hDH, h0, mul_zero]))
  obtain ⟨hPm, hPass⟩ := monic_inv_lc_mul hPi₀.ne_zero
  have hPi : Irreducible (C P₀.leadingCoeff⁻¹ * P₀) := hPass.symm.irreducible hPi₀
  have hPH' := dvd_trans hPass.dvd hPH
  have hPG : ¬ C P₀.leadingCoeff⁻¹ * P₀ ∣ G :=
    fun hPG ↦ hPi.not_isUnit (hD _ (hDH ▸ mul_dvd_mul hPG hPH'))
  obtain ⟨f, hf_cop, hf_val, hf_congr⟩ := exists_coprime_quad_neg_one_of_dvd hq hD hPm hPi
    (hDH ▸ dvd_mul_of_dvd_right hPH' G)
  have hmk : Ideal.Quotient.mk (Ideal.span {G}) f = 1 := by
    rw [← map_one (Ideal.Quotient.mk (Ideal.span {G})), Ideal.Quotient.eq]
    exact hf_congr G ⟨H, by rw [hDH, mul_comm]⟩ (hPi.coprime_iff_not_dvd.mpr hPG)
  have hv := congrArg (fun χ : DirichletChar ℂ D ↦ dirichletEval χ f) hψ
  rw [hf_val, changeDirichletLevel_eval_of_isCoprime ⟨H, hDH⟩ ψ hf_cop, dirichletEval_def, hmk,
    map_one] at hv; norm_num at hv

end ComplexFinite

end Characters

/-! ### 2. Polynomial Dirichlet $L$-series, $L$-polynomials, and Degree-Sum Vanishing -/

section LPolynomials

variable {Fq : Type*} [Field Fq] [Finite Fq]

/-- Degree-`k` coefficient $a_k(\chi) = \sum_{\deg f = k,\, f\text{ monic}} \chi(f)$. -/
@[expose] noncomputable def dirichletLCoeff {F : Fq[X]} (χ : DirichletChar ℂ F) (k : ℕ) : ℂ :=
  ∑ f ∈ monicPolysOfNatDegree Fq k, dirichletEval χ f

lemma dirichletLCoeff_def {F : Fq[X]} (χ : DirichletChar ℂ F) (k : ℕ) :
    dirichletLCoeff χ k = ∑ f ∈ monicPolysOfNatDegree Fq k, dirichletEval χ f := rfl

@[simp, grind =] lemma dirichletLCoeff_zero {F : Fq[X]} (χ : DirichletChar ℂ F) :
    dirichletLCoeff χ 0 = 1 := by
  have huniq : monicPolysOfNatDegree Fq 0 = {1} := by
    ext f; rw [mem_monicPolysOfNatDegree, Finset.mem_singleton]
    exact ⟨fun ⟨hm, hd⟩ ↦ eq_one_of_monic_natDegree_zero hm hd,
      fun h ↦ h ▸ ⟨monic_one, natDegree_one⟩⟩
  rw [dirichletLCoeff_def, huniq, Finset.sum_singleton, dirichletEval_one]

private noncomputable def quotientSpanEquivDegreeLT {F : Fq[X]} (hF : F ≠ 0) :
    (Fq[X] ⧸ Ideal.span {F}) ≃ degreeLT Fq F.natDegree := by
  classical
  let m : Fq[X] := C F.leadingCoeff⁻¹ * F; have hm_mon : m.Monic := (monic_inv_lc_mul hF).1
  have hm_bot : m.degree = (F.natDegree : WithBot ℕ) := by
    rw [degree_eq_natDegree hm_mon.ne_zero,
      natDegree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.mpr hF))]
  refine
    { toFun := Quotient.lift (fun g : Fq[X] ↦ ⟨g %ₘ m, mem_degreeLT.mpr (by
        rw [← hm_bot]; exact degree_modByMonic_lt g hm_mon)⟩)
        fun g₁ g₂ hrel ↦ Subtype.ext (show g₁ %ₘ m = g₂ %ₘ m by
          obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (Quotient.sound hrel))
          have hsub : g₁ = g₂ + m * (C F.leadingCoeff * q) := by
            dsimp only [m]
            calc g₁ = g₂ + F * q := by linear_combination hq
              _ = g₂ + (C F.leadingCoeff⁻¹ * C F.leadingCoeff) * F * q := by
                rw [← C.map_mul, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hF), C_1, one_mul]
              _ = g₂ + (C F.leadingCoeff⁻¹ * F) * (C F.leadingCoeff * q) := by ring
          rw [hsub, add_modByMonic,
            (modByMonic_eq_zero_iff_dvd hm_mon).mpr (dvd_mul_right _ _), add_zero])
      invFun := fun r ↦ Ideal.Quotient.mk (Ideal.span {F}) r.val
      left_inv := fun x ↦ by
        obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
        change Ideal.Quotient.mk (Ideal.span {F}) (g %ₘ m) = _
        rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
        refine ⟨-(C F.leadingCoeff⁻¹ * (g /ₘ m)), ?_⟩
        have h1 := modByMonic_add_div g m
        have h2 : m * (g /ₘ m) = F * (C F.leadingCoeff⁻¹ * (g /ₘ m)) := by dsimp [m]; ring
        linear_combination h1 + h2
      right_inv := fun r ↦ Subtype.ext (by
        change r.val %ₘ m = r.val
        refine (modByMonic_eq_self_iff hm_mon).mpr
            (by rw [hm_bot]; exact mem_degreeLT.mp r.property)) }

/-- For `F ≠ 0` and `F.natDegree ≤ k`, summing `dirichletEval χ` over monic polynomials of
degree `k` equals `|Fq| ^ (k - F.natDegree) * ∑ a : Fq[X] ⧸ Ideal.span {F}, χ a`. -/
theorem sum_monicPolysOfNatDegree_dirichletEval_of_le {F : Fq[X]} (hF : F ≠ 0)
    (χ : DirichletChar ℂ F) {k : ℕ} (hk : F.natDegree ≤ k) :
    dirichletLCoeff χ k =
      let _ : Finite (Fq[X] ⧸ Ideal.span {F}) := finite_quotient_span_of_ne_zero hF
      let _ := Fintype.ofFinite (Fq[X] ⧸ Ideal.span {F})
      (Nat.card Fq : ℂ) ^ (k - F.natDegree) * ∑ a : Fq[X] ⧸ Ideal.span {F}, χ a := by
  classical
  have _ := finite_quotient_span_of_ne_zero hF
  let _ : Fintype (Fq[X] ⧸ Ideal.span {F}) := Fintype.ofFinite _
  let _ : Fintype (Fin (k - F.natDegree) → Fq) := Fintype.ofFinite _
  let _ : Fintype (degreeLT Fq (k - F.natDegree)) := Fintype.ofEquiv
    (Fin (k - F.natDegree) → Fq) (degreeLTEquiv Fq (k - F.natDegree)).symm.toEquiv
  let eQ := quotientSpanEquivDegreeLT hF
  let Φ : degreeLT Fq (k - F.natDegree) × (Fq[X] ⧸ Ideal.span {F}) → Fq[X] :=
    fun p ↦ X ^ k + p.1.val * F + (eQ p.2).val
  have hdeg_lt : ∀ p : degreeLT Fq (k - F.natDegree) × (Fq[X] ⧸ Ideal.span {F}),
      (p.1.val * F + (eQ p.2).val).degree < (k : WithBot ℕ) := fun p ↦ by
    refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_
      ((mem_degreeLT.mp (eQ p.2).property).trans_le (WithBot.coe_le_coe.mpr hk)))
    rcases eq_or_ne p.1.val 0 with h0 | h0
    · rw [h0, zero_mul, degree_zero]; exact WithBot.bot_lt_coe k
    · rw [degree_mul, degree_eq_natDegree hF, degree_eq_natDegree h0]
      have hlt : p.1.val.natDegree < k - F.natDegree := by
        have hm := mem_degreeLT.mp p.1.property; rw [degree_eq_natDegree h0] at hm; exact_mod_cast
            hm
      exact_mod_cast (by omega : p.1.val.natDegree + F.natDegree < k)
  have hΦ_mem : ∀ p ∈ (Finset.univ :
      Finset (degreeLT Fq (k - F.natDegree) × (Fq[X] ⧸ Ideal.span {F}))),
      Φ p ∈ monicPolysOfNatDegree Fq k := fun p _ ↦ by
    rw [mem_monicPolysOfNatDegree,
      show Φ p = X ^ k + (p.1.val * F + (eQ p.2).val) by dsimp [Φ]; ring]
    exact ⟨(monic_X_pow k).add_of_left ((hdeg_lt p).trans_le (by rw [degree_X_pow])),
      by rw [natDegree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact hdeg_lt p),
        natDegree_X_pow]⟩
  have hΦ_inj : ∀ p₁ ∈ Finset.univ, ∀ p₂ ∈ Finset.univ, Φ p₁ = Φ p₂ → p₁ = p₂ := by
    intro ⟨Q₁, a₁⟩ _ ⟨Q₂, a₂⟩ _ heq
    have hdiff : (Q₁.val - Q₂.val) * F = (eQ a₂).val - (eQ a₁).val := by
      dsimp [Φ] at heq; linear_combination heq
    have hQeq : Q₁ = Q₂ := by
      by_contra hne
      have hdegL : F.natDegree ≤ ((Q₁.val - Q₂.val) * F).natDegree := by
        rw [natDegree_mul (sub_ne_zero.mpr (fun h ↦ hne (Subtype.ext h))) hF]; omega
      have hdegR : ((eQ a₂).val - (eQ a₁).val).degree < (F.natDegree : WithBot ℕ) :=
        lt_of_le_of_lt (degree_sub_le _ _)
          (max_lt (mem_degreeLT.mp (eQ a₂).property) (mem_degreeLT.mp (eQ a₁).property))
      have hne_mul : (Q₁.val - Q₂.val) * F ≠ 0 :=
        mul_ne_zero (sub_ne_zero.mpr fun h ↦ hne (Subtype.ext h)) hF
      rw [← hdiff, degree_eq_natDegree hne_mul] at hdegR
      have hdegR' : ((Q₁.val - Q₂.val) * F).natDegree < F.natDegree := by exact_mod_cast hdegR
      omega
    subst hQeq
    exact Prod.ext rfl (eQ.injective (Subtype.ext (sub_eq_zero.mp (by rw [← hdiff]; simp)).symm))
  have hΦ_surj : ∀ f ∈ monicPolysOfNatDegree Fq k, ∃ p, p ∈ Finset.univ ∧ Φ p = f := by
    intro f hf; obtain ⟨hfm, hfdeg⟩ := (mem_monicPolysOfNatDegree k).mp hf
    let m : Fq[X] := C F.leadingCoeff⁻¹ * F; have hm_mon : m.Monic := (monic_inv_lc_mul hF).1
    have hm_bot : m.degree = (F.natDegree : WithBot ℕ) := by
      rw [degree_eq_natDegree hm_mon.ne_zero,
        natDegree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.mpr hF))]
    let g : Fq[X] := f - X ^ k
    have hg_deg : g.degree < (k : WithBot ℕ) := by
      rw [degree_lt_iff_coeff_zero]; intro i hi; simp only [g, coeff_sub, coeff_X_pow]
      split_ifs with hik
      · rw [hik, ← hfdeg, hfm.coeff_natDegree, sub_self]
      · rw [coeff_eq_zero_of_natDegree_lt (by omega), sub_zero]
    let Q₀ : Fq[X] := C F.leadingCoeff⁻¹ * (g /ₘ m); let r₀ : Fq[X] := g %ₘ m
    have hQ₀_mem : Q₀ ∈ degreeLT Fq (k - F.natDegree) := by
      rw [mem_degreeLT]; rcases eq_or_ne (g /ₘ m) 0 with hq0 | hq0
      · simp [Q₀, hq0]
      · have hmul_lt : (m * (g /ₘ m)).degree < (k : WithBot ℕ) := by
          have hdiv := modByMonic_add_div g m
          rw [show m * (g /ₘ m) = g - r₀ from
            calc m * (g /ₘ m) = (r₀ + m * (g /ₘ m)) - r₀ := by ring
              _ = g - r₀ := by dsimp [r₀]; rw [hdiv]]
          exact lt_of_le_of_lt (degree_sub_le _ _) (max_lt hg_deg
            ((degree_modByMonic_lt g hm_mon).trans_le (by
              rw [hm_bot]; exact WithBot.coe_le_coe.mpr hk)))
        rw [degree_mul, hm_bot, degree_eq_natDegree hq0] at hmul_lt
        have hlt_nat : F.natDegree + (g /ₘ m).natDegree < k := by exact_mod_cast hmul_lt
        rw [show Q₀.degree = (g /ₘ m).degree from
          degree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.mpr hF)), degree_eq_natDegree hq0]
        exact_mod_cast (by omega : (g /ₘ m).natDegree < k - F.natDegree)
    have hr₀_mem : r₀ ∈ degreeLT Fq F.natDegree := by
      rw [mem_degreeLT, ← hm_bot]; exact degree_modByMonic_lt g hm_mon
    refine ⟨(⟨Q₀, hQ₀_mem⟩, eQ.symm ⟨r₀, hr₀_mem⟩), Finset.mem_univ _, ?_⟩
    dsimp only [Φ]; rw [congrArg Subtype.val (eQ.apply_symm_apply ⟨r₀, hr₀_mem⟩)]
    have h1 := modByMonic_add_div g m; have h2 : Q₀ * F = m * (g /ₘ m) := by dsimp [Q₀, m]; ring
    calc X ^ k + Q₀ * F + r₀ = X ^ k + (r₀ + m * (g /ₘ m)) := by rw [h2]; ring
      _ = X ^ k + g := by rw [h1]
      _ = f := by dsimp [g]; ring
  rw [dirichletLCoeff_def, ← Finset.sum_bij (fun p _ ↦ Φ p) hΦ_mem hΦ_inj
      (fun f hf ↦ let ⟨p, hp, hpe⟩ := hΦ_surj f hf; ⟨p, hp, hpe⟩) (fun _ _ ↦ rfl),
    Fintype.sum_prod_type, Finset.sum_comm]
  have hterm : ∀ (a : Fq[X] ⧸ Ideal.span {F}) (Q : degreeLT Fq (k - F.natDegree)),
      dirichletEval χ (Φ (Q, a)) = χ (Ideal.Quotient.mk (Ideal.span {F}) (X ^ k) + a) :=
    fun a Q ↦ by
      dsimp only [Φ]
      have hF0 : Ideal.Quotient.mk (Ideal.span {F}) F = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      rw [dirichletEval_def, RingHom.map_add, RingHom.map_add, RingHom.map_mul, hF0, mul_zero,
        add_zero]
      change χ (Ideal.Quotient.mk (Ideal.span {F}) (X ^ k) + eQ.symm (eQ a)) = _
      rw [eQ.symm_apply_apply]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_eq_nat_card]
  have hcard_LT : Nat.card (degreeLT Fq (k - F.natDegree)) = Nat.card Fq ^ (k - F.natDegree) := by
    rw [Nat.card_congr (degreeLTEquiv Fq (k - F.natDegree)).toEquiv, Nat.card_fun, Nat.card_fin]
  rw [hcard_LT]; simp_rw [nsmul_eq_mul]; rw [← Finset.mul_sum]; push_cast
  rw [← Equiv.sum_comp (Equiv.addLeft (Ideal.Quotient.mk (Ideal.span {F}) (X ^ k))) (fun a ↦ χ a)]
  rfl

/-- **Character degree-sum vanishing**: for `F ≠ 0` and `χ ≠ 1`,
$\sum_{\deg f = k,\, f\text{ monic}} \chi(f) = 0$ whenever $k \ge \deg F$. -/
theorem dirichletLCoeff_eq_zero_of_ne_one {F : Fq[X]} (hF : F ≠ 0) {χ : DirichletChar ℂ F}
    (hχ : χ ≠ 1) {k : ℕ} (hk : F.natDegree ≤ k) : dirichletLCoeff χ k = 0 := by
  have _ := finite_quotient_span_of_ne_zero hF
  let _ : Fintype (Fq[X] ⧸ Ideal.span {F}) := Fintype.ofFinite _
  rw [sum_monicPolysOfNatDegree_dirichletEval_of_le hF χ hk]; dsimp only
  rw [MulChar.sum_eq_zero_of_ne_one hχ, mul_zero]

/-- Formal Dirichlet $L$-series $\sum_{k=0}^\infty a_k(\chi) u^k \in \mathbb{C}\llbracket u
\rrbracket$. -/
@[expose] noncomputable def dirichletLSeries {F : Fq[X]} (χ : DirichletChar ℂ F) :
    PowerSeries ℂ := PowerSeries.mk (dirichletLCoeff χ)

@[simp, grind =] lemma coeff_dirichletLSeries {F : Fq[X]} (χ : DirichletChar ℂ F) (k : ℕ) :
    PowerSeries.coeff k (dirichletLSeries χ) = dirichletLCoeff χ k := PowerSeries.coeff_mk k _

/-- Dirichlet $L$-polynomial $\sum_{k=0}^{\deg F - 1} a_k(\chi) u^k \in \mathbb{C}[u]$. -/
@[expose] noncomputable def dirichletCharLPoly {F : Fq[X]} (χ : DirichletChar ℂ F) : Polynomial ℂ :=
  ∑ k ∈ Finset.range F.natDegree, monomial k (dirichletLCoeff χ k)

lemma dirichletCharLPoly_def {F : Fq[X]} (χ : DirichletChar ℂ F) :
    dirichletCharLPoly χ = ∑ k ∈ Finset.range F.natDegree, monomial k (dirichletLCoeff χ k) := rfl

@[simp, grind =] lemma coeff_dirichletCharLPoly {F : Fq[X]} (χ : DirichletChar ℂ F) (k : ℕ) :
    (dirichletCharLPoly χ).coeff k = if k < F.natDegree then dirichletLCoeff χ k else 0 := by
  rw [dirichletCharLPoly, finsetSum_coeff]
  simp only [coeff_monomial_apply, Finset.sum_ite_eq, Finset.mem_range]

@[grind =] lemma coeff_zero_dirichletCharLPoly {F : Fq[X]} (hF : 1 ≤ F.natDegree)
    (χ : DirichletChar ℂ F) : (dirichletCharLPoly χ).coeff 0 = 1 := by
  rw [coeff_dirichletCharLPoly, ite_eq_left (by omega : 0 < F.natDegree), dirichletLCoeff_zero]

lemma dirichletCharLPoly_ne_zero {F : Fq[X]} (hF : 1 ≤ F.natDegree) (χ : DirichletChar ℂ F) :
    dirichletCharLPoly χ ≠ 0 := fun h0 ↦ by
  have hc := congrArg (fun p : Polynomial ℂ ↦ p.coeff 0) h0
  rw [coeff_zero_dirichletCharLPoly hF χ, coeff_zero] at hc; exact one_ne_zero hc

theorem natDegree_dirichletCharLPoly_lt {F : Fq[X]} (hF : 1 ≤ F.natDegree) (χ : DirichletChar ℂ F) :
    (dirichletCharLPoly χ).natDegree < F.natDegree :=
  (natDegree_lt_iff_degree_lt (dirichletCharLPoly_ne_zero hF χ)).mpr (by
    rw [degree_lt_iff_coeff_zero]; intro m hm
    rw [coeff_dirichletCharLPoly, ite_eq_right (not_lt.mpr hm)])

theorem natDegree_dirichletCharLPoly_le {F : Fq[X]} (hF : 1 ≤ F.natDegree) (χ : DirichletChar ℂ F) :
    (dirichletCharLPoly χ).natDegree ≤ F.natDegree - 1 := by
  have := natDegree_dirichletCharLPoly_lt hF χ; omega

theorem coe_dirichletCharLPoly {F : Fq[X]} (hF : F ≠ 0) {χ : DirichletChar ℂ F} (hχ : χ ≠ 1) :
    (dirichletCharLPoly χ : PowerSeries ℂ) = dirichletLSeries χ := by
  ext k; rw [coeff_coe, coeff_dirichletCharLPoly, coeff_dirichletLSeries]
  split_ifs with hk
  · rfl
  · exact (dirichletLCoeff_eq_zero_of_ne_one hF hχ (not_lt.mp hk)).symm

/-- Analytic Dirichlet $L$-function $L(s, \chi) = \sum_{k=0}^\infty a_k(\chi) q^{-ks}$. -/
@[expose] noncomputable def dirichletL {F : Fq[X]} (χ : DirichletChar ℂ F) (s : ℂ) : ℂ :=
  ∑' k : ℕ, dirichletLCoeff χ k * (Nat.card Fq : ℂ) ^ (-(k : ℂ) * s)

lemma dirichletL_def {F : Fq[X]} (χ : DirichletChar ℂ F) (s : ℂ) :
    dirichletL χ s = ∑' k : ℕ, dirichletLCoeff χ k * (Nat.card Fq : ℂ) ^ (-(k : ℂ) * s) := rfl

theorem dirichletL_eq_eval {F : Fq[X]} (hF : F ≠ 0) {χ : DirichletChar ℂ F} (hχ : χ ≠ 1)
    (s : ℂ) : dirichletL χ s = (dirichletCharLPoly χ).eval ((Nat.card Fq : ℂ) ^ (-s)) := by
  have hq0 : (Nat.card Fq : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [dirichletL, tsum_eq_sum (s := Finset.range F.natDegree) fun k hk ↦ by
    rw [dirichletLCoeff_eq_zero_of_ne_one hF hχ (not_lt.mp (Finset.mem_range.not.mp hk)), zero_mul],
    dirichletCharLPoly, ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.coe_evalRingHom, eval_monomial, Complex.cpow_def_of_ne_zero hq0,
    Complex.cpow_def_of_ne_zero hq0, ← Complex.exp_natCast_mul]; congr 2; ring

/-- Reciprocal Dirichlet $L$-polynomial $P_{\mathrm{rev}}(T, \chi) = T^d L_{\mathrm{poly}}(T^{-1},
\chi) \in \mathbb{C}[T]$. -/
@[expose] noncomputable def dirichletLRecipPoly {F : Fq[X]} (χ : DirichletChar ℂ F) :
    Polynomial ℂ := (dirichletCharLPoly χ).reverse

lemma dirichletLRecipPoly_def {F : Fq[X]} (χ : DirichletChar ℂ F) :
    dirichletLRecipPoly χ = (dirichletCharLPoly χ).reverse := rfl

theorem monic_and_natDegree_dirichletLRecipPoly {F : Fq[X]} (hF : 1 ≤ F.natDegree)
    (χ : DirichletChar ℂ F) :
    (dirichletLRecipPoly χ).Monic ∧
      (dirichletLRecipPoly χ).natDegree = (dirichletCharLPoly χ).natDegree ∧
      (dirichletLRecipPoly χ).roots.card = (dirichletCharLPoly χ).natDegree := by
  have h0 : (dirichletCharLPoly χ).coeff 0 = 1 := coeff_zero_dirichletCharLPoly hF χ
  have htrail : (dirichletCharLPoly χ).natTrailingDegree = 0 :=
    natTrailingDegree_eq_zero.mpr (Or.inr (by rw [h0]; exact one_ne_zero))
  have hdeg : (dirichletLRecipPoly χ).natDegree = (dirichletCharLPoly χ).natDegree := by
    rw [dirichletLRecipPoly, reverse_natDegree, htrail, Nat.sub_zero]
  have hmon : (dirichletLRecipPoly χ).Monic := by
    rw [dirichletLRecipPoly, Monic, reverse_leadingCoeff, trailingCoeff, htrail, h0]
  exact ⟨hmon, hdeg, by rw [← Splits.natDegree_eq_card_roots (IsAlgClosed.splits _), hdeg]⟩

lemma eval_reverse_eq_pow_mul_eval_inv_complex (P : Polynomial ℂ) {z : ℂ} (hz : z ≠ 0) :
    P.reverse.eval z = z ^ P.natDegree * P.eval z⁻¹ := by
  set N := P.natDegree
  rw [eval_eq_sum_range' (lt_of_le_of_lt P.reverse_natDegree_le (Nat.lt_succ_self N)),
    eval_eq_sum_range' (Nat.lt_succ_self N), Finset.mul_sum,
    ← Finset.sum_range_reflect (fun i ↦ P.reverse.coeff i * z ^ i) (N + 1)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hle : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simp only [Nat.add_sub_cancel, coeff_reverse, show P.natDegree = N from rfl,
    revAt_le (Nat.sub_le _ _), Nat.sub_sub_self hle, inv_pow]
  rw [show z ^ N = z ^ (N - i) * z ^ i by rw [← pow_add, Nat.sub_add_cancel hle]]; field_simp [hz]

theorem dirichletCharLPoly_eq_prod_roots {F : Fq[X]} (hF : 1 ≤ F.natDegree)
    (χ : DirichletChar ℂ F) :
    dirichletCharLPoly χ = ((dirichletLRecipPoly χ).roots.map fun α ↦ 1 - C α * X).prod := by
  set Lc := dirichletCharLPoly χ; set R := dirichletLRecipPoly χ; set S := R.roots
  have ⟨hmonic, _, hcard⟩ := monic_and_natDegree_dirichletLRecipPoly hF χ
  have hsplit : R = (S.map fun α ↦ X - C α).prod := by
    have hs := Splits.eq_prod_roots (IsAlgClosed.splits R)
    rwa [hmonic.leadingCoeff, map_one, one_mul] at hs
  have heval_eq : ∀ z : ℂ, z ≠ 0 → Lc.eval z = ((S.map fun α ↦ 1 - C α * X).prod).eval z := by
    intro z hz
    have h1 : R.eval z⁻¹ = (z⁻¹) ^ Lc.natDegree * Lc.eval z :=
      (eval_reverse_eq_pow_mul_eval_inv_complex Lc (inv_ne_zero hz)).trans (by simp)
    have h2_gen (T : Multiset ℂ) : ((T.map fun α ↦ X - C α).prod).eval z⁻¹ =
        (z⁻¹) ^ T.card * ((T.map fun α ↦ 1 - C α * X).prod).eval z := by
      induction T using Multiset.induction_on with
      | empty => simp
      | cons a t ih =>
        simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ',
          eval_mul, eval_sub, eval_X, eval_C, eval_one]
        rw [ih, show z⁻¹ - a = z⁻¹ * (1 - a * z) by field_simp [hz]]; ring
    have h2 := h2_gen S; rw [← hsplit, hcard] at h2
    exact mul_left_cancel₀ (pow_ne_zero _ (inv_ne_zero hz)) (h1.symm.trans h2)
  exact eq_of_infinite_eval_eq Lc _ ((Set.infinite_univ.sdiff (Set.finite_singleton (0 : ℂ))).mono
    fun z hz ↦ heval_eq z ((Set.mem_sdiff z).mp hz).2)

end LPolynomials

end Polynomial

/-! ### 3. Bridge from Polynomial Dirichlet Characters to Idelic Hecke Characters -/

namespace Polynomial

open TauCeti.FunctionField

section IdelicBridge

private lemma exists_unit_of_toPrincipalIdeal_eq_one_ratFunc {O K : Type*} [CommRing O] [IsDomain O]
    [Field K] [Algebra O K] [IsFractionRing O K] {γ : Kˣ} (hγ : toPrincipalIdeal O K γ = 1) :
    ∃ u : Oˣ, Units.map (algebraMap O K).toMonoidHom u = γ := by
  have hspan : FractionalIdeal.spanSingleton O⁰ (γ : K) = FractionalIdeal.spanSingleton O⁰ 1 := by
    simpa [toPrincipalIdeal_eq_iff] using hγ
  obtain ⟨u, hu⟩ := FractionalIdeal.spanSingleton_eq_spanSingleton.mp hspan.symm
  exact ⟨u, Units.ext (by rwa [Units.smul_def, Algebra.smul_def, mul_one] at hu)⟩

private lemma infinitePlacesFinset_ratFunc_eq' (Fq : Type*) [Field Fq] :
    infinitePlacesFinset Fq (RatFunc Fq) Fq[X] (IsFunctionField.ratFunc Fq) =
      {Place.infty Fq} := by
  ext P; rw [mem_infinitePlacesFinset_iff, mem_infinitePlaces_iff, Finset.mem_singleton]
  exact Place.exists_algebraMap_notMem_integers_iff_eq_infty

private noncomputable def ϖInfty (Fq : Type*) [Field Fq] : (Place.infty Fq).Completionˣ :=
  Units.map (Place.infty Fq).completionEmbedding.toMonoidHom
    (Units.mk0 (RatFunc.X : RatFunc Fq) RatFunc.X_ne_zero)⁻¹

private lemma ord_ϖInfty (Fq : Type*) [Field Fq] :
    (Place.infty Fq).completionPlace.ord (ϖInfty Fq : (Place.infty Fq).Completion) = 1 := by
  change (Place.infty Fq).completionPlace.ord
    ((Place.infty Fq).completionEmbedding ((RatFunc.X : RatFunc Fq)⁻¹)) = 1
  rw [(Place.infty Fq).ord_completionEmbedding, Place.ord_infty, RatFunc.intDegree_inv,
    RatFunc.intDegree_X]; omega

private lemma natCard_residueField_infty (Fq : Type*) [Field Fq] [Finite Fq] :
    let _ := isNonarchimedeanLocalField_completion (IsFunctionField.ratFunc Fq) (Place.infty Fq)
    Nat.card 𝓀[(Place.infty Fq).Completion] = Nat.card Fq := by
  dsimp only
  let _ := isNonarchimedeanLocalField_completion (IsFunctionField.ratFunc Fq) (Place.infty Fq)
  rw [natCard_residueField_completion (IsFunctionField.ratFunc Fq) (Place.infty Fq),
    Place.degree_infty, pow_one]

private noncomputable def equivInftyRootsOfUnity (Fq : Type*) [Field Fq] [Finite Fq] :
    let _ := isNonarchimedeanLocalField_completion (IsFunctionField.ratFunc Fq) (Place.infty Fq)
    Fqˣ ≃* rootsOfUnity (Nat.card 𝓀[(Place.infty Fq).Completion] - 1)
      (Place.infty Fq).Completion := by
  classical
  let Pinf := Place.infty Fq
  let _ := isNonarchimedeanLocalField_completion (IsFunctionField.ratFunc Fq) Pinf
  let n : ℕ := Nat.card 𝓀[Pinf.Completion] - 1; let _ : Fintype Fq := Fintype.ofFinite _
  have hn_eq : n = Fintype.card Fqˣ := by
    dsimp only [n]; rw [natCard_residueField_infty Fq, Fintype.card_units, Nat.card_eq_fintype_card]
  have hn_pos : 0 < n := by rw [hn_eq]; exact Fintype.card_pos
  have _ : NeZero n := ⟨hn_pos.ne'⟩
  let emb : Fq →+* Pinf.Completion :=
    Pinf.completionEmbedding.toRingHom.comp (algebraMap Fq (RatFunc Fq))
  let f : Fqˣ →* rootsOfUnity n Pinf.Completion :=
    { toFun := fun c ↦ ⟨Units.map emb.toMonoidHom c, by
        rw [mem_rootsOfUnity]; apply Units.ext; rw [Units.val_pow_eq_pow_val, Units.val_one]
        change (emb (c : Fq)) ^ n = 1
        have hcv : (c : Fq) ^ Fintype.card Fqˣ = 1 := by
          rw [← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one]
        rw [← map_pow, hn_eq, hcv, map_one]⟩
      map_one' := Subtype.ext (Units.ext (by simp))
      map_mul' := fun _ _ ↦ Subtype.ext (Units.ext (by simp)) }
  have hinj : Function.Injective f := fun a b h ↦ Units.ext (emb.injective
    (congrArg (fun ζ : rootsOfUnity n Pinf.Completion ↦ ((ζ : Pinf.Completionˣ) :
      Pinf.Completion)) h))
  let rootSet := (X ^ n - 1 : Polynomial Pinf.Completion).roots.toFinset
  let toRoot : rootsOfUnity n Pinf.Completion → rootSet := fun ζ ↦
    ⟨((ζ : Pinf.Completionˣ) : Pinf.Completion), Multiset.mem_toFinset.mpr
      ((mem_roots (X_pow_sub_C_ne_zero hn_pos 1)).mpr (by
        rw [IsRoot.def, eval_sub, eval_pow, eval_X, ← Units.val_pow_eq_pow_val,
          (mem_rootsOfUnity _ _).mp ζ.property, Units.val_one]; simp))⟩
  have htoRoot_inj : Function.Injective toRoot :=
    fun _ _ h ↦ Subtype.ext (Units.ext (congrArg Subtype.val h))
  let _ : Fintype (rootsOfUnity n Pinf.Completion) := Fintype.ofInjective toRoot htoRoot_inj
  have hcard_le : Fintype.card (rootsOfUnity n Pinf.Completion) ≤ Fintype.card Fqˣ := by
    have h1 := Fintype.card_le_of_injective toRoot htoRoot_inj
    have h2 : rootSet.card ≤ (X ^ n - 1 : Polynomial Pinf.Completion).roots.card :=
      Multiset.toFinset_card_le _
    have h3 : (X ^ n - 1 : Polynomial Pinf.Completion).roots.card ≤ n :=
      (card_roots' (X ^ n - 1 : Polynomial Pinf.Completion)).trans_eq
        (by rw [show (1 : Polynomial Pinf.Completion) = C 1 from rfl, natDegree_X_pow_sub_C])
    simp only [Fintype.card_coe] at h1; omega
  exact MulEquiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hinj, le_antisymm (Fintype.card_le_of_injective f hinj) hcard_le⟩)

private noncomputable def inftyLocalChar (Fq : Type*) [Field Fq] [Finite Fq]
    (ψ : Fqˣ →* Circle) : (Place.infty Fq).Completionˣ →* Circle :=
  let _ := isNonarchimedeanLocalField_completion (IsFunctionField.ratFunc Fq) (Place.infty Fq)
  localCharOfData (Place.infty Fq) (ϖInfty Fq) (ord_ϖInfty Fq)
    (ψ.comp (equivInftyRootsOfUnity Fq).symm.toMonoidHom) 1 0

private lemma continuous_inftyLocalChar (Fq : Type*) [Field Fq] [Finite Fq]
    (ψ : Fqˣ →* Circle) : Continuous (inftyLocalChar Fq ψ) := by
  let _ := isNonarchimedeanLocalField_completion (IsFunctionField.ratFunc Fq) (Place.infty Fq)
  exact continuous_localCharOfData (Place.infty Fq) (ϖInfty Fq) (ord_ϖInfty Fq) _ 1 0 le_rfl
    (fun _ _ ↦ rfl)

private lemma inftyLocalChar_apply_const (Fq : Type*) [Field Fq] [Finite Fq]
    (ψ : Fqˣ →* Circle) (c : Fqˣ) :
    inftyLocalChar Fq ψ (Units.map (Place.infty Fq).completionEmbedding.toMonoidHom
      (Units.map (algebraMap Fq (RatFunc Fq)).toMonoidHom c)) = ψ c := by
  let Pinf := Place.infty Fq
  let _ := isNonarchimedeanLocalField_completion (IsFunctionField.ratFunc Fq) Pinf
  let ζ := equivInftyRootsOfUnity Fq c
  have hord0 := (mem_unitFiltration_zero_completion_iff_ord_eq_zero Pinf).mp
    (rootsOfUnity_le_unitFiltration_zero Pinf.Completion
      (by rw [natCard_residueField_infty Fq]; have := Finite.one_lt_card (α :=
          Fq); omega) ζ.property)
  have hζ : (ζ : Pinf.Completionˣ) = Units.map Pinf.completionEmbedding.toMonoidHom
      (Units.map (algebraMap Fq (RatFunc Fq)).toMonoidHom c) := Units.ext rfl
  rw [← hζ]; dsimp only [inftyLocalChar]
  rw [localCharOfData_apply, localSign_rootsOfUnity, localPrincipalUnit_rootsOfUnity, map_one,
    hord0]; simp [ζ]

private lemma inftyLocalChar_apply_uniformizer (Fq : Type*) [Field Fq] [Finite Fq]
    (ψ : Fqˣ →* Circle) : inftyLocalChar Fq ψ (ϖInfty Fq) = 1 := by
  let Pinf := Place.infty Fq
  let _ := isNonarchimedeanLocalField_completion (IsFunctionField.ratFunc Fq) Pinf
  dsimp only [inftyLocalChar]
  rw [localCharOfData_apply, localSign_uniformizer, localPrincipalUnit_uniformizer, map_one,
    map_one, ord_ϖInfty]; simp

private noncomputable def ratFuncUnitOfPoly {Fq : Type*} [Field Fq] {g : Fq[X]} (hg : g ≠ 0) :
    (RatFunc Fq)ˣ :=
  Units.mk0 (algebraMap Fq[X] (RatFunc Fq) g) (RatFunc.algebraMap_ne_zero hg)

private lemma inftyLocalChar_apply_monic (Fq : Type*) [Field Fq] [Finite Fq]
    (ψ : Fqˣ →* Circle) {g : Fq[X]} (hg : g.Monic) :
    inftyLocalChar Fq ψ (Units.map (Place.infty Fq).completionEmbedding.toMonoidHom
      (ratFuncUnitOfPoly hg.ne_zero)) = 1 := by
  let Pinf := Place.infty Fq
  let _ := isNonarchimedeanLocalField_completion (IsFunctionField.ratFunc Fq) Pinf
  let ug := Units.map Pinf.completionEmbedding.toMonoidHom (ratFuncUnitOfPoly hg.ne_zero)
  let u1 := ug * (ϖInfty Fq) ^ (g.natDegree : ℤ)
  have hu1_mem : u1 ∈ unitFiltration Pinf.Completion 1 := by
    rw [mem_unitFiltration_completion_iff_sub_one_mem_filtration_of_ne_zero Pinf one_ne_zero]
    let r : Fq[X] := g - X ^ g.natDegree
    have hX_ne := RatFunc.algebraMap_ne_zero (pow_ne_zero g.natDegree (X_ne_zero (R := Fq)))
    have hcoe : ((u1 : Pinf.Completionˣ) : Pinf.Completion) =
        Pinf.completionEmbedding (algebraMap Fq[X] (RatFunc Fq) g /
          algebraMap Fq[X] (RatFunc Fq) (X ^ g.natDegree)) := by
      change (Pinf.completionEmbedding (algebraMap Fq[X] (RatFunc Fq) g) : Pinf.Completion) *
          ((Pinf.completionEmbedding (RatFunc.X : RatFunc Fq)⁻¹ : Pinf.Completion) ^
            g.natDegree) = _
      rw [map_div₀, map_pow, RatFunc.algebraMap_X, map_inv₀, inv_pow, ← div_eq_mul_inv]
      simp [map_pow]
    rw [hcoe, ← map_one Pinf.completionEmbedding, ← map_sub, div_sub_one hX_ne, ← map_sub,
      Pinf.completionEmbedding_mem_filtration_iff, Pinf.mem_filtration_iff]
    rcases eq_or_ne r 0 with hr0 | hr0
    · simp [r, hr0]
    · have hr_lt : r.natDegree < g.natDegree := (natDegree_lt_iff_degree_lt hr0).mpr (by
        rw [degree_lt_iff_coeff_zero]; intro m hm; simp only [r, coeff_sub, coeff_X_pow]
        split_ifs with hmg
        · rw [hmg, ← hg.coeff_natDegree]; ring
        · rw [coeff_eq_zero_of_natDegree_lt (by omega), sub_zero])
      rw [Pinf.valuation_eq_exp_neg_ord (div_ne_zero (RatFunc.algebraMap_ne_zero hr0) hX_ne),
        WithZero.exp_le_exp, Pinf.ord_div (RatFunc.algebraMap_ne_zero hr0) hX_ne, Place.ord_infty,
        Place.ord_infty, RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial,
        natDegree_X_pow]; omega
  have hu1_ord := (mem_unitFiltration_zero_completion_iff_ord_eq_zero Pinf).mp
    (unitFiltration_antitone (Nat.zero_le 1) hu1_mem)
  have hu1_val : inftyLocalChar Fq ψ u1 = 1 := by
    dsimp only [inftyLocalChar]
    rw [localCharOfData_apply, localSign_unitFiltration_one Pinf (ϖInfty Fq) (ord_ϖInfty Fq)
      ⟨u1, hu1_mem⟩, map_one, hu1_ord]; simp
  change inftyLocalChar Fq ψ ug = 1
  rw [show ug = u1 * (ϖInfty Fq) ^ (-(g.natDegree : ℤ)) by dsimp [u1]; group,
    map_mul, map_zpow, inftyLocalChar_apply_uniformizer, one_zpow, hu1_val, mul_one]

private lemma localCharConductorExp_inftyLocalChar (Fq : Type*) [Field Fq] [Finite Fq]
    (ψ : Fqˣ →* Circle) :
    localCharConductorExp (IsFunctionField.ratFunc Fq) (Place.infty Fq) (inftyLocalChar Fq ψ) =
      let _ := Classical.propDecidable (ψ = 1)
      if ψ = 1 then 0 else 1 := by
  classical
  let hK := IsFunctionField.ratFunc Fq; let Pinf := Place.infty Fq
  let _ := isNonarchimedeanLocalField_completion hK Pinf
  have hcont := continuous_inftyLocalChar Fq ψ
  have hle1 : localCharConductorExp hK Pinf (inftyLocalChar Fq ψ) ≤ 1 := by
    rw [localCharConductorExp_le_iff hK Pinf hcont, le_iff_mem_imp_mem]; intro u hu
    rw [MonoidHom.mem_ker]; dsimp only [inftyLocalChar]
    rw [localCharOfData_apply, localSign_unitFiltration_one Pinf (ϖInfty Fq) (ord_ϖInfty Fq)
      ⟨u, hu⟩, map_one, (mem_unitFiltration_zero_completion_iff_ord_eq_zero Pinf).mp
      (unitFiltration_antitone (Nat.zero_le 1) hu)]; simp
  by_cases hψ : ψ = 1
  · rw [ite_eq_left hψ, ← Nat.le_zero, localCharConductorExp_le_iff hK Pinf hcont,
      le_iff_mem_imp_mem]
    intro u hu; rw [MonoidHom.mem_ker]; dsimp only [inftyLocalChar]
    rw [localCharOfData_apply, hψ]; simp
  · rw [ite_eq_right hψ]; refine le_antisymm hle1 (Nat.pos_of_ne_zero fun hc0 ↦ ?_)
    obtain ⟨c, hc⟩ : ∃ c : Fqˣ, ψ c ≠ 1 := by by_contra h; push Not at h; exact hψ (MonoidHom.ext h)
    have hker := (le_iff_mem_imp_mem.mp ((localCharConductorExp_le_iff hK Pinf hcont 0).mp hc0.le))
      (rootsOfUnity_le_unitFiltration_zero Pinf.Completion
        (by rw [natCard_residueField_infty Fq]; have := Finite.one_lt_card (α := Fq); omega)
        (equivInftyRootsOfUnity Fq c).property)
    have hval := inftyLocalChar_apply_const Fq ψ c
    change inftyLocalChar Fq ψ
      ((equivInftyRootsOfUnity Fq c : rootsOfUnity _ Pinf.Completion) : Pinf.Completionˣ) = ψ c
      at hval
    exact hc (hval.symm.trans hker)

private lemma isPrincipal_coprimeFracIdeal_ratFunc (Fq : Type*) [Field Fq]
    {f : Ideal Fq[X]} (hf : f ≠ ⊥) (I : coprimeFracIdeals Fq[X] (RatFunc Fq) f) :
    I.val ∈ principalCoprimeFracIdeals Fq[X] (RatFunc Fq) f := by
  have _ : Subsingleton (ClassGroup Fq[X]) :=
    (TauCeti.isPrincipalIdealRing_iff_subsingleton_classGroup (R := Fq[X])).mp inferInstance
  exact (QuotientGroup.eq_one_iff I).mp
    ((coprimeFracIdealsQuotEquivClassGroup Fq[X] (RatFunc Fq) (Fq := Fq) hf).injective
      (Subsingleton.elim _ _))

private noncomputable def bridgePsi {Fq : Type*} [Field Fq] [Finite Fq]
    {F : Fq[X]} (hF : F ≠ 0) (χ : DirichletChar ℂ F) : Fqˣ →* Circle :=
  ((dirichletToCircleUnitHom hF χ).comp
    (Units.map ((Ideal.Quotient.mk (Ideal.span {F})).comp C).toMonoidHom))⁻¹

private noncomputable def bridgeChiInf {Fq : Type*} [Field Fq] [Finite Fq]
    {F : Fq[X]} (hF : F ≠ 0) (χ : DirichletChar ℂ F) :
    ∀ w ∈ infinitePlacesFinset Fq (RatFunc Fq) Fq[X] (IsFunctionField.ratFunc Fq),
      w.Completionˣ →* Circle :=
  fun _ hw ↦ (Finset.mem_singleton.mp (infinitePlacesFinset_ratFunc_eq' Fq ▸ hw)) ▸
    inftyLocalChar Fq (bridgePsi hF χ)

private lemma continuous_bridgeChiInf {Fq : Type*} [Field Fq] [Finite Fq]
    {F : Fq[X]} (hF : F ≠ 0) (χ : DirichletChar ℂ F) (w : Place Fq (RatFunc Fq))
    (hw : w ∈ infinitePlacesFinset Fq (RatFunc Fq) Fq[X] (IsFunctionField.ratFunc Fq)) :
    Continuous (bridgeChiInf hF χ w hw) := by
  have hweq : w = Place.infty Fq :=
    Finset.mem_singleton.mp (infinitePlacesFinset_ratFunc_eq' Fq ▸ hw)
  subst hweq; exact continuous_inftyLocalChar Fq (bridgePsi hF χ)

private lemma prod_bridgeChiInf_eq {Fq : Type*} [Field Fq] [Finite Fq]
    {F : Fq[X]} (hF : F ≠ 0) (χ : DirichletChar ℂ F) (x : (RatFunc Fq)ˣ) :
    (∏ w : infinitePlacesFinset Fq (RatFunc Fq) Fq[X] (IsFunctionField.ratFunc Fq),
      bridgeChiInf hF χ w.val w.property (Units.map w.val.completionEmbedding.toMonoidHom x)) =
      inftyLocalChar Fq (bridgePsi hF χ)
        (Units.map (Place.infty Fq).completionEmbedding.toMonoidHom x) := by
  let hK := IsFunctionField.ratFunc Fq; let Pinf := Place.infty Fq
  have hinf_mem : Pinf ∈ infinitePlacesFinset Fq (RatFunc Fq) Fq[X] hK :=
    infinitePlacesFinset_ratFunc_eq' Fq ▸ Finset.mem_singleton_self Pinf
  have huniq : Finset.univ = ({⟨Pinf, hinf_mem⟩} :
      Finset (infinitePlacesFinset Fq (RatFunc Fq) Fq[X] hK)) := by
    ext ⟨_, hw⟩; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Subtype.ext (Finset.mem_singleton.mp (infinitePlacesFinset_ratFunc_eq' Fq ▸ hw))
  rw [huniq, Finset.prod_singleton]; rfl

private noncomputable def bridgePsiAll {Fq : Type*} [Field Fq] [Finite Fq]
    {F : Fq[X]} (hF : F ≠ 0) (χ : DirichletChar ℂ F) :
    coprimeUnits Fq[X] (RatFunc Fq) (Ideal.span {F}) →* Circle :=
  extendDirichletChar Fq[X] (RatFunc Fq) (Ideal.span_singleton_eq_bot.not.mpr hF)
    (dirichletToCircleUnitHom hF χ) *
    { toFun := fun α ↦ ∏ w : infinitePlacesFinset Fq (RatFunc Fq) Fq[X]
        (IsFunctionField.ratFunc Fq),
        bridgeChiInf hF χ w.val w.property (Units.map w.val.completionEmbedding.toMonoidHom α.val)
      map_one' := Finset.prod_eq_one fun _ _ ↦ by simp
      map_mul' := fun α β ↦ by
        rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun _ _ ↦ by simp [map_mul] }

private lemma bridgePsiAll_units {Fq : Type*} [Field Fq] [Finite Fq]
    {F : Fq[X]} (hF : F ≠ 0) (χ : DirichletChar ℂ F) (u : Fq[X]ˣ) :
    bridgePsiAll hF χ ⟨Units.map (algebraMap Fq[X] (RatFunc Fq)).toMonoidHom u,
      unitsMap_algebraMap_mem_coprimeUnits Fq[X] (RatFunc Fq) (Ideal.span {F}) u⟩ = 1 := by
  let f : Ideal Fq[X] := Ideal.span {F}
  have hf_ne : f ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr hF
  let uK := Units.map (algebraMap Fq[X] (RatFunc Fq)).toMonoidHom u
  have hu_mem := unitsMap_algebraMap_mem_coprimeUnits Fq[X] (RatFunc Fq) f u
  obtain ⟨_, ⟨cU, rfl⟩, hc_eq⟩ := isUnit_iff.mp u.isUnit
  have hqu := (Ideal.Quotient.mk f).isUnit_map u.isUnit
  have hdir : extendDirichletChar Fq[X] (RatFunc Fq) hf_ne (dirichletToCircleUnitHom hF χ)
      ⟨uK, hu_mem⟩ = dirichletToCircleUnitHom hF χ
        (Units.map ((Ideal.Quotient.mk f).comp C).toMonoidHom cU) := by
    rw [extendDirichletChar_eq_of_mulCongrMod Fq[X] (RatFunc Fq) hf_ne _ ⟨uK, hu_mem⟩ hqu
      (mulCongrMod_refl Fq[X] (RatFunc Fq) f _)]
    apply congrArg (dirichletToCircleUnitHom hF χ); apply Units.ext
    change (hqu.unit : Fq[X] ⧸ f) = Ideal.Quotient.mk f (C (cU : Fq))
    rw [hqu.unit_spec, ← hc_eq]
  have huK_eq : uK = Units.map (algebraMap Fq (RatFunc Fq)).toMonoidHom cU := Units.ext (by
    change algebraMap Fq[X] (RatFunc Fq) (u : Fq[X]) = algebraMap Fq (RatFunc Fq) (cU : Fq)
    rw [← hc_eq, IsScalarTower.algebraMap_apply Fq Fq[X] (RatFunc Fq)]; rfl)
  change extendDirichletChar Fq[X] (RatFunc Fq) hf_ne _ ⟨uK, hu_mem⟩ * (∏ w, _) = 1
  have hprod_eq : (∏ w : infinitePlacesFinset Fq (RatFunc Fq) Fq[X] (IsFunctionField.ratFunc Fq),
      bridgeChiInf hF χ w.val w.property (Units.map w.val.completionEmbedding.toMonoidHom
        (⟨uK, hu_mem⟩ : coprimeUnits Fq[X] (RatFunc Fq) f).val)) =
      inftyLocalChar Fq (bridgePsi hF χ)
        (Units.map (Place.infty Fq).completionEmbedding.toMonoidHom uK) :=
    prod_bridgeChiInf_eq hF χ uK
  rw [hdir, hprod_eq, huK_eq, inftyLocalChar_apply_const]; exact mul_inv_cancel _

private lemma bridgePsiAll_well {Fq : Type*} [Field Fq] [Finite Fq]
    {F : Fq[X]} (hF : F ≠ 0) (χ : DirichletChar ℂ F)
    {α β : coprimeUnits Fq[X] (RatFunc Fq) (Ideal.span {F})}
    (heq : toPrincipalIdeal Fq[X] (RatFunc Fq) α.val =
      toPrincipalIdeal Fq[X] (RatFunc Fq) β.val) : bridgePsiAll hF χ α = bridgePsiAll hF χ β := by
  obtain ⟨u, hu⟩ := exists_unit_of_toPrincipalIdeal_eq_one_ratFunc
    (show toPrincipalIdeal Fq[X] (RatFunc Fq) (α.val * β.val⁻¹) = 1 by
      rw [map_mul, map_inv, heq, mul_inv_cancel])
  have hmap := congrArg (bridgePsiAll hF χ) (show α * β⁻¹ =
    ⟨Units.map (algebraMap Fq[X] (RatFunc Fq)).toMonoidHom u,
      unitsMap_algebraMap_mem_coprimeUnits Fq[X] (RatFunc Fq) (Ideal.span {F}) u⟩ from
    Subtype.ext hu.symm)
  rw [map_mul, map_inv, bridgePsiAll_units hF χ u] at hmap; exact mul_inv_eq_one.mp hmap

private noncomputable def bridgeUnitOfIdeal {Fq : Type*} [Field Fq]
    {F : Fq[X]} (hF : F ≠ 0) (I : coprimeFracIdeals Fq[X] (RatFunc Fq) (Ideal.span {F})) :
    { α : coprimeUnits Fq[X] (RatFunc Fq) (Ideal.span {F}) //
      toPrincipalIdeal Fq[X] (RatFunc Fq) α.val = I.val } :=
  let h := isPrincipal_coprimeFracIdeal_ratFunc Fq (Ideal.span_singleton_eq_bot.not.mpr hF) I
  have hex : ∃ α : coprimeUnits Fq[X] (RatFunc Fq) (Ideal.span {F}),
      toPrincipalIdeal Fq[X] (RatFunc Fq) α.val = I.val :=
    let ⟨α, hα_mem, hα_eq⟩ := (mem_principalCoprimeFracIdeals_iff Fq[X] (RatFunc Fq)).mp h
    ⟨⟨α, hα_mem⟩, hα_eq⟩
  ⟨hex.choose, hex.choose_spec⟩

private noncomputable def bridgeChiI {Fq : Type*} [Field Fq] [Finite Fq]
    {F : Fq[X]} (hF : F ≠ 0) (χ : DirichletChar ℂ F) :
    coprimeFracIdeals Fq[X] (RatFunc Fq) (Ideal.span {F}) →* Circle where
  toFun I := bridgePsiAll hF χ (bridgeUnitOfIdeal hF I).val
  map_one' := by rw [bridgePsiAll_well hF χ (β := 1) ((bridgeUnitOfIdeal hF 1).property.trans
    (map_one (toPrincipalIdeal Fq[X] (RatFunc Fq))).symm), map_one]
  map_mul' I J := by
    rw [bridgePsiAll_well hF χ (β := (bridgeUnitOfIdeal hF I).val * (bridgeUnitOfIdeal hF J).val)
      (by rw [(bridgeUnitOfIdeal hF (I * J)).property, Subgroup.coe_mul, Subgroup.coe_mul, map_mul,
        (bridgeUnitOfIdeal hF I).property, (bridgeUnitOfIdeal hF J).property]), map_mul]

private lemma bridgeCompat {Fq : Type*} [Field Fq] [Finite Fq]
    {F : Fq[X]} (hF : F ≠ 0) (χ : DirichletChar ℂ F)
    (α : coprimeUnits Fq[X] (RatFunc Fq) (Ideal.span {F})) :
    bridgeChiI hF χ ⟨toPrincipalIdeal Fq[X] (RatFunc Fq) α.val,
        (toPrincipalIdeal_mem_coprimeFracIdeals_iff Fq[X] (RatFunc Fq)).mpr α.property⟩ =
      extendDirichletChar Fq[X] (RatFunc Fq) (Ideal.span_singleton_eq_bot.not.mpr hF)
          (dirichletToCircleUnitHom hF χ) α *
        ∏ w : infinitePlacesFinset Fq (RatFunc Fq) Fq[X] (IsFunctionField.ratFunc Fq),
          bridgeChiInf hF χ w.val w.property
              (Units.map w.val.completionEmbedding.toMonoidHom α.val) :=
  bridgePsiAll_well hF χ (bridgeUnitOfIdeal hF _).property

/-- The canonical finite-order idelic Hecke character
$\xi_\chi : \mathbb{A}_{\mathbb{F}_q(X)}^\times \to^* \mathbb{T}$ associated to `χ`. -/
noncomputable def idelicHeckeCharOfDirichlet {Fq : Type*} [Field Fq] [Finite Fq]
    {F : Fq[X]} (hF : F ≠ 0) (χ : DirichletChar ℂ F) :
    FunctionFieldIdeleGroup Fq (RatFunc Fq) →* Circle :=
  idelicHeckeCharOfIdealData (IsFunctionField.ratFunc Fq) Fq[X]
    (Ideal.span_singleton_eq_bot.not.mpr hF) (bridgeChiI hF χ)
    (dirichletToCircleUnitHom hF χ) (bridgeChiInf hF χ) (bridgeCompat hF χ)

theorem isIdelicHeckeChar_idelicHeckeCharOfDirichlet {Fq : Type*} [Field Fq] [Finite Fq]
    {F : Fq[X]} (hF : F ≠ 0) (χ : DirichletChar ℂ F) :
    IsIdelicHeckeChar (IsFunctionField.ratFunc Fq) (idelicHeckeCharOfDirichlet hF χ) :=
  isIdelicHeckeChar_idelicHeckeCharOfIdealData (IsFunctionField.ratFunc Fq) Fq[X]
    (Ideal.span_singleton_eq_bot.not.mpr hF) (bridgeChiI hF χ) (dirichletToCircleUnitHom hF χ)
    (bridgeChiInf hF χ) (continuous_bridgeChiInf hF χ) (bridgeCompat hF χ)

theorem finiteConductor_dvd_idelicHeckeCharOfDirichlet {Fq : Type*} [Field Fq] [Finite Fq]
    {F : Fq[X]} (hF : F ≠ 0) (χ : DirichletChar ℂ F) :
    finiteConductor (IsFunctionField.ratFunc Fq) Fq[X] (idelicHeckeCharOfDirichlet hF χ) ∣
      Ideal.span {F} :=
  finiteConductor_dvd_idelicHeckeCharOfIdealData (IsFunctionField.ratFunc Fq) Fq[X]
    (Ideal.span_singleton_eq_bot.not.mpr hF) (bridgeChiI hF χ) (dirichletToCircleUnitHom hF χ)
    (bridgeChiInf hF χ) (continuous_bridgeChiInf hF χ) (bridgeCompat hF χ)

theorem localConductorExp_infty_idelicHeckeCharOfDirichlet {Fq : Type*} [Field Fq] [Finite Fq]
    {F : Fq[X]} (hF : F ≠ 0) (χ : DirichletChar ℂ F) :
    localConductorExp (IsFunctionField.ratFunc Fq) (idelicHeckeCharOfDirichlet hF χ)
        (Place.infty Fq) =
      let _ := Classical.propDecidable (IsTrivialOnConstants χ)
      if IsTrivialOnConstants χ then 0 else 1 := by
  classical
  let hK := IsFunctionField.ratFunc Fq; let Pinf := Place.infty Fq
  have hinf_mem : Pinf ∈ infinitePlacesFinset Fq (RatFunc Fq) Fq[X] hK :=
    infinitePlacesFinset_ratFunc_eq' Fq ▸ Finset.mem_singleton_self Pinf
  rw [idelicHeckeCharOfDirichlet, localConductorExp_infinite_idelicHeckeCharOfIdealData hK Fq[X]
    (Ideal.span_singleton_eq_bot.not.mpr hF) _ _ _ (bridgeCompat hF χ) hinf_mem]
  change localCharConductorExp hK Pinf (inftyLocalChar Fq (bridgePsi hF χ)) = _
  rw [localCharConductorExp_inftyLocalChar]
  have hiff : bridgePsi hF χ = 1 ↔ IsTrivialOnConstants χ := by
    rw [isTrivialOnConstants_def]; constructor
    · intro h1 c
      have hc := inv_eq_one.mp (DFunLike.congr_fun h1 c)
      simpa [dirichletEval_def] using congrArg (fun z : Circle ↦ (z : ℂ)) hc
    · intro htriv; ext c
      rw [MonoidHom.one_apply, Circle.coe_one]
      have hc := htriv c; rw [dirichletEval_def] at hc
      change ((bridgePsi hF χ c : Circle) : ℂ) = 1
      dsimp [bridgePsi]
      change (χ (Ideal.Quotient.mk (Ideal.span {F}) (C (c : Fq))))⁻¹ = 1
      rw [hc, inv_one]
  by_cases htriv : IsTrivialOnConstants χ <;> simp [hiff, htriv]

theorem heckePlaceValue_infty_idelicHeckeCharOfDirichlet {Fq : Type*} [Field Fq] [Finite Fq]
    {F : Fq[X]} (hF : F ≠ 0) (χ : DirichletChar ℂ F) :
    heckePlaceValue (IsFunctionField.ratFunc Fq) (idelicHeckeCharOfDirichlet hF χ)
        (Place.infty Fq) =
      let _ := Classical.propDecidable (IsTrivialOnConstants χ)
      if IsTrivialOnConstants χ then 1 else 0 := by
  classical
  let hK := IsFunctionField.ratFunc Fq; let Pinf := Place.infty Fq
  have hξ := isIdelicHeckeChar_idelicHeckeCharOfDirichlet hF χ
  by_cases htriv : IsTrivialOnConstants χ
  · have hc0 : localConductorExp hK (idelicHeckeCharOfDirichlet hF χ) Pinf = 0 := by
      rw [localConductorExp_infty_idelicHeckeCharOfDirichlet, ite_eq_left htriv]
    rw [ite_eq_left htriv, heckePlaceValue_eq_of_isUnramified hK hξ.continuous hc0 (ord_ϖInfty Fq)]
    have hinf_mem : Pinf ∈ infinitePlacesFinset Fq (RatFunc Fq) Fq[X] hK :=
      infinitePlacesFinset_ratFunc_eq' Fq ▸ Finset.mem_singleton_self Pinf
    rw [idelicHeckeCharOfDirichlet, localComponent_infinite_idelicHeckeCharOfIdealData hK Fq[X]
      (Ideal.span_singleton_eq_bot.not.mpr hF) _ _ _ (bridgeCompat hF χ) hinf_mem]
    change (((inftyLocalChar Fq (bridgePsi hF χ) (ϖInfty Fq))⁻¹ : Circle) : ℂ) = 1
    rw [inftyLocalChar_apply_uniformizer, inv_one, Circle.coe_one]
  · have hc1 : localConductorExp hK (idelicHeckeCharOfDirichlet hF χ) Pinf ≠ 0 := by
      rw [localConductorExp_infty_idelicHeckeCharOfDirichlet, ite_eq_right htriv]; exact one_ne_zero
    rw [ite_eq_right htriv, heckePlaceValue_of_ramified hK _ hc1]

private lemma ratFuncUnitOfPoly_mem_coprimeUnits {Fq : Type*} [Field Fq]
    {f : Ideal Fq[X]} {F g : Fq[X]} (hf : f = Ideal.span {F}) (hg0 : g ≠ 0)
    (hcop : IsCoprime g F) :
    ratFuncUnitOfPoly hg0 ∈ coprimeUnits Fq[X] (RatFunc Fq) f := fun q hq ↦ by
  change (q.valuation (RatFunc Fq)) (algebraMap Fq[X] (RatFunc Fq) g) = 1
  rw [HeightOneSpectrum.valuation_of_algebraMap]
  refine le_antisymm (q.intValuation_le_one g) (not_lt.mp fun hlt ↦ ?_)
  rw [HeightOneSpectrum.intValuation_lt_one_iff_dvd] at hlt
  obtain ⟨a, b, hab⟩ := hcop
  exact q.isMaximal.ne_top ((Ideal.eq_top_iff_one _).mpr (hab ▸ q.asIdeal.add_mem
    (q.asIdeal.mul_mem_left a ((Ideal.span_singleton_le_iff_mem _).mp (Ideal.dvd_iff_le.mp hlt)))
    (q.asIdeal.mul_mem_left b (hq (hf ▸ Ideal.subset_span rfl)))))

private lemma bridgeChiI_monic {Fq : Type*} [Field Fq] [Finite Fq]
    {F : Fq[X]} (hF : F ≠ 0) (χ : DirichletChar ℂ F) {g : Fq[X]} (hgm : g.Monic)
    (hcop : IsCoprime g F) :
    (bridgeChiI hF χ ⟨toPrincipalIdeal Fq[X] (RatFunc Fq) (ratFuncUnitOfPoly hgm.ne_zero),
      (toPrincipalIdeal_mem_coprimeFracIdeals_iff Fq[X] (RatFunc Fq)).mpr
        (ratFuncUnitOfPoly_mem_coprimeUnits rfl hgm.ne_zero hcop)⟩ : ℂ) =
      dirichletEval χ g := by
  let f : Ideal Fq[X] := Ideal.span {F}
  have hf_ne : f ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr hF
  let ug := ratFuncUnitOfPoly hgm.ne_zero
  let hug := ratFuncUnitOfPoly_mem_coprimeUnits rfl hgm.ne_zero hcop
  have hqu := isUnit_quotient_mk_span_iff_isCoprime.mpr hcop
  rw [bridgeCompat hF χ ⟨ug, hug⟩, Circle.coe_mul, prod_bridgeChiInf_eq,
    inftyLocalChar_apply_monic Fq (bridgePsi hF χ) hgm, Circle.coe_one, mul_one,
    extendDirichletChar_eq_of_mulCongrMod Fq[X] (RatFunc Fq) hf_ne _ ⟨ug, hug⟩ hqu
      (mulCongrMod_refl Fq[X] (RatFunc Fq) f _),
    coe_dirichletToCircleUnitHom, hqu.unit_spec, dirichletEval_def]

theorem heckePlaceValue_adicOfIrreducible_of_not_dvd {Fq : Type*} [Field Fq] [Finite Fq]
    {F : Fq[X]} (hF : F ≠ 0) (χ : DirichletChar ℂ F) {P : Fq[X]} (hPm : P.Monic)
    (hPi : Irreducible P) (hndvd : ¬ P ∣ F) :
    heckePlaceValue (IsFunctionField.ratFunc Fq) (idelicHeckeCharOfDirichlet hF χ)
        (Place.adicOfIrreducible hPi) = dirichletEval χ P := by
  let hK := IsFunctionField.ratFunc Fq; let f : Ideal Fq[X] := Ideal.span {F}
  have hf_ne : f ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr hF
  let p := HeightOneSpectrum.ofIrreducible hPi
  have hfp : ¬ f ≤ p.asIdeal := by
    rw [HeightOneSpectrum.ofIrreducible_asIdeal]
    exact fun hle ↦ hndvd (Ideal.span_singleton_le_span_singleton.mp hle)
  have hξ := isIdelicHeckeChar_idelicHeckeCharOfDirichlet hF χ
  have hdvd := finiteConductor_dvd_idelicHeckeCharOfDirichlet hF χ
  have hcond_ndvd : ¬ finiteConductor hK Fq[X] (idelicHeckeCharOfDirichlet hF χ) ≤ p.asIdeal :=
    fun hle ↦ hfp ((Ideal.dvd_iff_le.mp hdvd).trans hle)
  rw [Place.adicOfIrreducible_def,
    heckePlaceValue_ofPrime_eq_heckeIdealCharOfIdelic hK Fq[X] hξ.continuous p hcond_ndvd]
  let ip := coprimePrimeIdealAsUnit (K := RatFunc Fq) Fq[X] hfp
  have hI_eq := heckeIdealCharOfIdelic_idelicHeckeCharOfIdealData hK Fq[X] hf_ne (bridgeChiI hF χ)
    (dirichletToCircleUnitHom hF χ) (bridgeChiInf hF χ) (continuous_bridgeChiInf hF χ)
    (bridgeCompat hF χ) ip
  have hI_val : (heckeIdealCharOfIdelic hK Fq[X] (idelicHeckeCharOfDirichlet hF χ)
      ⟨Units.mk0 (p.asIdeal : FractionalIdeal Fq[X]⁰ (RatFunc Fq)) (by simp [p, hPi.ne_zero]),
        fun q hq ↦ ip.property q ((Ideal.dvd_iff_le.mp hdvd).trans hq)⟩ : ℂ) =
      (bridgeChiI hF χ ip : ℂ) := by
    change ((heckeIdealCharOfIdelic hK Fq[X] _ ⟨ip.val, _⟩ : Circle) : ℂ) = _
    exact congrArg (fun z : Circle ↦ (z : ℂ)) hI_eq
  rw [hI_val]
  have hcop : IsCoprime P F := hPi.coprime_iff_not_dvd.mpr hndvd
  have hprinc : ip.val = toPrincipalIdeal Fq[X] (RatFunc Fq) (ratFuncUnitOfPoly hPm.ne_zero) :=
    Units.ext (by
      dsimp only [ip, ratFuncUnitOfPoly]
      rw [coprimePrimeIdealAsUnit_def, coe_toPrincipalIdeal, Units.val_mk0, Units.val_mk0,
        HeightOneSpectrum.ofIrreducible_asIdeal, FractionalIdeal.coeIdeal_span_singleton])
  rw [show ip = ⟨toPrincipalIdeal Fq[X] (RatFunc Fq) (ratFuncUnitOfPoly hPm.ne_zero),
      (toPrincipalIdeal_mem_coprimeFracIdeals_iff Fq[X] (RatFunc Fq)).mpr
        (ratFuncUnitOfPoly_mem_coprimeUnits rfl hPm.ne_zero hcop)⟩ from Subtype.ext hprinc]
  exact bridgeChiI_monic hF χ hPm hcop

private lemma exists_monic_mk_eq {Fq : Type*} [Field Fq] {F : Fq[X]} (hF : F ≠ 0)
    (u : (Fq[X] ⧸ Ideal.span {F})ˣ) :
    ∃ g : Fq[X], g.Monic ∧ Ideal.Quotient.mk (Ideal.span {F}) g = (u : Fq[X] ⧸ Ideal.span {F}) ∧
      IsCoprime g F := by
  classical
  let f : Ideal Fq[X] := Ideal.span {F}; let m : Fq[X] := C F.leadingCoeff⁻¹ * F
  have hm_mon : m.Monic := (monic_inv_lc_mul hF).1
  let r : Fq[X] := ((quotientSpanEquivDegreeLT hF) (u : Fq[X] ⧸ f)).val
  have hr_deg : r.degree < m.degree := by
    rw [degree_eq_natDegree hm_mon.ne_zero,
      natDegree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.mpr hF))]
    exact mem_degreeLT.mp ((quotientSpanEquivDegreeLT hF) (u : Fq[X] ⧸ f)).property
  have hmk : Ideal.Quotient.mk f (m + r) = (u : Fq[X] ⧸ f) := by
    rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_left _ _ <|
      Ideal.subset_span rfl), zero_add]
    exact (quotientSpanEquivDegreeLT hF).symm_apply_apply _
  exact ⟨m + r, hm_mon.add_of_left hr_deg, hmk,
    isUnit_quotient_mk_span_iff_isCoprime.mp (hmk ▸ u.isUnit)⟩

theorem not_isNormTwist_idelicHeckeCharOfDirichlet {Fq : Type*} [Field Fq] [Finite Fq]
    {F : Fq[X]} (hF : F ≠ 0) {χ : DirichletChar ℂ F} (hχ : χ ≠ 1) :
    ¬ IsNormTwist Fq (RatFunc Fq) (idelicHeckeCharOfDirichlet hF χ) := by
  rintro ⟨t, hξt⟩
  let hK := IsFunctionField.ratFunc Fq; let Pinf := Place.infty Fq; let f := Ideal.span {F}
  have hf_ne : f ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr hF
  have hinf_mem : Pinf ∈ infinitePlacesFinset Fq (RatFunc Fq) Fq[X] hK :=
    infinitePlacesFinset_ratFunc_eq' Fq ▸ Finset.mem_singleton_self Pinf
  have hloc_inf := DFunLike.congr_fun (localComponent_infinite_idelicHeckeCharOfIdealData hK Fq[X]
    hf_ne (bridgeChiI hF χ) (dirichletToCircleUnitHom hF χ) (bridgeChiInf hF χ)
    (bridgeCompat hF χ) hinf_mem) (ϖInfty Fq)
  rw [show idelicHeckeCharOfIdealData hK Fq[X] hf_ne (bridgeChiI hF χ)
      (dirichletToCircleUnitHom hF χ) (bridgeChiInf hF χ) (bridgeCompat hF χ) =
      idelicHeckeCharOfDirichlet hF χ from rfl,
    show bridgeChiInf hF χ Pinf hinf_mem = inftyLocalChar Fq (bridgePsi hF χ) from rfl] at hloc_inf
  have hdeg_inf : (((Pinf.degree : ℤ) * 1 : ℤ) : ℝ) = 1 := by simp [Pinf, Place.degree_infty]
  rw [MonoidHom.inv_apply, inftyLocalChar_apply_uniformizer, inv_one, hξt, localComponent_apply,
    normTwistChar_apply, ideleDegree_ofPlaceCompletionUnits, ord_ϖInfty, hdeg_inf,
    mul_one] at hloc_inf
  have hI_triv : ∀ I : coprimeFracIdeals Fq[X] (RatFunc Fq) f, bridgeChiI hF χ I = 1 :=
    fun I ↦ by
      have hI_eq := heckeIdealCharOfIdelic_idelicHeckeCharOfIdealData hK Fq[X] hf_ne
        (bridgeChiI hF χ) (dirichletToCircleUnitHom hF χ) (bridgeChiInf hF χ)
        (continuous_bridgeChiInf hF χ) (bridgeCompat hF χ) I
      change _ = 1; rw [← hI_eq, heckeIdealCharOfIdelic_apply]
      refine finprod_eq_one_of_forall_eq_one fun p ↦ ?_
      let p' := Place.ofPrime Fq (RatFunc Fq) p
      let _ := isNonarchimedeanLocalField_completion hK p'
      let hϖ := exists_isUniformizer p'.Completion
      have hϖ_ord : p'.completionPlace.ord (hϖ.choose : p'.Completion) = 1 := by
        have hu := (isUniformizer_def hϖ.choose).mp hϖ.choose_spec
        rw [← toAdd_normalizedValuation_completion, hu, toAdd_ofAdd]
      change (localComponent (idelicHeckeCharOfDirichlet hF χ) _ _) ^ _ = 1
      have hdeg_p : (((p'.degree : ℤ) * 1 : ℤ) : ℝ) = p'.degree := by simp
      rw [hξt, localComponent_apply, normTwistChar_apply, ideleDegree_ofPlaceCompletionUnits,
        hϖ_ord, hdeg_p, show -(t * Real.log (Nat.card Fq) * (p'.degree : ℝ)) =
          (p'.degree : ℝ) * (-(t * Real.log (Nat.card Fq))) by ring,
        Circle.exp_natCast_mul, hloc_inf, one_pow, one_zpow]
  apply hχ; ext u; obtain ⟨g, hgm, hmk, hcop⟩ := exists_monic_mk_eq hF u
  have hval := bridgeChiI_monic hF χ hgm hcop
  rw [hI_triv _, Circle.coe_one] at hval
  rw [MulChar.one_apply_coe, ← hmk, ← dirichletEval_def, ← hval]

theorem finiteConductor_eq_of_isPrimitiveDirichletChar {Fq : Type*} [Field Fq] [Finite Fq]
    {F : Fq[X]} (hF : F ≠ 0) {χ : DirichletChar ℂ F} (hprim : IsPrimitiveDirichletChar χ) :
    finiteConductor (IsFunctionField.ratFunc Fq) Fq[X] (idelicHeckeCharOfDirichlet hF χ) =
      Ideal.span {F} := by
  let hK := IsFunctionField.ratFunc Fq; let Pinf := Place.infty Fq; let f := Ideal.span {F}
  let ξ := idelicHeckeCharOfDirichlet hF χ
  have hξ := isIdelicHeckeChar_idelicHeckeCharOfDirichlet hF χ
  have hf_le : f ≤ finiteConductor hK Fq[X] ξ :=
    Ideal.dvd_iff_le.mp (finiteConductor_dvd_idelicHeckeCharOfDirichlet hF χ)
  obtain ⟨G, hG_eq⟩ := Submodule.IsPrincipal.principal (finiteConductor hK Fq[X] ξ)
  have hGF : G ∣ F := Ideal.span_singleton_le_span_singleton.mp (hf_le.trans (le_of_eq hG_eq))
  obtain ⟨χ₀', hχ₀'⟩ := exists_dirichletChar_of_idelic hK Fq[X] hξ.continuous
  let toCU : Circle →* ℂˣ := ⟨⟨fun z ↦ Units.mk0 (z : ℂ) (Circle.coe_ne_zero z),
    Units.ext Circle.coe_one⟩, fun a b ↦ Units.ext (Circle.coe_mul a b)⟩
  let eG := Ideal.quotEquivOfEq hG_eq
  let ψ : DirichletChar ℂ G :=
    MulChar.ofUnitHom (toCU.comp (χ₀'.comp (Units.mapEquiv eG.symm.toMulEquiv).toMonoidHom))
  have hfac : FactorsThrough χ G := ⟨hGF, ψ, by
    ext u; obtain ⟨g, hgm, hmk, hcop⟩ := exists_monic_mk_eq hF u
    have hcopG : IsCoprime g G := by
      obtain ⟨a, b, hab⟩ := hcop; obtain ⟨q, rfl⟩ := hGF
      exact ⟨a, b * q, by linear_combination hab⟩
    let ug := ratFuncUnitOfPoly hgm.ne_zero
    have hug_F := ratFuncUnitOfPoly_mem_coprimeUnits rfl hgm.ne_zero hcop
    have hug_fξ := ratFuncUnitOfPoly_mem_coprimeUnits hG_eq hgm.ne_zero hcopG
    have hprinc := heckeIdealCharOfIdelic_principal hK Fq[X] hξ ⟨ug, hug_fξ⟩
    have hf_ne : f ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr hF
    have hleft := heckeIdealCharOfIdelic_idelicHeckeCharOfIdealData hK Fq[X] hf_ne (bridgeChiI hF χ)
      (dirichletToCircleUnitHom hF χ) (bridgeChiInf hF χ) (continuous_bridgeChiInf hF χ)
      (bridgeCompat hF χ) ⟨toPrincipalIdeal Fq[X] (RatFunc Fq) ug,
        (toPrincipalIdeal_mem_coprimeFracIdeals_iff Fq[X] (RatFunc Fq)).mpr hug_F⟩
    have hinf_mem : Pinf ∈ infinitePlacesFinset Fq (RatFunc Fq) Fq[X] hK :=
      infinitePlacesFinset_ratFunc_eq' Fq ▸ Finset.mem_singleton_self Pinf
    have hinf1 : (∏ w ∈ infinitePlacesFinset Fq (RatFunc Fq) Fq[X] hK,
        (localComponent ξ w (Units.map w.completionEmbedding.toMonoidHom ug))⁻¹) = 1 := by
      rw [infinitePlacesFinset_ratFunc_eq' Fq, Finset.prod_singleton, inv_eq_one,
        show ξ = idelicHeckeCharOfDirichlet hF χ from rfl, idelicHeckeCharOfDirichlet,
        localComponent_infinite_idelicHeckeCharOfIdealData hK Fq[X] hf_ne _ _ _
          (bridgeCompat hF χ) hinf_mem]
      change (inftyLocalChar Fq (bridgePsi hF χ) _)⁻¹ = 1
      rw [inftyLocalChar_apply_monic Fq (bridgePsi hF χ) hgm, inv_one]
    rw [← hχ₀' ⟨ug, hug_fξ⟩, hinf1, mul_one] at hprinc
    have hqu_G := isUnit_quotient_mk_span_iff_isCoprime.mpr hcopG
    have hqu_fξ : IsUnit (Ideal.Quotient.mk (finiteConductor hK Fq[X] ξ) g) := hG_eq ▸ hqu_G
    have hval1 : ((bridgeChiI hF χ ⟨toPrincipalIdeal Fq[X] (RatFunc Fq) ug,
        (toPrincipalIdeal_mem_coprimeFracIdeals_iff Fq[X] (RatFunc Fq)).mpr hug_F⟩ : Circle) : ℂ) =
        χ (u : Fq[X] ⧸ f) := by rw [bridgeChiI_monic hF χ hgm hcop, dirichletEval_def, hmk]
    have hψ_eq : (changeDirichletLevel hGF ψ (u : Fq[X] ⧸ f) : ℂ) =
        ((extendDirichletChar Fq[X] (RatFunc Fq) (finiteConductor_ne_bot hK Fq[X] hξ.continuous)
          χ₀' ⟨ug, hug_fξ⟩ : Circle) : ℂ) := by
      rw [← hmk, ← dirichletEval_def (changeDirichletLevel hGF ψ) g,
        changeDirichletLevel_eval_of_isCoprime hGF ψ hcop, dirichletEval_def, ← hqu_G.unit_spec,
        extendDirichletChar_eq_of_mulCongrMod Fq[X] (RatFunc Fq)
          (finiteConductor_ne_bot hK Fq[X] hξ.continuous) χ₀' ⟨ug, hug_fξ⟩ hqu_fξ
          (mulCongrMod_refl Fq[X] (RatFunc Fq) _ _)]
      dsimp only [ψ]; rw [MulChar.ofUnitHom_coe]
      apply congrArg (fun z : Circle ↦ (z : ℂ)); apply congrArg χ₀'; apply Units.ext
      change ((eG.symm (hqu_G.unit : Fq[X] ⧸ Ideal.span {G})) :
        Fq[X] ⧸ finiteConductor hK Fq[X] ξ) = (hqu_fξ.unit : Fq[X] ⧸ finiteConductor hK Fq[X] ξ)
      exact eG.symm_apply_eq.mpr (by rw [hqu_G.unit_spec, hqu_fξ.unit_spec]; rfl)
    have hcomb := (congrArg (fun z : Circle ↦ (z : ℂ)) (hleft.symm.trans hprinc)).symm
    exact hval1.symm.trans (hcomb.symm.trans hψ_eq.symm)⟩
  have hle_G : finiteConductor hK Fq[X] ξ ≤ Ideal.span {G} := le_of_eq hG_eq
  exact le_antisymm (hle_G.trans (Ideal.span_singleton_le_span_singleton.mpr (hprim G hfac))) hf_le

end IdelicBridge

end Polynomial
