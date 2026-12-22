/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.DiophantineApproximation.YuPadicMinkowski
public import Mathlib.Algebra.Module.LocalizedModule.Submodule
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
public import Mathlib.RingTheory.KrullDimension.Regular
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.Away.AdjoinRoot
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.Regular.Flat
public import Mathlib.RingTheory.Regular.IsSMulRegular
public import TauCeti.RingTheory.CohenMacaulay.Basic
public import TauCeti.RingTheory.CohenMacaulay.Flat
public import TauCeti.RingTheory.CohenMacaulay.Height
public import TauCeti.RingTheory.CohenMacaulay.Ring
public import TauCeti.RingTheory.GradedAlgebra.CoeffSubalgebra.Basic
public import TauCeti.RingTheory.GradedAlgebra.CoeffSubalgebra.UnitFiber
public import TauCeti.RingTheory.Ideal.AssociatedPrime.Localization
public import TauCeti.RingTheory.KrullDimension.FiniteType

/-!
# Coordinate Ring and Graded Blowup for Yu's Multiplicity Estimate

This module builds the algebraic coordinate ring and graded blowup infrastructure for the weighted
multiplicity estimate on `G = 𝔾ₐ × 𝔾ₘ^r` over a field `k`:

1. **Coordinate ring** `YuCoordRing k Λ₀ := Polynomial (AddMonoidAlgebra k Λ₀)` together with
   its `k`-algebra isomorphism to `Localization.Away (∏ i, X_{i+1})` inside
   `MvPolynomial (Fin (r + 1)) k`, yielding `IsDomain`, `Algebra.FiniteType k`,
   `IsNoetherianRing`, `TauCeti.Ring.IsCohenMacaulay`, `ringKrullDim = r + 1`, the dimension
   formula `ht P + dim (B ⧸ P) = r + 1`, and global Cohen–Macaulay unmixedness / exact height
   for weakly regular sequences.
2. **Graded blowup** `YuGradedRing k Λ₀ L₀ Ω := TauCeti.coeffSubalgebra (fun m ↦ V₁ ^ m)`,
   exact monomial basis and dimension `finrank k (V₁ ^ m) = (m * (L₀ - 1) + 1) * |sumset m Ω|`,
   homogenization `homogenizeIdeal J` of ideals of `B`, regularity transfer from `B ⧸ J` to
   `R ⧸ homogenizeIdeal J`, and localization agreement `(H_c)_p = (I_c)_p` away from `T_R`.
-/

@[expose] public section

open scoped Pointwise
open Polynomial DirectSum

namespace NumberField.YuPadic

/-! ### Section 1: Coordinate Ring `YuCoordRing` and Cohen–Macaulay Structure -/

section CoordRing

/-- Coordinate ring `k[Λ₀][X]` of `𝔾ₐ × Spec k[Λ₀]`. -/
abbrev YuCoordRing (k : Type*) [Field k] {n : ℕ} (Λ₀ : Submodule ℤ (Fin n → ℤ)) :=
  Polynomial (AddMonoidAlgebra k Λ₀)

/-- Product of torus indeterminates `∏ i : Fin r, X (i.succ)` in `MvPolynomial (Fin (r+1)) k`. -/
noncomputable def torusDenom (k : Type*) [Field k] (r : ℕ) : MvPolynomial (Fin (r + 1)) k :=
  ∏ i : Fin r, MvPolynomial.X (Fin.succ i)

theorem torusDenom_ne_zero (k : Type*) [Field k] (r : ℕ) : torusDenom k r ≠ 0 := by
  rw [torusDenom]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ MvPolynomial.X_ne_zero _

variable {k : Type*} [Field k] {n : ℕ} {Λ₀ : Submodule ℤ (Fin n → ℤ)}

/-- The monomial `X^ℓ e^x` in `YuCoordRing k Λ₀`. -/
noncomputable def coordMon (ℓ : ℕ) (x : Λ₀) : YuCoordRing k Λ₀ :=
  Polynomial.monomial ℓ (AddMonoidAlgebra.single x (1 : k))

/-- The additive coordinate `X` in `YuCoordRing k Λ₀`. -/
noncomputable def coordX : YuCoordRing k Λ₀ := Polynomial.X

/-- The character monomial `e^x` in `YuCoordRing k Λ₀`. -/
noncomputable def coordExp (x : Λ₀) : YuCoordRing k Λ₀ :=
  Polynomial.C (AddMonoidAlgebra.single x (1 : k))

@[simp]
theorem coordMon_zero_zero : (coordMon 0 (0 : Λ₀) : YuCoordRing k Λ₀) = 1 := by
  simp [coordMon, Polynomial.monomial_zero_left, ← AddMonoidAlgebra.one_def]

@[simp]
theorem coordMon_mul (ℓ₁ ℓ₂ : ℕ) (x₁ x₂ : Λ₀) :
    (coordMon ℓ₁ x₁ : YuCoordRing k Λ₀) * coordMon ℓ₂ x₂ = coordMon (ℓ₁ + ℓ₂) (x₁ + x₂) := by
  simp [coordMon, Polynomial.monomial_mul_monomial, AddMonoidAlgebra.single_mul_single]

@[simp]
theorem coordExp_zero : (coordExp (0 : Λ₀) : YuCoordRing k Λ₀) = 1 := by
  simp [coordExp, ← AddMonoidAlgebra.one_def]

@[simp]
theorem coordExp_add (x y : Λ₀) :
    (coordExp (x + y) : YuCoordRing k Λ₀) = coordExp x * coordExp y := by
  simp [coordExp, ← map_mul, AddMonoidAlgebra.single_mul_single]

@[simp]
theorem coordExp_neg_mul (x : Λ₀) :
    (coordExp (-x) : YuCoordRing k Λ₀) * coordExp x = 1 := by
  rw [← coordExp_add, neg_add_cancel, coordExp_zero]

@[simp]
theorem coordExp_mul_neg (x : Λ₀) :
    (coordExp x : YuCoordRing k Λ₀) * coordExp (-x) = 1 := by
  rw [← coordExp_add, add_neg_cancel, coordExp_zero]

@[simp]
theorem coordX_pow_mul_coordExp (ℓ : ℕ) (x : Λ₀) :
    (coordX : YuCoordRing k Λ₀) ^ ℓ * coordExp x = coordMon ℓ x := by
  simp [coordX, coordExp, coordMon, Polynomial.X_pow_eq_monomial, Polynomial.monomial_mul_C]

/-- The unit `coordExp x` in `(YuCoordRing k Λ₀)ˣ`. -/
noncomputable def coordExpUnit (x : Λ₀) : (YuCoordRing k Λ₀)ˣ :=
  Units.mkOfMulEqOne (coordExp x) (coordExp (-x)) (coordExp_mul_neg x)

@[simp]
theorem coe_coordExpUnit (x : Λ₀) :
    ((coordExpUnit x : (YuCoordRing k Λ₀)ˣ) : YuCoordRing k Λ₀) = coordExp x := rfl

@[simp]
theorem coe_coordExpUnit_inv (x : Λ₀) :
    (((coordExpUnit x)⁻¹ : (YuCoordRing k Λ₀)ˣ) : YuCoordRing k Λ₀) = coordExp (-x) := rfl

theorem isUnit_coordExp (x : Λ₀) : IsUnit (coordExp x : YuCoordRing k Λ₀) :=
  (coordExpUnit x).isUnit

theorem coordExp_zsmul (m : ℤ) (x : Λ₀) :
    (coordExp (m • x) : YuCoordRing k Λ₀) =
      (((coordExpUnit (k := k) x) ^ m : (YuCoordRing k Λ₀)ˣ) : YuCoordRing k Λ₀) := by
  induction m using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [add_smul, one_smul, coordExp_add, zpow_add, zpow_one, Units.val_mul, coe_coordExpUnit, ih]
  | pred m ih =>
    rw [sub_smul, one_smul, sub_eq_add_neg, coordExp_add, zpow_sub, zpow_one,
      Units.val_mul, coe_coordExpUnit_inv, ih]

/-- The monomials `coordMon ℓ x` are `k`-linearly independent in `YuCoordRing k Λ₀`. -/
theorem linearIndependent_coordMon :
    LinearIndependent k (fun p : ℕ × Λ₀ ↦ (coordMon p.1 p.2 : YuCoordRing k Λ₀)) := by
  rw [linearIndependent_iff']
  intro s g hg ⟨p1, p2⟩ hp
  have hcoeff := congrArg (fun f : YuCoordRing k Λ₀ ↦ (f.coeff p1).coeff p2) hg
  simp only [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_smul, _root_.sum_apply,
    _root_.smul_apply, smul_eq_mul, AddMonoidAlgebra.coeff_zero, _root_.zero_apply] at hcoeff
  have hsingle : ∀ q ∈ s, g q * (((coordMon q.1 q.2 : YuCoordRing k Λ₀).coeff p1).coeff p2) =
      if q = (p1, p2) then g (p1, p2) else 0 := by
    rintro ⟨q1, q2⟩ _
    simp only [coordMon, Polynomial.coeff_monomial_apply]
    by_cases h1 : q1 = p1
    · subst h1
      simp only [↓reduceIte, AddMonoidAlgebra.coeff_single]
      by_cases h2 : q2 = p2
      · subst h2; simp
      · have hqp : (q1, q2) ≠ (q1, p2) := fun h ↦ h2 (congrArg Prod.snd h)
        simp [h2, hqp]
    · have hqp : (q1, q2) ≠ (p1, p2) := fun h ↦ h1 (congrArg Prod.fst h)
      simp [Ne.symm h1, hqp]
  rw [Finset.sum_congr rfl hsingle, Finset.sum_ite_eq' s (p1, p2)] at hcoeff
  simpa [hp] using hcoeff

/-- Every element of `YuCoordRing k Λ₀` is a finite `k`-linear combination of `coordMon ℓ x`. -/
theorem eq_sum_coordMon (f : YuCoordRing k Λ₀) :
    f = ∑ ℓ ∈ f.support, ∑ x ∈ (f.coeff ℓ).coeff.support,
      ((f.coeff ℓ).coeff x) • (coordMon ℓ x : YuCoordRing k Λ₀) := by
  ext ℓ x
  simp only [coordMon, Polynomial.coeff_monomial_apply, AddMonoidAlgebra.coeff_sum,
    AddMonoidAlgebra.coeff_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul]
  have h1 : ∀ ℓ' ∈ f.support,
      ∑ x' ∈ (f.coeff ℓ').coeff.support, (f.coeff ℓ').coeff x' *
        ((if ℓ = ℓ' then AddMonoidAlgebra.single x' (1 : k) else 0).coeff x) =
      if ℓ' = ℓ then (f.coeff ℓ).coeff x else 0 := by
    intro ℓ' _
    by_cases hℓ : ℓ' = ℓ
    · subst hℓ
      simp only [↓reduceIte, AddMonoidAlgebra.coeff_single]
      by_cases hx : x ∈ (f.coeff ℓ').coeff.support
      · rw [Finset.sum_eq_single x]
        · simp
        · intro y _ hy; simp [hy]
        · intro h; exact absurd hx h
      · rw [Finsupp.notMem_support_iff.mp hx]
        refine Finset.sum_eq_zero fun y hy ↦ ?_
        have hne : y ≠ x := fun h ↦ hx (h ▸ hy)
        simp [hne]
    · simp [hℓ, Ne.symm hℓ]
  rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq' f.support ℓ]
  by_cases hℓ : ℓ ∈ f.support
  · simp [hℓ]
  · simp [hℓ, Polynomial.notMem_support_iff.mp hℓ]

/-- Given a `ℤ`-basis `e : Module.Basis (Fin r) ℤ Λ₀`, `YuCoordRing k Λ₀` is `k`-algebra isomorphic
to `Localization.Away (torusDenom k r)` inside `MvPolynomial (Fin (r + 1)) k`. -/
noncomputable def coordRingEquivLocalization {r : ℕ} (e : Module.Basis (Fin r) ℤ Λ₀) :
    YuCoordRing k Λ₀ ≃ₐ[k] Localization.Away (torusDenom k r) := by
  let S := Localization.Away (torusDenom k r)
  let ι : MvPolynomial (Fin (r + 1)) k →ₐ[k] S := IsScalarTower.toAlgHom k _ S
  have hunit_prod : IsUnit (ι (torusDenom k r)) :=
    IsLocalization.Away.algebraMap_isUnit (torusDenom k r)
  have hunit_var : ∀ i : Fin r, IsUnit (ι (MvPolynomial.X (Fin.succ i))) := by
    intro i
    have hdvd : ι (MvPolynomial.X (Fin.succ i)) ∣ ι (torusDenom k r) := by
      have hprod : ι (torusDenom k r) = ∏ j : Fin r, ι (MvPolynomial.X (Fin.succ j)) := by
        rw [← map_prod]; rfl
      rw [hprod]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    exact isUnit_of_dvd_unit hdvd hunit_prod
  let u : Fin r → Sˣ := fun i ↦ (hunit_var i).unit
  have hu_val : ∀ i : Fin r, ((u i : Sˣ) : S) = ι (MvPolynomial.X (Fin.succ i)) :=
    fun i ↦ (hunit_var i).unit_spec
  let φ_add : Multiplicative Λ₀ →* S :=
    { toFun := fun x ↦ ∏ i : Fin r, ((u i ^ (e.repr (Multiplicative.toAdd x) i) : Sˣ) : S)
      map_one' := by simp
      map_mul' := fun x y ↦ by
        simp only [toAdd_mul, map_add, _root_.add_apply, zpow_add, Units.val_mul,
          Finset.prod_mul_distrib] }
  let φ_alg : AddMonoidAlgebra k Λ₀ →ₐ[k] S := AddMonoidAlgebra.lift k S Λ₀ φ_add
  let φ : YuCoordRing k Λ₀ →ₐ[k] S :=
    Polynomial.aevalTower φ_alg (ι (MvPolynomial.X 0))
  have hφ_X : φ coordX = ι (MvPolynomial.X 0) := by
    simp [φ, coordX, Polynomial.aevalTower_X]
  have hφ_exp : ∀ x : Λ₀, φ (coordExp x) =
      ∏ i : Fin r, ((u i ^ (e.repr x i) : Sˣ) : S) := by
    intro x
    simp only [φ, coordExp, Polynomial.aevalTower_C, φ_alg, AddMonoidAlgebra.lift_single,
      one_smul, φ_add, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
  have hφ_basis : ∀ i : Fin r, φ (coordExp (e i)) = ι (MvPolynomial.X (Fin.succ i)) := by
    intro i
    rw [hφ_exp, Finset.prod_eq_single i]
    · simp [hu_val]
    · intro j _ hji; simp [hji]
    · intro h; exact absurd (Finset.mem_univ i) h
  let ψ₀ : MvPolynomial (Fin (r + 1)) k →ₐ[k] YuCoordRing k Λ₀ :=
    MvPolynomial.aeval (Fin.cases (coordX : YuCoordRing k Λ₀) (fun i ↦ coordExp (e i)))
  have hψ₀_denom : IsUnit (ψ₀ (torusDenom k r)) := by
    have hprod : ψ₀ (torusDenom k r) = ∏ j : Fin r, ψ₀ (MvPolynomial.X (Fin.succ j)) := by
      rw [← map_prod]; rfl
    rw [hprod]
    exact Finset.prod_induction _ (fun x ↦ IsUnit x) (fun _ _ ha hb ↦ ha.mul hb) isUnit_one
      fun i _ ↦ by simpa [ψ₀] using isUnit_coordExp (k := k) (e i)
  let ψ_ring : S →+* YuCoordRing k Λ₀ :=
    IsLocalization.Away.lift (torusDenom k r) hψ₀_denom
  let ψ : S →ₐ[k] YuCoordRing k Λ₀ :=
    { ψ_ring with
      commutes' := fun c ↦ by
        have h1 : algebraMap k S c = algebraMap (MvPolynomial (Fin (r + 1)) k) S
            (MvPolynomial.C c) := rfl
        rw [h1]
        simp [ψ_ring, ψ₀] }
  have hψ_ι : ∀ p : MvPolynomial (Fin (r + 1)) k, ψ (ι p) = ψ₀ p := fun p ↦
    IsLocalization.Away.lift_eq (torusDenom k r) hψ₀_denom p
  have hψ_X0 : ψ (ι (MvPolynomial.X 0)) = coordX := by
    rw [hψ_ι]; simp [ψ₀]
  have hψ_Xi : ∀ i : Fin r, ψ (ι (MvPolynomial.X (Fin.succ i))) = coordExp (e i) := by
    intro i; rw [hψ_ι]; simp [ψ₀]
  have hψ_u : ∀ i : Fin r, ∀ m : ℤ, ψ ((u i ^ m : Sˣ) : S) = coordExp (m • e i) := by
    intro i m
    have h1 : (Units.map ψ.toRingHom.toMonoidHom (u i) : (YuCoordRing k Λ₀)ˣ) =
        coordExpUnit (e i) := by
      ext
      simp [hu_val, hψ_Xi]
    have h2 : ((Units.map ψ.toRingHom.toMonoidHom (u i ^ m) : (YuCoordRing k Λ₀)ˣ) :
        YuCoordRing k Λ₀) =
        ((coordExpUnit (e i) ^ m : (YuCoordRing k Λ₀)ˣ) : YuCoordRing k Λ₀) := by
      rw [map_zpow, h1]
    rw [Units.coe_map, ← coordExp_zsmul] at h2
    exact h2
  have hleft : ψ.comp φ = AlgHom.id k (YuCoordRing k Λ₀) := by
    apply Polynomial.algHom_ext'
    · apply AddMonoidAlgebra.algHom_ext
      · intro x
        change ψ (φ (coordExp x)) = coordExp x
        rw [hφ_exp, map_prod]
        have hterm : ∀ i : Fin r, ψ ((u i ^ (e.repr x i) : Sˣ) : S) =
            coordExp ((e.repr x i) • e i) := fun i ↦ hψ_u i (e.repr x i)
        rw [Finset.prod_congr rfl fun i _ ↦ hterm i]
        have hsum : ∀ T : Finset (Fin r),
            (∏ i ∈ T, (coordExp ((e.repr x i) • e i) : YuCoordRing k Λ₀)) =
            coordExp (∑ i ∈ T, (e.repr x i) • e i) := by
          intro T
          induction T using Finset.cons_induction with
          | empty => simp
          | cons a s ha ih =>
            rw [Finset.prod_cons, Finset.sum_cons, coordExp_add, ih]
        rw [hsum Finset.univ, e.sum_repr x]
      · ext
    · change ψ (φ coordX) = coordX
      rw [hφ_X, hψ_X0]
  have hright : φ.comp ψ = AlgHom.id k S := by
    apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers (torusDenom k r))
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, AlgHom.coe_toRingHom, AlgHom.comp_apply, AlgHom.id_apply]
      change φ (ψ (ι (MvPolynomial.C c))) = ι (MvPolynomial.C c)
      rw [hψ_ι]
      simpa [ψ₀, ι] using φ.commutes c
    · intro j
      simp only [RingHom.comp_apply, AlgHom.coe_toRingHom, AlgHom.comp_apply, AlgHom.id_apply]
      change φ (ψ (ι (MvPolynomial.X j))) = ι (MvPolynomial.X j)
      refine Fin.cases ?_ ?_ j
      · rw [hψ_X0, hφ_X]
      · intro i; rw [hψ_Xi, hφ_basis]
  exact AlgEquiv.ofAlgHom φ ψ hright hleft

private noncomputable def latticeChooseBasis (Λ₀ : Submodule ℤ (Fin n → ℤ)) :
    Module.Basis (Fin (Module.finrank ℤ Λ₀)) ℤ Λ₀ :=
  (Module.Free.chooseBasis ℤ Λ₀).reindex
    (Fintype.equivFinOfCardEq (Module.finrank_eq_card_chooseBasisIndex ℤ Λ₀).symm)

theorem isDomain_yuCoordRing : IsDomain (YuCoordRing k Λ₀) := by
  let r := Module.finrank ℤ Λ₀
  let eqv := coordRingEquivLocalization (k := k) (latticeChooseBasis Λ₀)
  have hle : Submonoid.powers (torusDenom k r) ≤ nonZeroDivisors (MvPolynomial (Fin (r + 1)) k) :=
    powers_le_nonZeroDivisors_of_noZeroDivisors (torusDenom_ne_zero k r)
  have _ : IsDomain (Localization.Away (torusDenom k r)) := IsLocalization.isDomain_localization hle
  exact eqv.injective.isDomain eqv.toRingHom

theorem finiteType_yuCoordRing : Algebra.FiniteType k (YuCoordRing k Λ₀) := by
  let r := Module.finrank ℤ Λ₀
  let eqv := coordRingEquivLocalization (k := k) (latticeChooseBasis Λ₀)
  have hft_S : Algebra.FiniteType k (Localization.Away (torusDenom k r)) := inferInstance
  exact Algebra.FiniteType.equiv hft_S eqv.symm

theorem isNoetherianRing_yuCoordRing : IsNoetherianRing (YuCoordRing k Λ₀) := by
  let _ : Algebra.FiniteType k (YuCoordRing k Λ₀) := finiteType_yuCoordRing
  exact Algebra.FiniteType.isNoetherianRing k (YuCoordRing k Λ₀)

theorem isCohenMacaulay_yuCoordRing : TauCeti.Ring.IsCohenMacaulay (YuCoordRing k Λ₀) := by
  let r := Module.finrank ℤ Λ₀
  let eqv := coordRingEquivLocalization (k := k) (latticeChooseBasis Λ₀)
  have hk_loc : ∀ (p : Ideal k) [p.IsPrime],
      Module.IsCohenMacaulay (Localization.AtPrime p) (Localization.AtPrime p) := by
    intro p _
    have hbot : p = ⊥ := (Ideal.eq_bot_or_top p).resolve_right Ideal.IsPrime.ne_top'
    have hfield : IsField (Localization.AtPrime p) :=
      { exists_pair_ne := ⟨0, 1, zero_ne_one⟩
        mul_comm := mul_comm
        mul_inv_cancel := fun {x} hx ↦ by
          induction x using Localization.induction_on with | H as =>
          rcases as with ⟨a, s⟩
          have ha0 : a ≠ 0 := by
            intro h0; subst h0
            exact hx (Localization.mk_zero s)
          have hap : a ∈ p.primeCompl := by
            change a ∉ p; rw [hbot]; exact ha0
          refine ⟨Localization.mk s.val ⟨a, hap⟩, ?_⟩
          rw [Localization.mk_mul, mul_comm a s.val]
          exact Localization.mk_self ⟨s.val * a, p.primeCompl.mul_mem s.property hap⟩ }
    let _ : Field (Localization.AtPrime p) := hfield.toField
    exact Module.isCohenMacaulay_of_krullDimLE_zero
  have hcm_mv : TauCeti.Ring.IsCohenMacaulay (MvPolynomial (Fin (r + 1)) k) :=
    TauCeti.Ring.isCohenMacaulay_iff_forall_localization.mpr fun p _ ↦
      MvPolynomial.isCohenMacaulay_localization_atPrime hk_loc p
  have hcm_loc : TauCeti.Ring.IsCohenMacaulay (Localization.Away (torusDenom k r)) :=
    TauCeti.Ring.IsCohenMacaulay.of_isLocalization (Submonoid.powers (torusDenom k r)) _
  exact eqv.symm.toRingEquiv.isCohenMacaulay

theorem ringKrullDim_yuCoordRing :
    ringKrullDim (YuCoordRing k Λ₀) = ((Module.finrank ℤ Λ₀ + 1 : ℕ) : WithBot ℕ∞) := by
  let r := Module.finrank ℤ Λ₀
  let eqv := coordRingEquivLocalization (k := k) (latticeChooseBasis Λ₀)
  rw [ringKrullDim_eq_of_ringEquiv eqv.toRingEquiv]
  rw [TauCeti.ringKrullDim_localization_away k (torusDenom_ne_zero k r)
    (Localization.Away (torusDenom k r))]
  rw [TauCeti.ringKrullDim_eq_toNat_trdeg k (MvPolynomial (Fin (r + 1)) k)]
  rw [MvPolynomial.trdeg_of_isDomain, Cardinal.mk_fintype, Fintype.card_fin,
    Cardinal.lift_natCast, Cardinal.toNat_natCast]

theorem height_add_ringKrullDim_quotient_yuCoordRing (P : Ideal (YuCoordRing k Λ₀)) [P.IsPrime] :
    (P.height : WithBot ℕ∞) + ringKrullDim (YuCoordRing k Λ₀ ⧸ P) =
      ((Module.finrank ℤ Λ₀ + 1 : ℕ) : WithBot ℕ∞) := by
  let _ : IsDomain (YuCoordRing k Λ₀) := isDomain_yuCoordRing
  let _ : Algebra.FiniteType k (YuCoordRing k Λ₀) := finiteType_yuCoordRing
  rw [Ideal.height_add_ringKrullDim_quotient_of_finiteType k P, ringKrullDim_yuCoordRing]

private theorem map_ofList_eq {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (rs : List R) :
    (Ideal.ofList rs).map f = Ideal.ofList (rs.map f) := by
  rw [Ideal.ofList, Ideal.ofList, Ideal.map_span]
  congr 1
  ext y
  simp [List.mem_map]

private theorem annihilator_quotient_eq {R : Type*} [CommRing R] (I : Ideal R) :
    Module.annihilator R (R ⧸ I) = I := by
  ext r
  simp only [Module.mem_annihilator]
  constructor
  · intro hr
    have h1 := hr (Ideal.Quotient.mk I 1)
    change Ideal.Quotient.mk I (r * 1) = 0 at h1
    rw [mul_one] at h1
    exact Ideal.Quotient.eq_zero_iff_mem.mp h1
  · intro hr q
    induction q using Quotient.inductionOn with | h x =>
    change Ideal.Quotient.mk I (r * x) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (I.mul_mem_right x hr)

/-- **Global unmixedness** for weakly regular sequences in `YuCoordRing k Λ₀`: every associated
prime of `B ⧸ Ideal.ofList rs` is minimal over `Ideal.ofList rs`, and every minimal prime has
height equal to `rs.length`. -/
theorem associatedPrimes_quotient_ofList_and_height (rs : List (YuCoordRing k Λ₀))
    (hreg : RingTheory.Sequence.IsWeaklyRegular (YuCoordRing k Λ₀) rs) :
    associatedPrimes (YuCoordRing k Λ₀) (YuCoordRing k Λ₀ ⧸ Ideal.ofList rs) =
        (Ideal.ofList rs).minimalPrimes ∧
      ∀ Q ∈ (Ideal.ofList rs).minimalPrimes, Q.height = (rs.length : ℕ∞) := by
  let B := YuCoordRing k Λ₀
  let _ : IsNoetherianRing B := isNoetherianRing_yuCoordRing
  let _ : TauCeti.Ring.IsCohenMacaulay B := isCohenMacaulay_yuCoordRing
  set J : Ideal B := Ideal.ofList rs
  have hloc_cm : ∀ (Q : Ideal B) [Q.IsPrime], J ≤ Q →
      let S := Localization.AtPrime Q
      RingTheory.Sequence.IsRegular S (rs.map (algebraMap B S)) ∧
        Module.IsCohenMacaulay S
          (S ⧸ Ideal.ofList (rs.map (algebraMap B S)) • (⊤ : Submodule S S)) := by
    intro Q _ hJQ
    let S := Localization.AtPrime Q
    have hmem : ∀ r ∈ rs, r ∈ Q := fun r hr ↦ hJQ (Ideal.subset_span hr)
    have hregS : RingTheory.Sequence.IsRegular S (rs.map (algebraMap B S)) :=
      hreg.isRegular_of_isLocalization_of_mem S Q hmem
    have hcmS : Module.IsCohenMacaulay S S :=
      TauCeti.Ring.isCohenMacaulay_iff_forall_localization.mp inferInstance Q
    exact ⟨hregS, (Module.isCohenMacaulay_quotient_ofList_smul_iff _ hregS).mpr hcmS⟩
  have hmax_under : ∀ (Q : Ideal B) [Q.IsPrime],
      (IsLocalRing.maximalIdeal (Localization.AtPrime Q)).under B = Q := by
    intro Q hQ
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal Q (Localization.AtPrime Q)]
    exact IsLocalization.under_map_of_isPrime_disjoint Q.primeCompl (Localization.AtPrime Q) hQ
      disjoint_compl_left
  have hloc_equiv : ∀ (Q : Ideal B) [Q.IsPrime],
      let S := Localization.AtPrime Q
      LocalizedModule Q.primeCompl (B ⧸ J) ≃ₗ[S]
        (S ⧸ Ideal.ofList (rs.map (algebraMap B S)) • (⊤ : Submodule S S)) := by
    intro Q _
    let S := Localization.AtPrime Q
    have hmap : J.map (algebraMap B S) = Ideal.ofList (rs.map (algebraMap B S)) :=
      map_ofList_eq (algebraMap B S) rs
    have hsmul : Ideal.ofList (rs.map (algebraMap B S)) • (⊤ : Submodule S S) =
        Ideal.ofList (rs.map (algebraMap B S)) := by
      rw [Ideal.smul_eq_mul, Ideal.mul_top]
    let eR_B : LocalizedModule Q.primeCompl B ≃ₗ[B] S :=
      IsLocalizedModule.linearEquiv Q.primeCompl (LocalizedModule.mkLinearMap Q.primeCompl B)
        (Algebra.linearMap B S)
    let eR : LocalizedModule Q.primeCompl B ≃ₗ[S] S := eR_B.restrictScalars S
    have heR_mk' : ∀ (b : B) (s : Q.primeCompl),
        eR (IsLocalizedModule.mk' (LocalizedModule.mkLinearMap Q.primeCompl B) b s) =
          Localization.mk 1 s * algebraMap B S b := by
      intro b s
      have h1 : eR_B (LocalizedModule.mkLinearMap Q.primeCompl B b) = algebraMap B S b :=
        IsLocalizedModule.linearEquiv_apply Q.primeCompl
          (LocalizedModule.mkLinearMap Q.primeCompl B) (Algebra.linearMap B S) b
      have hspec := IsLocalizedModule.mk'_cancel' (LocalizedModule.mkLinearMap Q.primeCompl B) b s
      rw [Submonoid.smul_def] at hspec
      have heq := congrArg eR_B hspec
      rw [map_smul, h1, Algebra.smul_def] at heq
      have hs_unit : IsUnit (algebraMap B S s) := IsLocalization.map_units S s
      apply hs_unit.mul_left_cancel
      have hmul : algebraMap B S s * Localization.mk (1 : B) s = 1 := by
        rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, mul_one, one_mul,
          Localization.mk_self]
      calc algebraMap B S s *
            eR (IsLocalizedModule.mk' (LocalizedModule.mkLinearMap Q.primeCompl B) b s)
          = algebraMap B S b := heq
        _ = (algebraMap B S s * Localization.mk 1 s) * algebraMap B S b := by rw [hmul, one_mul]
        _ = algebraMap B S s * (Localization.mk 1 s * algebraMap B S b) := by ring
    have hJ_map : (J.localized Q.primeCompl).map eR.toLinearMap =
        (J.map (algebraMap B S) : Submodule S S) := by
      ext x
      simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap]
      constructor
      · rintro ⟨y, hy, rfl⟩
        rcases hy with ⟨b, hbJ, s, rfl⟩
        rw [heR_mk']
        exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hbJ)
      · intro hx
        rw [IsLocalization.mem_map_algebraMap_iff Q.primeCompl S] at hx
        rcases hx with ⟨⟨⟨b, hbJ⟩, s⟩, hsb⟩
        refine ⟨IsLocalizedModule.mk' (LocalizedModule.mkLinearMap Q.primeCompl B) b s,
          ⟨b, hbJ, s, rfl⟩, ?_⟩
        rw [heR_mk']
        have hs_unit : IsUnit (algebraMap B S s) := IsLocalization.map_units S s
        apply hs_unit.mul_left_cancel
        have hmul : algebraMap B S s * Localization.mk (1 : B) s = 1 := by
          rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, mul_one, one_mul,
            Localization.mk_self]
        calc algebraMap B S s * (Localization.mk 1 s * algebraMap B S b)
            = (algebraMap B S s * Localization.mk 1 s) * algebraMap B S b := by ring
          _ = algebraMap B S b := by rw [hmul, one_mul]
          _ = algebraMap B S s * x := by rw [← hsb, mul_comm]
    have hJ_comap : J.localized Q.primeCompl =
        Submodule.comap eR.toLinearMap (J.map (algebraMap B S) : Submodule S S) := by
      rw [← hJ_map, Submodule.comap_map_eq_of_injective eR.injective]
    let eQ : (LocalizedModule Q.primeCompl B ⧸ J.localized Q.primeCompl) ≃ₗ[S]
        (S ⧸ J.map (algebraMap B S)) :=
      LinearEquiv.ofLinearMap
        (Submodule.mapQ (J.localized Q.primeCompl) (J.map (algebraMap B S)) eR.toLinearMap
          (le_of_eq hJ_comap))
        (Submodule.mapQ (J.map (algebraMap B S)) (J.localized Q.primeCompl) eR.symm.toLinearMap
          (by
            intro x hx
            rw [Submodule.mem_comap, LinearEquiv.coe_toLinearMap, hJ_comap, Submodule.mem_comap,
              LinearEquiv.coe_toLinearMap, eR.apply_symm_apply]
            exact hx))
        (by
          apply LinearMap.ext; intro x
          induction x using Submodule.Quotient.induction_on with | H a =>
          exact congrArg (Ideal.Quotient.mk _) (eR.apply_symm_apply a))
        (by
          apply LinearMap.ext; intro x
          induction x using Submodule.Quotient.induction_on with | H a =>
          exact congrArg (Ideal.Quotient.mk _) (eR.symm_apply_apply a))
    let e1 : LocalizedModule Q.primeCompl (B ⧸ J) ≃ₗ[S] (S ⧸ J.map (algebraMap B S)) :=
      (localizedQuotientEquiv (p := Q.primeCompl) (M' := J)).symm.trans eQ
    exact e1.trans (Submodule.quotEquivOfEq _ _ (by rw [hmap, hsmul]))
  have hass : associatedPrimes B (B ⧸ J) = J.minimalPrimes := by
    refine Set.Subset.antisymm (fun Q hQ ↦ ?_) ?_
    · have hQprime : Q.IsPrime := (AssociatedPrimes.mem_iff.mp hQ).isPrime
      have hJQ : J ≤ Q := by
        have hannQ := (AssociatedPrimes.mem_iff.mp hQ).annihilator_le
        intro r hr
        apply hannQ
        rw [Submodule.mem_annihilator]
        intro q _
        induction q using Quotient.inductionOn with | h x =>
        change Ideal.Quotient.mk J (r * x) = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (J.mul_mem_right x hr)
      let S := Localization.AtPrime Q
      have : Q.IsPrime := hQprime
      have hmax_ass : IsLocalRing.maximalIdeal S ∈
          associatedPrimes S (LocalizedModule Q.primeCompl (B ⧸ J)) :=
        (LinearMap.maximalIdeal_mem_associatedPrimes_iff_of_isLocalizedModule
          (LocalizedModule.mkLinearMap Q.primeCompl (B ⧸ J)) (IsNoetherian.noetherian Q)).mpr hQ
      let eqv := hloc_equiv Q
      have hmax_ass' : IsLocalRing.maximalIdeal S ∈
          associatedPrimes S
            (S ⧸ Ideal.ofList (rs.map (algebraMap B S)) • (⊤ : Submodule S S)) := by
        rwa [← LinearEquiv.AssociatedPrimes.eq eqv]
      have hcmQ := (hloc_cm Q hJQ).2
      rw [hcmQ.associatedPrimes_eq_minimalPrimes] at hmax_ass'
      have hann : Module.annihilator S
          (S ⧸ Ideal.ofList (rs.map (algebraMap B S)) • (⊤ : Submodule S S)) =
          J.map (algebraMap B S) := by
        rw [Ideal.smul_eq_mul, Ideal.mul_top, annihilator_quotient_eq, map_ofList_eq]
      rw [hann] at hmax_ass'
      refine ⟨⟨hQprime, hJQ⟩, fun P ⟨hPprime, hJP⟩ hPQ ↦ ?_⟩
      have hdisj : Disjoint (Q.primeCompl : Set B) P :=
        Set.disjoint_left.mpr fun x hxQ hxP ↦ hxQ (hPQ hxP)
      have hPmap_prime : (P.map (algebraMap B S)).IsPrime :=
        IsLocalization.isPrime_of_isPrime_disjoint Q.primeCompl S P hPprime hdisj
      have hPmap_le : P.map (algebraMap B S) ≤ IsLocalRing.maximalIdeal S := by
        rw [Ideal.map_le_iff_le_comap]
        exact hPQ.trans (le_of_eq (hmax_under Q).symm)
      have hJmap_le : J.map (algebraMap B S) ≤ P.map (algebraMap B S) := Ideal.map_mono hJP
      have hge := hmax_ass'.2 ⟨hPmap_prime, hJmap_le⟩ hPmap_le
      calc Q = (IsLocalRing.maximalIdeal S).under B := (hmax_under Q).symm
        _ ≤ (P.map (algebraMap B S)).under B := Ideal.comap_mono hge
        _ = P := IsLocalization.under_map_of_isPrime_disjoint Q.primeCompl S hPprime hdisj
    · have h := Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes B (B ⧸ J)
      rwa [annihilator_quotient_eq] at h
  refine ⟨hass, fun Q hQ ↦ ?_⟩
  have hQprime : Q.IsPrime := hQ.1.1
  have hJQ : J ≤ Q := hQ.1.2
  let S := Localization.AtPrime Q
  have hregS := (hloc_cm Q hJQ).1
  have hdim_eq := Module.supportDim_add_length_eq_supportDim_of_isRegular
    (rs.map (algebraMap B S)) hregS
  rw [List.length_map, Module.supportDim_self_eq_ringKrullDim] at hdim_eq
  have hsmul : Ideal.ofList (rs.map (algebraMap B S)) • (⊤ : Submodule S S) =
      J.map (algebraMap B S) := by
    rw [Ideal.smul_eq_mul, Ideal.mul_top, map_ofList_eq]
  have hsupp0 : Module.supportDim S
      (S ⧸ Ideal.ofList (rs.map (algebraMap B S)) • (⊤ : Submodule S S)) = 0 := by
    rw [Module.supportDim_eq_ringKrullDim_quotient_annihilator, hsmul, annihilator_quotient_eq]
    have hkrull0 : Ring.KrullDimLE 0 (S ⧸ J.map (algebraMap B S)) := by
      rw [Ring.krullDimLE_zero_iff]
      intro q hq
      have hq_comap : (q.comap (Ideal.Quotient.mk (J.map (algebraMap B S)))).IsPrime :=
        hq.comap _
      set P' := q.comap (Ideal.Quotient.mk (J.map (algebraMap B S)))
      have hJleP' : J.map (algebraMap B S) ≤ P' := by
        intro x hx
        change Ideal.Quotient.mk _ x ∈ q
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]; exact q.zero_mem
      have hP'_eq : P' = IsLocalRing.maximalIdeal S := by
        refine le_antisymm (IsLocalRing.le_maximalIdeal hq_comap.ne_top) ?_
        set P₀ := P'.under B
        have hP₀_prime : P₀.IsPrime := hq_comap.comap _
        have hJP₀ : J ≤ P₀ := fun x hx ↦ hJleP' (Ideal.mem_map_of_mem _ hx)
        have hP₀Q : P₀ ≤ Q := by
          calc P₀ = P'.under B := rfl
            _ ≤ (IsLocalRing.maximalIdeal S).under B :=
              Ideal.comap_mono (IsLocalRing.le_maximalIdeal hq_comap.ne_top)
            _ = Q := hmax_under Q
        have hQleP₀ : Q ≤ P₀ := hQ.2 ⟨hP₀_prime, hJP₀⟩ hP₀Q
        have hmap_eq : P₀.map (algebraMap B S) = P' :=
          IsLocalization.map_under Q.primeCompl S P'
        rw [← hmap_eq, ← IsLocalization.AtPrime.map_eq_maximalIdeal Q S]
        exact Ideal.map_mono hQleP₀
      have hmaxP' : P'.IsMaximal := hP'_eq ▸ IsLocalRing.maximalIdeal.isMaximal S
      have hmap_q : P'.map (Ideal.Quotient.mk (J.map (algebraMap B S))) = q :=
        Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective q
      rw [← hmap_q]
      exact (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mpr <| by
        let e := DoubleQuot.quotQuotEquivQuotOfLE hJleP'
        let _ := Ideal.Quotient.field P'
        exact e.isField (Field.toIsField (S ⧸ P'))
    have hJmap_le_max : J.map (algebraMap B S) ≤ IsLocalRing.maximalIdeal S := by
      rw [Ideal.map_le_iff_le_comap]
      exact hJQ.trans (le_of_eq (hmax_under Q).symm)
    have hnt : Nontrivial (S ⧸ J.map (algebraMap B S)) :=
      Ideal.Quotient.nontrivial_iff.mpr fun htop ↦
        (IsLocalRing.maximalIdeal.isMaximal S).ne_top (eq_top_iff.mpr (htop ▸ hJmap_le_max))
    exact le_antisymm (Ring.krullDimLE_iff.mp hkrull0) ringKrullDim_nonneg_of_nontrivial
  rw [hsupp0, zero_add] at hdim_eq
  have hht : (Q.height : WithBot ℕ∞) = ringKrullDim S :=
    (IsLocalization.AtPrime.ringKrullDim_eq_height Q S).symm
  rw [← hdim_eq] at hht
  exact_mod_cast hht

end CoordRing

/-! ### Section 2: Degree-1 Space, Graded Blowup `YuGradedRing`, and Homogenization -/

section GradedBlowup

/-- The set of degree-1 monomials `{ X^ℓ e^x : ℓ < L₀, x ∈ Ω }` in `YuCoordRing k Λ₀`. -/
noncomputable def yuDegOneSet (k : Type*) [Field k] {n : ℕ} (Λ₀ : Submodule ℤ (Fin n → ℤ))
    (L₀ : ℕ) (Ω : Set (Fin n → ℤ)) : Set (YuCoordRing k Λ₀) :=
  { f | ∃ ℓ < L₀, ∃ x : Λ₀, x.val ∈ Ω ∧ f = coordMon ℓ x }

/-- The degree-1 `k`-subspace `V₁ = span_k { X^ℓ e^x : ℓ < L₀, x ∈ Ω }`. -/
noncomputable def yuDegOneSubmodule (k : Type*) [Field k] {n : ℕ} (Λ₀ : Submodule ℤ (Fin n → ℤ))
    (L₀ : ℕ) (Ω : Set (Fin n → ℤ)) : Submodule k (YuCoordRing k Λ₀) :=
  Submodule.span k (yuDegOneSet k Λ₀ L₀ Ω)

/-- The graded blowup `R = ⨁_m V₁^m T^m ⊆ B[T]`. -/
noncomputable abbrev YuGradedRing (k : Type*) [Field k] {n : ℕ} (Λ₀ : Submodule ℤ (Fin n → ℤ))
    (L₀ : ℕ) (Ω : Set (Fin n → ℤ)) :=
  TauCeti.coeffSubalgebra (fun m ↦ yuDegOneSubmodule k Λ₀ L₀ Ω ^ m)

variable {k : Type*} [Field k] {n : ℕ} {Λ₀ : Submodule ℤ (Fin n → ℤ)}

/-- Degree-`m` homogeneous monomial `f · T_R^m` in `YuGradedRing k Λ₀ L₀ Ω`. -/
noncomputable def yuGradedMonomial {L₀ : ℕ} {Ω : Set (Fin n → ℤ)} (m : ℕ)
    (f : YuCoordRing k Λ₀) (hf : f ∈ yuDegOneSubmodule k Λ₀ L₀ Ω ^ m) :
    YuGradedRing k Λ₀ L₀ Ω :=
  TauCeti.coeffSubalgebra.monomial (fun j ↦ yuDegOneSubmodule k Λ₀ L₀ Ω ^ j) m f hf

@[simp]
theorem coe_yuGradedMonomial {L₀ : ℕ} {Ω : Set (Fin n → ℤ)} (m : ℕ)
    (f : YuCoordRing k Λ₀) (hf : f ∈ yuDegOneSubmodule k Λ₀ L₀ Ω ^ m) :
    ((yuGradedMonomial (L₀ := L₀) (Ω := Ω) m f hf : YuGradedRing k Λ₀ L₀ Ω) :
      Polynomial (YuCoordRing k Λ₀)) = Polynomial.monomial m f :=
  TauCeti.coeffSubalgebra.coe_monomial m f hf

theorem one_mem_yuDegOneSubmodule {L₀ : ℕ} (hL₀ : 1 ≤ L₀) {Ω : Set (Fin n → ℤ)} (h0 : 0 ∈ Ω) :
    (1 : YuCoordRing k Λ₀) ∈ yuDegOneSubmodule k Λ₀ L₀ Ω := by
  refine Submodule.subset_span ⟨0, hL₀, 0, h0, coordMon_zero_zero.symm⟩

theorem yuDegOneSet_finite (L₀ : ℕ) {Ω : Set (Fin n → ℤ)} (hΩ : Ω.Finite) :
    (yuDegOneSet k Λ₀ L₀ Ω).Finite := by
  classical
  have hprod : (Set.Iio L₀ ×ˢ Ω).Finite := (Set.finite_Iio L₀).prod hΩ
  refine (hprod.image fun p : ℕ × (Fin n → ℤ) ↦
    if hx : p.2 ∈ Λ₀ then (coordMon p.1 ⟨p.2, hx⟩ : YuCoordRing k Λ₀) else 0).subset ?_
  rintro f ⟨ℓ, hℓ, x, hxΩ, rfl⟩
  exact ⟨(ℓ, x.val), ⟨hℓ, hxΩ⟩, by simp [x.property]⟩

private theorem one_mem_submodule_one :
    (1 : YuCoordRing k Λ₀) ∈ (1 : Submodule k (YuCoordRing k Λ₀)) :=
  Submodule.mem_one.mpr ⟨1, by simp [Algebra.algebraMap_eq_smul_one]⟩

/-- Exact monomial characterization of the powers `(yuDegOneSubmodule)^m`. -/
theorem yuDegOneSubmodule_pow_eq_span {L₀ : ℕ} (hL₀ : 1 ≤ L₀) {Ω : Set (Fin n → ℤ)}
    (hΩΛ : Ω ⊆ (Λ₀ : Set (Fin n → ℤ))) (m : ℕ) :
    yuDegOneSubmodule k Λ₀ L₀ Ω ^ m =
      Submodule.span k
        { f : YuCoordRing k Λ₀ | ∃ ℓ ≤ m * (L₀ - 1), ∃ x : Λ₀, x.val ∈ sumset m Ω ∧
            f = coordMon ℓ x } := by
  induction m with
  | zero =>
    rw [pow_zero]
    refine le_antisymm ?_ ?_
    · rw [Submodule.one_eq_span]
      refine Submodule.span_mono ?_
      rintro f rfl
      refine ⟨0, Nat.zero_le _, 0, ?_, coordMon_zero_zero.symm⟩
      rw [mem_sumset]
      exact ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, by simp⟩
    · rw [Submodule.span_le]
      rintro f ⟨ℓ, hℓ, x, hx, rfl⟩
      have hℓ0 : ℓ = 0 := by omega
      rw [mem_sumset] at hx
      rcases hx with ⟨v, _, hv⟩
      have hx0 : x = 0 := Subtype.ext (by simpa using hv.symm)
      subst hℓ0; subst hx0
      rw [coordMon_zero_zero]
      exact one_mem_submodule_one
  | succ m ih =>
    rw [pow_succ, ih, yuDegOneSubmodule, Submodule.span_mul_span]
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨f₁, ⟨ℓ₁, hℓ₁, x₁, hx₁, rfl⟩, f₂, ⟨ℓ₂, hℓ₂, x₂, hx₂, rfl⟩, rfl⟩
      refine Submodule.subset_span ⟨ℓ₁ + ℓ₂, ?_, x₁ + x₂, ?_, coordMon_mul ℓ₁ ℓ₂ x₁ x₂⟩
      · rw [Nat.succ_mul]; omega
      · rw [mem_sumset] at hx₁ ⊢
        rcases hx₁ with ⟨v, hv, hvsum⟩
        refine ⟨Fin.snoc v x₂.val, fun i ↦ ?_, ?_⟩
        · refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · simpa using hx₂
          · simpa [Fin.snoc_castSucc] using hv j
        · rw [Fin.sum_univ_castSucc]
          simp [Fin.snoc_castSucc, Fin.snoc_last, hvsum]
    · rw [Submodule.span_le]
      rintro f ⟨ℓ, hℓ, x, hx, rfl⟩
      rw [mem_sumset] at hx
      rcases hx with ⟨v, hv, hvsum⟩
      set ℓ₂ : ℕ := min ℓ (L₀ - 1)
      set ℓ₁ : ℕ := ℓ - ℓ₂
      have hℓ_sum : ℓ₁ + ℓ₂ = ℓ := by omega
      have hℓ₂_lt : ℓ₂ < L₀ := by omega
      have hℓ₁_le : ℓ₁ ≤ m * (L₀ - 1) := by rw [Nat.succ_mul] at hℓ; omega
      set y₂ : Fin n → ℤ := v (Fin.last m)
      have hy₂Ω : y₂ ∈ Ω := hv (Fin.last m)
      set y₁ : Fin n → ℤ := ∑ j : Fin m, v (Fin.castSucc j)
      have hy₁_sum : y₁ ∈ sumset m Ω :=
        mem_sumset.mpr ⟨fun j ↦ v (Fin.castSucc j), fun j ↦ hv _, rfl⟩
      have hy₁Λ : y₁ ∈ Λ₀ := Submodule.sum_mem Λ₀ fun j _ ↦ hΩΛ (hv _)
      have hx_eq : x = ⟨y₁, hy₁Λ⟩ + ⟨y₂, hΩΛ hy₂Ω⟩ := by
        apply Subtype.ext
        rw [← hvsum, Fin.sum_univ_castSucc]
        rfl
      refine Submodule.subset_span ?_
      refine ⟨coordMon ℓ₁ ⟨y₁, hy₁Λ⟩, ⟨ℓ₁, hℓ₁_le, ⟨y₁, hy₁Λ⟩, hy₁_sum, rfl⟩,
        coordMon ℓ₂ ⟨y₂, hΩΛ hy₂Ω⟩, ⟨ℓ₂, hℓ₂_lt, ⟨y₂, hΩΛ hy₂Ω⟩, hy₂Ω, rfl⟩, ?_⟩
      dsimp only
      rw [coordMon_mul, hℓ_sum, ← hx_eq]

/-- Exact `k`-dimension of the `m`-th power `(yuDegOneSubmodule)^m`. -/
theorem finrank_yuDegOneSubmodule_pow {L₀ : ℕ} (hL₀ : 1 ≤ L₀) {Ω : Set (Fin n → ℤ)}
    (hΩΛ : Ω ⊆ (Λ₀ : Set (Fin n → ℤ))) (hΩfin : Ω.Finite) (m : ℕ) :
    Module.finrank k ↥(yuDegOneSubmodule k Λ₀ L₀ Ω ^ m) =
      (m * (L₀ - 1) + 1) * (sumset m Ω).ncard := by
  classical
  have hsum_fin : (sumset m Ω).Finite := by
    have hpi : (Set.pi Set.univ (fun _ : Fin m ↦ Ω)).Finite := Set.Finite.pi fun _ ↦ hΩfin
    refine (hpi.image fun v : Fin m → (Fin n → ℤ) ↦ ∑ i, v i).subset ?_
    intro x hx
    rw [mem_sumset] at hx
    rcases hx with ⟨v, hv, rfl⟩
    exact ⟨v, fun i _ ↦ hv i, rfl⟩
  have hsumΛ : sumset m Ω ⊆ (Λ₀ : Set (Fin n → ℤ)) := by
    intro x hx
    rw [mem_sumset] at hx
    rcases hx with ⟨v, hv, rfl⟩
    exact Submodule.sum_mem Λ₀ fun i _ ↦ hΩΛ (hv i)
  let ι := Fin (m * (L₀ - 1) + 1) × hsum_fin.toFinset
  let f : ι → ℕ × Λ₀ := fun p ↦ (p.1.val, ⟨p.2.val, hsumΛ (hsum_fin.mem_toFinset.mp p.2.property)⟩)
  let b : ι → YuCoordRing k Λ₀ :=
    (fun q : ℕ × Λ₀ ↦ (coordMon q.1 q.2 : YuCoordRing k Λ₀)) ∘ f
  have hb_mem : ∀ p : ι, b p ∈ yuDegOneSubmodule k Λ₀ L₀ Ω ^ m := by
    intro p
    rw [yuDegOneSubmodule_pow_eq_span hL₀ hΩΛ m]
    exact Submodule.subset_span ⟨p.1.val, by omega,
      ⟨p.2.val, hsumΛ (hsum_fin.mem_toFinset.mp p.2.property)⟩,
      hsum_fin.mem_toFinset.mp p.2.property, rfl⟩
  let bSub : ι → ↥(yuDegOneSubmodule k Λ₀ L₀ Ω ^ m) := fun p ↦ ⟨b p, hb_mem p⟩
  have hb_li : LinearIndependent k bSub := by
    have hinj : Function.Injective f := by
      intro p₁ p₂ h
      have h1 : p₁.1.val = p₂.1.val := congrArg Prod.fst h
      have h2 : p₁.2.val = p₂.2.val := congrArg (fun q : ℕ × Λ₀ ↦ q.2.val) h
      exact Prod.ext (Fin.ext h1) (Subtype.ext h2)
    have hli_amb : LinearIndependent k b :=
      (linearIndependent_coordMon (k := k) (Λ₀ := Λ₀)).comp f hinj
    exact hli_amb.of_comp (yuDegOneSubmodule k Λ₀ L₀ Ω ^ m).subtype
  have hb_span : ⊤ ≤ Submodule.span k (Set.range bSub) := by
    intro y _
    have hy : y.val ∈ Submodule.span k (Set.range b) := by
      have hy' := (yuDegOneSubmodule_pow_eq_span (k := k) (Λ₀ := Λ₀) hL₀ hΩΛ m).le y.property
      refine Submodule.span_mono ?_ hy'
      rintro g ⟨ℓ, hℓ, x, hx, rfl⟩
      have hℓ' : ℓ < m * (L₀ - 1) + 1 := by omega
      have hx' : x.val ∈ hsum_fin.toFinset := hsum_fin.mem_toFinset.mpr hx
      exact ⟨(⟨ℓ, hℓ'⟩, ⟨x.val, hx'⟩), rfl⟩
    have hmap : (Submodule.span k (Set.range bSub)).map (yuDegOneSubmodule k Λ₀ L₀ Ω ^ m).subtype =
        Submodule.span k (Set.range b) := by
      rw [Submodule.map_span, ← Set.range_comp]
      rfl
    rw [← hmap] at hy
    rcases hy with ⟨z, hz, hzy⟩
    have : z = y := Subtype.ext hzy
    rwa [← this]
  let bas : Module.Basis ι k ↥(yuDegOneSubmodule k Λ₀ L₀ Ω ^ m) :=
    Module.Basis.mk hb_li hb_span
  rw [Module.finrank_eq_card_basis bas]
  simp only [ι, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
  rw [Set.ncard_eq_toFinset_card _ hsum_fin]

theorem isNoetherianRing_yuGradedRing (L₀ : ℕ) {Ω : Set (Fin n → ℤ)} (hΩfin : Ω.Finite) :
    IsNoetherianRing (YuGradedRing k Λ₀ L₀ Ω) := by
  change IsNoetherianRing
    (TauCeti.coeffSubalgebra fun m ↦ Submodule.span k (yuDegOneSet k Λ₀ L₀ Ω) ^ m)
  have htop := TauCeti.coeffSubalgebra.adjoin_monomial_one_eq_top
    (R := k) (B := YuCoordRing k Λ₀) (yuDegOneSet k Λ₀ L₀ Ω)
  have hfin : (Set.range fun b : yuDegOneSet k Λ₀ L₀ Ω ↦
      TauCeti.coeffSubalgebra.monomial (fun m ↦ Submodule.span k (yuDegOneSet k Λ₀ L₀ Ω) ^ m) 1 b
        (by rw [pow_one]; exact Submodule.subset_span b.property)).Finite := by
    have _ : Finite (yuDegOneSet k Λ₀ L₀ Ω) := (yuDegOneSet_finite L₀ hΩfin).to_subtype
    exact Set.finite_range _
  have hft : Algebra.FiniteType k
      (TauCeti.coeffSubalgebra fun m ↦ Submodule.span k (yuDegOneSet k Λ₀ L₀ Ω) ^ m) :=
    ⟨⟨hfin.toFinset, by simpa only [Set.Finite.coe_toFinset] using htop⟩⟩
  exact Algebra.FiniteType.isNoetherianRing k _

theorem yuDegOneSubmodule_monotone {L₀ : ℕ} (hL₀ : 1 ≤ L₀) {Ω : Set (Fin n → ℤ)} (h0 : 0 ∈ Ω) :
    Monotone (fun m ↦ yuDegOneSubmodule k Λ₀ L₀ Ω ^ m) := by
  intro a b hab
  induction hab with
  | refl => exact le_rfl
  | @step c _ ih =>
    refine ih.trans ?_
    dsimp only
    rw [pow_succ]
    intro x hx
    simpa only [mul_one] using Submodule.mul_mem_mul hx (one_mem_yuDegOneSubmodule hL₀ h0)

/-- If `2 ≤ L₀` and `Ω` contains a `ℤ`-basis `±e_i` of `Λ₀` together with `0`, then
`⨆ m, V₁^m = ⊤` in `YuCoordRing k Λ₀`. -/
theorem iSup_yuDegOneSubmodule_pow_eq_top {r : ℕ} (e : Module.Basis (Fin r) ℤ Λ₀)
    {L₀ : ℕ} (hL₀ : 2 ≤ L₀) {Ω : Set (Fin n → ℤ)} (h0 : 0 ∈ Ω)
    (he_pos : ∀ i : Fin r, (e i).val ∈ Ω) (he_neg : ∀ i : Fin r, -(e i).val ∈ Ω) :
    (⨆ m : ℕ, yuDegOneSubmodule k Λ₀ L₀ Ω ^ m) = ⊤ := by
  rw [eq_top_iff]
  intro f _
  rw [eq_sum_coordMon f]
  refine Submodule.sum_mem _ fun ℓ _ ↦ Submodule.sum_mem _ fun x _ ↦
    Submodule.smul_mem _ _ ?_
  have hX_mem : (coordX : YuCoordRing k Λ₀) ∈ yuDegOneSubmodule k Λ₀ L₀ Ω ^ 1 := by
    rw [pow_one]
    refine Submodule.subset_span ⟨1, by omega, 0, h0, ?_⟩
    simp [coordX, coordMon, ← AddMonoidAlgebra.one_def, Polynomial.monomial_one_one_eq_X]
  have hX_pow : ∀ j : ℕ, (coordX : YuCoordRing k Λ₀) ^ j ∈ yuDegOneSubmodule k Λ₀ L₀ Ω ^ j := by
    intro j
    induction j with
    | zero => simp only [pow_zero]; exact one_mem_submodule_one
    | succ j ih =>
      rw [pow_succ, pow_succ]
      exact Submodule.mul_mem_mul ih (by simpa only [pow_one] using hX_mem)
  have hexp_mem : ∀ y : Λ₀, ∃ m : ℕ, (coordExp y : YuCoordRing k Λ₀) ∈
      yuDegOneSubmodule k Λ₀ L₀ Ω ^ m := by
    intro y
    have hgen : ∀ i : Fin r, ∀ z : ℤ,
        ∃ m : ℕ, (coordExp (z • e i) : YuCoordRing k Λ₀) ∈ yuDegOneSubmodule k Λ₀ L₀ Ω ^ m := by
      intro i z
      refine ⟨z.natAbs, ?_⟩
      induction z using Int.induction_on with
      | zero =>
        simp only [zero_smul, coordExp_zero, Int.natAbs_zero, pow_zero]
        exact one_mem_submodule_one
      | succ k ih =>
        have hnat : ((k : ℤ) + 1).natAbs = (k : ℤ).natAbs + 1 := by omega
        rw [hnat, pow_succ, add_smul, one_smul, coordExp_add]
        refine Submodule.mul_mem_mul ih (Submodule.subset_span ⟨0, by omega, e i, he_pos i, ?_⟩)
        simp [coordExp, coordMon, Polynomial.monomial_zero_left]
      | pred k ih =>
        have hnat : (-(k : ℤ) - 1).natAbs = (-(k : ℤ)).natAbs + 1 := by omega
        rw [hnat, pow_succ, sub_smul, one_smul, sub_eq_add_neg, coordExp_add]
        refine Submodule.mul_mem_mul ih
          (Submodule.subset_span ⟨0, by omega, -(e i), he_neg i, ?_⟩)
        simp [coordExp, coordMon, Polynomial.monomial_zero_left]
    choose m hm using fun i : Fin r ↦ hgen i (e.repr y i)
    refine ⟨∑ i : Fin r, m i, ?_⟩
    have hprod_aux : ∀ T : Finset (Fin r),
        (coordExp (∑ i ∈ T, (e.repr y i) • e i) : YuCoordRing k Λ₀) =
          ∏ i ∈ T, coordExp ((e.repr y i) • e i) := by
      intro T
      induction T using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih => rw [Finset.sum_cons, Finset.prod_cons, coordExp_add, ih]
    have hprod : (coordExp y : YuCoordRing k Λ₀) =
        ∏ i : Fin r, coordExp ((e.repr y i) • e i) := by
      simpa only [e.sum_repr y] using hprod_aux Finset.univ
    rw [hprod]
    clear hprod hprod_aux
    induction (Finset.univ : Finset (Fin r)) using Finset.cons_induction with
    | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty, pow_zero]
      exact one_mem_submodule_one
    | cons a s ha ih =>
      rw [Finset.prod_cons, Finset.sum_cons, pow_add]
      exact Submodule.mul_mem_mul (hm a) ih
  obtain ⟨m, hm⟩ := hexp_mem x
  refine Submodule.mem_iSup_of_mem (ℓ + m) ?_
  rw [← coordX_pow_mul_coordExp, pow_add]
  exact Submodule.mul_mem_mul (hX_pow ℓ) hm

/-- The homogenization `J^hom = { f ∈ R : ∀ m, f.coeff m ∈ J }` of an ideal `J ⊆ B`. -/
def homogenizeIdeal {L₀ : ℕ} {Ω : Set (Fin n → ℤ)} (J : Ideal (YuCoordRing k Λ₀)) :
    Ideal (YuGradedRing k Λ₀ L₀ Ω) where
  carrier := { f | ∀ m, (f : Polynomial (YuCoordRing k Λ₀)).coeff m ∈ J }
  add_mem' {f g} hf hg m := by
    rw [Subalgebra.coe_add, Polynomial.coeff_add]
    exact J.add_mem (hf m) (hg m)
  zero_mem' m := by simp
  smul_mem' f {g} hg m := by
    rw [smul_eq_mul, Subalgebra.coe_mul, Polynomial.coeff_mul]
    exact J.sum_mem fun x _ ↦ J.mul_mem_left _ (hg x.2)

@[simp]
theorem mem_homogenizeIdeal {L₀ : ℕ} {Ω : Set (Fin n → ℤ)} {J : Ideal (YuCoordRing k Λ₀)}
    {f : YuGradedRing k Λ₀ L₀ Ω} :
    f ∈ homogenizeIdeal (L₀ := L₀) (Ω := Ω) J ↔
      ∀ m, (f : Polynomial (YuCoordRing k Λ₀)).coeff m ∈ J :=
  Iff.rfl

theorem homogenizeIdeal_isHomogeneous {L₀ : ℕ} {Ω : Set (Fin n → ℤ)}
    (J : Ideal (YuCoordRing k Λ₀)) :
    (homogenizeIdeal (L₀ := L₀) (Ω := Ω) J).IsHomogeneous
      (TauCeti.coeffSubalgebra.grade (fun m ↦ yuDegOneSubmodule k Λ₀ L₀ Ω ^ m)) := by
  intro m f hf
  rw [mem_homogenizeIdeal]
  intro j
  rw [TauCeti.coeffSubalgebra.coe_decompose_apply, Polynomial.coeff_monomial_apply]
  split_ifs with h
  · exact h ▸ hf m
  · exact J.zero_mem

theorem homogenizeIdeal_mono {L₀ : ℕ} {Ω : Set (Fin n → ℤ)}
    {J₁ J₂ : Ideal (YuCoordRing k Λ₀)} (h : J₁ ≤ J₂) :
    homogenizeIdeal (L₀ := L₀) (Ω := Ω) J₁ ≤ homogenizeIdeal (L₀ := L₀) (Ω := Ω) J₂ :=
  fun _ hf m ↦ h (hf m)

theorem homogenizeIdeal_isPrime {L₀ : ℕ} {Ω : Set (Fin n → ℤ)}
    {P : Ideal (YuCoordRing k Λ₀)} [P.IsPrime] :
    (homogenizeIdeal (L₀ := L₀) (Ω := Ω) P).IsPrime := by
  let π : YuGradedRing k Λ₀ L₀ Ω →+* Polynomial (YuCoordRing k Λ₀ ⧸ P) :=
    (Polynomial.mapRingHom (Ideal.Quotient.mk P)).comp (YuGradedRing k Λ₀ L₀ Ω).val.toRingHom
  have hker : RingHom.ker π = homogenizeIdeal (L₀ := L₀) (Ω := Ω) P := by
    ext f
    simp only [RingHom.mem_ker, mem_homogenizeIdeal, π, RingHom.comp_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.coe_mapRingHom,
      AddMonoidAlgebra.ext_iff, DFunLike.ext_iff,
      Polynomial.coeff_map, Polynomial.coeff_zero, Ideal.Quotient.eq_zero_iff_mem]
    rfl
  rw [← hker]
  have _ : IsDomain (Polynomial (YuCoordRing k Λ₀ ⧸ P)) := inferInstance
  exact RingHom.ker_isPrime π

theorem X_notMem_homogenizeIdeal {L₀ : ℕ} (hL₀ : 1 ≤ L₀) {Ω : Set (Fin n → ℤ)} (h0 : 0 ∈ Ω)
    {P : Ideal (YuCoordRing k Λ₀)} [P.IsPrime] :
    TauCeti.coeffSubalgebra.X (fun m ↦ yuDegOneSubmodule k Λ₀ L₀ Ω ^ m)
        (by rw [pow_one]; exact one_mem_yuDegOneSubmodule hL₀ h0) ∉
      homogenizeIdeal (L₀ := L₀) (Ω := Ω) P := by
  intro hmem
  have h1 := hmem 1
  rw [TauCeti.coeffSubalgebra.coe_X, Polynomial.coeff_X_one] at h1
  exact Ideal.IsPrime.ne_top' (Ideal.eq_top_of_isUnit_mem P h1 isUnit_one)

/-- Generic characterization of `IsSMulRegular (R ⧸ H) a` via ideal membership. -/
theorem isSMulRegular_quotient_iff_mul_mem {R : Type*} [CommRing R] {H : Ideal R} {a : R} :
    IsSMulRegular (R ⧸ H) a ↔ ∀ x : R, a * x ∈ H → x ∈ H := by
  constructor
  · intro hreg x hx
    have h0 : a • Ideal.Quotient.mk H x = a • (0 : R ⧸ H) := by
      rw [smul_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
    exact Ideal.Quotient.eq_zero_iff_mem.mp (hreg h0)
  · intro hmul x y hxy
    induction x using Quotient.inductionOn with | h u =>
    induction y using Quotient.inductionOn with | h v =>
    have h0 : a • Ideal.Quotient.mk H (u - v) = 0 := by
      rw [map_sub, smul_sub, sub_eq_zero]; exact hxy
    have hmem : a * (u - v) ∈ H := Ideal.Quotient.eq_zero_iff_mem.mp h0
    exact Ideal.Quotient.eq.mpr (hmul (u - v) hmem)

/-- Regularity transfer: if `g ∈ V₁` is regular on `B ⧸ J`, then `g · T_R ∈ R₁` is non-zerodivisor
on `R ⧸ homogenizeIdeal J`. -/
theorem mul_mem_homogenizeIdeal_of_isSMulRegular {L₀ : ℕ} {Ω : Set (Fin n → ℤ)}
    {J : Ideal (YuCoordRing k Λ₀)} {g : YuCoordRing k Λ₀}
    (hg : g ∈ yuDegOneSubmodule k Λ₀ L₀ Ω)
    (hreg : IsSMulRegular (YuCoordRing k Λ₀ ⧸ J) g)
    {x : YuGradedRing k Λ₀ L₀ Ω}
    (hx : yuGradedMonomial (L₀ := L₀) (Ω := Ω) 1 g (by rwa [pow_one]) * x ∈
      homogenizeIdeal (L₀ := L₀) (Ω := Ω) J) :
    x ∈ homogenizeIdeal (L₀ := L₀) (Ω := Ω) J := by
  intro m
  have hcm := hx (m + 1)
  have hcoeff : ((yuGradedMonomial (L₀ := L₀) (Ω := Ω) 1 g (by rwa [pow_one]) * x :
      YuGradedRing k Λ₀ L₀ Ω) : Polynomial (YuCoordRing k Λ₀)).coeff (m + 1) =
      g * ((x : Polynomial (YuCoordRing k Λ₀)).coeff m) := by
    rw [Subalgebra.coe_mul, coe_yuGradedMonomial, ← Polynomial.C_mul_X_pow_eq_monomial]
    simp [pow_one, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
  rw [hcoeff] at hcm
  exact (isSMulRegular_quotient_iff_mul_mem.mp hreg) _ hcm

/-- Saturation property: if `⨆ m, V₁^m = ⊤` and `g_i ∈ V₁`, then every element of
`homogenizeIdeal (Ideal.ofList gs)` is annihilated into `Ideal.ofList (g_i T_R)` by a power of
`T_R`. -/
theorem exists_X_pow_mul_mem_ofList_of_mem_homogenizeIdeal
    {L₀ : ℕ} (hL₀ : 1 ≤ L₀) {Ω : Set (Fin n → ℤ)} (h0 : 0 ∈ Ω)
    (hex : (⨆ m : ℕ, yuDegOneSubmodule k Λ₀ L₀ Ω ^ m) = ⊤)
    {gs : List (YuCoordRing k Λ₀)} (hgs : ∀ g ∈ gs, g ∈ yuDegOneSubmodule k Λ₀ L₀ Ω)
    {f : YuGradedRing k Λ₀ L₀ Ω}
    (hf : f ∈ homogenizeIdeal (L₀ := L₀) (Ω := Ω) (Ideal.ofList gs)) :
    ∃ N : ℕ,
      (TauCeti.coeffSubalgebra.X (fun m ↦ yuDegOneSubmodule k Λ₀ L₀ Ω ^ m)
          (by rw [pow_one]; exact one_mem_yuDegOneSubmodule hL₀ h0)) ^ N * f ∈
        Ideal.ofList (gs.attach.map fun g ↦
          TauCeti.coeffSubalgebra.monomial (fun m ↦ yuDegOneSubmodule k Λ₀ L₀ Ω ^ m) 1 g.val
            (by rw [pow_one]; exact hgs g.val g.property)) := by
  let R := YuGradedRing k Λ₀ L₀ Ω
  let T : R := TauCeti.coeffSubalgebra.X (fun m ↦ yuDegOneSubmodule k Λ₀ L₀ Ω ^ m)
    (by rw [pow_one]; exact one_mem_yuDegOneSubmodule hL₀ h0)
  let I : Ideal R := Ideal.ofList (gs.attach.map fun g ↦
    TauCeti.coeffSubalgebra.monomial (fun m ↦ yuDegOneSubmodule k Λ₀ L₀ Ω ^ m) 1 g.val
      (by rw [pow_one]; exact hgs g.val g.property))
  have hmono := yuDegOneSubmodule_monotone (k := k) (Λ₀ := Λ₀) hL₀ h0
  have hcomp : ∀ (m : ℕ) (b : YuCoordRing k Λ₀) (hbV : b ∈ yuDegOneSubmodule k Λ₀ L₀ Ω ^ m),
      b ∈ Ideal.ofList gs →
      ∃ N : ℕ, T ^ N * TauCeti.coeffSubalgebra.monomial
        (fun j ↦ yuDegOneSubmodule k Λ₀ L₀ Ω ^ j) m b hbV ∈ I := by
    intro m b hbV hbJ
    rw [Ideal.ofList, Submodule.mem_span_set'] at hbJ
    rcases hbJ with ⟨s, c, x, hsum⟩
    have hcoeff_m : ∀ i : Fin s, ∃ d : ℕ, c i ∈ yuDegOneSubmodule k Λ₀ L₀ Ω ^ d := by
      intro i
      have hmem : c i ∈ ⨆ d : ℕ, yuDegOneSubmodule k Λ₀ L₀ Ω ^ d := by rw [hex]; trivial
      exact (Submodule.mem_iSup_of_directed _ (hmono.directed_le)).mp hmem
    choose d hd using hcoeff_m
    set D : ℕ := Finset.univ.sup d
    set N : ℕ := D + 1
    refine ⟨N, ?_⟩
    have hN_ge : ∀ i : Fin s, c i ∈ yuDegOneSubmodule k Λ₀ L₀ Ω ^ D := fun i ↦
      hmono (Finset.le_sup (f := d) (Finset.mem_univ i)) (hd i)
    have hsum_eq : T ^ N * TauCeti.coeffSubalgebra.monomial
        (fun j ↦ yuDegOneSubmodule k Λ₀ L₀ Ω ^ j) m b hbV =
        ∑ i : Fin s,
          TauCeti.coeffSubalgebra.monomial (fun j ↦ yuDegOneSubmodule k Λ₀ L₀ Ω ^ j) (D + m) (c i)
            (hmono (Nat.le_add_right D m) (hN_ge i)) *
          TauCeti.coeffSubalgebra.monomial (fun j ↦ yuDegOneSubmodule k Λ₀ L₀ Ω ^ j) 1 (x i).val
            (by rw [pow_one]; exact hgs (x i).val (x i).property) := by
      apply Subtype.ext
      rw [Subalgebra.coe_mul, Subalgebra.coe_pow, TauCeti.coeffSubalgebra.coe_X,
        TauCeti.coeffSubalgebra.coe_monomial, AddSubmonoidClass.coe_finsetSum]
      simp_rw [Subalgebra.coe_mul, TauCeti.coeffSubalgebra.coe_monomial,
        Polynomial.monomial_mul_monomial]
      rw [← hsum, Polynomial.X_pow_mul_monomial]
      simp only [smul_eq_mul, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hexp : m + N = D + m + 1 := by omega
      rw [hexp]
    rw [hsum_eq]
    refine I.sum_mem fun i _ ↦ I.mul_mem_left _ ?_
    refine Ideal.subset_span ?_
    change _ ∈ List.map _ _
    exact List.mem_map.mpr ⟨⟨(x i).val, (x i).property⟩, List.mem_attach _ _, rfl⟩
  have hf_mem : ∀ m, (f : Polynomial (YuCoordRing k Λ₀)).coeff m ∈
      yuDegOneSubmodule k Λ₀ L₀ Ω ^ m := TauCeti.mem_coeffSubalgebra_iff.mp f.property
  have hterm : ∀ m ∈ (f : Polynomial (YuCoordRing k Λ₀)).support,
      ∃ N : ℕ, T ^ N * TauCeti.coeffSubalgebra.monomial
        (fun j ↦ yuDegOneSubmodule k Λ₀ L₀ Ω ^ j) m
        ((f : Polynomial (YuCoordRing k Λ₀)).coeff m) (hf_mem m) ∈ I := fun m _ ↦
    hcomp m _ (hf_mem m) (hf m)
  choose N hN using fun m : (f : Polynomial (YuCoordRing k Λ₀)).support ↦ hterm m.val m.property
  set M : ℕ := Finset.univ.sup N
  refine ⟨M, ?_⟩
  have hf_sum : f = ∑ m ∈ (f : Polynomial (YuCoordRing k Λ₀)).support,
      TauCeti.coeffSubalgebra.monomial (fun j ↦ yuDegOneSubmodule k Λ₀ L₀ Ω ^ j) m
        ((f : Polynomial (YuCoordRing k Λ₀)).coeff m) (hf_mem m) := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    simp_rw [TauCeti.coeffSubalgebra.coe_monomial]
    exact (f : Polynomial (YuCoordRing k Λ₀)).as_sum_support
  have hmul_eq : T ^ M * f = ∑ m ∈ (f : Polynomial (YuCoordRing k Λ₀)).support,
      T ^ M * TauCeti.coeffSubalgebra.monomial (fun j ↦ yuDegOneSubmodule k Λ₀ L₀ Ω ^ j) m
        ((f : Polynomial (YuCoordRing k Λ₀)).coeff m) (hf_mem m) := by
    conv_lhs => rw [hf_sum]
    rw [Finset.mul_sum]
  rw [hmul_eq]
  refine I.sum_mem fun m hm ↦ ?_
  have hle : N ⟨m, hm⟩ ≤ M := Finset.le_sup (f := N)
    (Finset.mem_univ (⟨m, hm⟩ : (f : Polynomial (YuCoordRing k Λ₀)).support))
  have hpow : T ^ M = T ^ (M - N ⟨m, hm⟩) * T ^ (N ⟨m, hm⟩) := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [hpow, mul_assoc]
  exact I.mul_mem_left _ (hN ⟨m, hm⟩)

/-- Away from `T_R` (i.e. at any prime `p` with `T_R ∉ p`), the localizations of `R ⧸ H` and
`R ⧸ I` are isomorphic `R_p`-modules when `I ≤ H` and every `x ∈ H` has `T_R^N x ∈ I`. -/
noncomputable def localizedModuleQuotEquivOfSat {R : Type*} [CommRing R]
    (p I H : Ideal R) [p.IsPrime] {T : R} (hTp : T ∉ p) (hIH : I ≤ H)
    (hsat : ∀ x ∈ H, ∃ N : ℕ, T ^ N * x ∈ I) :
    LocalizedModule p.primeCompl (R ⧸ I) ≃ₗ[Localization.AtPrime p]
      LocalizedModule p.primeCompl (R ⧸ H) := by
  let S := Localization.AtPrime p
  let φ : (R ⧸ I) →ₗ[R] (R ⧸ H) := Submodule.factor hIH
  let ψ : LocalizedModule p.primeCompl (R ⧸ I) →ₗ[S] LocalizedModule p.primeCompl (R ⧸ H) :=
    LocalizedModule.map p.primeCompl φ
  have hψ_mk : ∀ (q : R ⧸ I) (s : p.primeCompl),
      ψ (LocalizedModule.mk q s) = LocalizedModule.mk (φ q) s :=
    IsLocalizedModule.map_LocalizedModules p.primeCompl φ
  have hsurj : Function.Surjective ψ := by
    intro y
    induction y using LocalizedModule.induction_on with | h q s =>
    induction q using Quotient.inductionOn with | h r =>
    refine ⟨LocalizedModule.mk (Ideal.Quotient.mk I r) s, ?_⟩
    rw [hψ_mk]
    exact congrArg (fun z ↦ LocalizedModule.mk z s) (Submodule.factor_mk hIH r)
  have hinj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    induction x using LocalizedModule.induction_on with | h q s =>
    induction q using Quotient.inductionOn with | h r =>
    rw [hψ_mk, ← LocalizedModule.zero_mk s, LocalizedModule.mk_eq] at hx
    rcases hx with ⟨u, hu⟩
    simp only [smul_zero] at hu
    have hrH : u.val * (s.val * r) ∈ H := by
      have hfac : φ (Ideal.Quotient.mk I r) = Ideal.Quotient.mk H r := Submodule.factor_mk hIH r
      have h0 : Ideal.Quotient.mk H (u.val * (s.val * r)) = 0 := by
        change u.val • s.val • φ (Ideal.Quotient.mk I r) = 0 at hu
        rw [hfac] at hu
        exact hu
      exact Ideal.Quotient.eq_zero_iff_mem.mp h0
    obtain ⟨N, hN⟩ := hsat _ hrH
    have hTN : T ^ N ∈ p.primeCompl := p.primeCompl.pow_mem hTp N
    rw [← LocalizedModule.zero_mk s, LocalizedModule.mk_eq]
    refine ⟨⟨T ^ N, hTN⟩ * u, ?_⟩
    simp only [smul_zero]
    change Ideal.Quotient.mk I ((T ^ N * u.val) * (s.val * r)) = 0
    rw [mul_assoc]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hN
  exact LinearEquiv.ofBijective ψ ⟨hinj, hsurj⟩

end GradedBlowup

end NumberField.YuPadic
