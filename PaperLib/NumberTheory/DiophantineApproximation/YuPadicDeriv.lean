/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.DiophantineApproximation.YuPadicRing
public import Mathlib.Algebra.Polynomial.Derivation
public import Mathlib.RingTheory.Derivation.Basic

import TauCeti.RingTheory.Derivation.Algebraic
import TauCeti.RingTheory.Derivation.IntermediateField
import TauCeti.RingTheory.Derivation.Localization

/-!
# Invariant Derivations, Graded Translations, and Jacobian Rank for Yu's Multiplicity Estimate

This module builds the commuting invariant derivations and graded translations on `YuCoordRing`
and `YuGradedRing`, together with the characteristic-zero Jacobian rank theorem:

1. **Invariant derivations** `coordDerivX = ∂_X` and `coordDerivWeight w : X^ℓ e^x ↦ w(x) X^ℓ e^x`,
   commuting pairwise, preserving `V₁^m`, and lifting degree-preservingly via `liftGradedDeriv`
   to `YuGradedRing` while killing `T_R`.
2. **Character translations** `coordTranslate χ s : X ↦ X + s, e^x ↦ χ(x)^s e^x`, commuting with
   all invariant derivations and lifting via `gradedTranslate` to graded automorphisms of
   `YuGradedRing`.
3. **Jacobian rank theorem** `jacobian_rank_ge_of_derivs`: over a characteristic-zero field `k`,
   any `m` derivations `D_i` of `YuCoordRing k Λ₀` that are linearly independent modulo `P` produce
   a Jacobian span of dimension `≥ m - (trdeg_k κ(P) - δ)` where `δ = 1` whenever the `D_i`
   simultaneously kill an element whose image in `κ(P)` is transcendental over `k`.
-/

@[expose] public section

open scoped Pointwise Cardinal
open Polynomial DirectSum

namespace NumberField.YuPadic

/-! ### Section 1: Commuting Derivations and Graded Translations -/

section DerivationsAndTranslations

variable {k : Type*} [Field k] {n : ℕ} {Λ₀ : Submodule ℤ (Fin n → ℤ)}

/-- The `X`-derivative `∂_X` on `YuCoordRing k Λ₀`. -/
noncomputable def coordDerivX : Derivation k (YuCoordRing k Λ₀) (YuCoordRing k Λ₀) where
  toFun := Polynomial.derivative
  map_add' := map_add _
  map_smul' c f := by
    change Polynomial.derivative (c • f) = c • Polynomial.derivative f
    simp
  map_one_eq_zero' := Polynomial.derivative_one
  leibniz' f g := by
    change Polynomial.derivative (f * g) =
      f * Polynomial.derivative g + g * Polynomial.derivative f
    rw [Polynomial.derivative_mul]
    ring

private theorem coordMon_eq (ℓ : ℕ) (x : Λ₀) :
    (coordMon ℓ x : YuCoordRing k Λ₀) = Polynomial.monomial ℓ (AddMonoidAlgebra.single x (1 : k)) :=
  rfl

private theorem coordX_eq : (coordX : YuCoordRing k Λ₀) = Polynomial.X := rfl

private theorem coordExp_eq (x : Λ₀) :
    (coordExp x : YuCoordRing k Λ₀) = Polynomial.C (AddMonoidAlgebra.single x (1 : k)) := rfl

@[simp]
theorem coordDerivX_coordMon (ℓ : ℕ) (x : Λ₀) :
    (coordDerivX : Derivation k (YuCoordRing k Λ₀) (YuCoordRing k Λ₀)) (coordMon ℓ x) =
      (ℓ : k) • coordMon (ℓ - 1) x := by
  cases ℓ with
  | zero =>
    simp [coordDerivX, coordMon_eq, Polynomial.monomial_zero_left]
  | succ ℓ =>
    change Polynomial.derivative (Polynomial.monomial (ℓ + 1) (AddMonoidAlgebra.single x (1 : k))) =
      ((ℓ + 1 : ℕ) : k) • Polynomial.monomial ℓ (AddMonoidAlgebra.single x (1 : k))
    rw [Polynomial.derivative_monomial, Polynomial.smul_monomial]
    congr 1
    rw [mul_comm, ← map_natCast (algebraMap k (AddMonoidAlgebra k Λ₀)), ← Algebra.smul_def]

@[simp]
theorem coordDerivX_coordX :
    (coordDerivX : Derivation k (YuCoordRing k Λ₀) (YuCoordRing k Λ₀)) coordX = 1 := by
  simp [coordDerivX, coordX_eq]

@[simp]
theorem coordDerivX_coordExp (x : Λ₀) :
    (coordDerivX : Derivation k (YuCoordRing k Λ₀) (YuCoordRing k Λ₀)) (coordExp x) = 0 := by
  simp [coordDerivX, coordExp_eq]

/-- Diagonal exponential derivation `D_w(X^ℓ e^x) = w(x) · X^ℓ e^x` associated to a linear form
`w : Λ₀ →+ k`. -/
noncomputable def coordDerivWeight (w : Λ₀ →+ k) :
    Derivation k (YuCoordRing k Λ₀) (YuCoordRing k Λ₀) := by
  let D₀ : AddMonoidAlgebra k Λ₀ →ₗ[k] AddMonoidAlgebra k Λ₀ :=
    { toFun := fun p ↦ p.coeff.sum fun x a ↦ AddMonoidAlgebra.single x (w x * a)
      map_add' := fun p q ↦ by
        rw [AddMonoidAlgebra.coeff_add,
          Finsupp.sum_add_index' (fun _ ↦ by simp) (fun x a b ↦ by
            ext y
            simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single,
              _root_.add_apply, Finsupp.single_apply]
            split_ifs
            · exact mul_add (w x) a b
            · exact (add_zero (0 : k)).symm)]
      map_smul' := fun c p ↦ by
        change (c • p).coeff.sum (fun x a ↦ AddMonoidAlgebra.single x (w x * a)) =
          c • p.coeff.sum (fun x a ↦ AddMonoidAlgebra.single x (w x * a))
        rw [AddMonoidAlgebra.coeff_smul, Finsupp.sum_smul_index' (fun _ ↦ by simp),
          Finsupp.smul_sum]
        refine Finsupp.sum_congr fun x _ ↦ ?_
        rw [smul_eq_mul, AddMonoidAlgebra.smul_single, smul_eq_mul]
        congr 1; ring }
  have hD₀_single : ∀ (x : Λ₀) (a : k),
      D₀ (AddMonoidAlgebra.single x a) = AddMonoidAlgebra.single x (w x * a) := by
    intro x a
    change (AddMonoidAlgebra.single x a).coeff.sum
      (fun y b ↦ AddMonoidAlgebra.single y (w y * b)) = _
    rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
  have hD₀_mul : ∀ p q : AddMonoidAlgebra k Λ₀, D₀ (p * q) = p * D₀ q + q * D₀ p := by
    intro p q
    induction p using AddMonoidAlgebra.induction_on with
    | of x =>
      induction q using AddMonoidAlgebra.induction_on with
      | of y =>
        simp only [AddMonoidAlgebra.of_apply, AddMonoidAlgebra.single_mul_single, hD₀_single,
          map_add, mul_one, one_mul]
        ext z
        simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single,
          _root_.add_apply, Finsupp.single_apply, add_comm]
        split_ifs
        · ring
        · exact (add_zero (0 : k)).symm
      | add q₁ q₂ h1 h2 =>
        rw [mul_add, map_add, map_add, h1, h2, mul_add, add_mul]; abel
      | smul c q₁ h1 =>
        rw [mul_smul_comm, map_smul, map_smul, h1, mul_smul_comm, smul_mul_assoc, smul_add]
    | add p₁ p₂ h1 h2 =>
      rw [add_mul, map_add, map_add, h1, h2, add_mul, mul_add]; abel
    | smul c p₁ h1 =>
      rw [smul_mul_assoc, map_smul, map_smul, h1, smul_mul_assoc, mul_smul_comm, smul_add]
  have hsum_coeff : ∀ (f : YuCoordRing k Λ₀) (m : ℕ),
      (f.sum fun ℓ p ↦ Polynomial.monomial ℓ (D₀ p)).coeff m = D₀ (f.coeff m) := by
    intro f m
    simp only [Polynomial.sum_def, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply]
    rw [Finset.sum_ite_eq f.support m]
    by_cases hm : m ∈ f.support
    · simp [hm]
    · simp [hm, Polynomial.notMem_support_iff.mp hm]
  let D : YuCoordRing k Λ₀ →ₗ[k] YuCoordRing k Λ₀ :=
    { toFun := fun f ↦ f.sum fun ℓ p ↦ Polynomial.monomial ℓ (D₀ p)
      map_add' := fun f g ↦ by
        refine AddMonoidAlgebra.ext (Finsupp.ext fun m ↦ ?_)
        change ((f + g).sum fun ℓ p ↦ Polynomial.monomial ℓ (D₀ p)).coeff m =
          ((f.sum fun ℓ p ↦ Polynomial.monomial ℓ (D₀ p)) +
            (g.sum fun ℓ p ↦ Polynomial.monomial ℓ (D₀ p))).coeff m
        simp [hsum_coeff]
      map_smul' := fun c f ↦ by
        refine AddMonoidAlgebra.ext (Finsupp.ext fun m ↦ ?_)
        change ((c • f).sum fun ℓ p ↦ Polynomial.monomial ℓ (D₀ p)).coeff m =
          (c • (f.sum fun ℓ p ↦ Polynomial.monomial ℓ (D₀ p))).coeff m
        simp [hsum_coeff] }
  have hD_mon : ∀ ℓ p, D (Polynomial.monomial ℓ p) = Polynomial.monomial ℓ (D₀ p) := by
    intro ℓ p
    refine AddMonoidAlgebra.ext (Finsupp.ext fun m ↦ ?_)
    change ((Polynomial.monomial ℓ p).sum fun j q ↦ Polynomial.monomial j (D₀ q)).coeff m =
      (Polynomial.monomial ℓ (D₀ p)).coeff m
    rw [hsum_coeff, Polynomial.coeff_monomial_apply, Polynomial.coeff_monomial_apply]
    split_ifs <;> simp
  exact
    { D with
      map_one_eq_zero' := by
        change D (Polynomial.C 1) = 0
        rw [← Polynomial.monomial_zero_left, hD_mon, AddMonoidAlgebra.one_def, hD₀_single,
          map_zero, zero_mul, AddMonoidAlgebra.single_zero, map_zero]
      leibniz' := fun f g ↦ by
        have hleib : ∀ f g : Polynomial (AddMonoidAlgebra k Λ₀),
            D (f * g) = f • D g + g • D f := by
          intro f g
          induction f using Polynomial.induction_on' with
          | add f₁ f₂ h1 h2 =>
            simp only [add_mul, map_add, smul_eq_mul, h1, h2]; ring
          | monomial ℓ₁ p₁ =>
            induction g using Polynomial.induction_on' with
            | add g₁ g₂ h1 h2 =>
              simp only [mul_add, map_add, smul_eq_mul, h1, h2]; ring
            | monomial ℓ₂ p₂ =>
              simp only [Polynomial.monomial_mul_monomial, hD_mon, hD₀_mul, map_add, smul_eq_mul]
              rw [add_comm ℓ₂ ℓ₁]
        exact hleib f g }

@[simp]
theorem coordDerivWeight_coordMon (w : Λ₀ →+ k) (ℓ : ℕ) (x : Λ₀) :
    coordDerivWeight w (coordMon ℓ x) = w x • coordMon ℓ x := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun m ↦ ?_)
  change ((Polynomial.monomial ℓ (AddMonoidAlgebra.single x (1 : k))).sum fun j p ↦
    Polynomial.monomial j (p.coeff.sum fun y a ↦ AddMonoidAlgebra.single y (w y * a))).coeff m =
    (w x • coordMon ℓ x).coeff m
  simp only [Polynomial.sum_def, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply,
    AddMonoidAlgebra.coeff_smul_apply, coordMon_eq]
  rw [Finset.sum_ite_eq]
  by_cases hm : m = ℓ
  · subst hm
    have hmem : m ∈ (Polynomial.monomial m (AddMonoidAlgebra.single x (1 : k))).support := by
      rw [Polynomial.mem_support_iff, Polynomial.coeff_monomial_same]
      exact AddMonoidAlgebra.single_ne_zero.mpr one_ne_zero
    simp only [hmem, ↓reduceIte, AddMonoidAlgebra.coeff_single]
    rw [Finsupp.sum_single_index (by simp), mul_one, AddMonoidAlgebra.smul_single, smul_eq_mul,
      mul_one]
  · simp [hm]

@[simp]
theorem coordDerivWeight_coordX (w : Λ₀ →+ k) :
    coordDerivWeight w (coordX : YuCoordRing k Λ₀) = 0 := by
  have hX : (coordX : YuCoordRing k Λ₀) = coordMon 1 0 := by
    simp [coordX_eq, coordMon_eq, ← AddMonoidAlgebra.one_def, Polynomial.monomial_one_one_eq_X]
  rw [hX, coordDerivWeight_coordMon, map_zero, zero_smul]

@[simp]
theorem coordDerivWeight_coordExp (w : Λ₀ →+ k) (x : Λ₀) :
    coordDerivWeight w (coordExp x) = w x • coordExp x := by
  have hx : (coordExp x : YuCoordRing k Λ₀) = coordMon 0 x := by
    simp [coordExp_eq, coordMon_eq, Polynomial.monomial_zero_left]
  rw [hx, coordDerivWeight_coordMon]

theorem coordDerivX_comm_coordDerivWeight (w : Λ₀ →+ k) (f : YuCoordRing k Λ₀) :
    coordDerivX (coordDerivWeight w f) = coordDerivWeight w (coordDerivX f) := by
  rw [eq_sum_coordMon f]
  simp only [map_sum, Derivation.map_smul, coordDerivX_coordMon, coordDerivWeight_coordMon]
  refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  rw [smul_comm (ℓ : k) (w x)]

theorem coordDerivWeight_comm (w₁ w₂ : Λ₀ →+ k) (f : YuCoordRing k Λ₀) :
    coordDerivWeight w₁ (coordDerivWeight w₂ f) =
      coordDerivWeight w₂ (coordDerivWeight w₁ f) := by
  rw [eq_sum_coordMon f]
  simp only [map_sum, Derivation.map_smul, coordDerivWeight_coordMon]
  refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  rw [smul_comm (w₁ x) (w₂ x)]

theorem coordDerivX_mapsTo_degOne (L₀ : ℕ) (Ω : Set (Fin n → ℤ)) :
    ∀ f ∈ yuDegOneSubmodule k Λ₀ L₀ Ω, coordDerivX f ∈ yuDegOneSubmodule k Λ₀ L₀ Ω := by
  intro f hf
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact add_mem hx hy)
    (fun c _ _ hx ↦ by rw [Derivation.map_smul]; exact Submodule.smul_mem _ c hx) hf
  rintro _ ⟨ℓ, hℓ, x, hxΩ, rfl⟩
  rw [coordDerivX_coordMon]
  cases ℓ with
  | zero => simp
  | succ ℓ =>
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨ℓ, by omega, x, hxΩ, rfl⟩)

theorem coordDerivWeight_mapsTo_degOne (w : Λ₀ →+ k) (L₀ : ℕ) (Ω : Set (Fin n → ℤ)) :
    ∀ f ∈ yuDegOneSubmodule k Λ₀ L₀ Ω, coordDerivWeight w f ∈ yuDegOneSubmodule k Λ₀ L₀ Ω := by
  intro f hf
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact add_mem hx hy)
    (fun c _ _ hx ↦ by rw [Derivation.map_smul]; exact Submodule.smul_mem _ c hx) hf
  rintro _ ⟨ℓ, hℓ, x, hxΩ, rfl⟩
  rw [coordDerivWeight_coordMon]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨ℓ, hℓ, x, hxΩ, rfl⟩)

/-- A `k`-derivation `D` of `B` preserving `V₁` automatically preserves `V₁^m` for all `m`. -/
theorem deriv_mapsTo_pow {B : Type*} [CommRing B] [Algebra k B]
    (V : Submodule k B) (D : Derivation k B B) (hD : ∀ b ∈ V, D b ∈ V) :
    ∀ m : ℕ, ∀ b ∈ V ^ m, D b ∈ V ^ m := by
  intro m
  induction m with
  | zero =>
    intro b hb
    rw [pow_zero, Submodule.mem_one] at hb
    rcases hb with ⟨c, rfl⟩
    rw [Derivation.map_algebraMap]
    exact zero_mem _
  | succ m ih =>
    intro b hb
    rw [pow_succ] at hb ⊢
    refine Submodule.mul_induction_on hb (fun x hx y hy ↦ ?_) (fun x y hx hy ↦ by
      rw [map_add]; exact add_mem hx hy)
    rw [D.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (Submodule.mul_mem_mul hx (hD y hy))
      (mul_comm y (D x) ▸ Submodule.mul_mem_mul (ih x hx) hy)

/-- Coefficientwise lift of a `V₁`-preserving derivation `D` of `B` to a degree-preserving
derivation of `YuGradedRing k Λ₀ L₀ Ω` killing `T_R`. -/
noncomputable def liftGradedDeriv {L₀ : ℕ} {Ω : Set (Fin n → ℤ)}
    (D : Derivation k (YuCoordRing k Λ₀) (YuCoordRing k Λ₀))
    (hD : ∀ b ∈ yuDegOneSubmodule k Λ₀ L₀ Ω, D b ∈ yuDegOneSubmodule k Λ₀ L₀ Ω) :
    Derivation k (YuGradedRing k Λ₀ L₀ Ω) (YuGradedRing k Λ₀ L₀ Ω) := by
  have hcoeff : ∀ (p : Polynomial (YuCoordRing k Λ₀)) (m : ℕ),
      (p.sum fun j b ↦ Polynomial.monomial j (D b)).coeff m = D (p.coeff m) := by
    intro p m
    simp only [Polynomial.sum_def, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply]
    rw [Finset.sum_ite_eq p.support m]
    by_cases hm : m ∈ p.support
    · rw [ite_eq_left hm]
    · rw [ite_eq_right hm, Polynomial.notMem_support_iff.mp hm, map_zero]
  exact
    { toFun := fun f ↦
        ⟨f.val.sum fun j b ↦ Polynomial.monomial j (D b),
          TauCeti.mem_coeffSubalgebra_iff.mpr fun m ↦ by
            rw [hcoeff]
            exact deriv_mapsTo_pow (yuDegOneSubmodule k Λ₀ L₀ Ω) D hD m _
              (TauCeti.mem_coeffSubalgebra_iff.mp f.property m)⟩
      map_add' := fun f g ↦ by
        refine Subtype.ext (AddMonoidAlgebra.ext (Finsupp.ext fun m ↦ ?_))
        change ((f.val + g.val).sum fun j b ↦ Polynomial.monomial j (D b)).coeff m =
          ((f.val.sum fun j b ↦ Polynomial.monomial j (D b)) +
            (g.val.sum fun j b ↦ Polynomial.monomial j (D b))).coeff m
        simp [hcoeff]
      map_smul' := fun c f ↦ by
        refine Subtype.ext (AddMonoidAlgebra.ext (Finsupp.ext fun m ↦ ?_))
        change ((c • f.val).sum fun j b ↦ Polynomial.monomial j (D b)).coeff m =
          (c • (f.val.sum fun j b ↦ Polynomial.monomial j (D b))).coeff m
        simp [hcoeff, Derivation.map_smul]
      map_one_eq_zero' := by
        refine Subtype.ext (AddMonoidAlgebra.ext (Finsupp.ext fun m ↦ ?_))
        change ((1 : Polynomial (YuCoordRing k Λ₀)).sum fun j b ↦
          Polynomial.monomial j (D b)).coeff m = (0 : Polynomial (YuCoordRing k Λ₀)).coeff m
        rw [hcoeff, Polynomial.coeff_one, Polynomial.coeff_zero]
        split_ifs <;> simp [D.map_one_eq_zero]
      leibniz' := fun f g ↦ by
        refine Subtype.ext (AddMonoidAlgebra.ext (Finsupp.ext fun m ↦ ?_))
        change ((f.val * g.val).sum fun j b ↦ Polynomial.monomial j (D b)).coeff m =
          (f.val * (g.val.sum fun j b ↦ Polynomial.monomial j (D b)) +
            g.val * (f.val.sum fun j b ↦ Polynomial.monomial j (D b))).coeff m
        simp only [hcoeff, Polynomial.coeff_add, Polynomial.coeff_mul, map_sum,
          Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib]
        congr 1
        rw [← Finset.Nat.sum_antidiagonal_swap]
        rfl }

@[simp]
theorem coe_liftGradedDeriv_coeff {L₀ : ℕ} {Ω : Set (Fin n → ℤ)}
    (D : Derivation k (YuCoordRing k Λ₀) (YuCoordRing k Λ₀))
    (hD : ∀ b ∈ yuDegOneSubmodule k Λ₀ L₀ Ω, D b ∈ yuDegOneSubmodule k Λ₀ L₀ Ω)
    (f : YuGradedRing k Λ₀ L₀ Ω) (m : ℕ) :
    ((liftGradedDeriv D hD f : YuGradedRing k Λ₀ L₀ Ω) :
        Polynomial (YuCoordRing k Λ₀)).coeff m =
      D ((f : Polynomial (YuCoordRing k Λ₀)).coeff m) := by
  change ((f : Polynomial (YuCoordRing k Λ₀)).sum fun j b ↦
    Polynomial.monomial j (D b)).coeff m = _
  simp only [Polynomial.sum_def, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply]
  rw [Finset.sum_ite_eq (f : Polynomial (YuCoordRing k Λ₀)).support m]
  by_cases hm : m ∈ (f : Polynomial (YuCoordRing k Λ₀)).support
  · simp [hm]
  · simp [hm, Polynomial.notMem_support_iff.mp hm]

@[simp]
theorem liftGradedDeriv_X {L₀ : ℕ} (hL₀ : 1 ≤ L₀) {Ω : Set (Fin n → ℤ)} (h0 : 0 ∈ Ω)
    (D : Derivation k (YuCoordRing k Λ₀) (YuCoordRing k Λ₀))
    (hD : ∀ b ∈ yuDegOneSubmodule k Λ₀ L₀ Ω, D b ∈ yuDegOneSubmodule k Λ₀ L₀ Ω) :
    liftGradedDeriv D hD (TauCeti.coeffSubalgebra.X
        (fun m ↦ yuDegOneSubmodule k Λ₀ L₀ Ω ^ m)
        (by rw [pow_one]; exact one_mem_yuDegOneSubmodule hL₀ h0)) = 0 := by
  refine Subtype.ext (AddMonoidAlgebra.ext (Finsupp.ext fun m ↦ ?_))
  rw [coe_liftGradedDeriv_coeff, TauCeti.coeffSubalgebra.coe_X, Polynomial.coeff_X]
  split_ifs <;> simp [D.map_one_eq_zero]

theorem liftGradedDeriv_monomial {L₀ : ℕ} {Ω : Set (Fin n → ℤ)}
    (D : Derivation k (YuCoordRing k Λ₀) (YuCoordRing k Λ₀))
    (hD : ∀ b ∈ yuDegOneSubmodule k Λ₀ L₀ Ω, D b ∈ yuDegOneSubmodule k Λ₀ L₀ Ω)
    (m : ℕ) (b : YuCoordRing k Λ₀) (hb : b ∈ yuDegOneSubmodule k Λ₀ L₀ Ω ^ m) :
    liftGradedDeriv D hD (TauCeti.coeffSubalgebra.monomial
        (fun j ↦ yuDegOneSubmodule k Λ₀ L₀ Ω ^ j) m b hb) =
      TauCeti.coeffSubalgebra.monomial (fun j ↦ yuDegOneSubmodule k Λ₀ L₀ Ω ^ j) m (D b)
        (deriv_mapsTo_pow (yuDegOneSubmodule k Λ₀ L₀ Ω) D hD m b hb) := by
  refine Subtype.ext (AddMonoidAlgebra.ext (Finsupp.ext fun j ↦ ?_))
  rw [coe_liftGradedDeriv_coeff, TauCeti.coeffSubalgebra.coe_monomial,
    TauCeti.coeffSubalgebra.coe_monomial, Polynomial.coeff_monomial_apply,
    Polynomial.coeff_monomial_apply]
  split_ifs <;> simp

theorem liftGradedDeriv_comm {L₀ : ℕ} {Ω : Set (Fin n → ℤ)}
    {D₁ D₂ : Derivation k (YuCoordRing k Λ₀) (YuCoordRing k Λ₀)}
    (hD₁ : ∀ b ∈ yuDegOneSubmodule k Λ₀ L₀ Ω, D₁ b ∈ yuDegOneSubmodule k Λ₀ L₀ Ω)
    (hD₂ : ∀ b ∈ yuDegOneSubmodule k Λ₀ L₀ Ω, D₂ b ∈ yuDegOneSubmodule k Λ₀ L₀ Ω)
    (hcomm : ∀ b, D₁ (D₂ b) = D₂ (D₁ b)) (f : YuGradedRing k Λ₀ L₀ Ω) :
    liftGradedDeriv D₁ hD₁ (liftGradedDeriv D₂ hD₂ f) =
      liftGradedDeriv D₂ hD₂ (liftGradedDeriv D₁ hD₁ f) := by
  refine Subtype.ext (AddMonoidAlgebra.ext (Finsupp.ext fun m ↦ ?_))
  simp [coe_liftGradedDeriv_coeff, hcomm]

/-- Character translation `τ_s : X ↦ X + s, e^x ↦ χ(x)^s e^x` on `YuCoordRing k Λ₀`. -/
noncomputable def coordTranslate (χ : Multiplicative Λ₀ →* kˣ) (s : ℤ) :
    YuCoordRing k Λ₀ ≃ₐ[k] YuCoordRing k Λ₀ := by
  let mkHom : ℤ → (YuCoordRing k Λ₀ →ₐ[k] YuCoordRing k Λ₀) := fun t ↦
    let φ_add : Multiplicative Λ₀ →* YuCoordRing k Λ₀ :=
      { toFun := fun x ↦ ((χ x ^ t : kˣ) : k) • coordExp (Multiplicative.toAdd x)
        map_one' := by simp [coordExp_zero]
        map_mul' := fun x y ↦ by
          simp only [map_mul, mul_zpow, Units.val_mul, toAdd_mul, coordExp_add,
            Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, mul_comm] }
    Polynomial.aevalTower (AddMonoidAlgebra.lift k (YuCoordRing k Λ₀) Λ₀ φ_add)
      (coordX + algebraMap k (YuCoordRing k Λ₀) (t : k))
  have hmk_X : ∀ t, mkHom t coordX = coordX + algebraMap k _ (t : k) := fun t ↦ by
    simp [mkHom, coordX_eq, Polynomial.aevalTower_X]
  have hmk_exp : ∀ t (x : Λ₀), mkHom t (coordExp x) =
      ((χ (Multiplicative.ofAdd x) ^ t : kˣ) : k) • coordExp x := fun t x ↦ by
    simp [mkHom, coordExp_eq, AddMonoidAlgebra.lift_single]
  have hcomp : ∀ t₁ t₂, (mkHom t₁).comp (mkHom t₂) = mkHom (t₁ + t₂) := by
    intro t₁ t₂
    apply Polynomial.algHom_ext'
    · apply AddMonoidAlgebra.algHom_ext
      · intro x
        change mkHom t₁ (mkHom t₂ (coordExp x)) = mkHom (t₁ + t₂) (coordExp x)
        rw [hmk_exp, map_smul, hmk_exp, hmk_exp, smul_smul, ← Units.val_mul, ← zpow_add, add_comm]
      · ext
    · change mkHom t₁ (mkHom t₂ coordX) = mkHom (t₁ + t₂) coordX
      rw [hmk_X, map_add, hmk_X, AlgHom.commutes, hmk_X, Int.cast_add, map_add]
      ring
  have hzero : mkHom 0 = AlgHom.id k (YuCoordRing k Λ₀) := by
    apply Polynomial.algHom_ext'
    · apply AddMonoidAlgebra.algHom_ext
      · intro x
        change mkHom 0 (coordExp x) = coordExp x
        rw [hmk_exp]; simp
      · ext
    · change mkHom 0 coordX = coordX
      rw [hmk_X]; simp
  exact AlgEquiv.ofAlgHom (mkHom s) (mkHom (-s))
    (by rw [hcomp, add_neg_cancel, hzero])
    (by rw [hcomp, neg_add_cancel, hzero])

@[simp]
theorem coordTranslate_coordX (χ : Multiplicative Λ₀ →* kˣ) (s : ℤ) :
    coordTranslate χ s coordX = coordX + algebraMap k (YuCoordRing k Λ₀) (s : k) := by
  simp [coordTranslate, coordX_eq, Polynomial.aevalTower_X]

@[simp]
theorem coordTranslate_coordExp (χ : Multiplicative Λ₀ →* kˣ) (s : ℤ) (x : Λ₀) :
    coordTranslate χ s (coordExp x) =
      ((χ (Multiplicative.ofAdd x) ^ s : kˣ) : k) • coordExp x := by
  simp [coordTranslate, coordExp_eq, AddMonoidAlgebra.lift_single]

theorem coordTranslate_coordMon (χ : Multiplicative Λ₀ →* kˣ) (s : ℤ) (ℓ : ℕ) (x : Λ₀) :
    coordTranslate χ s (coordMon ℓ x) =
      ∑ j ∈ Finset.range (ℓ + 1),
        (((ℓ.choose j : k) * (s : k) ^ (ℓ - j) * ((χ (Multiplicative.ofAdd x) ^ s : kˣ) : k))) •
          coordMon j x := by
  rw [← coordX_pow_mul_coordExp, map_mul, map_pow, coordTranslate_coordX, coordTranslate_coordExp,
    add_pow]
  rw [Algebra.mul_smul_comm, Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← coordX_pow_mul_coordExp, Algebra.smul_def, Algebra.smul_def, map_mul, map_mul,
    map_pow, map_natCast]
  ring

theorem coordTranslate_trans (χ : Multiplicative Λ₀ →* kˣ) (s₁ s₂ : ℤ) :
    (coordTranslate χ s₁).trans (coordTranslate χ s₂) = coordTranslate χ (s₁ + s₂) := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply Polynomial.algHom_ext'
  · apply AddMonoidAlgebra.algHom_ext
    · intro x
      change coordTranslate χ s₂ (coordTranslate χ s₁ (coordExp x)) =
        coordTranslate χ (s₁ + s₂) (coordExp x)
      simp only [coordTranslate_coordExp, map_smul, smul_smul, ← Units.val_mul, ← zpow_add]
    · ext
  · change coordTranslate χ s₂ (coordTranslate χ s₁ coordX) =
      coordTranslate χ (s₁ + s₂) coordX
    simp only [coordTranslate_coordX, map_add, AlgEquiv.commutes, Int.cast_add]
    ring

theorem coordTranslate_zero (χ : Multiplicative Λ₀ →* kˣ) :
    coordTranslate χ 0 = AlgEquiv.refl := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply Polynomial.algHom_ext'
  · apply AddMonoidAlgebra.algHom_ext
    · intro x; change coordTranslate χ 0 (coordExp x) = coordExp x; simp
    · ext
  · change coordTranslate χ 0 coordX = coordX; simp

theorem coordTranslate_symm (χ : Multiplicative Λ₀ →* kˣ) (s : ℤ) :
    (coordTranslate χ s).symm = coordTranslate χ (-s) := by
  apply AlgEquiv.ext; intro f
  have hinj := (coordTranslate χ s).injective
  apply hinj
  rw [AlgEquiv.apply_symm_apply]
  have h := congrArg (fun e : YuCoordRing k Λ₀ ≃ₐ[k] YuCoordRing k Λ₀ ↦ e f)
    (coordTranslate_trans χ (-s) s)
  simpa [neg_add_cancel, coordTranslate_zero] using h.symm

theorem coordTranslate_comm_coordDerivX (χ : Multiplicative Λ₀ →* kˣ) (s : ℤ)
    (f : YuCoordRing k Λ₀) :
    coordTranslate χ s (coordDerivX f) = coordDerivX (coordTranslate χ s f) := by
  rw [eq_sum_coordMon f]
  simp only [map_sum, Derivation.map_smul, map_smul]
  refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← coordX_pow_mul_coordExp]
  simp only [Derivation.leibniz, coordDerivX_coordExp, smul_zero,
    Derivation.leibniz_pow, coordDerivX_coordX, smul_eq_mul, mul_one, map_mul, map_pow,
    coordTranslate_coordX, coordTranslate_coordExp,
    Derivation.map_add, Derivation.map_algebraMap, add_zero, Derivation.map_smul]
  simp

theorem coordTranslate_comm_coordDerivWeight (χ : Multiplicative Λ₀ →* kˣ) (s : ℤ)
    (w : Λ₀ →+ k) (f : YuCoordRing k Λ₀) :
    coordTranslate χ s (coordDerivWeight w f) = coordDerivWeight w (coordTranslate χ s f) := by
  rw [eq_sum_coordMon f]
  simp only [map_sum, Derivation.map_smul, map_smul]
  refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  rw [coordDerivWeight_coordMon, map_smul, coordTranslate_coordMon, Finset.smul_sum]
  congr 1
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Derivation.map_smul, coordDerivWeight_coordMon, smul_comm]

theorem coordTranslate_mapsTo_degOne (χ : Multiplicative Λ₀ →* kˣ) (s : ℤ)
    (L₀ : ℕ) (Ω : Set (Fin n → ℤ)) :
    ∀ f ∈ yuDegOneSubmodule k Λ₀ L₀ Ω, coordTranslate χ s f ∈ yuDegOneSubmodule k Λ₀ L₀ Ω := by
  intro f hf
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact add_mem hx hy)
    (fun c _ _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hx) hf
  rintro _ ⟨ℓ, hℓ, x, hxΩ, rfl⟩
  rw [coordTranslate_coordMon]
  refine Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ ?_
  have hj_lt : j < L₀ := by have := Finset.mem_range.mp hj; omega
  exact Submodule.subset_span ⟨j, hj_lt, x, hxΩ, rfl⟩

/-- Graded `k`-algebra automorphism `τ̃_s` of `YuGradedRing k Λ₀ L₀ Ω` induced coefficientwise by
`coordTranslate χ s`. -/
noncomputable def gradedTranslate (χ : Multiplicative Λ₀ →* kˣ) (s : ℤ)
    (L₀ : ℕ) (Ω : Set (Fin n → ℤ)) :
    YuGradedRing k Λ₀ L₀ Ω ≃ₐ[k] YuGradedRing k Λ₀ L₀ Ω := by
  have hpow : ∀ (t : ℤ) (m : ℕ) (b : YuCoordRing k Λ₀),
      b ∈ yuDegOneSubmodule k Λ₀ L₀ Ω ^ m →
      coordTranslate χ t b ∈ yuDegOneSubmodule k Λ₀ L₀ Ω ^ m := by
    intro t m
    induction m with
    | zero =>
      intro b hb
      rw [pow_zero, Submodule.mem_one] at hb
      rcases hb with ⟨c, rfl⟩
      rw [AlgEquiv.commutes]
      exact Submodule.mem_one.mpr ⟨c, rfl⟩
    | succ m ih =>
      intro b hb
      rw [pow_succ] at hb ⊢
      refine Submodule.mul_induction_on hb (fun x hx y hy ↦ ?_)
        (fun x y hx hy ↦ by rw [map_add]; exact add_mem hx hy)
      rw [map_mul]
      exact Submodule.mul_mem_mul (ih x hx) (coordTranslate_mapsTo_degOne χ t L₀ Ω y hy)
  let mkHom : ℤ → (YuGradedRing k Λ₀ L₀ Ω →ₐ[k] YuGradedRing k Λ₀ L₀ Ω) := fun t ↦
    { toFun := fun f ↦
        ⟨(f : Polynomial (YuCoordRing k Λ₀)).map (coordTranslate χ t).toRingHom,
          TauCeti.mem_coeffSubalgebra_iff.mpr fun m ↦ by
            rw [Polynomial.coeff_map]
            exact hpow t m _ (TauCeti.mem_coeffSubalgebra_iff.mp f.property m)⟩
      map_one' := by apply Subtype.ext; simp
      map_mul' := fun f g ↦ by apply Subtype.ext; simp [Polynomial.map_mul]
      map_zero' := by apply Subtype.ext; simp
      map_add' := fun f g ↦ by apply Subtype.ext; simp [Polynomial.map_add]
      commutes' := fun c ↦ by
        refine Subtype.ext (AddMonoidAlgebra.ext (Finsupp.ext fun m ↦ ?_))
        change ((Polynomial.C (algebraMap k (YuCoordRing k Λ₀) c)).map
          (coordTranslate χ t).toRingHom).coeff m =
          (Polynomial.C (algebraMap k (YuCoordRing k Λ₀) c)).coeff m
        simp only [Polynomial.coeff_map, Polynomial.coeff_C]
        split_ifs
        · exact (coordTranslate χ t).commutes c
        · exact map_zero _ }
  have hcomp : ∀ t₁ t₂, (mkHom t₁).comp (mkHom t₂) = mkHom (t₁ + t₂) := by
    intro t₁ t₂
    apply AlgHom.ext; intro f
    refine Subtype.ext (AddMonoidAlgebra.ext (Finsupp.ext fun m ↦ ?_))
    change (((f : Polynomial _).map (coordTranslate χ t₂).toRingHom).map
      (coordTranslate χ t₁).toRingHom).coeff m =
      ((f : Polynomial _).map (coordTranslate χ (t₁ + t₂)).toRingHom).coeff m
    simp only [Polynomial.coeff_map]
    have h := congrArg (fun e : YuCoordRing k Λ₀ ≃ₐ[k] YuCoordRing k Λ₀ ↦
      e ((f : Polynomial _).coeff m)) (coordTranslate_trans χ t₂ t₁)
    simpa [add_comm t₂ t₁] using h
  have hzero : mkHom 0 = AlgHom.id k _ := by
    apply AlgHom.ext; intro f
    refine Subtype.ext (AddMonoidAlgebra.ext (Finsupp.ext fun m ↦ ?_))
    change ((f : Polynomial _).map (coordTranslate χ 0).toRingHom).coeff m =
      (f : Polynomial _).coeff m
    rw [Polynomial.coeff_map]
    change coordTranslate χ 0 ((f : Polynomial _).coeff m) = (f : Polynomial _).coeff m
    rw [coordTranslate_zero]; rfl
  exact AlgEquiv.ofAlgHom (mkHom s) (mkHom (-s))
    (by rw [hcomp, add_neg_cancel, hzero])
    (by rw [hcomp, neg_add_cancel, hzero])

@[simp]
theorem coe_gradedTranslate_coeff (χ : Multiplicative Λ₀ →* kˣ) (s : ℤ)
    {L₀ : ℕ} {Ω : Set (Fin n → ℤ)} (f : YuGradedRing k Λ₀ L₀ Ω) (m : ℕ) :
    ((gradedTranslate χ s L₀ Ω f : YuGradedRing k Λ₀ L₀ Ω) :
        Polynomial (YuCoordRing k Λ₀)).coeff m =
      coordTranslate χ s ((f : Polynomial (YuCoordRing k Λ₀)).coeff m) := by
  change ((f : Polynomial (YuCoordRing k Λ₀)).map (coordTranslate χ s).toRingHom).coeff m = _
  rw [Polynomial.coeff_map]; rfl

theorem gradedTranslate_mem_grade (χ : Multiplicative Λ₀ →* kˣ) (s : ℤ)
    {L₀ : ℕ} {Ω : Set (Fin n → ℤ)} {m : ℕ} {f : YuGradedRing k Λ₀ L₀ Ω}
    (hf : f ∈ TauCeti.coeffSubalgebra.grade (fun j ↦ yuDegOneSubmodule k Λ₀ L₀ Ω ^ j) m) :
    gradedTranslate χ s L₀ Ω f ∈
      TauCeti.coeffSubalgebra.grade (fun j ↦ yuDegOneSubmodule k Λ₀ L₀ Ω ^ j) m := by
  rw [TauCeti.coeffSubalgebra.mem_grade_iff_monomial_coeff]
  refine AddMonoidAlgebra.ext (Finsupp.ext fun j ↦ ?_)
  rw [Polynomial.coeff_monomial_apply]
  split_ifs with hj
  · subst hj; rfl
  · have h0 := TauCeti.coeffSubalgebra.coeff_eq_zero_of_mem_grade hf hj
    rw [coe_gradedTranslate_coeff, h0, map_zero]

theorem gradedTranslate_homogenizeIdeal (χ : Multiplicative Λ₀ →* kˣ) (s : ℤ)
    {L₀ : ℕ} {Ω : Set (Fin n → ℤ)} (J : Ideal (YuCoordRing k Λ₀)) :
    (homogenizeIdeal (L₀ := L₀) (Ω := Ω) J).map (gradedTranslate χ s L₀ Ω).toRingHom =
      homogenizeIdeal (L₀ := L₀) (Ω := Ω) (J.map (coordTranslate χ s).toRingHom) := by
  ext f
  rw [Ideal.mem_map_iff_of_surjective (gradedTranslate χ s L₀ Ω).toRingHom
    (gradedTranslate χ s L₀ Ω).surjective]
  constructor
  · rintro ⟨g, hg, rfl⟩ m
    change ((gradedTranslate χ s L₀ Ω g : YuGradedRing k Λ₀ L₀ Ω) :
      Polynomial (YuCoordRing k Λ₀)).coeff m ∈ _
    rw [coe_gradedTranslate_coeff]
    exact Ideal.mem_map_of_mem _ (hg m)
  · intro hf
    refine ⟨(gradedTranslate χ s L₀ Ω).symm f, ?_, (gradedTranslate χ s L₀ Ω).apply_symm_apply f⟩
    intro m
    have hfm := hf m
    rw [Ideal.mem_map_iff_of_surjective (coordTranslate χ s).toRingHom
      (coordTranslate χ s).surjective] at hfm
    rcases hfm with ⟨a, ha, haeq⟩
    have hcoeff : (((gradedTranslate χ s L₀ Ω).symm f : YuGradedRing k Λ₀ L₀ Ω) :
        Polynomial (YuCoordRing k Λ₀)).coeff m = (coordTranslate χ s).symm
          ((f : Polynomial (YuCoordRing k Λ₀)).coeff m) := by
      apply (coordTranslate χ s).injective
      rw [← coe_gradedTranslate_coeff, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
    rw [hcoeff]
    change (coordTranslate χ s).symm ((f : Polynomial (YuCoordRing k Λ₀)).coeff m) ∈ J
    rw [← haeq]
    simpa using ha

theorem gradedTranslate_comm_liftGradedDeriv (χ : Multiplicative Λ₀ →* kˣ) (s : ℤ)
    {L₀ : ℕ} {Ω : Set (Fin n → ℤ)}
    (D : Derivation k (YuCoordRing k Λ₀) (YuCoordRing k Λ₀))
    (hD : ∀ b ∈ yuDegOneSubmodule k Λ₀ L₀ Ω, D b ∈ yuDegOneSubmodule k Λ₀ L₀ Ω)
    (hcomm : ∀ b, coordTranslate χ s (D b) = D (coordTranslate χ s b))
    (f : YuGradedRing k Λ₀ L₀ Ω) :
    gradedTranslate χ s L₀ Ω (liftGradedDeriv D hD f) =
      liftGradedDeriv D hD (gradedTranslate χ s L₀ Ω f) := by
  apply Subtype.ext; ext m
  simp [coe_gradedTranslate_coeff, coe_liftGradedDeriv_coeff, hcomm]

end DerivationsAndTranslations

/-! ### Section 2: Characteristic-Zero Jacobian Rank Theorem -/

section JacobianRank

variable {k : Type*} [Field k] [CharZero k] {n : ℕ} {Λ₀ : Submodule ℤ (Fin n → ℤ)}

/-- Over a characteristic-zero field `k`, if `z : Fin d → κ` is a transcendence basis of `κ / k`,
then any `k`-derivation `D : Derivation k κ κ` vanishing on `z` is identically zero. -/
theorem derivation_eq_zero_of_transcendenceBasis {κ : Type*} [Field κ] [Algebra k κ]
    {d : ℕ} {z : Fin d → κ} (hz : IsTranscendenceBasis k z)
    {D : Derivation k κ κ} (hDz : ∀ i, D (z i) = 0) : D = 0 := by
  have hDF : ∀ a ∈ (IntermediateField.adjoin k (Set.range z)).toSubalgebra, D a = 0 :=
    fun _ ha ↦ D.map_mem_of_mem_adjoin (⊥ : Submodule κ κ)
      (fun c ↦ D.map_algebraMap c) (by rintro _ ⟨i, rfl⟩; exact hDz i) ha
  have _ : CharZero κ := charZero_of_injective_algebraMap (algebraMap k κ).injective
  ext x
  exact D.apply_eq_zero_of_isAlgebraic hDF (hz.isAlgebraic_field.isAlgebraic x)

/-- **Jacobian rank theorem** for a prime `P ⊂ YuCoordRing k Λ₀` and `m` derivations
`D : Fin m → Derivation k B B` whose images in `Der_k(B, κ(P))` are `κ(P)`-linearly independent,
optionally killing an element `u ∈ B` whose image in `κ(P)` is transcendental over `k` (`δ = 1`)
or unconditionally (`δ = 0`): the `κ(P)`-span of `{ (D_i f mod P)_i : f ∈ P }` has dimension
`≥ m - (trdeg_k κ(P) - δ)`. -/
theorem jacobian_rank_ge_of_derivs {P : Ideal (YuCoordRing k Λ₀)} [P.IsPrime]
    {m : ℕ} (D : Fin m → Derivation k (YuCoordRing k Λ₀) (YuCoordRing k Λ₀))
    (hD_indep : LinearIndependent P.ResidueField (fun i : Fin m ↦
      fun f : YuCoordRing k Λ₀ ↦
        algebraMap (YuCoordRing k Λ₀ ⧸ P) P.ResidueField (Ideal.Quotient.mk P (D i f))))
    {δ : ℕ} (hδ : δ ≤ 1)
    (hu : δ = 1 → ∃ u : YuCoordRing k Λ₀, (∀ i, D i u = 0) ∧
      Transcendental k
        (algebraMap (YuCoordRing k Λ₀ ⧸ P) P.ResidueField (Ideal.Quotient.mk P u))) :
    let B := YuCoordRing k Λ₀
    let κ := P.ResidueField
    let d₀ := (Algebra.trdeg k κ).toNat
    let π : B →+* κ := (algebraMap (B ⧸ P) κ).comp (Ideal.Quotient.mk P)
    let Ψ : Submodule κ (Fin m → κ) :=
      Submodule.span κ (Set.range fun f : P ↦ fun i : Fin m ↦ π (D i f.val))
    m - (d₀ - δ) ≤ Module.finrank κ Ψ := by
  classical
  let B := YuCoordRing k Λ₀
  let κ := P.ResidueField
  let d₀ := (Algebra.trdeg k κ).toNat
  let π : B →+* κ := (algebraMap (B ⧸ P) κ).comp (Ideal.Quotient.mk P)
  let Ψ : Submodule κ (Fin m → κ) :=
    Submodule.span κ (Set.range fun f : P ↦ fun i : Fin m ↦ π (D i f.val))
  let K_P : Submodule κ (Fin m → κ) :=
    { carrier := { v | ∀ f ∈ P, ∑ i : Fin m, v i * π (D i f) = 0 }
      add_mem' := fun {v₁ v₂} h1 h2 f hf ↦ by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, h1 f hf, h2 f hf, add_zero]
      zero_mem' := fun _ _ ↦ by simp
      smul_mem' := fun c {v} hv f hf ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hv f hf, mul_zero] }
  -- Step 1: `finrank κ K_P + finrank κ Ψ = m` via the standard dot-product pairing.
  have hrank_sum : Module.finrank κ K_P + Module.finrank κ Ψ = m := by
    let dot : (Fin m → κ) →ₗ[κ] Module.Dual κ (Fin m → κ) :=
      { toFun := fun v ↦
          { toFun := fun w ↦ ∑ i, v i * w i
            map_add' := fun w₁ w₂ ↦ by simp [mul_add, Finset.sum_add_distrib]
            map_smul' := fun c w ↦ by
              simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ by ring }
        map_add' := fun v₁ v₂ ↦ by
          apply LinearMap.ext; intro w
          simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun c v ↦ by
          apply LinearMap.ext; intro w
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk,
            LinearMap.smul_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring }
    let res : (Fin m → κ) →ₗ[κ] Module.Dual κ Ψ :=
      (Submodule.subtype Ψ).dualMap.comp dot
    have hker : LinearMap.ker res = K_P := by
      ext v
      simp only [LinearMap.mem_ker]
      constructor
      · intro hv f hf
        have := LinearMap.congr_fun hv ⟨fun i ↦ π (D i f),
          Submodule.subset_span ⟨⟨f, hf⟩, rfl⟩⟩
        simpa [res, dot] using this
      · intro hv
        apply LinearMap.ext; rintro ⟨w, hw⟩
        simp only [LinearMap.zero_apply]
        change ∑ i, v i * w i = 0
        refine Submodule.span_induction ?_ (by simp)
          (fun x y _ _ hx hy ↦ by
            simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hx, hy, add_zero])
          (fun c x _ hx ↦ by
            simp only [Pi.smul_apply, smul_eq_mul]
            have : ∑ i, v i * (c * x i) = c * ∑ i, v i * x i := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
            rw [this, hx, mul_zero]) hw
        rintro _ ⟨⟨f, hf⟩, rfl⟩
        exact hv f hf
    have hsurj : Function.Surjective res := by
      have hdot_inj : Function.Injective dot := by
        rw [injective_iff_map_eq_zero]
        intro v hv
        ext i
        have := LinearMap.congr_fun hv (Pi.single i 1)
        simpa [dot, Pi.single_apply] using this
      have hdot_surj : Function.Surjective dot :=
        LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (by simp [Subspace.dual_finrank_eq]) |>.mp hdot_inj
      exact (LinearMap.dualMap_surjective_iff.mpr (Submodule.injective_subtype Ψ)).comp hdot_surj
    have hrn := LinearMap.finrank_range_add_finrank_ker res
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Subspace.dual_finrank_eq, hker,
      Module.finrank_fin_fun, add_comm] at hrn
    exact hrn
  -- Step 2: Every `v ∈ K_P` induces a `k`-derivation `Dv : Derivation k κ κ` via quotient rule.
  have hderiv_map : ∀ v ∈ K_P, ∃ Dv : Derivation k κ κ,
      ∀ f : B, Dv (π f) = ∑ i : Fin m, v i * π (D i f) := by
    intro v hv
    let dB : B →ₗ[k] κ :=
      { toFun := fun f ↦ ∑ i, v i * π (D i f)
        map_add' := fun f g ↦ by simp [map_add, mul_add, Finset.sum_add_distrib]
        map_smul' := fun c f ↦ by
          simp_rw [Derivation.map_smul, Algebra.smul_def, map_mul]
          rw [RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hc : π (algebraMap k B c) = algebraMap k κ c := rfl
          rw [hc]; ring }
    have hdB_leib : ∀ f g : B, dB (f * g) = π f * dB g + π g * dB f := by
      intro f g
      simp only [dB, LinearMap.coe_mk, AddHom.coe_mk, Derivation.leibniz, smul_eq_mul, map_add,
        map_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by ring
    let dQ : Derivation k (B ⧸ P) κ :=
      { Submodule.liftQ (P.restrictScalars k) dB (fun f hf ↦ hv f hf) with
        map_one_eq_zero' := by change dB 1 = 0; simp [dB, Derivation.map_one_eq_zero]
        leibniz' := fun a b ↦ by
          obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
          obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective b
          rw [← map_mul, Algebra.smul_def, Algebra.smul_def]
          exact hdB_leib f g }
    exact ⟨dQ.extendOfIsLocalization (nonZeroDivisors (B ⧸ P)), fun f ↦ by
      change dQ.extendOfIsLocalization (nonZeroDivisors (B ⧸ P))
        (algebraMap (B ⧸ P) κ (Ideal.Quotient.mk P f)) = _
      rw [Derivation.extendOfIsLocalization_algebraMap]; rfl⟩
  -- Step 3: `trdeg k κ < ℵ₀` via finite type of `B ⧸ P` and algebraic fraction field.
  have _ : FaithfulSMul k κ :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap k κ).injective
  have htr_fin : Algebra.trdeg k κ < Cardinal.aleph0 := by
    let _ : Algebra.FiniteType k B := finiteType_yuCoordRing
    have _ : Algebra.FiniteType k (B ⧸ P) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k P) Ideal.Quotient.mk_surjective
    have _ : FaithfulSMul k (B ⧸ P) :=
      (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap k (B ⧸ P)).injective
    have _ : FaithfulSMul (B ⧸ P) κ :=
      (faithfulSMul_iff_algebraMap_injective _ _).2 (IsFractionRing.injective _ _)
    have _ : Algebra.IsAlgebraic (B ⧸ P) κ := IsLocalization.isAlgebraic κ (nonZeroDivisors (B ⧸ P))
    have hadd : Algebra.trdeg k (B ⧸ P) + Algebra.trdeg (B ⧸ P) κ = Algebra.trdeg k κ :=
      trdeg_add_eq k (B ⧸ P)
    rw [trdeg_eq_zero (R := B ⧸ P) (A := κ), add_zero] at hadd
    rw [← hadd]
    exact trdeg_lt_aleph0_of_finiteType
  -- Step 4: Unified evaluation map on a finite transcendence basis `s` (dropping `π u` if `δ = 1`).
  have htb_toFinset : ∀ t : Set κ, IsTranscendenceBasis k (fun x : t ↦ (x : κ)) →
      ∃ s : Finset κ, (s : Set κ) = t ∧ s.card = d₀ ∧
        IsTranscendenceBasis k (fun x : s ↦ (x : κ)) := by
    intro t ht_tb
    have hcard_t : #t = Algebra.trdeg k κ := ht_tb.cardinalMk_eq_trdeg
    have ht_fin : t.Finite := by
      rw [← Cardinal.mk_set_lt_aleph0_iff, hcard_t]; exact htr_fin
    let eqv : (ht_fin.toFinset : Type _) ≃ t :=
      Equiv.subtypeEquivRight fun x ↦ ht_fin.mem_toFinset
    have hcard_nat : ht_fin.toFinset.card = d₀ := by
      have h1 : (ht_fin.toFinset.card : Cardinal) = #t := by
        rw [← Cardinal.mk_coe_finset]
        exact Cardinal.mk_congr eqv
      have h2 : (d₀ : Cardinal) = Algebra.trdeg k κ :=
        Cardinal.cast_toNat_eq_iff_lt_aleph0.mpr htr_fin
      exact_mod_cast (h1.trans hcard_t).trans h2.symm
    have htb_s : IsTranscendenceBasis k (fun x : ht_fin.toFinset ↦ (x : κ)) := by
      have hcomp : (fun x : ht_fin.toFinset ↦ (x : κ)) = (fun x : t ↦ (x : κ)) ∘ eqv := rfl
      rw [hcomp]
      refine ⟨ht_tb.1.comp eqv eqv.injective, fun u hu hsub ↦ ?_⟩
      rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ] at hsub ⊢
      exact ht_tb.2 u hu hsub
    exact ⟨ht_fin.toFinset, Set.Finite.coe_toFinset ht_fin, hcard_nat, htb_s⟩
  have hbasis_exists : ∃ (s : Finset κ) (s' : Finset κ),
      s' ⊆ s ∧ s'.card = d₀ - δ ∧ IsTranscendenceBasis k (fun x : s ↦ (x : κ)) ∧
      ∀ (v : K_P) (Dv : Derivation k κ κ),
        (∀ f : B, Dv (π f) = ∑ i : Fin m, v.val i * π (D i f)) →
        (∀ x ∈ s', Dv x = 0) → ∀ x ∈ s, Dv x = 0 := by
    by_cases hδ1 : δ = 1
    · obtain ⟨u, hDu0, hutr⟩ := hu hδ1
      have hind_u : AlgebraicIndepOn k id ({π u} : Set κ) := by
        rw [AlgebraicIndepOn, algebraicIndependent_singleton_iff ⟨π u, rfl⟩]
        exact hutr
      obtain ⟨t, hut, ht_tb⟩ := exists_isTranscendenceBasis_superset hind_u
      obtain ⟨s, hs_eq, hs_card, hs_tb⟩ := htb_toFinset t ht_tb
      have hu_mem : π u ∈ s := by
        rw [← Finset.mem_coe, hs_eq]; exact hut (Set.mem_singleton _)
      refine ⟨s, s.erase (π u), Finset.erase_subset _ _, ?_, hs_tb, ?_⟩
      · rw [Finset.card_erase_of_mem hu_mem, hs_card, hδ1]
      · intro v Dv hDv hs' x hx
        by_cases hxu : x = π u
        · rw [hxu, hDv]; simp [hDu0]
        · exact hs' x (Finset.mem_erase.mpr ⟨hxu, hx⟩)
    · have hδ0 : δ = 0 := by omega
      obtain ⟨t, ht_tb⟩ := exists_isTranscendenceBasis k κ
      obtain ⟨s, _, hs_card, hs_tb⟩ := htb_toFinset t ht_tb
      refine ⟨s, s, Finset.Subset.refl _, ?_, hs_tb, fun _ _ _ hs' x hx ↦ hs' x hx⟩
      rw [hs_card, hδ0, Nat.sub_zero]
  rcases hbasis_exists with ⟨s, s', _, hs'_card, hs_tb, hs_ext⟩
  -- Uniqueness of derivations on `κ = Frac(B ⧸ P)` determined by values on `π(B)`.
  have hderiv_zero_of_pi : ∀ Δ : Derivation k κ κ, (∀ f : B, Δ (π f) = 0) → Δ = 0 := by
    intro Δ hΔ
    ext y
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := B ⧸ P) y
    induction a using Quotient.inductionOn with | h fa =>
    induction b using Quotient.inductionOn with | h fb =>
    have hfb0 : π fb ≠ 0 := fun h0 ↦ nonZeroDivisors.ne_zero hb
      ((map_eq_zero_iff _ (IsFractionRing.injective (B ⧸ P) κ)).mp h0)
    have h0 := hΔ fa
    have h1 : π fa = (π fa / π fb) * π fb := (div_mul_cancel₀ _ hfb0).symm
    rw [h1, Δ.leibniz, hΔ fb, smul_zero, zero_add, smul_eq_mul] at h0
    exact (mul_eq_zero.mp h0).resolve_left hfb0
  choose Dv hDv using fun v : K_P ↦ hderiv_map v.val v.property
  let ev : K_P →ₗ[κ] (s' → κ) :=
    { toFun := fun v x ↦ Dv v x.val
      map_add' := fun v₁ v₂ ↦ by
        ext x
        have h0 := hderiv_zero_of_pi (Dv (v₁ + v₂) - (Dv v₁ + Dv v₂)) fun f ↦ by
          change Dv (v₁ + v₂) (π f) - (Dv v₁ (π f) + Dv v₂ (π f)) = 0
          simp only [hDv, Submodule.coe_add, Pi.add_apply, add_mul, Finset.sum_add_distrib,
            sub_self]
        have hx := congrArg (fun d : Derivation k κ κ ↦ d x.val) h0
        change Dv (v₁ + v₂) x.val - (Dv v₁ x.val + Dv v₂ x.val) = 0 at hx
        exact sub_eq_zero.mp hx
      map_smul' := fun c v ↦ by
        ext x
        have h0 := hderiv_zero_of_pi (Dv (c • v) - c • Dv v) fun f ↦ by
          change Dv (c • v) (π f) - c * Dv v (π f) = 0
          simp only [hDv, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc,
            ← Finset.mul_sum, sub_self]
        have hx := congrArg (fun d : Derivation k κ κ ↦ d x.val) h0
        change Dv (c • v) x.val - c * Dv v x.val = 0 at hx
        exact sub_eq_zero.mp hx }
  have hev_inj : Function.Injective ev := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    let eqvS : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (by simp)).symm
    have htb_fin : IsTranscendenceBasis k (fun j : Fin s.card ↦ (eqvS j : κ)) := by
      have hcomp : (fun j : Fin s.card ↦ (eqvS j : κ)) = (fun x : s ↦ (x : κ)) ∘ eqvS := rfl
      rw [hcomp]
      refine ⟨hs_tb.1.comp eqvS eqvS.injective, fun u hu hsub ↦ ?_⟩
      rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ] at hsub ⊢
      exact hs_tb.2 u hu hsub
    have hDv_zero : Dv v = 0 :=
      derivation_eq_zero_of_transcendenceBasis htb_fin fun j ↦
        hs_ext v (Dv v) (hDv v) (fun x hx ↦ congrFun hv ⟨x, hx⟩) (eqvS j).val (eqvS j).property
    apply Subtype.ext
    have hlin : ∑ i : Fin m, v.val i • (fun f : B ↦ π (D i f)) = 0 := by
      ext f
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← hDv v f, hDv_zero]; rfl
    exact funext ((Fintype.linearIndependent_iff.mp hD_indep) v.val hlin)
  have hK_le : Module.finrank κ K_P ≤ d₀ - δ := by
    have hle := LinearMap.finrank_le_finrank_of_injective hev_inj
    rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hs'_card] at hle
  change m - (d₀ - δ) ≤ Module.finrank κ Ψ
  omega

end JacobianRank

end NumberField.YuPadic
