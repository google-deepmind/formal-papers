/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Algebra.SmithAlgebra.Defs
public import Mathlib.RingTheory.Noetherian.Defs

import PaperLib.Algebra.OreExtension.Noetherian

/-!
# Smith Algebras: Ordered PBW Basis, Shift Identities, Domain and Noetherian Properties

Over an arbitrary commutative ring `R` and polynomial parameter `g : R[X]`, this module establishes
the Poincar\'e--Birkhoff--Witt basis, polynomial shift and power commutation identities, and domain
and Noetherian preservation theorems for the Smith algebra `SmithAlgebra R g`:

1. **Polynomial shift identities**: `x * p(h) = p(h + 1) * x`, `p(h) * x = x * p(h - 1)`,
   `y * p(h) = p(h - 1) * y`, `p(h) * y = y * p(h + 1)`, together with their `m`-fold power
   counterparts `x ^ m * p(h) = p(h + m) * x ^ m`, `p(h) * x ^ m = x ^ m * p(h - m)`,
   `y ^ m * p(h) = p(h - m) * y ^ m`, `p(h) * y ^ m = y ^ m * p(h + m)`, and generator power
   identities `h * x ^ m = x ^ m * (h - m)`, `h * y ^ m = y ^ m * (h + m)`.
2. **Power commutation identity**:
   `y * x ^ (m + 1) = x ^ (m + 1) * y + x ^ m * ∑ r ∈ Finset.range (m + 1), g(h - r)`.
3. **Ordered PBW `R`-module basis**: assembling the right-coefficient linear equivalences for
   `y` and `x` with polynomial coefficients in `h` yields a canonical `R`-module basis
   `pbwBasis : Module.Basis (ℕ × ℕ × ℕ) R (SmithAlgebra R g)` with basis vectors
   `y ^ i * x ^ j * h ^ k`, proving injectivity of `cartanHom R g`,
   `Module.Free R (SmithAlgebra R g)`, and nontriviality of `SmithAlgebra R g` and its generators
   `x`, `y`, `h` when `R` is nontrivial.
4. **Domain and Noetherian preservation**: `IsDomain` when `R` is an integral domain, and both left
   and right Noetherianity (`IsNoetherianRing` on `SmithAlgebra R g` and `(SmithAlgebra R g)ᵐᵒᵖ`)
   when `R` is Noetherian.

## Main definitions

* `PaperLib.Algebra.SmithAlgebra.pbwBasis`: ordered PBW `R`-module basis
  `{y ^ i * x ^ j * h ^ k | (i, j, k) ∈ ℕ × ℕ × ℕ}`.

## Main results

* `PaperLib.Algebra.SmithAlgebra.x_mul_cartanHom`,
  `PaperLib.Algebra.SmithAlgebra.cartanHom_mul_x`,
  `PaperLib.Algebra.SmithAlgebra.y_mul_cartanHom`,
  `PaperLib.Algebra.SmithAlgebra.cartanHom_mul_y`,
  `PaperLib.Algebra.SmithAlgebra.x_pow_mul_cartanHom`,
  `PaperLib.Algebra.SmithAlgebra.cartanHom_mul_x_pow`,
  `PaperLib.Algebra.SmithAlgebra.y_pow_mul_cartanHom`,
  `PaperLib.Algebra.SmithAlgebra.cartanHom_mul_y_pow`: polynomial shift identities for `x`, `y`,
  and their powers.
* `PaperLib.Algebra.SmithAlgebra.x_pow_mul_h`, `PaperLib.Algebra.SmithAlgebra.h_mul_x_pow`,
  `PaperLib.Algebra.SmithAlgebra.y_pow_mul_h`, `PaperLib.Algebra.SmithAlgebra.h_mul_y_pow`:
  specialized power shift identities for the Cartan generator `h`.
* `PaperLib.Algebra.SmithAlgebra.y_mul_x_pow_succ`, `PaperLib.Algebra.SmithAlgebra.y_mul_x_pow`:
  power commutation identities for `y * x ^ (m + 1)` and `y * x ^ m`.
* `PaperLib.Algebra.SmithAlgebra.pbwBasis_apply`,
  `PaperLib.Algebra.SmithAlgebra.pbwBasis_repr_cartanHom`,
  `PaperLib.Algebra.SmithAlgebra.pbwBasis_repr_cartanHom_eq_zero_of_ne`,
  `PaperLib.Algebra.SmithAlgebra.pbwBasis_repr_y_pow_mul_x_pow_mul_cartanHom`,
  `PaperLib.Algebra.SmithAlgebra.cartanHom_injective`,
  `PaperLib.Algebra.SmithAlgebra.instModuleFree`,
  `PaperLib.Algebra.SmithAlgebra.instNontrivial`, `PaperLib.Algebra.SmithAlgebra.x_ne_zero`,
  `PaperLib.Algebra.SmithAlgebra.y_ne_zero`, `PaperLib.Algebra.SmithAlgebra.h_ne_zero`: PBW
  coordinates, Cartan embedding injectivity, freeness, and generator nonvanishing.
* `PaperLib.Algebra.SmithAlgebra.instIsDomainLowerBorel`,
  `PaperLib.Algebra.SmithAlgebra.instIsDomain`,
  `PaperLib.Algebra.SmithAlgebra.instIsNoetherianRingLowerBorel`,
  `PaperLib.Algebra.SmithAlgebra.instIsNoetherianRing`,
  `PaperLib.Algebra.SmithAlgebra.instIsNoetherianRingMulOppositeLowerBorel`,
  `PaperLib.Algebra.SmithAlgebra.instIsNoetherianRingMulOpposite`: domain and left/right Noetherian
  preservation.

## References

* S. P. Smith, *A class of algebras similar to the enveloping algebra of $\mathfrak{sl}(2)$*,
  Trans. Amer. Math. Soc. **322** (1990), no. 1, 285–314, DOI:10.2307/2001532.
* J. Dixmier, *Enveloping Algebras*, Graduate Studies in Mathematics 11, AMS (1996),
  DOI:10.1090/gsm/011.
* K. R. Goodearl and R. B. Warfield, Jr., *An Introduction to Noncommutative Noetherian Rings*,
  2nd ed., Cambridge University Press (2004), DOI:10.1017/CBO9780511841699.
* Vyacheslav Futorny, Samuel A. Lopes, Eduardo M. Mendonça, *Representations of Smith algebras
  which are free over the Cartan subalgebra*, arXiv:2308.07881 (2023) (source licensed under CC
  BY 4.0).

## Tags

Smith algebra, PBW basis, Ore extension, Noetherian ring, integral domain
-/

public section

noncomputable section

open Polynomial TauCeti

namespace PaperLib.Algebra.SmithAlgebra

/-! ### 1. Polynomial shift identities and generator power commutators -/

section ShiftIdentities

private lemma mul_cartanHom_eq_cartanHom_mul {R : Type*} [CommRing R] (g : R[X])
    {z : SmithAlgebra R g} (t : R)
    (hz : z * h R g = (h R g + algebraMap R (SmithAlgebra R g) t) * z) (p : R[X]) :
    z * cartanHom R g p = cartanHom R g (p.comp (Polynomial.X + Polynomial.C t)) * z := by
  induction p using Polynomial.induction_on' with
  | add _ _ hp hq => simp only [Polynomial.add_comp, map_add, mul_add, add_mul, hp, hq]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_pow_comp, map_mul, map_pow,
      map_add, cartanHom_C, cartanHom_X]
    rw [← mul_assoc z, ← Algebra.commutes a z, mul_assoc, (SemiconjBy.pow_right hz n).eq,
      mul_assoc]

variable (R : Type*) [CommRing R] (g : R[X])

/-- Power commutation relation `x ^ m * h = (h + m) * x ^ m`. -/
theorem x_pow_mul_h (m : ℕ) :
    x R g ^ m * h R g = (h R g + (m : SmithAlgebra R g)) * x R g ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc x R g ^ (m + 1) * h R g
        = x R g * (x R g ^ m * h R g) := by rw [pow_succ', mul_assoc]
      _ = x R g * ((h R g + (m : SmithAlgebra R g)) * x R g ^ m) := by rw [ih]
      _ = (x R g * h R g + x R g * (m : SmithAlgebra R g)) * x R g ^ m := by
        rw [← mul_assoc, mul_add]
      _ = (h R g * x R g + x R g + (m : SmithAlgebra R g) * x R g) * x R g ^ m := by
        rw [x_mul_h, (Nat.cast_commute m (x R g)).eq]
      _ = (h R g + ((m + 1 : ℕ) : SmithAlgebra R g)) * (x R g * x R g ^ m) := by
        simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul, mul_assoc]
        abel
      _ = (h R g + ((m + 1 : ℕ) : SmithAlgebra R g)) * x R g ^ (m + 1) := by rw [pow_succ']

/-- Power commutation relation `y ^ m * h = (h - m) * y ^ m`. -/
theorem y_pow_mul_h (m : ℕ) :
    y R g ^ m * h R g = (h R g - (m : SmithAlgebra R g)) * y R g ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc y R g ^ (m + 1) * h R g
        = y R g * (y R g ^ m * h R g) := by rw [pow_succ', mul_assoc]
      _ = y R g * ((h R g - (m : SmithAlgebra R g)) * y R g ^ m) := by rw [ih]
      _ = (y R g * h R g - y R g * (m : SmithAlgebra R g)) * y R g ^ m := by
        rw [← mul_assoc, mul_sub]
      _ = (h R g * y R g - y R g - (m : SmithAlgebra R g) * y R g) * y R g ^ m := by
        rw [y_mul_h, (Nat.cast_commute m (y R g)).eq]
      _ = (h R g - ((m + 1 : ℕ) : SmithAlgebra R g)) * (y R g * y R g ^ m) := by
        simp only [Nat.cast_add, Nat.cast_one, sub_mul, add_mul, one_mul, mul_assoc]
        abel
      _ = (h R g - ((m + 1 : ℕ) : SmithAlgebra R g)) * y R g ^ (m + 1) := by rw [pow_succ']

/-- Power polynomial shift identity `x ^ m * p(h) = p(h + m) * x ^ m`. -/
theorem x_pow_mul_cartanHom (m : ℕ) (p : R[X]) :
    x R g ^ m * cartanHom R g p =
      cartanHom R g (p.comp (Polynomial.X + Polynomial.C (m : R))) * x R g ^ m :=
  mul_cartanHom_eq_cartanHom_mul g (m : R)
    (by rw [map_natCast, x_pow_mul_h]) p

/-- Power polynomial shift identity `p(h) * x ^ m = x ^ m * p(h - m)`. -/
theorem cartanHom_mul_x_pow (m : ℕ) (p : R[X]) :
    cartanHom R g p * x R g ^ m =
      x R g ^ m * cartanHom R g (p.comp (Polynomial.X - Polynomial.C (m : R))) := by
  have hcomp : (p.comp (Polynomial.X - Polynomial.C (m : R))).comp
      (Polynomial.X + Polynomial.C (m : R)) = p := by
    rw [Polynomial.comp_assoc]
    simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, add_sub_cancel_right,
      Polynomial.comp_X]
  calc cartanHom R g p * x R g ^ m
      = cartanHom R g ((p.comp (Polynomial.X - Polynomial.C (m : R))).comp
          (Polynomial.X + Polynomial.C (m : R))) * x R g ^ m := by rw [hcomp]
    _ = x R g ^ m * cartanHom R g (p.comp (Polynomial.X - Polynomial.C (m : R))) :=
      (x_pow_mul_cartanHom R g m _).symm

/-- Power polynomial shift identity `y ^ m * p(h) = p(h - m) * y ^ m`. -/
theorem y_pow_mul_cartanHom (m : ℕ) (p : R[X]) :
    y R g ^ m * cartanHom R g p =
      cartanHom R g (p.comp (Polynomial.X - Polynomial.C (m : R))) * y R g ^ m := by
  simpa only [map_neg, ← sub_eq_add_neg] using
    mul_cartanHom_eq_cartanHom_mul g (-(m : R))
      (by rw [map_neg, map_natCast, ← sub_eq_add_neg, y_pow_mul_h]) p

/-- Power polynomial shift identity `p(h) * y ^ m = y ^ m * p(h + m)`. -/
theorem cartanHom_mul_y_pow (m : ℕ) (p : R[X]) :
    cartanHom R g p * y R g ^ m =
      y R g ^ m * cartanHom R g (p.comp (Polynomial.X + Polynomial.C (m : R))) := by
  have hcomp : (p.comp (Polynomial.X + Polynomial.C (m : R))).comp
      (Polynomial.X - Polynomial.C (m : R)) = p := by
    rw [Polynomial.comp_assoc]
    simp only [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, sub_add_cancel,
      Polynomial.comp_X]
  calc cartanHom R g p * y R g ^ m
      = cartanHom R g ((p.comp (Polynomial.X + Polynomial.C (m : R))).comp
          (Polynomial.X - Polynomial.C (m : R))) * y R g ^ m := by rw [hcomp]
    _ = y R g ^ m * cartanHom R g (p.comp (Polynomial.X + Polynomial.C (m : R))) :=
      (y_pow_mul_cartanHom R g m _).symm

/-- Polynomial shift identity `x * p(h) = p(h + 1) * x`. -/
theorem x_mul_cartanHom (p : R[X]) :
    x R g * cartanHom R g p = cartanHom R g (p.comp (Polynomial.X + 1)) * x R g := by
  simpa only [pow_one, Nat.cast_one, map_one] using x_pow_mul_cartanHom R g 1 p

/-- Polynomial shift identity `p(h) * x = x * p(h - 1)`. -/
theorem cartanHom_mul_x (p : R[X]) :
    cartanHom R g p * x R g = x R g * cartanHom R g (p.comp (Polynomial.X - 1)) := by
  simpa only [pow_one, Nat.cast_one, map_one] using cartanHom_mul_x_pow R g 1 p

/-- Polynomial shift identity `y * p(h) = p(h - 1) * y`. -/
theorem y_mul_cartanHom (p : R[X]) :
    y R g * cartanHom R g p = cartanHom R g (p.comp (Polynomial.X - 1)) * y R g := by
  simpa only [pow_one, Nat.cast_one, map_one] using y_pow_mul_cartanHom R g 1 p

/-- Polynomial shift identity `p(h) * y = y * p(h + 1)`. -/
theorem cartanHom_mul_y (p : R[X]) :
    cartanHom R g p * y R g = y R g * cartanHom R g (p.comp (Polynomial.X + 1)) := by
  simpa only [pow_one, Nat.cast_one, map_one] using cartanHom_mul_y_pow R g 1 p

/-- Power commutation relation `h * x ^ m = x ^ m * (h - m)`. -/
theorem h_mul_x_pow (m : ℕ) :
    h R g * x R g ^ m = x R g ^ m * (h R g - (m : SmithAlgebra R g)) := by
  simpa only [cartanHom_X, Polynomial.X_comp, map_sub, cartanHom_C, map_natCast] using
    cartanHom_mul_x_pow R g m Polynomial.X

/-- Power commutation relation `h * y ^ m = y ^ m * (h + m)`. -/
theorem h_mul_y_pow (m : ℕ) :
    h R g * y R g ^ m = y R g ^ m * (h R g + (m : SmithAlgebra R g)) := by
  simpa only [cartanHom_X, Polynomial.X_comp, map_add, cartanHom_C, map_natCast] using
    cartanHom_mul_y_pow R g m Polynomial.X

end ShiftIdentities

/-! ### 2. Power commutation identity -/

section PowerCommutation

variable (R : Type*) [CommRing R] (g : R[X])

/-- Power commutation identity:
`y * x ^ (m + 1) = x ^ (m + 1) * y + x ^ m * ∑ r ∈ Finset.range (m + 1), g(h - r)`. -/
theorem y_mul_x_pow_succ (m : ℕ) :
    y R g * x R g ^ (m + 1) =
      x R g ^ (m + 1) * y R g +
        x R g ^ m * ∑ r ∈ Finset.range (m + 1),
          cartanHom R g (g.comp (Polynomial.X - Polynomial.C (r : R))) := by
  induction m with
  | zero =>
    simp only [zero_add, pow_one, pow_zero, one_mul, Finset.range_one, Finset.sum_singleton,
      Nat.cast_zero, map_zero, sub_zero, Polynomial.comp_X, cartanHom_def]
    exact y_mul_x R g
  | succ m ih =>
    have hshift : ∀ r : ℕ,
        cartanHom R g (g.comp (Polynomial.X - Polynomial.C (r : R))) * x R g =
          x R g * cartanHom R g (g.comp (Polynomial.X - Polynomial.C ((r + 1 : ℕ) : R))) := by
      intro r
      rw [cartanHom_mul_x, Polynomial.comp_assoc]
      have harg : (Polynomial.X - Polynomial.C (r : R)).comp (Polynomial.X - 1) =
          Polynomial.X - Polynomial.C ((r + 1 : ℕ) : R) := by
        simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, Nat.cast_add,
          Nat.cast_one, map_add, map_one]
        ring
      rw [harg]
    calc y R g * x R g ^ (m + 1 + 1)
        = (y R g * x R g ^ (m + 1)) * x R g := by rw [pow_succ, mul_assoc]
      _ = (x R g ^ (m + 1) * y R g +
            x R g ^ m * ∑ r ∈ Finset.range (m + 1),
              cartanHom R g (g.comp (Polynomial.X - Polynomial.C (r : R)))) * x R g := by
          rw [ih]
      _ = x R g ^ (m + 1) * (y R g * x R g) +
            x R g ^ m * ∑ r ∈ Finset.range (m + 1),
              cartanHom R g (g.comp (Polynomial.X - Polynomial.C (r : R))) * x R g := by
          rw [add_mul, mul_assoc, mul_assoc, Finset.sum_mul]
      _ = x R g ^ (m + 1) * (x R g * y R g + cartanHom R g g) +
            x R g ^ m * (x R g * ∑ r ∈ Finset.range (m + 1),
              cartanHom R g (g.comp (Polynomial.X - Polynomial.C ((r + 1 : ℕ) : R)))) := by
          rw [y_mul_x, ← cartanHom_def]
          simp_rw [hshift]
          rw [← Finset.mul_sum]
      _ = x R g ^ (m + 1 + 1) * y R g +
            x R g ^ (m + 1) * (cartanHom R g g + ∑ r ∈ Finset.range (m + 1),
              cartanHom R g (g.comp (Polynomial.X - Polynomial.C ((r + 1 : ℕ) : R)))) := by
          rw [mul_add (x R g ^ (m + 1)), ← mul_assoc (x R g ^ (m + 1)), ← pow_succ,
            ← mul_assoc (x R g ^ m), ← pow_succ, add_assoc, ← mul_add]
      _ = x R g ^ (m + 1 + 1) * y R g +
            x R g ^ (m + 1) * ∑ r ∈ Finset.range (m + 1 + 1),
              cartanHom R g (g.comp (Polynomial.X - Polynomial.C (r : R))) := by
          have h0 : cartanHom R g g =
              cartanHom R g (g.comp (Polynomial.X - Polynomial.C ((0 : ℕ) : R))) := by
            simp only [Nat.cast_zero, map_zero, sub_zero, Polynomial.comp_X]
          rw [Finset.sum_range_succ' (fun r ↦ cartanHom R g
            (g.comp (Polynomial.X - Polynomial.C (r : R)))) (m + 1), ← h0,
            add_comm _ (cartanHom R g g)]

/-- Power commutation identity for all exponents `m : ℕ`:
`y * x ^ m = x ^ m * y + x ^ (m - 1) * ∑ r ∈ Finset.range m, g(h - r)`. -/
theorem y_mul_x_pow (m : ℕ) :
    y R g * x R g ^ m =
      x R g ^ m * y R g +
        x R g ^ (m - 1) * ∑ r ∈ Finset.range m,
          cartanHom R g (g.comp (Polynomial.X - Polynomial.C (r : R))) := by
  cases m with
  | zero => simp
  | succ m => simpa only [Nat.add_sub_cancel] using y_mul_x_pow_succ R g m

end PowerCommutation

/-! ### 3. Ordered PBW `R`-module basis -/

section PBWBasis

variable (R : Type*) [CommRing R] (g : R[X])

private noncomputable def pbwReprEquiv :
    SmithAlgebra R g ≃ₗ[R] (ℕ × ℕ × ℕ →₀ R) :=
  (OreExtension.rightCoeffLinearEquiv (δ := deltaY R g) (sigmaY_bijective R)).trans
    ((Finsupp.mapRange.linearEquiv
        (OreExtension.rightCoeffLinearEquiv (δ := (0 : SigmaDerivation (sigmaX R)))
          (sigmaX_bijective R))).trans
      ((Finsupp.mapRange.linearEquiv (Finsupp.mapRange.linearEquiv
          (AddMonoidAlgebra.coeffLinearEquiv R))).trans
        ((Finsupp.mapRange.linearEquiv (Finsupp.curryLinearEquiv R).symm).trans
          (Finsupp.curryLinearEquiv R).symm)))

/-- The ordered Poincar\'e--Birkhoff--Witt `R`-module basis
`{y ^ i * x ^ j * h ^ k | (i, j, k) ∈ ℕ × ℕ × ℕ}` of `SmithAlgebra R g`. -/
noncomputable def pbwBasis : Module.Basis (ℕ × ℕ × ℕ) R (SmithAlgebra R g) :=
  Module.Basis.ofRepr (pbwReprEquiv R g)

private lemma pbwBasis_repr_eq (z : SmithAlgebra R g) :
    (pbwBasis R g).repr z = pbwReprEquiv R g z :=
  rfl

private lemma pbwBasis_symm_single (ijk : ℕ × ℕ × ℕ) :
    (pbwBasis R g).repr.symm (Finsupp.single ijk 1) =
      y R g ^ ijk.1 * x R g ^ ijk.2.1 * h R g ^ ijk.2.2 := by
  rcases ijk with ⟨i, j, k⟩
  have hcur₁ : (Finsupp.curryLinearEquiv R) (Finsupp.single (i, (j, k)) (1 : R)) =
      Finsupp.single i (Finsupp.single (j, k) (1 : R)) := by
    ext a b
    simp [Finsupp.single_apply]
  have hcur₂ : (Finsupp.curryLinearEquiv R) (Finsupp.single (j, k) (1 : R)) =
      Finsupp.single j (Finsupp.single k (1 : R)) := by
    ext a b
    simp [Finsupp.single_apply]
  have hpoly : (AddMonoidAlgebra.coeffLinearEquiv R).symm (Finsupp.single k (1 : R)) =
      (Polynomial.X ^ k : R[X]) := by
    rw [AddMonoidAlgebra.coeffLinearEquiv_symm_apply]
    change AddMonoidAlgebra.single k (1 : R) = Polynomial.X ^ k
    rw [Polynomial.single_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_1,
      one_mul]
  change (pbwReprEquiv R g).symm (Finsupp.single (i, (j, k)) (1 : R)) =
    y R g ^ i * x R g ^ j * h R g ^ k
  simp only [pbwReprEquiv, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    LinearEquiv.symm_symm, hcur₁, Finsupp.mapRange.linearEquiv_symm,
    Finsupp.mapRange.linearEquiv_apply, Finsupp.mapRange_single, hcur₂, hpoly,
    OreExtension.rightCoeffLinearEquiv_symm_apply, OreExtension.ofRightCoeff_single]
  rw [← OreExtension.CAlgHom_eq_C (σ := sigmaX R) (δ := 0), map_pow, OreExtension.CAlgHom_eq_C,
    ← OreExtension.CAlgHom_eq_C (σ := sigmaY R) (δ := deltaY R g), map_mul, map_pow, map_pow,
    OreExtension.CAlgHom_eq_C, OreExtension.CAlgHom_eq_C, ← h_def, ← x_def, ← y_def, mul_assoc]

/-- Evaluation of the PBW basis at `(i, j, k)` is `y ^ i * x ^ j * h ^ k`. -/
@[simp, grind =]
theorem pbwBasis_apply (ijk : ℕ × ℕ × ℕ) :
    pbwBasis R g ijk = y R g ^ ijk.1 * x R g ^ ijk.2.1 * h R g ^ ijk.2.2 :=
  pbwBasis_symm_single R g ijk

/-- The `(0, 0, k)`-th PBW coordinate of `cartanHom R g p` is `p.coeff k`. -/
theorem pbwBasis_repr_cartanHom (p : R[X]) (k : ℕ) :
    (pbwBasis R g).repr (cartanHom R g p) (0, 0, k) = p.coeff k := by
  rw [pbwBasis_repr_eq, pbwReprEquiv]
  simp only [LinearEquiv.trans_apply]
  rw [cartanHom_apply_eq_C, OreExtension.rightCoeffLinearEquiv_C]
  simp only [Finsupp.mapRange.linearEquiv_apply, Finsupp.mapRange_single,
    OreExtension.rightCoeffLinearEquiv_C, Finsupp.curryLinearEquiv_symm_apply_apply,
    Finsupp.single_eq_same]
  rfl

/-- All PBW coordinates of `cartanHom R g p` with positive `y`- or `x`-exponent vanish. -/
theorem pbwBasis_repr_cartanHom_eq_zero_of_ne {p : R[X]} {ijk : ℕ × ℕ × ℕ}
    (hijk : ijk.1 ≠ 0 ∨ ijk.2.1 ≠ 0) :
    (pbwBasis R g).repr (cartanHom R g p) ijk = 0 := by
  rw [pbwBasis_repr_eq, pbwReprEquiv]
  simp only [LinearEquiv.trans_apply]
  rw [cartanHom_apply_eq_C, OreExtension.rightCoeffLinearEquiv_C]
  simp only [Finsupp.mapRange.linearEquiv_apply, Finsupp.mapRange_single,
    OreExtension.rightCoeffLinearEquiv_C, Finsupp.curryLinearEquiv_symm_apply_apply]
  rcases hijk with hi | hj
  · simp [hi]
  · by_cases hi : ijk.1 = 0
    · simp [hi, Finsupp.uncurry_apply, hj]
    · simp [hi]

/-- PBW coordinates of a normal-ordered term `y ^ i * x ^ j * p(h)`. -/
theorem pbwBasis_repr_y_pow_mul_x_pow_mul_cartanHom (i j : ℕ) (p : R[X]) (ijk : ℕ × ℕ × ℕ) :
    (pbwBasis R g).repr (y R g ^ i * x R g ^ j * cartanHom R g p) ijk =
      if ijk.1 = i ∧ ijk.2.1 = j then p.coeff ijk.2.2 else 0 := by
  have hexp : y R g ^ i * x R g ^ j * cartanHom R g p =
      ∑ k ∈ p.support, p.coeff k • pbwBasis R g (i, j, k) := by
    have hp : cartanHom R g p = ∑ k ∈ p.support, p.coeff k • h R g ^ k := by
      conv_lhs => rw [p.as_sum_support_C_mul_X_pow]
      simp only [map_sum, map_mul, map_pow, cartanHom_C, cartanHom_X, Algebra.smul_def]
    rw [hp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Algebra.mul_smul_comm, pbwBasis_apply]
  rw [hexp, map_sum, sum_apply]
  simp only [map_smul, smul_apply, Module.Basis.repr_self, smul_eq_mul,
    Finsupp.single_apply, mul_ite, mul_one, mul_zero]
  rcases ijk with ⟨i', j', k'⟩
  by_cases hij : i' = i ∧ j' = j
  · rcases hij with ⟨rfl, rfl⟩
    simp only [true_and, ↓reduceIte]
    by_cases hk : k' ∈ p.support
    · rw [Finset.sum_eq_single k']
      · simp
      · intro b _ hb
        simp [hb.symm]
      · intro hmem
        exact (hmem hk).elim
    · rw [Polynomial.notMem_support_iff.mp hk, Finset.sum_eq_zero]
      intro b hb
      have hne : k' ≠ b := fun h ↦ hk (h.symm ▸ hb)
      simp [hne]
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    split_ifs with heq
    · exfalso
      exact hij ⟨congrArg Prod.fst heq, congrArg (fun x ↦ x.2.1) heq⟩
    · rfl

/-- The canonical Cartan homomorphism `R[X] →ₐ[R] SmithAlgebra R g` is injective. -/
theorem cartanHom_injective : Function.Injective (cartanHom R g) := by
  intro p q hpq
  ext k
  have hk := congrArg (fun z ↦ (pbwBasis R g).repr z (0, 0, k)) hpq
  simpa only [pbwBasis_repr_cartanHom] using hk

/-- When `R` is nontrivial, the generator `x` of `SmithAlgebra R g` is nonzero. -/
theorem x_ne_zero [Nontrivial R] : x R g ≠ 0 := by
  have hx : x R g = pbwBasis R g (0, 1, 0) := by simp [pbwBasis_apply]
  rw [hx]
  exact (pbwBasis R g).ne_zero (0, 1, 0)

/-- When `R` is nontrivial, the generator `y` of `SmithAlgebra R g` is nonzero. -/
theorem y_ne_zero [Nontrivial R] : y R g ≠ 0 := by
  have hy : y R g = pbwBasis R g (1, 0, 0) := by simp [pbwBasis_apply]
  rw [hy]
  exact (pbwBasis R g).ne_zero (1, 0, 0)

/-- When `R` is nontrivial, the Cartan generator `h` of `SmithAlgebra R g` is nonzero. -/
theorem h_ne_zero [Nontrivial R] : h R g ≠ 0 := by
  have hh : h R g = pbwBasis R g (0, 0, 1) := by simp [pbwBasis_apply]
  rw [hh]
  exact (pbwBasis R g).ne_zero (0, 0, 1)

end PBWBasis

section PBWInstances

/-- `SmithAlgebra R g` is a free `R`-module via its ordered PBW basis. -/
instance instModuleFree {R : Type*} [CommRing R] {g : R[X]} :
    Module.Free R (SmithAlgebra R g) :=
  Module.Free.of_basis (pbwBasis R g)

/-- When `R` is nontrivial, `SmithAlgebra R g` is nontrivial. -/
instance instNontrivial {R : Type*} [CommRing R] {g : R[X]} [Nontrivial R] :
    Nontrivial (SmithAlgebra R g) :=
  (pbwBasis R g).repr.toEquiv.nontrivial

end PBWInstances

/-! ### 4. Domain and Noetherian preservation -/

section DomainAndNoetherian

/-- When `R` is an integral domain, the lower Borel algebra `LowerBorel R` is a domain. -/
instance instIsDomainLowerBorel {R : Type*} [CommRing R] [IsDomain R] :
    IsDomain (LowerBorel R) :=
  OreExtension.isDomain (sigmaX_bijective R).injective

/-- When `R` is an integral domain, `SmithAlgebra R g` is a domain. -/
instance instIsDomain {R : Type*} [CommRing R] {g : R[X]} [IsDomain R] :
    IsDomain (SmithAlgebra R g) :=
  OreExtension.isDomain (sigmaY_bijective R).injective

/-- When `R` is Noetherian, the lower Borel algebra `LowerBorel R` is left Noetherian. -/
instance instIsNoetherianRingLowerBorel {R : Type*} [CommRing R] [IsNoetherianRing R] :
    IsNoetherianRing (LowerBorel R) :=
  OreExtension.isNoetherianRing_of_bijective (sigmaX_bijective R)

/-- When `R` is Noetherian, `SmithAlgebra R g` is left Noetherian. -/
instance instIsNoetherianRing {R : Type*} [CommRing R] {g : R[X]} [IsNoetherianRing R] :
    IsNoetherianRing (SmithAlgebra R g) :=
  OreExtension.isNoetherianRing_of_bijective (sigmaY_bijective R)

/-- When `R` is Noetherian, `(LowerBorel R)ᵐᵒᵖ` is left Noetherian (i.e., `LowerBorel R` is right
Noetherian). -/
instance instIsNoetherianRingMulOppositeLowerBorel {R : Type*} [CommRing R] [IsNoetherianRing R] :
    IsNoetherianRing (LowerBorel R)ᵐᵒᵖ := by
  have hRop : IsNoetherianRing R[X]ᵐᵒᵖ :=
    isNoetherianRing_of_ringEquiv R[X] (RingEquiv.toOpposite R[X])
  exact OreExtension.isNoetherianRing_mulOpposite_of_bijective (sigmaX_bijective R)

/-- When `R` is Noetherian, `(SmithAlgebra R g)ᵐᵒᵖ` is left Noetherian (i.e., `SmithAlgebra R g`
is right Noetherian). -/
instance instIsNoetherianRingMulOpposite {R : Type*} [CommRing R] {g : R[X]}
    [IsNoetherianRing R] :
    IsNoetherianRing (SmithAlgebra R g)ᵐᵒᵖ :=
  OreExtension.isNoetherianRing_mulOpposite_of_bijective (sigmaY_bijective R)

end DomainAndNoetherian

end PaperLib.Algebra.SmithAlgebra
