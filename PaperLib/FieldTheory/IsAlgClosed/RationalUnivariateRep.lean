/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.FieldTheory.IsAlgClosed.ZeroDimElimination

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-!
# Rational Univariate Representation (RUR) of Zero-Dimensional Ideals

This module develops Rouillier's Rational Univariate Representation for a zero-dimensional
polynomial ideal `I ⊆ MvPolynomial σ K` over a field `K` of characteristic zero and an
algebraically closed extension `Ω / K`, proved unconditionally under standard Lean axioms:

1. **Monic squarefree part**: `Polynomial.monicSquarefreePart`, preservation under field
   homomorphisms (`Polynomial.monicSquarefreePart_map`) and nonzero scalar multiples
   (`Polynomial.monicSquarefreePart_C_mul`), identity on squarefree monic polynomials, and explicit
   factorization `Polynomial.monicSquarefreePart_eq_prod_roots` over algebraically closed fields of
   characteristic zero.
2. **RUR polynomials and separating-form certification**: `MvPolynomial.rurSquarefreePart`,
   `MvPolynomial.rurTracePoly`, `MvPolynomial.rurDenom`, `MvPolynomial.rurCoord`, equality of the
   monic squarefree parts of the eliminant and multiplication characteristic polynomial
   (`MvPolynomial.monicSquarefreePart_eliminant_eq_rurSquarefreePart`,
   `MvPolynomial.natDegree_monicSquarefreePart_eliminant_eq_natDegree_rurSquarefreePart`), and
   the unconditioned image factorization and degree criterion for separating polynomials
   (`MvPolynomial.map_rurSquarefreePart_eq_prod_image`,
   `MvPolynomial.natDegree_rurSquarefreePart_eq_card_image`,
   `MvPolynomial.injOn_eval_zeroLocus_iff_natDegree_rurSquarefreePart_eq_card`).
3. **Main RUR theorems**: Horner-trace expansion `MvPolynomial.map_rurTracePoly_eq_sum`, isolated
   point evaluation `MvPolynomial.eval_map_rurTracePoly`, non-vanishing denominator
   `MvPolynomial.eval_map_rurDenom_ne_zero`, rational coordinate recovery
   `MvPolynomial.eval_map_rurCoord_div_rurDenom`, bijection `MvPolynomial.rurRootEquivZeroLocus`,
   exact multiplicity matching `MvPolynomial.rootMultiplicity_charpoly_lmul_eq_pointMultiplicity`,
   and formal-derivative denominator identities in the squarefree and radical cases.
4. **Non-vacuity witnesses**: non-radical one-point and two-point ideals in `ℚ[X₀, X₁]` exhibiting
   non-vanishing RUR denominators at multiple roots and separating-degree certification.

## Main definitions

- `Polynomial.monicSquarefreePart`: monic squarefree part `normalize (p / gcd p p')`.
- `MvPolynomial.rurSquarefreePart`, `MvPolynomial.rurTracePoly`, `MvPolynomial.rurDenom`,
  `MvPolynomial.rurCoord`: RUR polynomials of a zero-dimensional ideal.
- `MvPolynomial.rurRootEquivZeroLocus`: RUR bijection between roots of the characteristic
  polynomial of multiplication by a separating polynomial and `zeroLocus Ω I`.

## Main results

- `Polynomial.monicSquarefreePart_eq_prod_roots`: root-set factorization of the monic squarefree
  part over algebraically closed fields of characteristic zero.
- `MvPolynomial.monicSquarefreePart_eliminant_eq_rurSquarefreePart`,
  `MvPolynomial.natDegree_monicSquarefreePart_eliminant_eq_natDegree_rurSquarefreePart`:
  equality of monic squarefree parts of the eliminant and multiplication characteristic polynomial.
- `MvPolynomial.map_rurSquarefreePart_eq_prod_image`,
  `MvPolynomial.natDegree_rurSquarefreePart_eq_card_image`,
  `MvPolynomial.injOn_eval_zeroLocus_iff_natDegree_rurSquarefreePart_eq_card`:
  unconditioned image factorization and separating-form degree criterion.
- `MvPolynomial.map_rurTracePoly_eq_sum`, `MvPolynomial.eval_map_rurDenom_ne_zero`,
  `MvPolynomial.eval_map_rurCoord_div_rurDenom`,
  `MvPolynomial.rootMultiplicity_charpoly_lmul_eq_pointMultiplicity`,
  `MvPolynomial.rurDenom_eq_derivative_of_squarefree`,
  `MvPolynomial.rurDenom_eq_derivative_of_isRadical`: main RUR parametrization theorems.

## References

- F. Rouillier, *Solving Zero-Dimensional Systems Through the Rational Univariate Representation*,
  Appl. Algebra Engrg. Comm. Comput. **9** (1999), no. 5, 433–461, doi:10.1007/s002000050114.
- S. Basu, R. Pollack, and M.-F. Roy, *Algorithms in Real Algebraic Geometry*, 2nd ed., Algorithms
  and Computation in Mathematics **10**, Springer-Verlag, Berlin, 2006, §11.4,
  ISBN 978-3-540-33098-1, doi:10.1007/3-540-33099-2.
- D. A. Cox, J. Little, and D. O'Shea, *Using Algebraic Geometry*, 2nd ed., Graduate Texts in
  Mathematics **185**, Springer, New York, 2005, ISBN 978-0-387-20706-3, doi:10.1007/b138611.
* Jordy Lopez Garcia, Kelly Maluccio, Frank Sottile, Thomas Yahl, *Real solutions to systems of
  polynomial equations in Macaulay2*, arXiv:2208.05576 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

/-! ### 1. Monic Squarefree Part of a Univariate Polynomial -/

namespace Polynomial

section MonicSquarefreePart

variable {K : Type*} [Field K]

/-- The **monic squarefree part** of a univariate polynomial `p : K[X]`, defined as
`normalize (p / EuclideanDomain.gcd p p.derivative)`. -/
def monicSquarefreePart (p : Polynomial K) : Polynomial K :=
  let _ : DecidableEq K := Classical.decEq K
  normalize (p / EuclideanDomain.gcd p p.derivative)

/-- Expression for `monicSquarefreePart p` with an explicit `[DecidableEq K]` instance. -/
theorem monicSquarefreePart_eq [DecidableEq K] (p : Polynomial K) :
    monicSquarefreePart p = normalize (p / EuclideanDomain.gcd p p.derivative) := by
  unfold monicSquarefreePart
  convert rfl

/-- `monicSquarefreePart p` is monic whenever `p ≠ 0`. -/
theorem monicSquarefreePart_monic {p : Polynomial K} (hp : p ≠ 0) :
    (monicSquarefreePart p).Monic := by
  classical
  rw [monicSquarefreePart_eq]
  have hg_dvd := EuclideanDomain.gcd_dvd_left p p.derivative
  have hg_ne : EuclideanDomain.gcd p p.derivative ≠ 0 := fun h ↦ hp (zero_dvd_iff.mp (h ▸ hg_dvd))
  have hdiv_ne : p / EuclideanDomain.gcd p p.derivative ≠ 0 := by
    intro h0
    have hmul := EuclideanDomain.mul_div_cancel' hg_ne hg_dvd
    rw [h0, mul_zero] at hmul
    exact hp hmul.symm
  exact Polynomial.monic_normalize hdiv_ne

/-- `monicSquarefreePart` commutes with field homomorphisms `φ : K →+* Ω`. -/
theorem monicSquarefreePart_map {Ω : Type*} [Field Ω] (φ : K →+* Ω) (p : Polynomial K) :
    (monicSquarefreePart p).map φ = monicSquarefreePart (p.map φ) := by
  classical
  rw [monicSquarefreePart_eq, monicSquarefreePart_eq]
  by_cases hp : p = 0
  · simp [hp]
  · have hg_dvd := EuclideanDomain.gcd_dvd_left p p.derivative
    have hg_ne : EuclideanDomain.gcd p p.derivative ≠ 0 :=
      fun h ↦ hp (zero_dvd_iff.mp (h ▸ hg_dvd))
    let q := p / EuclideanDomain.gcd p p.derivative
    have hq_ne : q ≠ 0 := by
      intro h0
      have hmul := EuclideanDomain.mul_div_cancel' hg_ne hg_dvd
      change EuclideanDomain.gcd p p.derivative * q = p at hmul
      rw [h0, mul_zero] at hmul
      exact hp hmul.symm
    have hmap_q : q.map φ = p.map φ / EuclideanDomain.gcd (p.map φ) (p.map φ).derivative := by
      change (p / EuclideanDomain.gcd p p.derivative).map φ = _
      rw [Polynomial.map_div, Polynomial.derivative_map, Polynomial.gcd_map]
    change (normalize q).map φ = normalize (p.map φ / EuclideanDomain.gcd (p.map φ) _)
    rw [← hmap_q, normalize_apply, normalize_apply,
      Polynomial.coe_normUnit_of_ne_zero hq_ne,
      Polynomial.coe_normUnit_of_ne_zero (Polynomial.map_ne_zero hq_ne),
      Polynomial.map_mul, Polynomial.map_C, map_inv₀, Polynomial.leadingCoeff_map]

/-- Multiplying `p : K[X]` by a nonzero scalar leaves `monicSquarefreePart p` unchanged. -/
theorem monicSquarefreePart_C_mul {c : K} (hc : c ≠ 0) (p : Polynomial K) :
    monicSquarefreePart (Polynomial.C c * p) = monicSquarefreePart p := by
  classical
  by_cases hp : p = 0
  · simp [hp]
  · rw [monicSquarefreePart_eq, monicSquarefreePart_eq]
    let g := EuclideanDomain.gcd p p.derivative
    let g' := EuclideanDomain.gcd (Polynomial.C c * p) (Polynomial.C c * p).derivative
    have hcp_ne : Polynomial.C c * p ≠ 0 := mul_ne_zero (Polynomial.C_ne_zero.mpr hc) hp
    have hg_dvd : g ∣ p := EuclideanDomain.gcd_dvd_left p p.derivative
    have hg_ne : g ≠ 0 := fun h ↦ hp (zero_dvd_iff.mp (h ▸ hg_dvd))
    have hg'_dvd : g' ∣ Polynomial.C c * p := EuclideanDomain.gcd_dvd_left _ _
    have hg'_ne : g' ≠ 0 := fun h ↦ hcp_ne (zero_dvd_iff.mp (h ▸ hg'_dvd))
    have hg_le : g ∣ g' := EuclideanDomain.dvd_gcd
      (dvd_mul_of_dvd_right hg_dvd (Polynomial.C c))
      (by rw [Polynomial.derivative_C_mul]
          exact dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_right p p.derivative) _)
    have hg'_le : g' ∣ g := by
      refine EuclideanDomain.dvd_gcd ?_ ?_
      · have h1 := dvd_mul_of_dvd_right hg'_dvd (Polynomial.C c⁻¹)
        rwa [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hc, map_one, one_mul] at h1
      · have h2 : g' ∣ Polynomial.C c * p.derivative := by
          simpa only [← Polynomial.derivative_C_mul] using
            EuclideanDomain.gcd_dvd_right (Polynomial.C c * p) (Polynomial.C c * p).derivative
        have h2' := dvd_mul_of_dvd_right h2 (Polynomial.C c⁻¹)
        rwa [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hc, map_one, one_mul] at h2'
    obtain ⟨u, hu⟩ := associated_of_dvd_dvd hg'_le hg_le
    obtain ⟨d, hd_u, hd⟩ := Polynomial.isUnit_iff.mp u.isUnit
    have hd0 : d ≠ 0 := hd_u.ne_zero
    have hq_eq : (Polynomial.C c * p) / g' = Polynomial.C (c * d) * (p / g) := by
      apply mul_left_cancel₀ hg'_ne
      rw [EuclideanDomain.mul_div_cancel' hg'_ne hg'_dvd]
      calc Polynomial.C c * p
          = Polynomial.C c * (g * (p / g)) := by rw [EuclideanDomain.mul_div_cancel' hg_ne hg_dvd]
        _ = Polynomial.C c * ((g' * Polynomial.C d) * (p / g)) := by rw [← hu, ← hd]
        _ = g' * (Polynomial.C (c * d) * (p / g)) := by rw [Polynomial.C_mul]; ring
    have hq_ne : p / g ≠ 0 := by
      intro h0
      have hmul := EuclideanDomain.mul_div_cancel' hg_ne hg_dvd
      rw [h0, mul_zero] at hmul
      exact hp hmul.symm
    have hcd0 : c * d ≠ 0 := mul_ne_zero hc hd0
    have hq'_ne : Polynomial.C (c * d) * (p / g) ≠ 0 :=
      mul_ne_zero (Polynomial.C_ne_zero.mpr hcd0) hq_ne
    have hCinv : Polynomial.C ((c * d)⁻¹ * (p / g).leadingCoeff⁻¹) =
        Polynomial.C (c * d)⁻¹ * Polynomial.C (p / g).leadingCoeff⁻¹ := Polynomial.C_mul
    change normalize ((Polynomial.C c * p) / g') = normalize (p / g)
    rw [hq_eq, normalize_apply, normalize_apply,
      Polynomial.coe_normUnit_of_ne_zero hq'_ne, Polynomial.coe_normUnit_of_ne_zero hq_ne,
      Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, mul_inv, hCinv]
    calc Polynomial.C (c * d) * (p / g) *
            (Polynomial.C (c * d)⁻¹ * Polynomial.C (p / g).leadingCoeff⁻¹)
        = (Polynomial.C (c * d) * Polynomial.C (c * d)⁻¹) *
            ((p / g) * Polynomial.C (p / g).leadingCoeff⁻¹) := by ring
      _ = (p / g) * Polynomial.C (p / g).leadingCoeff⁻¹ := by
            rw [← Polynomial.C_mul, mul_inv_cancel₀ hcd0, map_one, one_mul]

/-- If `p : K[X]` is monic and coprime to `p.derivative`, then `monicSquarefreePart p = p`. -/
theorem monicSquarefreePart_eq_self_of_isCoprime {p : Polynomial K} (hmon : p.Monic)
    (hcop : IsCoprime p p.derivative) :
    monicSquarefreePart p = p := by
  classical
  rw [monicSquarefreePart_eq]
  obtain ⟨c, hc_u, hc⟩ := Polynomial.isUnit_iff.mp (EuclideanDomain.gcd_isUnit_iff.mpr hcop)
  have hc0 : c ≠ 0 := hc_u.ne_zero
  rw [← hc, Polynomial.div_C]
  have hne : p * Polynomial.C c⁻¹ ≠ 0 :=
    mul_ne_zero hmon.ne_zero (Polynomial.C_ne_zero.mpr (inv_ne_zero hc0))
  have hlc : (p * Polynomial.C c⁻¹).leadingCoeff = c⁻¹ := by
    rw [Polynomial.leadingCoeff_mul, hmon.leadingCoeff, one_mul, Polynomial.leadingCoeff_C]
  rw [normalize_apply, Polynomial.coe_normUnit_of_ne_zero hne, hlc, inv_inv, mul_assoc,
    ← Polynomial.C_mul, inv_mul_cancel₀ hc0, map_one, mul_one]

/-- Over a characteristic-zero field `K`, a monic squarefree polynomial equals its own
`monicSquarefreePart`. -/
theorem monicSquarefreePart_eq_self_of_squarefree [CharZero K] {p : Polynomial K}
    (hmon : p.Monic) (hsq : Squarefree p) :
    monicSquarefreePart p = p :=
  monicSquarefreePart_eq_self_of_isCoprime hmon (PerfectField.separable_iff_squarefree.mpr hsq)

private lemma monicSquarefreePart_prod_X_sub_C_pow {Ω α : Type*} [Field Ω] [CharZero Ω]
    (s : Finset α) (g : α → Ω) (m : α → ℕ)
    (hinj : Set.InjOn g (s : Set α)) (hm : ∀ z ∈ s, 0 < m z) :
    monicSquarefreePart (∏ z ∈ s, (Polynomial.X - Polynomial.C (g z)) ^ m z) =
      ∏ z ∈ s, (Polynomial.X - Polynomial.C (g z)) := by
  classical
  let P : Polynomial Ω := ∏ z ∈ s, (Polynomial.X - Polynomial.C (g z)) ^ m z
  let Q : Polynomial Ω := ∏ z ∈ s, (Polynomial.X - Polynomial.C (g z))
  let G : Polynomial Ω := ∏ z ∈ s, (Polynomial.X - Polynomial.C (g z)) ^ (m z - 1)
  let H : Polynomial Ω := ∑ z ∈ s,
    Polynomial.C (m z : Ω) * ∏ w ∈ s.erase z, (Polynomial.X - Polynomial.C (g w))
  have hPQG : P = G * Q := by
    simp only [P, G, Q, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun z hz ↦ by rw [← pow_succ, Nat.sub_add_cancel (hm z hz)]
  have hGmon : G.Monic := Polynomial.monic_prod_of_monic _ _ fun z _ ↦
    (Polynomial.monic_X_sub_C _).pow _
  have hQmon : Q.Monic := Polynomial.monic_prod_X_sub_C g s
  have hPderiv : P.derivative = G * H := by
    simp only [P, Polynomial.derivative_prod_finset, H, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    rw [Polynomial.derivative_pow, Polynomial.derivative_X_sub_C, mul_one,
      show G = (Polynomial.X - Polynomial.C (g z)) ^ (m z - 1) *
        ∏ w ∈ s.erase z, (Polynomial.X - Polynomial.C (g w)) ^ (m w - 1) from
        (Finset.mul_prod_erase s (fun w ↦ (Polynomial.X - Polynomial.C (g w)) ^ (m w - 1)) hz).symm]
    have hmul : (∏ w ∈ s.erase z, (Polynomial.X - Polynomial.C (g w)) ^ (m w - 1)) *
        (∏ w ∈ s.erase z, (Polynomial.X - Polynomial.C (g w))) =
        ∏ w ∈ s.erase z, (Polynomial.X - Polynomial.C (g w)) ^ m w := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun w hw ↦ by
        rw [← pow_succ, Nat.sub_add_cancel (hm w (Finset.mem_of_mem_erase hw))]
    rw [← hmul]; ring
  have hcop : IsCoprime Q H := by
    refine IsCoprime.prod_left fun z hz ↦ ?_
    rw [(Polynomial.irreducible_X_sub_C (g z)).coprime_iff_not_dvd,
      Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
    dsimp only [H]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X]
    rw [Finset.sum_eq_single z]
    · exact mul_ne_zero (Nat.cast_ne_zero.mpr (hm z hz).ne') <|
        Finset.prod_ne_zero_iff.mpr fun w hw ↦ sub_ne_zero.mpr fun heq ↦
          (Finset.ne_of_mem_erase hw) (hinj (Finset.mem_of_mem_erase hw) hz heq.symm)
    · intro u _ huz
      rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm huz, hz⟩) (sub_self _), mul_zero]
    · intro h; exact absurd hz h
  rw [monicSquarefreePart_eq]
  have hGdvd : G ∣ EuclideanDomain.gcd P P.derivative :=
    EuclideanDomain.dvd_gcd (hPQG ▸ dvd_mul_right G Q) (hPderiv ▸ dvd_mul_right G H)
  obtain ⟨a, b, hab⟩ := hcop
  have hdvdG : EuclideanDomain.gcd P P.derivative ∣ G := by
    rw [show G = a * P + b * P.derivative by rw [hPderiv, hPQG]; linear_combination G * hab.symm]
    exact dvd_add (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_left P P.derivative) a)
      (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_right P P.derivative) b)
  obtain ⟨u, hu⟩ := associated_of_dvd_dvd hdvdG hGdvd
  obtain ⟨c, hc_u, hc⟩ := Polynomial.isUnit_iff.mp u.isUnit
  have hc0 : c ≠ 0 := hc_u.ne_zero
  have hgcd : EuclideanDomain.gcd P P.derivative = Polynomial.C c⁻¹ * G := by
    have h1 := congrArg (fun x ↦ Polynomial.C c⁻¹ * x) hu
    rw [← hc] at h1
    rw [mul_left_comm, ← Polynomial.C_mul, inv_mul_cancel₀ hc0, map_one, mul_one] at h1
    exact h1
  have hdiv : G * Q / G = Q :=
    mul_left_cancel₀ hGmon.ne_zero
      (EuclideanDomain.mul_div_cancel' hGmon.ne_zero (dvd_mul_right G Q))
  change normalize (P / EuclideanDomain.gcd P P.derivative) = Q
  rw [hgcd, hPQG, Polynomial.div_C_mul, inv_inv, hdiv]
  have hne : Polynomial.C c * Q ≠ 0 := mul_ne_zero (Polynomial.C_ne_zero.mpr hc0) hQmon.ne_zero
  have hlc : (Polynomial.C c * Q).leadingCoeff = c := by
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hQmon.leadingCoeff, mul_one]
  rw [normalize_apply, Polynomial.coe_normUnit_of_ne_zero hne, hlc, mul_comm (Polynomial.C c) Q,
    mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hc0, map_one, mul_one]

/-- **Root-set factorization of `monicSquarefreePart`**: over an algebraically closed field `Ω` of
characteristic zero, the monic squarefree part of any nonzero polynomial `p : Ω[X]` is the product
`∏ r ∈ p.roots.toFinset, (X - C r)` over its distinct roots. -/
theorem monicSquarefreePart_eq_prod_roots {Ω : Type*} [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    [DecidableEq Ω] {p : Polynomial Ω} (hp : p ≠ 0) :
    monicSquarefreePart p = ∏ r ∈ p.roots.toFinset, (Polynomial.X - Polynomial.C r) := by
  have hfac : p = Polynomial.C p.leadingCoeff *
      ∏ r ∈ p.roots.toFinset, (Polynomial.X - Polynomial.C r) ^ p.rootMultiplicity r := by
    conv_lhs => rw [(IsAlgClosed.splits p).eq_prod_roots]
    rw [Finset.prod_multiset_map_count]
    congr 1
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [Polynomial.count_roots]
  conv_lhs => rw [hfac]
  rw [monicSquarefreePart_C_mul (Polynomial.leadingCoeff_ne_zero.mpr hp)]
  exact monicSquarefreePart_prod_X_sub_C_pow p.roots.toFinset id p.rootMultiplicity
    (Set.injOn_id _) fun r hr ↦ (Polynomial.rootMultiplicity_pos hp).mpr
      ((Polynomial.mem_roots hp).mp (Multiset.mem_toFinset.mp hr))

end MonicSquarefreePart

end Polynomial

/-! ### 2. RUR Definitions, Eliminant Comparison, and Separating-Form Certification -/

namespace MvPolynomial

section RURDefs

variable {K σ : Type*} [Field K]

/-- The monic squarefree part of the characteristic polynomial of left multiplication by `f` on
`MvPolynomial σ K ⧸ I`. -/
def rurSquarefreePart (I : Ideal (MvPolynomial σ K)) [FiniteDimensional K (MvPolynomial σ K ⧸ I)]
    (f : MvPolynomial σ K) : Polynomial K :=
  Polynomial.monicSquarefreePart
    (Algebra.lmul K (MvPolynomial σ K ⧸ I) (Ideal.Quotient.mk I f)).charpoly

/-- Definitional expansion of `MvPolynomial.rurSquarefreePart`. -/
theorem rurSquarefreePart_def (I : Ideal (MvPolynomial σ K))
    [FiniteDimensional K (MvPolynomial σ K ⧸ I)] (f : MvPolynomial σ K) :
    rurSquarefreePart I f =
      Polynomial.monicSquarefreePart
        (Algebra.lmul K (MvPolynomial σ K ⧸ I) (Ideal.Quotient.mk I f)).charpoly := by
  rfl

/-- **BPR §11.4 RUR Horner trace polynomial**: for `χbar := rurSquarefreePart I f` of degree `r`,
`rurTracePoly I f h = ∑ m < r, C (∑ k < r - m, χbar.coeff (m + 1 + k) * trace (h * f ^ k)) * X ^ m`.
-/
def rurTracePoly (I : Ideal (MvPolynomial σ K)) [FiniteDimensional K (MvPolynomial σ K ⧸ I)]
    (f h : MvPolynomial σ K) : Polynomial K :=
  let χbar := rurSquarefreePart I f
  ∑ m ∈ Finset.range χbar.natDegree,
    Polynomial.C
      (∑ k ∈ Finset.range (χbar.natDegree - m),
        χbar.coeff (m + 1 + k) *
          Algebra.trace K (MvPolynomial σ K ⧸ I) (Ideal.Quotient.mk I (h * f ^ k))) *
      Polynomial.X ^ m

/-- Definitional expansion of `MvPolynomial.rurTracePoly`. -/
theorem rurTracePoly_def (I : Ideal (MvPolynomial σ K))
    [FiniteDimensional K (MvPolynomial σ K ⧸ I)] (f h : MvPolynomial σ K) :
    rurTracePoly I f h =
      ∑ m ∈ Finset.range (rurSquarefreePart I f).natDegree,
        Polynomial.C
          (∑ k ∈ Finset.range ((rurSquarefreePart I f).natDegree - m),
            (rurSquarefreePart I f).coeff (m + 1 + k) *
              Algebra.trace K (MvPolynomial σ K ⧸ I) (Ideal.Quotient.mk I (h * f ^ k))) *
          Polynomial.X ^ m := by
  rfl

/-- The **RUR denominator** `rurTracePoly I f 1`. -/
def rurDenom (I : Ideal (MvPolynomial σ K)) [FiniteDimensional K (MvPolynomial σ K ⧸ I)]
    (f : MvPolynomial σ K) : Polynomial K :=
  rurTracePoly I f 1

/-- Definitional expansion of `MvPolynomial.rurDenom`. -/
theorem rurDenom_def (I : Ideal (MvPolynomial σ K)) [FiniteDimensional K (MvPolynomial σ K ⧸ I)]
    (f : MvPolynomial σ K) :
    rurDenom I f = rurTracePoly I f 1 := by
  rfl

/-- The `i`-th **RUR coordinate numerator** `rurTracePoly I f (X i)`. -/
def rurCoord (I : Ideal (MvPolynomial σ K)) [FiniteDimensional K (MvPolynomial σ K ⧸ I)]
    (f : MvPolynomial σ K) (i : σ) : Polynomial K :=
  rurTracePoly I f (X i)

/-- Definitional expansion of `MvPolynomial.rurCoord`. -/
theorem rurCoord_def (I : Ideal (MvPolynomial σ K)) [FiniteDimensional K (MvPolynomial σ K ⧸ I)]
    (f : MvPolynomial σ K) (i : σ) :
    rurCoord I f i = rurTracePoly I f (X i) := by
  rfl

end RURDefs

section EliminantSquarefree

variable {K σ : Type*} [Field K] [CharZero K]

/-- Over a characteristic-zero field `K`, the univariate eliminant `eliminant I f` and the
characteristic polynomial of left multiplication by `f` have the same monic squarefree part. -/
theorem monicSquarefreePart_eliminant_eq_rurSquarefreePart (I : Ideal (MvPolynomial σ K))
    [FiniteDimensional K (MvPolynomial σ K ⧸ I)] (f : MvPolynomial σ K) :
    Polynomial.monicSquarefreePart (eliminant I f) = rurSquarefreePart I f := by
  classical
  let Ω := AlgebraicClosure K
  have _ : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  apply Polynomial.map_injective (algebraMap K Ω) (algebraMap K Ω).injective
  have helim_ne : (eliminant I f).map (algebraMap K Ω) ≠ 0 :=
    ((monic_eliminant I f).map (algebraMap K Ω)).ne_zero
  have hchar_ne : ((Algebra.lmul K (MvPolynomial σ K ⧸ I)
      (Ideal.Quotient.mk I f)).charpoly).map (algebraMap K Ω) ≠ 0 :=
    ((LinearMap.charpoly_monic _).map (algebraMap K Ω)).ne_zero
  rw [rurSquarefreePart_def, Polynomial.monicSquarefreePart_map,
    Polynomial.monicSquarefreePart_map,
    Polynomial.monicSquarefreePart_eq_prod_roots helim_ne,
    Polynomial.monicSquarefreePart_eq_prod_roots hchar_ne]
  congr 1
  ext r
  simp only [Multiset.mem_toFinset, Polynomial.mem_roots helim_ne, Polynomial.mem_roots hchar_ne,
    Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def]
  exact (aeval_charpoly_lmul_eq_zero_iff_eliminant I f r).symm

/-- Over a characteristic-zero field `K`, the monic squarefree part of `eliminant I f` has the same
degree as `rurSquarefreePart I f`. -/
theorem natDegree_monicSquarefreePart_eliminant_eq_natDegree_rurSquarefreePart
    (I : Ideal (MvPolynomial σ K)) [FiniteDimensional K (MvPolynomial σ K ⧸ I)]
    (f : MvPolynomial σ K) :
    (Polynomial.monicSquarefreePart (eliminant I f)).natDegree =
      (rurSquarefreePart I f).natDegree :=
  congrArg Polynomial.natDegree (monicSquarefreePart_eliminant_eq_rurSquarefreePart I f)

end EliminantSquarefree

/-! ### 3. Main RUR Theorems -/

section HornerHelpers

private def hornerQuot {R : Type*} [CommRing R] (q : Polynomial R) (a : R) : Polynomial R :=
  ∑ m ∈ Finset.range q.natDegree,
    Polynomial.C (∑ k ∈ Finset.range (q.natDegree - m), q.coeff (m + 1 + k) * a ^ k) *
      Polynomial.X ^ m

private lemma hornerQuot_mul_X_sub_C {R : Type*} [CommRing R] (q : Polynomial R) (a : R) :
    hornerQuot q a * (Polynomial.X - Polynomial.C a) = q - Polynomial.C (q.eval a) := by
  have hswap : hornerQuot q a =
      ∑ j ∈ Finset.range (q.natDegree + 1),
        Polynomial.C (q.coeff j) *
          (∑ m ∈ Finset.range j, Polynomial.X ^ m * Polynomial.C a ^ (j - 1 - m)) := by
    have h1 : hornerQuot q a =
        ∑ m ∈ Finset.range q.natDegree, ∑ k ∈ Finset.range (q.natDegree - m),
          Polynomial.C (q.coeff (m + 1 + k)) * (Polynomial.X ^ m * Polynomial.C a ^ k) := by
      simp only [hornerQuot, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_mul, map_pow]; ring
    rw [h1, Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _, Finset.sum_sigma',
      Finset.sum_sigma']
    refine Finset.sum_nbij' (fun p ↦ ⟨p.1 + 1 + p.2, p.1⟩) (fun p ↦ ⟨p.2, p.1 - 1 - p.2⟩)
      (fun ⟨m, k⟩ h ↦ by simp only [Finset.mem_sigma, Finset.mem_range] at h ⊢; omega)
      (fun ⟨j, m⟩ h ↦ by simp only [Finset.mem_sigma, Finset.mem_range] at h ⊢; omega)
      (fun ⟨m, k⟩ h ↦ by
        simp only [Finset.mem_sigma, Finset.mem_range] at h
        exact Sigma.ext rfl (heq_of_eq (by dsimp only; omega)))
      (fun ⟨j, m⟩ h ↦ by
        simp only [Finset.mem_sigma, Finset.mem_range] at h
        exact Sigma.ext (by dsimp only; omega) (heq_of_eq rfl))
      (fun ⟨m, k⟩ h ↦ by
        simp only [Finset.mem_sigma, Finset.mem_range] at h
        rw [show m + 1 + k - 1 - m = k by omega])
  rw [hswap, Finset.sum_mul]
  have hterm : ∑ j ∈ Finset.range (q.natDegree + 1),
      Polynomial.C (q.coeff j) *
        (∑ m ∈ Finset.range j, Polynomial.X ^ m * Polynomial.C a ^ (j - 1 - m)) *
        (Polynomial.X - Polynomial.C a) =
      ∑ j ∈ Finset.range (q.natDegree + 1),
        (Polynomial.C (q.coeff j) * Polynomial.X ^ j - Polynomial.C (q.coeff j * a ^ j)) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [mul_assoc, geom_sum₂_mul Polynomial.X (Polynomial.C a) j, mul_sub, ← map_pow, ← map_mul]
  rw [hterm, Finset.sum_sub_distrib, ← map_sum, ← Polynomial.as_sum_range_C_mul_X_pow q,
    Polynomial.eval_eq_sum_range]

private lemma hornerQuot_prod_X_sub_C {Ω α : Type*} [Field Ω] [DecidableEq α] (s : Finset α)
    (g : α → Ω) {z : α} (hz : z ∈ s) :
    hornerQuot (∏ w ∈ s, (Polynomial.X - Polynomial.C (g w))) (g z) =
      ∏ w ∈ s.erase z, (Polynomial.X - Polynomial.C (g w)) := by
  have hev : (∏ w ∈ s, (Polynomial.X - Polynomial.C (g w))).eval (g z) = 0 := by
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero hz (by simp)
  have hmul := hornerQuot_mul_X_sub_C (∏ w ∈ s, (Polynomial.X - Polynomial.C (g w))) (g z)
  rw [hev, map_zero, sub_zero] at hmul
  conv_rhs at hmul => rw [← Finset.prod_erase_mul s (fun w ↦ Polynomial.X - Polynomial.C (g w)) hz]
  exact mul_right_cancel₀ (Polynomial.X_sub_C_ne_zero (g z)) hmul

end HornerHelpers

section RURMultiplicity

variable {K Ω σ : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [Finite σ]

/-- **Exact multiplicity matching for a separating polynomial**: for every `z ∈ zeroLocus Ω I`, the
root multiplicity of `eval z (f.map (algebraMap K Ω))` in the characteristic polynomial equals
`pointMultiplicity (I.map (MvPolynomial.map (algebraMap K Ω))) z`. -/
theorem rootMultiplicity_charpoly_lmul_eq_pointMultiplicity (I : Ideal (MvPolynomial σ K))
    [FiniteDimensional K (MvPolynomial σ K ⧸ I)] (f : MvPolynomial σ K)
    (hsep : Set.InjOn (fun z : σ → Ω ↦ eval z (f.map (algebraMap K Ω))) (zeroLocus Ω I))
    {z : σ → Ω} (hz : z ∈ zeroLocus Ω I) :
    (((Algebra.lmul K (MvPolynomial σ K ⧸ I) (Ideal.Quotient.mk I f)).charpoly).map
        (algebraMap K Ω)).rootMultiplicity (eval z (f.map (algebraMap K Ω))) =
      pointMultiplicity (I.map (MvPolynomial.map (algebraMap K Ω))) z := by
  classical
  rw [rootMultiplicity_charpoly_lmul_eq_sum I f (eval z (f.map (algebraMap K Ω)))]
  refine Finset.sum_eq_single z (fun w hw hwz ↦ ?_) (fun hnot ↦ ?_)
  · rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hw
    exact absurd (hsep hw.1 hz hw.2) hwz
  · exact False.elim (hnot (Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr hz, rfl⟩))

end RURMultiplicity

section RURMainTheorem

variable {K Ω σ : Type*} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [Finite σ]

/-- **Unconditioned image factorization of `rurSquarefreePart`**: over `[CharZero K]` and an
algebraically closed extension `Ω / K`, for any polynomial `f` (not necessarily separating),
`rurSquarefreePart I f` factors over `Ω` as the product over the distinct values of `f` on
`zeroLocus Ω I`. -/
theorem map_rurSquarefreePart_eq_prod_image [DecidableEq Ω] (I : Ideal (MvPolynomial σ K))
    [FiniteDimensional K (MvPolynomial σ K ⧸ I)] (f : MvPolynomial σ K) :
    (rurSquarefreePart I f).map (algebraMap K Ω) =
      ∏ α ∈ (finite_zeroLocus_of_finiteDimensional (K := Ω) I).toFinset.image
          (fun z ↦ eval z (f.map (algebraMap K Ω))),
        (Polynomial.X - Polynomial.C α) := by
  have _ : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have hne : ((Algebra.lmul K (MvPolynomial σ K ⧸ I)
      (Ideal.Quotient.mk I f)).charpoly).map (algebraMap K Ω) ≠ 0 :=
    ((LinearMap.charpoly_monic _).map (algebraMap K Ω)).ne_zero
  rw [rurSquarefreePart_def, Polynomial.monicSquarefreePart_map,
    Polynomial.monicSquarefreePart_eq_prod_roots hne]
  congr 1
  ext α
  simp only [Multiset.mem_toFinset, Polynomial.mem_roots hne, Finset.mem_image,
    Set.Finite.mem_toFinset]
  exact isRoot_map_charpoly_lmul_iff I f α

/-- **Degree of `rurSquarefreePart` as image cardinality**: over `[CharZero K]`,
`(rurSquarefreePart I f).natDegree` equals the number of distinct values attained by `f` on
`zeroLocus Ω I`. -/
theorem natDegree_rurSquarefreePart_eq_card_image [DecidableEq Ω] (I : Ideal (MvPolynomial σ K))
    [FiniteDimensional K (MvPolynomial σ K ⧸ I)] (f : MvPolynomial σ K) :
    (rurSquarefreePart I f).natDegree =
      ((finite_zeroLocus_of_finiteDimensional (K := Ω) I).toFinset.image
        (fun z ↦ eval z (f.map (algebraMap K Ω)))).card := by
  have hmon : (rurSquarefreePart I f).Monic :=
    Polynomial.monicSquarefreePart_monic (LinearMap.charpoly_monic _).ne_zero
  rw [← hmon.natDegree_map (algebraMap K Ω), map_rurSquarefreePart_eq_prod_image (Ω := Ω) I f,
    Polynomial.natDegree_prod_of_monic _ _ (fun α _ ↦ Polynomial.monic_X_sub_C α)]
  simp

/-- **Separating-form certification criterion**: over `[CharZero K]`, `f` is injective on
`zeroLocus Ω I` iff `(rurSquarefreePart I f).natDegree` equals the cardinality of `zeroLocus Ω I`.
-/
theorem injOn_eval_zeroLocus_iff_natDegree_rurSquarefreePart_eq_card
    (I : Ideal (MvPolynomial σ K)) [FiniteDimensional K (MvPolynomial σ K ⧸ I)]
    (f : MvPolynomial σ K) :
    Set.InjOn (fun z : σ → Ω ↦ eval z (f.map (algebraMap K Ω))) (zeroLocus Ω I) ↔
      (rurSquarefreePart I f).natDegree =
        (finite_zeroLocus_of_finiteDimensional (K := Ω) I).toFinset.card := by
  classical
  rw [natDegree_rurSquarefreePart_eq_card_image (Ω := Ω) I f, Finset.card_image_iff,
    Set.Finite.coe_toFinset]

/-- Over an algebraically closed extension `Ω / K` (with `CharZero K`), if `f` is separating on
`zeroLocus Ω I`, then `rurSquarefreePart I f` factors over `Ω` as the product of distinct linear
factors `∏ z ∈ zeroLocus Ω I, (X - C (eval z (f.map (algebraMap K Ω))))`. -/
theorem map_rurSquarefreePart_eq_prod (I : Ideal (MvPolynomial σ K))
    [FiniteDimensional K (MvPolynomial σ K ⧸ I)] (f : MvPolynomial σ K)
    (hsep : Set.InjOn (fun z : σ → Ω ↦ eval z (f.map (algebraMap K Ω))) (zeroLocus Ω I)) :
    (rurSquarefreePart I f).map (algebraMap K Ω) =
      ∏ z ∈ (finite_zeroLocus_of_finiteDimensional (K := Ω) I).toFinset,
        (Polynomial.X - Polynomial.C (eval z (f.map (algebraMap K Ω)))) := by
  classical
  rw [map_rurSquarefreePart_eq_prod_image (Ω := Ω) I f]
  exact Finset.prod_image fun z₁ hz₁ z₂ hz₂ heq ↦
    hsep ((Set.Finite.mem_toFinset _).mp hz₁) ((Set.Finite.mem_toFinset _).mp hz₂) heq

/-- **Master RUR polynomial identity**: under `CharZero K` and separating `f` on `zeroLocus Ω I`,
for every `h : MvPolynomial σ K` the Horner trace polynomial `rurTracePoly I f h` expands over `Ω`
as `∑ z ∈ zeroLocus Ω I, C (μ(z) * h(z)) * ∏ w ≠ z, (X - C (f(w)))`. -/
theorem map_rurTracePoly_eq_sum [DecidableEq (σ → Ω)] (I : Ideal (MvPolynomial σ K))
    [FiniteDimensional K (MvPolynomial σ K ⧸ I)] (f h : MvPolynomial σ K)
    (hsep : Set.InjOn (fun z : σ → Ω ↦ eval z (f.map (algebraMap K Ω))) (zeroLocus Ω I)) :
    (rurTracePoly I f h).map (algebraMap K Ω) =
      ∑ z ∈ (finite_zeroLocus_of_finiteDimensional (K := Ω) I).toFinset,
        Polynomial.C ((pointMultiplicity (I.map (MvPolynomial.map (algebraMap K Ω))) z : Ω) *
            eval z (h.map (algebraMap K Ω))) *
          ∏ w ∈ (finite_zeroLocus_of_finiteDimensional (K := Ω) I).toFinset.erase z,
            (Polynomial.X - Polynomial.C (eval w (f.map (algebraMap K Ω)))) := by
  let hfin := finite_zeroLocus_of_finiteDimensional (K := Ω) I
  let IΩ := I.map (MvPolynomial.map (algebraMap K Ω))
  let fΩ := f.map (algebraMap K Ω)
  let hΩ := h.map (algebraMap K Ω)
  let χbar := rurSquarefreePart I f
  let χbarΩ := χbar.map (algebraMap K Ω)
  have hχbarΩ : χbarΩ = ∏ w ∈ hfin.toFinset, (Polynomial.X - Polynomial.C (eval w fΩ)) :=
    map_rurSquarefreePart_eq_prod I f hsep
  have hdeg : χbarΩ.natDegree = χbar.natDegree :=
    (Polynomial.monicSquarefreePart_monic (LinearMap.charpoly_monic _).ne_zero).natDegree_map
      (algebraMap K Ω)
  rw [rurTracePoly_def, Polynomial.map_sum]
  have hmap_term : ∀ m ∈ Finset.range χbar.natDegree,
      (Polynomial.C (∑ k ∈ Finset.range (χbar.natDegree - m),
          χbar.coeff (m + 1 + k) *
            Algebra.trace K (MvPolynomial σ K ⧸ I) (Ideal.Quotient.mk I (h * f ^ k))) *
        Polynomial.X ^ m).map (algebraMap K Ω) =
      ∑ z ∈ hfin.toFinset,
        Polynomial.C ((pointMultiplicity IΩ z : Ω) * eval z hΩ) *
          (Polynomial.C (∑ k ∈ Finset.range (χbarΩ.natDegree - m),
              χbarΩ.coeff (m + 1 + k) * (eval z fΩ) ^ k) * Polynomial.X ^ m) := by
    intro m _
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, map_sum, hdeg]
    have htr : ∀ k : ℕ,
        algebraMap K Ω (χbar.coeff (m + 1 + k) *
          Algebra.trace K (MvPolynomial σ K ⧸ I) (Ideal.Quotient.mk I (h * f ^ k))) =
        ∑ z ∈ hfin.toFinset,
          ((pointMultiplicity IΩ z : Ω) * eval z hΩ) *
            (χbarΩ.coeff (m + 1 + k) * (eval z fΩ) ^ k) := fun k ↦ by
      rw [map_mul, algebraMap_trace_lmul_eq_sum (Ω := Ω) I (h * f ^ k), Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      simp only [χbarΩ, Polynomial.coeff_map, map_mul, map_pow, fΩ, hΩ, IΩ]; ring
    rw [Finset.sum_congr rfl fun k _ ↦ htr k, Finset.sum_comm, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [← Finset.mul_sum, map_mul, mul_assoc]
  rw [Finset.sum_congr rfl hmap_term, Finset.sum_comm]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  rw [← Finset.mul_sum, ← hdeg]
  congr 1
  change hornerQuot χbarΩ (eval z fΩ) = _
  rw [hχbarΩ]
  exact hornerQuot_prod_X_sub_C hfin.toFinset (fun w ↦ eval w fΩ) hz

/-- Evaluating `(rurTracePoly I f h).map (algebraMap K Ω)` at `eval z (f.map (algebraMap K Ω))`
for `z ∈ zeroLocus Ω I` isolates the `z`-th summand. -/
theorem eval_map_rurTracePoly [DecidableEq (σ → Ω)] (I : Ideal (MvPolynomial σ K))
    [FiniteDimensional K (MvPolynomial σ K ⧸ I)] (f h : MvPolynomial σ K)
    (hsep : Set.InjOn (fun z : σ → Ω ↦ eval z (f.map (algebraMap K Ω))) (zeroLocus Ω I))
    {z : σ → Ω} (hz : z ∈ zeroLocus Ω I) :
    ((rurTracePoly I f h).map (algebraMap K Ω)).eval (eval z (f.map (algebraMap K Ω))) =
      (pointMultiplicity (I.map (MvPolynomial.map (algebraMap K Ω))) z : Ω) *
        eval z (h.map (algebraMap K Ω)) *
        ∏ w ∈ (finite_zeroLocus_of_finiteDimensional (K := Ω) I).toFinset.erase z,
          (eval z (f.map (algebraMap K Ω)) - eval w (f.map (algebraMap K Ω))) := by
  let hfin := finite_zeroLocus_of_finiteDimensional (K := Ω) I
  rw [map_rurTracePoly_eq_sum I f h hsep, ← Polynomial.coe_evalRingHom, map_sum]
  rw [Finset.sum_eq_single z]
  · simp [Polynomial.eval_prod]
  · intro u _ huz
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_prod]
    have hz_er : z ∈ hfin.toFinset.erase u :=
      Finset.mem_erase.mpr ⟨Ne.symm huz, hfin.mem_toFinset.mpr hz⟩
    rw [Finset.prod_eq_zero hz_er (by simp), mul_zero]
  · intro hnot; exact absurd (hfin.mem_toFinset.mpr hz) hnot

/-- **RUR non-vanishing denominator**: every root `t : Ω` of the characteristic polynomial of left
multiplication by a separating polynomial `f` satisfies `eval t ((rurDenom I f).map _) ≠ 0`. -/
theorem eval_map_rurDenom_ne_zero (I : Ideal (MvPolynomial σ K))
    [FiniteDimensional K (MvPolynomial σ K ⧸ I)] (f : MvPolynomial σ K)
    (hsep : Set.InjOn (fun z : σ → Ω ↦ eval z (f.map (algebraMap K Ω))) (zeroLocus Ω I))
    {t : Ω}
    (ht : Polynomial.aeval t
      (Algebra.lmul K (MvPolynomial σ K ⧸ I) (Ideal.Quotient.mk I f)).charpoly = 0) :
    ((rurDenom I f).map (algebraMap K Ω)).eval t ≠ 0 := by
  classical
  have _ : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have hroot : (((Algebra.lmul K (MvPolynomial σ K ⧸ I) (Ideal.Quotient.mk I f)).charpoly).map
      (algebraMap K Ω)).IsRoot t := by
    rwa [Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def]
  obtain ⟨z, hz, rfl⟩ := (isRoot_map_charpoly_lmul_iff I f t).mp hroot
  have _ : FiniteDimensional Ω (MvPolynomial σ Ω ⧸ I.map (MvPolynomial.map (algebraMap K Ω))) :=
    finiteDimensional_quotient_map_algebraMap I
  rw [rurDenom_def, eval_map_rurTracePoly I f 1 hsep hz, map_one, map_one, mul_one]
  refine mul_ne_zero
    (Nat.cast_ne_zero.mpr
      (pointMultiplicity_pos_of_mem _ (by simpa [zeroLocus_map_algebraMap] using hz)).ne') ?_
  refine Finset.prod_ne_zero_iff.mpr fun w hw ↦ sub_ne_zero.mpr fun heq ↦ ?_
  exact (Finset.ne_of_mem_erase hw)
    (hsep ((Set.Finite.mem_toFinset _).mp (Finset.mem_of_mem_erase hw)) hz heq.symm)

/-- **RUR coordinate recovery**: evaluating `rurCoord I f i / rurDenom I f` at
`eval z (f.map (algebraMap K Ω))` recovers `z i` for every `z ∈ zeroLocus Ω I`. -/
theorem eval_map_rurCoord_div_rurDenom (I : Ideal (MvPolynomial σ K))
    [FiniteDimensional K (MvPolynomial σ K ⧸ I)] (f : MvPolynomial σ K)
    (hsep : Set.InjOn (fun z : σ → Ω ↦ eval z (f.map (algebraMap K Ω))) (zeroLocus Ω I))
    {z : σ → Ω} (hz : z ∈ zeroLocus Ω I) (i : σ) :
    ((rurCoord I f i).map (algebraMap K Ω)).eval (eval z (f.map (algebraMap K Ω))) /
        ((rurDenom I f).map (algebraMap K Ω)).eval (eval z (f.map (algebraMap K Ω))) =
      z i := by
  classical
  have ht : Polynomial.aeval (eval z (f.map (algebraMap K Ω)))
      (Algebra.lmul K (MvPolynomial σ K ⧸ I) (Ideal.Quotient.mk I f)).charpoly = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, ← Polynomial.IsRoot.def,
      isRoot_map_charpoly_lmul_iff]
    exact ⟨z, hz, rfl⟩
  rw [div_eq_iff (eval_map_rurDenom_ne_zero I f hsep ht), rurCoord_def, rurDenom_def,
    eval_map_rurTracePoly I f (X i) hsep hz, eval_map_rurTracePoly I f 1 hsep hz]
  simp only [map_X, eval_X, map_one]
  ring

private lemma rur_exists_point_of_isRoot (I : Ideal (MvPolynomial σ K))
    [FiniteDimensional K (MvPolynomial σ K ⧸ I)] (f : MvPolynomial σ K)
    (hsep : Set.InjOn (fun z : σ → Ω ↦ eval z (f.map (algebraMap K Ω))) (zeroLocus Ω I))
    {t : Ω}
    (ht : Polynomial.aeval t
      (LinearMap.mul K (MvPolynomial σ K ⧸ I) (Ideal.Quotient.mk I f)).charpoly = 0) :
    ∃ z ∈ zeroLocus Ω I,
      eval z (f.map (algebraMap K Ω)) = t ∧
        (fun i ↦ ((rurCoord I f i).map (algebraMap K Ω)).eval t /
          ((rurDenom I f).map (algebraMap K Ω)).eval t) = z := by
  have hroot : (((Algebra.lmul K (MvPolynomial σ K ⧸ I) (Ideal.Quotient.mk I f)).charpoly).map
      (algebraMap K Ω)).IsRoot t := by
    simpa [Polynomial.IsRoot, Polynomial.eval_map, Polynomial.aeval_def] using ht
  obtain ⟨z, hz, htz⟩ := (isRoot_map_charpoly_lmul_iff I f t).mp hroot
  exact ⟨z, hz, htz, funext fun i ↦ htz ▸ eval_map_rurCoord_div_rurDenom I f hsep hz i⟩

/-- **RUR Main Theorem (bijection)**: for a zero-dimensional ideal `I ⊆ MvPolynomial σ K` over a
characteristic-zero field `K` and a separating polynomial `f` on `zeroLocus Ω I`, the rational map
`t ↦ (fun i ↦ eval t (rurCoord I f i) / eval t (rurDenom I f))` restricts to a bijection between
the `Ω`-roots of `(LinearMap.mul K (MvPolynomial σ K ⧸ I) (mk I f)).charpoly` and `zeroLocus Ω I`,
with inverse `z ↦ eval z (f.map (algebraMap K Ω))`. -/
def rurRootEquivZeroLocus (I : Ideal (MvPolynomial σ K))
    [FiniteDimensional K (MvPolynomial σ K ⧸ I)] (f : MvPolynomial σ K)
    (hsep : Set.InjOn (fun z : σ → Ω ↦ eval z (f.map (algebraMap K Ω))) (zeroLocus Ω I)) :
    {t : Ω // Polynomial.aeval t
        (LinearMap.mul K (MvPolynomial σ K ⧸ I) (Ideal.Quotient.mk I f)).charpoly = 0} ≃
      zeroLocus Ω I where
  toFun t :=
    ⟨fun i ↦ ((rurCoord I f i).map (algebraMap K Ω)).eval t.val /
        ((rurDenom I f).map (algebraMap K Ω)).eval t.val, by
      obtain ⟨z, hz, _, heq⟩ := rur_exists_point_of_isRoot I f hsep t.property
      rwa [heq]⟩
  invFun z :=
    ⟨eval z.val (f.map (algebraMap K Ω)), by
      change Polynomial.aeval (eval z.val (f.map (algebraMap K Ω)))
        (Algebra.lmul K (MvPolynomial σ K ⧸ I) (Ideal.Quotient.mk I f)).charpoly = 0
      rw [Polynomial.aeval_def, ← Polynomial.eval_map, ← Polynomial.IsRoot.def,
        isRoot_map_charpoly_lmul_iff]
      exact ⟨z.val, z.property, rfl⟩⟩
  left_inv t := by
    apply Subtype.ext
    obtain ⟨z, _, htz, heq⟩ := rur_exists_point_of_isRoot I f hsep t.property
    dsimp only
    rw [heq, htz]
  right_inv z := Subtype.ext <| funext fun i ↦ eval_map_rurCoord_div_rurDenom I f hsep z.property i

/-- Coordinate formula for `rurRootEquivZeroLocus`. -/
@[simp]
theorem rurRootEquivZeroLocus_apply (I : Ideal (MvPolynomial σ K))
    [FiniteDimensional K (MvPolynomial σ K ⧸ I)] (f : MvPolynomial σ K)
    (hsep : Set.InjOn (fun z : σ → Ω ↦ eval z (f.map (algebraMap K Ω))) (zeroLocus Ω I))
    (t : {t : Ω // Polynomial.aeval t
      (LinearMap.mul K (MvPolynomial σ K ⧸ I) (Ideal.Quotient.mk I f)).charpoly = 0}) (i : σ) :
    (rurRootEquivZeroLocus I f hsep t : σ → Ω) i =
      ((rurCoord I f i).map (algebraMap K Ω)).eval t.val /
        ((rurDenom I f).map (algebraMap K Ω)).eval t.val := by
  rfl

/-- Inverse formula for `rurRootEquivZeroLocus`. -/
@[simp]
theorem rurRootEquivZeroLocus_symm_apply (I : Ideal (MvPolynomial σ K))
    [FiniteDimensional K (MvPolynomial σ K ⧸ I)] (f : MvPolynomial σ K)
    (hsep : Set.InjOn (fun z : σ → Ω ↦ eval z (f.map (algebraMap K Ω))) (zeroLocus Ω I))
    (z : zeroLocus Ω I) :
    ((rurRootEquivZeroLocus I f hsep).symm z : Ω) = eval z.val (f.map (algebraMap K Ω)) := by
  rfl

private lemma rurDenom_eq_derivative_of_forall_pointMultiplicity_eq_one
    (I : Ideal (MvPolynomial σ K)) [FiniteDimensional K (MvPolynomial σ K ⧸ I)]
    (f : MvPolynomial σ K)
    (hsep : Set.InjOn (fun z : σ → Ω ↦ eval z (f.map (algebraMap K Ω))) (zeroLocus Ω I))
    (hmult : ∀ z ∈ zeroLocus Ω I,
      pointMultiplicity (I.map (MvPolynomial.map (algebraMap K Ω))) z = 1) :
    rurDenom I f =
      (Algebra.lmul K (MvPolynomial σ K ⧸ I) (Ideal.Quotient.mk I f)).charpoly.derivative := by
  classical
  let hfin := finite_zeroLocus_of_finiteDimensional (K := Ω) I
  apply Polynomial.map_injective (algebraMap K Ω) (algebraMap K Ω).injective
  rw [rurDenom_def, map_rurTracePoly_eq_sum (Ω := Ω) I f 1 hsep, ← Polynomial.derivative_map,
    charpoly_lmul_eq_prod (Ω := Ω) I f]
  have hprod_eq : ∏ z ∈ hfin.toFinset,
      (Polynomial.X - Polynomial.C (eval z (f.map (algebraMap K Ω)))) ^
        pointMultiplicity (I.map (MvPolynomial.map (algebraMap K Ω))) z =
      ∏ z ∈ hfin.toFinset, (Polynomial.X - Polynomial.C (eval z (f.map (algebraMap K Ω)))) :=
    Finset.prod_congr rfl fun z hz ↦ by rw [hmult z (hfin.mem_toFinset.mp hz), pow_one]
  rw [hprod_eq, Polynomial.derivative_prod_finset]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  rw [hmult z (hfin.mem_toFinset.mp hz), Nat.cast_one, map_one, map_one, mul_one, map_one, one_mul,
    Polynomial.derivative_X_sub_C, mul_one]

/-- **Squarefree RUR denominator**: when the characteristic polynomial of left multiplication by a
separating polynomial `f` is squarefree, `rurDenom I f` equals its formal derivative. -/
theorem rurDenom_eq_derivative_of_squarefree (I : Ideal (MvPolynomial σ K))
    [FiniteDimensional K (MvPolynomial σ K ⧸ I)] (f : MvPolynomial σ K)
    (hsep : Set.InjOn (fun z : σ → Ω ↦ eval z (f.map (algebraMap K Ω))) (zeroLocus Ω I))
    (hsq : Squarefree
      (Algebra.lmul K (MvPolynomial σ K ⧸ I) (Ideal.Quotient.mk I f)).charpoly) :
    rurDenom I f =
      (Algebra.lmul K (MvPolynomial σ K ⧸ I) (Ideal.Quotient.mk I f)).charpoly.derivative := by
  have _ : FiniteDimensional Ω (MvPolynomial σ Ω ⧸ I.map (MvPolynomial.map (algebraMap K Ω))) :=
    finiteDimensional_quotient_map_algebraMap I
  refine rurDenom_eq_derivative_of_forall_pointMultiplicity_eq_one (Ω := Ω) I f hsep fun z hz ↦ ?_
  have hle : (((Algebra.lmul K (MvPolynomial σ K ⧸ I) (Ideal.Quotient.mk I f)).charpoly).map
      (algebraMap K Ω)).rootMultiplicity (eval z (f.map (algebraMap K Ω))) ≤ 1 :=
    Polynomial.rootMultiplicity_le_one_of_separable
      ((PerfectField.separable_iff_squarefree.mpr hsq).map) _
  rw [rootMultiplicity_charpoly_lmul_eq_pointMultiplicity I f hsep hz] at hle
  have hpos := pointMultiplicity_pos_of_mem (I.map (MvPolynomial.map (algebraMap K Ω)))
    (by simpa [zeroLocus_map_algebraMap] using hz)
  omega

/-- **Radical RUR denominator**: when `I ⊆ MvPolynomial σ K` is a radical zero-dimensional ideal
over a characteristic-zero field `K` and `f` is separating on `zeroLocus Ω I`, `rurDenom I f`
equals the formal derivative of the characteristic polynomial of left multiplication by `f`. -/
theorem rurDenom_eq_derivative_of_isRadical (I : Ideal (MvPolynomial σ K))
    [FiniteDimensional K (MvPolynomial σ K ⧸ I)] (hI : I.IsRadical) (f : MvPolynomial σ K)
    (hsep : Set.InjOn (fun z : σ → Ω ↦ eval z (f.map (algebraMap K Ω))) (zeroLocus Ω I)) :
    rurDenom I f =
      (Algebra.lmul K (MvPolynomial σ K ⧸ I) (Ideal.Quotient.mk I f)).charpoly.derivative :=
  rurDenom_eq_derivative_of_forall_pointMultiplicity_eq_one (Ω := Ω) I f hsep
    fun _ hz ↦ pointMultiplicity_eq_one_of_isRadical I hI hz

end RURMainTheorem

/-! ### 4. Concrete Non-Vacuity Witnesses -/

section Witnesses

private def fin2TriangularQuotientEquiv (p b : Polynomial ℚ) :
    let I : Ideal (MvPolynomial (Fin 2) ℚ) :=
      Ideal.span {Polynomial.aeval (X (0 : Fin 2)) p, X 1 - Polynomial.aeval (X 0) b}
    (MvPolynomial (Fin 2) ℚ ⧸ I) ≃ₐ[ℚ] AdjoinRoot p := by
  intro I
  let r := AdjoinRoot.root p
  let Φ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] AdjoinRoot p := aeval ![r, Polynomial.aeval r b]
  have hcompΦ : Φ.comp (Polynomial.aeval (X (0 : Fin 2))) = Polynomial.aeval r := by
    apply Polynomial.algHom_ext; simp [Φ]
  have hIΦ : ∀ q ∈ I, Φ q = 0 := fun q hq ↦ (Ideal.span_le.mpr (by
    rintro g (rfl | rfl)
    · rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      change (Φ.comp (Polynomial.aeval (X (0 : Fin 2)))) p = 0
      rw [hcompΦ, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    · rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub]
      change Φ (X 1) - (Φ.comp (Polynomial.aeval (X (0 : Fin 2)))) b = 0
      rw [hcompΦ]; simp [Φ]) : I ≤ RingHom.ker Φ.toRingHom) hq
  let φ : (MvPolynomial (Fin 2) ℚ ⧸ I) →ₐ[ℚ] AdjoinRoot p := Ideal.Quotient.liftₐ I Φ hIΦ
  have hφ_mk : ∀ q : MvPolynomial (Fin 2) ℚ, φ (Ideal.Quotient.mk I q) = Φ q := fun _ ↦ rfl
  have hcompQ : (Ideal.Quotient.mkₐ ℚ I).comp (Polynomial.aeval (X (0 : Fin 2))) =
      Polynomial.aeval (Ideal.Quotient.mk I (X 0)) := by apply Polynomial.algHom_ext; simp
  have hpI : Polynomial.aeval (Ideal.Quotient.mk I (X (0 : Fin 2))) p = 0 := by
    rw [← hcompQ, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_insert _ _)
  let ψ : AdjoinRoot p →ₐ[ℚ] (MvPolynomial (Fin 2) ℚ ⧸ I) :=
    AdjoinRoot.liftAlgHom p (Algebra.ofId ℚ _) (Ideal.Quotient.mk I (X 0))
      (by simpa [Polynomial.aeval_def] using hpI)
  have hX1 : Ideal.Quotient.mk I (X 1) = Polynomial.aeval (Ideal.Quotient.mk I (X 0)) b := by
    have h0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp) :
      X 1 - Polynomial.aeval (X (0 : Fin 2)) b ∈ I)
    rw [map_sub, sub_eq_zero] at h0
    simpa only [← hcompQ, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] using h0
  refine AlgEquiv.ofAlgHom φ ψ (by
    apply AdjoinRoot.algHom_ext
    change φ (ψ r) = r
    rw [show ψ r = Ideal.Quotient.mk I (X 0) from AdjoinRoot.liftAlgHom_root _ _ _ _, hφ_mk]
    simp [Φ, r]) ?_
  apply Ideal.Quotient.algHom_ext; ext i; fin_cases i
  · change ψ (φ (Ideal.Quotient.mk I (X 0))) = Ideal.Quotient.mk I (X 0)
    rw [hφ_mk, show Φ (X 0) = r by simp [Φ, r]]
    exact AdjoinRoot.liftAlgHom_root _ _ _ _
  · have hcompψ : ψ.comp (Polynomial.aeval r) =
        Polynomial.aeval (Ideal.Quotient.mk I (X (0 : Fin 2))) := by
      apply Polynomial.algHom_ext
      simp [ψ, r]
    change ψ (φ (Ideal.Quotient.mk I (X 1))) = Ideal.Quotient.mk I (X 1)
    rw [hφ_mk, show Φ (X 1) = Polynomial.aeval r b by simp [Φ], hX1]
    exact AlgHom.congr_fun hcompψ b

private lemma fin2TriangularQuotientEquiv_mk_X_zero (p b : Polynomial ℚ) :
    fin2TriangularQuotientEquiv p b (Ideal.Quotient.mk _ (X (0 : Fin 2))) = AdjoinRoot.root p := by
  unfold fin2TriangularQuotientEquiv
  change aeval ![AdjoinRoot.root p, Polynomial.aeval (AdjoinRoot.root p) b] (X (0 : Fin 2)) =
    AdjoinRoot.root p
  simp

private lemma charpoly_lmul_adjoinRoot_root {p : Polynomial ℚ} (hpmon : p.Monic) :
    let _ : FiniteDimensional ℚ (AdjoinRoot p) := (AdjoinRoot.powerBasis hpmon.ne_zero).finite
    (Algebra.lmul ℚ (AdjoinRoot p) (AdjoinRoot.root p)).charpoly = p := by
  intro hfd
  have hroot_min : minpoly ℚ (AdjoinRoot.root p) = p := by
    rw [AdjoinRoot.minpoly_root hpmon.ne_zero, hpmon.leadingCoeff, inv_one, map_one, mul_one]
  have hdvd : p ∣ (Algebra.lmul ℚ (AdjoinRoot p) (AdjoinRoot.root p)).charpoly := by
    have h0 : Polynomial.aeval (AdjoinRoot.root p)
        (Algebra.lmul ℚ (AdjoinRoot p) (AdjoinRoot.root p)).charpoly = 0 := by
      have hch := congrArg (fun T : Module.End ℚ (AdjoinRoot p) ↦ T 1)
        (LinearMap.aeval_self_charpoly (Algebra.lmul ℚ (AdjoinRoot p) (AdjoinRoot.root p)))
      have heq : (Algebra.lmul ℚ (AdjoinRoot p)).comp (Polynomial.aeval (AdjoinRoot.root p)) =
          Polynomial.aeval (Algebra.lmul ℚ (AdjoinRoot p) (AdjoinRoot.root p)) := by
        apply Polynomial.algHom_ext; simp
      rw [← heq, AlgHom.comp_apply] at hch
      simpa using hch
    have hdvd_min := minpoly.dvd ℚ (AdjoinRoot.root p) h0
    rwa [hroot_min] at hdvd_min
  obtain ⟨q, hq⟩ := hdvd
  have hch_mon : (Algebra.lmul ℚ (AdjoinRoot p) (AdjoinRoot.root p)).charpoly.Monic :=
    LinearMap.charpoly_monic _
  have hq_ne : q ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hq; exact hch_mon.ne_zero hq
  have hdeg : (Algebra.lmul ℚ (AdjoinRoot p) (AdjoinRoot.root p)).charpoly.natDegree =
      p.natDegree := by
    rw [LinearMap.charpoly_natDegree, (AdjoinRoot.powerBasis hpmon.ne_zero).finrank,
      AdjoinRoot.powerBasis_dim]
  have hq_deg : q.natDegree = 0 := by
    rw [hq, Polynomial.natDegree_mul hpmon.ne_zero hq_ne] at hdeg
    omega
  have hq_lc : q.leadingCoeff = 1 := by
    have hlc := congrArg Polynomial.leadingCoeff hq
    rw [hch_mon.leadingCoeff, Polynomial.leadingCoeff_mul, hpmon.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  have hq_one : q = 1 := by
    have hq0 : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hq_deg
    have hc0 : q.coeff 0 = 1 := by
      rw [← hq_lc, Polynomial.leadingCoeff, hq_deg]
    rw [hq0, hc0, map_one]
  rw [hq, hq_one, mul_one]

/-- **Non-radical single-point RUR witness over `ℚ[X₀, X₁]`**: `I = (X₀ ^ 2, X₁ - 1)` is
non-radical of `ℚ`-dimension `2` with unique point `![0, 1]` of multiplicity `2`, squarefree part
`rurSquarefreePart I (X 0) = X`, constant RUR denominator `2` (non-vanishing at the double root
`0`), and coordinate numerators `0` and `2`. -/
theorem rat_fin2_nonRadical_rur_witness (Ω : Type*) [Field Ω] [Algebra ℚ Ω] [IsAlgClosed Ω] :
    let I : Ideal (MvPolynomial (Fin 2) ℚ) := Ideal.span {X 0 ^ 2, X 1 - 1}
    let _ : FiniteDimensional ℚ (MvPolynomial (Fin 2) ℚ ⧸ I) := by
      have hI : I = Ideal.span {Polynomial.aeval (X (0 : Fin 2)) (Polynomial.X ^ 2 : Polynomial ℚ),
          X 1 - Polynomial.aeval (X 0) (1 : Polynomial ℚ)} := by simp [I]
      have _ : FiniteDimensional ℚ (AdjoinRoot (Polynomial.X ^ 2 : Polynomial ℚ)) :=
        (AdjoinRoot.powerBasis (pow_ne_zero 2 Polynomial.X_ne_zero)).finite
      exact Module.Finite.equiv
        (((Ideal.quotientEquivAlgOfEq ℚ hI).trans (fin2TriangularQuotientEquiv _ 1)).symm
          |>.toLinearEquiv)
    rurSquarefreePart I (X 0) = Polynomial.X ∧
      rurDenom I (X 0) = 2 ∧
      rurCoord I (X 0) 0 = 0 ∧
      rurCoord I (X 0) 1 = 2 ∧
      ((rurDenom I (X 0)).map (algebraMap ℚ Ω)).eval 0 ≠ 0 := by
  intro I hfd
  have _ : CharZero Ω := charZero_of_injective_algebraMap (algebraMap ℚ Ω).injective
  let p : Polynomial ℚ := Polynomial.X ^ 2
  have hp : p ≠ 0 := pow_ne_zero 2 Polynomial.X_ne_zero
  have hI : I = Ideal.span {Polynomial.aeval (X (0 : Fin 2)) p,
      X 1 - Polynomial.aeval (X 0) (1 : Polynomial ℚ)} := by simp [I, p]
  let e : (MvPolynomial (Fin 2) ℚ ⧸ I) ≃ₐ[ℚ] AdjoinRoot p :=
    (Ideal.quotientEquivAlgOfEq ℚ hI).trans (fin2TriangularQuotientEquiv p 1)
  have hfin : Module.finrank ℚ (MvPolynomial (Fin 2) ℚ ⧸ I) = 2 := by
    rw [e.toLinearEquiv.finrank_eq, (AdjoinRoot.powerBasis hp).finrank,
      AdjoinRoot.powerBasis_dim, Polynomial.natDegree_X_pow]
  have hZ : zeroLocus Ω I = {![(0 : Ω), 1]} := by
    ext x
    simp only [I, zeroLocus_span, Set.mem_ofPred_eq, Set.mem_singleton_iff,
      Set.mem_insert_iff, forall_eq_or_imp, forall_eq, map_pow, aeval_X, map_sub, map_one,
      sq_eq_zero_iff, sub_eq_zero]
    exact ⟨fun ⟨h0, h1⟩ ↦ funext fun i ↦ by fin_cases i <;> simp [h0, h1],
      fun hx ↦ by subst hx; simp⟩
  have hsep : Set.InjOn (fun z : Fin 2 → Ω ↦ eval z ((X 0 : MvPolynomial (Fin 2) ℚ).map
      (algebraMap ℚ Ω))) (zeroLocus Ω I) := by rw [hZ]; exact Set.injOn_singleton _ _
  have hset : (finite_zeroLocus_of_finiteDimensional (K := Ω) I).toFinset = {![(0 : Ω), 1]} := by
    ext x; simp [hZ]
  have hmult : pointMultiplicity (I.map (MvPolynomial.map (algebraMap ℚ Ω))) ![(0 : Ω), 1] = 2 := by
    have _ : FiniteDimensional Ω (MvPolynomial (Fin 2) Ω ⧸
        I.map (MvPolynomial.map (algebraMap ℚ Ω))) := finiteDimensional_quotient_map_algebraMap I
    have hsum := sum_pointMultiplicity_eq_finrank (I.map (MvPolynomial.map (algebraMap ℚ Ω)))
    rw [finrank_quotient_map_algebraMap, hfin] at hsum
    have hsetΩ : (finite_zeroLocus_of_finiteDimensional (K := Ω)
        (I.map (MvPolynomial.map (algebraMap ℚ Ω)))).toFinset = {![(0 : Ω), 1]} := by
      ext x; simp [hZ]
    rw [hsetΩ, Finset.sum_singleton] at hsum
    exact hsum
  have hsq : rurSquarefreePart I (X 0) = Polynomial.X := by
    apply Polynomial.map_injective (algebraMap ℚ Ω) (algebraMap ℚ Ω).injective
    rw [map_rurSquarefreePart_eq_prod (Ω := Ω) I (X 0) hsep, hset]
    simp
  have hden : rurDenom I (X 0) = 2 := by
    apply Polynomial.map_injective (algebraMap ℚ Ω) (algebraMap ℚ Ω).injective
    classical
    rw [rurDenom_def, map_rurTracePoly_eq_sum (Ω := Ω) I (X 0) 1 hsep, hset]
    simp [hmult]
  have hc0 : rurCoord I (X 0) 0 = 0 := by
    apply Polynomial.map_injective (algebraMap ℚ Ω) (algebraMap ℚ Ω).injective
    classical
    rw [rurCoord_def, map_rurTracePoly_eq_sum (Ω := Ω) I (X 0) (X 0) hsep, hset]
    simp [hmult]
  have hc1 : rurCoord I (X 0) 1 = 2 := by
    apply Polynomial.map_injective (algebraMap ℚ Ω) (algebraMap ℚ Ω).injective
    classical
    rw [rurCoord_def, map_rurTracePoly_eq_sum (Ω := Ω) I (X 0) (X 1) hsep, hset]
    simp [hmult]
  exact ⟨hsq, hden, hc0, hc1, by rw [hden]; simp⟩

/-- **Non-radical two-point RUR witness over `ℚ[X₀, X₁]`**:
`J = (X₀ ^ 2 * (X₀ - 1), X₁ - (X₀ + 1))` has `ℚ`-dimension `3`, two distinct points `![0, 1]`
(multiplicity `2`) and `![1, 2]` (multiplicity `1`), separating linear form `X₀` certified by
`(rurSquarefreePart J (X 0)).natDegree = 2`, and non-vanishing RUR denominator at both roots. -/
theorem rat_fin2_twoPoint_nonRadical_rur_witness (Ω : Type*) [Field Ω] [Algebra ℚ Ω]
    [IsAlgClosed Ω] :
    let J : Ideal (MvPolynomial (Fin 2) ℚ) := Ideal.span {X 0 ^ 2 * (X 0 - 1), X 1 - (X 0 + 1)}
    let _ : FiniteDimensional ℚ (MvPolynomial (Fin 2) ℚ ⧸ J) := by
      let p : Polynomial ℚ := Polynomial.X ^ 2 * (Polynomial.X - Polynomial.C 1)
      have hp : p ≠ 0 :=
        mul_ne_zero (pow_ne_zero 2 Polynomial.X_ne_zero) (Polynomial.X_sub_C_ne_zero 1)
      have hJ : J = Ideal.span {Polynomial.aeval (X (0 : Fin 2)) p,
          X 1 - Polynomial.aeval (X 0) (Polynomial.X + 1 : Polynomial ℚ)} := by simp [J, p]
      have _ : FiniteDimensional ℚ (AdjoinRoot p) := (AdjoinRoot.powerBasis hp).finite
      exact Module.Finite.equiv
        (((Ideal.quotientEquivAlgOfEq ℚ hJ).trans
          (fin2TriangularQuotientEquiv p (Polynomial.X + 1))).symm.toLinearEquiv)
    Module.finrank ℚ (MvPolynomial (Fin 2) ℚ ⧸ J) = 3 ∧
      zeroLocus Ω J = {![(0 : Ω), 1], ![(1 : Ω), 2]} ∧
      pointMultiplicity (J.map (MvPolynomial.map (algebraMap ℚ Ω))) ![(0 : Ω), 1] = 2 ∧
      pointMultiplicity (J.map (MvPolynomial.map (algebraMap ℚ Ω))) ![(1 : Ω), 2] = 1 ∧
      Set.InjOn (fun z : Fin 2 → Ω ↦ eval z ((X 0 : MvPolynomial (Fin 2) ℚ).map
        (algebraMap ℚ Ω))) (zeroLocus Ω J) ∧
      (rurSquarefreePart J (X 0)).natDegree = 2 ∧
      ((rurDenom J (X 0)).map (algebraMap ℚ Ω)).eval 0 ≠ 0 ∧
      ((rurDenom J (X 0)).map (algebraMap ℚ Ω)).eval 1 ≠ 0 := by
  intro J hfd
  let p : Polynomial ℚ := Polynomial.X ^ 2 * (Polynomial.X - Polynomial.C 1)
  have hpmon : p.Monic := (Polynomial.monic_X_pow 2).mul (Polynomial.monic_X_sub_C 1)
  have hp : p ≠ 0 := hpmon.ne_zero
  have _ : FiniteDimensional ℚ (AdjoinRoot p) := (AdjoinRoot.powerBasis hp).finite
  have hpdeg : p.natDegree = 3 := by
    change (Polynomial.X ^ 2 * (Polynomial.X - Polynomial.C (1 : ℚ))).natDegree = 3
    rw [Polynomial.natDegree_mul (pow_ne_zero 2 Polynomial.X_ne_zero)
      (Polynomial.X_sub_C_ne_zero 1), Polynomial.natDegree_X_pow, Polynomial.natDegree_X_sub_C]
  have hJ : J = Ideal.span {Polynomial.aeval (X (0 : Fin 2)) p,
      X 1 - Polynomial.aeval (X 0) (Polynomial.X + 1 : Polynomial ℚ)} := by simp [J, p]
  let e : (MvPolynomial (Fin 2) ℚ ⧸ J) ≃ₐ[ℚ] AdjoinRoot p :=
    (Ideal.quotientEquivAlgOfEq ℚ hJ).trans (fin2TriangularQuotientEquiv p (Polynomial.X + 1))
  have hfin : Module.finrank ℚ (MvPolynomial (Fin 2) ℚ ⧸ J) = 3 := by
    rw [e.toLinearEquiv.finrank_eq, (AdjoinRoot.powerBasis hp).finrank,
      AdjoinRoot.powerBasis_dim, hpdeg]
  have hZ : zeroLocus Ω J = {![(0 : Ω), 1], ![(1 : Ω), 2]} := by
    ext x
    simp only [J, zeroLocus_span, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      forall_eq_or_imp, forall_eq, map_mul, map_pow, map_sub, map_add, aeval_X, map_one,
      mul_eq_zero, sq_eq_zero_iff, sub_eq_zero]
    constructor
    · rintro ⟨h0 | h1, hx1⟩
      · left; ext i; fin_cases i <;> simp [h0, hx1]
      · right; ext i; fin_cases i <;> simp [h1, hx1]; norm_num
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, by simp⟩
      · exact ⟨Or.inr rfl, by simp; norm_num⟩
  have hsep : Set.InjOn (fun z : Fin 2 → Ω ↦ eval z ((X 0 : MvPolynomial (Fin 2) ℚ).map
      (algebraMap ℚ Ω))) (zeroLocus Ω J) := by
    intro z₁ hz₁ z₂ hz₂ heq
    rw [hZ, Set.mem_insert_iff, Set.mem_singleton_iff] at hz₁ hz₂
    simp only [map_X, eval_X] at heq
    rcases hz₁ with rfl | rfl <;> rcases hz₂ with rfl | rfl <;> simp at heq ⊢
  have hchar : (Algebra.lmul ℚ (MvPolynomial (Fin 2) ℚ ⧸ J) (Ideal.Quotient.mk J (X 0))).charpoly =
      p := by
    have hconj : e.toLinearEquiv.conj
        (Algebra.lmul ℚ (MvPolynomial (Fin 2) ℚ ⧸ J) (Ideal.Quotient.mk J (X 0))) =
        Algebra.lmul ℚ (AdjoinRoot p) (AdjoinRoot.root p) := by
      refine LinearMap.ext fun y ↦ ?_
      obtain ⟨x, rfl⟩ := e.surjective y
      change e (Ideal.Quotient.mk J (X 0) * e.symm (e x)) = AdjoinRoot.root p * e x
      rw [e.symm_apply_apply, map_mul]
      congr 1
      simp only [e, AlgEquiv.trans_apply, Ideal.quotientEquivAlgOfEq_mk,
        fin2TriangularQuotientEquiv_mk_X_zero]
    rw [← e.toLinearEquiv.charpoly_conj, hconj]
    exact charpoly_lmul_adjoinRoot_root hpmon
  have hchar_map : ((Algebra.lmul ℚ (MvPolynomial (Fin 2) ℚ ⧸ J)
      (Ideal.Quotient.mk J (X 0))).charpoly).map (algebraMap ℚ Ω) =
      Polynomial.X ^ 2 * (Polynomial.X - Polynomial.C (1 : Ω)) := by rw [hchar]; simp [p]
  have hm0 : pointMultiplicity (J.map (MvPolynomial.map (algebraMap ℚ Ω))) ![(0 : Ω), 1] = 2 := by
    have hrm := rootMultiplicity_charpoly_lmul_eq_pointMultiplicity (Ω := Ω) J (X 0) hsep
      (z := ![(0 : Ω), 1]) (by rw [hZ]; simp)
    rw [hchar_map] at hrm
    simp only [map_X, eval_X, Matrix.cons_val_zero] at hrm
    rw [← hrm, Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 2 Polynomial.X_ne_zero)
      (Polynomial.X_sub_C_ne_zero 1)),
      show (Polynomial.X ^ 2 : Polynomial Ω).rootMultiplicity 0 = 2 by
        simpa using Polynomial.rootMultiplicity_X_sub_C_pow (0 : Ω) 2,
      Polynomial.rootMultiplicity_eq_zero (by simp)]
  have hm1 : pointMultiplicity (J.map (MvPolynomial.map (algebraMap ℚ Ω))) ![(1 : Ω), 2] = 1 := by
    have hrm := rootMultiplicity_charpoly_lmul_eq_pointMultiplicity (Ω := Ω) J (X 0) hsep
      (z := ![(1 : Ω), 2]) (by rw [hZ]; simp)
    rw [hchar_map] at hrm
    simp only [map_X, eval_X, Matrix.cons_val_zero] at hrm
    rw [← hrm, Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 2 Polynomial.X_ne_zero)
      (Polynomial.X_sub_C_ne_zero 1)),
      Polynomial.rootMultiplicity_eq_zero (by simp), Polynomial.rootMultiplicity_X_sub_C_self]
  have hdeg_sq : (rurSquarefreePart J (X 0)).natDegree = 2 := by
    classical
    rw [(injOn_eval_zeroLocus_iff_natDegree_rurSquarefreePart_eq_card (Ω := Ω) J (X 0)).mp hsep]
    have hsetJ : (finite_zeroLocus_of_finiteDimensional (K := Ω) J).toFinset =
        {![(0 : Ω), 1], ![(1 : Ω), 2]} := by ext x; simp [hZ]
    rw [hsetJ, Finset.card_pair]
    intro heq
    have h0 := congrFun heq 0
    simp at h0
  exact ⟨hfin, hZ, hm0, hm1, hsep, hdeg_sq,
    eval_map_rurDenom_ne_zero J (X 0) hsep (by rw [hchar]; simp [p]),
    eval_map_rurDenom_ne_zero J (X 0) hsep (by rw [hchar]; simp [p])⟩

end Witnesses

end MvPolynomial

end
