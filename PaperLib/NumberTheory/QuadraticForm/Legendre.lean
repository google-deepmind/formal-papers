/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.Basic

import PaperLib.NumberTheory.QuadraticForm.Meyer
import TauCeti.Data.ZMod.Divisibility
import TauCeti.NumberTheory.LocalField.QuadraticForm.OddResidue.Padic
import TauCeti.NumberTheory.QuadraticForm.Global.ProductFormula

/-!
# Legendre's Ternary Quadratic Theorem

This module proves **Legendre's Ternary Quadratic Theorem** for diagonal ternary quadratic equations
$a X^2 + b Y^2 + c Z^2 = 0$ over $\mathbb{Z}$ and $\mathbb{Q}$ when $a b c$ is nonzero and
squarefree, together with squarefree/coprimality helpers, denominator clearing to
`QuadraticMap.weightedSumSquares`, and explicit isotropic and anisotropic witnesses. All results
are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The sufficiency proof combines ternary Hasse–Minkowski isotropy over $\mathbb{Q}$
(`QuadraticForm.not_anisotropic_of_isLocallyIsotropic_ternary_rat`) with a Hilbert-symbol argument:
the sign condition yields isotropy at the real place $\infty$ (hence $(-a b, -a c)_{\infty} = 1$),
the squarefree and modular square hypotheses yield $(-a b, -a c)_p = 1$ at every odd prime $p$ via
Legendre symbols and `TauCeti.hilbertSymbol_neg_self_mul`, and Hilbert's product formula over
$\mathbb{Q}$ (`TauCeti.finprod_hilbertSymbol_padic_mul_hilbertSymbol_real_eq_one`) forces
$(-a b, -a c)_2 = 1$ at the dyadic place without casework modulo $8$.

## Main results

* `Int.isCoprime_of_squarefree_mul`, `Int.ne_zero_of_squarefree_mul_ternary`,
  `Int.squarefree_of_squarefree_mul_ternary`, `Int.pairwise_isCoprime_of_squarefree_mul_ternary`:
  nonzeroness, individual squarefreeness, and pairwise coprimality from `Squarefree (a * b * c)`.
* `Int.exists_nontrivial_diagTernary_eq_zero_iff_rat`: denominator-clearing equivalence between
  nontrivial integer zeros of $a X^2 + b Y^2 + c Z^2 = 0$ and isotropy of
  `QuadraticMap.weightedSumSquares ℚ ![(a : ℚ), (b : ℚ), (c : ℚ)]`.
* `Int.exists_nontrivial_diagTernary_eq_zero_iff`: **Legendre's Ternary Quadratic Theorem** over
  $\mathbb{Z}$.
* `QuadraticForm.not_anisotropic_weightedSumSquares_ternary_int_iff`: **Legendre's Ternary
  Quadratic Theorem** for diagonal ternary forms over $\mathbb{Q}$ with squarefree product.
* `Int.not_exists_nontrivial_diagTernary_eq_zero_one_one_neg_six`,
  `QuadraticForm.anisotropic_weightedSumSquares_one_one_neg_six`,
  `Int.exists_nontrivial_diagTernary_eq_zero_one_one_neg_two`,
  `QuadraticForm.not_anisotropic_weightedSumSquares_one_one_neg_two`,
  `Int.exists_nontrivial_diagTernary_eq_zero_one_two_neg_three`,
  `QuadraticForm.not_anisotropic_weightedSumSquares_one_two_neg_three`,
  `Int.not_exists_nontrivial_diagTernary_eq_zero_one_one_one`,
  `QuadraticForm.anisotropic_weightedSumSquares_one_one_one`:
  concrete anisotropic and isotropic ternary witnesses.

## References

* J.-P. Serre, *A Course in Arithmetic* / *Local Fields*, Graduate Texts in Mathematics 7 / 67,
  Springer, 1973 / 1979, `doi:10.1007/978-1-4757-5673-9`.
* K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*, 2nd ed., Graduate
  Texts in Mathematics 84, Springer, 1990, Ch. 17, `doi:10.1007/978-1-4757-2103-4`.
* G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, 6th ed., Oxford
  University Press, 2008, `doi:10.1093/oso/9780199219858.001.0001`.
* T. Y. Lam, *Introduction to Quadratic Forms over Fields*, Graduate Studies in Mathematics 67,
  American Mathematical Society, 2004, `doi:10.1090/gsm/067`.
* Ashish Gupta, Sugata Mandal, *Constant rank subspaces of alternating bilinear forms from
  Galois Theory*, arXiv:2310.03340 (2023) (source licensed under CC BY 4.0).

## Tags

quadratic forms, Legendre's theorem, ternary forms, Hilbert symbol, Hasse–Minkowski
-/

public section

open IsDedekindDomain NumberField QuadraticMap TauCeti

section SquarefreeHelpers

namespace Int

/-- Two integers whose product is squarefree are coprime. -/
theorem isCoprime_of_squarefree_mul {a b : ℤ} (h : Squarefree (a * b)) : IsCoprime a b :=
  (IsRelPrime.of_squarefree_mul h).isCoprime

/-- If `a * b * c` is squarefree in `ℤ`, then `a`, `b`, and `c` are all nonzero. -/
theorem ne_zero_of_squarefree_mul_ternary {a b c : ℤ} (h : Squarefree (a * b * c)) :
    a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 := by
  have hne : a * b * c ≠ 0 := h.ne_zero
  rw [mul_assoc, mul_ne_zero_iff, mul_ne_zero_iff] at hne
  exact ⟨hne.1, hne.2.1, hne.2.2⟩

/-- If `a * b * c` is squarefree in `ℤ`, then `a`, `b`, and `c` are individually squarefree. -/
theorem squarefree_of_squarefree_mul_ternary {a b c : ℤ} (h : Squarefree (a * b * c)) :
    Squarefree a ∧ Squarefree b ∧ Squarefree c := by
  have hab : Squarefree (a * b) := h.of_mul_left
  exact ⟨hab.of_mul_left, hab.of_mul_right, h.of_mul_right⟩

/-- If `a * b * c` is squarefree in `ℤ`, then `a`, `b`, and `c` are pairwise coprime. -/
theorem pairwise_isCoprime_of_squarefree_mul_ternary {a b c : ℤ} (h : Squarefree (a * b * c)) :
    IsCoprime a b ∧ IsCoprime a c ∧ IsCoprime b c := by
  have h1 : Squarefree (a * b) := h.of_mul_left
  have h2 : Squarefree (a * c) := (by rw [mul_right_comm] at h; exact h.of_mul_left)
  have h3 : Squarefree (b * c) := (by rw [mul_assoc] at h; exact h.of_mul_right)
  exact ⟨isCoprime_of_squarefree_mul h1, isCoprime_of_squarefree_mul h2,
    isCoprime_of_squarefree_mul h3⟩

end Int

end SquarefreeHelpers

section DenominatorClearing

namespace Int

private lemma clear_denom_mul_cast (r : ℚ) (c D : ℤ) (hc : D = (r.den : ℤ) * c) :
    ((r.num * c : ℤ) : ℚ) = (D : ℚ) * r := by
  have hm := (Rat.mul_den_eq_num r).symm
  subst hc
  push_cast
  rw [hm]
  ring

/-- Clearing denominators identifies nontrivial integer solutions of `a X² + b Y² + c Z² = 0` with
isotropy of the rational diagonal form `weightedSumSquares ℚ ![(a : ℚ), (b : ℚ), (c : ℚ)]`. -/
theorem exists_nontrivial_diagTernary_eq_zero_iff_rat (a b c : ℤ) :
    (∃ X Y Z : ℤ, (X ≠ 0 ∨ Y ≠ 0 ∨ Z ≠ 0) ∧ a * X ^ 2 + b * Y ^ 2 + c * Z ^ 2 = 0) ↔
      ¬ (weightedSumSquares ℚ ![(a : ℚ), (b : ℚ), (c : ℚ)]).Anisotropic := by
  rw [not_anisotropic_iff_exists]
  constructor
  · rintro ⟨X, Y, Z, hne, heq⟩
    refine ⟨![(X : ℚ), (Y : ℚ), (Z : ℚ)], fun hv ↦ ?_, ?_⟩
    · rcases hne with h | h | h
      · exact h (Int.cast_eq_zero.mp (congrFun hv 0))
      · exact h (Int.cast_eq_zero.mp (congrFun hv 1))
      · exact h (Int.cast_eq_zero.mp (congrFun hv 2))
    · rw [weightedSumSquares_apply, Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, smul_eq_mul]
      have heqQ : ((a * X ^ 2 + b * Y ^ 2 + c * Z ^ 2 : ℤ) : ℚ) = 0 := by exact_mod_cast heq
      push_cast at heqQ
      linarith
  · rintro ⟨v, hv_ne, hv_eq⟩
    let d₀ : ℤ := (v 0).den
    let d₁ : ℤ := (v 1).den
    let d₂ : ℤ := (v 2).den
    let D : ℤ := d₀ * d₁ * d₂
    have hd₀ : 0 < d₀ := Int.natCast_pos.mpr (v 0).den_pos
    have hd₁ : 0 < d₁ := Int.natCast_pos.mpr (v 1).den_pos
    have hd₂ : 0 < d₂ := Int.natCast_pos.mpr (v 2).den_pos
    have hD_ne : (D : ℚ) ≠ 0 := by exact_mod_cast (mul_pos (mul_pos hd₀ hd₁) hd₂).ne'
    let X : ℤ := (v 0).num * (d₁ * d₂)
    let Y : ℤ := (v 1).num * (d₀ * d₂)
    let Z : ℤ := (v 2).num * (d₀ * d₁)
    have hX : (X : ℚ) = (D : ℚ) * v 0 :=
      clear_denom_mul_cast (v 0) (d₁ * d₂) D (by dsimp [D, d₀, d₁, d₂]; ring)
    have hY : (Y : ℚ) = (D : ℚ) * v 1 :=
      clear_denom_mul_cast (v 1) (d₀ * d₂) D (by dsimp [D, d₀, d₁, d₂]; ring)
    have hZ : (Z : ℚ) = (D : ℚ) * v 2 :=
      clear_denom_mul_cast (v 2) (d₀ * d₁) D (by dsimp [D, d₀, d₁, d₂]; ring)
    refine ⟨X, Y, Z, ?_, Int.cast_injective (α := ℚ) ?_⟩
    · by_contra hzero
      simp only [not_or, not_ne_iff] at hzero
      apply hv_ne
      ext i
      fin_cases i
      · exact (mul_eq_zero.mp (by simpa [hzero.1] using hX.symm)).resolve_left hD_ne
      · exact (mul_eq_zero.mp (by simpa [hzero.2.1] using hY.symm)).resolve_left hD_ne
      · exact (mul_eq_zero.mp (by simpa [hzero.2.2] using hZ.symm)).resolve_left hD_ne
    · rw [weightedSumSquares_apply, Fin.sum_univ_three] at hv_eq
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, smul_eq_mul] at hv_eq
      push_cast
      rw [hX, hY, hZ]
      have hscale : (a : ℚ) * ((D : ℚ) * v 0) ^ 2 + (b : ℚ) * ((D : ℚ) * v 1) ^ 2 +
          (c : ℚ) * ((D : ℚ) * v 2) ^ 2 = (D : ℚ) ^ 2 *
          ((a : ℚ) * (v 0 * v 0) + (b : ℚ) * (v 1 * v 1) + (c : ℚ) * (v 2 * v 2)) := by ring
      rw [hscale, hv_eq, mul_zero]

end Int

end DenominatorClearing

section NecessityHelpers

namespace Int

private lemma exists_primitive_diagTernary_eq_zero {a b c X Y Z : ℤ}
    (hne : X ≠ 0 ∨ Y ≠ 0 ∨ Z ≠ 0) (heq : a * X ^ 2 + b * Y ^ 2 + c * Z ^ 2 = 0) :
    ∃ X' Y' Z' : ℤ,
      (∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ∣ X' ∧ (p : ℤ) ∣ Y' ∧ (p : ℤ) ∣ Z')) ∧
      a * X' ^ 2 + b * Y' ^ 2 + c * Z' ^ 2 = 0 := by
  let g : ℕ := Nat.gcd X.natAbs (Nat.gcd Y.natAbs Z.natAbs)
  have hg_pos : 0 < g := by
    by_contra hg0
    have hg_eq : g = 0 := by omega
    rw [Nat.gcd_eq_zero_iff, Nat.gcd_eq_zero_iff, Int.natAbs_eq_zero, Int.natAbs_eq_zero,
      Int.natAbs_eq_zero] at hg_eq
    rcases hne with h | h | h
    · exact h hg_eq.1
    · exact h hg_eq.2.1
    · exact h hg_eq.2.2
  have hgX : (g : ℤ) ∣ X := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  have hgY : (g : ℤ) ∣ Y :=
    Int.natCast_dvd.mpr ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _))
  have hgZ : (g : ℤ) ∣ Z :=
    Int.natCast_dvd.mpr ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _))
  let X' : ℤ := X / (g : ℤ)
  let Y' : ℤ := Y / (g : ℤ)
  let Z' : ℤ := Z / (g : ℤ)
  have hX' : (g : ℤ) * X' = X := Int.mul_ediv_cancel' hgX
  have hY' : (g : ℤ) * Y' = Y := Int.mul_ediv_cancel' hgY
  have hZ' : (g : ℤ) * Z' = Z := Int.mul_ediv_cancel' hgZ
  refine ⟨X', Y', Z', fun p hp ⟨hpX, hpY, hpZ⟩ ↦ ?_, ?_⟩
  · have hgpX : g * p ∣ X.natAbs := Int.natCast_dvd.mp (by
      push_cast; rw [← hX']; exact mul_dvd_mul_left (g : ℤ) hpX)
    have hgpY : g * p ∣ Y.natAbs := Int.natCast_dvd.mp (by
      push_cast; rw [← hY']; exact mul_dvd_mul_left (g : ℤ) hpY)
    have hgpZ : g * p ∣ Z.natAbs := Int.natCast_dvd.mp (by
      push_cast; rw [← hZ']; exact mul_dvd_mul_left (g : ℤ) hpZ)
    obtain ⟨k, hk⟩ := Nat.dvd_gcd hgpX (Nat.dvd_gcd hgpY hgpZ)
    have h1 : g * 1 = g * (p * k) := by rw [mul_one]; linarith
    exact hp.not_dvd_one ⟨k, Nat.eq_of_mul_eq_mul_left hg_pos h1⟩
  · have hsq : (g : ℤ) ^ 2 * (a * X' ^ 2 + b * Y' ^ 2 + c * Z' ^ 2) = 0 := by
      calc (g : ℤ) ^ 2 * (a * X' ^ 2 + b * Y' ^ 2 + c * Z' ^ 2)
          = a * ((g : ℤ) * X') ^ 2 + b * ((g : ℤ) * Y') ^ 2 + c * ((g : ℤ) * Z') ^ 2 := by ring
        _ = a * X ^ 2 + b * Y ^ 2 + c * Z ^ 2 := by rw [hX', hY', hZ']
        _ = 0 := heq
    exact (mul_eq_zero.mp hsq).resolve_left (pow_ne_zero 2 (Int.natCast_ne_zero.mpr hg_pos.ne'))

private lemma not_dvd_of_isCoprime_of_dvd {p : ℕ} (hp : p.Prime) {a b : ℤ} (hab : IsCoprime a b)
    (hpa : (p : ℤ) ∣ a) : ¬ (p : ℤ) ∣ b := by
  intro hpb
  have hunit : IsUnit (p : ℤ) := hab.isUnit_of_dvd' hpa hpb
  exact hp.ne_one (by simpa using Int.isUnit_iff_natAbs_eq.mp hunit)

private lemma isSquare_neg_mul_zmod_of_diagTernary_eq_zero {a b c X Y Z : ℤ}
    (ha : Squarefree a) (hab : IsCoprime a b)
    (hcop : ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ∣ X ∧ (p : ℤ) ∣ Y ∧ (p : ℤ) ∣ Z))
    (heq : a * X ^ 2 + b * Y ^ 2 + c * Z ^ 2 = 0) :
    IsSquare (-(b * c) : ZMod a.natAbs) := by
  have ha0 : a ≠ 0 := ha.ne_zero
  have hana : a.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr ha0
  have hsq_abs : Squarefree a.natAbs := Int.squarefree_natAbs.mpr ha
  let e := ZMod.equivPi a.natAbs hana
  have hp_sq (p : a.natAbs.primeFactors) : IsSquare ((-(b * c) : ℤ) : ZMod p.val) := by
    have hp : p.val.Prime := Nat.prime_of_mem_primeFactors p.property
    have : Fact p.val.Prime := ⟨hp⟩
    have hpa : (p.val : ℤ) ∣ a := Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors p.property)
    have hpb : ¬ (p.val : ℤ) ∣ b := not_dvd_of_isCoprime_of_dvd hp hab hpa
    have ha_mod : (a : ZMod p.val) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd a p.val).mpr hpa
    have hb_mod : (b : ZMod p.val) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd b p.val).mp hpb
    have hZ_mod : (Z : ZMod p.val) ≠ 0 := by
      intro hZ0
      have hpZ : (p.val : ℤ) ∣ Z := (ZMod.intCast_zmod_eq_zero_iff_dvd Z p.val).mp hZ0
      have hcast := congrArg (fun t : ℤ ↦ (t : ZMod p.val)) heq
      push_cast at hcast
      rw [ha_mod, hZ0] at hcast
      have hby : (b : ZMod p.val) * (Y : ZMod p.val) ^ 2 = 0 := by simpa using hcast
      have hY0 : (Y : ZMod p.val) = 0 :=
        sq_eq_zero_iff.mp ((mul_eq_zero.mp hby).resolve_left hb_mod)
      have hpY : (p.val : ℤ) ∣ Y := (ZMod.intCast_zmod_eq_zero_iff_dvd Y p.val).mp hY0
      have hpY2 : (p.val : ℤ) * (p.val : ℤ) ∣ Y ^ 2 := by simpa [pow_two] using mul_dvd_mul hpY hpY
      have hpZ2 : (p.val : ℤ) * (p.val : ℤ) ∣ Z ^ 2 := by simpa [pow_two] using mul_dvd_mul hpZ hpZ
      have hpp : (p.val : ℤ) * (p.val : ℤ) ∣ a * X ^ 2 := by
        have haX : a * X ^ 2 = -(b * Y ^ 2 + c * Z ^ 2) := by linarith
        rw [haX]
        exact dvd_neg.mpr (dvd_add (dvd_mul_of_dvd_right hpY2) (dvd_mul_of_dvd_right hpZ2))
      have hpX2 : (p.val : ℤ) ∣ X ^ 2 := ha.dvd_of_squarefree_of_mul_dvd_mul_right hpp
      have hpX : (p.val : ℤ) ∣ X := (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hpX2
      exact hcop p.val hp ⟨hpX, hpY, hpZ⟩
    have hcast := congrArg (fun t : ℤ ↦ (t : ZMod p.val)) heq
    push_cast at hcast
    rw [ha_mod, zero_mul, zero_add] at hcast
    refine ⟨(b : ZMod p.val) * (Y : ZMod p.val) * (Z : ZMod p.val)⁻¹, ?_⟩
    push_cast
    have _ : (Z : ZMod p.val) ^ 2 ≠ 0 := pow_ne_zero 2 hZ_mod
    field_simp
    linear_combination -hcast
  have hcomp (p : a.natAbs.primeFactors) :
      IsSquare (e ((-(b * c) : ℤ) : ZMod a.natAbs) p) := by
    have hp : p.val.Prime := Nat.prime_of_mem_primeFactors p.property
    have hpa_nat : p.val ∣ a.natAbs := Nat.dvd_of_mem_primeFactors p.property
    have hfac : a.natAbs.factorization p.val = 1 :=
      Nat.factorization_eq_one_of_squarefree hsq_abs hp hpa_nat
    let φ : ZMod (p.val ^ a.natAbs.factorization p.val) ≃+* ZMod p.val :=
      ZMod.ringEquivCongr (by rw [hfac, pow_one])
    rw [ZMod.equivPi_apply, map_intCast]
    obtain ⟨s, hs⟩ := hp_sq p
    refine ⟨φ.symm s, ?_⟩
    rw [← map_mul, ← hs, ← map_intCast φ, φ.symm_apply_apply]
  choose r hr using hcomp
  refine ⟨e.symm r, e.injective ?_⟩
  ext p
  rw [map_mul, e.apply_symm_apply, Pi.mul_apply, ← hr p]
  push_cast
  rfl

end Int

end NecessityHelpers

section SufficiencyHelpers

namespace QuadraticForm

private lemma not_anisotropic_weightedSumSquares_ternary_iff_hilbertSymbol
    {F : Type*} [Field F] [Invertible (2 : F)] (φ : ℚ →+* F)
    {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    ¬ (weightedSumSquares F (fun i ↦ φ (![(a : ℚ), (b : ℚ), (c : ℚ)] i))).Anisotropic ↔
      TauCeti.hilbertSymbol
        (Units.map φ.toMonoidHom (Units.mk0 (-(a * b : ℤ) : ℚ) (by
          exact_mod_cast neg_ne_zero.mpr (mul_ne_zero ha hb))))
        (Units.map φ.toMonoidHom (Units.mk0 (-(a * c : ℤ) : ℚ) (by
          exact_mod_cast neg_ne_zero.mpr (mul_ne_zero ha hc)))) = 1 := by
  have haq : (a : ℚ) ≠ 0 := by exact_mod_cast ha
  have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  have hcq : (c : ℚ) ≠ 0 := by exact_mod_cast hc
  have hfa : φ (a : ℚ) ≠ 0 := (map_ne_zero φ).mpr haq
  have hfb : φ (b : ℚ) ≠ 0 := (map_ne_zero φ).mpr hbq
  have hfc : φ (c : ℚ) ≠ 0 := (map_ne_zero φ).mpr hcq
  let α : Fˣ := Units.mk0 (-(φ (b : ℚ) / φ (a : ℚ))) (neg_ne_zero.mpr (div_ne_zero hfb hfa))
  let β : Fˣ := Units.mk0 (-(φ (c : ℚ) / φ (a : ℚ))) (neg_ne_zero.mpr (div_ne_zero hfc hfa))
  have hform : weightedSumSquares F (fun i ↦ φ (![(a : ℚ), (b : ℚ), (c : ℚ)] i)) =
      φ (a : ℚ) • weightedSumSquares F ![1, -(α : F), -(β : F)] := by
    ext x
    simp only [weightedSumSquares_apply, Fin.sum_univ_three, _root_.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, α, β, Units.val_mk0, neg_neg]
    field_simp [hfa]
  have hsmul : ¬ (φ (a : ℚ) • weightedSumSquares F ![1, -(α : F), -(β : F)]).Anisotropic ↔
      ¬ (weightedSumSquares F ![1, -(α : F), -(β : F)]).Anisotropic := by
    refine not_congr ⟨fun h x hx ↦ h x (by simp [hx]), fun h x hx ↦ h x ?_⟩
    simp only [_root_.smul_apply, smul_eq_mul, mul_eq_zero] at hx
    exact hx.resolve_left hfa
  rw [hform, hsmul, ← TauCeti.hilbertSymbol_eq_one_iff_not_anisotropic_weightedSumSquares α β]
  let ua : Fˣ := Units.mk0 (φ (a : ℚ)) hfa
  have hα : Units.map φ.toMonoidHom (Units.mk0 (-(a * b : ℤ) : ℚ) (by
      exact_mod_cast neg_ne_zero.mpr (mul_ne_zero ha hb))) = α * ua ^ 2 := by
    ext
    simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, Units.val_mk0,
      Units.val_mul, Units.val_pow_eq_pow_val, map_neg, map_intCast, α, ua]
    push_cast
    field_simp [hfa]
  have hβ : Units.map φ.toMonoidHom (Units.mk0 (-(a * c : ℤ) : ℚ) (by
      exact_mod_cast neg_ne_zero.mpr (mul_ne_zero ha hc))) = β * ua ^ 2 := by
    ext
    simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, Units.val_mk0,
      Units.val_mul, Units.val_pow_eq_pow_val, map_neg, map_intCast, β, ua]
    push_cast
    field_simp [hfa]
  rw [hα, hβ, hilbertSymbol_mul_sq_left, hilbertSymbol_mul_sq_right]

private lemma isSquare_padic_of_isSquare_zmod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {n d : ℤ} (hpn : ¬ (p : ℤ) ∣ n) (hpd : (p : ℤ) ∣ d) (hsq : IsSquare (n : ZMod d.natAbs)) :
    IsSquare (n : ℚ_[p]) := by
  have hdvd : p ∣ d.natAbs := Int.natCast_dvd.mp hpd
  have hmod : IsSquare (n : ZMod p) := by
    have heq : ZMod.castHom hdvd (ZMod p) (n : ZMod d.natAbs) = (n : ZMod p) := by
      simp only [map_intCast]
    rw [← heq]
    exact hsq.map (ZMod.castHom hdvd (ZMod p))
  have hn0 : (n : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd n p).mp hpn
  exact (TauCeti.Padic.isSquare_intCast_iff_legendreSym_eq_one hp2 hpn).mpr
    ((legendreSym.eq_one_iff p hn0).mpr hmod)

private lemma not_dvd_neg_mul {p : ℕ} (hp : Prime (p : ℤ)) {x y : ℤ}
    (hpx : ¬ (p : ℤ) ∣ x) (hpy : ¬ (p : ℤ) ∣ y) : ¬ (p : ℤ) ∣ -(x * y) := fun hd ↦ by
  rcases hp.dvd_or_dvd (dvd_neg.mp hd) with h | h
  · exact hpx h
  · exact hpy h

private lemma hilbertSymbol_padic_odd_eq_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {a b c : ℤ} (hsq : Squarefree (a * b * c))
    (hmod_a : IsSquare (-(b * c) : ZMod a.natAbs))
    (hmod_b : IsSquare (-(a * c) : ZMod b.natAbs))
    (hmod_c : IsSquare (-(a * b) : ZMod c.natAbs))
    {u₁ v₁ : ℚˣ} (hu₁ : (u₁ : ℚ) = -(a * b : ℤ)) (hv₁ : (v₁ : ℚ) = -(a * c : ℤ)) :
    TauCeti.hilbertSymbol (Units.map (algebraMap ℚ ℚ_[p]).toMonoidHom u₁)
      (Units.map (algebraMap ℚ ℚ_[p]).toMonoidHom v₁) = 1 := by
  obtain ⟨_, hb, hc⟩ := Int.ne_zero_of_squarefree_mul_ternary hsq
  have hp : p.Prime := Fact.out
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  obtain ⟨hab, hac, hbc⟩ := Int.pairwise_isCoprime_of_squarefree_mul_ternary hsq
  have hu₁_eq : (Units.map (algebraMap ℚ ℚ_[p]).toMonoidHom u₁ : ℚ_[p]) = (-(a * b) : ℤ) := by
    simp [hu₁, eq_ratCast]
  have hv₁_eq : (Units.map (algebraMap ℚ ℚ_[p]).toMonoidHom v₁ : ℚ_[p]) = (-(a * c) : ℤ) := by
    simp [hv₁, eq_ratCast]
  by_cases hpa : (p : ℤ) ∣ a
  · have hpb : ¬ (p : ℤ) ∣ b := Int.not_dvd_of_isCoprime_of_dvd hp hab hpa
    have hpc : ¬ (p : ℤ) ∣ c := Int.not_dvd_of_isCoprime_of_dvd hp hac hpa
    have hpbc : ¬ (p : ℤ) ∣ -(b * c) := not_dvd_neg_mul hp_int hpb hpc
    have hbc_ne : ((-(b * c) : ℤ) : ℚ_[p]) ≠ 0 := by
      exact_mod_cast neg_ne_zero.mpr (mul_ne_zero hb hc)
    let y : ℚ_[p]ˣ := Units.mk0 ((-(b * c) : ℤ) : ℚ_[p]) hbc_ne
    let ub : ℚ_[p]ˣ := Units.mk0 (b : ℚ_[p]) (by exact_mod_cast hb)
    have hrel : Units.map (algebraMap ℚ ℚ_[p]).toMonoidHom v₁ * ub ^ 2 =
        -(Units.map (algebraMap ℚ ℚ_[p]).toMonoidHom u₁ * y) := by
      ext
      simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, hv₁_eq, hu₁_eq,
        Units.val_mk0, y, ub]
      push_cast
      ring
    rw [← hilbertSymbol_mul_sq_right _ _ ub, hrel, hilbertSymbol_neg_self_mul]
    have hsq_y : IsSquare y := Units.isSquare_coe_iff.mp (by
      simpa [y] using isSquare_padic_of_isSquare_zmod hp2 hpbc hpa (by simpa using hmod_a))
    exact hilbertSymbol_eq_one_of_isSquare_right _ hsq_y
  · by_cases hpb : (p : ℤ) ∣ b
    · have hpc : ¬ (p : ℤ) ∣ c := Int.not_dvd_of_isCoprime_of_dvd hp hbc hpb
      have hpac : ¬ (p : ℤ) ∣ -(a * c) := not_dvd_neg_mul hp_int hpa hpc
      have hsq_v : IsSquare (Units.map (algebraMap ℚ ℚ_[p]).toMonoidHom v₁) := by
        rw [← Units.isSquare_coe_iff, hv₁_eq]
        exact isSquare_padic_of_isSquare_zmod hp2 hpac hpb (by simpa using hmod_b)
      exact hilbertSymbol_eq_one_of_isSquare_right _ hsq_v
    · by_cases hpc : (p : ℤ) ∣ c
      · have hpab : ¬ (p : ℤ) ∣ -(a * b) := not_dvd_neg_mul hp_int hpa hpb
        have hsq_u : IsSquare (Units.map (algebraMap ℚ ℚ_[p]).toMonoidHom u₁) := by
          rw [← Units.isSquare_coe_iff, hu₁_eq]
          exact isSquare_padic_of_isSquare_zmod hp2 hpab hpc (by simpa using hmod_c)
        exact hilbertSymbol_eq_one_of_isSquare_left hsq_u _
      · have hpab : ¬ (p : ℤ) ∣ -(a * b) := not_dvd_neg_mul hp_int hpa hpb
        have hpac : ¬ (p : ℤ) ∣ -(a * c) := not_dvd_neg_mul hp_int hpa hpc
        have hu_eq : Units.map (algebraMap ℚ ℚ_[p]).toMonoidHom u₁ =
            Units.mk0 ((-(a * b) : ℤ) : ℚ_[p])
              (Int.cast_ne_zero.2 fun h ↦ hpab (h ▸ dvd_zero _)) := Units.ext hu₁_eq
        have hv_eq : Units.map (algebraMap ℚ ℚ_[p]).toMonoidHom v₁ =
            Units.mk0 ((-(a * c) : ℤ) : ℚ_[p])
              (Int.cast_ne_zero.2 fun h ↦ hpac (h ▸ dvd_zero _)) := Units.ext hv₁_eq
        rw [hu_eq, hv_eq]
        exact TauCeti.Padic.hilbertSymbol_intCast_intCast_eq_one hp2 hpab hpac

end QuadraticForm

end SufficiencyHelpers

section LegendreTheorem

namespace Int

/-- **Legendre's Ternary Quadratic Theorem** over `ℤ`: for integers `a, b, c` whose product
`a * b * c` is squarefree (hence nonzero), the diagonal ternary equation `a X² + b Y² + c Z² = 0`
has a nontrivial integer solution `(X, Y, Z) ≠ (0, 0, 0)` if and only if `a, b, c` do not all share
the same strict sign and `-b c`, `-a c`, `-a b` are squares modulo `|a|`, `|b|`, `|c|`
respectively. -/
theorem exists_nontrivial_diagTernary_eq_zero_iff {a b c : ℤ} (hsq : Squarefree (a * b * c)) :
    (∃ X Y Z : ℤ, (X ≠ 0 ∨ Y ≠ 0 ∨ Z ≠ 0) ∧ a * X ^ 2 + b * Y ^ 2 + c * Z ^ 2 = 0) ↔
      (¬ (0 < a ∧ 0 < b ∧ 0 < c) ∧ ¬ (a < 0 ∧ b < 0 ∧ c < 0)) ∧
      IsSquare (-(b * c) : ZMod a.natAbs) ∧
      IsSquare (-(a * c) : ZMod b.natAbs) ∧
      IsSquare (-(a * b) : ZMod c.natAbs) := by
  obtain ⟨ha0, hb0, hc0⟩ := Int.ne_zero_of_squarefree_mul_ternary hsq
  obtain ⟨hsa, hsb, hsc⟩ := Int.squarefree_of_squarefree_mul_ternary hsq
  obtain ⟨hab, hac, _⟩ := Int.pairwise_isCoprime_of_squarefree_mul_ternary hsq
  constructor
  · -- Step 1: Forward direction (sign exclusion and quadratic residues via primitive reduction).
    rintro ⟨X, Y, Z, hne, heq⟩
    have hsign : ¬ (0 < a ∧ 0 < b ∧ 0 < c) ∧ ¬ (a < 0 ∧ b < 0 ∧ c < 0) := by
      refine ⟨fun ⟨_, _, _⟩ ↦ ?_, fun ⟨_, _, _⟩ ↦ ?_⟩ <;>
      · rcases hne with h | h | h
        · have hX2 : 0 < X ^ 2 := sq_pos_iff.mpr h
          nlinarith [sq_nonneg Y, sq_nonneg Z]
        · have hY2 : 0 < Y ^ 2 := sq_pos_iff.mpr h
          nlinarith [sq_nonneg X, sq_nonneg Z]
        · have hZ2 : 0 < Z ^ 2 := sq_pos_iff.mpr h
          nlinarith [sq_nonneg X, sq_nonneg Y]
    obtain ⟨X', Y', Z', hcop, heq'⟩ := exists_primitive_diagTernary_eq_zero hne heq
    have hm_a : IsSquare (-(b * c) : ZMod a.natAbs) :=
      isSquare_neg_mul_zmod_of_diagTernary_eq_zero hsa hab hcop heq'
    have hm_b : IsSquare (-(a * c) : ZMod b.natAbs) := by
      have hcop_b : ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ∣ Y' ∧ (p : ℤ) ∣ X' ∧ (p : ℤ) ∣ Z') :=
        fun p hp ⟨h1, h2, h3⟩ ↦ hcop p hp ⟨h2, h1, h3⟩
      simpa [mul_comm] using isSquare_neg_mul_zmod_of_diagTernary_eq_zero hsb hab.symm hcop_b
        (by linear_combination heq')
    have hm_c : IsSquare (-(a * b) : ZMod c.natAbs) := by
      have hcop_c : ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ∣ Z' ∧ (p : ℤ) ∣ X' ∧ (p : ℤ) ∣ Y') :=
        fun p hp ⟨h1, h2, h3⟩ ↦ hcop p hp ⟨h2, h3, h1⟩
      exact isSquare_neg_mul_zmod_of_diagTernary_eq_zero hsc hac.symm hcop_c
        (by linear_combination heq')
    exact ⟨hsign, hm_a, hm_b, hm_c⟩
  · -- Step 2: Converse via ternary Hasse–Minkowski and Hilbert's product formula over `ℚ`.
    rintro ⟨hsign, hmod_a, hmod_b, hmod_c⟩
    rw [exists_nontrivial_diagTernary_eq_zero_iff_rat]
    let Q : _root_.QuadraticForm ℚ (Fin 3 → ℚ) :=
      weightedSumSquares ℚ ![(a : ℚ), (b : ℚ), (c : ℚ)]
    refine QuadraticForm.not_anisotropic_of_isLocallyIsotropic_ternary_rat Q
      (Module.finrank_fin_fun ℚ) ?_
    have hpos_neg : ∃ u v : Fin 3 → ℚ, 0 < Q u ∧ Q v < 0 := by
      have hex_pos : 0 < a ∨ 0 < b ∨ 0 < c := by
        by_contra hnp
        simp only [not_or, not_lt] at hnp
        exact hsign.2 ⟨lt_of_le_of_ne hnp.1 ha0, lt_of_le_of_ne hnp.2.1 hb0,
          lt_of_le_of_ne hnp.2.2 hc0⟩
      have hex_neg : a < 0 ∨ b < 0 ∨ c < 0 := by
        by_contra hnn
        simp only [not_or, not_lt] at hnn
        exact hsign.1 ⟨lt_of_le_of_ne hnn.1 ha0.symm, lt_of_le_of_ne hnn.2.1 hb0.symm,
          lt_of_le_of_ne hnn.2.2 hc0.symm⟩
      have hu : ∃ u : Fin 3 → ℚ, 0 < Q u := by
        rcases hex_pos with ha_pos | hb_pos | hc_pos
        · exact ⟨![1, 0, 0],
            by simpa [Q, weightedSumSquares_apply, Fin.sum_univ_three] using ha_pos⟩
        · exact ⟨![0, 1, 0],
            by simpa [Q, weightedSumSquares_apply, Fin.sum_univ_three] using hb_pos⟩
        · exact ⟨![0, 0, 1],
            by simpa [Q, weightedSumSquares_apply, Fin.sum_univ_three] using hc_pos⟩
      have hv : ∃ v : Fin 3 → ℚ, Q v < 0 := by
        rcases hex_neg with ha_neg | hb_neg | hc_neg
        · exact ⟨![1, 0, 0],
            by simpa [Q, weightedSumSquares_apply, Fin.sum_univ_three] using ha_neg⟩
        · exact ⟨![0, 1, 0],
            by simpa [Q, weightedSumSquares_apply, Fin.sum_univ_three] using hb_neg⟩
        · exact ⟨![0, 0, 1],
            by simpa [Q, weightedSumSquares_apply, Fin.sum_univ_three] using hc_neg⟩
      exact ⟨hu.choose, hv.choose, hu.choose_spec, hv.choose_spec⟩
    let u₁ : ℚˣ := Units.mk0 (-(a * b : ℤ) : ℚ) (by
      exact_mod_cast neg_ne_zero.mpr (mul_ne_zero ha0 hb0))
    let v₁ : ℚˣ := Units.mk0 (-(a * c : ℤ) : ℚ) (by
      exact_mod_cast neg_ne_zero.mpr (mul_ne_zero ha0 hc0))
    have hu₁_eq : (u₁ : ℚ) = -(a * b : ℤ) := rfl
    have hv₁_eq : (v₁ : ℚ) = -(a * c : ℤ) := rfl
    -- Step 2a: Real place Hilbert symbol `(-a b, -a c)_∞ = 1`.
    have hhs_real : TauCeti.hilbertSymbol (Units.map (algebraMap ℚ ℝ).toMonoidHom u₁)
        (Units.map (algebraMap ℚ ℝ).toMonoidHom v₁) = 1 := by
      let φR : ℚ →+* ℝ := algebraMap ℚ ℝ
      let w : {w : InfinitePlace ℚ // w.IsReal} := ⟨Rat.infinitePlace, Rat.isReal_infinitePlace⟩
      let _ : Algebra ℚ ℝ := (InfinitePlace.embedding_of_isReal w.property).toAlgebra
      have hreal_w : ¬ (Q.atRealPlace w).Anisotropic :=
        QuadraticForm.not_anisotropic_atRealPlace_of_exists_pos_neg hpos_neg w
      let he := QuadraticForm.atRealPlaceWeightedSumSquares w ![(a : ℚ), (b : ℚ), (c : ℚ)]
      have hw : ¬ (weightedSumSquares ℝ (fun i ↦
          InfinitePlace.embedding_of_isReal w.property (![(a : ℚ), (b : ℚ),
              (c : ℚ)] i))).Anisotropic := by
        obtain ⟨x, hx0, hxeq⟩ := (not_anisotropic_iff_exists _).mp hreal_w
        refine (not_anisotropic_iff_exists _).mpr
          ⟨he x, fun hzero ↦ hx0 (he.injective (by rw [map_zero]; exact hzero)), ?_⟩
        have hmap := he.map_app x
        rwa [hxeq] at hmap
      have hhs := (QuadraticForm.not_anisotropic_weightedSumSquares_ternary_iff_hilbertSymbol
        (InfinitePlace.embedding_of_isReal w.property) ha0 hb0 hc0).mp hw
      have hmap (u : ℚˣ) :
          Units.map (InfinitePlace.embedding_of_isReal w.property).toMonoidHom u =
            Units.map φR.toMonoidHom u := by
        ext
        simp [φR, eq_ratCast]
      rw [← hmap u₁, ← hmap v₁]
      exact hhs
    -- Step 2b: Odd-prime Hilbert symbols `(-a b, -a c)_ℓ = 1` and dyadic deduction.
    have hhs_odd (ℓ : Nat.Primes) (hℓ : ℓ ≠ ⟨2, Nat.prime_two⟩) :
        TauCeti.hilbertSymbol (Units.map (algebraMap ℚ ℚ_[ℓ.val]).toMonoidHom u₁)
          (Units.map (algebraMap ℚ ℚ_[ℓ.val]).toMonoidHom v₁) = 1 := by
      have : Fact ℓ.val.Prime := ⟨ℓ.property⟩
      exact QuadraticForm.hilbertSymbol_padic_odd_eq_one
        (fun h2 ↦ hℓ (Subtype.ext h2)) hsq hmod_a hmod_b hmod_c hu₁_eq hv₁_eq
    have hhs_all (ℓ : Nat.Primes) :
        TauCeti.hilbertSymbol (Units.map (algebraMap ℚ ℚ_[ℓ.val]).toMonoidHom u₁)
          (Units.map (algebraMap ℚ ℚ_[ℓ.val]).toMonoidHom v₁) = 1 := by
      by_cases hℓ : ℓ = ⟨2, Nat.prime_two⟩
      · subst hℓ
        have hprod := TauCeti.finprod_hilbertSymbol_padic_mul_hilbertSymbol_real_eq_one u₁ v₁
        rw [finprod_eq_single _ ⟨2, Nat.prime_two⟩ hhs_odd, hhs_real, mul_one] at hprod
        exact hprod
      · exact hhs_odd ℓ hℓ
    -- Step 2c: Transfer Hilbert symbols to every finite and real completion of `ℚ`.
    refine (QuadraticForm.isLocallyIsotropic_iff Q).mpr ⟨fun v ↦ ?_, fun w ↦ by
      let _ : Algebra ℚ ℝ := (InfinitePlace.embedding_of_isReal w.property).toAlgebra
      exact QuadraticForm.not_anisotropic_atRealPlace_of_exists_pos_neg hpos_neg w⟩
    obtain ⟨ℓ, rfl⟩ := Rat.HeightOneSpectrum.primesEquiv.symm.surjective v
    let K := ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ℓ).adicCompletion ℚ
    let _ : Algebra ℚ K := HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ _
    have : Fact ℓ.val.Prime := ⟨ℓ.property⟩
    have hchar : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
    let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
    let e : K ≃+* ℚ_[ℓ.val] := (Padic.adicCompletionEquiv (𝓞 ℚ) ℓ).symm.toAlgEquiv.toRingEquiv
    have hhs_K : TauCeti.hilbertSymbol (Units.map (algebraMap ℚ K).toMonoidHom u₁)
        (Units.map (algebraMap ℚ K).toMonoidHom v₁) = 1 := by
      rw [← hilbertSymbol_units_map_ringEquiv e]
      have hmap (u : ℚˣ) :
          Units.map (e : K →* ℚ_[ℓ.val]) (Units.map (algebraMap ℚ K).toMonoidHom u) =
            Units.map (algebraMap ℚ ℚ_[ℓ.val]).toMonoidHom u := by
        ext
        simp [e, eq_ratCast]
      rw [hmap u₁, hmap v₁]
      exact hhs_all ℓ
    have hani_K : ¬ (weightedSumSquares K
        (fun i ↦ algebraMap ℚ K (![(a : ℚ), (b : ℚ), (c : ℚ)] i))).Anisotropic :=
      (QuadraticForm.not_anisotropic_weightedSumSquares_ternary_iff_hilbertSymbol
        (algebraMap ℚ K) ha0 hb0 hc0).mpr hhs_K
    let he := QuadraticForm.atFinitePlaceWeightedSumSquares
      ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ℓ) ![(a : ℚ), (b : ℚ), (c : ℚ)]
    intro hani
    obtain ⟨x, hx0, hxeq⟩ := (not_anisotropic_iff_exists _).mp hani_K
    exact hx0 (he.symm.injective (by
      simp only [map_zero]
      exact hani (he.symm x) (by rw [he.symm.map_app]; exact hxeq)))

end Int

namespace QuadraticForm

/-- **Legendre's Ternary Quadratic Theorem** over `ℚ`: for integers `a, b, c` whose product
`a * b * c` is squarefree (hence nonzero), the rational diagonal form
`weightedSumSquares ℚ ![(a : ℚ), (b : ℚ), (c : ℚ)]` is isotropic over `ℚ` if and only if
`a, b, c` do not all have the same strict sign and `-b c`, `-a c`, `-a b` are squares modulo
`|a|`, `|b|`, `|c|` respectively. -/
theorem not_anisotropic_weightedSumSquares_ternary_int_iff {a b c : ℤ}
    (hsq : Squarefree (a * b * c)) :
    ¬ (weightedSumSquares ℚ ![(a : ℚ), (b : ℚ), (c : ℚ)]).Anisotropic ↔
      (¬ (0 < a ∧ 0 < b ∧ 0 < c) ∧ ¬ (a < 0 ∧ b < 0 ∧ c < 0)) ∧
      IsSquare (-(b * c) : ZMod a.natAbs) ∧
      IsSquare (-(a * c) : ZMod b.natAbs) ∧
      IsSquare (-(a * b) : ZMod c.natAbs) :=
  (Int.exists_nontrivial_diagTernary_eq_zero_iff_rat a b c).symm.trans
    (Int.exists_nontrivial_diagTernary_eq_zero_iff hsq)

end QuadraticForm

end LegendreTheorem

section Witnesses

namespace Int

private lemma squarefree_six_int : Squarefree (6 : ℤ) := by
  have h23 : IsRelPrime (2 : ℤ) 3 := (Int.isCoprime_iff_gcd_eq_one.mpr (by decide)).isRelPrime
  have h2 : Squarefree (2 : ℤ) :=
    ((Int.prime_iff_natAbs_prime (k := 2)).mpr Nat.prime_two).squarefree
  have h3 : Squarefree (3 : ℤ) :=
    ((Int.prime_iff_natAbs_prime (k := 3)).mpr Nat.prime_three).squarefree
  have h6 : Squarefree ((2 : ℤ) * 3) := squarefree_mul_iff.mpr ⟨h23, h2, h3⟩
  rwa [show (2 : ℤ) * 3 = 6 by norm_num] at h6

/-- The ternary equation `X² + Y² - 6 Z² = 0` has no nontrivial integer solution, since `-1` is
not a square modulo `6`. -/
theorem not_exists_nontrivial_diagTernary_eq_zero_one_one_neg_six :
    ¬ ∃ X Y Z : ℤ,
      (X ≠ 0 ∨ Y ≠ 0 ∨ Z ≠ 0) ∧ 1 * X ^ 2 + 1 * Y ^ 2 + (-6) * Z ^ 2 = 0 := by
  have hsq : Squarefree ((1 : ℤ) * 1 * (-6)) := by
    have h6n : Squarefree (6 : ℕ) := Int.squarefree_natAbs.mpr squarefree_six_int
    rw [one_mul, one_mul, ← Int.squarefree_natAbs]
    exact h6n
  rw [exists_nontrivial_diagTernary_eq_zero_iff hsq]
  rintro ⟨_, _, _, h6⟩
  have hnsq : ¬ IsSquare (-((1 : ℤ) * 1) : ZMod (-6 : ℤ).natAbs) := by
    change ¬ IsSquare (-1 : ZMod 6)
    rintro ⟨x, hx⟩
    revert x hx
    decide
  exact hnsq h6

/-- The ternary equation `X² + Y² - 2 Z² = 0` admits the nontrivial integer solution `(1, 1, 1)`
and satisfies all Legendre sign and modular square conditions. -/
theorem exists_nontrivial_diagTernary_eq_zero_one_one_neg_two :
    (∃ X Y Z : ℤ, (X ≠ 0 ∨ Y ≠ 0 ∨ Z ≠ 0) ∧ 1 * X ^ 2 + 1 * Y ^ 2 + (-2) * Z ^ 2 = 0) ∧
      (¬ (0 < (1 : ℤ) ∧ 0 < (1 : ℤ) ∧ 0 < (-2 : ℤ)) ∧
        ¬ ((1 : ℤ) < 0 ∧ (1 : ℤ) < 0 ∧ (-2 : ℤ) < 0)) ∧
      IsSquare (-((1 : ℤ) * (-2)) : ZMod (1 : ℤ).natAbs) ∧
      IsSquare (-((1 : ℤ) * (-2)) : ZMod (1 : ℤ).natAbs) ∧
      IsSquare (-((1 : ℤ) * 1) : ZMod (-2 : ℤ).natAbs) := by
  have hex : ∃ X Y Z : ℤ,
      (X ≠ 0 ∨ Y ≠ 0 ∨ Z ≠ 0) ∧ 1 * X ^ 2 + 1 * Y ^ 2 + (-2) * Z ^ 2 = 0 :=
    ⟨1, 1, 1, Or.inl one_ne_zero, by norm_num⟩
  have hsq : Squarefree ((1 : ℤ) * 1 * (-2)) := by
    have h2n : Squarefree (2 : ℕ) := Nat.prime_two.squarefree
    rw [one_mul, one_mul, ← Int.squarefree_natAbs]
    exact h2n
  exact ⟨hex, (exists_nontrivial_diagTernary_eq_zero_iff hsq).mp hex⟩

/-- The ternary equation `X² + 2 Y² - 3 Z² = 0` admits the nontrivial integer solution `(1, 1, 1)`
and satisfies all Legendre sign and modular square conditions. -/
theorem exists_nontrivial_diagTernary_eq_zero_one_two_neg_three :
    (∃ X Y Z : ℤ, (X ≠ 0 ∨ Y ≠ 0 ∨ Z ≠ 0) ∧ 1 * X ^ 2 + 2 * Y ^ 2 + (-3) * Z ^ 2 = 0) ∧
      (¬ (0 < (1 : ℤ) ∧ 0 < (2 : ℤ) ∧ 0 < (-3 : ℤ)) ∧
        ¬ ((1 : ℤ) < 0 ∧ (2 : ℤ) < 0 ∧ (-3 : ℤ) < 0)) ∧
      IsSquare (-((2 : ℤ) * (-3)) : ZMod (1 : ℤ).natAbs) ∧
      IsSquare (-((1 : ℤ) * (-3)) : ZMod (2 : ℤ).natAbs) ∧
      IsSquare (-((1 : ℤ) * 2) : ZMod (-3 : ℤ).natAbs) := by
  have hex : ∃ X Y Z : ℤ,
      (X ≠ 0 ∨ Y ≠ 0 ∨ Z ≠ 0) ∧ 1 * X ^ 2 + 2 * Y ^ 2 + (-3) * Z ^ 2 = 0 :=
    ⟨1, 1, 1, Or.inl one_ne_zero, by norm_num⟩
  have hsq : Squarefree ((1 : ℤ) * 2 * (-3)) := by
    have h6n : Squarefree (6 : ℕ) := Int.squarefree_natAbs.mpr squarefree_six_int
    rw [show (1 : ℤ) * 2 * (-3) = -6 by norm_num, ← Int.squarefree_natAbs]
    exact h6n
  exact ⟨hex, (exists_nontrivial_diagTernary_eq_zero_iff hsq).mp hex⟩

/-- The ternary equation `X² + Y² + Z² = 0` has no nontrivial integer solution, failing the strict
sign condition of Legendre's theorem. -/
theorem not_exists_nontrivial_diagTernary_eq_zero_one_one_one :
    ¬ ∃ X Y Z : ℤ, (X ≠ 0 ∨ Y ≠ 0 ∨ Z ≠ 0) ∧ 1 * X ^ 2 + 1 * Y ^ 2 + 1 * Z ^ 2 = 0 := by
  have hsq : Squarefree ((1 : ℤ) * 1 * 1) := by simp
  rw [exists_nontrivial_diagTernary_eq_zero_iff hsq]
  rintro ⟨⟨hpos, -⟩, -⟩
  exact hpos ⟨one_pos, one_pos, one_pos⟩

end Int

namespace QuadraticForm

/-- The rational diagonal ternary form `⟨1, 1, -6⟩` is anisotropic over `ℚ`. -/
theorem anisotropic_weightedSumSquares_one_one_neg_six :
    (weightedSumSquares ℚ ![(1 : ℚ), 1, -6]).Anisotropic := by
  have h := Int.not_exists_nontrivial_diagTernary_eq_zero_one_one_neg_six
  rw [Int.exists_nontrivial_diagTernary_eq_zero_iff_rat] at h
  push_cast at h
  exact not_not.mp h

/-- The rational diagonal ternary form `⟨1, 1, -2⟩` is isotropic over `ℚ`. -/
theorem not_anisotropic_weightedSumSquares_one_one_neg_two :
    ¬ (weightedSumSquares ℚ ![(1 : ℚ), 1, -2]).Anisotropic := by
  have h := Int.exists_nontrivial_diagTernary_eq_zero_one_one_neg_two.1
  rw [Int.exists_nontrivial_diagTernary_eq_zero_iff_rat] at h
  push_cast at h
  exact h

/-- The rational diagonal ternary form `⟨1, 2, -3⟩` is isotropic over `ℚ`. -/
theorem not_anisotropic_weightedSumSquares_one_two_neg_three :
    ¬ (weightedSumSquares ℚ ![(1 : ℚ), 2, -3]).Anisotropic := by
  have h := Int.exists_nontrivial_diagTernary_eq_zero_one_two_neg_three.1
  rw [Int.exists_nontrivial_diagTernary_eq_zero_iff_rat] at h
  push_cast at h
  exact h

/-- The rational diagonal ternary form `⟨1, 1, 1⟩` is anisotropic over `ℚ`. -/
theorem anisotropic_weightedSumSquares_one_one_one :
    (weightedSumSquares ℚ ![(1 : ℚ), 1, 1]).Anisotropic := by
  have h := Int.not_exists_nontrivial_diagTernary_eq_zero_one_one_one
  rw [Int.exists_nontrivial_diagTernary_eq_zero_iff_rat] at h
  push_cast at h
  exact not_not.mp h

end QuadraticForm

end Witnesses
