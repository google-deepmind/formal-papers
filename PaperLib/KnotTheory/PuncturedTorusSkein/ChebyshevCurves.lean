module

public import PaperLib.KnotTheory.PuncturedTorusSkein.MappingClass

import Mathlib.Tactic.Ring

/-!
# Chebyshev-Threaded Curves in $K_A(\Sigma_{1,1})$

This module defines the Chebyshev-threaded curve elements `torusCurve` ($\binom{p}{q}_T$) and
`torusCurvePrime` ($\binom{p}{q}_{T'}$) in `KnotTheory.PuncturedTorusSkein R A`, establishes their
$\mathrm{SL}(2, \mathbb{Z})$-equivariance, Chebyshev cabling identities, and puncture-filling
image in `KnotTheory.TorusSkein R A`, and proves exact Frohman--Gelca product-to-sum formulas
for parallel ($p s - r q = 0$) and once-intersecting ($|p s - r q| = 1$) pairs.

## Main declarations

* `KnotTheory.PuncturedTorusSkein.torusCurve`:
  the Chebyshev curve $\binom{p}{q}_T = C_{\gcd(p,q)}(\gamma(y)) \in K_A(\Sigma_{1,1})$.
* `KnotTheory.PuncturedTorusSkein.sl2Act_torusCurve`,
  `KnotTheory.PuncturedTorusSkein.aeval_chebyshev_C_torusCurve`,
  `KnotTheory.PuncturedTorusSkein.fillPunctureAlgHom_torusCurve`:
  equivariance, cabling, and puncture-filling formulas.
* `KnotTheory.PuncturedTorusSkein.torusCurve_mul_det_zero`,
  `KnotTheory.PuncturedTorusSkein.torusCurve_mul_det_one`:
  zero-discrepancy multiplication for $|p s - r q| \in \{0, 1\}$.
* `KnotTheory.PuncturedTorusSkein.torusCurvePrime`:
  modified Chebyshev curve $\binom{p}{q}_{T'}$ normalized to $1$ at $(0, 0)$.

## References

* Siki Wang, Helen Wong, *Fast Algorithm for Multiplication on the Skein Algebra of One-hole
  Torus*, arXiv:2405.20159 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace KnotTheory

namespace PuncturedTorusSkein

section ChebyshevCurves

open Polynomial Matrix
open scoped MatrixGroups

variable {R : Type*} [CommRing R]

private lemma coe_tPrime_zpow (b : ℤ) :
    ((TauCeti.ModularGroup.tPrime ^ b : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![1, 0; b, 1] := by
  have hpos (n : ℕ) :
      ((TauCeti.ModularGroup.tPrime ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
        !![1, 0; (n : ℤ), 1] := by
    induction n with
    | zero => ext i j; fin_cases i <;> fin_cases j <;> rfl
    | succ n ih =>
      rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih, TauCeti.ModularGroup.coe_tPrime]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hinv :
      ((TauCeti.ModularGroup.tPrime⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
        !![1, 0; -1, 1] := by
    have hm_det : (!![1, 0; -1, 1] : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by
      rw [Matrix.det_fin_two]
      simp [Matrix.of_apply]
    let invTp : SL(2, ℤ) := ⟨!![1, 0; -1, 1], hm_det⟩
    have hmul : (TauCeti.ModularGroup.tPrime : SL(2, ℤ)) * invTp = 1 := by
      apply Subtype.ext
      rw [Matrix.SpecialLinearGroup.coe_mul, TauCeti.ModularGroup.coe_tPrime,
        Matrix.SpecialLinearGroup.coe_one]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [invTp, Matrix.mul_apply, Fin.sum_univ_two]
    rw [inv_eq_of_mul_eq_one_right hmul]
  have hneg (n : ℕ) :
      ((TauCeti.ModularGroup.tPrime⁻¹ ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
        !![1, 0; -(n : ℤ), 1] := by
    induction n with
    | zero => ext i j; fin_cases i <;> fin_cases j <;> rfl
    | succ n ih =>
      rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih, hinv]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
  rcases b with n | n
  · simpa using hpos n
  · rw [zpow_negSucc, ← _root_.inv_pow, hneg (n + 1)]
    simp [Int.negSucc_eq]

private lemma sl2Act_y_stabilizer (A : Rˣ) {γ : SL(2, ℤ)}
    (h01 : (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 0) :
    sl2Act (R := R) A γ (y A) = y A := by
  have hdet : (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 -
      (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact γ.prop
  rw [h01, zero_mul, sub_zero] at hdet
  have hcases := Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet
  set b := (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0
  have hpow (k : ℤ) : sl2Act (R := R) A (TauCeti.ModularGroup.tPrime ^ k) (y A) = y A := by
    rw [map_zpow]
    have hact : sl2Act (R := R) A TauCeti.ModularGroup.tPrime (y A) = y A := by
      rw [← tauMinus_def, tauMinus_y]
    have hact_inv : (sl2Act (R := R) A TauCeti.ModularGroup.tPrime)⁻¹ (y A) = y A :=
      (AlgEquiv.symm_apply_eq _).mpr hact.symm
    rcases k with n | n
    · simp only [Int.ofNat_eq_natCast, zpow_natCast]
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', AlgEquiv.mul_apply, ih, hact]
    · rw [zpow_negSucc, ← _root_.inv_pow]
      induction (n + 1) with
      | zero => simp
      | succ n ih => rw [pow_succ', AlgEquiv.mul_apply, ih, hact_inv]
  rcases hcases with ⟨h00, h11⟩ | ⟨h00, h11⟩
  · have hγ : γ = TauCeti.ModularGroup.tPrime ^ b := by
      ext i j
      rw [coe_tPrime_zpow]
      fin_cases i <;> fin_cases j <;> simp [h00, h01, h11, b]
    rw [hγ, hpow]
  · have hγ : γ = -(TauCeti.ModularGroup.tPrime ^ (-b)) := by
      ext i j
      rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, coe_tPrime_zpow]
      fin_cases i <;> fin_cases j <;> simp [h00, h01, h11, b]
    rw [hγ, sl2Act_neg, hpow]

private lemma sl2Act_y_eq_of_col_eq (A : Rˣ) {γ₁ γ₂ : SL(2, ℤ)}
    (h : ((γ₁ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = (γ₂ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 ∧
          (γ₁ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = (γ₂ : Matrix (Fin 2) (Fin 2) ℤ) 1 1) ∨
         ((γ₁ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = -(γ₂ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 ∧
          (γ₁ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = -(γ₂ : Matrix (Fin 2) (Fin 2) ℤ) 1 1)) :
    sl2Act (R := R) A γ₁ (y A) = sl2Act (R := R) A γ₂ (y A) := by
  have h01 : ((γ₂⁻¹ * γ₁ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 0 := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1] <;> ring
  have hstab := sl2Act_y_stabilizer A h01
  rw [map_mul, AlgEquiv.mul_apply] at hstab
  have happ := congr_arg (sl2Act (R := R) A γ₂) hstab
  rw [← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply] at happ
  exact happ

private lemma coprime_of_div_gcd {p q : ℤ} (h : ¬(p = 0 ∧ q = 0)) :
    Int.gcd (p / (Int.gcd p q : ℤ)) (q / (Int.gcd p q : ℤ)) = 1 :=
  Int.gcd_ediv_gcd_ediv_gcd (Nat.pos_of_ne_zero (mt Int.gcd_eq_zero_iff.mp h))

/-- The Chebyshev curve element $\binom{p}{q}_T \in K_A(\Sigma_{1,1})$, defined as
$2 \cdot 1$ for $(p, q) = (0, 0)$ and as $C_{\gcd(p,q)}(\gamma(y))$ for any
$\gamma \in \mathrm{SL}(2, \mathbb{Z})$ taking $(0, 1)$ to $(p/\gcd(p,q), q/\gcd(p,q))$. -/
noncomputable def torusCurve (A : Rˣ) (p q : ℤ) : PuncturedTorusSkein R A :=
  if h : p = 0 ∧ q = 0 then (2 : R) • 1
  else
    let g : ℕ := Int.gcd p q
    let p₀ : ℤ := p / (g : ℤ)
    let q₀ : ℤ := q / (g : ℤ)
    let base : PuncturedTorusSkein R A :=
      sl2Act A (TorusSkein.coprimeSL2 p₀ q₀ (coprime_of_div_gcd h)) (y A)
    Polynomial.aeval base (Polynomial.Chebyshev.C R (g : ℤ))

@[simp]
theorem torusCurve_zero_zero (A : Rˣ) : torusCurve (R := R) A 0 0 = (2 : R) • 1 := by
  rw [torusCurve]; simp

/-- Explicit representation of $\binom{d p}{d q}_T$ for any $(p, q)$ realized up to sign as the
second column of $\gamma \in \mathrm{SL}(2, \mathbb{Z})$. -/
theorem torusCurve_eq_of_coprime_sl2 {A : Rˣ} {p q d : ℤ} {γ : SL(2, ℤ)}
    (hcol : ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = p ∧
        (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = q) ∨
      ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = -p ∧
        (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = -q)) :
    torusCurve (R := R) A (d * p) (d * q) =
      Polynomial.aeval (sl2Act A γ (y A)) (Polynomial.Chebyshev.C R d) := by
  have hpq_cop : Int.gcd p q = 1 := by
    have hdet : (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 -
        (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 1 := by
      rw [← Matrix.det_fin_two]; exact γ.prop
    rcases hcol with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · refine Nat.dvd_one.mp ?_
      rw [← Int.ofNat_dvd, Nat.cast_one, ← hdet]
      have hdv0 : ((Int.gcd p q : ℕ) : ℤ) ∣ (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 := by
        rw [h0]; exact Int.gcd_dvd_left p q
      have hdv1 : ((Int.gcd p q : ℕ) : ℤ) ∣ (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 := by
        rw [h1]; exact Int.gcd_dvd_right p q
      exact dvd_sub (dvd_mul_of_dvd_right hdv1 _) (dvd_mul_of_dvd_left hdv0 _)
    · refine Nat.dvd_one.mp ?_
      rw [← Int.ofNat_dvd, Nat.cast_one, ← hdet]
      have hdv0 : ((Int.gcd p q : ℕ) : ℤ) ∣ (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 := by
        rw [← neg_neg ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1), neg_eq_iff_eq_neg.mpr h0]
        exact dvd_neg.mpr (Int.gcd_dvd_left p q)
      have hdv1 : ((Int.gcd p q : ℕ) : ℤ) ∣ (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 := by
        rw [← neg_neg ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1), neg_eq_iff_eq_neg.mpr h1]
        exact dvd_neg.mpr (Int.gcd_dvd_right p q)
      exact dvd_sub (dvd_mul_of_dvd_right hdv1 _) (dvd_mul_of_dvd_left hdv0 _)
  have hpq_ne : ¬(p = 0 ∧ q = 0) := by
    rintro ⟨rfl, rfl⟩; simp at hpq_cop
  by_cases hd0 : d = 0
  · subst hd0
    rw [zero_mul, zero_mul, torusCurve_zero_zero, Polynomial.Chebyshev.C_zero, map_ofNat,
      ← Algebra.algebraMap_eq_smul_one, map_ofNat]
  · have hne : ¬(d * p = 0 ∧ d * q = 0) := by
      rintro ⟨hp0, hq0⟩
      rcases mul_eq_zero.mp hp0 with rfl | rfl
      · exact hd0 rfl
      · rcases mul_eq_zero.mp hq0 with rfl | rfl
        · exact hd0 rfl
        · exact hpq_ne ⟨rfl, rfl⟩
    rw [torusCurve, dite_eq_right hne]
    have hgcd : Int.gcd (d * p) (d * q) = d.natAbs := by
      rw [Int.gcd_mul_left, hpq_cop, mul_one]
    have hC : Polynomial.Chebyshev.C R ((Int.gcd (d * p) (d * q) : ℕ) : ℤ) =
        Polynomial.Chebyshev.C R d := by
      rw [hgcd, Polynomial.Chebyshev.C_natAbs]
    dsimp only
    rw [hC]
    congr 2
    apply sl2Act_y_eq_of_col_eq
    have hcol_div :
        (d * p / (Int.gcd (d * p) (d * q) : ℤ) = p ∧
         d * q / (Int.gcd (d * p) (d * q) : ℤ) = q) ∨
        (d * p / (Int.gcd (d * p) (d * q) : ℤ) = -p ∧
         d * q / (Int.gcd (d * p) (d * q) : ℤ) = -q) := by
      rw [hgcd]
      rcases Int.natAbs_eq d with hpos | hneg
      · left
        rw [← hpos, mul_comm d p, mul_comm d q, Int.mul_ediv_cancel _ hd0,
          Int.mul_ediv_cancel _ hd0]
        exact ⟨rfl, rfl⟩
      · right
        have hpos : (d.natAbs : ℤ) = -d := by omega
        have hneg_ne : -d ≠ 0 := neg_ne_zero.mpr hd0
        rw [hpos, show d * p = (-d) * (-p) by ring, show d * q = (-d) * (-q) by ring,
          mul_comm (-d) (-p), mul_comm (-d) (-q), Int.mul_ediv_cancel _ hneg_ne,
          Int.mul_ediv_cancel _ hneg_ne]
        exact ⟨rfl, rfl⟩
    have hcop_col : (TorusSkein.coprimeSL2 (d * p / (Int.gcd (d * p) (d * q) : ℤ))
        (d * q / (Int.gcd (d * p) (d * q) : ℤ)) (coprime_of_div_gcd hne) :
          Matrix (Fin 2) (Fin 2) ℤ) 0 1 = d * p / (Int.gcd (d * p) (d * q) : ℤ) ∧
        (TorusSkein.coprimeSL2 (d * p / (Int.gcd (d * p) (d * q) : ℤ))
        (d * q / (Int.gcd (d * p) (d * q) : ℤ)) (coprime_of_div_gcd hne) :
          Matrix (Fin 2) (Fin 2) ℤ) 1 1 = d * q / (Int.gcd (d * p) (d * q) : ℤ) := ⟨rfl, rfl⟩
    rcases hcol_div with ⟨hp', hq'⟩ | ⟨hp', hq'⟩ <;> rcases hcol with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · left; exact ⟨hcop_col.1.trans (hp'.trans h0.symm), hcop_col.2.trans (hq'.trans h1.symm)⟩
    · right; exact ⟨hcop_col.1.trans (by rw [hp', h0, neg_neg]),
        hcop_col.2.trans (by rw [hq', h1, neg_neg])⟩
    · right; exact ⟨hcop_col.1.trans (hp'.trans (congrArg Neg.neg h0.symm)),
        hcop_col.2.trans (hq'.trans (congrArg Neg.neg h1.symm))⟩
    · left; exact ⟨hcop_col.1.trans (hp'.trans h0.symm), hcop_col.2.trans (hq'.trans h1.symm)⟩

/-- Equivariance of `torusCurve` under the $\mathrm{SL}(2, \mathbb{Z})$ mapping class group
action. -/
@[simp]
theorem sl2Act_torusCurve (A : Rˣ) (γ : SL(2, ℤ)) (p q : ℤ) :
    sl2Act (R := R) A γ (torusCurve A p q) =
      torusCurve A
        ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * p + (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * q)
        ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * p + (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * q) := by
  by_cases h0 : p = 0 ∧ q = 0
  · rcases h0 with ⟨rfl, rfl⟩; simp
  · rw [torusCurve, dite_eq_right h0]
    set g : ℕ := Int.gcd p q
    set p₀ : ℤ := p / (g : ℤ)
    set q₀ : ℤ := q / (g : ℤ)
    set γ₀ : SL(2, ℤ) := TorusSkein.coprimeSL2 p₀ q₀ (coprime_of_div_gcd h0)
    have hp : (g : ℤ) * p₀ = p := Int.mul_ediv_cancel' (Int.gcd_dvd_left p q)
    have hq : (g : ℤ) * q₀ = q := Int.mul_ediv_cancel' (Int.gcd_dvd_right p q)
    have hpq' :
        (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * p + (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * q =
          (g : ℤ) * ((γ * γ₀ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 0 1 ∧
        (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * p + (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * q =
          (g : ℤ) * ((γ * γ₀ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 1 := by
      have hγ01 : (γ₀ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = p₀ := rfl
      have hγ11 : (γ₀ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = q₀ := rfl
      have h01 : ((γ * γ₀ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 0 1 =
          (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * p₀ + (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * q₀ := by
        rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hγ01, hγ11]
      have h11 : ((γ * γ₀ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 1 =
          (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * p₀ + (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * q₀ := by
        rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hγ01, hγ11]
      rw [h01, h11, mul_add, mul_add]
      constructor
      · calc (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * p + (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * q
            = (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * ((g : ℤ) * p₀) +
                (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * ((g : ℤ) * q₀) := by rw [hp, hq]
          _ = (g : ℤ) * ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * p₀) +
                (g : ℤ) * ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * q₀) := by ring
      · calc (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * p + (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * q
            = (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * ((g : ℤ) * p₀) +
                (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * ((g : ℤ) * q₀) := by rw [hp, hq]
          _ = (g : ℤ) * ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * p₀) +
                (g : ℤ) * ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * q₀) := by ring
    dsimp only
    have haeval : sl2Act (R := R) A γ
        (Polynomial.aeval (sl2Act (R := R) A γ₀ (y A)) (Polynomial.Chebyshev.C R (g : ℤ))) =
        Polynomial.aeval (sl2Act (R := R) A (γ * γ₀) (y A))
          (Polynomial.Chebyshev.C R (g : ℤ)) := by
      rw [← AlgEquiv.coe_toAlgHom (sl2Act A γ), ← Polynomial.aeval_algHom_apply,
        AlgEquiv.coe_toAlgHom, ← AlgEquiv.mul_apply, ← map_mul]
    rw [hpq'.1, hpq'.2, haeval]
    exact (torusCurve_eq_of_coprime_sl2 (A := A) (γ := γ * γ₀) (d := (g : ℤ))
      (hcol := Or.inl ⟨rfl, rfl⟩)).symm

@[simp]
theorem torusCurve_neg (A : Rˣ) (p q : ℤ) :
    torusCurve (R := R) A (-p) (-q) = torusCurve A p q := by
  have h := sl2Act_torusCurve (R := R) A (-1 : SL(2, ℤ)) p q
  rw [sl2Act_neg, map_one, AlgEquiv.one_apply] at h
  simpa using h.symm

@[simp]
theorem torusCurve_zero_one (A : Rˣ) : torusCurve (R := R) A 0 1 = y A := by
  have h := torusCurve_eq_of_coprime_sl2 (R := R) (A := A) (p := 0) (q := 1) (d := 1)
    (γ := (1 : SL(2, ℤ))) (Or.inl ⟨rfl, rfl⟩)
  simpa using h

@[simp]
theorem torusCurve_one_zero (A : Rˣ) : torusCurve (R := R) A 1 0 = x A := by
  have h := sl2Act_torusCurve (R := R) A ModularGroup.S 0 1
  simp only [torusCurve_zero_one, sl2Act_S, sTwist_y, ModularGroup.coe_S, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero,
    mul_one, zero_add, add_zero] at h
  rw [← torusCurve_neg]
  simpa using h.symm

@[simp]
theorem torusCurve_one_one (A : Rˣ) : torusCurve (R := R) A 1 1 = z A := by
  have h := sl2Act_torusCurve (R := R) A ModularGroup.T 0 1
  simp only [torusCurve_zero_one, ← tauPlus_def, tauPlus_y, ModularGroup.coe_T, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, mul_one,
    zero_add] at h
  exact h.symm

@[simp]
theorem torusCurve_one_neg_one (A : Rˣ) : torusCurve (R := R) A 1 (-1) = zAlt A := by
  have h := sl2Act_torusCurve (R := R) A ModularGroup.S 1 1
  simp only [torusCurve_one_one, sl2Act_S, sTwist_z, ModularGroup.coe_S, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, zero_add,
    add_zero] at h
  rw [← torusCurve_neg]
  simpa using h.symm

@[simp]
theorem torusCurve_two_one (A : Rˣ) : torusCurve (R := R) A 2 1 = yAlt A := by
  have h := sl2Act_torusCurve (R := R) A ModularGroup.T 1 1
  simp only [torusCurve_one_one, ← tauPlus_def, tauPlus_z, ModularGroup.coe_T, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one,
    zero_add] at h
  simpa using h.symm

@[simp]
theorem torusCurve_one_two (A : Rˣ) : torusCurve (R := R) A 1 2 = xAlt A := by
  have h := sl2Act_torusCurve (R := R) A TauCeti.ModularGroup.tPrime 1 1
  simp only [torusCurve_one_one, ← tauMinus_def, tauMinus_z, TauCeti.ModularGroup.coe_tPrime,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one,
    add_zero] at h
  simpa using h.symm

/-- Chebyshev cabling relation $C_k(\binom{p}{q}_T) = \binom{k p}{k q}_T$ for all $k, p, q \in
\mathbb{Z}$. -/
@[simp]
theorem aeval_chebyshev_C_torusCurve (A : Rˣ) (k p q : ℤ) :
    Polynomial.aeval (torusCurve (R := R) A p q) (Polynomial.Chebyshev.C R k) =
      torusCurve A (k * p) (k * q) := by
  by_cases h0 : p = 0 ∧ q = 0
  · rcases h0 with ⟨rfl, rfl⟩
    rw [mul_zero, torusCurve_zero_zero, ← Algebra.algebraMap_eq_smul_one]
    change Polynomial.aeval ((Algebra.ofId R (PuncturedTorusSkein R A)) 2)
        (Polynomial.Chebyshev.C R k) = Algebra.ofId R (PuncturedTorusSkein R A) 2
    rw [Polynomial.aeval_algHom_apply]
    dsimp
    rw [Polynomial.Chebyshev.C_eval_two]
  · rw [torusCurve, dite_eq_right h0]
    set g : ℕ := Int.gcd p q
    set p₀ : ℤ := p / (g : ℤ)
    set q₀ : ℤ := q / (g : ℤ)
    set γ₀ : SL(2, ℤ) := TorusSkein.coprimeSL2 p₀ q₀ (coprime_of_div_gcd h0)
    have hp : (g : ℤ) * p₀ = p := Int.mul_ediv_cancel' (Int.gcd_dvd_left p q)
    have hq : (g : ℤ) * q₀ = q := Int.mul_ediv_cancel' (Int.gcd_dvd_right p q)
    rw [← Polynomial.aeval_comp, ← Polynomial.Chebyshev.C_mul]
    have hcol : ((γ₀ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = p₀ ∧
        (γ₀ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = q₀) := ⟨rfl, rfl⟩
    rw [← torusCurve_eq_of_coprime_sl2 (A := A) (d := k * (g : ℤ)) (Or.inl hcol), mul_assoc, hp,
      mul_assoc, hq]

/-- Puncture filling sends $\binom{p}{q}_T \in K_A(\Sigma_{1,1})$ to the Frohman--Gelca curve
element $(p, q)_T \in K_A(T^2)$. -/
@[simp]
theorem fillPunctureAlgHom_torusCurve (A : Rˣ) (p q : ℤ) :
    fillPunctureAlgHom A (torusCurve A p q) = TorusSkein.curve R A p q := by
  by_cases h0 : p = 0 ∧ q = 0
  · rcases h0 with ⟨rfl, rfl⟩
    simp [TorusSkein.emptyLink_eq_one]
  · rw [torusCurve, dite_eq_right h0]
    set g : ℕ := Int.gcd p q
    set p₀ : ℤ := p / (g : ℤ)
    set q₀ : ℤ := q / (g : ℤ)
    dsimp only
    rw [← Polynomial.aeval_algHom_apply, fillPunctureAlgHom_sl2Act, fillPunctureAlgHom_y,
      ← TorusSkein.longitude_def, TorusSkein.sl2Act_coprimeSL2_longitude,
      TorusSkein.aeval_chebyshev_C_curve, Int.mul_ediv_cancel' (Int.gcd_dvd_left p q),
      Int.mul_ediv_cancel' (Int.gcd_dvd_right p q)]

/-- Multiplication of parallel Chebyshev curves ($p s - r q = 0$) satisfies exact product-to-sum
with zero $\eta$-discrepancy. -/
theorem torusCurve_mul_det_zero (A : Rˣ) {p q r s : ℤ} (hdet : p * s - r * q = 0) :
    torusCurve (R := R) A p q * torusCurve A r s =
      torusCurve A (p + r) (q + s) + torusCurve A (p - r) (q - s) := by
  by_cases hpq : p = 0 ∧ q = 0
  · rcases hpq with ⟨rfl, rfl⟩
    simp [two_smul, add_mul]
  · by_cases hrs : r = 0 ∧ s = 0
    · rcases hrs with ⟨rfl, rfl⟩
      simp [two_smul, mul_add]
    · set g₁ : ℕ := Int.gcd p q
      set g₂ : ℕ := Int.gcd r s
      set p₀ : ℤ := p / (g₁ : ℤ)
      set q₀ : ℤ := q / (g₁ : ℤ)
      set r₀ : ℤ := r / (g₂ : ℤ)
      set s₀ : ℤ := s / (g₂ : ℤ)
      have hg₁ : (g₁ : ℤ) ≠ 0 := by exact_mod_cast mt Int.gcd_eq_zero_iff.mp hpq
      have hg₂ : (g₂ : ℤ) ≠ 0 := by exact_mod_cast mt Int.gcd_eq_zero_iff.mp hrs
      have hp : (g₁ : ℤ) * p₀ = p := Int.mul_ediv_cancel' (Int.gcd_dvd_left p q)
      have hq : (g₁ : ℤ) * q₀ = q := Int.mul_ediv_cancel' (Int.gcd_dvd_right p q)
      have hr : (g₂ : ℤ) * r₀ = r := Int.mul_ediv_cancel' (Int.gcd_dvd_left r s)
      have hs : (g₂ : ℤ) * s₀ = s := Int.mul_ediv_cancel' (Int.gcd_dvd_right r s)
      have hdet0 : p₀ * s₀ - r₀ * q₀ = 0 := by
        have hm : ((g₁ : ℤ) * (g₂ : ℤ)) * (p₀ * s₀ - r₀ * q₀) = 0 := by
          calc ((g₁ : ℤ) * (g₂ : ℤ)) * (p₀ * s₀ - r₀ * q₀)
              = ((g₁ : ℤ) * p₀) * ((g₂ : ℤ) * s₀) - ((g₂ : ℤ) * r₀) * ((g₁ : ℤ) * q₀) := by ring
            _ = p * s - r * q := by rw [hp, hq, hr, hs]
            _ = 0 := hdet
        exact (mul_eq_zero.mp hm).resolve_left (mul_ne_zero hg₁ hg₂)
      have hpar : (p₀ = r₀ ∧ q₀ = s₀) ∨ (p₀ = -r₀ ∧ q₀ = -s₀) := by
        have hbez := Int.gcd_eq_gcd_ab r₀ s₀
        have hcop_rs : Int.gcd r₀ s₀ = 1 := coprime_of_div_gcd hrs
        rw [hcop_rs, Nat.cast_one] at hbez
        set k : ℤ := r₀.gcdA s₀ * p₀ + r₀.gcdB s₀ * q₀
        have hk_p : p₀ = k * r₀ := by
          calc p₀ = p₀ * 1 := (mul_one p₀).symm
            _ = p₀ * (r₀ * r₀.gcdA s₀ + s₀ * r₀.gcdB s₀) := by rw [hbez]
            _ = k * r₀ + r₀.gcdB s₀ * (p₀ * s₀ - r₀ * q₀) := by dsimp [k]; ring
            _ = k * r₀ := by rw [hdet0, mul_zero, add_zero]
        have hk_q : q₀ = k * s₀ := by
          calc q₀ = q₀ * 1 := (mul_one q₀).symm
            _ = q₀ * (r₀ * r₀.gcdA s₀ + s₀ * r₀.gcdB s₀) := by rw [hbez]
            _ = k * s₀ - r₀.gcdA s₀ * (p₀ * s₀ - r₀ * q₀) := by dsimp [k]; ring
            _ = k * s₀ := by rw [hdet0, mul_zero, sub_zero]
        have hcop_pq : Int.gcd p₀ q₀ = 1 := coprime_of_div_gcd hpq
        have hkdvd : k ∣ 1 := by
          have hd : k.natAbs ∣ Int.gcd p₀ q₀ :=
            Int.dvd_gcd (Int.natAbs_dvd.mpr ⟨r₀, hk_p⟩) (Int.natAbs_dvd.mpr ⟨s₀, hk_q⟩)
          rw [hcop_pq] at hd
          have h1 : k.natAbs = 1 := Nat.dvd_one.mp hd
          rcases Int.natAbs_eq k with hk | hk
          · rw [hk, h1]; exact dvd_refl 1
          · rw [hk, h1]; exact ⟨-1, by ring⟩
        rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hkdvd) with hk1 | hk1
        · left; rw [hk1, one_mul] at hk_p hk_q; exact ⟨hk_p, hk_q⟩
        · right; rw [hk1, neg_one_mul] at hk_p hk_q; exact ⟨hk_p, hk_q⟩
      have hmul (m k : ℤ) : torusCurve (R := R) A (m * p₀) (m * q₀) *
          torusCurve A (k * p₀) (k * q₀) =
            torusCurve A ((m + k) * p₀) ((m + k) * q₀) +
              torusCurve A ((m - k) * p₀) ((m - k) * q₀) := by
        rw [← aeval_chebyshev_C_torusCurve A m, ← aeval_chebyshev_C_torusCurve A k, ← map_mul,
          Polynomial.Chebyshev.C_mul_C, map_add, aeval_chebyshev_C_torusCurve,
          aeval_chebyshev_C_torusCurve]
      rcases hpar with ⟨hpr, hqs⟩ | ⟨hpr, hqs⟩
      · have hres := hmul (g₁ : ℤ) (g₂ : ℤ)
        rw [add_mul, sub_mul, add_mul, sub_mul] at hres
        have hr' : (g₂ : ℤ) * p₀ = r := by rw [hpr, hr]
        have hs' : (g₂ : ℤ) * q₀ = s := by rw [hqs, hs]
        simpa [hp, hq, hr', hs'] using hres
      · have hres := hmul (g₁ : ℤ) (-(g₂ : ℤ))
        rw [add_mul, sub_mul, add_mul, sub_mul] at hres
        have hr' : -(g₂ : ℤ) * p₀ = r := by rw [hpr, neg_mul, mul_neg, neg_neg, hr]
        have hs' : -(g₂ : ℤ) * q₀ = s := by rw [hqs, neg_mul, mul_neg, neg_neg, hs]
        rw [hp, hq, hr', hs'] at hres
        exact hres

/-- Multiplication of once-intersecting Chebyshev curves ($|p s - r q| = 1$) satisfies exact
Frohman--Gelca product-to-sum with zero $\eta$-discrepancy. -/
theorem torusCurve_mul_det_one (A : Rˣ) {p q r s : ℤ} (hdet : (p * s - r * q).natAbs = 1) :
    torusCurve (R := R) A p q * torusCurve A r s =
      (A ^ (p * s - r * q) : Rˣ) • torusCurve A (p + r) (q + s) +
        (A ^ (-(p * s - r * q)) : Rˣ) • torusCurve A (p - r) (q - s) := by
  rcases Int.natAbs_eq (p * s - r * q) with h1 | h1
  · have hpos : p * s - r * q = 1 := by omega
    let γ : SL(2, ℤ) := ⟨!![p, r; q, s], by rw [Matrix.det_fin_two]; exact hpos⟩
    have hxy := congr_arg (sl2Act (R := R) A γ) (x_mul_y (R := R) A)
    rw [map_mul, map_add, map_smul, map_smul, ← torusCurve_one_zero A, ← torusCurve_zero_one A,
      ← torusCurve_one_one A, ← torusCurve_one_neg_one A] at hxy
    simp only [sl2Act_torusCurve] at hxy
    have hγ00 : (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = p := rfl
    have hγ01 : (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = r := rfl
    have hγ10 : (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = q := rfl
    have hγ11 : (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = s := rfl
    simp only [hγ00, hγ01, hγ10, hγ11, mul_one, mul_zero, add_zero, zero_add, mul_neg,
      ← sub_eq_add_neg] at hxy
    rw [hpos, zpow_one, show -(1 : ℤ) = (-1 : ℤ) from rfl, _root_.zpow_neg_one,
      Units.smul_def, Units.smul_def]
    exact hxy
  · have hneg : p * s - r * q = -1 := by omega
    let γ : SL(2, ℤ) := ⟨!![r, p; s, q], by
      rw [Matrix.det_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      omega⟩
    have hyx := congr_arg (sl2Act (R := R) A γ) (y_mul_x (R := R) A)
    rw [map_mul, map_add, map_smul, map_smul, ← torusCurve_one_zero A, ← torusCurve_zero_one A,
      ← torusCurve_one_one A, ← torusCurve_one_neg_one A] at hyx
    simp only [sl2Act_torusCurve] at hyx
    have hγ00 : (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = r := rfl
    have hγ01 : (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = p := rfl
    have hγ10 : (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = s := rfl
    have hγ11 : (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = q := rfl
    simp only [hγ00, hγ01, hγ10, hγ11, mul_one, mul_zero, add_zero, zero_add, mul_neg] at hyx
    have hdiff1 : torusCurve (R := R) A (r + (-p)) (s + (-q)) = torusCurve A (p - r) (q - s) := by
      rw [← torusCurve_neg A (p - r) (q - s)]
      congr 1 <;> ring
    have hdiff2 : torusCurve (R := R) A (r + p) (s + q) = torusCurve A (p + r) (q + s) := by
      congr 1 <;> ring
    rw [hdiff1, hdiff2, add_comm (A.val • _)] at hyx
    rw [hneg, show -(-1 : ℤ) = (1 : ℤ) from rfl, _root_.zpow_neg_one, zpow_one,
      Units.smul_def, Units.smul_def]
    exact hyx

/-- Modified Chebyshev curve element $\binom{p}{q}_{T'} \in K_A(\Sigma_{1,1})$, equal to $1$ at
$(0, 0)$ and $\binom{p}{q}_T$ everywhere else. -/
noncomputable def torusCurvePrime (A : Rˣ) (p q : ℤ) : PuncturedTorusSkein R A :=
  if p = 0 ∧ q = 0 then 1 else torusCurve A p q

/-- Definitional formula for `torusCurvePrime`. -/
theorem torusCurvePrime_def (A : Rˣ) (p q : ℤ) :
    torusCurvePrime (R := R) A p q = if p = 0 ∧ q = 0 then 1 else torusCurve A p q := by
  rw [torusCurvePrime]

@[simp]
theorem torusCurvePrime_zero_zero (A : Rˣ) : torusCurvePrime (R := R) A 0 0 = 1 := by
  simp [torusCurvePrime_def]

@[simp]
theorem torusCurvePrime_of_ne {A : Rˣ} {p q : ℤ} (h : p ≠ 0 ∨ q ≠ 0) :
    torusCurvePrime (R := R) A p q = torusCurve A p q := by
  rw [torusCurvePrime_def, ite_eq_right (by tauto)]

@[simp]
theorem torusCurvePrime_neg (A : Rˣ) (p q : ℤ) :
    torusCurvePrime (R := R) A (-p) (-q) = torusCurvePrime A p q := by
  by_cases h : p = 0 ∧ q = 0
  · rcases h with ⟨rfl, rfl⟩; simp
  · rw [torusCurvePrime_of_ne (by omega), torusCurvePrime_of_ne (by omega), torusCurve_neg]

@[simp]
theorem sl2Act_torusCurvePrime (A : Rˣ) (γ : SL(2, ℤ)) (p q : ℤ) :
    sl2Act (R := R) A γ (torusCurvePrime A p q) =
      torusCurvePrime A
        ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * p + (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * q)
        ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * p + (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * q) := by
  by_cases h : p = 0 ∧ q = 0
  · rcases h with ⟨rfl, rfl⟩; simp
  · have h' :
        (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * p + (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * q ≠ 0 ∨
        (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * p + (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * q ≠ 0 := by
      by_contra hz
      push Not at hz
      have hdet : (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 -
          (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 1 := by
        rw [← Matrix.det_fin_two]; exact γ.prop
      apply h
      constructor
      · linear_combination (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * hz.1 -
          (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * hz.2 - p * hdet
      · linear_combination -(γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * hz.1 +
          (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * hz.2 - q * hdet
    rw [torusCurvePrime_of_ne (by tauto), torusCurvePrime_of_ne h', sl2Act_torusCurve]

@[simp]
theorem fillPunctureAlgHom_torusCurvePrime (A : Rˣ) (p q : ℤ) :
    fillPunctureAlgHom A (torusCurvePrime A p q) =
      if p = 0 ∧ q = 0 then 1 else TorusSkein.curve R A p q := by
  by_cases h : p = 0 ∧ q = 0
  · simp [h]
  · rw [torusCurvePrime_of_ne (by tauto), ite_eq_right h, fillPunctureAlgHom_torusCurve]

end ChebyshevCurves

end PuncturedTorusSkein

end KnotTheory
