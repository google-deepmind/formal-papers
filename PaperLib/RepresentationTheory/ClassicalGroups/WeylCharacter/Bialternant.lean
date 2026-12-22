/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.Topology.Instances.Complex
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Dimension
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Laurent

import TauCeti.Data.Fin.StrictAnti

/-!
# Polynomial Bialternant Quotients, Chebyshev Families, and the `GL(n)` Weyl Character Bridge

Foundational algebraic and analytic engine for Weyl character formulas across classical groups
(`GL`, `Sp`, `SO(2n)`, `Spin(2n)`, `SO(2n+1)`), built directly on `TauCeti`'s canonical
representation theory (`TauCeti.rationalWeylFDRep`, `TauCeti.weylDimension`, `TauCeti.alternant`,
`TauCeti.diagramSchurPoly_mul_alternant`).

## Main declarations

* **Bialternant quotient**: `TauCeti.alternant_staircase_eq_prod_sub`, `TauCeti.bialternantMatrix`,
  `TauCeti.betaDiagram`, `TauCeti.strictAnti_comp_sort`, `TauCeti.alternantQuotientTerm`,
  `TauCeti.bialternantQuotient`, `TauCeti.isSymmetric_bialternantQuotient`,
  `TauCeti.det_bialternantMatrix_eq_mul_alternant`, `TauCeti.map_bialternantQuotient`,
  `TauCeti.det_aeval_bialternant_eq_mul_prod_sub`, `TauCeti.det_eval_bialternant_eq_mul_prod_sub`,
  `TauCeti.bialternantQuotient_unique`, `TauCeti.eq_bialternantQuotient_of_mul_alternant_eq`,
  `TauCeti.continuous_eval_bialternantQuotient`.
* **Chebyshev families**: `TauCeti.chebyshevS`, `TauCeti.chebyshevC`, `TauCeti.chebyshevOdd`,
  `TauCeti.chebyshevSpinPlus`, Laurent formulas (`TauCeti.sub_inv_mul_aeval_chebyshevS`,
  `TauCeti.aeval_chebyshevC`, `TauCeti.sub_inv_mul_aeval_chebyshevOdd`,
  `TauCeti.add_inv_mul_aeval_chebyshevSpinPlus`), values at `2`, Mathlib bridges
  (`TauCeti.chebyshevS_eq_mathlib`, `TauCeti.chebyshevC_eq_mathlib`), monicity/degree/nonvanishing.
* **`GL(n, K)` Weyl bridge**: `TauCeti.glRho`, `TauCeti.glAlternantMatrix`, `TauCeti.glWeylNum`,
  `TauCeti.glWeylDenom`, `TauCeti.glWeylDenom_eq_prod_sub`, `TauCeti.glWeylDenom_ne_zero_iff`,
  `TauCeti.char_rationalWeylFDRep_diagGL_mul_glWeylDenom`,
  `TauCeti.char_rationalWeylFDRep_diagGL_eq_div_of_ne_zero`,
  `TauCeti.char_rationalWeylFDRep_diagGL_eq_div`, `TauCeti.char_rationalWeylFDRep_diagGL_one`,
  `TauCeti.tendsto_char_rationalWeylFDRep_diagGL`, `TauCeti.tendsto_glWeylNum_div_glWeylDenom`.
* **Non-vacuity witnesses (`n = 2`)**: `TauCeti.stdWeightTwo`, `TauCeti.glWeylDenom_two`,
  `TauCeti.glWeylNum_stdWeightTwo`, `TauCeti.char_rationalWeylFDRep_stdWeightTwo_diagGL`,
  `TauCeti.bialternantQuotient_fin_two_sq_one`, `TauCeti.glWeylDenom_two_witness_pos_neg`.
-/

@[expose] public section

namespace TauCeti

open Finset

/-! ## Section 1: Universal Polynomial Bialternant Quotient Theorem -/

section Bialternant

open MvPolynomial

private theorem sub_le_of_strictAnti {n : ℕ} {η : Fin n → ℕ} (hη : StrictAnti η) (k : Fin n) :
    n - 1 - (k : ℕ) ≤ η k := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt
  let L : Fin n := ⟨n - 1, by omega⟩
  have hgap := hη.add_sub_le_nat (Fin.le_def.mpr (by dsimp [L]; omega) : k ≤ L)
  dsimp [L] at hgap; omega

/-- The unique Young diagram with at most `n` rows whose beta-numbers equal a strictly antitone
sequence `η : Fin n → ℕ`. -/
def betaDiagram {n : ℕ} {η : Fin n → ℕ} (hη : StrictAnti η) : YoungDiagram :=
  YoungDiagram.ofRowLensFin (fun j : Fin n => η j - (n - 1 - (j : ℕ)))
    (show Antitone (fun j : Fin n => η j - (n - 1 - (j : ℕ))) from fun i j hij => by
      dsimp only
      have := hη.add_sub_le_nat hij
      have := sub_le_of_strictAnti hη i; have := sub_le_of_strictAnti hη j
      have : (i : ℕ) ≤ (j : ℕ) := Fin.le_def.mp hij; have : (j : ℕ) < n := j.isLt; omega)

theorem betaDiagram_colLen_le {n : ℕ} {η : Fin n → ℕ} (hη : StrictAnti η) :
    (betaDiagram hη).colLen 0 ≤ n := YoungDiagram.colLen_zero_ofRowLensFin_le _ _

@[simp] theorem betaDiagram_betaNumber {n : ℕ} {η : Fin n → ℕ} (hη : StrictAnti η) (j : Fin n) :
    (betaDiagram hη).betaNumber n j = η j := by
  have := sub_le_of_strictAnti hη j
  rw [YoungDiagram.betaNumber_def, betaDiagram, YoungDiagram.rowLen_ofRowLensFin]; omega

/-- Sorting an injective tuple `k : Fin n → ℕ` descending gives a strictly antitone tuple. -/
theorem strictAnti_comp_sort {n : ℕ} {k : Fin n → ℕ} (hk : Function.Injective k) :
    StrictAnti (k ∘ ⇑(Tuple.sort fun i => OrderDual.toDual (k i))) :=
  (show Antitone (k ∘ ⇑(Tuple.sort fun i => OrderDual.toDual (k i))) from
    fun _ _ hij => Tuple.monotone_sort (fun i => OrderDual.toDual (k i)) hij
  ).strictAnti_of_injective (hk.comp (Equiv.injective _))

/-- The symmetric quotient `a_k / a_δ` for a single exponent tuple `k : Fin n → ℕ`: zero if `k`
has a repeated entry, and otherwise `sign(σ) • s_μ` where `σ` sorts `k` into strictly decreasing
order and `μ` is the Young diagram with beta-numbers `k ∘ σ`. -/
noncomputable def alternantQuotientTerm (n : ℕ) (R : Type*) [CommRing R] (k : Fin n → ℕ) :
    MvPolynomial (Fin n) R :=
  if hk : Function.Injective k then
    Equiv.Perm.sign (Tuple.sort fun i => OrderDual.toDual (k i)) •
      diagramSchurPoly n R (betaDiagram (strictAnti_comp_sort hk))
  else 0

variable {R : Type*} [CommRing R]

/-- The staircase alternant `a_δ` (`δ_j = n - 1 - j`) equals `∏_{i < j} (X i - X j)`. -/
theorem alternant_staircase_eq_prod_sub (n : ℕ) :
    alternant (Fin n) R (fun j => n - 1 - (j : ℕ)) =
      ∏ i : Fin n, ∏ j ∈ Ioi i, (X i - X j : MvPolynomial (Fin n) R) := by
  induction n with
  | zero => simp [alternant_def]
  | succ n ih =>
    have hbot : ∀ i, (⊥ : YoungDiagram).rowLen i = 0 := fun i => Nat.eq_zero_of_not_pos fun h =>
      YoungDiagram.notMem_bot _ (YoungDiagram.mem_iff_lt_rowLen.mpr h)
    have hbotc : (⊥ : YoungDiagram).colLen 0 = 0 := Nat.eq_zero_of_not_pos fun h =>
      YoungDiagram.notMem_bot _ (YoungDiagram.mem_iff_lt_colLen.mpr h)
    have hshapes : YoungDiagram.interlacingShapes n ⊥ = {⊥} := by
      ext ν; simp only [YoungDiagram.mem_interlacingShapes, mem_singleton]
      exact ⟨fun h => le_bot_iff.mp h.1.le, by
        rintro rfl
        exact ⟨YoungDiagram.interlacedBy_iff.mpr fun i => by simp [hbot], by simp [hbotc]⟩⟩
    have hstep : alternant (Fin (n + 1)) R (fun j => n - (j : ℕ)) =
        (∏ i : Fin n, (X i.castSucc - X (Fin.last n))) *
          rename Fin.castSucc (alternant (Fin n) R fun j => n - 1 - (j : ℕ)) := by
      simpa [hshapes, hbot, YoungDiagram.betaNumber_def] using
        alternant_eq_prod_mul_sum_interlacingShapes (R := R) n ⊥ (by simp [hbotc])
    simp only [Nat.add_sub_cancel]; rw [hstep, ih, map_prod]
    have hren : (∏ i : Fin n, rename (Fin.castSucc : Fin n → Fin (n + 1))
          (∏ j ∈ Ioi i, (X i - X j : MvPolynomial (Fin n) R))) =
        ∏ i : Fin n, ∏ j ∈ Ioi i, (X i.castSucc - X j.castSucc : MvPolynomial (Fin (n + 1)) R) :=
      prod_congr rfl fun i _ => by rw [map_prod]; exact prod_congr rfl fun j _ => by simp
    rw [hren, ← prod_mul_distrib, Fin.prod_univ_castSucc,
      show Ioi (Fin.last n) = ∅ from by ext j; simp [Fin.le_last j], prod_empty, mul_one]
    refine prod_congr rfl fun i _ => ?_
    have hioi : Ioi i.castSucc = insert (Fin.last n) ((Ioi i).map Fin.castSuccEmb) := by
      ext j; simp only [mem_Ioi, mem_insert, mem_map, Fin.castSuccEmb_apply]
      refine ⟨fun hj => ?_, fun h => h.elim (fun h => h ▸ Fin.castSucc_lt_last i)
        (fun ⟨k, hk, hkj⟩ => hkj ▸ Fin.castSucc_lt_castSucc_iff.mpr hk)⟩
      induction j using Fin.lastCases with
      | last => exact Or.inl rfl
      | cast k => exact Or.inr ⟨k, Fin.castSucc_lt_castSucc_iff.mp hj, rfl⟩
    have hnm : Fin.last n ∉ (Ioi i).map Fin.castSuccEmb := by
      simp only [mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
      exact fun k _ hk => (Fin.castSucc_lt_last k).ne hk
    rw [hioi, prod_insert hnm, prod_map]; rfl

/-- The `n × n` polynomial matrix whose `(i, j)` entry is `f i` evaluated at `X j`. -/
noncomputable def bialternantMatrix {n : ℕ} (f : Fin n → Polynomial R) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) R) :=
  Matrix.of fun i j => Polynomial.aeval (X j : MvPolynomial (Fin n) R) (f i)

theorem bialternantMatrix_def {n : ℕ} (f : Fin n → Polynomial R) :
    bialternantMatrix f =
      Matrix.of fun i j => Polynomial.aeval (X j : MvPolynomial (Fin n) R) (f i) := rfl

@[simp, grind =] theorem bialternantMatrix_apply {n : ℕ} (f : Fin n → Polynomial R) (i j : Fin n) :
    bialternantMatrix f i j = Polynomial.aeval (X j : MvPolynomial (Fin n) R) (f i) := rfl

theorem alternantQuotientTerm_eq_zero_of_not_injective {n : ℕ} {k : Fin n → ℕ}
    (hk : ¬ Function.Injective k) : alternantQuotientTerm n R k = 0 := by
  simp [alternantQuotientTerm, hk]

/-- Each single-tuple quotient term `TauCeti.alternantQuotientTerm` is symmetric. -/
theorem isSymmetric_alternantQuotientTerm (n : ℕ) (k : Fin n → ℕ) :
    (alternantQuotientTerm n R k).IsSymmetric := by
  unfold alternantQuotientTerm; split_ifs with hk
  · intro e; rw [Units.smul_def, map_zsmul, isSymmetric_diagramSchurPoly _ _ _ e, ← Units.smul_def]
  · intro e; simp

/-- Multiplying `alternantQuotientTerm n R k` by the staircase alternant recovers `alternant k`. -/
theorem alternantQuotientTerm_mul_alternant (n : ℕ) (k : Fin n → ℕ) :
    alternantQuotientTerm n R k * alternant (Fin n) R (fun j => n - 1 - (j : ℕ)) =
      alternant (Fin n) R k := by
  unfold alternantQuotientTerm; split_ifs with hk
  · set σ : Equiv.Perm (Fin n) := Tuple.sort fun i => OrderDual.toDual (k i)
    have hanti : StrictAnti (k ∘ ⇑σ) := strictAnti_comp_sort hk
    rw [smul_mul_assoc, diagramSchurPoly_mul_alternant n (betaDiagram hanti)
      (betaDiagram_colLen_le hanti),
      show (fun j : Fin n => (betaDiagram hanti).betaNumber n j) = k ∘ ⇑σ from
        funext (betaDiagram_betaNumber hanti),
      alternant_comp_perm, smul_smul, Int.units_mul_self, one_smul]
  · rw [zero_mul, alternant_eq_zero_of_not_injective hk]

/-- Changing coefficients commutes with `alternantQuotientTerm`. -/
theorem map_alternantQuotientTerm {S : Type*} [CommRing S] (φ : R →+* S) (n : ℕ) (k : Fin n → ℕ) :
    MvPolynomial.map φ (alternantQuotientTerm n R k) = alternantQuotientTerm n S k := by
  unfold alternantQuotientTerm; split_ifs with hk
  · rw [Units.smul_def, map_zsmul, map_diagramSchurPoly, ← Units.smul_def]
  · simp

/-- Explicit symmetric polynomial quotient `(bialternantMatrix f).det / a_δ`, constructed as an
`R`-linear combination of Schur polynomials `TauCeti.diagramSchurPoly n R μ`. -/
noncomputable def bialternantQuotient {n : ℕ} (f : Fin n → Polynomial R) :
    MvPolynomial (Fin n) R :=
  ∑ k ∈ Fintype.piFinset (fun i : Fin n => (f i).support),
    (∏ i : Fin n, (f i).coeff (k i)) • alternantQuotientTerm n R k

theorem bialternantQuotient_def {n : ℕ} (f : Fin n → Polynomial R) :
    bialternantQuotient f = ∑ k ∈ Fintype.piFinset (fun i : Fin n => (f i).support),
      (∏ i : Fin n, (f i).coeff (k i)) • alternantQuotientTerm n R k := rfl

/-- `bialternantQuotient f` is a symmetric polynomial in `MvPolynomial (Fin n) R`. -/
theorem isSymmetric_bialternantQuotient {n : ℕ} (f : Fin n → Polynomial R) :
    (bialternantQuotient f).IsSymmetric := fun e => by
  rw [bialternantQuotient_def, map_sum]
  exact sum_congr rfl fun k _ => by rw [map_smul, isSymmetric_alternantQuotientTerm n k e]

/-- **Universal polynomial bialternant quotient theorem**: over any commutative ring `R`, the
determinant of `(Polynomial.aeval (X j) (f i))_{i, j}` factors as `bialternantQuotient f` times
the staircase alternant `a_δ`. -/
theorem det_bialternantMatrix_eq_mul_alternant {n : ℕ} (f : Fin n → Polynomial R) :
    (bialternantMatrix f).det =
      bialternantQuotient f * alternant (Fin n) R (fun j => n - 1 - (j : ℕ)) := by
  have hrow : ∀ i j : Fin n, bialternantMatrix f i j =
      ∑ m ∈ (f i).support, C ((f i).coeff m) * (X j : MvPolynomial (Fin n) R) ^ m := fun i j => by
    rw [bialternantMatrix_apply]; conv_lhs => rw [(f i).as_sum_support_C_mul_X_pow]
    rw [map_sum]
    exact sum_congr rfl fun m _ => by simp [Polynomial.aeval_C, Polynomial.aeval_X, algebraMap_eq]
  have hdet_sum : (bialternantMatrix f).det =
      ∑ k ∈ Fintype.piFinset (fun i : Fin n => (f i).support),
        (Matrix.of fun i j =>
          C ((f i).coeff (k i)) * (X j : MvPolynomial (Fin n) R) ^ k i).det := by
    rw [Matrix.det.eq_1]
    have h := (Matrix.detRowAlternating (R := MvPolynomial (Fin n) R)
      (n := Fin n)).toMultilinearMap.map_sum_finset
        (fun i (m : ℕ) j => C ((f i).coeff m) * (X j : MvPolynomial (Fin n) R) ^ m)
        (fun i : Fin n => (f i).support)
    simp only [AlternatingMap.coe_multilinearMap] at h
    convert h using 1
    · congr 1; ext i j; rw [hrow i j, Finset.sum_apply]
    · exact sum_congr rfl fun _ _ => rfl
  rw [hdet_sum, bialternantQuotient_def, sum_mul]
  refine sum_congr rfl fun k _ => ?_
  have hterm :
      (Matrix.of fun i j => C ((f i).coeff (k i)) * (X j : MvPolynomial (Fin n) R) ^ k i).det =
        (∏ i : Fin n, (f i).coeff (k i)) • alternant (Fin n) R k := by
    change (Matrix.of fun i j => C ((f i).coeff (k i)) *
      (Matrix.of fun a b => (X b : MvPolynomial (Fin n) R) ^ k a) i j).det = _
    rw [Matrix.det_mul_column, ← Matrix.det_transpose, ← map_prod C, smul_eq_C_mul, alternant_def]
    rfl
  rw [hterm, smul_mul_assoc, alternantQuotientTerm_mul_alternant]

/-- Base-change compatibility of `bialternantQuotient` along any ring homomorphism `φ : R →+* S`. -/
theorem map_bialternantQuotient {S : Type*} [CommRing S] (φ : R →+* S) {n : ℕ}
    (f : Fin n → Polynomial R) :
    MvPolynomial.map φ (bialternantQuotient f) = bialternantQuotient (fun i => (f i).map φ) := by
  rw [bialternantQuotient_def, bialternantQuotient_def, map_sum]
  have hsub : Fintype.piFinset (fun i : Fin n => ((f i).map φ).support) ⊆
      Fintype.piFinset (fun i : Fin n => (f i).support) := fun k hk => by
    rw [Fintype.mem_piFinset] at hk ⊢; exact fun i => Polynomial.support_map_subset φ (f i) (hk i)
  rw [← sum_subset hsub]
  · refine sum_congr rfl fun k _ => ?_
    rw [smul_eq_C_mul, map_mul, map_C, map_prod, map_alternantQuotientTerm, smul_eq_C_mul]
    congr 2; exact prod_congr rfl fun i _ => (Polynomial.coeff_map φ (k i)).symm
  · intro k _ hnot
    rw [Fintype.mem_piFinset, not_forall] at hnot; obtain ⟨i, hi⟩ := hnot
    have hcoeff : φ ((f i).coeff (k i)) = 0 := by
      have : ((f i).map φ).coeff (k i) = 0 := Polynomial.notMem_support_iff.mp hi
      rwa [Polynomial.coeff_map] at this
    rw [smul_eq_C_mul, map_mul, map_C, map_prod, prod_eq_zero (mem_univ i) hcoeff, map_zero,
      zero_mul]

/-- Evaluation of the universal bialternant factorization over any `R`-algebra `S`. -/
theorem det_aeval_bialternant_eq_mul_prod_sub {S : Type*} [CommRing S] [Algebra R S] {n : ℕ}
    (f : Fin n → Polynomial R) (y : Fin n → S) :
    (Matrix.of fun i j => Polynomial.aeval (y j) (f i)).det =
      MvPolynomial.aeval y (bialternantQuotient f) * ∏ i : Fin n, ∏ j ∈ Ioi i, (y i - y j) := by
  have h := congrArg (MvPolynomial.aeval y) (det_bialternantMatrix_eq_mul_alternant f)
  rw [AlgHom.map_det, map_mul, alternant_staircase_eq_prod_sub] at h
  have hlhs : (MvPolynomial.aeval y).toRingHom.mapMatrix (bialternantMatrix f) =
      Matrix.of fun i j => Polynomial.aeval (y j) (f i) := by
    ext i j
    change MvPolynomial.aeval y (Polynomial.aeval (X j : MvPolynomial (Fin n) R) (f i)) =
      Polynomial.aeval (y j) (f i)
    rw [← Polynomial.aeval_algHom_apply (MvPolynomial.aeval y) (X j) (f i)]; simp
  change ((MvPolynomial.aeval y).toRingHom.mapMatrix (bialternantMatrix f)).det = _ at h
  rw [hlhs] at h; rw [h]; congr 1; rw [map_prod]
  exact prod_congr rfl fun i _ => by rw [map_prod]; exact prod_congr rfl fun j _ => by simp

/-- Evaluation of the universal bialternant factorization in the base ring `R`. -/
theorem det_eval_bialternant_eq_mul_prod_sub {n : ℕ} (f : Fin n → Polynomial R) (y : Fin n → R) :
    (Matrix.of fun i j => (f i).eval (y j)).det =
      MvPolynomial.eval y (bialternantQuotient f) * ∏ i : Fin n, ∏ j ∈ Ioi i, (y i - y j) := by
  simpa [MvPolynomial.aeval_eq_eval, Polynomial.aeval_def, Polynomial.eval₂_id] using
    det_aeval_bialternant_eq_mul_prod_sub (R := R) (S := R) f y

/-- Uniqueness of division by the staircase alternant over an integral domain `R`. -/
theorem bialternantQuotient_unique [IsDomain R] {n : ℕ} {p q : MvPolynomial (Fin n) R}
    (h : p * alternant (Fin n) R (fun j => n - 1 - (j : ℕ)) =
      q * alternant (Fin n) R (fun j => n - 1 - (j : ℕ))) : p = q :=
  mul_right_cancel₀ (alternant_ne_zero_of_injective (injective_staircase n)) h

/-- Characterization of `bialternantQuotient f` over an integral domain `R`. -/
theorem eq_bialternantQuotient_of_mul_alternant_eq [IsDomain R] {n : ℕ}
    (f : Fin n → Polynomial R) {p : MvPolynomial (Fin n) R}
    (hp : p * alternant (Fin n) R (fun j => n - 1 - (j : ℕ)) = (bialternantMatrix f).det) :
    p = bialternantQuotient f :=
  bialternantQuotient_unique (hp.trans (det_bialternantMatrix_eq_mul_alternant f))

private theorem continuous_aeval_mvPolynomial {n : ℕ} {S : Type*} [CommRing S] [Algebra S ℂ]
    (p : MvPolynomial (Fin n) S) : Continuous (fun y : Fin n → ℂ => MvPolynomial.aeval y p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [aeval_C]; exact continuous_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, aeval_X]; exact hp.mul (continuous_apply i)

/-- Complex evaluation of `bialternantQuotient f` is continuous on `Fin n → ℂ`. -/
theorem continuous_eval_bialternantQuotient {n : ℕ} {S : Type*} [CommRing S] [Algebra S ℂ]
    (f : Fin n → Polynomial S) :
    Continuous (fun y : Fin n → ℂ => MvPolynomial.aeval y (bialternantQuotient f)) :=
  continuous_aeval_mvPolynomial (bialternantQuotient f)

end Bialternant

/-! ## Section 2: Four Integral Chebyshev-Type Polynomial Families -/

section Chebyshev

open Polynomial

private theorem unit_mul_inv {K : Type*} [CommRing K] (u : Kˣ) :
    (u : K) * ((u⁻¹ : Kˣ) : K) = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]

private theorem unit_sq_mul_inv_sq {K : Type*} [CommRing K] (u : Kˣ) :
    (u : K) ^ 2 * ((u⁻¹ : Kˣ) : K) ^ 2 = 1 := by rw [← mul_pow, unit_mul_inv, one_pow]

private theorem mul_sq_pow {K : Type*} [CommRing K] (z : K) (m : ℕ) :
    z * (z ^ 2) ^ m = z ^ (2 * m + 1) := by rw [← pow_mul, ← pow_succ']

private theorem mul_aeval_of_chebyshev_rec {K : Type*} [CommRing K] {P : ℕ → Polynomial ℤ}
    (hrec : ∀ m, P (m + 2) = X * P (m + 1) - P m) {c a b x y : K} (hxy : x * y = 1)
    (h0 : c * aeval (x + y) (P 0) = a + b) (h1 : c * aeval (x + y) (P 1) = a * x + b * y)
    (m : ℕ) : c * aeval (x + y) (P m) = a * x ^ m + b * y ^ m := by
  induction m using Nat.twoStepInduction with
  | zero => simpa using h0
  | one => simpa using h1
  | more m ih₀ ih₁ =>
    rw [hrec, map_sub, map_mul, aeval_X]
    have hstep : c * ((x + y) * aeval (x + y) (P (m + 1)) - aeval (x + y) (P m)) =
        (x + y) * (c * aeval (x + y) (P (m + 1))) - c * aeval (x + y) (P m) := by ring
    rw [hstep, ih₁, ih₀]; linear_combination (a * x ^ m + b * y ^ m) * hxy

private theorem monic_and_degree_of_chebyshev_rec {P : ℕ → Polynomial ℤ}
    (hrec : ∀ m, P (m + 2) = X * P (m + 1) - P m) {d : ℕ}
    (h0 : (P 0).Monic ∧ (P 0).degree = WithBot.some d)
    (h1 : (P 1).Monic ∧ (P 1).degree = WithBot.some (d + 1)) (m : ℕ) :
    (P m).Monic ∧ (P m).degree = WithBot.some (d + m) := by
  induction m using Nat.twoStepInduction with
  | zero => simpa using h0
  | one => simpa using h1
  | more m ih₀ ih₁ =>
    rw [hrec]
    have hmonX : (X * P (m + 1)).Monic := monic_X.mul ih₁.1
    have hdegX : (X * P (m + 1)).degree = WithBot.some (d + (m + 2)) := by
      rw [degree_mul, degree_X, ih₁.2]; exact congrArg WithBot.some (by dsimp; omega)
    have hlt : (P m).degree < (X * P (m + 1)).degree := by
      rw [ih₀.2, hdegX]; exact WithBot.coe_lt_coe.mpr (by omega)
    exact ⟨hmonX.sub_of_left hlt, by rw [degree_sub_eq_left_of_degree_lt hlt, hdegX]⟩

/-- Rescaled Chebyshev polynomials of the second kind (shifted index): `0 ↦ 0`, `1 ↦ 1`,
`m + 2 ↦ X * chebyshevS (m + 1) - chebyshevS m`. -/
noncomputable def chebyshevS : ℕ → Polynomial ℤ
  | 0 => 0
  | 1 => 1
  | m + 2 => X * chebyshevS (m + 1) - chebyshevS m

@[simp, grind =] theorem chebyshevS_zero : chebyshevS 0 = 0 := rfl

@[simp, grind =] theorem chebyshevS_one : chebyshevS 1 = 1 := rfl

@[simp, grind =] theorem chebyshevS_add_two (m : ℕ) :
    chebyshevS (m + 2) = X * chebyshevS (m + 1) - chebyshevS m := rfl

theorem chebyshevS_two : chebyshevS 2 = X := by simp

/-- Bridge to Mathlib's `Polynomial.Chebyshev.S`: `chebyshevS m = S ℤ (m - 1)`. -/
theorem chebyshevS_eq_mathlib (m : ℕ) : chebyshevS m = Chebyshev.S ℤ ((m : ℤ) - 1) := by
  induction m using Nat.twoStepInduction with
  | zero => simp [Chebyshev.S_neg_one]
  | one => simp
  | more m ih₀ ih₁ =>
    rw [chebyshevS_add_two, ih₀, ih₁]
    have h := Chebyshev.S_add_two ℤ ((m : ℤ) - 1)
    rw [show ((m : ℤ) - 1) + 2 = ((m + 2 : ℕ) : ℤ) - 1 by omega,
      show ((m : ℤ) - 1) + 1 = ((m + 1 : ℕ) : ℤ) - 1 by omega] at h
    exact h.symm

/-- Laurent evaluation identity for `chebyshevS` over an arbitrary commutative ring `K`. -/
theorem sub_inv_mul_aeval_chebyshevS {K : Type*} [CommRing K] (u : Kˣ) (m : ℕ) :
    ((u : K) - ((u⁻¹ : Kˣ) : K)) * aeval ((u : K) + ((u⁻¹ : Kˣ) : K)) (chebyshevS m) =
      (u : K) ^ m - ((u⁻¹ : Kˣ) : K) ^ m := by
  simpa [sub_eq_add_neg] using mul_aeval_of_chebyshev_rec chebyshevS_add_two (unit_mul_inv u)
    (c := (u : K) - ↑u⁻¹) (a := (1 : K)) (b := -1) (by simp) (by simp; ring) m

@[simp] theorem chebyshevS_eval_two (m : ℕ) : (chebyshevS m).eval 2 = (m : ℤ) := by
  rw [chebyshevS_eq_mathlib, Chebyshev.S_eval_two]; simp

private theorem monic_and_degree_chebyshevS_succ (m : ℕ) :
    (chebyshevS (m + 1)).Monic ∧ (chebyshevS (m + 1)).degree = WithBot.some m := by
  simpa [Nat.zero_add] using monic_and_degree_of_chebyshev_rec (P := fun k => chebyshevS (k + 1))
    (fun k => chebyshevS_add_two (k + 1)) (d := 0) ⟨monic_one, degree_one⟩
    ⟨by rw [show chebyshevS 2 = X from chebyshevS_two]; exact monic_X,
      by rw [show chebyshevS 2 = X from chebyshevS_two]; exact degree_X⟩ m

theorem monic_chebyshevS_succ (m : ℕ) : (chebyshevS (m + 1)).Monic :=
  (monic_and_degree_chebyshevS_succ m).1

theorem degree_chebyshevS_succ (m : ℕ) : (chebyshevS (m + 1)).degree = WithBot.some m :=
  (monic_and_degree_chebyshevS_succ m).2

@[simp] theorem natDegree_chebyshevS_succ (m : ℕ) : (chebyshevS (m + 1)).natDegree = m :=
  natDegree_eq_of_degree_eq_some (degree_chebyshevS_succ m)

theorem chebyshevS_ne_zero {m : ℕ} (hm : m ≠ 0) : chebyshevS m ≠ 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm; exact (monic_chebyshevS_succ k).ne_zero

private theorem degree_chebyshevS_lt_succ (m : ℕ) :
    (chebyshevS m).degree < (chebyshevS (m + 1)).degree := by
  cases m with
  | zero => rw [chebyshevS_zero, degree_zero, degree_chebyshevS_succ]; exact WithBot.bot_lt_coe 0
  | succ k => rw [degree_chebyshevS_succ, degree_chebyshevS_succ]
              exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self k)

/-- Rescaled Chebyshev polynomials of the first kind (Vieta–Lucas polynomials): `0 ↦ 2`, `1 ↦ X`,
`m + 2 ↦ X * chebyshevC (m + 1) - chebyshevC m`. -/
noncomputable def chebyshevC : ℕ → Polynomial ℤ
  | 0 => 2
  | 1 => X
  | m + 2 => X * chebyshevC (m + 1) - chebyshevC m

@[simp, grind =] theorem chebyshevC_zero : chebyshevC 0 = 2 := rfl

@[simp, grind =] theorem chebyshevC_one : chebyshevC 1 = X := rfl

@[simp, grind =] theorem chebyshevC_add_two (m : ℕ) :
    chebyshevC (m + 2) = X * chebyshevC (m + 1) - chebyshevC m := rfl

theorem chebyshevC_two : chebyshevC 2 = X ^ 2 - 2 := by simp [sq]

/-- Bridge to Mathlib's `Polynomial.Chebyshev.C`: `chebyshevC m = C ℤ m`. -/
theorem chebyshevC_eq_mathlib (m : ℕ) : chebyshevC m = Chebyshev.C ℤ m := by
  induction m using Nat.twoStepInduction with
  | zero | one => simp
  | more m ih₀ ih₁ =>
    rw [chebyshevC_add_two, ih₀, ih₁]
    have h := Chebyshev.C_add_two ℤ (m : ℤ); push_cast at h ⊢; exact h.symm

/-- Laurent evaluation identity for `chebyshevC` over an arbitrary commutative ring `K`. -/
theorem aeval_chebyshevC {K : Type*} [CommRing K] (u : Kˣ) (m : ℕ) :
    aeval ((u : K) + ((u⁻¹ : Kˣ) : K)) (chebyshevC m) = (u : K) ^ m + ((u⁻¹ : Kˣ) : K) ^ m := by
  simpa using mul_aeval_of_chebyshev_rec chebyshevC_add_two (unit_mul_inv u) (c := (1 : K))
    (a := 1) (b := 1) (by rw [chebyshevC_zero, map_ofNat]; ring) (by simp) m

@[simp] theorem chebyshevC_eval_two (m : ℕ) : (chebyshevC m).eval 2 = 2 := by
  rw [chebyshevC_eq_mathlib, Chebyshev.C_eval_two]

private theorem monic_and_degree_chebyshevC_succ (m : ℕ) :
    (chebyshevC (m + 1)).Monic ∧ (chebyshevC (m + 1)).degree = WithBot.some (m + 1) := by
  have h2lt : (2 : Polynomial ℤ).degree < (X ^ 2 : Polynomial ℤ).degree := by
    rw [degree_X_pow]; exact lt_of_le_of_lt degree_C_le (by decide)
  have h2 : (chebyshevC 2).Monic ∧ (chebyshevC 2).degree = WithBot.some 2 := by
    rw [chebyshevC_two]
    exact ⟨(monic_X_pow 2).sub_of_left h2lt,
      by rw [degree_sub_eq_left_of_degree_lt h2lt, degree_X_pow]; rfl⟩
  simpa [add_comm] using monic_and_degree_of_chebyshev_rec (P := fun k => chebyshevC (k + 1))
    (fun k => chebyshevC_add_two (k + 1)) (d := 1) ⟨monic_X, degree_X⟩ h2 m

theorem monic_chebyshevC_succ (m : ℕ) : (chebyshevC (m + 1)).Monic :=
  (monic_and_degree_chebyshevC_succ m).1

@[simp] theorem natDegree_chebyshevC (m : ℕ) : (chebyshevC m).natDegree = m := by
  cases m with
  | zero => simp [chebyshevC_zero]
  | succ m => exact natDegree_eq_of_degree_eq_some (monic_and_degree_chebyshevC_succ m).2

theorem chebyshevC_ne_zero (m : ℕ) : chebyshevC m ≠ 0 := fun h => by
  have h2 := chebyshevC_eval_two m; rw [h, eval_zero] at h2; omega

/-- Chebyshev-type polynomials of the third kind (odd-orthogonal `B_n` numerators):
`0 ↦ 1`, `1 ↦ X + 1`, `m + 2 ↦ X * chebyshevOdd (m + 1) - chebyshevOdd m`. -/
noncomputable def chebyshevOdd : ℕ → Polynomial ℤ
  | 0 => 1
  | 1 => X + 1
  | m + 2 => X * chebyshevOdd (m + 1) - chebyshevOdd m

@[simp, grind =] theorem chebyshevOdd_zero : chebyshevOdd 0 = 1 := rfl

@[simp, grind =] theorem chebyshevOdd_one : chebyshevOdd 1 = X + 1 := rfl

@[simp, grind =] theorem chebyshevOdd_add_two (m : ℕ) :
    chebyshevOdd (m + 2) = X * chebyshevOdd (m + 1) - chebyshevOdd m := rfl

/-- Exact sum identity `chebyshevOdd m = chebyshevS (m + 1) + chebyshevS m`. -/
theorem chebyshevOdd_eq_chebyshevS_add (m : ℕ) :
    chebyshevOdd m = chebyshevS (m + 1) + chebyshevS m := by
  induction m using Nat.twoStepInduction with
  | zero | one => simp
  | more m ih₀ ih₁ =>
    rw [chebyshevOdd_add_two, ih₀, ih₁]
    linear_combination -(chebyshevS_add_two (m + 1)) - chebyshevS_add_two m

/-- Laurent evaluation identity for `chebyshevOdd` over an arbitrary commutative ring `K`. -/
theorem sub_inv_mul_aeval_chebyshevOdd {K : Type*} [CommRing K] (u : Kˣ) (m : ℕ) :
    ((u : K) - ((u⁻¹ : Kˣ) : K)) *
        aeval ((u : K) ^ 2 + ((u⁻¹ : Kˣ) : K) ^ 2) (chebyshevOdd m) =
      (u : K) ^ (2 * m + 1) - ((u⁻¹ : Kˣ) : K) ^ (2 * m + 1) := by
  simpa [sub_eq_add_neg, neg_mul, mul_sq_pow] using mul_aeval_of_chebyshev_rec chebyshevOdd_add_two
    (unit_sq_mul_inv_sq u) (c := (u : K) - ↑u⁻¹) (a := (u : K)) (b := -((u⁻¹ : Kˣ) : K))
    (by simp [sub_eq_add_neg])
    (by rw [chebyshevOdd_one, map_add, aeval_X, map_one]
        linear_combination -((u : K) - ((u⁻¹ : Kˣ) : K)) * unit_mul_inv u) m

@[simp] theorem chebyshevOdd_eval_two (m : ℕ) : (chebyshevOdd m).eval 2 = 2 * (m : ℤ) + 1 := by
  rw [chebyshevOdd_eq_chebyshevS_add, eval_add, chebyshevS_eval_two, chebyshevS_eval_two]
  push_cast; ring

theorem monic_chebyshevOdd (m : ℕ) : (chebyshevOdd m).Monic := by
  rw [chebyshevOdd_eq_chebyshevS_add]
  exact (monic_chebyshevS_succ m).add_of_left (degree_chebyshevS_lt_succ m)

@[simp] theorem natDegree_chebyshevOdd (m : ℕ) : (chebyshevOdd m).natDegree = m := by
  rw [chebyshevOdd_eq_chebyshevS_add]
  exact natDegree_eq_of_degree_eq_some (by
    rw [degree_add_eq_left_of_degree_lt (degree_chebyshevS_lt_succ m), degree_chebyshevS_succ]; rfl)

theorem chebyshevOdd_ne_zero (m : ℕ) : chebyshevOdd m ≠ 0 := (monic_chebyshevOdd m).ne_zero

/-- Chebyshev-type polynomials of the fourth kind (`Spin` / half-integer orthogonal numerators):
`0 ↦ 1`, `1 ↦ X - 1`, `m + 2 ↦ X * chebyshevSpinPlus (m + 1) - chebyshevSpinPlus m`. -/
noncomputable def chebyshevSpinPlus : ℕ → Polynomial ℤ
  | 0 => 1
  | 1 => X - 1
  | m + 2 => X * chebyshevSpinPlus (m + 1) - chebyshevSpinPlus m

@[simp, grind =] theorem chebyshevSpinPlus_zero : chebyshevSpinPlus 0 = 1 := rfl

@[simp, grind =] theorem chebyshevSpinPlus_one : chebyshevSpinPlus 1 = X - 1 := rfl

@[simp, grind =] theorem chebyshevSpinPlus_add_two (m : ℕ) :
    chebyshevSpinPlus (m + 2) = X * chebyshevSpinPlus (m + 1) - chebyshevSpinPlus m := rfl

/-- Exact difference identity `chebyshevSpinPlus m = chebyshevS (m + 1) - chebyshevS m`. -/
theorem chebyshevSpinPlus_eq_chebyshevS_sub (m : ℕ) :
    chebyshevSpinPlus m = chebyshevS (m + 1) - chebyshevS m := by
  induction m using Nat.twoStepInduction with
  | zero | one => simp
  | more m ih₀ ih₁ =>
    rw [chebyshevSpinPlus_add_two, ih₀, ih₁]
    linear_combination -(chebyshevS_add_two (m + 1)) + chebyshevS_add_two m

/-- Laurent evaluation identity for `chebyshevSpinPlus` over an arbitrary commutative ring `K`. -/
theorem add_inv_mul_aeval_chebyshevSpinPlus {K : Type*} [CommRing K] (u : Kˣ) (m : ℕ) :
    ((u : K) + ((u⁻¹ : Kˣ) : K)) *
        aeval ((u : K) ^ 2 + ((u⁻¹ : Kˣ) : K) ^ 2) (chebyshevSpinPlus m) =
      (u : K) ^ (2 * m + 1) + ((u⁻¹ : Kˣ) : K) ^ (2 * m + 1) := by
  simpa [mul_sq_pow] using mul_aeval_of_chebyshev_rec chebyshevSpinPlus_add_two
    (unit_sq_mul_inv_sq u) (c := (u : K) + ↑u⁻¹) (a := (u : K)) (b := ((u⁻¹ : Kˣ) : K)) (by simp)
    (by rw [chebyshevSpinPlus_one, map_sub, aeval_X, map_one]
        linear_combination ((u : K) + ((u⁻¹ : Kˣ) : K)) * unit_mul_inv u) m

@[simp] theorem chebyshevSpinPlus_eval_two (m : ℕ) : (chebyshevSpinPlus m).eval 2 = 1 := by
  rw [chebyshevSpinPlus_eq_chebyshevS_sub, eval_sub, chebyshevS_eval_two, chebyshevS_eval_two]
  push_cast; ring

theorem monic_chebyshevSpinPlus (m : ℕ) : (chebyshevSpinPlus m).Monic := by
  rw [chebyshevSpinPlus_eq_chebyshevS_sub]
  exact (monic_chebyshevS_succ m).sub_of_left (degree_chebyshevS_lt_succ m)

@[simp] theorem natDegree_chebyshevSpinPlus (m : ℕ) : (chebyshevSpinPlus m).natDegree = m := by
  rw [chebyshevSpinPlus_eq_chebyshevS_sub]
  exact natDegree_eq_of_degree_eq_some (by
    rw [degree_sub_eq_left_of_degree_lt (degree_chebyshevS_lt_succ m), degree_chebyshevS_succ]; rfl)

theorem chebyshevSpinPlus_ne_zero (m : ℕ) : chebyshevSpinPlus m ≠ 0 :=
  (monic_chebyshevSpinPlus m).ne_zero

end Chebyshev

/-! ## Section 3: Canonical `GL(n, K)` Weyl Alternant Bridge -/

section GLWeyl

open MvPolynomial

/-- The integral staircase shift for `GL n`: `glRho n i = n - 1 - i`. -/
def glRho (n : ℕ) (i : Fin n) : ℤ := (n : ℤ) - 1 - i

theorem glRho_def (n : ℕ) : glRho n = fun i : Fin n => (n : ℤ) - 1 - i := rfl

@[simp, grind =] theorem glRho_apply (n : ℕ) (i : Fin n) : glRho n i = (n : ℤ) - 1 - i := rfl

theorem strictAnti_glRho (n : ℕ) : StrictAnti (glRho n) := fun i j hij => by
  have : (i : ℕ) < (j : ℕ) := hij; simp only [glRho_apply]; omega

theorem glRho_nonneg (n : ℕ) (i : Fin n) : 0 ≤ glRho n i := by
  have := i.isLt; simp only [glRho_apply]; omega

theorem glRho_eq_natCast (n : ℕ) (i : Fin n) : glRho n i = ((n - 1 - (i : ℕ) : ℕ) : ℤ) := by
  have := i.isLt; simp only [glRho_apply]; omega

section CommRing
variable {K : Type*} [CommRing K]

/-- The `n × n` `GL n` alternant matrix `(t j ^ e i)_{i, j}` for integer exponents `e` and torus
coordinates `t : Fin n → Kˣ`. -/
def glAlternantMatrix (n : ℕ) (e : Fin n → ℤ) (t : Fin n → Kˣ) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => ((t j ^ e i : Kˣ) : K)

theorem glAlternantMatrix_def (n : ℕ) (e : Fin n → ℤ) (t : Fin n → Kˣ) :
    glAlternantMatrix n e t = Matrix.of fun i j => ((t j ^ e i : Kˣ) : K) := rfl

@[simp, grind =] theorem glAlternantMatrix_apply (n : ℕ) (e : Fin n → ℤ) (t : Fin n → Kˣ)
    (i j : Fin n) : glAlternantMatrix n e t i j = ((t j ^ e i : Kˣ) : K) := rfl

/-- The `GL n` Weyl character numerator `det (t_j ^ (λ_i + n - 1 - i))`. -/
def glWeylNum (n : ℕ) (lam : Fin n → ℤ) (t : Fin n → Kˣ) : K :=
  (glAlternantMatrix n (lam + glRho n) t).det

theorem glWeylNum_def (n : ℕ) (lam : Fin n → ℤ) (t : Fin n → Kˣ) :
    glWeylNum n lam t = (glAlternantMatrix n (lam + glRho n) t).det := rfl

/-- The `GL n` Weyl character denominator `det (t_j ^ (n - 1 - i))`. -/
def glWeylDenom (n : ℕ) (t : Fin n → Kˣ) : K := (glAlternantMatrix n (glRho n) t).det

theorem glWeylDenom_def (n : ℕ) (t : Fin n → Kˣ) :
    glWeylDenom n t = (glAlternantMatrix n (glRho n) t).det := rfl

@[simp] theorem glWeylNum_zero (n : ℕ) (t : Fin n → Kˣ) : glWeylNum n 0 t = glWeylDenom n t := by
  rw [glWeylNum_def, zero_add, glWeylDenom_def]

private theorem glWeylDenom_eq_eval_alternant (n : ℕ) (t : Fin n → Kˣ) :
    glWeylDenom n t =
      MvPolynomial.eval (fun i => (t i : K)) (alternant (Fin n) K (fun j => n - 1 - (j : ℕ))) := by
  rw [alternant_def, RingHom.map_det, glWeylDenom_def, ← Matrix.det_transpose]
  congr 1; ext i j
  change ((t i ^ glRho n j : Kˣ) : K) =
    MvPolynomial.eval (fun a => (t a : K)) ((X i : MvPolynomial (Fin n) K) ^ (n - 1 - (j : ℕ)))
  rw [map_pow, eval_X, glRho_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val]

/-- The `GL n` Weyl denominator equals the Vandermonde product `∏_{i < j} (t i - t j)`. -/
theorem glWeylDenom_eq_prod_sub (n : ℕ) (t : Fin n → Kˣ) :
    glWeylDenom n t = ∏ i : Fin n, ∏ j ∈ Ioi i, ((t i : K) - (t j : K)) := by
  rw [glWeylDenom_eq_eval_alternant, alternant_staircase_eq_prod_sub, map_prod]
  exact prod_congr rfl fun i _ => by rw [map_prod]; exact prod_congr rfl fun j _ => by simp

/-- Over an integral domain `K`, the `GL n` Weyl denominator is nonzero iff the torus coordinates
`t : Fin n → Kˣ` are pairwise distinct. -/
theorem glWeylDenom_ne_zero_iff [IsDomain K] (n : ℕ) (t : Fin n → Kˣ) :
    glWeylDenom n t ≠ 0 ↔ Function.Injective t := by
  rw [glWeylDenom_eq_prod_sub]
  simp only [prod_ne_zero_iff, mem_univ, true_implies, mem_Ioi, sub_ne_zero]
  refine ⟨fun h i j hij => ?_, fun hinj i j hij hval => hij.ne (hinj (Units.ext hval))⟩
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact absurd (congrArg Units.val hij) (h i j hlt)
  · rfl
  · exact absurd (congrArg Units.val hij.symm) (h j i hgt)
end CommRing

universe u

section Field
variable {K : Type u} [Field K] [CharZero K]

/-- **Division-free Weyl character formula for `GL(n, K)`**: over any field `K` of characteristic
zero, the character of `TauCeti.rationalWeylFDRep K n l` on the diagonal torus satisfies
`χ_l(diag t) * Δ(t) = N_l(t)` for every `t : Fin n → Kˣ`. -/
theorem char_rationalWeylFDRep_diagGL_mul_glWeylDenom {n : ℕ} (l : DominantWeight n)
    (t : Fin n → Kˣ) :
    (rationalWeylFDRep K n l).character (Matrix.GeneralLinearGroup.diagonal t) *
        glWeylDenom n t =
      glWeylNum n l.val t := by
  rw [char_rationalWeylFDRep_diagonal_eq_eval_diagramSchurPoly, glWeylDenom_eq_eval_alternant,
    mul_assoc, ← map_mul, diagramSchurPoly_mul_alternant n l.detShiftShape
      l.colLen_zero_detShiftShape_le, alternant_def, RingHom.map_det, ← Matrix.det_transpose]
  have hprod : (((∏ j : Fin n, t j) ^ l.detShift : Kˣ) : K) =
      ∏ j : Fin n, ((t j ^ l.detShift : Kˣ) : K) := by rw [← Units.coe_prod, ← prod_zpow]
  rw [hprod, ← Matrix.det_mul_row, glWeylNum_def]; congr 1; ext i j
  change ((t j ^ l.detShift : Kˣ) : K) * MvPolynomial.eval (fun a => (t a : K))
      ((X j : MvPolynomial (Fin n) K) ^ l.detShiftShape.betaNumber n i) =
    ((t j ^ (l.val i + glRho n i) : Kˣ) : K)
  have hexp : l.detShift + (l.detShiftShape.betaNumber n i : ℤ) = l.val i + glRho n i := by
    rw [YoungDiagram.betaNumber_def, Nat.cast_add, ← glRho_eq_natCast]
    have := DominantWeight.natCast_rowLen_detShiftShape_add_detShift l i; omega
  rw [map_pow, eval_X, ← hexp, zpow_add, Units.val_mul, zpow_natCast, Units.val_pow_eq_pow_val]

/-- Quotient form of the `GL(n, K)` Weyl character formula when `glWeylDenom n t ≠ 0`. -/
theorem char_rationalWeylFDRep_diagGL_eq_div_of_ne_zero {n : ℕ} (l : DominantWeight n)
    {t : Fin n → Kˣ} (hden : glWeylDenom n t ≠ 0) :
    (rationalWeylFDRep K n l).character (Matrix.GeneralLinearGroup.diagonal t) =
      glWeylNum n l.val t / glWeylDenom n t :=
  eq_div_of_mul_eq hden (char_rationalWeylFDRep_diagGL_mul_glWeylDenom l t)

/-- Quotient form of the `GL(n, K)` Weyl character formula on regular torus elements. -/
theorem char_rationalWeylFDRep_diagGL_eq_div {n : ℕ} (l : DominantWeight n)
    {t : Fin n → Kˣ} (ht : Function.Injective t) :
    (rationalWeylFDRep K n l).character (Matrix.GeneralLinearGroup.diagonal t) =
      glWeylNum n l.val t / glWeylDenom n t :=
  char_rationalWeylFDRep_diagGL_eq_div_of_ne_zero l ((glWeylDenom_ne_zero_iff n t).mpr ht)

/-- At the identity `Matrix.GeneralLinearGroup.diagonal 1`, the character of
`rationalWeylFDRep K n l` equals `weylDimension l`. -/
theorem char_rationalWeylFDRep_diagGL_one {n : ℕ} (l : DominantWeight n) :
    (rationalWeylFDRep K n l).character (Matrix.GeneralLinearGroup.diagonal 1) =
      (weylDimension l : K) := by
  rw [map_one, FDRep.char_one, finrank_rationalWeylFDRep]
end Field

/-- Complex continuity of the torus character of `rationalWeylFDRep ℂ n l` along any converging
net of diagonal matrices. -/
theorem tendsto_char_rationalWeylFDRep_diagGL {ι : Type*} {n : ℕ} (l : DominantWeight n)
    {F : Filter ι} {γ : ι → Fin n → ℂˣ} {t₀ : Fin n → ℂˣ}
    (hγ : ∀ i, Filter.Tendsto (fun a => (γ a i : ℂ)) F (nhds (t₀ i : ℂ))) :
    Filter.Tendsto
      (fun a => (rationalWeylFDRep ℂ n l).character (Matrix.GeneralLinearGroup.diagonal (γ a))) F
      (nhds ((rationalWeylFDRep ℂ n l).character (Matrix.GeneralLinearGroup.diagonal t₀))) := by
  simp_rw [char_rationalWeylFDRep_diagonal_eq_eval_diagramSchurPoly]
  have hcast : ∀ t : Fin n → ℂˣ,
      (((∏ i, t i) ^ l.detShift : ℂˣ) : ℂ) = (∏ i, (t i : ℂ)) ^ l.detShift := fun t => by
    rw [Units.val_zpow_eq_zpow_val, Units.coe_prod]
  simp_rw [hcast]
  have hpi := tendsto_pi_nhds.mpr hγ
  have hprod_cont : Continuous (fun y : Fin n → ℂ => ∏ i : Fin n, y i) := by
    simpa [map_prod, aeval_X] using
      continuous_aeval_mvPolynomial (S := ℂ) (∏ i : Fin n, (X i : MvPolynomial (Fin n) ℂ))
  have hzpow := ((hprod_cont.tendsto _).comp hpi).zpow₀ l.detShift
    (Or.inl (prod_ne_zero_iff.mpr fun i _ => (t₀ i).ne_zero))
  have hschur_cont : Continuous
      (fun y : Fin n → ℂ => MvPolynomial.eval y (diagramSchurPoly n ℂ l.detShiftShape)) := by
    simpa [MvPolynomial.aeval_eq_eval] using
      continuous_aeval_mvPolynomial (S := ℂ) (diagramSchurPoly n ℂ l.detShiftShape)
  exact hzpow.mul ((hschur_cont.tendsto _).comp hpi)

/-- Limit formula for `glWeylNum / glWeylDenom` along any net of regular torus elements converging
to `t₀` (including singular hyperplanes such as `t₀ = 1`). -/
theorem tendsto_glWeylNum_div_glWeylDenom {ι : Type*} {n : ℕ} (l : DominantWeight n)
    {F : Filter ι} {γ : ι → Fin n → ℂˣ} {t₀ : Fin n → ℂˣ}
    (hγ : ∀ i, Filter.Tendsto (fun a => (γ a i : ℂ)) F (nhds (t₀ i : ℂ)))
    (hden : ∀ᶠ a in F, glWeylDenom n (γ a) ≠ 0) :
    Filter.Tendsto (fun a => glWeylNum n l.val (γ a) / glWeylDenom n (γ a)) F
      (nhds ((rationalWeylFDRep ℂ n l).character (Matrix.GeneralLinearGroup.diagonal t₀))) :=
  (tendsto_char_rationalWeylFDRep_diagGL l hγ).congr'
    (hden.mono fun _ ha => char_rationalWeylFDRep_diagGL_eq_div_of_ne_zero l ha)

/-! ### Non-Vacuity Witnesses (`n = 2`) -/

private theorem prod_sub_fin_two {R : Type*} [CommRing R] (a : Fin 2 → R) :
    (∏ i : Fin 2, ∏ j ∈ Ioi i, (a i - a j)) = a 0 - a 1 := by
  rw [Fin.prod_univ_two, show Ioi (0 : Fin 2) = {1} by decide,
    show Ioi (1 : Fin 2) = ∅ by decide]; simp

/-- Dominant weight `(1, 0)` of the standard representation of `GL 2`. -/
def stdWeightTwo : DominantWeight 2 :=
  ⟨![1, 0], fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all⟩

@[simp] theorem stdWeightTwo_zero : stdWeightTwo.val 0 = 1 := rfl

@[simp] theorem stdWeightTwo_one : stdWeightTwo.val 1 = 0 := rfl

/-- Explicit `n = 2` Weyl denominator witness: `Δ(t₀, t₁) = t₀ - t₁`. -/
theorem glWeylDenom_two {K : Type*} [CommRing K] (t : Fin 2 → Kˣ) :
    glWeylDenom 2 t = (t 0 : K) - (t 1 : K) := by
  rw [glWeylDenom_eq_prod_sub]; exact prod_sub_fin_two fun i => (t i : K)

/-- Explicit `n = 2` Weyl numerator witness for `(1, 0)`: `t₀² - t₁²`. -/
theorem glWeylNum_stdWeightTwo {K : Type*} [CommRing K] (t : Fin 2 → Kˣ) :
    glWeylNum 2 stdWeightTwo.val t = (t 0 : K) ^ 2 - (t 1 : K) ^ 2 := by
  rw [glWeylNum_def, Matrix.det_fin_two]
  simp only [glAlternantMatrix_apply, Pi.add_apply, stdWeightTwo_zero, stdWeightTwo_one,
    glRho_apply, Fin.val_zero, Fin.val_one]; norm_num

/-- Non-vacuity witness for `char_rationalWeylFDRep_diagGL_mul_glWeylDenom`: the standard weight
`(1, 0)` of `GL(2, K)` has character `t₀ + t₁` for all `t : Fin 2 → Kˣ`. -/
theorem char_rationalWeylFDRep_stdWeightTwo_diagGL {K : Type u} [Field K] [CharZero K]
    (t : Fin 2 → Kˣ) :
    (rationalWeylFDRep K 2 stdWeightTwo).character (Matrix.GeneralLinearGroup.diagonal t) =
      (t 0 : K) + (t 1 : K) := by
  have hpoly : diagramSchurPoly 2 K stdWeightTwo.detShiftShape = X 0 + X 1 := by
    refine bialternantQuotient_unique ?_
    rw [diagramSchurPoly_mul_alternant 2 stdWeightTwo.detShiftShape
      stdWeightTwo.colLen_zero_detShiftShape_le, alternant_staircase_eq_prod_sub,
      prod_sub_fin_two (fun i : Fin 2 => (X i : MvPolynomial (Fin 2) K)),
      alternant_def, Matrix.det_fin_two]
    have hb0 : stdWeightTwo.detShiftShape.betaNumber 2 ((0 : Fin 2) : ℕ) = 2 := by
      rw [YoungDiagram.betaNumber_def, DominantWeight.rowLen_detShiftShape]; simp [stdWeightTwo]
    have hb1 : stdWeightTwo.detShiftShape.betaNumber 2 ((1 : Fin 2) : ℕ) = 0 := by
      rw [YoungDiagram.betaNumber_def, DominantWeight.rowLen_detShiftShape]; simp [stdWeightTwo]
    simp only [Matrix.of_apply, hb0, hb1, pow_zero]; ring
  rw [char_rationalWeylFDRep_diagonal_eq_eval_diagramSchurPoly,
    show stdWeightTwo.detShift = 0 from rfl, zpow_zero, Units.val_one, one_mul, hpoly,
    map_add, eval_X, eval_X]

/-- Non-vacuity witness for `bialternantQuotient`: for `f = ![X², 1]` over any commutative ring
`R`, `bialternantQuotient f = X 0 + X 1`. -/
theorem bialternantQuotient_fin_two_sq_one {R : Type*} [CommRing R] :
    bialternantQuotient (R := R) ![Polynomial.X ^ 2, 1] = X 0 + X 1 := by
  have hz : bialternantQuotient (R := ℤ) ![Polynomial.X ^ 2, 1] = X 0 + X 1 := by
    symm; refine eq_bialternantQuotient_of_mul_alternant_eq ![Polynomial.X ^ 2, 1] ?_
    rw [alternant_staircase_eq_prod_sub,
      prod_sub_fin_two (fun i : Fin 2 => (X i : MvPolynomial (Fin 2) ℤ)),
      bialternantMatrix_def, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, map_pow,
      Polynomial.aeval_X, map_one]; ring
  have hmap := congrArg (MvPolynomial.map (Int.castRingHom R)) hz
  rw [map_bialternantQuotient] at hmap
  have hf : (fun i : Fin 2 => ((![Polynomial.X ^ 2, 1] : Fin 2 → Polynomial ℤ) i).map
      (Int.castRingHom R)) = ![Polynomial.X ^ 2, 1] := by ext i : 1; fin_cases i <;> simp
  rw [hf] at hmap; simpa using hmap

/-- Positive and negative non-vacuity witnesses for `glWeylDenom_ne_zero_iff` over `ℚ`. -/
theorem glWeylDenom_two_witness_pos_neg :
    glWeylDenom (K := ℚ) 2 ![1, -1] ≠ 0 ∧ glWeylDenom (K := ℚ) 2 ![1, 1] = 0 := by
  constructor <;> (rw [glWeylDenom_two]; norm_num)

end GLWeyl
end TauCeti
