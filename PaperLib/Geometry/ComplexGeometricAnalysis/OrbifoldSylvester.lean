/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.OrbifoldWeight
public import PaperLib.Geometry.ComplexGeometricAnalysis.OrbifoldPairing
public import PaperLib.Geometry.ComplexGeometricAnalysis.OrbifoldSection
public import PaperLib.Geometry.ComplexGeometricAnalysis.OrbifoldFrame
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Binary Sylvester Resultant, Frame Transformation Law, and Valuation Bounds

Develops binary homogeneous substitutions `binSubst` and their symmetric-power matrices `symMat`,
proves `det (symMat r G) = (det G)^(r (r + 1) / 2)`, constructs the Sylvester matrix
`sylvMat n Q` of `(∂₀ Q, ∂₁ Q)`, establishes its `GL(2)` and frame transformation laws
via the Koszul lift `binLift`, and proves the parabolic frame-weight lower bound on
`frameVal F (det (sylvMat n Q))`.
-/

@[expose] public section

namespace Projectivization

/-! ### Part 1: Binary polynomials, `binSubst`, and `det (symMat r G)` -/

/-- Two-variable polynomials `R[u₀, u₁]` over a commutative ring `R`. -/
abbrev BinPoly (R : Type*) [CommRing R] : Type _ := MvPolynomial (Fin 2) R

/-- Exponent vector `(i, r - i)` of the `i`-th degree-`r` binary monomial `u₀^i u₁^(r - i)`. -/
noncomputable def binMonom (r : ℕ) (i : Fin (r + 1)) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 i.val + Finsupp.single 1 (r - i.val)

@[simp] theorem binMonom_zero (r : ℕ) (i : Fin (r + 1)) : binMonom r i 0 = i.val := by
  simp [binMonom]

@[simp] theorem binMonom_one (r : ℕ) (i : Fin (r + 1)) : binMonom r i 1 = r - i.val := by
  simp [binMonom]

theorem binMonom_sum (r : ℕ) (i : Fin (r + 1)) : binMonom r i 0 + binMonom r i 1 = r := by
  simp only [binMonom_zero, binMonom_one]; omega

theorem binMonom_injective (r : ℕ) : Function.Injective (binMonom r) := by
  intro i j h
  have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
  simp only [binMonom_zero] at this
  exact Fin.ext this

private lemma fin2_deg_eq_sum (e : Fin 2 →₀ ℕ) :
    Finsupp.weight (1 : Fin 2 → ℕ) e = e 0 + e 1 := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_two]
  simp only [Pi.one_apply, smul_eq_mul, mul_one]

/-- Linear change of variables `u_i ↦ G_{i, 0} u_0 + G_{i, 1} u_1` on `BinPoly R`. -/
noncomputable def binSubst {R : Type*} [CommRing R] (G : Matrix (Fin 2) (Fin 2) R) :
    BinPoly R →ₐ[R] BinPoly R :=
  MvPolynomial.aeval
    ![MvPolynomial.C (G 0 0) * MvPolynomial.X 0 + MvPolynomial.C (G 0 1) * MvPolynomial.X 1,
      MvPolynomial.C (G 1 0) * MvPolynomial.X 0 + MvPolynomial.C (G 1 1) * MvPolynomial.X 1]

@[simp] theorem binSubst_X_zero {R : Type*} [CommRing R] (G : Matrix (Fin 2) (Fin 2) R) :
    binSubst G (MvPolynomial.X 0) =
      MvPolynomial.C (G 0 0) * MvPolynomial.X 0 + MvPolynomial.C (G 0 1) * MvPolynomial.X 1 := by
  simp [binSubst]

@[simp] theorem binSubst_X_one {R : Type*} [CommRing R] (G : Matrix (Fin 2) (Fin 2) R) :
    binSubst G (MvPolynomial.X 1) =
      MvPolynomial.C (G 1 0) * MvPolynomial.X 0 + MvPolynomial.C (G 1 1) * MvPolynomial.X 1 := by
  simp [binSubst]

theorem binSubst_C {R : Type*} [CommRing R] (G : Matrix (Fin 2) (Fin 2) R) (r : R) :
    binSubst G (MvPolynomial.C r) = MvPolynomial.C r :=
  MvPolynomial.aeval_C _ r

theorem binSubst_comp {R : Type*} [CommRing R] (G₁ G₂ : Matrix (Fin 2) (Fin 2) R)
    (P : BinPoly R) : binSubst G₂ (binSubst G₁ P) = binSubst (G₁ * G₂) P := by
  have h : (binSubst G₂).comp (binSubst G₁) = binSubst (G₁ * G₂) := by
    apply MvPolynomial.algHom_ext; intro i
    fin_cases i <;>
      simp [AlgHom.comp_apply, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  exact congrArg (fun f : BinPoly R →ₐ[R] BinPoly R ↦ f P) h

theorem binSubst_isHomogeneous {R : Type*} [CommRing R] (G : Matrix (Fin 2) (Fin 2) R)
    {r : ℕ} {P : BinPoly R} (hP : P.IsHomogeneous r) :
    (binSubst G P).IsHomogeneous r := by
  have hX : ∀ i : Fin 2, (binSubst G (MvPolynomial.X i)).IsHomogeneous 1 := fun i ↦ by
    have h0 : ∀ c : R, (MvPolynomial.C c * MvPolynomial.X (0 : Fin 2)).IsHomogeneous 1 :=
      fun c ↦ by simpa using
        (MvPolynomial.isHomogeneous_C (Fin 2) c).mul (MvPolynomial.isHomogeneous_X R 0)
    have h1 : ∀ c : R, (MvPolynomial.C c * MvPolynomial.X (1 : Fin 2)).IsHomogeneous 1 :=
      fun c ↦ by simpa using
        (MvPolynomial.isHomogeneous_C (Fin 2) c).mul (MvPolynomial.isHomogeneous_X R 1)
    fin_cases i
    · rw [Fin.zero_eta, binSubst_X_zero]; exact (h0 _).add (h1 _)
    · rw [Fin.mk_one, binSubst_X_one]; exact (h0 _).add (h1 _)
  rw [P.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum P.support _ _ fun e he ↦ ?_
  have hdeg : e 0 + e 1 = r := by
    have := hP (MvPolynomial.mem_support_iff.mp he)
    rwa [fin2_deg_eq_sum] at this
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two,
    map_mul, map_mul, binSubst_C, map_pow, map_pow]
  have hp0 := (hX 0).pow (e 0)
  have hp1 := (hX 1).pow (e 1)
  have hprod : (binSubst G (MvPolynomial.X 0) ^ e 0 *
      binSubst G (MvPolynomial.X 1) ^ e 1).IsHomogeneous r := by
    have := hp0.mul hp1; rwa [one_mul, one_mul, hdeg] at this
  simpa using (MvPolynomial.isHomogeneous_C (Fin 2) (P.coeff e)).mul hprod

theorem binPoly_as_binMonom_sum {R : Type*} [CommRing R] {r : ℕ} {P : BinPoly R}
    (hP : P.IsHomogeneous r) :
    P = ∑ i : Fin (r + 1),
      MvPolynomial.C (P.coeff (binMonom r i)) *
        (MvPolynomial.X 0 ^ i.val * MvPolynomial.X 1 ^ (r - i.val)) := by
  ext e
  rw [MvPolynomial.coeff_sum]
  have hterm : ∀ i : Fin (r + 1),
      (MvPolynomial.C (P.coeff (binMonom r i)) *
        (MvPolynomial.X (0 : Fin 2) ^ i.val * MvPolynomial.X (1 : Fin 2) ^ (r - i.val))).coeff e =
      if binMonom r i = e then P.coeff (binMonom r i) else 0 := by
    intro i
    have hmon : MvPolynomial.C (P.coeff (binMonom r i)) *
        (MvPolynomial.X (0 : Fin 2) ^ i.val * MvPolynomial.X (1 : Fin 2) ^ (r - i.val)) =
        MvPolynomial.monomial (binMonom r i) (P.coeff (binMonom r i)) := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        Fin.prod_univ_two, binMonom_zero, binMonom_one]
    rw [hmon, MvPolynomial.coeff_monomial]
    exact if_congr eq_comm rfl rfl
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
  by_cases hsum : e 0 + e 1 = r
  · let i₀ : Fin (r + 1) := ⟨e 0, by omega⟩
    have hi₀ : binMonom r i₀ = e := by
      ext j; fin_cases j
      · simp [i₀]
      · simp [i₀]; omega
    rw [Finset.sum_eq_single i₀]
    · simp [hi₀]
    · intro i _ hne
      have hne' : binMonom r i ≠ e := fun h ↦ hne (binMonom_injective r (h.trans hi₀.symm))
      simp [hne']
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rw [Finset.sum_eq_zero]
    · by_contra hne
      have := hP hne; rw [fin2_deg_eq_sum] at this; exact hsum this
    · intro i _
      have hne' : binMonom r i ≠ e := fun h ↦ hsum (by rw [← h]; exact binMonom_sum r i)
      simp [hne']

theorem pderiv_zero_binSubst {R : Type*} [CommRing R] (G : Matrix (Fin 2) (Fin 2) R)
    (P : BinPoly R) :
    MvPolynomial.pderiv 0 (binSubst G P) =
      MvPolynomial.C (G 0 0) * binSubst G (MvPolynomial.pderiv 0 P) +
      MvPolynomial.C (G 1 0) * binSubst G (MvPolynomial.pderiv 1 P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]; ring
  | mul_X P i ih =>
    fin_cases i
    · rw [Fin.zero_eta]
      simp [ih, MvPolynomial.pderiv_X]; ring
    · rw [Fin.mk_one]
      simp [ih, MvPolynomial.pderiv_X]; ring

theorem pderiv_one_binSubst {R : Type*} [CommRing R] (G : Matrix (Fin 2) (Fin 2) R)
    (P : BinPoly R) :
    MvPolynomial.pderiv 1 (binSubst G P) =
      MvPolynomial.C (G 0 1) * binSubst G (MvPolynomial.pderiv 0 P) +
      MvPolynomial.C (G 1 1) * binSubst G (MvPolynomial.pderiv 1 P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]; ring
  | mul_X P i ih =>
    fin_cases i
    · rw [Fin.zero_eta]
      simp [ih, MvPolynomial.pderiv_X]; ring
    · rw [Fin.mk_one]
      simp [ih, MvPolynomial.pderiv_X]; ring

/-- Symmetric-power matrix `Sym^r(G)` representing `binSubst G` on degree-`r` binary forms. -/
noncomputable def symMat {R : Type*} [CommRing R] (r : ℕ) (G : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) R :=
  Matrix.of fun i j ↦
    (binSubst G (MvPolynomial.X 0 ^ i.val * MvPolynomial.X 1 ^ (r - i.val))).coeff (binMonom r j)

theorem coeff_binSubst_of_isHomogeneous {R : Type*} [CommRing R] (G : Matrix (Fin 2) (Fin 2) R)
    {r : ℕ} {P : BinPoly R} (hP : P.IsHomogeneous r) (j : Fin (r + 1)) :
    (binSubst G P).coeff (binMonom r j) =
      ∑ i : Fin (r + 1), P.coeff (binMonom r i) * symMat r G i j := by
  conv_lhs => rw [binPoly_as_binMonom_sum hP, map_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, binSubst_C, MvPolynomial.coeff_C_mul]
  rfl

theorem symMat_mul {R : Type*} [CommRing R] (r : ℕ) (G₁ G₂ : Matrix (Fin 2) (Fin 2) R) :
    symMat r (G₁ * G₂) = symMat r G₁ * symMat r G₂ := by
  ext i j
  change (binSubst (G₁ * G₂) (MvPolynomial.X 0 ^ i.val * MvPolynomial.X 1 ^ (r - i.val))).coeff
      (binMonom r j) = ∑ k : Fin (r + 1), symMat r G₁ i k * symMat r G₂ k j
  have hhom : (MvPolynomial.X 0 ^ i.val * MvPolynomial.X 1 ^ (r -
      i.val) : BinPoly R).IsHomogeneous r :=
    by
    have h0 := (MvPolynomial.isHomogeneous_X R (0 : Fin 2)).pow i.val
    have h1 := (MvPolynomial.isHomogeneous_X R (1 : Fin 2)).pow (r - i.val)
    have hmul := h0.mul h1
    rwa [one_mul, one_mul, Nat.add_sub_of_le (by omega)] at hmul
  rw [← binSubst_comp, coeff_binSubst_of_isHomogeneous G₂ (binSubst_isHomogeneous G₁ hhom) j]
  rfl

theorem symMat_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (r : ℕ)
    (G : Matrix (Fin 2) (Fin 2) R) : (symMat r G).map φ = symMat r (G.map φ) := by
  ext i j
  change φ ((binSubst G (MvPolynomial.X 0 ^ i.val * MvPolynomial.X 1 ^ (r - i.val))).coeff
      (binMonom r j)) =
    (binSubst (G.map φ) (MvPolynomial.X 0 ^ i.val * MvPolynomial.X 1 ^ (r - i.val))).coeff
      (binMonom r j)
  rw [← MvPolynomial.coeff_map]
  congr 1
  simp

private lemma sum_fin_val_eq (r : ℕ) :
    ∑ i : Fin (r + 1), i.val = r * (r + 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ k) (r + 1), Finset.sum_range_id,
    Nat.add_sub_cancel]
  rw [mul_comm]

private lemma sum_fin_sub_eq (r : ℕ) :
    ∑ i : Fin (r + 1), (r - i.val) = r * (r + 1) / 2 := by
  let revEquiv : Fin (r + 1) ≃ Fin (r + 1) :=
    ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
  have hrev : ∑ i : Fin (r + 1), (r - i.val) = ∑ i : Fin (r + 1), (revEquiv i).val :=
    Finset.sum_congr rfl fun i _ ↦ by simp [revEquiv, Fin.val_rev]
  rw [hrev, Equiv.sum_comp revEquiv (fun i : Fin (r + 1) ↦ i.val), sum_fin_val_eq]

private lemma det_symMat_of_lower {R : Type*} [CommRing R] (r : ℕ)
    {G : Matrix (Fin 2) (Fin 2) R} (h01 : G 0 1 = 0) :
    (symMat r G).det = G.det ^ (r * (r + 1) / 2) := by
  have hpoly : ∀ i : Fin (r + 1),
      binSubst G (MvPolynomial.X 0 ^ i.val * MvPolynomial.X 1 ^ (r - i.val)) =
        (MvPolynomial.C (G 0 0) * MvPolynomial.X 0) ^ i.val *
          (MvPolynomial.C (G 1 0) * MvPolynomial.X 0 +
            MvPolynomial.C (G 1 1) * MvPolynomial.X 1) ^ (r - i.val) := fun i ↦ by
    simp [h01]
  have htri : (symMat r G).IsUpperTriangular := by
    intro i j hji
    change (binSubst G (MvPolynomial.X 0 ^ i.val * MvPolynomial.X 1 ^ (r - i.val))).coeff
      (binMonom r j) = 0
    rw [hpoly i, mul_pow, ← map_pow, mul_assoc, MvPolynomial.coeff_C_mul]
    have hX : (MvPolynomial.X (0 : Fin 2) ^ i.val *
        (MvPolynomial.C (G 1 0) * MvPolynomial.X 0 +
          MvPolynomial.C (G 1 1) * MvPolynomial.X 1) ^ (r - i.val)).coeff (binMonom r j) = 0 := by
      have hmon : (MvPolynomial.X (0 : Fin 2) : BinPoly R) ^ i.val =
          MvPolynomial.monomial (Finsupp.single 0 i.val) 1 := by
        rw [MvPolynomial.monomial_eq, map_one, one_mul,
          Finsupp.prod_single_index (h := fun a b ↦ (MvPolynomial.X a : BinPoly R) ^ b)
            (pow_zero _)]
      rw [hmon, MvPolynomial.coeff_monomial_mul']
      have hnotle : ¬ Finsupp.single (0 : Fin 2) i.val ≤ binMonom r j := by
        intro hle; have := hle 0; simp only [Finsupp.single_eq_same, binMonom_zero] at this
        exact absurd this (not_le.mpr hji)
      simp only [hnotle, ↓reduceIte]
    rw [hX, mul_zero]
  have hdiag : ∀ i : Fin (r + 1), symMat r G i i = G 0 0 ^ i.val * G 1 1 ^ (r - i.val) := by
    intro i
    change (binSubst G (MvPolynomial.X 0 ^ i.val * MvPolynomial.X 1 ^ (r - i.val))).coeff
      (binMonom r i) = _
    rw [hpoly i, mul_pow, ← map_pow, mul_assoc, MvPolynomial.coeff_C_mul]
    congr 1
    have hmon : (MvPolynomial.X (0 : Fin 2) : BinPoly R) ^ i.val =
        MvPolynomial.monomial (Finsupp.single 0 i.val) 1 := by
      rw [MvPolynomial.monomial_eq, map_one, one_mul,
        Finsupp.prod_single_index (h := fun a b ↦ (MvPolynomial.X a : BinPoly R) ^ b)
          (pow_zero _)]
    rw [hmon, MvPolynomial.coeff_monomial_mul']
    have hle : Finsupp.single (0 : Fin 2) i.val ≤ binMonom r i := by
      intro k; fin_cases k <;> simp
    have hsub : binMonom r i - Finsupp.single 0 i.val = Finsupp.single 1 (r - i.val) := by
      ext k; fin_cases k <;> simp
    simp only [hle, ↓reduceIte, one_mul, hsub]
    generalize r - i.val = m
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [pow_succ', add_mul, AddMonoidAlgebra.coeff_add, add_apply,
        mul_assoc, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_mul',
        mul_assoc, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_mul']
      have h0 : (0 : Fin 2) ∉ (Finsupp.single (1 : Fin 2) (m + 1)).support := by simp
      have h1 : (1 : Fin 2) ∈ (Finsupp.single (1 : Fin 2) (m + 1)).support := by simp
      have hsub1 : Finsupp.single (1 : Fin 2) (m + 1) - Finsupp.single 1 1 =
          Finsupp.single 1 m := by ext k; fin_cases k <;> simp
      simp only [h0, h1, ↓reduceIte, mul_zero, zero_add, hsub1, ihm, pow_succ']
  rw [Matrix.det_of_isUpperTriangular htri, Finset.prod_congr rfl fun i _ ↦ hdiag i,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
    sum_fin_val_eq, sum_fin_sub_eq, ← mul_pow, Matrix.det_fin_two, h01, zero_mul, sub_zero]

private lemma det_symMat_of_upper {R : Type*} [CommRing R] (r : ℕ)
    {G : Matrix (Fin 2) (Fin 2) R} (h10 : G 1 0 = 0) :
    (symMat r G).det = G.det ^ (r * (r + 1) / 2) := by
  have hpoly : ∀ i : Fin (r + 1),
      binSubst G (MvPolynomial.X 0 ^ i.val * MvPolynomial.X 1 ^ (r - i.val)) =
        (MvPolynomial.C (G 0 0) * MvPolynomial.X 0 +
          MvPolynomial.C (G 0 1) * MvPolynomial.X 1) ^ i.val *
          (MvPolynomial.C (G 1 1) * MvPolynomial.X 1) ^ (r - i.val) := fun i ↦ by
    simp [h10]
  have htri : (symMat r G).IsLowerTriangular := by
    intro i j hij
    change (binSubst G (MvPolynomial.X 0 ^ i.val * MvPolynomial.X 1 ^ (r - i.val))).coeff
      (binMonom r j) = 0
    rw [hpoly i, mul_pow, ← map_pow, mul_comm _ (MvPolynomial.C _ * _), mul_assoc,
      MvPolynomial.coeff_C_mul]
    have hX : (MvPolynomial.X (1 : Fin 2) ^ (r - i.val) *
        (MvPolynomial.C (G 0 0) * MvPolynomial.X 0 +
          MvPolynomial.C (G 0 1) * MvPolynomial.X 1) ^ i.val).coeff (binMonom r j) = 0 := by
      have hmon : (MvPolynomial.X (1 : Fin 2) : BinPoly R) ^ (r - i.val) =
          MvPolynomial.monomial (Finsupp.single 1 (r - i.val)) 1 := by
        rw [MvPolynomial.monomial_eq, map_one, one_mul,
          Finsupp.prod_single_index (h := fun a b ↦ (MvPolynomial.X a : BinPoly R) ^ b)
            (pow_zero _)]
      rw [hmon, MvPolynomial.coeff_monomial_mul']
      have hnotle : ¬ Finsupp.single (1 : Fin 2) (r - i.val) ≤ binMonom r j := by
        intro hle; have := hle 1; simp only [Finsupp.single_eq_same, binMonom_one] at this
        have : i.val < j.val := hij
        omega
      simp only [hnotle, ↓reduceIte]
    rw [hX, mul_zero]
  have hdiag : ∀ i : Fin (r + 1), symMat r G i i = G 0 0 ^ i.val * G 1 1 ^ (r - i.val) := by
    intro i
    change (binSubst G (MvPolynomial.X 0 ^ i.val * MvPolynomial.X 1 ^ (r - i.val))).coeff
      (binMonom r i) = _
    rw [hpoly i, mul_pow, ← map_pow, mul_comm _ (MvPolynomial.C _ * _), mul_assoc,
      MvPolynomial.coeff_C_mul, mul_comm (G 0 0 ^ i.val)]
    congr 1
    have hmon : (MvPolynomial.X (1 : Fin 2) : BinPoly R) ^ (r - i.val) =
        MvPolynomial.monomial (Finsupp.single 1 (r - i.val)) 1 := by
      rw [MvPolynomial.monomial_eq, map_one, one_mul,
        Finsupp.prod_single_index (h := fun a b ↦ (MvPolynomial.X a : BinPoly R) ^ b)
          (pow_zero _)]
    rw [hmon, MvPolynomial.coeff_monomial_mul']
    have hle : Finsupp.single (1 : Fin 2) (r - i.val) ≤ binMonom r i := by
      intro k; fin_cases k <;> simp
    have hsub : binMonom r i - Finsupp.single 1 (r - i.val) = Finsupp.single 0 i.val := by
      ext k; fin_cases k <;> simp
    simp only [hle, ↓reduceIte, one_mul, hsub]
    generalize i.val = m
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [pow_succ', add_mul, AddMonoidAlgebra.coeff_add, add_apply,
        mul_assoc, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_mul',
        mul_assoc, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_mul']
      have h0 : (0 : Fin 2) ∈ (Finsupp.single (0 : Fin 2) (m + 1)).support := by simp
      have h1 : (1 : Fin 2) ∉ (Finsupp.single (0 : Fin 2) (m + 1)).support := by simp
      have hsub0 : Finsupp.single (0 : Fin 2) (m + 1) - Finsupp.single 0 1 =
          Finsupp.single 0 m := by ext k; fin_cases k <;> simp
      simp only [h0, h1, ↓reduceIte, mul_zero, add_zero, hsub0, ihm, pow_succ']
  rw [Matrix.det_of_isLowerTriangular _ htri, Finset.prod_congr rfl fun i _ ↦ hdiag i,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
    sum_fin_val_eq, sum_fin_sub_eq, ← mul_pow, Matrix.det_fin_two, h10, mul_zero, sub_zero]

private lemma det_symMat_field {K : Type*} [Field K] (r : ℕ) (G : Matrix (Fin 2) (Fin 2) K) :
    (symMat r G).det = G.det ^ (r * (r + 1) / 2) := by
  have hLU : ∀ H : Matrix (Fin 2) (Fin 2) K, H 0 0 ≠ 0 →
      (symMat r H).det = H.det ^ (r * (r + 1) / 2) := by
    intro H hH0
    let L : Matrix (Fin 2) (Fin 2) K := !![1, 0; H 1 0 / H 0 0, 1]
    let U : Matrix (Fin 2) (Fin 2) K := !![H 0 0, H 0 1; 0, H.det / H 0 0]
    have hfac : H = L * U := by
      ext i j; fin_cases i <;> fin_cases j
      · simp [L, U, Matrix.mul_apply, Fin.sum_univ_two]
      · simp [L, U, Matrix.mul_apply, Fin.sum_univ_two]
      · simp only [Fin.mk_one, Fin.zero_eta, L, U, Matrix.mul_apply, Fin.sum_univ_two,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          mul_zero, add_zero]
        exact (div_mul_cancel₀ _ hH0).symm
      · simp only [Fin.mk_one, L, U, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          one_mul]
        field_simp [hH0]; ring
    rw [hfac, symMat_mul, Matrix.det_mul, Matrix.det_mul,
      det_symMat_of_lower r (by simp [L] : L 0 1 = 0),
      det_symMat_of_upper r (by simp [U] : U 1 0 = 0), ← mul_pow]
  by_cases h00 : G 0 0 ≠ 0
  · exact hLU G h00
  · by_cases h10 : G 1 0 ≠ 0
    · let A : Matrix (Fin 2) (Fin 2) K := !![1, 1; 0, 1]
      let B : Matrix (Fin 2) (Fin 2) K := !![1, 0; -1, 1]
      let D : Matrix (Fin 2) (Fin 2) K := !![-1, 0; 0, 1]
      let J : Matrix (Fin 2) (Fin 2) K := !![0, 1; 1, 0]
      have hJ : J = A * B * A * D := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [J, A, B, D, Matrix.mul_apply, Fin.sum_univ_two]
      have hdetJ : (symMat r J).det = J.det ^ (r * (r + 1) / 2) := by
        rw [hJ, symMat_mul, symMat_mul, symMat_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul,
          Matrix.det_mul, Matrix.det_mul, Matrix.det_mul,
          det_symMat_of_upper r (by simp [A] : A 1 0 = 0),
          det_symMat_of_lower r (by simp [B] : B 0 1 = 0),
          det_symMat_of_upper r (by simp [D] : D 1 0 = 0)]
        ring
      have hJG : G = J * (J * G) := by
        rw [← Matrix.mul_assoc]
        have hJJ : J * J = 1 := by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [J, Matrix.mul_apply, Fin.sum_univ_two]
        rw [hJJ, Matrix.one_mul]
      have hJG00 : (J * G) 0 0 ≠ 0 := by
        simpa [J, Matrix.mul_apply, Fin.sum_univ_two] using h10
      rw [hJG, symMat_mul, Matrix.det_mul, Matrix.det_mul, hdetJ, hLU (J * G) hJG00, ← mul_pow]
    · push Not at h10
      exact det_symMat_of_upper r h10

/-- Determinant of the `r`-th symmetric-power matrix `symMat r G` over any integral domain. -/
theorem det_symMat {R : Type*} [CommRing R] [IsDomain R] (r : ℕ)
    (G : Matrix (Fin 2) (Fin 2) R) : (symMat r G).det = G.det ^ (r * (r + 1) / 2) := by
  let φ : R →+* FractionRing R := algebraMap R (FractionRing R)
  apply IsFractionRing.injective R (FractionRing R)
  change φ (symMat r G).det = φ (G.det ^ (r * (r + 1) / 2))
  rw [RingHom.map_det]
  change ((symMat r G).map φ).det = _
  rw [symMat_map, det_symMat_field, map_pow, RingHom.map_det]
  rfl

/-! ### Part 2: Binary Sylvester matrix `sylvMat` and its `GL(2)` transformation law -/

/-- Canonical equivalence `Fin (n + 1) ⊕ Fin (n + 1) ≃ Fin (2 * n + 2)`. -/
def sumEquiv (n : ℕ) : Fin (n + 1) ⊕ Fin (n + 1) ≃ Fin (2 * n + 2) :=
  finSumFinEquiv.trans (finCongr (by omega))

/-- Rectangular `(2n + 2) × (2n + 2)` Sylvester matrix of `(∂₀ Q, ∂₁ Q)` in the binary
basis. -/
noncomputable def sylvRect {R : Type*} [CommRing R] (n : ℕ) (Q : BinPoly R) :
    Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (2 * n + 2)) R :=
  Matrix.of fun row c ↦ match row with
    | Sum.inl r =>
      (MvPolynomial.X 0 ^ r.val * MvPolynomial.X 1 ^ (n - r.val) *
        MvPolynomial.pderiv 0 Q).coeff (binMonom (2 * n + 1) c)
    | Sum.inr r =>
      (MvPolynomial.X 0 ^ r.val * MvPolynomial.X 1 ^ (n - r.val) *
        MvPolynomial.pderiv 1 Q).coeff (binMonom (2 * n + 1) c)

/-- Square Sylvester matrix of `(∂₀ Q, ∂₁ Q)` on `Fin (n + 1) ⊕ Fin (n + 1)`. -/
noncomputable def sylvMat {R : Type*} [CommRing R] (n : ℕ) (Q : BinPoly R) :
    Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) R :=
  Matrix.submatrix (sylvRect n Q) id (sumEquiv n)

theorem sylvMat_C_mul {R : Type*} [CommRing R] (n : ℕ) (c : R) (Q : BinPoly R) :
    sylvMat n (MvPolynomial.C c * Q) = c • sylvMat n Q := by
  ext row col
  cases row with
  | inl r =>
    simp only [sylvMat, sylvRect, Matrix.submatrix_apply, Matrix.of_apply, id_eq,
      Matrix.smul_apply, smul_eq_mul, MvPolynomial.pderiv_C_mul]
    rw [show MvPolynomial.X 0 ^ r.val * MvPolynomial.X 1 ^ (n - r.val) *
        (MvPolynomial.C c * MvPolynomial.pderiv 0 Q) =
      MvPolynomial.C c * (MvPolynomial.X 0 ^ r.val * MvPolynomial.X 1 ^ (n - r.val) *
        MvPolynomial.pderiv 0 Q) by ring, MvPolynomial.coeff_C_mul]
  | inr r =>
    simp only [sylvMat, sylvRect, Matrix.submatrix_apply, Matrix.of_apply, id_eq,
      Matrix.smul_apply, smul_eq_mul, MvPolynomial.pderiv_C_mul]
    rw [show MvPolynomial.X 0 ^ r.val * MvPolynomial.X 1 ^ (n - r.val) *
        (MvPolynomial.C c * MvPolynomial.pderiv 1 Q) =
      MvPolynomial.C c * (MvPolynomial.X 0 ^ r.val * MvPolynomial.X 1 ^ (n - r.val) *
        MvPolynomial.pderiv 1 Q) by ring, MvPolynomial.coeff_C_mul]

theorem det_sylvMat_C_mul {R : Type*} [CommRing R] (n : ℕ) (c : R) (Q : BinPoly R) :
    (sylvMat n (MvPolynomial.C c * Q)).det = c ^ (2 * n + 2) * (sylvMat n Q).det := by
  rw [sylvMat_C_mul, Matrix.det_smul]
  have hcard : Fintype.card (Fin (n + 1) ⊕ Fin (n + 1)) = 2 * n + 2 := by
    simp; omega
  rw [hcard]

private lemma pderiv_binPoly_isHomogeneous {R : Type*} [CommRing R] {k : ℕ}
    {Q : BinPoly R} (hQ : Q.IsHomogeneous (k + 1)) (j : Fin 2) :
    (MvPolynomial.pderiv j Q).IsHomogeneous k := by
  intro e he
  rw [MvPolynomial.coeff_pderiv] at he
  have hne : Q.coeff (e + Finsupp.single j 1) ≠ 0 := left_ne_zero_of_mul he
  have hd := hQ hne
  rw [fin2_deg_eq_sum] at hd ⊢
  simp only [add_apply, Finsupp.single_apply] at hd
  fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ↓reduceIte, add_zero] at hd <;>
    omega

private abbrev scalarBlock {R : Type*} [CommRing R] (m : ℕ) (a b c d : R) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R :=
  Matrix.fromBlocks (a • (1 : Matrix (Fin m) (Fin m) R)) (b • (1 : Matrix (Fin m) (Fin m) R))
    (c • (1 : Matrix (Fin m) (Fin m) R)) (d • (1 : Matrix (Fin m) (Fin m) R))

private lemma sylvRect_binSubst_eq {R : Type*} [CommRing R] (n : ℕ)
    (G : Matrix (Fin 2) (Fin 2) R) {Q : BinPoly R} (hQ : Q.IsHomogeneous (n + 2)) :
    Matrix.fromBlocks (symMat n G) 0 0 (symMat n G) * sylvRect n (binSubst G Q) =
      scalarBlock (n + 1) (G 0 0) (G 1 0) (G 0 1) (G 1 1) *
        sylvRect n Q * symMat (2 * n + 1) G := by
  have hX_hom : ∀ i : Fin (n + 1),
      (MvPolynomial.X 0 ^ i.val * MvPolynomial.X 1 ^ (n - i.val) : BinPoly R).IsHomogeneous n := by
    intro i
    have h0 := (MvPolynomial.isHomogeneous_X R (0 : Fin 2)).pow i.val
    have h1 := (MvPolynomial.isHomogeneous_X R (1 : Fin 2)).pow (n - i.val)
    have hmul := h0.mul h1
    rwa [one_mul, one_mul, Nat.add_sub_of_le (by omega)] at hmul
  have hQ0 : (MvPolynomial.pderiv 0 Q).IsHomogeneous (n + 1) :=
    pderiv_binPoly_isHomogeneous hQ 0
  have hQ1 : (MvPolynomial.pderiv 1 Q).IsHomogeneous (n + 1) :=
    pderiv_binPoly_isHomogeneous hQ 1
  have hdeg : n + (n + 1) = 2 * n + 1 := by omega
  ext row j
  cases row with
  | inl i =>
    have hL : (Matrix.fromBlocks (symMat n G) 0 0 (symMat n G) *
        sylvRect n (binSubst G Q)) (Sum.inl i) j =
        (binSubst G (MvPolynomial.X 0 ^ i.val * MvPolynomial.X 1 ^ (n - i.val)) *
          MvPolynomial.pderiv 0 (binSubst G Q)).coeff (binMonom (2 * n + 1) j) := by
      simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
      conv_rhs =>
        rw [binPoly_as_binMonom_sum (binSubst_isHomogeneous G (hX_hom i)),
          Finset.sum_mul, MvPolynomial.coeff_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [mul_assoc, MvPolynomial.coeff_C_mul]; rfl
    have hR : (scalarBlock (n + 1) (G 0 0) (G 1 0) (G 0 1) (G 1 1) *
        sylvRect n Q * symMat (2 * n + 1) G) (Sum.inl i) j =
        (binSubst G (MvPolynomial.C (G 0 0) *
            (MvPolynomial.X 0 ^ i.val * MvPolynomial.X 1 ^ (n - i.val) * MvPolynomial.pderiv 0 Q) +
          MvPolynomial.C (G 1 0) *
            (MvPolynomial.X 0 ^ i.val * MvPolynomial.X 1 ^ (n - i.val) *
              MvPolynomial.pderiv 1 Q))).coeff (binMonom (2 * n + 1) j) := by
      have hH : (MvPolynomial.C (G 0 0) *
            (MvPolynomial.X 0 ^ i.val * MvPolynomial.X 1 ^ (n - i.val) * MvPolynomial.pderiv 0 Q) +
          MvPolynomial.C (G 1 0) *
            (MvPolynomial.X 0 ^ i.val * MvPolynomial.X 1 ^ (n - i.val) *
              MvPolynomial.pderiv 1 Q)).IsHomogeneous (2 * n + 1) := by
        have ha : (MvPolynomial.X 0 ^ i.val * MvPolynomial.X 1 ^ (n - i.val) *
            MvPolynomial.pderiv 0 Q).IsHomogeneous (2 * n + 1) := hdeg ▸ (hX_hom i).mul hQ0
        have hb : (MvPolynomial.X 0 ^ i.val * MvPolynomial.X 1 ^ (n - i.val) *
            MvPolynomial.pderiv 1 Q).IsHomogeneous (2 * n + 1) := hdeg ▸ (hX_hom i).mul hQ1
        have ha' : (MvPolynomial.C (G 0 0) *
            (MvPolynomial.X 0 ^ i.val * MvPolynomial.X 1 ^ (n - i.val) *
              MvPolynomial.pderiv 0 Q)).IsHomogeneous (2 * n + 1) := by
          simpa only [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 2) (G 0 0)).mul ha
        have hb' : (MvPolynomial.C (G 1 0) *
            (MvPolynomial.X 0 ^ i.val * MvPolynomial.X 1 ^ (n - i.val) *
              MvPolynomial.pderiv 1 Q)).IsHomogeneous (2 * n + 1) := by
          simpa only [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 2) (G 1 0)).mul hb
        exact ha'.add hb'
      rw [coeff_binSubst_of_isHomogeneous G hH j, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1
      simp only [scalarBlock, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte, AddMonoidAlgebra.coeff_add, add_apply, MvPolynomial.coeff_C_mul]
      rfl
    rw [hL, hR, pderiv_zero_binSubst]
    congr 1
    simp only [map_add, map_mul, binSubst_C]
    ring
  | inr i =>
    have hL : (Matrix.fromBlocks (symMat n G) 0 0 (symMat n G) *
        sylvRect n (binSubst G Q)) (Sum.inr i) j =
        (binSubst G (MvPolynomial.X 0 ^ i.val * MvPolynomial.X 1 ^ (n - i.val)) *
          MvPolynomial.pderiv 1 (binSubst G Q)).coeff (binMonom (2 * n + 1) j) := by
      simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
      conv_rhs =>
        rw [binPoly_as_binMonom_sum (binSubst_isHomogeneous G (hX_hom i)),
          Finset.sum_mul, MvPolynomial.coeff_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [mul_assoc, MvPolynomial.coeff_C_mul]; rfl
    have hR : (scalarBlock (n + 1) (G 0 0) (G 1 0) (G 0 1) (G 1 1) *
        sylvRect n Q * symMat (2 * n + 1) G) (Sum.inr i) j =
        (binSubst G (MvPolynomial.C (G 0 1) *
            (MvPolynomial.X 0 ^ i.val * MvPolynomial.X 1 ^ (n - i.val) * MvPolynomial.pderiv 0 Q) +
          MvPolynomial.C (G 1 1) *
            (MvPolynomial.X 0 ^ i.val * MvPolynomial.X 1 ^ (n - i.val) *
              MvPolynomial.pderiv 1 Q))).coeff (binMonom (2 * n + 1) j) := by
      have hH : (MvPolynomial.C (G 0 1) *
            (MvPolynomial.X 0 ^ i.val * MvPolynomial.X 1 ^ (n - i.val) * MvPolynomial.pderiv 0 Q) +
          MvPolynomial.C (G 1 1) *
            (MvPolynomial.X 0 ^ i.val * MvPolynomial.X 1 ^ (n - i.val) *
              MvPolynomial.pderiv 1 Q)).IsHomogeneous (2 * n + 1) := by
        have ha : (MvPolynomial.X 0 ^ i.val * MvPolynomial.X 1 ^ (n - i.val) *
            MvPolynomial.pderiv 0 Q).IsHomogeneous (2 * n + 1) := hdeg ▸ (hX_hom i).mul hQ0
        have hb : (MvPolynomial.X 0 ^ i.val * MvPolynomial.X 1 ^ (n - i.val) *
            MvPolynomial.pderiv 1 Q).IsHomogeneous (2 * n + 1) := hdeg ▸ (hX_hom i).mul hQ1
        have ha' : (MvPolynomial.C (G 0 1) *
            (MvPolynomial.X 0 ^ i.val * MvPolynomial.X 1 ^ (n - i.val) *
              MvPolynomial.pderiv 0 Q)).IsHomogeneous (2 * n + 1) := by
          simpa only [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 2) (G 0 1)).mul ha
        have hb' : (MvPolynomial.C (G 1 1) *
            (MvPolynomial.X 0 ^ i.val * MvPolynomial.X 1 ^ (n - i.val) *
              MvPolynomial.pderiv 1 Q)).IsHomogeneous (2 * n + 1) := by
          simpa only [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 2) (G 1 1)).mul hb
        exact ha'.add hb'
      rw [coeff_binSubst_of_isHomogeneous G hH j, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1
      simp only [scalarBlock, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte, AddMonoidAlgebra.coeff_add, add_apply, MvPolynomial.coeff_C_mul]
      rfl
    rw [hL, hR, pderiv_one_binSubst]
    congr 1
    simp only [map_add, map_mul, binSubst_C]
    ring

private lemma det_fromBlocks_scalar {R : Type*} [CommRing R] (m : ℕ) (a b c d : R) :
    (scalarBlock m a b c d).det = (a * d - b * c) ^ m := by
  let M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R := scalarBlock m a b c d
  let grp : Fin m ⊕ Fin m → Fin m := Sum.elim id id
  have hbt : M.BlockTriangular grp := by
    intro x y hlt
    have hne : grp x ≠ grp y := ne_of_gt hlt
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        have hne' : i ≠ j := hne
        simp [M, scalarBlock, Matrix.one_apply_ne hne']
      | inr j =>
        have hne' : i ≠ j := hne
        simp [M, scalarBlock, Matrix.one_apply_ne hne']
    | inr i =>
      cases y with
      | inl j =>
        have hne' : i ≠ j := hne
        simp [M, scalarBlock, Matrix.one_apply_ne hne']
      | inr j =>
        have hne' : i ≠ j := hne
        simp [M, scalarBlock, Matrix.one_apply_ne hne']
  rw [show scalarBlock m a b c d = M from rfl, hbt.det_fintype]
  have hblk : ∀ i : Fin m, (M.toSquareBlock grp i).det = a * d - b * c := by
    intro i
    let e : { x : Fin m ⊕ Fin m // grp x = i } ≃ Fin 2 :=
      { toFun := fun x ↦ match x.val with | Sum.inl _ => 0 | Sum.inr _ => 1
        invFun := fun k ↦ if k = 0 then ⟨Sum.inl i, rfl⟩ else ⟨Sum.inr i, rfl⟩
        left_inv := fun x ↦ by
          rcases x with ⟨x, hx⟩
          cases x with
          | inl j =>
            have hj : j = i := hx
            subst hj; simp
          | inr j =>
            have hj : j = i := hx
            subst hj; simp
        right_inv := fun k ↦ by fin_cases k <;> simp }
    have hre : Matrix.reindex e e (M.toSquareBlock grp i) = !![a, b; c, d] := by
      ext r s; fin_cases r <;> fin_cases s <;>
        simp [e, M, scalarBlock, Matrix.toSquareBlock_def, Matrix.reindex_apply]
    rw [← Matrix.det_reindex_self e (M.toSquareBlock grp i), hre, Matrix.det_fin_two_of]
  rw [Finset.prod_congr rfl fun i _ ↦ hblk i, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-- Exact `GL(2)` covariance of the Sylvester resultant `(sylvMat n Q).det`. -/
theorem det_sylvMat_binSubst {R : Type*} [CommRing R] [IsDomain R] (n : ℕ)
    (G : Matrix (Fin 2) (Fin 2) R) (hG : G.det ≠ 0) {Q : BinPoly R}
    (hQ : Q.IsHomogeneous (n + 2)) :
    (sylvMat n (binSubst G Q)).det = G.det ^ ((n + 2) * (n + 1)) * (sylvMat n Q).det := by
  have hrect := sylvRect_binSubst_eq n G hQ
  have hsq : Matrix.fromBlocks (symMat n G) 0 0 (symMat n G) * sylvMat n (binSubst G Q) =
      scalarBlock (n + 1) (G 0 0) (G 1 0) (G 0 1) (G 1 1) * sylvMat n Q *
        Matrix.reindex (sumEquiv n).symm (sumEquiv n).symm (symMat (2 * n + 1) G) := by
    ext row col
    have h := congrArg (fun M ↦ M row (sumEquiv n col)) hrect
    simp only [sylvMat, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.reindex_apply,
      Equiv.symm_symm, id_eq] at h ⊢
    rw [h]
    exact (Equiv.sum_comp (sumEquiv n) _).symm
  have hdet := congrArg Matrix.det hsq
  rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_reindex_self, det_symMat n G, det_symMat (2 * n + 1) G,
    det_fromBlocks_scalar (n + 1) (G 0 0) (G 1 0) (G 0 1) (G 1 1)] at hdet
  have hdet2 : G 0 0 * G 1 1 - G 1 0 * G 0 1 = G.det := by
    rw [Matrix.det_fin_two]; ring
  rw [hdet2] at hdet
  have hexp1 : n * (n + 1) / 2 + n * (n + 1) / 2 = n * (n + 1) := by
    have heven : 2 ∣ n * (n + 1) := Nat.even_mul_succ_self n |>.two_dvd
    omega
  have hexp2 : (2 * n + 1) * (2 * n + 1 + 1) / 2 = (2 * n + 1) * (n + 1) := by
    have : (2 * n + 1) * (2 * n + 1 + 1) = 2 * ((2 * n + 1) * (n + 1)) := by ring
    omega
  have hexp3 : (n + 1) + (2 * n + 1) * (n + 1) = n * (n + 1) + (n + 2) * (n + 1) := by ring
  rw [← pow_add, hexp1, hexp2] at hdet
  have hmul : G.det ^ (n * (n + 1)) * (sylvMat n (binSubst G Q)).det =
      G.det ^ (n * (n + 1)) * (G.det ^ ((n + 2) * (n + 1)) * (sylvMat n Q).det) := by
    calc G.det ^ (n * (n + 1)) * (sylvMat n (binSubst G Q)).det
        = G.det ^ (n + 1) * (sylvMat n Q).det * G.det ^ ((2 * n + 1) * (n + 1)) := hdet
      _ = (G.det ^ (n + 1) * G.det ^ ((2 * n + 1) * (n + 1))) * (sylvMat n Q).det := by ring
      _ = G.det ^ ((n + 1) + (2 * n + 1) * (n + 1)) * (sylvMat n Q).det := by rw [← pow_add]
      _ = G.det ^ (n * (n + 1) + (n + 2) * (n + 1)) * (sylvMat n Q).det := by rw [hexp3]
      _ = G.det ^ (n * (n + 1)) * (G.det ^ ((n + 2) * (n + 1)) * (sylvMat n Q).det) := by
          rw [pow_add, mul_assoc]
  exact mul_left_cancel₀ (pow_ne_zero _ hG) hmul

private lemma sylvRect_entry_inl {R : Type*} [CommRing R] (n : ℕ) (Q : BinPoly R)
    (r : Fin (n + 1)) (c : Fin (2 * n + 2)) :
    sylvRect n Q (Sum.inl r) c =
      if h : r.val ≤ c.val ∧ c.val ≤ r.val + (n + 1) then
        ((c.val - r.val + 1 : ℕ) : R) * Q.coeff (binMonom (n + 2) ⟨c.val - r.val + 1, by omega⟩)
      else 0 := by
  change (MvPolynomial.X 0 ^ r.val * MvPolynomial.X 1 ^ (n - r.val) *
    MvPolynomial.pderiv 0 Q).coeff (binMonom (2 * n + 1) c) = _
  have hmon : (MvPolynomial.X 0 ^ r.val * MvPolynomial.X 1 ^ (n - r.val) : BinPoly R) =
      MvPolynomial.monomial (binMonom n r) 1 := by
    rw [MvPolynomial.monomial_eq, map_one, one_mul,
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two,
      binMonom_zero, binMonom_one]
  rw [hmon, MvPolynomial.coeff_monomial_mul']
  have hiff :
      binMonom n r ≤ binMonom (2 * n + 1) c ↔ r.val ≤ c.val ∧ c.val ≤ r.val + (n + 1) := by
    constructor
    · intro hle
      have h0 := hle 0; have h1 := hle 1
      simp only [binMonom_zero, binMonom_one] at h0 h1; omega
    · intro h j; fin_cases j
      · simp only [Fin.zero_eta, binMonom_zero]; omega
      · simp only [Fin.mk_one, binMonom_one]; omega
  by_cases h : r.val ≤ c.val ∧ c.val ≤ r.val + (n + 1)
  · simp only [hiff.mpr h, ↓reduceIte, one_mul, MvPolynomial.coeff_pderiv]
    rw [dite_eq_left_of_eq_true (eq_true h)]
    have hsub0 : (binMonom (2 * n + 1) c - binMonom n r) 0 = c.val - r.val := by simp
    have hadd : (binMonom (2 * n + 1) c - binMonom n r) + Finsupp.single 0 1 =
        binMonom (n + 2) ⟨c.val - r.val + 1, by omega⟩ := by
      ext j; fin_cases j
      · simp
      · simp; omega
    rw [hsub0, hadd, Nat.cast_succ, mul_comm]
  · simp only [mt hiff.mp h, ↓reduceIte]
    rw [dite_eq_right_of_eq_false (eq_false h)]

private lemma sylvRect_entry_inr {R : Type*} [CommRing R] (n : ℕ) (Q : BinPoly R)
    (r : Fin (n + 1)) (c : Fin (2 * n + 2)) :
    sylvRect n Q (Sum.inr r) c =
      if h : r.val ≤ c.val ∧ c.val ≤ r.val + (n + 1) then
        ((n + 2 - (c.val - r.val) : ℕ) : R) * Q.coeff (binMonom (n + 2) ⟨c.val - r.val, by omega⟩)
      else 0 := by
  change (MvPolynomial.X 0 ^ r.val * MvPolynomial.X 1 ^ (n - r.val) *
    MvPolynomial.pderiv 1 Q).coeff (binMonom (2 * n + 1) c) = _
  have hmon : (MvPolynomial.X 0 ^ r.val * MvPolynomial.X 1 ^ (n - r.val) : BinPoly R) =
      MvPolynomial.monomial (binMonom n r) 1 := by
    rw [MvPolynomial.monomial_eq, map_one, one_mul,
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two,
      binMonom_zero, binMonom_one]
  rw [hmon, MvPolynomial.coeff_monomial_mul']
  have hiff :
      binMonom n r ≤ binMonom (2 * n + 1) c ↔ r.val ≤ c.val ∧ c.val ≤ r.val + (n + 1) := by
    constructor
    · intro hle
      have h0 := hle 0; have h1 := hle 1
      simp only [binMonom_zero, binMonom_one] at h0 h1; omega
    · intro h j; fin_cases j
      · simp only [Fin.zero_eta, binMonom_zero]; omega
      · simp only [Fin.mk_one, binMonom_one]; omega
  by_cases h : r.val ≤ c.val ∧ c.val ≤ r.val + (n + 1)
  · simp only [hiff.mpr h, ↓reduceIte, one_mul, MvPolynomial.coeff_pderiv]
    rw [dite_eq_left_of_eq_true (eq_true h)]
    have hsub1 : (binMonom (2 * n + 1) c - binMonom n r) 1 = n + 1 - (c.val - r.val) := by
      simp; omega
    have hadd : (binMonom (2 * n + 1) c - binMonom n r) + Finsupp.single 1 1 =
        binMonom (n + 2) ⟨c.val - r.val, by omega⟩ := by
      ext j; fin_cases j
      · simp
      · simp; omega
    have hcast : ((n + 1 - (c.val - r.val) : ℕ) : R) + 1 = ((n + 2 - (c.val - r.val) : ℕ) : R) := by
      rw [← Nat.cast_succ]; congr 1; omega
    rw [hsub1, hadd, hcast, mul_comm]
  · simp only [mt hiff.mp h, ↓reduceIte]
    rw [dite_eq_right_of_eq_false (eq_false h)]

/-- If every binary coefficient of `Q : BinPoly Poly3` is homogeneous of `X`-degree `D`,
then `(sylvMat n Q).det` is homogeneous of `X`-degree `(2 * n + 2) * D`. -/
theorem det_sylvMat_isHomogeneous {n D : ℕ} {Q : BinPoly Poly3}
    (hQ : ∀ e : Fin 2 →₀ ℕ, (Q.coeff e).IsHomogeneous D) :
    (sylvMat n Q).det.IsHomogeneous ((2 * n + 2) * D) := by
  have hent : ∀ row col, (sylvMat n Q row col).IsHomogeneous D := by
    intro row col
    cases row with
    | inl r =>
      change (sylvRect n Q (Sum.inl r) (sumEquiv n col)).IsHomogeneous D
      rw [sylvRect_entry_inl]
      split_ifs
      · rw [← map_natCast (MvPolynomial.C : ℂ →+* Poly3)]
        simpa only [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 3) _).mul (hQ _)
      · exact MvPolynomial.isHomogeneous_zero _ _ _
    | inr r =>
      change (sylvRect n Q (Sum.inr r) (sumEquiv n col)).IsHomogeneous D
      rw [sylvRect_entry_inr]
      split_ifs
      · rw [← map_natCast (MvPolynomial.C : ℂ →+* Poly3)]
        simpa only [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 3) _).mul (hQ _)
      · exact MvPolynomial.isHomogeneous_zero _ _ _
  rw [Matrix.det_apply]
  refine MvPolynomial.IsHomogeneous.sum Finset.univ _ _ fun σ _ ↦ ?_
  have hprod : (∏ x : Fin (n + 1) ⊕ Fin (n + 1), sylvMat n Q (σ x) x).IsHomogeneous
      ((2 * n + 2) * D) := by
    have h := MvPolynomial.IsHomogeneous.prod Finset.univ
      (fun x : Fin (n + 1) ⊕ Fin (n + 1) ↦ sylvMat n Q (σ x) x)
      (fun _ ↦ D) (fun x _ ↦ hent (σ x) x)
    have hsum : ∑ _x : Fin (n + 1) ⊕ Fin (n + 1), D = (2 * n + 2) * D := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
        smul_eq_mul]
      ring
    rwa [hsum] at h
  have hsign : (Equiv.Perm.sign σ) • (∏ x, sylvMat n Q (σ x) x) =
      MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ x, sylvMat n Q (σ x) x := by
    rw [Units.smul_def, zsmul_eq_mul, ← map_intCast (MvPolynomial.C : ℂ →+* Poly3)]
  rw [hsign]
  simpa only [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 3) _).mul hprod

/-! ### Part 3: `binRestrict`, `binLift`, frame transformation law, and valuation lower bound -/

/-- Restriction `SymPoly →ₐ[Poly3] BinPoly Poly3` setting `T₂ = 0`. -/
noncomputable def binRestrict : SymPoly →ₐ[Poly3] BinPoly Poly3 :=
  MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, (0 : BinPoly Poly3)]

@[simp] theorem binRestrict_X_zero : binRestrict (MvPolynomial.X 0) = MvPolynomial.X 0 := by
  simp [binRestrict]

@[simp] theorem binRestrict_X_one : binRestrict (MvPolynomial.X 1) = MvPolynomial.X 1 := by
  simp [binRestrict]

@[simp] theorem binRestrict_X_two : binRestrict (MvPolynomial.X 2) = 0 := by
  simp [binRestrict]

theorem binRestrict_C (p : Poly3) : binRestrict (MvPolynomial.C p) = MvPolynomial.C p :=
  MvPolynomial.aeval_C _ p

theorem binRestrict_coeff (P : SymPoly) (e : Fin 2 →₀ ℕ) :
    (binRestrict P).coeff e = P.coeff (Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1)) := by
  classical
  let e3 : Fin 3 →₀ ℕ := Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1)
  conv_lhs => rw [P.as_sum, map_sum, MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single e3]
  · rw [MvPolynomial.monomial_eq, map_mul, binRestrict_C,
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three,
      map_mul, map_mul, map_pow, map_pow, map_pow,
      binRestrict_X_zero, binRestrict_X_one, binRestrict_X_two]
    have h0 : e3 0 = e 0 := by simp [e3]
    have h1 : e3 1 = e 1 := by simp [e3]
    have h2 : e3 2 = 0 := by simp [e3]
    rw [h0, h1, h2, pow_zero, mul_one]
    have hmon : MvPolynomial.C (P.coeff e3) * (MvPolynomial.X 0 ^ e 0 * MvPolynomial.X 1 ^ e 1) =
        MvPolynomial.monomial e (P.coeff e3) := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        Fin.prod_univ_two]
    rw [hmon, MvPolynomial.coeff_monomial]; simp; rfl
  · intro d _ hne
    rw [MvPolynomial.monomial_eq, map_mul, binRestrict_C,
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three,
      map_mul, map_mul, map_pow, map_pow, map_pow,
      binRestrict_X_zero, binRestrict_X_one, binRestrict_X_two]
    by_cases hd2 : d 2 = 0
    · rw [hd2, pow_zero, mul_one]
      let d2 : Fin 2 →₀ ℕ := Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1)
      have hmon : MvPolynomial.C (P.coeff d) * (MvPolynomial.X 0 ^ d 0 * MvPolynomial.X 1 ^ d 1) =
          MvPolynomial.monomial d2 (P.coeff d) := by
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
          Fin.prod_univ_two]
        simp [d2]
      have hd2_ne : d2 ≠ e := by
        intro heq; apply hne; ext j; fin_cases j
        · simpa [d2, e3] using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) heq
        · simpa [d2, e3] using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) heq
        · simp [e3, hd2]
      rw [hmon, MvPolynomial.coeff_monomial]; simp [hd2_ne.symm]
    · rw [zero_pow hd2, mul_zero, mul_zero, AddMonoidAlgebra.coeff_zero, zero_apply]
  · intro hnot
    have hz : P.coeff e3 = 0 := MvPolynomial.notMem_support_iff.mp hnot
    rw [hz, map_zero, map_zero, AddMonoidAlgebra.coeff_zero, zero_apply]

theorem binRestrict_isHomogeneous {k : ℕ} {P : SymPoly} (hP : P.IsHomogeneous k) :
    (binRestrict P).IsHomogeneous k := by
  intro e he
  rw [binRestrict_coeff] at he
  have hd := hP he
  rw [fin2_deg_eq_sum]
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_three] at hd
  simpa using hd

/-- Koszul lift `BinPoly Poly3 →ₐ[Poly3] SymPoly` sending `(u₀, u₁)` to
`(α₁(v), -α₀(v))`. -/
noncomputable def binLift (v : Fin 3 → Poly3) : BinPoly Poly3 →ₐ[Poly3] SymPoly :=
  MvPolynomial.aeval ![alphaPoly v 1, -alphaPoly v 0]

theorem eulerDeriv_binLift (v : Fin 3 → Poly3) (B : BinPoly Poly3) :
    eulerDeriv v (binLift v B) = 0 := by
  induction B using MvPolynomial.induction_on with
  | C p => simp [eulerDeriv_C]
  | add P Q hP hQ => simp [map_add, hP, hQ]
  | mul_X P i ih =>
    rw [map_mul, eulerDeriv_mul, ih, zero_mul, zero_add]
    have hi : eulerDeriv v (binLift v (MvPolynomial.X i)) = 0 := by
      fin_cases i
      · rw [Fin.zero_eta, binLift, MvPolynomial.aeval_X, Matrix.cons_val_zero]
        exact eulerDeriv_alphaPoly v 1
      · rw [Fin.mk_one, binLift, MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero,
          map_neg, eulerDeriv_alphaPoly, neg_zero]
    rw [hi, mul_zero]

theorem binRestrict_binLift (v : Fin 3 → Poly3) {k : ℕ} {B : BinPoly Poly3}
    (hB : B.IsHomogeneous k) :
    binRestrict (binLift v B) = MvPolynomial.C (v 2 ^ k) * B := by
  have hcomp : binRestrict.comp (binLift v) =
      MvPolynomial.aeval ![MvPolynomial.C (v 2) * MvPolynomial.X 0,
        MvPolynomial.C (v 2) * MvPolynomial.X 1] := by
    apply MvPolynomial.algHom_ext; intro i
    fin_cases i
    · rw [Fin.zero_eta]; simp [AlgHom.comp_apply, binLift, alphaPoly_one]
    · rw [Fin.mk_one]; simp [AlgHom.comp_apply, binLift, alphaPoly_zero]
  have happly := congrArg (fun f : BinPoly Poly3 →ₐ[Poly3] BinPoly Poly3 ↦ f B) hcomp
  rw [AlgHom.comp_apply] at happly
  rw [happly, binPoly_as_binMonom_sum hB, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
    MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow]
  rw [← map_pow, ← map_pow]
  have hexp : v 2 ^ i.val * v 2 ^ (k - i.val) = v 2 ^ k := by
    rw [← pow_add, Nat.add_sub_of_le (by omega)]
  calc MvPolynomial.C (B.coeff (binMonom k i)) *
        (MvPolynomial.C (v 2 ^ i.val) * MvPolynomial.X (0 : Fin 2) ^ i.val *
          (MvPolynomial.C (v 2 ^ (k - i.val)) * MvPolynomial.X (1 : Fin 2) ^ (k - i.val)))
      = MvPolynomial.C (v 2 ^ i.val * v 2 ^ (k - i.val)) *
        (MvPolynomial.C (B.coeff (binMonom k i)) *
          (MvPolynomial.X (0 : Fin 2) ^ i.val * MvPolynomial.X (1 : Fin 2) ^ (k - i.val))) := by
          rw [map_mul]; ring
    _ = MvPolynomial.C (v 2) ^ k *
        (MvPolynomial.C (B.coeff (binMonom k i)) *
          (MvPolynomial.X (0 : Fin 2) ^ i.val * MvPolynomial.X (1 : Fin 2) ^ (k - i.val))) := by
          rw [hexp, map_pow]

/-- Koszul lift identity: any `T`-homogeneous `Q` annihilated by `eulerDeriv v` (`v 2 ≠ 0`)
satisfies `C (v 2 ^ k) * Q = binLift v (binRestrict Q)`. -/
theorem lift_eq_of_eulerDeriv {v : Fin 3 → Poly3} (hv2 : v 2 ≠ 0) {k : ℕ} {Q : SymPoly}
    (hQ : Q.IsHomogeneous k) (hE : eulerDeriv v Q = 0) :
    MvPolynomial.C (v 2 ^ k) * Q = binLift v (binRestrict Q) := by
  rw [← sub_eq_zero]
  apply symPoly_eq_zero_of_eulerDeriv_and_e2_zero hv2
  · rw [map_sub, eulerDeriv_C_mul, hE, mul_zero, eulerDeriv_binLift, sub_self]
  · intro e he2
    let e2 : Fin 2 →₀ ℕ := Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1)
    have he_eq : Finsupp.single (0 : Fin 3) (e2 0) + Finsupp.single 1 (e2 1) = e := by
      ext j; fin_cases j
      · simp [e2]
      · simp [e2]
      · simp [he2]
    rw [← he_eq, ← binRestrict_coeff, map_sub, map_mul, binRestrict_C,
      binRestrict_binLift v (binRestrict_isHomogeneous hQ), sub_self,
      AddMonoidAlgebra.coeff_zero, zero_apply]

/-- `2 × 2` polynomial transition matrix relating `binRestrict P` and
`binRestrict (symSubst F.B P)`. -/
noncomputable def frameBinMat {a : Fin 3 → ℂ} (F : LinearFrame a) :
    Matrix (Fin 2) (Fin 2) Poly3 :=
  !![MvPolynomial.C F.M.det *
      (MvPolynomial.C (F.B 1 1) * MvPolynomial.X 2 - MvPolynomial.C (F.B 2 1) * MvPolynomial.X 1),
     MvPolynomial.C F.M.det *
      (-MvPolynomial.C (F.B 0 1) * MvPolynomial.X 2 + MvPolynomial.C (F.B 2 1) * MvPolynomial.X 0);
     MvPolynomial.C F.M.det *
      (-MvPolynomial.C (F.B 1 0) * MvPolynomial.X 2 + MvPolynomial.C (F.B 2 0) * MvPolynomial.X 1),
     MvPolynomial.C F.M.det *
      (MvPolynomial.C (F.B 0 0) * MvPolynomial.X 2 - MvPolynomial.C (F.B 2 0) * MvPolynomial.X 0)]

theorem det_frameBinMat {a : Fin 3 → ℂ} (F : LinearFrame a) :
    (frameBinMat F).det = MvPolynomial.C F.M.det * MvPolynomial.X 2 * F.form 2 := by
  obtain ⟨_, _, _, _, _, _, c20, c21, c22⟩ := cofactor_eq_det_mul_inv F.mul_BM
  have hMB_det : F.M.det * F.B.det = 1 := by
    rw [← Matrix.det_mul, F.mul_MB, Matrix.det_one]
  have hform2 : F.form 2 =
      MvPolynomial.C (F.M 2 0) * MvPolynomial.X 0 +
      MvPolynomial.C (F.M 2 1) * MvPolynomial.X 1 +
      MvPolynomial.C (F.M 2 2) * MvPolynomial.X 2 := by
    change linearFormPoly (F.M 2) = _
    rw [linearFormPoly_def]
    simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq]
  have e20 : (MvPolynomial.C (F.B 1 0) * MvPolynomial.C (F.B 2 1) -
      MvPolynomial.C (F.B 1 1) * MvPolynomial.C (F.B 2 0) : Poly3) =
      MvPolynomial.C F.B.det * MvPolynomial.C (F.M 2 0) := by
    rw [← map_mul, ← map_mul, ← map_sub, ← map_mul, c20]
  have e21 : (MvPolynomial.C (F.B 2 0) * MvPolynomial.C (F.B 0 1) -
      MvPolynomial.C (F.B 2 1) * MvPolynomial.C (F.B 0 0) : Poly3) =
      MvPolynomial.C F.B.det * MvPolynomial.C (F.M 2 1) := by
    rw [← map_mul, ← map_mul, ← map_sub, ← map_mul, c21]
  have e22 : (MvPolynomial.C (F.B 0 0) * MvPolynomial.C (F.B 1 1) -
      MvPolynomial.C (F.B 0 1) * MvPolynomial.C (F.B 1 0) : Poly3) =
      MvPolynomial.C F.B.det * MvPolynomial.C (F.M 2 2) := by
    rw [← map_mul, ← map_mul, ← map_sub, ← map_mul, c22]
  have h1 : MvPolynomial.C F.M.det * MvPolynomial.C F.B.det = (1 : Poly3) := by
    rw [← map_mul, hMB_det, map_one]
  rw [frameBinMat, Matrix.det_fin_two_of, hform2]
  calc (MvPolynomial.C F.M.det : Poly3) * (MvPolynomial.C (F.B 1 1) * MvPolynomial.X 2 -
          MvPolynomial.C (F.B 2 1) * MvPolynomial.X 1) *
        (MvPolynomial.C F.M.det * (MvPolynomial.C (F.B 0 0) * MvPolynomial.X 2 -
          MvPolynomial.C (F.B 2 0) * MvPolynomial.X 0)) -
      MvPolynomial.C F.M.det * (-MvPolynomial.C (F.B 0 1) * MvPolynomial.X 2 +
          MvPolynomial.C (F.B 2 1) * MvPolynomial.X 0) *
        (MvPolynomial.C F.M.det * (-MvPolynomial.C (F.B 1 0) * MvPolynomial.X 2 +
          MvPolynomial.C (F.B 2 0) * MvPolynomial.X 1))
      = MvPolynomial.C F.M.det * MvPolynomial.C F.M.det * MvPolynomial.X 2 *
        ((MvPolynomial.C (F.B 1 0) * MvPolynomial.C (F.B 2 1) -
            MvPolynomial.C (F.B 1 1) * MvPolynomial.C (F.B 2 0)) * MvPolynomial.X 0 +
         (MvPolynomial.C (F.B 2 0) * MvPolynomial.C (F.B 0 1) -
            MvPolynomial.C (F.B 2 1) * MvPolynomial.C (F.B 0 0)) * MvPolynomial.X 1 +
         (MvPolynomial.C (F.B 0 0) * MvPolynomial.C (F.B 1 1) -
            MvPolynomial.C (F.B 0 1) * MvPolynomial.C (F.B 1 0)) * MvPolynomial.X 2) := by ring
    _ = MvPolynomial.C F.M.det * (MvPolynomial.C F.M.det * MvPolynomial.C F.B.det) *
        MvPolynomial.X 2 *
        (MvPolynomial.C (F.M 2 0) * MvPolynomial.X 0 +
         MvPolynomial.C (F.M 2 1) * MvPolynomial.X 1 +
         MvPolynomial.C (F.M 2 2) * MvPolynomial.X 2) := by rw [e20, e21, e22]; ring
    _ = _ := by rw [h1]; ring

/-- Frame transformation law for the Sylvester resultant of `P` with `eulerDeriv X P = 0`. -/
theorem det_sylvMat_frame_transform {a : Fin 3 → ℂ} (F : LinearFrame a) (n : ℕ)
    {P : SymPoly} (hP : P.IsHomogeneous (n + 2)) (hE : eulerDeriv MvPolynomial.X P = 0) :
    F.form 2 ^ ((n + 2) * (n + 1)) * (sylvMat n (binRestrict P)).det =
      MvPolynomial.C (F.M.det ^ ((n + 2) * (n + 1))) *
        MvPolynomial.X 2 ^ ((n + 2) * (n + 1)) *
        (sylvMat n (binRestrict (symSubst F.B P))).det := by
  let Q := symSubst F.B P
  have hQ_hom : Q.IsHomogeneous (n + 2) := symSubst_isHomogeneous F.B hP
  have hEQ : eulerDeriv F.form Q = 0 := by
    have hch := eulerDerivX_symSubst_M F Q
    rw [symSubst_M_B, hE] at hch
    have h1 := congrArg (symSubst F.B) hch.symm
    rwa [symSubst_B_M, map_zero] at h1
  have hF2_ne : F.form 2 ≠ 0 := by
    intro h0
    have := congrArg (linearSubst F.B) h0
    rw [linearSubst_B_form, map_zero] at this
    exact MvPolynomial.X_ne_zero 2 this
  have hMdet_ne : F.M.det ≠ 0 := by
    have h1 : F.M.det * F.B.det = 1 := by rw [← Matrix.det_mul, F.mul_MB, Matrix.det_one]
    exact left_ne_zero_of_mul_eq_one h1
  have hlift := lift_eq_of_eulerDeriv hF2_ne hQ_hom hEQ
  have hmap_comp : (binRestrict.comp (symSubst F.M)).comp (binLift F.form) =
      binSubst (frameBinMat F) := by
    apply MvPolynomial.algHom_ext; intro i
    fin_cases i
    · rw [Fin.zero_eta, AlgHom.comp_apply, AlgHom.comp_apply, binLift, MvPolynomial.aeval_X,
        Matrix.cons_val_zero, symSubst_M_alphaPoly F 1, binSubst_X_zero]
      simp only [map_mul, map_add, map_sub, map_neg, binRestrict_C, alphaPoly_zero, alphaPoly_one,
        alphaPoly_two, binRestrict_X_zero, binRestrict_X_one, binRestrict_X_two,
        frameBinMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      ring
    · rw [Fin.mk_one, AlgHom.comp_apply, AlgHom.comp_apply, binLift, MvPolynomial.aeval_X,
        Matrix.cons_val_one, Matrix.cons_val_zero, map_neg, map_neg, symSubst_M_alphaPoly F 0,
        binSubst_X_one]
      simp only [map_mul, map_add, map_sub, map_neg, binRestrict_C, alphaPoly_zero, alphaPoly_one,
        alphaPoly_two, binRestrict_X_zero, binRestrict_X_one, binRestrict_X_two,
        frameBinMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      ring
  have hbin_eq : MvPolynomial.C (F.form 2 ^ (n + 2)) * binRestrict P =
      binSubst (frameBinMat F) (binRestrict Q) := by
    have h1 := congrArg (fun R ↦ binRestrict (symSubst F.M R)) hlift
    have hC : symSubst F.M (MvPolynomial.C (F.form 2 ^ (n + 2))) =
        MvPolynomial.C (F.form 2 ^ (n + 2)) := by
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq]
    rw [map_mul, hC, symSubst_M_B, map_mul, binRestrict_C] at h1
    rw [h1]
    exact congrArg (fun f : BinPoly Poly3 →ₐ[Poly3] BinPoly Poly3 ↦ f (binRestrict Q))
      hmap_comp
  have hG_ne : (frameBinMat F).det ≠ 0 := by
    rw [det_frameBinMat]
    exact mul_ne_zero (mul_ne_zero (MvPolynomial.C_ne_zero.mpr hMdet_ne)
      (MvPolynomial.X_ne_zero 2)) hF2_ne
  have hdet := congrArg (fun B ↦ (sylvMat n B).det) hbin_eq
  rw [det_sylvMat_C_mul, det_sylvMat_binSubst n (frameBinMat F) hG_ne
    (binRestrict_isHomogeneous hQ_hom), det_frameBinMat] at hdet
  have hexp : (n + 2) * (2 * n + 2) = (n + 2) * (n + 1) + (n + 2) * (n + 1) := by ring
  have hpow : (F.form 2 ^ (n + 2)) ^ (2 * n + 2) =
      F.form 2 ^ ((n + 2) * (n + 1)) * F.form 2 ^ ((n + 2) * (n + 1)) := by
    rw [← pow_mul, hexp, pow_add]
  have hmul : F.form 2 ^ ((n + 2) * (n + 1)) *
        (F.form 2 ^ ((n + 2) * (n + 1)) * (sylvMat n (binRestrict P)).det) =
      F.form 2 ^ ((n + 2) * (n + 1)) *
        (MvPolynomial.C (F.M.det ^ ((n + 2) * (n + 1))) *
          MvPolynomial.X 2 ^ ((n + 2) * (n + 1)) * (sylvMat n (binRestrict Q)).det) := by
    calc F.form 2 ^ ((n + 2) * (n + 1)) *
          (F.form 2 ^ ((n + 2) * (n + 1)) * (sylvMat n (binRestrict P)).det)
        = (F.form 2 ^ (n + 2)) ^ (2 * n + 2) * (sylvMat n (binRestrict P)).det := by
            rw [hpow, mul_assoc]
      _ = (MvPolynomial.C F.M.det * MvPolynomial.X 2 * F.form 2) ^ ((n + 2) * (n + 1)) *
            (sylvMat n (binRestrict Q)).det := hdet
      _ = F.form 2 ^ ((n + 2) * (n + 1)) *
          (MvPolynomial.C (F.M.det ^ ((n + 2) * (n + 1))) *
            MvPolynomial.X 2 ^ ((n + 2) * (n + 1)) * (sylvMat n (binRestrict Q)).det) := by
          rw [mul_pow, mul_pow, map_pow]; ring
  exact mul_left_cancel₀ (pow_ne_zero _ hF2_ne) hmul

/-- Parabolic frame-weight lower bound on the vanishing order of `(sylvMat n Q).det` along
`F.form 0`. -/
theorem frameWeight_le_frameVal_det_sylvMat {a : Fin 3 → ℂ} (F : LinearFrame a) (d n : ℕ)
    {P : SymPoly} (hdet : (sylvMat n (binRestrict (symSubst F.B P))).det ≠ 0) :
    ((n + 1 : ℕ) : ℤ) * (2 * frameWeight F d (n + 2) P + 3 * ((n + 2 : ℕ) : ℤ)) ≤
      (d : ℤ) * (frameVal F (sylvMat n (binRestrict (symSubst F.B P))).det : ℤ) := by
  classical
  let Q := binRestrict (symSubst F.B P)
  let M := sylvMat n Q
  let term : Equiv.Perm (Fin (n + 1) ⊕ Fin (n + 1)) → Poly3 :=
    fun σ ↦ ∏ x : Fin (n + 1) ⊕ Fin (n + 1), M (σ x) x
  let S : Finset (Equiv.Perm (Fin (n + 1) ⊕ Fin (n + 1))) :=
    Finset.univ.filter fun σ ↦ term σ ≠ 0
  have hS_ne : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hdet
    change M.det = 0
    rw [Matrix.det_apply]
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    have hnot : σ ∉ S := hempty ▸ Finset.notMem_empty σ
    have ht0 : term σ = 0 := by
      by_contra hne
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hne⟩)
    change Equiv.Perm.sign σ • term σ = 0
    rw [ht0, smul_zero]
  obtain ⟨σ₀, hσ₀_mem, hσ₀_le⟩ :=
    Finset.exists_min_image S (fun σ ↦ frameVal F (term σ)) hS_ne
  let t : ℕ := frameVal F (term σ₀)
  have ht_le : t ≤ frameVal F M.det := by
    rw [← form0_pow_dvd_iff_le_frameVal F hdet]
    rw [Matrix.det_apply]
    refine Finset.dvd_sum fun σ _ ↦ ?_
    by_cases hσ : term σ = 0
    · change F.form 0 ^ t ∣ Equiv.Perm.sign σ • term σ
      rw [hσ, smul_zero]; exact dvd_zero _
    · have hmem : σ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hσ⟩
      have hle' : t ≤ frameVal F (term σ) := hσ₀_le σ hmem
      have hdvd : F.form 0 ^ t ∣ term σ :=
        (form0_pow_dvd_iff_le_frameVal F hσ t).mpr hle'
      change F.form 0 ^ t ∣ Equiv.Perm.sign σ • term σ
      rw [Units.smul_def, zsmul_eq_mul]; exact dvd_mul_of_dvd_right hdvd _
  have hterm_ne : term σ₀ ≠ 0 := (Finset.mem_filter.mp hσ₀_mem).2
  have hent_ne : ∀ x : Fin (n + 1) ⊕ Fin (n + 1), M (σ₀ x) x ≠ 0 := fun x ↦
    Finset.prod_ne_zero_iff.mp hterm_ne x (Finset.mem_univ x)
  have hval_prod : ∀ s : Finset (Fin (n + 1) ⊕ Fin (n + 1)),
      frameVal F (∏ x ∈ s, M (σ₀ x) x) = ∑ x ∈ s, frameVal F (M (σ₀ x) x) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty]
      rw [← map_one (MvPolynomial.C : ℂ →+* Poly3)]
      exact frameVal_C_ne_zero F one_ne_zero
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha,
        frameVal_mul F (hent_ne a) (Finset.prod_ne_zero_iff.mpr fun x _ ↦ hent_ne x), ih]
  have ht_eq : t = ∑ x : Fin (n + 1) ⊕ Fin (n + 1), frameVal F (M (σ₀ x) x) :=
    hval_prod Finset.univ
  have hcol_sum :
      ∑ x : Fin (n + 1) ⊕ Fin (n + 1), (sumEquiv n x).val = (2 * n + 1) * (n + 1) := by
    rw [Equiv.sum_comp (sumEquiv n) (fun c : Fin (2 * n + 2) ↦ c.val), sum_fin_val_eq (2 * n + 1)]
    have : (2 * n + 1) * (2 * n + 1 + 1) = 2 * ((2 * n + 1) * (n + 1)) := by ring
    omega
  have hrow_idx : ∀ x : Fin (n + 1) ⊕ Fin (n + 1),
      ∃ u : ℕ, u = (match σ₀ x with
        | Sum.inl r => (sumEquiv n x).val - r.val + 1
        | Sum.inr r => (sumEquiv n x).val - r.val) ∧
        (match σ₀ x with
          | Sum.inl r => r.val ≤ (sumEquiv n x).val
          | Sum.inr r => r.val ≤ (sumEquiv n x).val) ∧
        frameWeight F d (n + 2) P + 3 * ((n + 2 : ℕ) : ℤ) - 3 * (u : ℤ) ≤
          (d : ℤ) * (frameVal F (M (σ₀ x) x) : ℤ) := by
    intro x
    have hne_x := hent_ne x
    cases hσ : σ₀ x with
    | inl r =>
      have hne' : sylvRect n Q (Sum.inl r) (sumEquiv n x) ≠ 0 := by
        simpa [M, sylvMat, hσ] using hne_x
      rw [sylvRect_entry_inl] at hne'
      have hcond : r.val ≤ (sumEquiv n x).val ∧ (sumEquiv n x).val ≤ r.val + (n + 1) := by
        by_contra hnot; simp only [hnot, ↓reduceDIte] at hne'; exact hne' rfl
      rw [dite_eq_left_of_eq_true (eq_true hcond)] at hne'
      let u := (sumEquiv n x).val - r.val + 1
      let e3 : Fin 3 →₀ ℕ := Finsupp.single 0 u + Finsupp.single 1 (n + 2 - u)
      have hcoef_eq : Q.coeff (binMonom (n + 2) ⟨u, by omega⟩) = (symSubst F.B P).coeff e3 := by
        dsimp only [Q]; rw [binRestrict_coeff]; simp [e3]
      have hcoef_ne : (symSubst F.B P).coeff e3 ≠ 0 := by
        rw [← hcoef_eq]; exact right_ne_zero_of_mul hne'
      have hval_eq : frameVal F (M (σ₀ x) x) = frameVal F ((symSubst F.B P).coeff e3) := by
        have hM_eq : M (σ₀ x) x = MvPolynomial.C (u : ℂ) * (symSubst F.B P).coeff e3 := by
          change sylvRect n Q (σ₀ x) (sumEquiv n x) = _
          rw [hσ, sylvRect_entry_inl, dite_eq_left_of_eq_true (eq_true hcond), hcoef_eq,
            map_natCast]
        rw [hM_eq, frameVal_mul F (MvPolynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega)))
          hcoef_ne, frameVal_C_ne_zero F (Nat.cast_ne_zero.mpr (by omega)), zero_add]
      have hfw := frameWeight_le_of_coeff_ne_zero F d (n + 2) hcoef_ne
      have he3_0 : e3 0 = u := by simp [e3]
      rw [he3_0, ← hval_eq, hσ] at hfw
      exact ⟨u, rfl, hcond.1, by linarith⟩
    | inr r =>
      have hne' : sylvRect n Q (Sum.inr r) (sumEquiv n x) ≠ 0 := by
        simpa [M, sylvMat, hσ] using hne_x
      rw [sylvRect_entry_inr] at hne'
      have hcond : r.val ≤ (sumEquiv n x).val ∧ (sumEquiv n x).val ≤ r.val + (n + 1) := by
        by_contra hnot; simp only [hnot, ↓reduceDIte] at hne'; exact hne' rfl
      rw [dite_eq_left_of_eq_true (eq_true hcond)] at hne'
      let u := (sumEquiv n x).val - r.val
      let e3 : Fin 3 →₀ ℕ := Finsupp.single 0 u + Finsupp.single 1 (n + 2 - u)
      have hcoef_eq : Q.coeff (binMonom (n + 2) ⟨u, by omega⟩) = (symSubst F.B P).coeff e3 := by
        dsimp only [Q]; rw [binRestrict_coeff]; simp [e3]
      have hcoef_ne : (symSubst F.B P).coeff e3 ≠ 0 := by
        rw [← hcoef_eq]; exact right_ne_zero_of_mul hne'
      have hval_eq : frameVal F (M (σ₀ x) x) = frameVal F ((symSubst F.B P).coeff e3) := by
        have hM_eq : M (σ₀ x) x = MvPolynomial.C ((n + 2 - u : ℕ) : ℂ) *
            (symSubst F.B P).coeff e3 := by
          change sylvRect n Q (σ₀ x) (sumEquiv n x) = _
          rw [hσ, sylvRect_entry_inr, dite_eq_left_of_eq_true (eq_true hcond), hcoef_eq,
            map_natCast]
        rw [hM_eq, frameVal_mul F (MvPolynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega)))
          hcoef_ne, frameVal_C_ne_zero F (Nat.cast_ne_zero.mpr (by omega)), zero_add]
      have hfw := frameWeight_le_of_coeff_ne_zero F d (n + 2) hcoef_ne
      have he3_0 : e3 0 = u := by simp [e3]
      rw [he3_0, ← hval_eq, hσ] at hfw
      exact ⟨u, rfl, hcond.1, by linarith⟩
  let uFn : Fin (n + 1) ⊕ Fin (n + 1) → ℕ := fun x ↦
    match σ₀ x with
    | Sum.inl r => (sumEquiv n x).val - r.val + 1
    | Sum.inr r => (sumEquiv n x).val - r.val
  have hu_bound : ∀ x,
      frameWeight F d (n + 2) P + 3 * ((n + 2 : ℕ) : ℤ) - 3 * (uFn x : ℤ) ≤
      (d : ℤ) * (frameVal F (M (σ₀ x) x) : ℤ) := fun x ↦ by
    obtain ⟨u, hu, _, hle⟩ := hrow_idx x
    simpa [uFn, ← hu] using hle
  have hu_z : ∀ x, (uFn x : ℤ) = ((sumEquiv n x).val : ℤ) -
      (match σ₀ x with | Sum.inl r => (r.val : ℤ) | Sum.inr r => (r.val : ℤ)) +
      (match σ₀ x with | Sum.inl _ => (1 : ℤ) | Sum.inr _ => 0) := fun x ↦ by
    obtain ⟨_, _, hle, _⟩ := hrow_idx x
    cases hσ : σ₀ x with
    | inl r =>
      simp only [hσ] at hle
      simp only [uFn, hσ]; omega
    | inr r =>
      simp only [hσ] at hle
      simp only [uFn, hσ]; omega
  have hu_sum : ∑ x : Fin (n + 1) ⊕ Fin (n + 1), (uFn x : ℤ) =
      ((n + 2 : ℕ) : ℤ) * ((n + 1 : ℕ) : ℤ) := by
    rw [Finset.sum_congr rfl fun x _ ↦ hu_z x, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 : ∑ x : Fin (n + 1) ⊕ Fin (n + 1), ((sumEquiv n x).val : ℤ) =
        (((2 * n + 1) * (n + 1) : ℕ) : ℤ) := by
      exact_mod_cast hcol_sum
    have h2 : ∑ x : Fin (n + 1) ⊕ Fin (n + 1),
        (match σ₀ x with | Sum.inl r => (r.val : ℤ) | Sum.inr r => (r.val : ℤ)) =
        ((n * (n + 1) : ℕ) : ℤ) := by
      let f2 : Fin (n + 1) ⊕ Fin (n + 1) → ℤ := fun y ↦
        match y with | Sum.inl r => (r.val : ℤ) | Sum.inr r => (r.val : ℤ)
      change ∑ x, f2 (σ₀ x) = _
      rw [Equiv.sum_comp σ₀ f2, Fintype.sum_sum_type]
      have hs : ∑ r : Fin (n + 1), (r.val : ℤ) = ((n * (n + 1) / 2 : ℕ) : ℤ) := by
        exact_mod_cast sum_fin_val_eq n
      change (∑ r : Fin (n + 1), (r.val : ℤ)) + ∑ r : Fin (n + 1), (r.val : ℤ) = _
      rw [hs]
      have heven : 2 * (n * (n + 1) / 2) = n * (n + 1) := by
        have := Nat.even_mul_succ_self n |>.two_dvd; omega
      have hevenz : (2 : ℤ) * ((n * (n + 1) / 2 : ℕ) : ℤ) = ((n * (n + 1) : ℕ) : ℤ) := by
        exact_mod_cast heven
      linarith
    have h3 : ∑ x : Fin (n + 1) ⊕ Fin (n + 1),
        (match σ₀ x with | Sum.inl _ => (1 : ℤ) | Sum.inr _ => 0) = ((n + 1 : ℕ) : ℤ) := by
      let f3 : Fin (n + 1) ⊕ Fin (n + 1) → ℤ := fun y ↦
        match y with | Sum.inl _ => (1 : ℤ) | Sum.inr _ => 0
      change ∑ x, f3 (σ₀ x) = _
      rw [Equiv.sum_comp σ₀ f3, Fintype.sum_sum_type]
      simp [f3]
    rw [h1, h2, h3]; push_cast; ring
  have hsum_ineq := Finset.sum_le_sum (s := Finset.univ) fun x _ ↦ hu_bound x
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    show Fintype.card (Fin (n + 1) ⊕ Fin (n + 1)) = 2 * (n + 1) by simp; omega,
    nsmul_eq_mul, ← Finset.mul_sum, hu_sum, ← Finset.mul_sum] at hsum_ineq
  have ht_z :
      (t : ℤ) = ∑ x : Fin (n + 1) ⊕ Fin (n + 1), (frameVal F (M (σ₀ x) x) : ℤ) := by
    exact_mod_cast ht_eq
  have ht_le_z : (t : ℤ) ≤ (frameVal F M.det : ℤ) := by exact_mod_cast ht_le
  have hd_nn : (0 : ℤ) ≤ (d : ℤ) := Int.natCast_nonneg d
  have hdt : (d : ℤ) * (t : ℤ) ≤ (d : ℤ) * (frameVal F M.det : ℤ) :=
    mul_le_mul_of_nonneg_left ht_le_z hd_nn
  rw [← ht_z] at hsum_ineq
  push_cast at hsum_ineq ⊢
  linarith

end Projectivization

end
