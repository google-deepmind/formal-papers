/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Group.End

import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.PEquiv
import Mathlib.GroupTheory.Perm.Support
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Yang's Rational $R$-Matrix

This module develops Yang's parametric rational $R$-matrix
$$R_{ab}(u; \eta) = (u + \eta)^{-1} \bigl(u \cdot 1 + \eta\,P_{ab}\bigr)$$
and its normalized specialization $R_{ab}(u) = R_{ab}(u; 1)$ inside an arbitrary associative
$K$-algebra $A$ equipped with a symmetric group representation $\rho : \mathrm{Perm}(\iota) \to
A^\times$.

After establishing the Coxeter, braid, and triple-product identities for the site-swap elements
$P_{ab} = \rho((a\; b))$, we prove symmetry, diagonal and spectral-zero evaluations, unitarity and
its exact algebraic converse, disjoint commutativity, and the additive-parameter,
spectral-difference, and impurity forms of the Yang--Baxter equation, together with concrete
permutation-matrix non-vacuity and sharpness witnesses over $\mathbb{Q}$ in rank $3$.

## Main declarations

* `YangRMatrix.swapElem`: the site-swap element $P_{ab} = \rho((a\; b))$ in $A$, with
  `swapElem_def`, `swapElem_self`, `swapElem_symm`, `swapElem_mul_self`, `swapElem_isUnit`,
  `swapElem_comm_of_disjoint`, `swapElem_braid_left`, `swapElem_braid_right`, `swapElem_conj`,
  `swapElem_triple`, and `swapElem_triple_rev`.
* `YangRMatrix.rMatrixParam`, `YangRMatrix.rMatrix`: Yang's parametric rational $R$-matrix
  $R_{ab}(u; \eta)$ and its $\eta = 1$ specialization $R_{ab}(u)$, with `rMatrixParam_def`,
  `rMatrix_def`, `rMatrix_eq`, `rMatrixParam_symm`, `rMatrix_symm`, `rMatrixParam_self`,
  `rMatrix_self`, `rMatrixParam_zero`, `rMatrix_zero`, `rMatrixParam_eta_zero`,
  `rMatrixParam_scale`, and `rMatrixParam_eq_rMatrix`.
* `YangRMatrix.rMatrixParam_unitarity`, `YangRMatrix.rMatrix_unitarity`,
  `YangRMatrix.rMatrixParam_isUnit`, `YangRMatrix.rMatrix_isUnit`,
  `YangRMatrix.rMatrixParam_mul_eq_one_iff`, `YangRMatrix.rMatrix_mul_eq_one_iff`,
  `YangRMatrix.rMatrixParam_same_mul_eq_one`: unitarity, invertibility, exact algebraic converse,
  and diagonal sharpness.
* `YangRMatrix.rMatrixParam_comm_of_disjoint`, `YangRMatrix.rMatrix_comm_of_disjoint`:
  commutativity on disjoint site pairs.
* `YangRMatrix.rMatrixParam_ybe_add`, `YangRMatrix.rMatrixParam_ybe_diff`,
  `YangRMatrix.rMatrixParam_ybe_impurity`, `YangRMatrix.rMatrix_ybe_add`,
  `YangRMatrix.rMatrix_ybe_diff`, `YangRMatrix.rMatrix_ybe_impurity`: Yang--Baxter equations in
  additive, spectral-difference, and impurity forms.
* `YangRMatrix.exists_nontrivial_ybe_witness`, `YangRMatrix.exists_sharpness_witnesses`:
  concrete $3 \times 3$ rational permutation-matrix witnesses verifying nontriviality, YBE,
  unitarity, and converse sharpness.

## References

* Parameshwar R. Pasnoori, *Beyond Integrability Preserving Renormalization-Group Protocol in
  Non-Hermitian Hamiltonians with Time-Dependent Interaction Strengths*, arXiv:2608.19519 (2026)
  (source licensed under CC BY 4.0).
-/

public section

namespace YangRMatrix

/-! ### 1. Site-Swap Elements from Symmetric Group Representations -/

section SwapPermHelpers

variable {ι : Type*} [DecidableEq ι]

private theorem perm_disjoint_swap {a b c d : ι} (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) : Equiv.Perm.Disjoint (Equiv.swap a b) (Equiv.swap c d) := by
  intro x
  by_cases hxa : x = a
  · right
    rw [hxa, Equiv.swap_apply_of_ne_of_ne hac had]
  · by_cases hxb : x = b
    · right
      rw [hxb, Equiv.swap_apply_of_ne_of_ne hbc hbd]
    · left
      exact Equiv.swap_apply_of_ne_of_ne hxa hxb

private theorem perm_swap_braid_left {a b c : ι} (hac : a ≠ c) (hbc : b ≠ c) :
    Equiv.swap a b * Equiv.swap b c = Equiv.swap a c * Equiv.swap a b := by
  rw [Equiv.mul_swap_eq_swap_mul, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]

private theorem perm_swap_braid_right {a b c : ι} (hac : a ≠ c) (hbc : b ≠ c) :
    Equiv.swap a b * Equiv.swap a c = Equiv.swap b c * Equiv.swap a b := by
  rw [Equiv.mul_swap_eq_swap_mul, Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]

private theorem perm_swap_triple {a b c : ι} (hab : a ≠ b) (hbc : b ≠ c) :
    Equiv.swap a b * Equiv.swap a c * Equiv.swap b c = Equiv.swap a c := by
  by_cases hac : a = c
  · subst hac
    ext x
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
    split_ifs <;> simp_all
  · rw [perm_swap_braid_right hac hbc, Equiv.swap_mul_swap_mul_swap hab hac, Equiv.swap_comm]

private theorem perm_swap_triple_rev {a b c : ι} (hab : a ≠ b) (hbc : b ≠ c) :
    Equiv.swap b c * Equiv.swap a c * Equiv.swap a b = Equiv.swap a c := by
  have h := congrArg (·⁻¹) (perm_swap_triple hab hbc)
  simpa only [mul_inv_rev, Equiv.swap_inv, mul_assoc] using h

end SwapPermHelpers

section SwapElem

variable {A ι : Type*} [Monoid A] [DecidableEq ι]

/-- The site-swap element $P_{ab} = \rho((a\; b)) \in A$ induced by a symmetric group
representation $\rho : \mathrm{Perm}(\iota) \to A^\times$. -/
def swapElem (ρ : Equiv.Perm ι →* Aˣ) (a b : ι) : A :=
  (ρ (Equiv.swap a b) : A)

/-- Definitional formula for `YangRMatrix.swapElem`. -/
theorem swapElem_def (ρ : Equiv.Perm ι →* Aˣ) (a b : ι) :
    swapElem ρ a b = (ρ (Equiv.swap a b) : A) := by
  rfl

/-- Swapping a site with itself yields the identity element. -/
@[simp]
theorem swapElem_self (ρ : Equiv.Perm ι →* Aˣ) (a : ι) : swapElem ρ a a = 1 := by
  rw [swapElem_def, Equiv.swap_self]
  change (ρ 1 : A) = 1
  simp

/-- Site-swap elements are symmetric in their two indices. -/
theorem swapElem_symm (ρ : Equiv.Perm ι →* Aˣ) (a b : ι) :
    swapElem ρ a b = swapElem ρ b a := by
  simp [swapElem_def, Equiv.swap_comm]

/-- Every site-swap element squares to the identity. -/
@[simp]
theorem swapElem_mul_self (ρ : Equiv.Perm ι →* Aˣ) (a b : ι) :
    swapElem ρ a b * swapElem ρ a b = 1 := by
  simp only [swapElem_def, ← Units.val_mul, ← map_mul, Equiv.swap_mul_self, map_one, Units.val_one]

/-- Left-multiplication by the same site-swap element is an involution. -/
@[simp]
theorem swapElem_mul_self_mul (ρ : Equiv.Perm ι →* Aˣ) (a b : ι) (x : A) :
    swapElem ρ a b * (swapElem ρ a b * x) = x := by
  rw [← mul_assoc, swapElem_mul_self, one_mul]

/-- Right-multiplication by the same site-swap element is an involution. -/
@[simp]
theorem mul_swapElem_mul_self (ρ : Equiv.Perm ι →* Aˣ) (a b : ι) (x : A) :
    x * swapElem ρ a b * swapElem ρ a b = x := by
  rw [mul_assoc, swapElem_mul_self, mul_one]

/-- Every site-swap element is a unit in $A$. -/
theorem swapElem_isUnit (ρ : Equiv.Perm ι →* Aˣ) (a b : ι) : IsUnit (swapElem ρ a b) := by
  rw [swapElem_def]
  exact (ρ (Equiv.swap a b)).isUnit

/-- Site-swap elements on disjoint pairs of indices commute. -/
theorem swapElem_comm_of_disjoint (ρ : Equiv.Perm ι →* Aˣ) {a b c d : ι}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    Commute (swapElem ρ a b) (swapElem ρ c d) := by
  have hd : Commute (Equiv.swap a b) (Equiv.swap c d) :=
    (perm_disjoint_swap hac had hbc hbd).commute
  rw [swapElem_def, swapElem_def]
  exact hd.map ((Units.coeHom A).comp ρ)

/-- Left braid relation $P_{ab} P_{bc} = P_{ac} P_{ab}$ when $a \ne c$ and $b \ne c$. -/
theorem swapElem_braid_left (ρ : Equiv.Perm ι →* Aˣ) {a b c : ι} (hac : a ≠ c) (hbc : b ≠ c) :
    swapElem ρ a b * swapElem ρ b c = swapElem ρ a c * swapElem ρ a b := by
  simp only [swapElem_def, ← Units.val_mul, ← map_mul, perm_swap_braid_left hac hbc]

/-- Right braid relation $P_{ab} P_{ac} = P_{bc} P_{ab}$ when $a \ne c$ and $b \ne c$. -/
theorem swapElem_braid_right (ρ : Equiv.Perm ι →* Aˣ) {a b c : ι} (hac : a ≠ c) (hbc : b ≠ c) :
    swapElem ρ a b * swapElem ρ a c = swapElem ρ b c * swapElem ρ a b := by
  simp only [swapElem_def, ← Units.val_mul, ← map_mul, perm_swap_braid_right hac hbc]

/-- Conjugation of $P_{ab}$ by $P_{bc}$ yields $P_{ac}$ when $a \ne b$ and $a \ne c$. -/
theorem swapElem_conj (ρ : Equiv.Perm ι →* Aˣ) {a b c : ι} (hab : a ≠ b) (hac : a ≠ c) :
    swapElem ρ b c * swapElem ρ a b * swapElem ρ b c = swapElem ρ a c := by
  simp only [swapElem_def, ← Units.val_mul, ← map_mul, Equiv.swap_mul_swap_mul_swap hab hac,
    Equiv.swap_comm]

/-- Triple swap identity $P_{ab} P_{ac} P_{bc} = P_{ac}$ when $a \ne b$ and $b \ne c$. -/
theorem swapElem_triple (ρ : Equiv.Perm ι →* Aˣ) {a b c : ι} (hab : a ≠ b) (hbc : b ≠ c) :
    swapElem ρ a b * swapElem ρ a c * swapElem ρ b c = swapElem ρ a c := by
  simp only [swapElem_def, ← Units.val_mul, ← map_mul, perm_swap_triple hab hbc]

/-- Reversed triple swap identity $P_{bc} P_{ac} P_{ab} = P_{ac}$ when $a \ne b$ and $b \ne c$. -/
theorem swapElem_triple_rev (ρ : Equiv.Perm ι →* Aˣ) {a b c : ι} (hab : a ≠ b) (hbc : b ≠ c) :
    swapElem ρ b c * swapElem ρ a c * swapElem ρ a b = swapElem ρ a c := by
  simp only [swapElem_def, ← Units.val_mul, ← map_mul, perm_swap_triple_rev hab hbc]

end SwapElem

/-! ### 2. Yang's Rational $R$-Matrix -/

section RMatrixBasic

variable {K A ι : Type*} [Field K] [Ring A] [Algebra K A] [DecidableEq ι]

/-- Yang's parametric rational $R$-matrix
$R_{ab}(u; \eta) = (u + \eta)^{-1} (u \cdot 1 + \eta\,P_{ab})$ in a $K$-algebra $A$. -/
def rMatrixParam (ρ : Equiv.Perm ι →* Aˣ) (η : K) (a b : ι) (u : K) : A :=
  (u + η)⁻¹ • (u • (1 : A) + η • swapElem ρ a b)

/-- Yang's normalized rational $R$-matrix $R_{ab}(u) = (u + 1)^{-1} (u \cdot 1 + P_{ab})$. -/
def rMatrix (ρ : Equiv.Perm ι →* Aˣ) (a b : ι) (u : K) : A :=
  rMatrixParam ρ 1 a b u

/-- Definitional formula for `YangRMatrix.rMatrixParam`. -/
theorem rMatrixParam_def (ρ : Equiv.Perm ι →* Aˣ) (η : K) (a b : ι) (u : K) :
    rMatrixParam ρ η a b u = (u + η)⁻¹ • (u • (1 : A) + η • swapElem ρ a b) := by
  rfl

/-- Definitional formula for `YangRMatrix.rMatrix`. -/
theorem rMatrix_def (ρ : Equiv.Perm ι →* Aˣ) (a b : ι) (u : K) :
    rMatrix ρ a b u = rMatrixParam ρ 1 a b u := by
  rfl

/-- Expanded formula $R_{ab}(u) = (u + 1)^{-1} (u \cdot 1 + P_{ab})$ for `YangRMatrix.rMatrix`. -/
theorem rMatrix_eq (ρ : Equiv.Perm ι →* Aˣ) (a b : ι) (u : K) :
    rMatrix ρ a b u = (u + 1)⁻¹ • (u • (1 : A) + swapElem ρ a b) := by
  rw [rMatrix_def, rMatrixParam_def, one_smul]

/-- Symmetry in the site indices: $R_{ab}(u; \eta) = R_{ba}(u; \eta)$. -/
theorem rMatrixParam_symm (ρ : Equiv.Perm ι →* Aˣ) (η : K) (a b : ι) (u : K) :
    rMatrixParam ρ η a b u = rMatrixParam ρ η b a u := by
  simp only [rMatrixParam_def, swapElem_symm]

/-- Symmetry in the site indices: $R_{ab}(u) = R_{ba}(u)$. -/
theorem rMatrix_symm (ρ : Equiv.Perm ι →* Aˣ) (a b : ι) (u : K) :
    rMatrix ρ a b u = rMatrix ρ b a u :=
  rMatrixParam_symm ρ 1 a b u

/-- On coinciding sites $a = b$, $R_{aa}(u; \eta) = 1$ whenever $u + \eta \ne 0$. -/
theorem rMatrixParam_self (ρ : Equiv.Perm ι →* Aˣ) {η : K} (a : ι) {u : K} (hu : u + η ≠ 0) :
    rMatrixParam ρ η a a u = 1 := by
  rw [rMatrixParam_def, swapElem_self, ← add_smul, smul_smul, inv_mul_cancel₀ hu, one_smul]

/-- On coinciding sites $a = b$, $R_{aa}(u) = 1$ whenever $u + 1 \ne 0$. -/
theorem rMatrix_self (ρ : Equiv.Perm ι →* Aˣ) (a : ι) {u : K} (hu : u + 1 ≠ 0) :
    rMatrix ρ a a u = 1 := by
  rw [rMatrix_def]
  exact rMatrixParam_self ρ a hu

/-- At spectral parameter $u = 0$, $R_{ab}(0; \eta) = P_{ab}$ whenever $\eta \ne 0$. -/
theorem rMatrixParam_zero (ρ : Equiv.Perm ι →* Aˣ) {η : K} (hη : η ≠ 0) (a b : ι) :
    rMatrixParam ρ η a b 0 = swapElem ρ a b := by
  rw [rMatrixParam_def, zero_add, zero_smul, zero_add, smul_smul, inv_mul_cancel₀ hη, one_smul]

/-- At spectral parameter $u = 0$, $R_{ab}(0) = P_{ab}$. -/
@[simp]
theorem rMatrix_zero (ρ : Equiv.Perm ι →* Aˣ) (a b : ι) :
    rMatrix ρ a b (0 : K) = swapElem ρ a b := by
  rw [rMatrix_def]
  exact rMatrixParam_zero ρ (one_ne_zero : (1 : K) ≠ 0) a b

/-- At vanishing deformation parameter $\eta = 0$, $R_{ab}(u; 0) = 1$ whenever $u \ne 0$. -/
theorem rMatrixParam_eta_zero (ρ : Equiv.Perm ι →* Aˣ) (a b : ι) {u : K} (hu : u ≠ 0) :
    rMatrixParam ρ 0 a b u = 1 := by
  rw [rMatrixParam_def, add_zero, zero_smul, add_zero, smul_smul, inv_mul_cancel₀ hu, one_smul]

/-- Jointly scaling the spectral and deformation parameters by $c \ne 0$ leaves
$R_{ab}(u; \eta)$ invariant: $R_{ab}(c u; c \eta) = R_{ab}(u; \eta)$. -/
theorem rMatrixParam_scale (ρ : Equiv.Perm ι →* Aˣ) {c : K} (hc : c ≠ 0) (η : K) (a b : ι)
    (u : K) : rMatrixParam ρ (c * η) a b (c * u) = rMatrixParam ρ η a b u := by
  rw [rMatrixParam_def, rMatrixParam_def]
  have h1 : (c * u) • (1 : A) + (c * η) • swapElem ρ a b =
      c • (u • (1 : A) + η • swapElem ρ a b) := by
    rw [smul_add, smul_smul, smul_smul]
  have h2 : (c * u + c * η)⁻¹ * c = (u + η)⁻¹ := by
    rw [← mul_add, mul_inv, mul_comm c⁻¹ (u + η)⁻¹, mul_assoc, inv_mul_cancel₀ hc, mul_one]
  rw [h1, smul_smul, h2]

/-- For $\eta \ne 0$, the parametric rational $R$-matrix reduces to the normalized one via
$R_{ab}(u; \eta) = R_{ab}(u / \eta)$. -/
theorem rMatrixParam_eq_rMatrix (ρ : Equiv.Perm ι →* Aˣ) {η : K} (hη : η ≠ 0) (a b : ι)
    (u : K) : rMatrixParam ρ η a b u = rMatrix ρ a b (u / η) := by
  rw [rMatrix_def, div_eq_inv_mul]
  have h := rMatrixParam_scale ρ (inv_ne_zero hη) η a b u
  rw [inv_mul_cancel₀ hη] at h
  exact h.symm

end RMatrixBasic

/-! ### 3. Unitarity, Invertibility, and the Algebraic Converse -/

section Unitarity

variable {K A ι : Type*} [Field K] [Ring A] [Algebra K A] [DecidableEq ι]

private theorem rMatrixParam_num_mul (ρ : Equiv.Perm ι →* Aˣ) (η : K) (a b : ι) (u v : K) :
    (u • (1 : A) + η • swapElem ρ a b) * (v • (1 : A) + η • swapElem ρ a b) =
      ((u + η) * (v + η)) • (1 : A) + (η * (u + v)) • (swapElem ρ a b - 1) := by
  have hL :
      (u • (1 : A) + η • swapElem ρ a b) * (v • (1 : A) + η • swapElem ρ a b) =
        (v * u + η * η) • (1 : A) + (v * η + η * u) • swapElem ρ a b := by
    simp only [add_mul, mul_add, smul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      smul_smul, mul_one, one_mul, swapElem_mul_self]
    calc
      (v * u) • (1 : A) + (v * η) • swapElem ρ a b +
          ((η * u) • swapElem ρ a b + (η * η) • (1 : A))
        = ((v * u) • (1 : A) + (η * η) • (1 : A)) +
            ((v * η) • swapElem ρ a b + (η * u) • swapElem ρ a b) := by abel
      _ = (v * u + η * η) • (1 : A) + (v * η + η * u) • swapElem ρ a b := by
          rw [← add_smul, ← add_smul]
  rw [hL, smul_sub]
  have c1 : v * u + η * η = (u + η) * (v + η) - η * (u + v) := by ring
  have c2 : v * η + η * u = η * (u + v) := by ring
  rw [c1, c2, sub_smul]
  abel

private theorem smul_eq_zero_of_field {c : K} {x : A} (h : c • x = 0) : c = 0 ∨ x = 0 := by
  by_cases hc : c = 0
  · exact Or.inl hc
  · right
    calc
      x = (c⁻¹ * c) • x := by rw [inv_mul_cancel₀ hc, one_smul]
      _ = c⁻¹ • (c • x) := (smul_smul c⁻¹ c x).symm
      _ = 0 := by rw [h, smul_zero]

/-- Unitarity of Yang's parametric rational $R$-matrix:
$R_{ab}(u; \eta) R_{ab}(-u; \eta) = 1$ whenever $u + \eta \ne 0$ and $-u + \eta \ne 0$. -/
theorem rMatrixParam_unitarity (ρ : Equiv.Perm ι →* Aˣ) {η u : K} (a b : ι)
    (hu : u + η ≠ 0) (hnu : -u + η ≠ 0) :
    rMatrixParam ρ η a b u * rMatrixParam ρ η a b (-u) = 1 := by
  rw [rMatrixParam_def, rMatrixParam_def, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
  rw [rMatrixParam_num_mul, add_neg_cancel, mul_zero, zero_smul, add_zero, smul_smul]
  have hc : (u + η)⁻¹ * (-u + η)⁻¹ * ((u + η) * (-u + η)) = 1 := by
    field_simp [hu, hnu]
  rw [hc, one_smul]

/-- Unitarity of Yang's normalized rational $R$-matrix:
$R_{ab}(u) R_{ab}(-u) = 1$ whenever $u + 1 \ne 0$ and $-u + 1 \ne 0$. -/
theorem rMatrix_unitarity (ρ : Equiv.Perm ι →* Aˣ) {u : K} (a b : ι)
    (hu : u + 1 ≠ 0) (hnu : -u + 1 ≠ 0) :
    rMatrix ρ a b u * rMatrix ρ a b (-u) = 1 := by
  rw [rMatrix_def]
  exact rMatrixParam_unitarity ρ a b hu hnu

/-- Every nonsingular parametric $R$-matrix is a unit in $A$. -/
theorem rMatrixParam_isUnit (ρ : Equiv.Perm ι →* Aˣ) {η u : K} (a b : ι)
    (hu : u + η ≠ 0) (hnu : -u + η ≠ 0) : IsUnit (rMatrixParam ρ η a b u) := by
  refine ⟨⟨rMatrixParam ρ η a b u, rMatrixParam ρ η a b (-u),
    rMatrixParam_unitarity ρ a b hu hnu, ?_⟩, rfl⟩
  have hnn : -(-u) + η ≠ 0 := by simpa only [neg_neg] using hu
  simpa only [neg_neg] using rMatrixParam_unitarity ρ a b hnu hnn

/-- Every nonsingular normalized $R$-matrix is a unit in $A$. -/
theorem rMatrix_isUnit (ρ : Equiv.Perm ι →* Aˣ) {u : K} (a b : ι)
    (hu : u + 1 ≠ 0) (hnu : -u + 1 ≠ 0) : IsUnit (rMatrix ρ a b u) := by
  rw [rMatrix_def]
  exact rMatrixParam_isUnit ρ a b hu hnu

/-- Exact converse to unitarity: when $P_{ab} \ne 1$, $\eta \ne 0$, $u + \eta \ne 0$, and
$v + \eta \ne 0$, one has $R_{ab}(u; \eta) R_{ab}(v; \eta) = 1 \iff u + v = 0$. -/
theorem rMatrixParam_mul_eq_one_iff (ρ : Equiv.Perm ι →* Aˣ) {η u v : K} {a b : ι}
    (hP : swapElem ρ a b ≠ 1) (hη : η ≠ 0) (hu : u + η ≠ 0) (hv : v + η ≠ 0) :
    rMatrixParam ρ η a b u * rMatrixParam ρ η a b v = 1 ↔ u + v = 0 := by
  constructor
  · intro hmul
    have hclear : ((u + η) * (v + η)) • (rMatrixParam ρ η a b u * rMatrixParam ρ η a b v) =
        ((u + η) * (v + η)) • (1 : A) := congrArg (((u + η) * (v + η)) • ·) hmul
    rw [rMatrixParam_def, rMatrixParam_def, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      smul_smul, smul_smul] at hclear
    have hc : (u + η) * (v + η) * (u + η)⁻¹ * (v + η)⁻¹ = 1 := by
      field_simp [hu, hv]
    rw [hc, one_smul, rMatrixParam_num_mul] at hclear
    have hzero : (η * (u + v)) • (swapElem ρ a b - 1) = 0 := by
      have hs := congrArg (· - ((u + η) * (v + η)) • (1 : A)) hclear
      simpa only [add_sub_cancel_left, sub_self] using hs
    rcases smul_eq_zero_of_field hzero with hmul0 | hP0
    · exact (mul_eq_zero.mp hmul0).resolve_left hη
    · exact absurd (sub_eq_zero.mp hP0) hP
  · intro huv
    have hv_neg : v = -u := eq_neg_of_add_eq_zero_right huv
    subst hv_neg
    exact rMatrixParam_unitarity ρ a b hu hv

/-- Exact converse to unitarity for the normalized rational $R$-matrix: when $P_{ab} \ne 1$,
$u + 1 \ne 0$, and $v + 1 \ne 0$, one has $R_{ab}(u) R_{ab}(v) = 1 \iff u + v = 0$. -/
theorem rMatrix_mul_eq_one_iff (ρ : Equiv.Perm ι →* Aˣ) {u v : K} {a b : ι}
    (hP : swapElem ρ a b ≠ 1) (hu : u + 1 ≠ 0) (hv : v + 1 ≠ 0) :
    rMatrix ρ a b u * rMatrix ρ a b v = 1 ↔ u + v = 0 := by
  rw [rMatrix_def, rMatrix_def]
  exact rMatrixParam_mul_eq_one_iff ρ hP one_ne_zero hu hv

/-- On coinciding sites $a = b$, the converse to unitarity fails unconditionally:
$R_{aa}(u; \eta) R_{aa}(v; \eta) = 1$ for all $u, v$ with $u + \eta \ne 0$ and $v + \eta \ne 0$. -/
theorem rMatrixParam_same_mul_eq_one (ρ : Equiv.Perm ι →* Aˣ) {η u v : K} (a : ι)
    (hu : u + η ≠ 0) (hv : v + η ≠ 0) :
    rMatrixParam ρ η a a u * rMatrixParam ρ η a a v = 1 := by
  rw [rMatrixParam_self ρ a hu, rMatrixParam_self ρ a hv, one_mul]

end Unitarity

/-! ### 4. Disjoint Commutativity -/

section DisjointComm

variable {K A ι : Type*} [Field K] [Ring A] [Algebra K A] [DecidableEq ι]

/-- Rational $R$-matrices supported on disjoint pairs of sites commute for arbitrary spectral
parameters. -/
theorem rMatrixParam_comm_of_disjoint (ρ : Equiv.Perm ι →* Aˣ) (η u v : K) {a b c d : ι}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    Commute (rMatrixParam ρ η a b u) (rMatrixParam ρ η c d v) := by
  rw [rMatrixParam_def, rMatrixParam_def]
  refine Commute.smul_left (Commute.smul_right ?_ _) _
  refine Commute.add_left (Commute.smul_left (Commute.one_left _) _) ?_
  refine Commute.add_right (Commute.smul_right (Commute.one_right _) _) ?_
  exact Commute.smul_left (Commute.smul_right (swapElem_comm_of_disjoint ρ hac had hbc hbd) _) _

/-- Normalized rational $R$-matrices supported on disjoint pairs of sites commute. -/
theorem rMatrix_comm_of_disjoint (ρ : Equiv.Perm ι →* Aˣ) (u v : K) {a b c d : ι}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    Commute (rMatrix ρ a b u) (rMatrix ρ c d v) := by
  rw [rMatrix_def, rMatrix_def]
  exact rMatrixParam_comm_of_disjoint ρ 1 u v hac had hbc hbd

end DisjointComm

/-! ### 5. The Yang--Baxter Equations -/

section YangBaxter

variable {K A ι : Type*} [Field K] [Ring A] [Algebra K A] [DecidableEq ι]

private theorem rMatrixParam_num_ybe (ρ : Equiv.Perm ι →* Aˣ) (η u v : K) {a b c : ι}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (u • (1 : A) + η • swapElem ρ a b) * ((u + v) • (1 : A) + η • swapElem ρ a c) *
        (v • (1 : A) + η • swapElem ρ b c) =
      (v • (1 : A) + η • swapElem ρ b c) * ((u + v) • (1 : A) + η • swapElem ρ a c) *
        (u • (1 : A) + η • swapElem ρ a b) := by
  let P₁₂ := swapElem ρ a b
  let P₁₃ := swapElem ρ a c
  let P₂₃ := swapElem ρ b c
  let s : K := u + v
  change (u • (1 : A) + η • P₁₂) * (s • (1 : A) + η • P₁₃) * (v • (1 : A) + η • P₂₃) =
    (v • (1 : A) + η • P₂₃) * (s • (1 : A) + η • P₁₃) * (u • (1 : A) + η • P₁₂)
  have h1213 : P₁₂ * P₁₃ = P₂₃ * P₁₂ := swapElem_braid_right ρ hac hbc
  have h1323 : P₁₃ * P₂₃ = P₁₂ * P₁₃ := by
    have h := swapElem_braid_right ρ (a := c) (b := a) (c := b) hbc.symm hab
    simpa only [swapElem_symm ρ c a, swapElem_symm ρ c b] using h
  have h1223 : P₁₂ * P₂₃ = P₂₃ * P₁₃ := by
    have h := swapElem_braid_left ρ (a := b) (b := c) (c := a) hab.symm hac.symm
    simpa only [swapElem_symm ρ b a, swapElem_symm ρ c a] using h.symm
  have h1312 : P₁₃ * P₁₂ = P₁₂ * P₂₃ := (swapElem_braid_left ρ hac hbc).symm
  have htripleL : P₁₂ * (P₁₃ * P₂₃) = P₁₃ := by
    rw [← mul_assoc]
    exact swapElem_triple ρ hab hbc
  have htripleR : P₂₃ * (P₁₃ * P₁₂) = P₁₃ := by
    rw [← mul_assoc]
    exact swapElem_triple_rev ρ hab hbc
  have hL :
      (u • (1 : A) + η • P₁₂) * (s • (1 : A) + η • P₁₃) * (v • (1 : A) + η • P₂₃) =
        (u * s * v) • (1 : A) + (η * s * v) • P₁₂ + (η * u * v) • P₁₃ +
          (η * u * s) • P₂₃ + (η * η * s) • (P₁₂ * P₂₃) +
          (η * η * s) • (P₁₂ * P₁₃) + (η * η * η) • P₁₃ := by
    have hexp :
        (u • (1 : A) + η • P₁₂) * (s • (1 : A) + η • P₁₃) * (v • (1 : A) + η • P₂₃) =
          (v * (s * u)) • (1 : A) + (v * (s * η)) • P₁₂ +
            ((v * (η * u)) • P₁₃ + (v * (η * η)) • (P₁₂ * P₁₃)) +
            ((η * (s * u)) • P₂₃ + (η * (s * η)) • (P₁₂ * P₂₃) +
              ((η * (η * u)) • (P₁₂ * P₁₃) + (η * (η * η)) • P₁₃)) := by
      simp only [add_mul, mul_add, smul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
        smul_smul, mul_one, one_mul, mul_assoc]
      rw [htripleL, h1323]
    rw [hexp]
    have c0 : v * (s * u) = u * s * v := by ring
    have c1 : v * (s * η) = η * s * v := by ring
    have c2 : v * (η * u) = η * u * v := by ring
    have c3 : η * (s * u) = η * u * s := by ring
    have c4 : η * (s * η) = η * η * s := by ring
    have c5 : v * (η * η) + η * (η * u) = η * η * s := by
      dsimp only [s]
      ring
    have c6 : η * (η * η) = η * η * η := by ring
    rw [c0, c1, c2, c3, c4, c6]
    calc
      (u * s * v) • (1 : A) + (η * s * v) • P₁₂ +
          ((η * u * v) • P₁₃ + (v * (η * η)) • (P₁₂ * P₁₃)) +
          ((η * u * s) • P₂₃ + (η * η * s) • (P₁₂ * P₂₃) +
            ((η * (η * u)) • (P₁₂ * P₁₃) + (η * η * η) • P₁₃))
        = (u * s * v) • (1 : A) + (η * s * v) • P₁₂ + (η * u * v) • P₁₃ +
            (η * u * s) • P₂₃ + (η * η * s) • (P₁₂ * P₂₃) +
            ((v * (η * η)) • (P₁₂ * P₁₃) + (η * (η * u)) • (P₁₂ * P₁₃)) +
            (η * η * η) • P₁₃ := by abel
      _ = (u * s * v) • (1 : A) + (η * s * v) • P₁₂ + (η * u * v) • P₁₃ +
            (η * u * s) • P₂₃ + (η * η * s) • (P₁₂ * P₂₃) +
            (η * η * s) • (P₁₂ * P₁₃) + (η * η * η) • P₁₃ := by rw [← add_smul, c5]
  have hR :
      (v • (1 : A) + η • P₂₃) * (s • (1 : A) + η • P₁₃) * (u • (1 : A) + η • P₁₂) =
        (u * s * v) • (1 : A) + (η * s * v) • P₁₂ + (η * u * v) • P₁₃ +
          (η * u * s) • P₂₃ + (η * η * s) • (P₁₂ * P₂₃) +
          (η * η * s) • (P₁₂ * P₁₃) + (η * η * η) • P₁₃ := by
    have hexp :
        (v • (1 : A) + η • P₂₃) * (s • (1 : A) + η • P₁₃) * (u • (1 : A) + η • P₁₂) =
          (u * (s * v)) • (1 : A) + (u * (s * η)) • P₂₃ +
            ((u * (η * v)) • P₁₃ + (u * (η * η)) • (P₁₂ * P₂₃)) +
            ((η * (s * v)) • P₁₂ + (η * (s * η)) • (P₁₂ * P₁₃) +
              ((η * (η * v)) • (P₁₂ * P₂₃) + (η * (η * η)) • P₁₃)) := by
      simp only [add_mul, mul_add, smul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
        smul_smul, mul_one, one_mul, mul_assoc]
      rw [htripleR, h1223.symm, h1312, h1213.symm]
    rw [hexp]
    have c0 : u * (s * v) = u * s * v := by ring
    have c1 : η * (s * v) = η * s * v := by ring
    have c2 : u * (η * v) = η * u * v := by ring
    have c3 : u * (s * η) = η * u * s := by ring
    have c4 : η * (s * η) = η * η * s := by ring
    have c5 : u * (η * η) + η * (η * v) = η * η * s := by
      dsimp only [s]
      ring
    have c6 : η * (η * η) = η * η * η := by ring
    rw [c0, c1, c2, c3, c4, c6]
    calc
      (u * s * v) • (1 : A) + (η * u * s) • P₂₃ +
          ((η * u * v) • P₁₃ + (u * (η * η)) • (P₁₂ * P₂₃)) +
          ((η * s * v) • P₁₂ + (η * η * s) • (P₁₂ * P₁₃) +
            ((η * (η * v)) • (P₁₂ * P₂₃) + (η * η * η) • P₁₃))
        = (u * s * v) • (1 : A) + (η * s * v) • P₁₂ + (η * u * v) • P₁₃ +
            (η * u * s) • P₂₃ +
            ((u * (η * η)) • (P₁₂ * P₂₃) + (η * (η * v)) • (P₁₂ * P₂₃)) +
            (η * η * s) • (P₁₂ * P₁₃) + (η * η * η) • P₁₃ := by abel
      _ = (u * s * v) • (1 : A) + (η * s * v) • P₁₂ + (η * u * v) • P₁₃ +
            (η * u * s) • P₂₃ + (η * η * s) • (P₁₂ * P₂₃) +
            (η * η * s) • (P₁₂ * P₁₃) + (η * η * η) • P₁₃ := by rw [← add_smul, c5]
  exact hL.trans hR.symm

/-- Yang--Baxter equation for `rMatrixParam` in additive spectral-parameter form. -/
theorem rMatrixParam_ybe_add (ρ : Equiv.Perm ι →* Aˣ) {η u v : K} {a b c : ι}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hu : u + η ≠ 0) (hv : v + η ≠ 0) (huv : u + v + η ≠ 0) :
    rMatrixParam ρ η a b u * rMatrixParam ρ η a c (u + v) * rMatrixParam ρ η b c v =
      rMatrixParam ρ η b c v * rMatrixParam ρ η a c (u + v) * rMatrixParam ρ η a b u := by
  have hden : (u + η) * (u + v + η) * (v + η) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hu huv) hv
  have hinvL : (u + η) * (u + v + η) * (v + η) *
      ((u + η)⁻¹ * ((u + v + η)⁻¹ * (v + η)⁻¹)) = 1 := by
    field_simp [hu, huv, hv]
  have hinvR : (u + η) * (u + v + η) * (v + η) *
      ((v + η)⁻¹ * ((u + v + η)⁻¹ * (u + η)⁻¹)) = 1 := by
    field_simp [hu, huv, hv]
  have hscaled : ((u + η) * (u + v + η) * (v + η)) •
      (rMatrixParam ρ η a b u * rMatrixParam ρ η a c (u + v) * rMatrixParam ρ η b c v) =
      ((u + η) * (u + v + η) * (v + η)) •
      (rMatrixParam ρ η b c v * rMatrixParam ρ η a c (u + v) * rMatrixParam ρ η a b u) := by
    simp only [rMatrixParam_def, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
    rw [hinvL, hinvR, one_smul, one_smul]
    exact rMatrixParam_num_ybe ρ η u v hab hac hbc
  have hres := congrArg (((u + η) * (u + v + η) * (v + η))⁻¹ • ·) hscaled
  simpa only [smul_smul, inv_mul_cancel₀ hden, one_smul] using hres

/-- Yang--Baxter equation for `rMatrixParam` in spectral-difference form. -/
theorem rMatrixParam_ybe_diff (ρ : Equiv.Perm ι →* Aˣ) {η u v w : K} {a b c : ι}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (huv : u - v + η ≠ 0) (huw : u - w + η ≠ 0) (hvw : v - w + η ≠ 0) :
    rMatrixParam ρ η a b (u - v) * rMatrixParam ρ η a c (u - w) * rMatrixParam ρ η b c (v - w) =
      rMatrixParam ρ η b c (v - w) * rMatrixParam ρ η a c (u - w) *
        rMatrixParam ρ η a b (u - v) := by
  have heq : (u - v) + (v - w) = u - w := by ring
  rw [← heq]
  exact rMatrixParam_ybe_add ρ hab hac hbc huv hvw (by rwa [heq])

/-- Impurity Yang--Baxter equation for `rMatrixParam`:
$R_{bc}(v; \eta) R_{ac}(u; \eta) R_{ab}(u - v; \eta) =
R_{ab}(u - v; \eta) R_{ac}(u; \eta) R_{bc}(v; \eta)$. -/
theorem rMatrixParam_ybe_impurity (ρ : Equiv.Perm ι →* Aˣ) {η u v : K} {a b c : ι}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hu : u + η ≠ 0) (hv : v + η ≠ 0) (huv : u - v + η ≠ 0) :
    rMatrixParam ρ η b c v * rMatrixParam ρ η a c u * rMatrixParam ρ η a b (u - v) =
      rMatrixParam ρ η a b (u - v) * rMatrixParam ρ η a c u * rMatrixParam ρ η b c v := by
  have heq : v + (u - v) = u := by ring
  have hy := rMatrixParam_ybe_add ρ hbc.symm hac.symm hab.symm hv huv (by rwa [heq])
  rw [heq, rMatrixParam_symm ρ η c b, rMatrixParam_symm ρ η c a, rMatrixParam_symm ρ η b a] at hy
  exact hy

/-- Yang--Baxter equation for `rMatrix` in additive spectral-parameter form. -/
theorem rMatrix_ybe_add (ρ : Equiv.Perm ι →* Aˣ) {u v : K} {a b c : ι}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hu : u + 1 ≠ 0) (hv : v + 1 ≠ 0) (huv : u + v + 1 ≠ 0) :
    rMatrix ρ a b u * rMatrix ρ a c (u + v) * rMatrix ρ b c v =
      rMatrix ρ b c v * rMatrix ρ a c (u + v) * rMatrix ρ a b u := by
  rw [rMatrix_def, rMatrix_def, rMatrix_def]
  exact rMatrixParam_ybe_add ρ hab hac hbc hu hv huv

/-- Yang--Baxter equation for `rMatrix` in spectral-difference form. -/
theorem rMatrix_ybe_diff (ρ : Equiv.Perm ι →* Aˣ) {u v w : K} {a b c : ι}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (huv : u - v + 1 ≠ 0) (huw : u - w + 1 ≠ 0) (hvw : v - w + 1 ≠ 0) :
    rMatrix ρ a b (u - v) * rMatrix ρ a c (u - w) * rMatrix ρ b c (v - w) =
      rMatrix ρ b c (v - w) * rMatrix ρ a c (u - w) * rMatrix ρ a b (u - v) := by
  rw [rMatrix_def, rMatrix_def, rMatrix_def]
  exact rMatrixParam_ybe_diff ρ hab hac hbc huv huw hvw

/-- Impurity Yang--Baxter equation for `rMatrix`. -/
theorem rMatrix_ybe_impurity (ρ : Equiv.Perm ι →* Aˣ) {u v : K} {a b c : ι}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hu : u + 1 ≠ 0) (hv : v + 1 ≠ 0) (huv : u - v + 1 ≠ 0) :
    rMatrix ρ b c v * rMatrix ρ a c u * rMatrix ρ a b (u - v) =
      rMatrix ρ a b (u - v) * rMatrix ρ a c u * rMatrix ρ b c v := by
  rw [rMatrix_def, rMatrix_def, rMatrix_def]
  exact rMatrixParam_ybe_impurity ρ hab hac hbc hu hv huv

end YangBaxter

/-! ### 6. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private def permUnitsHom {n R : Type*} [Fintype n] [DecidableEq n] [Semiring R] :
    Equiv.Perm n →* (Matrix n n R)ˣ where
  toFun σ :=
    { val := ((σ⁻¹).toPEquiv.toMatrix : Matrix n n R)
      inv := (σ.toPEquiv.toMatrix : Matrix n n R)
      val_inv := by
        change (σ.symm.toPEquiv.toMatrix * σ.toPEquiv.toMatrix : Matrix n n R) = 1
        rw [← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans, Equiv.symm_trans_self,
          Equiv.toPEquiv_refl, PEquiv.toMatrix_refl]
      inv_val := by
        change (σ.toPEquiv.toMatrix * σ.symm.toPEquiv.toMatrix : Matrix n n R) = 1
        rw [← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans, Equiv.self_trans_symm,
          Equiv.toPEquiv_refl, PEquiv.toMatrix_refl] }
  map_one' := by
    ext i j
    simp [PEquiv.toMatrix_apply, Matrix.one_apply]
  map_mul' σ τ := by
    ext i j
    simp only [Units.val_mul]
    rw [mul_inv_rev, Equiv.Perm.mul_def, Equiv.toPEquiv_trans, PEquiv.toMatrix_trans]

private theorem swapElem_fin3_ne_one {a b : Fin 3} (hab : a ≠ b) :
    swapElem (permUnitsHom (n := Fin 3) (R := ℚ)) a b ≠ 1 := by
  intro h
  have hent := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℚ ↦ M a b) h
  simp [swapElem_def, permUnitsHom, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, hab] at hent

private theorem swapElem_fin3_noncomm :
    swapElem (permUnitsHom (n := Fin 3) (R := ℚ)) 0 1 *
      swapElem (permUnitsHom (n := Fin 3) (R := ℚ)) 1 2 ≠
    swapElem (permUnitsHom (n := Fin 3) (R := ℚ)) 1 2 *
      swapElem (permUnitsHom (n := Fin 3) (R := ℚ)) 0 1 := by
  intro h
  have hval : (permUnitsHom (n := Fin 3) (R := ℚ) (Equiv.swap 0 1 * Equiv.swap 1 2) :
      Matrix (Fin 3) (Fin 3) ℚ) =
      (permUnitsHom (n := Fin 3) (R := ℚ) (Equiv.swap 1 2 * Equiv.swap 0 1) :
      Matrix (Fin 3) (Fin 3) ℚ) := by
    simpa only [swapElem_def, ← Units.val_mul, ← map_mul] using h
  have hent := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℚ ↦ M 0 2) hval
  simp only [permUnitsHom, MonoidHom.coe_mk, OneHom.coe_mk, mul_inv_rev, Equiv.swap_inv,
    Equiv.Perm.mul_apply, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def,
    Option.some.injEq] at hent
  have h1 : (Equiv.swap 1 2) ((Equiv.swap 0 1) 0) = (2 : Fin 3) := by decide
  have h2 : (Equiv.swap 0 1) ((Equiv.swap 1 2) 0) = (1 : Fin 3) := by decide
  rw [h1, h2] at hent
  norm_num at hent

/-- Non-vacuity witness: there exists an associative $\mathbb{Q}$-algebra $A$ carrying a
nontrivial non-abelian representation $\rho : S_3 \to A^\times$ satisfying the Yang--Baxter
equation, unitarity, and non-unitarity away from $u + v = 0$. -/
theorem exists_nontrivial_ybe_witness :
    ∃ (A : Type) (_ : Ring A) (_ : Algebra ℚ A) (ρ : Equiv.Perm (Fin 3) →* Aˣ),
      swapElem ρ 0 1 ≠ 1 ∧ swapElem ρ 0 2 ≠ 1 ∧ swapElem ρ 1 2 ≠ 1 ∧
      swapElem ρ 0 1 * swapElem ρ 1 2 ≠ swapElem ρ 1 2 * swapElem ρ 0 1 ∧
      rMatrix ρ 0 1 (2 : ℚ) * rMatrix ρ 0 2 (5 : ℚ) * rMatrix ρ 1 2 (3 : ℚ) =
        rMatrix ρ 1 2 (3 : ℚ) * rMatrix ρ 0 2 (5 : ℚ) * rMatrix ρ 0 1 (2 : ℚ) ∧
      rMatrix ρ 0 1 (2 : ℚ) * rMatrix ρ 0 1 (-2 : ℚ) = 1 ∧
      rMatrix ρ 0 1 (2 : ℚ) * rMatrix ρ 0 1 (3 : ℚ) ≠ 1 := by
  refine ⟨Matrix (Fin 3) (Fin 3) ℚ, inferInstance, inferInstance,
    permUnitsHom (n := Fin 3) (R := ℚ), ?_⟩
  refine ⟨swapElem_fin3_ne_one (by decide), swapElem_fin3_ne_one (by decide),
    swapElem_fin3_ne_one (by decide), swapElem_fin3_noncomm, ?_, ?_, ?_⟩
  · have hy := rMatrix_ybe_add (permUnitsHom (n := Fin 3) (R := ℚ)) (a := (0 : Fin 3))
      (b := 1) (c := 2) (u := (2 : ℚ)) (v := 3) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num)
    norm_num at hy
    exact hy
  · exact rMatrix_unitarity (permUnitsHom (n := Fin 3) (R := ℚ)) (0 : Fin 3) 1
      (u := (2 : ℚ)) (by norm_num) (by norm_num)
  · intro h
    rw [rMatrix_mul_eq_one_iff (permUnitsHom (n := Fin 3) (R := ℚ))
      (swapElem_fin3_ne_one (by decide)) (by norm_num) (by norm_num)] at h
    norm_num at h

/-- Sharpness witnesses showing that removing $P_{ab} \ne 1$, $\eta \ne 0$, $u + \eta \ne 0$, or
site disjointness in the main theorems breaks their conclusions on concrete $\mathbb{Q}$-algebra
representations. -/
theorem exists_sharpness_witnesses :
    ∃ (A : Type) (_ : Ring A) (_ : Algebra ℚ A) (ρ : Equiv.Perm (Fin 3) →* Aˣ),
      swapElem ρ 0 1 ≠ 1 ∧
      rMatrix ρ 0 0 (2 : ℚ) * rMatrix ρ 0 0 (3 : ℚ) = 1 ∧
      rMatrixParam ρ (0 : ℚ) 0 1 (2 : ℚ) * rMatrixParam ρ (0 : ℚ) 0 1 (3 : ℚ) = 1 ∧
      rMatrix ρ 0 0 (-1 : ℚ) ≠ 1 ∧
      rMatrix ρ 0 1 (1 : ℚ) * rMatrix ρ 0 1 (-1 : ℚ) ≠ 1 ∧
      ¬ Commute (rMatrix ρ 0 1 (0 : ℚ)) (rMatrix ρ 1 2 (0 : ℚ)) := by
  refine ⟨Matrix (Fin 3) (Fin 3) ℚ, inferInstance, inferInstance,
    permUnitsHom (n := Fin 3) (R := ℚ), ?_⟩
  refine ⟨swapElem_fin3_ne_one (by decide), ?_, ?_, ?_, ?_, ?_⟩
  · exact rMatrixParam_same_mul_eq_one _ 0 (by norm_num) (by norm_num)
  · rw [rMatrixParam_eta_zero _ 0 1 (by norm_num), rMatrixParam_eta_zero _ 0 1 (by norm_num),
      one_mul]
  · intro h
    have h0 : rMatrix (permUnitsHom (n := Fin 3) (R := ℚ)) 0 0 (-1 : ℚ) = 0 := by
      simp [rMatrix_eq]
    rw [h0] at h
    exact zero_ne_one h
  · intro h
    have h0 : rMatrix (permUnitsHom (n := Fin 3) (R := ℚ)) 0 1 (-1 : ℚ) = 0 := by
      simp [rMatrix_eq]
    rw [h0, mul_zero] at h
    exact zero_ne_one h
  · rw [rMatrix_zero, rMatrix_zero]
    exact swapElem_fin3_noncomm

end Witnesses

end YangRMatrix
