/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lie.SpecialEuclidean.LieAlgebra
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Basis.Defs

import PaperLib.Geometry.Euclidean.CayleyTransform
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Abel
import TauCeti.LinearAlgebra.Matrix.Alternating.Basic
import TauCeti.LinearAlgebra.Matrix.Alternating.ModIdeal

/-!
# Standard Basis and Lie Bracket Relations on `se(n)`

This module defines the standard skew-symmetric rotation generators $\Omega_{ij} = E_{ij} - E_{ji}$
and their infinitesimal rigid-motion embeddings $\tilde{\Omega}_{ij} \in \mathfrak{se}(n)$ together
with the pure translation generators $E_{k,n} \in \mathfrak{se}(n)$, establishes the explicit Lie
bracket structure constants on $\mathfrak{se}(n)$, and equips `LieAlgebra.SpecialEuclidean.se n`
with the ordered standard basis $\mathcal{BS} = \{\tilde{\Omega}_{ij} \mid i < j\} \cup
\{E_{k,n}\}$. All results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `Matrix.seRotGen`, `Matrix.seRotGenMat`, `Matrix.seTransGenMat`: rotation generators
  $\Omega_{ij} \in \mathfrak{so}(n)$ and homogeneous generators
  $\tilde{\Omega}_{ij}, E_{k,n} \in \mathfrak{se}(n)$ as matrices.
* `LieAlgebra.SpecialEuclidean.seRotGenLie`, `LieAlgebra.SpecialEuclidean.seTransGenLie`:
  rotation and translation generators bundled in `LieAlgebra.SpecialEuclidean.se n`.
* `LieAlgebra.SpecialEuclidean.SEBasisIdx`, `LieAlgebra.SpecialEuclidean.seCoordEquiv`,
  `LieAlgebra.SpecialEuclidean.seBasis`: index type, canonical coordinate equivalence, and ordered
  standard basis of `LieAlgebra.SpecialEuclidean.se n`.

## Main results

* `Matrix.seRotGen_mem_so`, `LieAlgebra.SpecialEuclidean.seRotGenMat_mem_se`,
  `LieAlgebra.SpecialEuclidean.seTransGenMat_mem_se`: subalgebra membership of generators.
* `LieAlgebra.SpecialEuclidean.bracket_seRotGen`,
  `LieAlgebra.SpecialEuclidean.bracket_seRotGenMat`,
  `LieAlgebra.SpecialEuclidean.bracket_seTransGenMat`,
  `LieAlgebra.SpecialEuclidean.bracket_seRotGenMat_seTransGenMat`,
  `LieAlgebra.SpecialEuclidean.bracket_seRotGenLie`,
  `LieAlgebra.SpecialEuclidean.bracket_seTransGenLie`,
  `LieAlgebra.SpecialEuclidean.bracket_seRotGenLie_seTransGenLie`: complete Lie bracket
  structure-constant identities on $\mathfrak{so}(n)$ and $\mathfrak{se}(n)$.
* `LieAlgebra.SpecialEuclidean.bracket_seRotGenLie_adjacent`,
  `LieAlgebra.SpecialEuclidean.bracket_seRotGenLie_seTransGenLie_right`,
  `LieAlgebra.SpecialEuclidean.bracket_seRotGenLie_seTransGenLie_left`: adjacent generator
  bracket specializations.
* `LieAlgebra.SpecialEuclidean.se_eq_sum_generators`,
  `LieAlgebra.SpecialEuclidean.coe_se_eq_sum_generators`: coordinate evaluation and canonical
  basis expansion of elements of `LieAlgebra.SpecialEuclidean.se n`.

## References

* [J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*][humphreys1972] (1972),
  Graduate Texts in Mathematics 9, §1.2, MR323842.
* [N. Bourbaki, *Lie groups and Lie algebras. Chapters 1--3*][bourbaki1975] (1998), Elements of
  Mathematics (Berlin), xviii+450, Chapter I, §§1--2, ISBN 3-540-64242-0, MR1728312.
* [J. Lee, *Introduction to Smooth Manifolds*][lee2012] (2012), Springer New York, Chapters 8 and
  20, doi:10.1007/978-1-4419-9982-5.
* A. Sanand Amita Dilip, Chirayu D. Athalye, *Structural Controllability of Bilinear Systems on
  $\mathbb{SE(n)}$*, arXiv:2310.00589 (2023) (source licensed under CC BY 4.0).

## Tags

special Euclidean Lie algebra, standard basis, structure constants, rotation generator,
translation generator
-/

public section

open scoped Matrix

namespace Matrix

open PaperLib.Matrix

section Generators

variable {n : ℕ}

/-- The elementary real skew-symmetric rotation generator $\Omega_{ij} = E_{ij} - E_{ji}$ in
$\mathfrak{so}(n)$. -/
@[expose] def seRotGen (i j : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.single i j 1 - Matrix.single j i 1

/-- Definitional unfolding of `Matrix.seRotGen`. -/
theorem seRotGen_def (i j : Fin n) :
    seRotGen i j = Matrix.single i j 1 - Matrix.single j i 1 :=
  rfl

/-- Entrywise formula for `Matrix.seRotGen`. -/
@[simp, grind =]
theorem seRotGen_apply (i j a b : Fin n) :
    seRotGen i j a b = (if i = a ∧ j = b then 1 else 0) - (if j = a ∧ i = b then 1 else 0) :=
  rfl

/-- Diagonal rotation generators vanish: `seRotGen i i = 0`. -/
@[simp, grind =]
theorem seRotGen_self (i : Fin n) : seRotGen i i = 0 :=
  sub_self _

/-- Swapping indices negates a rotation generator: `seRotGen j i = -seRotGen i j`. -/
theorem seRotGen_swap (i j : Fin n) : seRotGen j i = -seRotGen i j :=
  (neg_sub _ _).symm

/-- Every rotation generator `seRotGen i j` is skew-symmetric. -/
@[simp, grind =]
theorem transpose_seRotGen (i j : Fin n) : (seRotGen i j)ᵀ = -seRotGen i j :=
  transpose_single_sub_single i j (1 : ℝ)

/-- Every rotation generator `seRotGen i j` belongs to `LieAlgebra.Orthogonal.so (Fin n) ℝ`. -/
theorem seRotGen_mem_so (i j : Fin n) :
    seRotGen i j ∈ LieAlgebra.Orthogonal.so (Fin n) ℝ := by
  rw [LieAlgebra.Orthogonal.mem_so]
  exact transpose_seRotGen i j

/-- Strict-upper evaluation of `seRotGen p.1.1 p.1.2` at `q`. -/
theorem seRotGen_apply_of_lt (p q : {p : Fin n × Fin n // p.1 < p.2}) :
    seRotGen p.val.1 p.val.2 q.val.1 q.val.2 = if p = q then 1 else 0 :=
  single_sub_single_apply_of_lt p q (1 : ℝ)

/-- The infinitesimal rotation generator $\tilde{\Omega}_{ij} =
\mathrm{affineLieMatrix}(\Omega_{ij}, 0)$ in $\mathfrak{se}(n)$. -/
@[expose] def seRotGenMat (i j : Fin n) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  affineLieMatrix (seRotGen i j) 0

/-- Definitional unfolding of `Matrix.seRotGenMat`. -/
theorem seRotGenMat_def (i j : Fin n) :
    seRotGenMat i j = affineLieMatrix (seRotGen i j) 0 :=
  rfl

/-- Top-left rotation block of `Matrix.seRotGenMat i j` is `Matrix.seRotGen i j`. -/
@[simp, grind =]
theorem seRotBlock_seRotGenMat (i j : Fin n) :
    seRotBlock (seRotGenMat i j) = seRotGen i j := by
  simp only [seRotGenMat_def, seRotBlock_affineLieMatrix]

/-- Translation column of `Matrix.seRotGenMat i j` vanishes. -/
@[simp, grind =]
theorem seTransVec_seRotGenMat (i j : Fin n) :
    seTransVec (seRotGenMat i j) = 0 := by
  simp only [seRotGenMat_def, seTransVec_affineLieMatrix]

/-- Diagonal infinitesimal rotation generators vanish: `seRotGenMat i i = 0`. -/
@[simp, grind =]
theorem seRotGenMat_self (i : Fin n) : seRotGenMat i i = 0 := by
  simp only [seRotGenMat_def, seRotGen_self, affineLieMatrix_zero_zero]

/-- Swapping indices negates an infinitesimal rotation generator. -/
theorem seRotGenMat_swap (i j : Fin n) : seRotGenMat j i = -seRotGenMat i j := by
  rw [seRotGenMat_def, seRotGen_swap, seRotGenMat_def, ← affineLieMatrix_neg, neg_zero]

/-- Homogeneous matrix-unit expression for `Matrix.seRotGenMat`. -/
theorem seRotGenMat_eq_single_sub_single (i j : Fin n) :
    seRotGenMat i j =
      Matrix.single i.castSucc j.castSucc 1 - Matrix.single j.castSucc i.castSucc 1 := by
  ext a b
  cases a using Fin.lastCases <;> cases b using Fin.lastCases <;>
    simp [seRotGenMat_def, Matrix.single_apply, Fin.castSucc_inj, Fin.castSucc_ne_last]

/-- The infinitesimal translation generator $E_{k(n+1)} = \mathrm{affineLieMatrix}(0, e_k)$
in $\mathfrak{se}(n)$. -/
@[expose] def seTransGenMat (k : Fin n) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  affineLieMatrix 0 (Pi.single k 1)

/-- Definitional unfolding of `Matrix.seTransGenMat`. -/
theorem seTransGenMat_def (k : Fin n) :
    seTransGenMat k = affineLieMatrix 0 (Pi.single k 1) :=
  rfl

/-- Top-left rotation block of `Matrix.seTransGenMat k` vanishes. -/
@[simp, grind =]
theorem seRotBlock_seTransGenMat (k : Fin n) :
    seRotBlock (seTransGenMat k) = 0 := by
  simp only [seTransGenMat_def, seRotBlock_affineLieMatrix]

/-- Translation column of `Matrix.seTransGenMat k` is the `k`-th standard unit vector. -/
@[simp, grind =]
theorem seTransVec_seTransGenMat (k : Fin n) :
    seTransVec (seTransGenMat k) = Pi.single k 1 := by
  simp only [seTransGenMat_def, seTransVec_affineLieMatrix]

/-- Homogeneous matrix-unit expression for `Matrix.seTransGenMat`. -/
theorem seTransGenMat_eq_single (k : Fin n) :
    seTransGenMat k = Matrix.single k.castSucc (Fin.last n) 1 := by
  ext a b
  cases a using Fin.lastCases <;> cases b using Fin.lastCases <;>
    simp [seTransGenMat_def, Matrix.single_apply, Pi.single_apply, Fin.castSucc_ne_last,
      (Fin.castSucc_ne_last _).symm, eq_comm]

end Generators

end Matrix

namespace LieAlgebra.SpecialEuclidean

open Matrix PaperLib.Matrix PaperLib.LieAlgebra.SpecialEuclidean

section GeneratorSubalgebra

variable {n : ℕ}

/-- Every infinitesimal rotation generator `Matrix.seRotGenMat i j` belongs to `se n`. -/
theorem seRotGenMat_mem_se (i j : Fin n) : seRotGenMat i j ∈ se n :=
  affineLieMatrix_mem_se (seRotGen_mem_so i j) 0

/-- Every infinitesimal translation generator `Matrix.seTransGenMat k` belongs to `se n`. -/
theorem seTransGenMat_mem_se (k : Fin n) : seTransGenMat k ∈ se n :=
  affineLieMatrix_mem_se (zero_mem _) (Pi.single k 1)

/-- The infinitesimal rotation generator `seRotGenMat i j` bundled as an element of `se n`. -/
@[expose] def seRotGenLie (i j : Fin n) : se n :=
  ⟨seRotGenMat i j, seRotGenMat_mem_se i j⟩

/-- The infinitesimal translation generator `seTransGenMat k` bundled as an element of `se n`. -/
@[expose] def seTransGenLie (k : Fin n) : se n :=
  ⟨seTransGenMat k, seTransGenMat_mem_se k⟩

/-- Coercion of `seRotGenLie i j` to an `(n + 1) × (n + 1)` matrix. -/
@[simp]
theorem coe_seRotGenLie (i j : Fin n) :
    (seRotGenLie i j : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = seRotGenMat i j :=
  rfl

/-- Coercion of `seTransGenLie k` to an `(n + 1) × (n + 1)` matrix. -/
@[simp]
theorem coe_seTransGenLie (k : Fin n) :
    (seTransGenLie k : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = seTransGenMat k :=
  rfl

/-- Diagonal rotation generators vanish inside `se n`. -/
@[simp]
theorem seRotGenLie_self (i : Fin n) : seRotGenLie i i = 0 :=
  Subtype.ext (seRotGenMat_self i)

/-- Swapping indices negates a rotation generator inside `se n`. -/
theorem seRotGenLie_swap (i j : Fin n) : seRotGenLie j i = -seRotGenLie i j :=
  Subtype.ext (seRotGenMat_swap i j)

end GeneratorSubalgebra

section Brackets

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ}

private lemma single_mul_single_sub_ite (a b c d : Fin n) :
    Matrix.single a b (1 : ℝ) * Matrix.single c d 1 -
        Matrix.single d c 1 * Matrix.single b a 1 =
      if b = c then seRotGen a d else 0 := by
  by_cases h : b = c
  · subst h
    simp only [↓reduceIte, single_mul_single_same, mul_one, seRotGen_def]
  · rw [ite_eq_right_iff.mpr fun hc ↦ (h hc).elim, single_mul_single_of_ne (h := h),
      single_mul_single_of_ne (h := Ne.symm h), sub_self]

private lemma affineLieMatrix_add_zero (A B : Matrix (Fin n) (Fin n) ℝ) :
    affineLieMatrix (A + B) (0 : Fin n → ℝ) = affineLieMatrix A 0 + affineLieMatrix B 0 := by
  rw [← affineLieMatrix_add, add_zero]

private lemma affineLieMatrix_ite_zero (P : Prop) [Decidable P] (A : Matrix (Fin n) (Fin n) ℝ) :
    affineLieMatrix (if P then A else 0) (0 : Fin n → ℝ) =
      if P then affineLieMatrix A 0 else 0 := by
  split_ifs <;> simp

/-- Standard Lie bracket identity on `so (Fin n) ℝ` generators:
$[\Omega_{ij}, \Omega_{kl}] =
  \delta_{jk}\Omega_{il} + \delta_{il}\Omega_{jk} + \delta_{jl}\Omega_{ki} +
  \delta_{ik}\Omega_{lj}$. -/
theorem bracket_seRotGen (i j k l : Fin n) :
    ⁅seRotGen i j, seRotGen k l⁆ =
      (if j = k then seRotGen i l else 0) + (if i = l then seRotGen j k else 0) +
        (if j = l then seRotGen k i else 0) + (if i = k then seRotGen l j else 0) := by
  have h1 : Matrix.single i j (1 : ℝ) * Matrix.single k l 1 -
      Matrix.single l k 1 * Matrix.single j i 1 =
      if j = k then seRotGen i l else 0 :=
    single_mul_single_sub_ite i j k l
  have h2 : Matrix.single j i (1 : ℝ) * Matrix.single l k 1 -
      Matrix.single k l 1 * Matrix.single i j 1 =
      if i = l then seRotGen j k else 0 :=
    single_mul_single_sub_ite j i l k
  have h3 : Matrix.single k l (1 : ℝ) * Matrix.single j i 1 -
      Matrix.single i j 1 * Matrix.single l k 1 =
      if j = l then seRotGen k i else 0 := by
    simpa only [eq_comm] using single_mul_single_sub_ite k l j i
  have h4 : Matrix.single l k (1 : ℝ) * Matrix.single i j 1 -
      Matrix.single j i 1 * Matrix.single k l 1 =
      if i = k then seRotGen l j else 0 := by
    simpa only [eq_comm] using single_mul_single_sub_ite l k i j
  rw [← h1, ← h2, ← h3, ← h4, LieRing.of_associative_ring_bracket,
    seRotGen_def i j, seRotGen_def k l, sub_mul, mul_sub, mul_sub, sub_mul, mul_sub, mul_sub]
  abel

/-- Standard Lie bracket identity for infinitesimal rotation generators in matrix coordinates:
$[\tilde{\Omega}_{ij}, \tilde{\Omega}_{kl}] =
  \delta_{jk}\tilde{\Omega}_{il} + \delta_{il}\tilde{\Omega}_{jk} +
  \delta_{jl}\tilde{\Omega}_{ki} + \delta_{ik}\tilde{\Omega}_{lj}$. -/
theorem bracket_seRotGenMat (i j k l : Fin n) :
    ⁅seRotGenMat i j, seRotGenMat k l⁆ =
      (if j = k then seRotGenMat i l else 0) + (if i = l then seRotGenMat j k else 0) +
        (if j = l then seRotGenMat k i else 0) + (if i = k then seRotGenMat l j else 0) := by
  simp only [seRotGenMat_def, bracket_affineLieMatrix, bracket_seRotGen, mulVec_zero, sub_self,
    affineLieMatrix_add_zero, affineLieMatrix_ite_zero]

/-- Infinitesimal translation generators commute pairwise: $[E_{i(n+1)}, E_{j(n+1)}] = 0$. -/
@[simp]
theorem bracket_seTransGenMat (i j : Fin n) :
    ⁅seTransGenMat i, seTransGenMat j⁆ = 0 := by
  simp only [seTransGenMat_def, bracket_affineLieMatrix, lie_self, zero_mulVec, sub_self,
    affineLieMatrix_zero_zero]

/-- Standard mixed Lie bracket identity in matrix coordinates:
$[\tilde{\Omega}_{ij}, E_{k(n+1)}] = \delta_{jk} E_{i(n+1)} - \delta_{ik} E_{j(n+1)}$. -/
theorem bracket_seRotGenMat_seTransGenMat (i j k : Fin n) :
    ⁅seRotGenMat i j, seTransGenMat k⁆ =
      (if j = k then seTransGenMat i else 0) - (if i = k then seTransGenMat j else 0) := by
  rw [seRotGenMat_def, seTransGenMat_def, bracket_affineLieMatrix, lie_zero, mulVec_zero, sub_zero]
  have hmv : seRotGen i j *ᵥ Pi.single k (1 : ℝ) =
      (if j = k then Pi.single i (1 : ℝ) else 0) - (if i = k then Pi.single j (1 : ℝ) else 0) := by
    rw [seRotGen_def, sub_mulVec, Matrix.single_mulVec_eq, Matrix.single_mulVec_eq]
    ext a
    simp only [Pi.sub_apply, Pi.single_apply, one_mul]
    split_ifs <;> simp_all
  rw [hmv]
  by_cases hj : j = k <;> by_cases hi : i = k <;>
    simp [hj, hi, seTransGenMat_def, ← affineLieMatrix_neg]

/-- Lie bracket of two infinitesimal rotation generators inside
`LieAlgebra.SpecialEuclidean.se n`. -/
theorem bracket_seRotGenLie (i j k l : Fin n) :
    ⁅seRotGenLie i j, seRotGenLie k l⁆ =
      (if j = k then seRotGenLie i l else 0) + (if i = l then seRotGenLie j k else 0) +
        (if j = l then seRotGenLie k i else 0) + (if i = k then seRotGenLie l j else 0) := by
  apply Subtype.ext
  change (se n).incl ⁅seRotGenLie i j, seRotGenLie k l⁆ =
    (se n).incl
      ((if j = k then seRotGenLie i l else 0) + (if i = l then seRotGenLie j k else 0) +
        (if j = l then seRotGenLie k i else 0) + (if i = k then seRotGenLie l j else 0))
  simp only [LieHom.map_lie, map_add, apply_ite (se n).incl, map_zero, LieSubalgebra.coe_incl,
    coe_seRotGenLie, bracket_seRotGenMat]

/-- Infinitesimal translation generators commute inside `LieAlgebra.SpecialEuclidean.se n`. -/
@[simp]
theorem bracket_seTransGenLie (i j : Fin n) :
    ⁅seTransGenLie i, seTransGenLie j⁆ = 0 := by
  apply Subtype.ext
  rw [LieSubalgebra.coe_bracket, coe_seTransGenLie, coe_seTransGenLie]
  exact bracket_seTransGenMat i j

/-- Mixed Lie bracket identity $[\tilde{\Omega}_{ij}, E_{k(n+1)}] =
\delta_{jk} E_{i(n+1)} - \delta_{ik} E_{j(n+1)}$ inside `LieAlgebra.SpecialEuclidean.se n`. -/
theorem bracket_seRotGenLie_seTransGenLie (i j k : Fin n) :
    ⁅seRotGenLie i j, seTransGenLie k⁆ =
      (if j = k then seTransGenLie i else 0) - (if i = k then seTransGenLie j else 0) := by
  apply Subtype.ext
  change (se n).incl ⁅seRotGenLie i j, seTransGenLie k⁆ =
    (se n).incl
      ((if j = k then seTransGenLie i else 0) - (if i = k then seTransGenLie j else 0))
  simp only [LieHom.map_lie, map_sub, apply_ite (se n).incl, map_zero, LieSubalgebra.coe_incl,
    coe_seRotGenLie, coe_seTransGenLie, bracket_seRotGenMat_seTransGenMat]

end Brackets

section SubalgebraBrackets

variable {n : ℕ}

/-- Adjacent bracket identity $[\tilde{\Omega}_{ij}, \tilde{\Omega}_{jk}] = \tilde{\Omega}_{ik}$
inside `se n` whenever `i ≠ j` and `j ≠ k`. -/
theorem bracket_seRotGenLie_adjacent {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) :
    ⁅seRotGenLie i j, seRotGenLie j k⁆ = seRotGenLie i k := by
  rw [bracket_seRotGenLie]
  obtain rfl | hik := eq_or_ne i k
  · simp [hij, hij.symm]
  · simp [hik, hij, hjk]

/-- Adjacent mixed bracket identity $[\tilde{\Omega}_{ij}, E_{j(n+1)}] = E_{i(n+1)}$ inside
`se n` when `i ≠ j`. -/
theorem bracket_seRotGenLie_seTransGenLie_right {i j : Fin n} (hij : i ≠ j) :
    ⁅seRotGenLie i j, seTransGenLie j⁆ = seTransGenLie i := by
  simp only [bracket_seRotGenLie_seTransGenLie, ↓reduceIte, hij, sub_zero]

/-- Adjacent mixed bracket identity $[\tilde{\Omega}_{ij}, E_{i(n+1)}] = -E_{j(n+1)}$ inside
`se n` when `i ≠ j`. -/
theorem bracket_seRotGenLie_seTransGenLie_left {i j : Fin n} (hij : i ≠ j) :
    ⁅seRotGenLie i j, seTransGenLie i⁆ = -seTransGenLie j := by
  simp only [bracket_seRotGenLie_seTransGenLie, hij.symm, ↓reduceIte, zero_sub]

end SubalgebraBrackets

section Basis

/-- Index type for the standard ordered basis of `LieAlgebra.SpecialEuclidean.se n`:
strictly upper rotation pairs `(i, j)` with `i < j`, followed by translation indices `k : Fin n`. -/
abbrev SEBasisIdx (n : ℕ) : Type :=
  {p : Fin n × Fin n // p.1 < p.2} ⊕ Fin n

/-- Canonical linear coordinate isomorphism identifying `se n` with functions on `SEBasisIdx n`. -/
noncomputable def seCoordEquiv (n : ℕ) : se n ≃ₗ[ℝ] (SEBasisIdx n → ℝ) :=
  (seLinearEquiv n).trans
    ((((soLinearEquivSkewAdjoint n).trans
        (Matrix.skewStrictUpperLinearEquiv (Fin n))).prodCongr
        (LinearEquiv.refl ℝ (Fin n → ℝ))).trans
      (LinearEquiv.sumArrowLequivProdArrow {p : Fin n × Fin n // p.1 < p.2} (Fin n) ℝ ℝ).symm)

variable {n : ℕ}

/-- Rotation coordinate extracted by `seCoordEquiv n` on `Sum.inl p`. -/
@[simp]
theorem seCoordEquiv_inl (X : se n) (p : {p : Fin n × Fin n // p.1 < p.2}) :
    seCoordEquiv n X (Sum.inl p) = X.val p.val.1.castSucc p.val.2.castSucc := by
  simp only [seCoordEquiv, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
    LinearEquiv.refl_apply, seLinearEquiv_apply,
    LinearEquiv.sumArrowLequivProdArrow_symm_apply_inl,
    Matrix.skewStrictUpperLinearEquiv_apply, soLinearEquivSkewAdjoint_apply, seRotBlock_apply]

/-- Translation coordinate extracted by `seCoordEquiv n` on `Sum.inr k`. -/
@[simp]
theorem seCoordEquiv_inr (X : se n) (k : Fin n) :
    seCoordEquiv n X (Sum.inr k) = X.val k.castSucc (Fin.last n) := by
  simp only [seCoordEquiv, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
    LinearEquiv.refl_apply, seLinearEquiv_apply,
    LinearEquiv.sumArrowLequivProdArrow_symm_apply_inr, seTransVec_apply]

variable (n) in
/-- The standard basis of `LieAlgebra.SpecialEuclidean.se n` consisting of
`seRotGenLie p.1.1 p.1.2` for `p.1.1 < p.1.2` and `seTransGenLie k` for `k : Fin n`. -/
@[expose] noncomputable def seBasis : Module.Basis (SEBasisIdx n) ℝ (se n) :=
  Module.Basis.ofEquivFun (seCoordEquiv n)

/-- Evaluating `seBasis n` at a rotation index `Sum.inl p` gives `seRotGenLie p.1.1 p.1.2`. -/
@[simp]
theorem seBasis_inl (p : {p : Fin n × Fin n // p.1 < p.2}) :
    seBasis n (Sum.inl p) = seRotGenLie p.val.1 p.val.2 := by
  rw [seBasis, Module.Basis.coe_ofEquivFun]
  apply (seCoordEquiv n).injective
  rw [LinearEquiv.apply_symm_apply]
  ext idx
  rcases idx with q | k
  · simp only [seCoordEquiv_inl, coe_seRotGenLie, seRotGenMat_def,
      affineLieMatrix_castSucc_castSucc, seRotGen_apply_of_lt, Pi.single_apply,
      Sum.inl.injEq, eq_comm]
  · simp only [seCoordEquiv_inr, coe_seRotGenLie, seRotGenMat_def, affineLieMatrix_castSucc_last,
      Pi.zero_apply, Pi.single_apply, reduceCtorEq, ↓reduceIte]

/-- Evaluating `seBasis n` at a translation index `Sum.inr k` gives `seTransGenLie k`. -/
@[simp]
theorem seBasis_inr (k : Fin n) :
    seBasis n (Sum.inr k) = seTransGenLie k := by
  rw [seBasis, Module.Basis.coe_ofEquivFun]
  apply (seCoordEquiv n).injective
  rw [LinearEquiv.apply_symm_apply]
  ext idx
  rcases idx with q | j
  · simp only [seCoordEquiv_inl, coe_seTransGenLie, seTransGenMat_def,
      affineLieMatrix_castSucc_castSucc, Matrix.zero_apply, Pi.single_apply, reduceCtorEq,
      ↓reduceIte]
  · simp only [seCoordEquiv_inr, coe_seTransGenLie, seTransGenMat_def,
      affineLieMatrix_castSucc_last, Pi.single_apply, Sum.inr.injEq, eq_comm]

/-- Rotation coordinate of `X ∈ se n` with respect to `seBasis n`. -/
@[simp]
theorem seBasis_repr_inl (X : se n) (p : {p : Fin n × Fin n // p.1 < p.2}) :
    (seBasis n).repr X (Sum.inl p) = X.val p.val.1.castSucc p.val.2.castSucc := by
  simp [seBasis]

/-- Translation coordinate of `X ∈ se n` with respect to `seBasis n`. -/
@[simp]
theorem seBasis_repr_inr (X : se n) (k : Fin n) :
    (seBasis n).repr X (Sum.inr k) = X.val k.castSucc (Fin.last n) := by
  simp [seBasis]

/-- Expansion of any element `X ∈ se n` in the standard generator family
`{seRotGenLie i j | i < j} ∪ {seTransGenLie k}`. -/
theorem se_eq_sum_generators (X : se n) :
    X =
      (∑ p : {p : Fin n × Fin n // p.1 < p.2},
          X.val p.val.1.castSucc p.val.2.castSucc • seRotGenLie p.val.1 p.val.2) +
        ∑ k : Fin n, X.val k.castSucc (Fin.last n) • seTransGenLie k := by
  have hsum := (seBasis n).sum_repr X
  rw [Fintype.sum_sum_type] at hsum
  simpa only [seBasis_repr_inl, seBasis_repr_inr, seBasis_inl, seBasis_inr] using hsum.symm

/-- Matrix-level expansion of any element `X ∈ se n` in the standard generator family
`{seRotGenMat i j | i < j} ∪ {seTransGenMat k}`. -/
theorem coe_se_eq_sum_generators (X : se n) :
    (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) =
      (∑ p : {p : Fin n × Fin n // p.1 < p.2},
          X.val p.val.1.castSucc p.val.2.castSucc • seRotGenMat p.val.1 p.val.2) +
        ∑ k : Fin n, X.val k.castSucc (Fin.last n) • seTransGenMat k := by
  let coeHom : se n →+ Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    ⟨⟨Subtype.val, rfl⟩, fun _ _ ↦ rfl⟩
  have hcoe (Y : se n) : coeHom Y = (Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) := rfl
  have h := congrArg coeHom (se_eq_sum_generators X)
  rw [map_add, map_sum, map_sum] at h
  simpa only [hcoe, SetLike.val_smul, coe_seRotGenLie, coe_seTransGenLie] using h

end Basis

end LieAlgebra.SpecialEuclidean
