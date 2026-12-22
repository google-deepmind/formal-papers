/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.Matrix.TriangularGroup
public import PaperLib.RingTheory.UnimodularRow.AlmostStableRange

import TauCeti.LinearAlgebra.Matrix.Divisibility

/-!
# Zelisko Groups, Stable-Range-1.5 Decompositions, and Bordered Completions

For a square matrix $\Phi \in M_n(R)$ over an associative unital ring $R$, the **Zelisko group**
(`Matrix.zeliskoGroup Φ : Subgroup (GL n R)`) is
\[
  \mathbf{G}_\Phi = \{ H \in \mathrm{GL}_n(R) \mid \exists S \in \mathrm{GL}_n(R),\;
    H \Phi = \Phi S \}.
\]
Over a commutative domain of stable range $1.5$, lifting the Vaserstein–Wheland factorization
along nonzero principal quotients yields Shchedryk's three-factor decomposition
$\mathrm{GL}_n(R) = \mathbf{G}_\Phi\,\mathrm{U}_n^{\mathrm{lw}}(R)\,\mathrm{U}_n^{\mathrm{up}}(R)$
for regular Smith-ordered diagonal matrices $\Phi$, and stable range $1.5$ is likewise
characterized by $n \ge 3$ bordered unitriangular completions of unimodular rows. All results in
this module are proved under standard Lean axioms.

This module develops three connected parts inside `namespace Matrix`:

1. **The Zelisko group and right-associativity**:
   `Matrix.zeliskoGroup Φ`, invariance under right `GL`-multiplication and invertible diagonal
   equivalence, full-group collapse for $\Phi \in \mathrm{GL}_n(R)$, the entrywise divisibility
   characterization on regular diagonal and Smith-chain matrices over integral domains, left
   transforming cosets, and the general right-associativity criterion.
2. **Stable-range-$1.5$ Zelisko decompositions**:
   quotient-lifting proof of $\mathrm{GL}_n(R) =
   \mathbf{G}_\Phi\,\mathrm{U}_n^{\mathrm{lw}}(R)\,\mathrm{U}_n^{\mathrm{up}}(R)$
   for regular Smith-ordered diagonal matrices over a domain of stable range $1.5$, the converse
   from $2 \times 2$ decomposition over Bézout domains, and their sharp TFAE equivalence.
3. **Bordered unitriangular completions of unimodular rows**:
   the $n \ge 3$ bordered matrix completion characterization of `Ring.HasStableRangeOneHalf R`.

## Main declarations

- `Matrix.zeliskoGroup`, `Matrix.mem_zeliskoGroup_iff`, `Matrix.zeliskoGroup_mul_right_gl`,
  `Matrix.zeliskoGroup_mul_diagGL`, `Matrix.zeliskoGroup_coe_gl_eq_top`,
  `Matrix.zeliskoGroup_eq_top_of_isUnit`, `Matrix.mem_zeliskoGroup_diagonal_iff`,
  `Matrix.mem_zeliskoGroup_diagonal_chain_iff`,
  `Matrix.dvd_apply_of_mem_zeliskoGroup_diagonal_chain`,
  `Matrix.leftTransformSet`, `Matrix.mem_leftTransformSet_iff`,
  `Matrix.leftTransformSet_eq_rightCoset_image`,
  `Matrix.exists_gl_mul_eq_iff_exists_mem_zeliskoGroup`,
  `Matrix.rightRel_zeliskoGroup_iff_exists_gl_mul_eq`.
- `Matrix.exists_zeliskoGroup_mul_lowerUnitriangular_mul_upperUnitriangular_of_chain`,
  `Matrix.hasStableRangeOneHalf_of_gl_fin_two_zeliskoGroup_decomp`,
  `Matrix.hasStableRangeOneHalf_tfae_zeliskoGroup_decomp`.
- `Matrix.borderedUnitriangularMatrix`, `Matrix.det_borderedUnitriangularMatrix`,
  `Matrix.exists_gl_borderedUnitriangularMatrix_of_hasStableRangeOneHalf`,
  `Matrix.hasStableRangeOneHalf_iff_exists_gl_borderedUnitriangularMatrix`.

## References

- V. A. Bovdi and V. P. Shchedryk, *Commutative Bezout domains of stable range 1.5*,
  Linear Algebra Appl. (2018), `doi:10.1016/j.laa.2018.06.012`, `arXiv:1806.04747`.
- L. N. Vaserstein and E. Wheland, *Commutators and companion matrices over rings of stable
  rank 1*, Linear Algebra Appl. (1990), `doi:10.1016/0024-3795(90)90270-m`.
- T. Y. Lam, *Lectures on Modules and Rings*, Graduate Texts in Mathematics 189, Springer,
  1999, `doi:10.1007/978-1-4612-0525-8`.
- S. Lang, *Algebra*, 3rd ed., Graduate Texts in Mathematics, Springer, 2002,
  `doi:10.1007/978-1-4613-0041-0`, `ISBN 978-0-387-95385-4`.
* V. A. Bovdi, V. P. Shchedryk, *Generating solutions of a linear equation and structure of
  elements of the Zelisko group*, arXiv:2104.11439 (2021) (source licensed under CC BY 4.0).
-/

public section

universe u

namespace Matrix

open TauCeti

/-! ### The Zelisko group and right-associativity -/

section ZeliskoGroupDef

variable {R : Type u} [Ring R] {n : Type*} [Fintype n] [DecidableEq n]

/-- The **Zelisko group** `Matrix.zeliskoGroup Φ` of a square matrix $\Phi \in M_n(R)$ is the
subgroup of $\mathrm{GL}_n(R)$ consisting of all invertible matrices $H$ for which there exists
$S \in \mathrm{GL}_n(R)$ satisfying $H \Phi = \Phi S$. -/
def zeliskoGroup (Φ : Matrix n n R) : Subgroup (GL n R) where
  carrier := {H : GL n R | ∃ S : GL n R, (H : Matrix n n R) * Φ = Φ * (S : Matrix n n R)}
  one_mem' := ⟨1, by simp⟩
  mul_mem' := by
    rintro H₁ H₂ ⟨S₁, h₁⟩ ⟨S₂, h₂⟩
    refine ⟨S₁ * S₂, ?_⟩
    calc ((H₁ * H₂ : GL n R) : Matrix n n R) * Φ
        = (H₁ : Matrix n n R) * ((H₂ : Matrix n n R) * Φ) := by
          simp only [Units.val_mul, Matrix.mul_assoc]
      _ = (H₁ : Matrix n n R) * (Φ * (S₂ : Matrix n n R)) := by rw [h₂]
      _ = ((H₁ : Matrix n n R) * Φ) * (S₂ : Matrix n n R) := by rw [Matrix.mul_assoc]
      _ = (Φ * (S₁ : Matrix n n R)) * (S₂ : Matrix n n R) := by rw [h₁]
      _ = Φ * ((S₁ * S₂ : GL n R) : Matrix n n R) := by
          simp only [Units.val_mul, Matrix.mul_assoc]
  inv_mem' := by
    rintro H ⟨S, h⟩
    refine ⟨S⁻¹, ?_⟩
    calc ((H⁻¹ : GL n R) : Matrix n n R) * Φ
        = ((H⁻¹ : GL n R) : Matrix n n R) * (Φ * ((S : Matrix n n R) *
            ((S⁻¹ : GL n R) : Matrix n n R))) := by
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
      _ = ((H⁻¹ : GL n R) : Matrix n n R) * (((H : Matrix n n R) * Φ) *
            ((S⁻¹ : GL n R) : Matrix n n R)) := by
          rw [← Matrix.mul_assoc Φ, ← h]
      _ = (((H⁻¹ : GL n R) : Matrix n n R) * (H : Matrix n n R)) *
            (Φ * ((S⁻¹ : GL n R) : Matrix n n R)) := by
          simp only [Matrix.mul_assoc]
      _ = Φ * ((S⁻¹ : GL n R) : Matrix n n R) := by
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]

/-- Membership characterization for `Matrix.zeliskoGroup`. -/
@[simp, grind =]
theorem mem_zeliskoGroup_iff {Φ : Matrix n n R} {H : GL n R} :
    H ∈ zeliskoGroup Φ ↔ ∃ S : GL n R, (H : Matrix n n R) * Φ = Φ * (S : Matrix n n R) :=
  Iff.rfl

/-- Multiplying $\Phi$ on the right by an invertible matrix $Q \in \mathrm{GL}_n(R)$ leaves the
Zelisko group invariant: $\mathbf{G}_{\Phi Q} = \mathbf{G}_\Phi$. -/
@[simp]
theorem zeliskoGroup_mul_right_gl (Φ : Matrix n n R) (Q : GL n R) :
    zeliskoGroup (Φ * (Q : Matrix n n R)) = zeliskoGroup Φ := by
  ext H
  simp only [mem_zeliskoGroup_iff]
  constructor
  · rintro ⟨S, hS⟩
    refine ⟨Q * S * Q⁻¹, ?_⟩
    calc (H : Matrix n n R) * Φ
        = ((H : Matrix n n R) * (Φ * (Q : Matrix n n R))) *
            ((Q⁻¹ : GL n R) : Matrix n n R) := by
          simp only [Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
            Matrix.mul_one]
      _ = (Φ * (Q : Matrix n n R) * (S : Matrix n n R)) * ((Q⁻¹ : GL n R) : Matrix n n R) := by
          rw [hS]
      _ = Φ * ((Q * S * Q⁻¹ : GL n R) : Matrix n n R) := by
          simp only [Units.val_mul, Matrix.mul_assoc]
  · rintro ⟨S, hS⟩
    refine ⟨Q⁻¹ * S * Q, ?_⟩
    calc (H : Matrix n n R) * (Φ * (Q : Matrix n n R))
        = ((H : Matrix n n R) * Φ) * (Q : Matrix n n R) := by rw [Matrix.mul_assoc]
      _ = Φ * ((S : Matrix n n R) * (Q : Matrix n n R)) := by rw [hS, Matrix.mul_assoc]
      _ = Φ * (((Q : Matrix n n R) * ((Q⁻¹ : GL n R) : Matrix n n R)) *
            ((S : Matrix n n R) * (Q : Matrix n n R))) := by
          rw [← Units.val_mul Q Q⁻¹, mul_inv_cancel, Units.val_one, Matrix.one_mul]
      _ = (Φ * (Q : Matrix n n R)) * ((Q⁻¹ * S * Q : GL n R) : Matrix n n R) := by
          simp only [Units.val_mul, Matrix.mul_assoc]

/-- Multiplying a matrix $\Phi$ on the right by an invertible diagonal matrix
`Matrix.GeneralLinearGroup.diagonal u` leaves its Zelisko group invariant, proving independence of
the choice of Smith normal form. -/
theorem zeliskoGroup_mul_diagGL (Φ : Matrix n n R) (u : n → Rˣ) :
    zeliskoGroup (Φ * (Matrix.GeneralLinearGroup.diagonal u : Matrix n n R)) = zeliskoGroup Φ :=
  zeliskoGroup_mul_right_gl Φ (Matrix.GeneralLinearGroup.diagonal u)

/-- Every invertible matrix $U \in \mathrm{GL}_n(R)$ has full Zelisko group
$\mathbf{G}_U = \mathrm{GL}_n(R)$. -/
theorem zeliskoGroup_coe_gl_eq_top (U : GL n R) :
    zeliskoGroup (U : Matrix n n R) = ⊤ := by
  rw [show (U : Matrix n n R) = 1 * (U : Matrix n n R) from (Matrix.one_mul _).symm,
    zeliskoGroup_mul_right_gl]
  ext H
  simp only [mem_zeliskoGroup_iff, Matrix.mul_one, Matrix.one_mul, Subgroup.mem_top, iff_true]
  exact ⟨H, rfl⟩

/-- Every matrix $\Phi \in M_n(R)$ that is a unit in $M_n(R)$ has full Zelisko group
$\mathbf{G}_\Phi = \mathrm{GL}_n(R)$. -/
theorem zeliskoGroup_eq_top_of_isUnit {Φ : Matrix n n R} (hΦ : IsUnit Φ) :
    zeliskoGroup Φ = ⊤ := by
  obtain ⟨U, rfl⟩ := hΦ
  exact zeliskoGroup_coe_gl_eq_top U

/-- The set of left transforming matrices mapping $A \in M_n(R)$ to $\Phi$ under two-sided
$\mathrm{GL}_n(R)$-equivalence. -/
def leftTransformSet (A Φ : Matrix n n R) : Set (GL n R) :=
  {P : GL n R | ∃ Q : GL n R, (P : Matrix n n R) * A * (Q : Matrix n n R) = Φ}

/-- Membership in `Matrix.leftTransformSet`. -/
@[simp, grind =]
theorem mem_leftTransformSet_iff {A Φ : Matrix n n R} {P : GL n R} :
    P ∈ leftTransformSet A Φ ↔
      ∃ Q : GL n R, (P : Matrix n n R) * A * (Q : Matrix n n R) = Φ :=
  Iff.rfl

/-- If $P_A A Q_A = \Phi$ with $P_A, Q_A \in \mathrm{GL}_n(R)$, then the set of all left
transforming matrices taking $A$ to $\Phi$ is the right coset $\mathbf{G}_\Phi P_A$. -/
theorem leftTransformSet_eq_rightCoset_image {A Φ : Matrix n n R} {P_A Q_A : GL n R}
    (hA : (P_A : Matrix n n R) * A * (Q_A : Matrix n n R) = Φ) :
    leftTransformSet A Φ = (fun H : GL n R ↦ H * P_A) '' (zeliskoGroup Φ : Set (GL n R)) := by
  ext P_B
  simp only [mem_leftTransformSet_iff, Set.mem_image, SetLike.mem_coe, mem_zeliskoGroup_iff]
  constructor
  · rintro ⟨Q_B, hB⟩
    refine ⟨P_B * P_A⁻¹, ⟨Q_B⁻¹ * Q_A, ?_⟩, by simp⟩
    calc ((P_B * P_A⁻¹ : GL n R) : Matrix n n R) * Φ
        = ((P_B : Matrix n n R) * ((P_A⁻¹ : GL n R) : Matrix n n R)) *
            ((P_A : Matrix n n R) * A * (Q_A : Matrix n n R)) := by
          rw [hA, Units.val_mul]
      _ = (P_B : Matrix n n R) * (((P_A⁻¹ : GL n R) : Matrix n n R) *
            (P_A : Matrix n n R)) * A * (Q_A : Matrix n n R) := by
          simp only [Matrix.mul_assoc]
      _ = ((P_B : Matrix n n R) * A) * (Q_A : Matrix n n R) := by
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one]
      _ = ((P_B : Matrix n n R) * A * (Q_B : Matrix n n R)) *
            ((Q_B⁻¹ : GL n R) : Matrix n n R) * (Q_A : Matrix n n R) := by
          simp only [Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
            Matrix.mul_one]
      _ = Φ * ((Q_B⁻¹ * Q_A : GL n R) : Matrix n n R) := by
          rw [hB, Units.val_mul, Matrix.mul_assoc]
  · rintro ⟨H, ⟨S, hS⟩, rfl⟩
    refine ⟨Q_A * S⁻¹, ?_⟩
    calc ((H * P_A : GL n R) : Matrix n n R) * A * ((Q_A * S⁻¹ : GL n R) : Matrix n n R)
        = (H : Matrix n n R) * ((P_A : Matrix n n R) * A * (Q_A : Matrix n n R)) *
            ((S⁻¹ : GL n R) : Matrix n n R) := by
          simp only [Units.val_mul, Matrix.mul_assoc]
      _ = ((H : Matrix n n R) * Φ) * ((S⁻¹ : GL n R) : Matrix n n R) := by rw [hA]
      _ = Φ * ((S : Matrix n n R) * ((S⁻¹ : GL n R) : Matrix n n R)) := by
          rw [hS, Matrix.mul_assoc]
      _ = Φ := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]

/-- Over any unital ring $R$, if $P_A A Q_A = \Phi = P_B B Q_B$ with
$P_A, Q_A, P_B, Q_B \in \mathrm{GL}_n(R)$, then the following are equivalent:
1. $A = B U$ for some $U \in \mathrm{GL}_n(R)$ (right-associativity of $A$ and $B$);
2. $P_B = H P_A$ for some $H \in \mathbf{G}_\Phi$;
3. $\mathbf{G}_\Phi P_A = \mathbf{G}_\Phi P_B$. -/
theorem exists_gl_mul_eq_iff_exists_mem_zeliskoGroup {A B Φ : Matrix n n R}
    {P_A Q_A P_B Q_B : GL n R}
    (hA : (P_A : Matrix n n R) * A * (Q_A : Matrix n n R) = Φ)
    (hB : (P_B : Matrix n n R) * B * (Q_B : Matrix n n R) = Φ) :
    List.TFAE
      [∃ U : GL n R, A = B * (U : Matrix n n R),
       ∃ H ∈ zeliskoGroup Φ, P_B = H * P_A,
       (fun H : GL n R ↦ H * P_A) '' (zeliskoGroup Φ : Set (GL n R)) =
         (fun H : GL n R ↦ H * P_B) '' (zeliskoGroup Φ : Set (GL n R))] := by
  tfae_have 1 → 2 := by
    rintro ⟨U, rfl⟩
    refine ⟨P_B * P_A⁻¹, mem_zeliskoGroup_iff.mpr ⟨Q_B⁻¹ * U * Q_A, ?_⟩, by simp⟩
    have hPA := congrArg (fun M ↦ ((P_A⁻¹ : GL n R) : Matrix n n R) * M) hA
    have hA_eq : B * (U : Matrix n n R) =
        ((P_A⁻¹ : GL n R) : Matrix n n R) * Φ * ((Q_A⁻¹ : GL n R) : Matrix n n R) := by
      have h1 : B * (U : Matrix n n R) * (Q_A : Matrix n n R) =
          ((P_A⁻¹ : GL n R) : Matrix n n R) * Φ := by
        simpa only [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
          Matrix.one_mul] using hPA
      calc B * (U : Matrix n n R)
          = B * (U : Matrix n n R) * ((Q_A : Matrix n n R) *
              ((Q_A⁻¹ : GL n R) : Matrix n n R)) := by
            rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
        _ = (B * (U : Matrix n n R) * (Q_A : Matrix n n R)) *
              ((Q_A⁻¹ : GL n R) : Matrix n n R) := by simp only [Matrix.mul_assoc]
        _ = ((P_A⁻¹ : GL n R) : Matrix n n R) * Φ * ((Q_A⁻¹ : GL n R) : Matrix n n R) := by
            rw [h1]
    calc ((P_B * P_A⁻¹ : GL n R) : Matrix n n R) * Φ
        = (P_B : Matrix n n R) * (((P_A⁻¹ : GL n R) : Matrix n n R) * Φ *
            ((Q_A⁻¹ : GL n R) : Matrix n n R)) * (Q_A : Matrix n n R) := by
          simp only [Units.val_mul, Matrix.mul_assoc, ← Units.val_mul Q_A⁻¹ Q_A, inv_mul_cancel,
            Units.val_one, Matrix.mul_one]
      _ = (P_B : Matrix n n R) * (B * (U : Matrix n n R)) * (Q_A : Matrix n n R) := by
          rw [← hA_eq]
      _ = ((P_B : Matrix n n R) * B * (Q_B : Matrix n n R)) *
            ((Q_B⁻¹ : GL n R) : Matrix n n R) * (U : Matrix n n R) * (Q_A : Matrix n n R) := by
          simp only [Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
            Matrix.mul_one]
      _ = Φ * ((Q_B⁻¹ : GL n R) : Matrix n n R) *
            ((U : Matrix n n R) * (Q_A : Matrix n n R)) := by
          rw [hB, Matrix.mul_assoc]
      _ = Φ * ((Q_B⁻¹ * U * Q_A : GL n R) : Matrix n n R) := by
          simp only [Units.val_mul, Matrix.mul_assoc]
  tfae_have 2 → 3 := by
    rintro ⟨H, hH, hPB⟩
    ext X
    simp only [Set.mem_image, SetLike.mem_coe]
    constructor
    · rintro ⟨K, hK, rfl⟩
      refine ⟨K * H⁻¹, (zeliskoGroup Φ).mul_mem hK ((zeliskoGroup Φ).inv_mem hH), ?_⟩
      rw [hPB]
      group
    · rintro ⟨K, hK, rfl⟩
      refine ⟨K * H, (zeliskoGroup Φ).mul_mem hK hH, ?_⟩
      rw [hPB]
      group
  tfae_have 3 → 2 := by
    intro himg
    have hmem : P_B ∈ (fun H : GL n R ↦ H * P_B) '' (zeliskoGroup Φ : Set (GL n R)) :=
      ⟨1, one_mem _, one_mul P_B⟩
    rw [← himg] at hmem
    obtain ⟨H, hH, hEq⟩ := hmem
    exact ⟨H, hH, hEq.symm⟩
  tfae_have 2 → 1 := by
    rintro ⟨H, hH, hPB⟩
    obtain ⟨S, hS⟩ := mem_zeliskoGroup_iff.mp hH
    refine ⟨Q_B * S * Q_A⁻¹, ?_⟩
    have h1 : (P_B : Matrix n n R) * (B * ((Q_B * S * Q_A⁻¹ : GL n R) : Matrix n n R)) =
        (P_B : Matrix n n R) * A := by
      calc (P_B : Matrix n n R) * (B * ((Q_B * S * Q_A⁻¹ : GL n R) : Matrix n n R))
          = ((P_B : Matrix n n R) * B * (Q_B : Matrix n n R)) * (S : Matrix n n R) *
              ((Q_A⁻¹ : GL n R) : Matrix n n R) := by
            simp only [Units.val_mul, Matrix.mul_assoc]
        _ = (Φ * (S : Matrix n n R)) * ((Q_A⁻¹ : GL n R) : Matrix n n R) := by rw [hB]
        _ = ((H : Matrix n n R) * Φ) * ((Q_A⁻¹ : GL n R) : Matrix n n R) := by rw [hS]
        _ = ((H : Matrix n n R) * ((P_A : Matrix n n R) * A * (Q_A : Matrix n n R))) *
              ((Q_A⁻¹ : GL n R) : Matrix n n R) := by rw [hA]
        _ = (H : Matrix n n R) * (P_A : Matrix n n R) *
              (A * ((Q_A : Matrix n n R) * ((Q_A⁻¹ : GL n R) : Matrix n n R))) := by
            simp only [Matrix.mul_assoc]
        _ = ((H * P_A : GL n R) : Matrix n n R) * A := by
            rw [← Units.val_mul Q_A Q_A⁻¹, mul_inv_cancel, Units.val_one, Matrix.mul_one,
              Units.val_mul]
        _ = (P_B : Matrix n n R) * A := by rw [hPB]
    have h2 := congrArg (fun M ↦ ((P_B⁻¹ : GL n R) : Matrix n n R) * M) h1
    simpa only [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.one_mul] using h2.symm
  tfae_finish

/-- Right-coset equivalence `QuotientGroup.rightRel (zeliskoGroup Φ) P_A P_B` characterizes
right-associativity of $A$ and $B$ via $P_A A Q_A = \Phi = P_B B Q_B$. -/
theorem rightRel_zeliskoGroup_iff_exists_gl_mul_eq {A B Φ : Matrix n n R}
    {P_A Q_A P_B Q_B : GL n R}
    (hA : (P_A : Matrix n n R) * A * (Q_A : Matrix n n R) = Φ)
    (hB : (P_B : Matrix n n R) * B * (Q_B : Matrix n n R) = Φ) :
    QuotientGroup.rightRel (zeliskoGroup Φ) P_A P_B ↔
      ∃ U : GL n R, A = B * (U : Matrix n n R) := by
  have h12 := (exists_gl_mul_eq_iff_exists_mem_zeliskoGroup hA hB).out 1 2
  rw [h12, QuotientGroup.rightRel_apply]
  constructor
  · intro hmem
    exact ⟨P_B * P_A⁻¹, hmem, by simp⟩
  · rintro ⟨H, hH, rfl⟩
    simpa using hH

end ZeliskoGroupDef

section ZeliskoGroupDomain

variable {R : Type u} [CommRing R] [IsDomain R] {n : Type*} [Fintype n] [DecidableEq n]

/-- Over an integral domain $R$, an invertible matrix $H \in \mathrm{GL}_n(R)$ belongs to the
Zelisko group of a regular diagonal matrix $\Phi = \mathrm{diag}(\varphi_i)$ ($\varphi_i \ne 0$)
if and only if $\varphi_i \mid H_{i j} \varphi_j$ for all indices $i, j$. -/
theorem mem_zeliskoGroup_diagonal_iff {φ : n → R} (hφ : ∀ i : n, φ i ≠ 0) {H : GL n R} :
    H ∈ zeliskoGroup (Matrix.diagonal φ) ↔
      ∀ i j : n, φ i ∣ (H : Matrix n n R) i j * φ j := by
  constructor
  · rintro ⟨S, hS⟩
    exact Matrix.exists_diagonal_mul_eq_mul_diagonal_iff.mp
      ⟨(S : Matrix n n R), hS.symm⟩
  · intro hdvd
    obtain ⟨S, hS⟩ := Matrix.exists_diagonal_mul_eq_mul_diagonal_iff.mpr hdvd
    have hS_unit : IsUnit S.det :=
      Matrix.isUnit_det_of_diagonal_mul_eq_mul_diagonal hφ H.det.isUnit hS
    exact ⟨Matrix.GeneralLinearGroup.mk'' S hS_unit, hS.symm⟩

/-- Over an integral domain $R$, if $\Phi = \mathrm{diag}(\varphi_0, \dots, \varphi_{n-1})$
satisfies $\varphi_i \ne 0$ and the divisibility chain condition $\varphi_i \mid \varphi_j$ for
$i \le j$, then $H \in \mathbf{G}_\Phi$ if and only if
$\varphi_i \mid H_{i j} \varphi_j$ strictly below the diagonal ($j < i$). -/
theorem mem_zeliskoGroup_diagonal_chain_iff {m : ℕ} {φ : Fin m → R} (hφ : ∀ i, φ i ≠ 0)
    (hdvd : ∀ ⦃i j : Fin m⦄, i ≤ j → φ i ∣ φ j) {H : GL (Fin m) R} :
    H ∈ zeliskoGroup (Matrix.diagonal φ) ↔
      ∀ ⦃i j : Fin m⦄, j < i → φ i ∣ (H : Matrix (Fin m) (Fin m) R) i j * φ j := by
  rw [mem_zeliskoGroup_diagonal_iff hφ]
  refine ⟨fun h i j _ ↦ h i j, fun h i j ↦ ?_⟩
  by_cases hji : j < i
  · exact h hji
  · exact dvd_mul_of_dvd_right (hdvd (le_of_not_gt hji)) _

/-- Explicit divisibility for `Matrix.zeliskoGroup (diagonal φ)` over an integral domain: whenever
$\varphi_i = \varphi_j q$, every $H \in \mathbf{G}_\Phi$ satisfies $q \mid H_{i j}$. -/
theorem dvd_apply_of_mem_zeliskoGroup_diagonal_chain {m : ℕ} {φ : Fin m → R} (hφ : ∀ i, φ i ≠ 0)
    {H : GL (Fin m) R} (hH : H ∈ zeliskoGroup (Matrix.diagonal φ)) {i j : Fin m}
    {q : R} (hq : φ i = φ j * q) :
    q ∣ (H : Matrix (Fin m) (Fin m) R) i j := by
  have hdvd : φ i ∣ (H : Matrix (Fin m) (Fin m) R) i j * φ j :=
    (mem_zeliskoGroup_diagonal_iff hφ).mp hH i j
  have h1 : q * φ j ∣ (H : Matrix (Fin m) (Fin m) R) i j * φ j := by
    simpa only [hq, mul_comm q (φ j)] using hdvd
  exact (mul_dvd_mul_iff_right (hφ j)).mp h1

end ZeliskoGroupDomain

/-! ### Stable-range-1.5 Zelisko decompositions -/

section ZeliskoDecomp

/-- Over any integral domain $R$ with stable range $1.5$ (`Ring.HasStableRangeOneHalf R`), for any
regular Smith-ordered diagonal matrix $\Phi = \mathrm{diag}(\varphi_0, \dots, \varphi_{n-1})$ with
$\varphi_i \ne 0$ and $\varphi_i \mid \varphi_j$ ($i \le j$), the general linear group factors
as $\mathrm{GL}_n(R) = \mathbf{G}_\Phi\,\mathrm{U}_n^{\mathrm{lw}}(R)\,
\mathrm{U}_n^{\mathrm{up}}(R)$. -/
theorem exists_zeliskoGroup_mul_lowerUnitriangular_mul_upperUnitriangular_of_chain
    {R : Type u} [CommRing R] [IsDomain R] [Ring.HasStableRangeOneHalf R] :
    ∀ (n : ℕ) {φ : Fin n → R} (_ : ∀ i, φ i ≠ 0) (_ : ∀ ⦃i j : Fin n⦄, i ≤ j → φ i ∣ φ j)
      (A : GL (Fin n) R),
      ∃ H ∈ zeliskoGroup (Matrix.diagonal φ),
        ∃ L ∈ lowerUnitriangularGroup (Fin n) R,
          ∃ U ∈ TauCeti.upperUnitriangularGroup (Fin n) R,
            A = H * L * U
  | 0, _, _, _, A => ⟨1, one_mem _, 1, one_mem _, 1, one_mem _, Subsingleton.elim _ _⟩
  | k + 1, φ, hφ, hdvd, A => by
    -- Step 1: Pass to the stable-range-1 quotient `R / (φ_k)` and apply Vaserstein–Wheland.
    let c : R := φ (Fin.last k)
    have hc : c ≠ 0 := hφ (Fin.last k)
    have : Ring.HasStableRangeOne (R ⧸ Ideal.span {c}) :=
      Ring.HasStableRangeOneHalf.hasStableRangeOne_quotient_span hc
    let q : R →+* R ⧸ Ideal.span {c} := Ideal.Quotient.mk (Ideal.span {c})
    obtain ⟨T', hT', L', hL', U', hU', hA_eq⟩ :=
      exists_upperTri_mul_lowerUnitri_mul_upperUnitri_of_hasStableRangeOne
        (k + 1) (Matrix.GeneralLinearGroup.map q A)
    -- Step 2: Lift `L'` and `U'` to unitriangular matrices over `R` and set `H = A U⁻¹ L⁻¹`.
    obtain ⟨L, hLq⟩ :=
      LowerUnitriangularGroup.map_surjective (m := Fin (k + 1)) (f := q)
        Ideal.Quotient.mk_surjective ⟨L', hL'⟩
    obtain ⟨U, hUq⟩ :=
      upperUnitriangularGroup_map_surjective (m := Fin (k + 1)) (f := q)
        Ideal.Quotient.mk_surjective ⟨U', hU'⟩
    let H : GL (Fin (k + 1)) R := A * (U : GL (Fin (k + 1)) R)⁻¹ * (L : GL (Fin (k + 1)) R)⁻¹
    have hHq : Matrix.GeneralLinearGroup.map q H = T' := by
      have hLq' : Matrix.GeneralLinearGroup.map q (L : GL (Fin (k + 1)) R) = L' := by
        simpa only [LowerUnitriangularGroup.coe_map] using congrArg Subtype.val hLq
      have hUq' : Matrix.GeneralLinearGroup.map q (U : GL (Fin (k + 1)) R) = U' := by
        simpa only [TauCeti.UpperUnitriangularGroup.coe_map] using congrArg Subtype.val hUq
      calc Matrix.GeneralLinearGroup.map q H
          = Matrix.GeneralLinearGroup.map q A *
              (Matrix.GeneralLinearGroup.map q (U : GL (Fin (k + 1)) R))⁻¹ *
              (Matrix.GeneralLinearGroup.map q (L : GL (Fin (k + 1)) R))⁻¹ := by
            simp only [H, map_mul, map_inv]
        _ = (T' * L' * U') * U'⁻¹ * L'⁻¹ := by rw [hA_eq, hLq', hUq']
        _ = T' := by group
    -- Step 3: Verify `H ∈ zeliskoGroup (diagonal φ)` via subdiagonal divisibility by `c`.
    have hH_mem : H ∈ zeliskoGroup (Matrix.diagonal φ) := by
      rw [mem_zeliskoGroup_diagonal_chain_iff hφ hdvd]
      intro i j hji
      have hzero : q ((H : Matrix (Fin (k + 1)) (Fin (k + 1)) R) i j) = 0 := by
        rw [← Matrix.GeneralLinearGroup.map_apply, hHq]
        exact (TauCeti.UpperTriangularGroup.mem_iff.mp hT') hji
      have hc_dvd : c ∣ (H : Matrix (Fin (k + 1)) (Fin (k + 1)) R) i j :=
        Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hzero)
      have hφi_dvd_c : φ i ∣ c := hdvd (Fin.le_last i)
      exact dvd_mul_of_dvd_left (dvd_trans hφi_dvd_c hc_dvd) (φ j)
    refine ⟨H, hH_mem, (L : GL (Fin (k + 1)) R), L.property, (U : GL (Fin (k + 1)) R),
      U.property, ?_⟩
    simp only [H]
    group

/-- If a commutative Bézout domain $R$ satisfies
$\mathrm{GL}_2(R) = \mathbf{G}_\Phi\,\mathrm{U}_2^{\mathrm{lw}}(R)\,\mathrm{U}_2^{\mathrm{up}}(R)$
for every regular Smith-ordered $2 \times 2$ diagonal matrix $\Phi = \mathrm{diag}(\varphi_0,
\varphi_1)$ ($\varphi_0, \varphi_1 \ne 0$, $\varphi_0 \mid \varphi_1$), then $R$ has stable
range $1.5$. -/
theorem hasStableRangeOneHalf_of_gl_fin_two_zeliskoGroup_decomp {R : Type u} [CommRing R]
    [IsDomain R] [IsBezout R]
    (h : ∀ φ : Fin 2 → R, (∀ i, φ i ≠ 0) → φ 0 ∣ φ 1 →
      ∀ A : GL (Fin 2) R,
        ∃ H ∈ zeliskoGroup (Matrix.diagonal φ),
          ∃ L ∈ lowerUnitriangularGroup (Fin 2) R,
            ∃ U ∈ TauCeti.upperUnitriangularGroup (Fin 2) R,
              A = H * L * U) :
    Ring.HasStableRangeOneHalf R := by
  refine ⟨fun a b c hc habc ↦ ?_⟩
  -- Step 1: Extract a Bézout generator `g` for `(a, b)` and handle the degenerate case `g = 0`.
  rw [Ideal.eq_top_iff_one, Ideal.mem_span_insert] at habc
  obtain ⟨x, t, ht, hx⟩ := habc
  obtain ⟨y, z, hyz⟩ := Ideal.mem_span_pair.mp ht
  have hxyz : x * a + y * b + z * c = 1 := by
    calc x * a + y * b + z * c = x • a + t := by rw [← hyz, smul_eq_mul, add_assoc]
      _ = 1 := hx.symm
  obtain ⟨g, hg⟩ := IsBezout.span_pair_isPrincipal a b
  have hspan : Ideal.span {a, b} = Ideal.span {g} := hg
  by_cases hg0 : g = 0
  · subst hg0
    have ha_mem : a ∈ Ideal.span {(0 : R)} := hspan ▸ Ideal.subset_span (by simp)
    have hb_mem : b ∈ Ideal.span {(0 : R)} := hspan ▸ Ideal.subset_span (by simp)
    have ha0 : a = 0 := by simpa using Ideal.mem_span_singleton.mp ha_mem
    have hb0 : b = 0 := by simpa using Ideal.mem_span_singleton.mp hb_mem
    have hzc : z * c = 1 := by simpa [ha0, hb0] using hxyz
    refine ⟨0, ?_⟩
    rw [mul_zero, add_zero, Ideal.eq_top_iff_one, Ideal.mem_span_pair]
    exact ⟨0, z, by simp [hzc]⟩
  · -- Step 2: Factor out `g ≠ 0` and apply the 2×2 Zelisko decomposition to `diag(1, c)`.
    have ha_mem : a ∈ Ideal.span {g} := by rw [← hspan]; exact Ideal.subset_span (by simp)
    have hb_mem : b ∈ Ideal.span {g} := by rw [← hspan]; exact Ideal.subset_span (by simp)
    obtain ⟨a₁, ha₁⟩ := Ideal.mem_span_singleton.mp ha_mem
    obtain ⟨b₁, hb₁⟩ := Ideal.mem_span_singleton.mp hb_mem
    obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.mp (hspan ▸ Ideal.mem_span_singleton_self g)
    have hcop_ab : u * a₁ + v * b₁ = 1 := by
      apply mul_left_cancel₀ hg0
      calc g * (u * a₁ + v * b₁) = u * (g * a₁) + v * (g * b₁) := by ring
        _ = u * a + v * b := by rw [← ha₁, ← hb₁]
        _ = g * 1 := by rw [huv, mul_one]
    have hcop_gc : IsCoprime g c :=
      ⟨x * a₁ + y * b₁, z, by
        calc (x * a₁ + y * b₁) * g + z * c = x * (g * a₁) + y * (g * b₁) + z * c := by ring
          _ = x * a + y * b + z * c := by rw [← ha₁, ← hb₁]
          _ = 1 := hxyz⟩
    let AM : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![u, -v], ![b₁, a₁]]
    have hAM_det : IsUnit AM.det := by
      have hdet1 : AM.det = 1 := by
        rw [Matrix.det_fin_two]
        simp only [AM, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        linear_combination hcop_ab
      rw [hdet1]
      exact isUnit_one
    let A : GL (Fin 2) R := Matrix.GeneralLinearGroup.mk'' AM hAM_det
    let φ : Fin 2 → R := ![1, c]
    have hφ_ne : ∀ i : Fin 2, φ i ≠ 0 := fun i ↦ by fin_cases i <;> simp [φ, hc]
    have hφ_dvd : φ 0 ∣ φ 1 := by simp [φ]
    obtain ⟨H, hH, L, hL, U, hU, hA_eq⟩ := h φ hφ_ne hφ_dvd A
    -- Step 3: Read off `(H)_{1,1} = a₁ + b₁ r`, `c ∣ (H)_{1,0}`, and deduce `(a + b r, c) = 1`.
    let r : R := ((U⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 0 1
    have hH_eq : H = A * U⁻¹ * L⁻¹ := by
      rw [hA_eq]
      group
    have hUinv : U⁻¹ ∈ TauCeti.upperUnitriangularGroup (Fin 2) R :=
      (TauCeti.upperUnitriangularGroup (Fin 2) R).inv_mem hU
    have hLinv : L⁻¹ ∈ lowerUnitriangularGroup (Fin 2) R :=
      (lowerUnitriangularGroup (Fin 2) R).inv_mem hL
    have hUinv_11 : ((U⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 1 = 1 :=
      (TauCeti.UpperUnitriangularGroup.mem_iff.mp hUinv).apply_diag 1
    have hLinv_01 : ((L⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 0 1 = 0 :=
      (LowerUnitriangularGroup.mem_iff.mp hLinv).isLowerTriangular (by decide)
    have hLinv_11 : ((L⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 1 = 1 :=
      (LowerUnitriangularGroup.mem_iff.mp hLinv).apply_diag 1
    have hA_val : (A : Matrix (Fin 2) (Fin 2) R) = AM := rfl
    have hH11 : (H : Matrix (Fin 2) (Fin 2) R) 1 1 = a₁ + b₁ * r := by
      rw [hH_eq]
      simp only [Units.val_mul, hA_val, Matrix.mul_apply, Fin.sum_univ_two, hLinv_01, mul_zero,
        zero_add, hLinv_11, mul_one, hUinv_11, AM, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    have hc_dvd_H10 : c ∣ (H : Matrix (Fin 2) (Fin 2) R) 1 0 := by
      have hdvd := (mem_zeliskoGroup_diagonal_iff hφ_ne).mp hH 1 0
      simpa [φ] using hdvd
    obtain ⟨k, hk⟩ := hc_dvd_H10
    have hH_det : IsUnit (H : Matrix (Fin 2) (Fin 2) R).det := H.det.isUnit
    rw [Matrix.det_fin_two, hH11, hk] at hH_det
    obtain ⟨d, hd⟩ := hH_det.exists_left_inv
    have hcop_1 : IsCoprime (a₁ + b₁ * r) c :=
      ⟨d * (H : Matrix (Fin 2) (Fin 2) R) 0 0, -d * (H : Matrix (Fin 2) (Fin 2) R) 0 1 * k, by
        linear_combination hd⟩
    have hcop_prod : IsCoprime (a + b * r) c := by
      have hmul : a + b * r = g * (a₁ + b₁ * r) := by rw [ha₁, hb₁]; ring
      rw [hmul]
      exact hcop_gc.mul_left hcop_1
    refine ⟨r, ?_⟩
    rw [Ideal.eq_top_iff_one, Ideal.mem_span_pair]
    exact hcop_prod

/-- Sharp characterization of stable range $1.5$ for commutative Bézout domains in terms of
three-factor Zelisko–unitriangular decompositions:
1. $R$ has stable range $1.5$;
2. $\mathrm{GL}_2(R) = \mathbf{G}_\Phi\,\mathrm{U}_2^{\mathrm{lw}}(R)\,
   \mathrm{U}_2^{\mathrm{up}}(R)$
   for every regular Smith-ordered $2 \times 2$ diagonal matrix $\Phi = \mathrm{diag}(\varphi_0,
   \varphi_1)$ ($\varphi_0, \varphi_1 \ne 0$, $\varphi_0 \mid \varphi_1$);
3. $\mathrm{GL}_n(R) = \mathbf{G}_\Phi\,\mathrm{U}_n^{\mathrm{lw}}(R)\,
   \mathrm{U}_n^{\mathrm{up}}(R)$ for every $n \ge 2$ and every regular Smith-ordered diagonal
   matrix $\Phi = \mathrm{diag}(\varphi_0, \dots, \varphi_{n-1})$ ($\varphi_i \ne 0$,
   $\varphi_i \mid \varphi_j$ for $i \le j$). -/
theorem hasStableRangeOneHalf_tfae_zeliskoGroup_decomp (R : Type u) [CommRing R] [IsDomain R]
    [IsBezout R] :
    List.TFAE
      [Ring.HasStableRangeOneHalf R,
       ∀ φ : Fin 2 → R, (∀ i, φ i ≠ 0) → φ 0 ∣ φ 1 →
         ∀ A : GL (Fin 2) R,
           ∃ H ∈ zeliskoGroup (Matrix.diagonal φ),
             ∃ L ∈ lowerUnitriangularGroup (Fin 2) R,
               ∃ U ∈ TauCeti.upperUnitriangularGroup (Fin 2) R,
                 A = H * L * U,
       ∀ (n : ℕ), 2 ≤ n → ∀ φ : Fin n → R, (∀ i, φ i ≠ 0) →
         (∀ ⦃i j : Fin n⦄, i ≤ j → φ i ∣ φ j) →
           ∀ A : GL (Fin n) R,
             ∃ H ∈ zeliskoGroup (Matrix.diagonal φ),
               ∃ L ∈ lowerUnitriangularGroup (Fin n) R,
                 ∃ U ∈ TauCeti.upperUnitriangularGroup (Fin n) R,
                   A = H * L * U] := by
  tfae_have 1 → 3 := by
    intro hsr n _ φ hφ hdvd A
    exact exists_zeliskoGroup_mul_lowerUnitriangular_mul_upperUnitriangular_of_chain n hφ hdvd A
  tfae_have 3 → 2 := by
    intro h φ hφ h01 A
    refine h 2 (le_refl 2) φ hφ (fun i j hij ↦ ?_) A
    fin_cases i <;> fin_cases j
    · exact dvd_rfl
    · exact h01
    · exact absurd hij (by decide)
    · exact dvd_rfl
  tfae_have 2 → 1 := hasStableRangeOneHalf_of_gl_fin_two_zeliskoGroup_decomp
  tfae_finish

end ZeliskoDecomp

/-! ### Bordered unitriangular completions of unimodular rows -/

section BorderedCompletion

/-- Given $n \ge 3$ and vectors $u, a : \mathrm{Fin}\,n \to R$, construct the $n \times n$ matrix
\[
  \begin{pmatrix}
    u_{n-1} & 0 & \cdots & 0 & 0 & u_0 \\
    0 & 1 & \cdots & 0 & 0 & u_1 \\
    \vdots & & \ddots & & \vdots & \vdots \\
    0 & 0 & \cdots & 1 & 0 & u_{n-3} \\
    0 & 0 & \cdots & 0 & 1 & u_{n-2} \\
    a_0 & a_1 & \cdots & a_{n-3} & a_{n-2} & a_{n-1}
  \end{pmatrix}.
\] -/
def borderedUnitriangularMatrix {n : ℕ} (hn : 3 ≤ n) {R : Type u} [Zero R] [One R]
    (u a : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦
    if i.val = n - 1 then a j
    else if i.val = 0 then
      if j.val = 0 then u ⟨n - 1, by omega⟩
      else if j.val = n - 1 then u ⟨0, by omega⟩
      else 0
    else if j = i then 1
    else if j.val = n - 1 then u i
    else 0

private def borderedUpperShear {n : ℕ} (hn : 3 ≤ n) {R : Type u} [CommRing R]
    (u : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  let last : Fin n := ⟨n - 1, by omega⟩
  1 + ∑ k : Fin n, if 0 < k.val ∧ k.val < n - 1 then Matrix.single k last (u k) else 0

private theorem borderedUpperShear_isUpperUnitriangular {n : ℕ} (hn : 3 ≤ n) {R : Type u}
    [CommRing R] (u : Fin n → R) : (borderedUpperShear hn u).IsUpperUnitriangular := by
  rw [Matrix.isUpperUnitriangular_def]
  refine ⟨fun i j hji ↦ ?_, fun i ↦ ?_⟩
  · have hji' : j < i := hji
    simp only [borderedUpperShear, Matrix.add_apply, Matrix.one_apply_ne hji'.ne', zero_add,
      Matrix.sum_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    split_ifs with hmk
    · refine Matrix.single_apply_of_ne _ _ _ _ _ fun ⟨hik, hjl⟩ ↦ ?_
      have hij : i < j := by
        rw [← hik, ← hjl]
        exact Fin.lt_def.mpr hmk.2
      exact hij.not_gt hji'
    · rfl
  · simp only [borderedUpperShear, Matrix.add_apply, Matrix.one_apply_eq, Matrix.sum_apply]
    rw [Finset.sum_eq_zero, add_zero]
    intro k _
    split_ifs with hmk
    · exact Matrix.single_apply_of_ne _ _ _ _ _ fun ⟨hik, hil⟩ ↦
        (Fin.lt_def.mpr hmk.2).ne (hik.trans hil.symm)
    · rfl

private theorem borderedUpperShear_apply_ne_last {n : ℕ} (hn : 3 ≤ n) {R : Type u} [CommRing R]
    (u : Fin n → R) {k j : Fin n} (hj : j ≠ ⟨n - 1, by omega⟩) :
    borderedUpperShear hn u k j = if k = j then 1 else 0 := by
  simp only [borderedUpperShear, Matrix.add_apply, Matrix.one_apply, Matrix.sum_apply]
  rw [Finset.sum_eq_zero, add_zero]
  intro m _
  split_ifs with hm
  · exact Matrix.single_apply_of_ne _ _ _ _ _ fun ⟨_, hjl⟩ ↦ hj hjl.symm
  · rfl

private theorem borderedUpperShear_apply_last {n : ℕ} (hn : 3 ≤ n) {R : Type u} [CommRing R]
    (u : Fin n → R) (k : Fin n) :
    borderedUpperShear hn u k ⟨n - 1, by omega⟩ =
      if k = ⟨n - 1, by omega⟩ then 1 else if 0 < k.val ∧ k.val < n - 1 then u k else 0 := by
  let last : Fin n := ⟨n - 1, by omega⟩
  change borderedUpperShear hn u k last =
    if k = last then 1 else if 0 < k.val ∧ k.val < n - 1 then u k else 0
  simp only [borderedUpperShear, Matrix.add_apply, Matrix.one_apply, Matrix.sum_apply]
  by_cases hkl : k = last
  · subst hkl
    have hnmid : ¬ (0 < last.val ∧ last.val < n - 1) := fun hm ↦ (lt_irrefl (n - 1)) hm.2
    simp only [ite_true, hnmid, ite_false]
    rw [Finset.sum_eq_zero, add_zero]
    intro m _
    split_ifs with hmm
    · exact Matrix.single_apply_of_ne _ _ _ _ _ fun ⟨hm_eq, _⟩ ↦
        hmm.2.ne (congrArg Fin.val hm_eq)
    · rfl
  · simp only [hkl, ite_false, zero_add]
    rw [Finset.sum_eq_single k]
    · split_ifs
      · exact Matrix.single_apply_same _ _ _
      · rfl
    · intro m _ hmk
      split_ifs
      · exact Matrix.single_apply_of_ne _ _ _ _ _ fun ⟨hkm, _⟩ ↦ hmk hkm
      · rfl
    · intro hk
      exact absurd (Finset.mem_univ k) hk

private def borderedReducedMatrix {n : ℕ} (hn : 3 ≤ n) {R : Type u} [CommRing R]
    (u a : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  let zero : Fin n := ⟨0, by omega⟩
  let last : Fin n := ⟨n - 1, by omega⟩
  let mid : Fin n → Prop := fun i ↦ 0 < i.val ∧ i.val < n - 1
  let corr : R := a last - ∑ k ∈ Finset.univ.filter mid, a k * u k
  Matrix.of fun i j ↦
    if i = last then if j = last then corr else a j
    else if i = zero then
      if j = zero then u last
      else if j = last then u zero
      else 0
    else if j = i then 1 else 0

private theorem borderedReducedMatrix_mul_shear {n : ℕ} (hn : 3 ≤ n) {R : Type u} [CommRing R]
    (u a : Fin n → R) :
    borderedReducedMatrix hn u a * borderedUpperShear hn u =
      borderedUnitriangularMatrix hn u a := by
  let zero : Fin n := ⟨0, by omega⟩
  let last : Fin n := ⟨n - 1, by omega⟩
  let mid : Fin n → Prop := fun i ↦ 0 < i.val ∧ i.val < n - 1
  let corr : R := a last - ∑ k ∈ Finset.univ.filter mid, a k * u k
  have h0_ne_last : zero ≠ last := by
    intro h
    have := congrArg Fin.val h
    change 0 = n - 1 at this
    omega
  have hn0 : n - 1 ≠ 0 := by omega
  have h0n : (0 : ℕ) ≠ n - 1 := by omega
  ext i j
  rw [Matrix.mul_apply]
  by_cases hij_last : j = last
  · subst hij_last
    simp_rw [show ∀ k, borderedUpperShear hn u k last =
        if k = last then 1 else if mid k then u k else 0 from
      borderedUpperShear_apply_last hn u]
    by_cases hi_last : i = last
    · subst hi_last
      have hc : (∑ k : Fin n, borderedReducedMatrix hn u a last k *
          (if k = last then 1 else if mid k then u k else 0)) =
          corr + ∑ k ∈ Finset.univ.filter mid, a k * u k := by
        rw [← Finset.add_sum_erase Finset.univ
          (fun k ↦ borderedReducedMatrix hn u a last k *
            (if k = last then 1 else if mid k then u k else 0))
          (Finset.mem_univ last)]
        have hlast_term : borderedReducedMatrix hn u a last last *
            (if last = last then (1 : R) else if mid last then u last else 0) = corr := by
          simp [borderedReducedMatrix, corr, last, mid]
        rw [hlast_term]
        congr 1
        have hfun : ∀ k ∈ Finset.univ.erase last,
            borderedReducedMatrix hn u a last k *
              (if k = last then (1 : R) else if mid k then u k else 0) =
              if mid k then a k * u k else 0 := by
          intro k hk
          have hkl : k ≠ last := (Finset.mem_erase.mp hk).1
          by_cases hmk : mid k <;> simp [borderedReducedMatrix, last, hkl, hmk]
        rw [Finset.sum_congr rfl hfun, ← Finset.sum_filter]
        congr 1
        ext k
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and,
          and_iff_right_iff_imp]
        intro hmk hkl
        exact hmk.2.ne (congrArg Fin.val hkl)
      rw [hc]
      simp [corr, borderedUnitriangularMatrix, last]
    · by_cases hi0 : i = zero
      · subst hi0
        rw [Finset.sum_eq_single last]
        · simp [borderedReducedMatrix, h0_ne_last, h0_ne_last.symm,
            borderedUnitriangularMatrix, zero, last, h0n, hn0]
        · intro k _ hkl
          by_cases hk0 : k = zero
          · subst hk0
            have hnmid : ¬ mid zero := fun h ↦ lt_irrefl 0 h.1
            simp [h0_ne_last, hnmid]
          · simp [borderedReducedMatrix, zero, last, h0_ne_last, hk0, hkl]
        · intro hl
          exact absurd (Finset.mem_univ last) hl
      · have hi0' : i.val ≠ 0 := fun h ↦ hi0 (Fin.ext h)
        have hi_last' : i.val ≠ n - 1 := fun h ↦ hi_last (Fin.ext h)
        have hmi : mid i := ⟨Nat.pos_of_ne_zero hi0', by have := i.isLt; omega⟩
        rw [Finset.sum_eq_single i]
        · simp [borderedReducedMatrix, zero, last, hi_last, hi0, hmi,
            borderedUnitriangularMatrix, hi_last', hi0', Ne.symm hi_last]
        · intro k _ hki
          simp [borderedReducedMatrix, zero, last, hi_last, hi0, hki]
        · intro hi
          exact absurd (Finset.mem_univ i) hi
  · have hcol : ∀ k : Fin n, borderedUpperShear hn u k j = if k = j then 1 else 0 :=
      fun k ↦ borderedUpperShear_apply_ne_last hn u hij_last
    simp_rw [hcol]
    rw [Finset.sum_eq_single j]
    · simp only [ite_true, mul_one]
      have hj_last' : j.val ≠ n - 1 := fun h ↦ hij_last (Fin.ext h)
      by_cases hi_last : i = last
      · subst hi_last
        simp [borderedReducedMatrix, last, hij_last, borderedUnitriangularMatrix]
      · have hi_last' : i.val ≠ n - 1 := fun h ↦ hi_last (Fin.ext h)
        by_cases hi0 : i = zero
        · subst hi0
          by_cases hj0 : j = zero
          · subst hj0
            simp [borderedReducedMatrix, zero, last, h0_ne_last, borderedUnitriangularMatrix, h0n]
          · have hj0' : j.val ≠ 0 := fun h ↦ hj0 (Fin.ext h)
            simp [borderedReducedMatrix, zero, last, h0_ne_last, hj0, hij_last,
              borderedUnitriangularMatrix, h0n, hj0', hj_last']
        · have hi0' : i.val ≠ 0 := fun h ↦ hi0 (Fin.ext h)
          by_cases hji : j = i
          · subst hji
            simp [borderedReducedMatrix, zero, last, hi_last, hi0,
              borderedUnitriangularMatrix, hi_last', hi0']
          · simp [borderedReducedMatrix, zero, last, hi_last, hi0, hji,
              borderedUnitriangularMatrix, hi_last', hi0', hj_last']
    · intro k _ hkj
      simp [hkj]
    · intro hj
      exact absurd (Finset.mem_univ j) hj

/-- Exact determinant formula for `Matrix.borderedUnitriangularMatrix`:
\[
  \det(\mathrm{borderedUnitriangularMatrix}(u, a)) =
    u_{n-1}\Bigl(a_{n-1} - \sum_{0 < i < n-1} a_i u_i\Bigr) - a_0 u_0.
\] -/
theorem det_borderedUnitriangularMatrix {n : ℕ} (hn : 3 ≤ n) {R : Type u} [CommRing R]
    (u a : Fin n → R) :
    (borderedUnitriangularMatrix hn u a).det =
      u ⟨n - 1, by omega⟩ *
          (a ⟨n - 1, by omega⟩ -
            ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < i.val ∧ i.val < n - 1), a i * u i) -
        a ⟨0, by omega⟩ * u ⟨0, by omega⟩ := by
  let zero : Fin n := ⟨0, by omega⟩
  let last : Fin n := ⟨n - 1, by omega⟩
  let mid : Fin n → Prop := fun i ↦ 0 < i.val ∧ i.val < n - 1
  have h0_ne_last : zero ≠ last := by
    intro h
    have := congrArg Fin.val h
    change 0 = n - 1 at this
    omega
  -- Step 1: Factor `borderedUnitriangularMatrix hn u a = M₀ * U` and drop `det U = 1`.
  rw [← borderedReducedMatrix_mul_shear hn u a, Matrix.det_mul,
    (borderedUpperShear_isUpperUnitriangular hn u).det_eq_one, mul_one]
  -- Step 2: Split `det M₀` along the middle indices `mid` via two-block triangularity.
  have hp : ∀ i, mid i → ∀ j, ¬ mid j → borderedReducedMatrix hn u a i j = 0 := by
    intro i hi j hj
    have hi_last : i ≠ last := fun h ↦ hi.2.ne (congrArg Fin.val h)
    have hi0 : i ≠ zero := fun h ↦ hi.1.ne' (congrArg Fin.val h)
    have hij : j ≠ i := fun h ↦ hj (h ▸ hi)
    simp [borderedReducedMatrix, last, zero, hi_last, hi0, hij]
  rw [Matrix.twoBlockTriangular_det' (borderedReducedMatrix hn u a) mid hp]
  -- Step 3: The `mid`-block is the identity matrix of determinant `1`.
  have hmid_one : ((borderedReducedMatrix hn u a).toBlock mid mid).det = 1 := by
    have hEq : (borderedReducedMatrix hn u a).toBlock mid mid = 1 := by
      ext i j
      have hi_last : i.val ≠ last := fun h ↦ i.property.2.ne (congrArg Fin.val h)
      have hi0 : i.val ≠ zero := fun h ↦ i.property.1.ne' (congrArg Fin.val h)
      by_cases hij : i = j
      · subst hij
        simp [toBlock, borderedReducedMatrix, last, zero, hi_last, hi0]
      · have hji_coe : j.val ≠ i.val := fun h ↦ hij (Subtype.ext h.symm)
        simp [toBlock, borderedReducedMatrix, last, zero, hi_last, hi0, hji_coe, hij]
    rw [hEq, Matrix.det_one]
  rw [hmid_one, one_mul]
  -- Step 4: Reindex the complement block `{zero, last}` to `Fin 2` and expand `det_fin_two`.
  have hnmid0 : ¬ mid zero := fun h ↦ lt_irrefl 0 h.1
  have hnmid_last : ¬ mid last := fun h ↦ lt_irrefl (n - 1) h.2
  let e2 : Fin 2 ≃ {i : Fin n // ¬ mid i} :=
    { toFun := fun k ↦ if k = 0 then ⟨zero, hnmid0⟩ else ⟨last, hnmid_last⟩
      invFun := fun i ↦ if i.val = zero then 0 else 1
      left_inv := fun k ↦ by fin_cases k <;> simp [h0_ne_last.symm]
      right_inv := fun i ↦ by
        rcases eq_or_ne i.val zero with hi0 | hi0
        · apply Subtype.ext
          simp [hi0]
        · have hil : i.val = last := by
            have := i.property
            simp only [mid, not_and, not_lt] at this
            have hi_pos : 0 < i.val.val := Nat.pos_of_ne_zero fun h ↦ hi0 (Fin.ext h)
            have hi_ge : n - 1 ≤ i.val.val := this hi_pos
            exact Fin.ext (Nat.le_antisymm (Nat.le_sub_one_of_lt i.val.isLt) hi_ge)
          apply Subtype.ext
          simp [hil, h0_ne_last.symm] }
  rw [← Matrix.det_reindex_self e2.symm]
  let corr : R := a last - ∑ k ∈ Finset.univ.filter mid, a k * u k
  have h2eq : ((borderedReducedMatrix hn u a).toBlock (¬ mid ·) (¬ mid ·)).reindex
      e2.symm e2.symm = Matrix.of ![![u last, u zero], ![a zero, corr]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [e2, toBlock, borderedReducedMatrix, corr, zero, last, mid,
        h0_ne_last, h0_ne_last.symm]
  rw [h2eq, Matrix.det_fin_two]
  simp only [corr, last, zero, mid, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  ring

/-- If a commutative ring $R$ has stable range $1.5$, then for any $n \ge 3$ and any unimodular
row $a : \mathrm{Fin}\,n \to R$ with $a_0 \ne 0$, there exists $u : \mathrm{Fin}\,n \to R$ such
that `Matrix.borderedUnitriangularMatrix hn u a` has determinant $1$ (hence is invertible in
$\mathrm{GL}_n(R)$). -/
theorem exists_gl_borderedUnitriangularMatrix_of_hasStableRangeOneHalf {R : Type u} [CommRing R]
    [Ring.HasStableRangeOneHalf R] {n : ℕ} (hn : 3 ≤ n) (a : Fin n → R)
    (ha0 : a ⟨0, by omega⟩ ≠ 0) (hunim : Ideal.span (Set.range a) = ⊤) :
    ∃ u : Fin n → R, IsUnit (borderedUnitriangularMatrix hn u a).det := by
  -- Step 1: Express `1` as a linear combination of `a` and split off the middle sum `S`.
  have h1 : (1 : R) ∈ Ideal.span (Set.range a) := hunim ▸ Submodule.mem_top
  rw [Ideal.mem_span_range_iff_exists_fun] at h1
  obtain ⟨x, hx⟩ := h1
  let zero : Fin n := ⟨0, by omega⟩
  let last : Fin n := ⟨n - 1, by omega⟩
  let mid : Fin n → Prop := fun i ↦ 0 < i.val ∧ i.val < n - 1
  let S : R := ∑ i ∈ Finset.univ.filter mid, x i * a i
  have h0_ne_last : zero ≠ last := by
    intro h
    have := congrArg Fin.val h
    change 0 = n - 1 at this
    omega
  have hsplit : x last * a last + S + x zero * a zero = 1 := by
    have hpart : (Finset.univ : Finset (Fin n)) =
        insert zero (insert last (Finset.univ.filter mid)) := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff, mid]
      by_cases hi0 : i = zero
      · exact Or.inl hi0
      · right
        by_cases hil : i = last
        · exact Or.inl hil
        · right
          have hi1 : 0 < i.val := Nat.pos_of_ne_zero fun h ↦ hi0 (Fin.ext h)
          have hi2 : i.val ≠ n - 1 := fun h ↦ hil (Fin.ext h)
          have := i.isLt
          omega
    have h0_notin : zero ∉ insert last (Finset.univ.filter mid) := by
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, not_or]
      exact ⟨h0_ne_last, fun hm ↦ lt_irrefl 0 hm.1⟩
    have hlast_notin : last ∉ Finset.univ.filter mid := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact fun hm ↦ lt_irrefl (n - 1) hm.2
    have hsum : (∑ i : Fin n, x i * a i) = x zero * a zero + x last * a last + S := by
      conv_lhs => rw [hpart]
      rw [Finset.sum_insert h0_notin, Finset.sum_insert hlast_notin]
      ring
    calc x last * a last + S + x zero * a zero = x zero * a zero + x last * a last + S := by ring
      _ = ∑ i : Fin n, x i * a i := hsum.symm
      _ = 1 := hx
  -- Step 2: Apply stable range 1.5 to `(a_{n-1}, S, a_0)` to find `p, q, r`.
  have htriple : Ideal.span {a last, S, a zero} = ⊤ := by
    rw [Ideal.eq_top_iff_one, Ideal.mem_span_insert]
    refine ⟨x last, S + x zero * a zero,
      Ideal.mem_span_pair.mpr ⟨1, x zero, by simp [mul_comm]⟩, ?_⟩
    linear_combination -hsplit
  obtain ⟨r, hr⟩ := Ring.HasStableRangeOneHalf.exists_ideal_span_pair_eq_top ha0 htriple
  rw [Ideal.eq_top_iff_one, Ideal.mem_span_pair] at hr
  obtain ⟨p, q, hpq⟩ := hr
  -- Step 3: Set `u_{n-1} = p`, `u_0 = -q`, `u_i = -r x_i` and evaluate `det` to `1`.
  let u : Fin n → R := fun i ↦
    if i = last then p
    else if i = zero then -q
    else -(r * x i)
  refine ⟨u, ?_⟩
  rw [det_borderedUnitriangularMatrix]
  have hu_last : u last = p := by simp [u]
  have hu_0 : u zero = -q := by simp [u, h0_ne_last]
  have hmid_sum : (∑ i ∈ Finset.univ.filter mid, a i * u i) = -(r * S) := by
    calc (∑ i ∈ Finset.univ.filter mid, a i * u i)
        = ∑ i ∈ Finset.univ.filter mid, -(r * (x i * a i)) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hmi := (Finset.mem_filter.mp hi).2
          have hil : i ≠ last := fun h ↦ hmi.2.ne (congrArg Fin.val h)
          have hi0 : i ≠ zero := fun h ↦ hmi.1.ne' (congrArg Fin.val h)
          simp only [u, hil, ite_false, hi0]
          ring
      _ = -(r * S) := by
          rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
  have hdet1 : u last * (a last - ∑ i ∈ Finset.univ.filter mid, a i * u i) - a zero * u zero =
      1 := by
    rw [hu_last, hu_0, hmid_sum]
    calc p * (a last - -(r * S)) - a zero * (-q)
        = p * (a last + S * r) + q * a zero := by ring
      _ = 1 := hpq
  change IsUnit (u last * (a last - ∑ i ∈ Finset.univ.filter mid, a i * u i) - a zero * u zero)
  rw [hdet1]
  exact isUnit_one

/-- Characterization of stable range $1.5$ via $n \ge 3$ bordered unitriangular matrix
completions of unimodular rows (over arbitrary commutative rings). -/
theorem hasStableRangeOneHalf_iff_exists_gl_borderedUnitriangularMatrix {R : Type u}
    [CommRing R] :
    Ring.HasStableRangeOneHalf R ↔
      ∀ (n : ℕ) (hn : 3 ≤ n) (a : Fin n → R), a ⟨0, by omega⟩ ≠ 0 →
        Ideal.span (Set.range a) = ⊤ →
          ∃ u : Fin n → R, IsUnit (borderedUnitriangularMatrix hn u a).det := by
  constructor
  · intro _ n hn a ha0 hunim
    exact exists_gl_borderedUnitriangularMatrix_of_hasStableRangeOneHalf hn a ha0 hunim
  · intro h
    refine ⟨fun a b c hc habc ↦ ?_⟩
    let row : Fin 3 → R := ![c, b, a]
    have hrow0 : row ⟨0, by omega⟩ ≠ 0 := by simpa [row] using hc
    have hspan : Ideal.span (Set.range row) = ⊤ := by
      rw [Ideal.eq_top_iff_one, Ideal.mem_span_range_iff_exists_fun]
      rw [Ideal.eq_top_iff_one, Ideal.mem_span_insert] at habc
      obtain ⟨x, t, ht, hx⟩ := habc
      obtain ⟨y, z, hyz⟩ := Ideal.mem_span_pair.mp ht
      refine ⟨![z, y, x], ?_⟩
      rw [Fin.sum_univ_three]
      change z * c + y * b + x * a = 1
      linear_combination hyz - hx
    obtain ⟨u, hu⟩ := h 3 (le_refl 3) row hrow0 hspan
    rw [det_borderedUnitriangularMatrix] at hu
    have hfilt : Finset.univ.filter (fun i : Fin 3 ↦ 0 < i.val ∧ i.val < 3 - 1) = {1} := by
      decide
    rw [hfilt, Finset.sum_singleton] at hu
    have hval : u 2 * (a - b * u 1) - c * u 0 =
        u ⟨3 - 1, by omega⟩ * (row ⟨3 - 1, by omega⟩ - row 1 * u 1) -
          row ⟨0, by omega⟩ * u ⟨0, by omega⟩ := by
      simp [row]
    rw [← hval] at hu
    obtain ⟨v, hv⟩ := hu.exists_left_inv
    refine ⟨-u 1, ?_⟩
    rw [Ideal.eq_top_iff_one, Ideal.mem_span_pair]
    exact ⟨v * u 2, -(v * u 0), by linear_combination hv⟩

end BorderedCompletion

end Matrix
