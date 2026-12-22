module

public import PaperLib.Combinatorics.AssociationScheme.BoseMesner
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.LinearAlgebra.Trace
import TauCeti.Analysis.Matrix.Normal

/-!
# Eigenvalue Matrices, Intersection Spectra, and Graph Eigenvalues

This module develops the first and second eigenmatrices $P$ and $Q$ of a commutative association
scheme $(A_i)_{i \in I}$ with primitive idempotent basis $(E_j)_{j \in J}$, their orthogonality,
reciprocity, and Biggs multiplicity formula, simultaneous diagonalization and certification of the
intersection matrices $L_i$, and characteristic polynomials and sorted eigenvalue bounds for graphs
in the Bose--Mesner algebra.

## Main declarations

* `AssociationScheme.multiplicity`, `AssociationScheme.firstEigenmatrix`,
  `AssociationScheme.secondEigenmatrix`: multiplicities $m_j$ and eigenmatrices $P, Q$.
* `IsAssociationScheme.IsPrimitiveIdempotentBasis.trace_eq_multiplicity`,
  `IsAssociationScheme.IsPrimitiveIdempotentBasis.multiplicity_pos`,
  `IsAssociationScheme.IsPrimitiveIdempotentBasis.sum_multiplicity`,
  `IsAssociationScheme.IsPrimitiveIdempotentBasis.multiplicity_j₀`,
  `IsAssociationScheme.IsPrimitiveIdempotentBasis.adj_mul_idempotent`,
  `IsAssociationScheme.IsPrimitiveIdempotentBasis.adj_eq_sum_firstEigenmatrix`,
  `IsAssociationScheme.IsPrimitiveIdempotentBasis.idempotent_eq_sum_secondEigenmatrix`,
  `IsAssociationScheme.IsPrimitiveIdempotentBasis.firstEigenmatrix_mul_secondEigenmatrix`,
  `IsAssociationScheme.IsPrimitiveIdempotentBasis.secondEigenmatrix_mul_firstEigenmatrix`,
  `IsAssociationScheme.IsPrimitiveIdempotentBasis.reciprocity`,
  `IsAssociationScheme.IsPrimitiveIdempotentBasis.row_orthogonality`,
  `IsAssociationScheme.IsPrimitiveIdempotentBasis.col_orthogonality`,
  `IsAssociationScheme.IsPrimitiveIdempotentBasis.biggs_multiplicity`,
  `IsAssociationScheme.IsPrimitiveIdempotentBasis.norm_firstEigenmatrix_le_valency`: eigenmatrix
  expansions, inversion, reciprocity, orthogonality, and Biggs's multiplicity formula.
* `IsAssociationScheme.IsPrimitiveIdempotentBasis.intersectionMatrix_mul_secondEigenmatrix`,
  `IsAssociationScheme.IsPrimitiveIdempotentBasis.firstEigenmatrix_mul_intersectionMatrix`,
  `IsAssociationScheme.IsPrimitiveIdempotentBasis.charpoly_intersectionMatrix`,
  `IsAssociationScheme.IsPrimitiveIdempotentBasis.existsUnique_eq_firstEigenmatrix_row`,
  `IsCommAssociationScheme.exists_primitiveIdempotentBasis_of_mul_intersectionMatrix`: intersection
  matrix diagonalization and eigenmatrix certification.
* `IsAssociationScheme.IsPrimitiveIdempotentBasis.charpoly_sum_smul`,
  `IsAssociationScheme.IsPrimitiveIdempotentBasis.charpoly_real_symm_eq`,
  `IsAssociationScheme.IsPrimitiveIdempotentBasis.root_count_charpoly_real_symm`,
  `IsAssociationScheme.IsPrimitiveIdempotentBasis.eigenvalues₀_second_le`,
  `IsAssociationScheme.IsPrimitiveIdempotentBasis.le_eigenvalues₀_last`,
  `AssociationScheme.multiplicity_completeScheme`,
  `AssociationScheme.firstEigenmatrix_completeScheme`,
  `AssociationScheme.secondEigenmatrix_completeScheme`: characteristic polynomials, sorted
  eigenvalue bounds, and complete-scheme evaluation.
-/

@[expose] public section

open scoped Matrix Polynomial
open AssociationScheme

section EigenmatrixDefs
namespace AssociationScheme

/-- The multiplicity $m_j = \dim_{\mathbb{C}} \mathrm{im}(E_j) \in \mathbb{N}$ of a matrix
$E_j \in \mathrm{Mat}_{X \times X}(\mathbb{C})$. -/
noncomputable def multiplicity {X : Type*} [Fintype X] (M : Matrix X X ℂ) : ℕ :=
  Module.finrank ℂ (LinearMap.range M.mulVecLin)

/-- Definitional unfolding of `AssociationScheme.multiplicity`. -/
lemma multiplicity_def {X : Type*} [Fintype X] (M : Matrix X X ℂ) :
    multiplicity M = Module.finrank ℂ (LinearMap.range M.mulVecLin) := rfl

/-- The first eigenmatrix $P \in \mathrm{Mat}_{J \times I}(\mathbb{C})$ defined entrywise by
$P_{j, i} = \mathrm{tr}(E_j)^{-1} \mathrm{tr}(A_i E_j)$. -/
noncomputable def firstEigenmatrix {X I J : Type*} [Fintype X]
    (A : I → Matrix X X ℂ) (E : J → Matrix X X ℂ) : Matrix J I ℂ :=
  Matrix.of fun j i ↦ (E j).trace⁻¹ * (A i * E j).trace

/-- Definitional unfolding of `AssociationScheme.firstEigenmatrix`. -/
lemma firstEigenmatrix_def {X I J : Type*} [Fintype X]
    (A : I → Matrix X X ℂ) (E : J → Matrix X X ℂ) :
    firstEigenmatrix A E = Matrix.of fun j i ↦ (E j).trace⁻¹ * (A i * E j).trace := rfl

/-- Entrywise evaluation of `AssociationScheme.firstEigenmatrix`. -/
@[simp, grind =] lemma firstEigenmatrix_apply {X I J : Type*} [Fintype X]
    (A : I → Matrix X X ℂ) (E : J → Matrix X X ℂ) (j : J) (i : I) :
    firstEigenmatrix A E j i = (E j).trace⁻¹ * (A i * E j).trace := rfl

/-- The second eigenmatrix $Q \in \mathrm{Mat}_{I \times J}(\mathbb{C})$ defined entrywise by
$Q_{i, j} = k_i^{-1} \mathrm{tr}(A_i^* E_j)$. -/
noncomputable def secondEigenmatrix {X I J : Type*} [Fintype X]
    (A : I → Matrix X X ℂ) (E : J → Matrix X X ℂ) : Matrix I J ℂ :=
  Matrix.of fun i j ↦ ((valency A i : ℂ)⁻¹) * ((A i)ᴴ * E j).trace

/-- Definitional unfolding of `AssociationScheme.secondEigenmatrix`. -/
lemma secondEigenmatrix_def {X I J : Type*} [Fintype X]
    (A : I → Matrix X X ℂ) (E : J → Matrix X X ℂ) :
    secondEigenmatrix A E = Matrix.of fun i j ↦ ((valency A i : ℂ)⁻¹) * ((A i)ᴴ * E j).trace :=
  rfl

/-- Entrywise evaluation of `AssociationScheme.secondEigenmatrix`. -/
@[simp, grind =] lemma secondEigenmatrix_apply {X I J : Type*} [Fintype X]
    (A : I → Matrix X X ℂ) (E : J → Matrix X X ℂ) (i : I) (j : J) :
    secondEigenmatrix A E i j = ((valency A i : ℂ)⁻¹) * ((A i)ᴴ * E j).trace := rfl

end AssociationScheme
end EigenmatrixDefs

section OrthogonalityAndBiggs
variable {X I J : Type*} [Fintype X] [DecidableEq X] [Fintype I] [Fintype J] [DecidableEq J]
  {i₀ : I} {A : I → Matrix X X ℂ} {hA : IsAssociationScheme i₀ A} {j₀ : J} {E : J → Matrix X X ℂ}
namespace IsAssociationScheme.IsPrimitiveIdempotentBasis

/-- For every primitive idempotent $E_j$, $\mathrm{tr}(E_j) = m_j$. -/
lemma trace_eq_multiplicity (hE : hA.IsPrimitiveIdempotentBasis j₀ E) (j : J) :
    (E j).trace = (AssociationScheme.multiplicity (E j) : ℂ) := by
  have hproj : LinearMap.IsProj (LinearMap.range (E j).mulVecLin) (E j).mulVecLin :=
    ⟨fun v ↦ LinearMap.mem_range_self _ v, fun v ⟨w, hw⟩ ↦ by
      rw [← hw, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
        hE.mul_self j]⟩
  rw [← Matrix.trace_mulVecLin_eq, AssociationScheme.multiplicity_def, hproj.trace]

/-- Every primitive idempotent has positive multiplicity $m_j \ge 1$. -/
lemma multiplicity_pos (hE : hA.IsPrimitiveIdempotentBasis j₀ E) (j : J) :
    0 < AssociationScheme.multiplicity (E j) := by
  by_contra h0
  have hbot : LinearMap.range (E j).mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_not_pos h0)
  refine hE.ne_zero j (Matrix.ext fun x y ↦ ?_)
  have hv : (E j).mulVecLin (Pi.single y 1) = 0 :=
    (Submodule.mem_bot ℂ).mp (hbot ▸ LinearMap.mem_range_self _ _)
  simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single] using congr_fun hv x

/-- The trace of every primitive idempotent is nonzero. -/
lemma trace_ne_zero (hE : hA.IsPrimitiveIdempotentBasis j₀ E) (j : J) : (E j).trace ≠ 0 := by
  rw [hE.trace_eq_multiplicity j]; exact Nat.cast_ne_zero.mpr (hE.multiplicity_pos j).ne'

/-- Sum of multiplicities equals $|X|$: $\sum_{j \in J} m_j = |X|$. -/
lemma sum_multiplicity (hE : hA.IsPrimitiveIdempotentBasis j₀ E) :
    ∑ j, AssociationScheme.multiplicity (E j) = Fintype.card X := by
  apply Nat.cast_injective (R := ℂ)
  rw [Nat.cast_sum]; simp_rw [← hE.trace_eq_multiplicity]
  rw [← Matrix.trace_sum, hE.sum_eq_one, Matrix.trace_one]

/-- The trivial idempotent $E_{j_0} = |X|^{-1} J_X$ has multiplicity $m_{j_0} = 1$. -/
lemma multiplicity_j₀ (hE : hA.IsPrimitiveIdempotentBasis j₀ E) :
    AssociationScheme.multiplicity (E j₀) = 1 := by
  have hcard_ne : (Fintype.card X : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr hA.nonempty_vertex).ne'
  apply Nat.cast_injective (R := ℂ)
  rw [← hE.trace_eq_multiplicity j₀, hE.apply_j₀, Matrix.trace_smul]
  simp only [Matrix.trace, Matrix.diag_apply, allOnes_apply, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, smul_eq_mul, Nat.cast_one]
  exact inv_mul_cancel₀ hcard_ne

/-- Eigenvalue action on the right: $A_i E_j = P_{j, i} E_j$. -/
lemma adj_mul_idempotent (hE : hA.IsPrimitiveIdempotentBasis j₀ E) (i : I) (j : J) :
    A i * E j = firstEigenmatrix A E j i • E j := by
  let vE : J → hA.boseMesnerSubmodule := fun l ↦ ⟨E l, hE.mem_boseMesner l⟩
  have hvE_li : LinearIndependent ℂ vE :=
    LinearIndependent.of_comp (Submodule.subtype hA.boseMesnerSubmodule) hE.linearIndependent
  have hvE_top : ⊤ ≤ Submodule.span ℂ (Set.range vE) := by
    intro x _
    have hx : (x : Matrix X X ℂ) ∈ Submodule.span ℂ (Set.range E) := hE.span_eq.symm ▸ x.property
    have hmap : Submodule.map (Submodule.subtype hA.boseMesnerSubmodule)
        (Submodule.span ℂ (Set.range vE)) = Submodule.span ℂ (Set.range E) := by
      rw [Submodule.map_span, ← Set.range_comp]; rfl
    obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp (hmap.symm ▸ hx)
    exact (Subtype.ext hyx) ▸ hy
  let bE : Module.Basis J ℂ hA.boseMesnerSubmodule := Module.Basis.mk hvE_li hvE_top
  let c : J → ℂ := bE.repr ⟨A i, hA.apply_mem_boseMesnerSubmodule i⟩
  have hc : ∑ l, c l • E l = A i := by
    have hsum := congrArg Subtype.val (bE.sum_repr ⟨A i, hA.apply_mem_boseMesnerSubmodule i⟩)
    simpa [bE, vE, c] using hsum
  have hmul : A i * E j = c j • E j := by
    rw [← hc, Finset.sum_mul]; simp_rw [Matrix.smul_mul, hE.mul_eq]
    rw [Finset.sum_eq_single j (fun l _ hlj ↦ by simp [hlj]) (by simp)]; simp
  have hc_eq : c j = firstEigenmatrix A E j i := by
    rw [firstEigenmatrix_apply, hmul, Matrix.trace_smul, smul_eq_mul]
    have htne := hE.trace_ne_zero j; field_simp [htne]
  rwa [hc_eq] at hmul

/-- Eigenvalue action on the left: $E_j A_i = P_{j, i} E_j$. -/
lemma idempotent_mul_adj (hE : hA.IsPrimitiveIdempotentBasis j₀ E) (j : J) (i : I) :
    E j * A i = firstEigenmatrix A E j i • E j := by
  have hcomm := hA.boseMesnerSubalgebra_comm_iff.mpr hE.isCommAssociationScheme
  rw [hcomm _ (hE.mem_boseMesner j) _ (hA.apply_mem_boseMesnerSubmodule i), hE.adj_mul_idempotent]

/-- First basis expansion: $A_i = \sum_{j \in J} P_{j, i} E_j$. -/
theorem adj_eq_sum_firstEigenmatrix (hE : hA.IsPrimitiveIdempotentBasis j₀ E) (i : I) :
    A i = ∑ j, firstEigenmatrix A E j i • E j := by
  rw [← Matrix.mul_one (A i), ← hE.sum_eq_one, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ hE.adj_mul_idempotent i j

/-- Second basis expansion: $E_j = |X|^{-1} \sum_{i \in I} Q_{i, j} A_i$. -/
theorem idempotent_eq_sum_secondEigenmatrix (hE : hA.IsPrimitiveIdempotentBasis j₀ E) (j : J) :
    E j = ((Fintype.card X : ℂ)⁻¹) • ∑ i, secondEigenmatrix A E i j • A i := by
  classical
  have hcard_ne : (Fintype.card X : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr hA.nonempty_vertex).ne'
  obtain ⟨b, hb⟩ := hA.mem_boseMesnerSubmodule_iff.mp (hE.mem_boseMesner j)
  have hb_eq : ∀ i, b i = ((Fintype.card X : ℂ)⁻¹) * secondEigenmatrix A E i j := fun i ↦ by
    have hk_ne : (valency A i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hA.valency_pos i).ne'
    have htr : ((A i)ᴴ * E j).trace = b i * ((Fintype.card X : ℂ) * (valency A i : ℂ)) := by
      rw [hb, Finset.mul_sum, Matrix.trace_sum]
      simp_rw [Matrix.mul_smul, Matrix.trace_smul, hA.trace_conjTranspose_mul]
      rw [Finset.sum_eq_single i (fun r _ hr ↦ by simp [Ne.symm hr]) (by simp)]
      simp [smul_eq_mul]
    rw [secondEigenmatrix_apply, htr]; field_simp [hcard_ne, hk_ne]
  rw [hb, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hb_eq i, smul_smul]

/-- Matrix inversion: $P Q = |X| I_J$. -/
theorem firstEigenmatrix_mul_secondEigenmatrix (hE : hA.IsPrimitiveIdempotentBasis j₀ E) :
    firstEigenmatrix A E * secondEigenmatrix A E = (Fintype.card X : ℂ) • (1 : Matrix J J ℂ) := by
  have hcard_ne : (Fintype.card X : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr hA.nonempty_vertex).ne'
  ext l j
  have hEj : E j = ∑ r, (((Fintype.card X : ℂ)⁻¹) *
      (firstEigenmatrix A E * secondEigenmatrix A E) r j) • E r := by
    calc E j = ((Fintype.card X : ℂ)⁻¹) • ∑ i, secondEigenmatrix A E i j •
          ∑ r, firstEigenmatrix A E r i • E r := by
          rw [hE.idempotent_eq_sum_secondEigenmatrix j]
          congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [hE.adj_eq_sum_firstEigenmatrix i]
      _ = ∑ r, (((Fintype.card X : ℂ)⁻¹) *
            ∑ i, firstEigenmatrix A E r i * secondEigenmatrix A E i j) • E r := by
          simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [← Finset.sum_smul, Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = _ := rfl
  have hdiff : ∑ r, ((((Fintype.card X : ℂ)⁻¹) *
      (firstEigenmatrix A E * secondEigenmatrix A E) r j) -
      (if r = j then (1 : ℂ) else 0)) • E r = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib]
    rw [← hEj, Finset.sum_eq_single j (fun r _ hr ↦ by simp [hr]) (by simp)]; simp
  have hcoeff := sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hE.linearIndependent _ hdiff l)
  by_cases hlj : l = j
  · subst hlj
    simp only [↓reduceIte, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hcoeff ⊢
    exact ((inv_mul_eq_one₀ hcard_ne).mp hcoeff).symm
  · simp only [hlj, ↓reduceIte, Matrix.smul_apply, Matrix.one_apply_ne hlj, smul_eq_mul,
      mul_zero] at hcoeff ⊢
    exact (_root_.mul_eq_zero.mp hcoeff).resolve_left (inv_ne_zero hcard_ne)

/-- Matrix inversion: $Q P = |X| I_I$. -/
theorem secondEigenmatrix_mul_firstEigenmatrix [DecidableEq I]
    (hE : hA.IsPrimitiveIdempotentBasis j₀ E) :
    secondEigenmatrix A E * firstEigenmatrix A E = (Fintype.card X : ℂ) • (1 : Matrix I I ℂ) := by
  have hcard_ne : (Fintype.card X : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr hA.nonempty_vertex).ne'
  ext r i
  have hAi : A i = ∑ s, (((Fintype.card X : ℂ)⁻¹) *
      (secondEigenmatrix A E * firstEigenmatrix A E) s i) • A s := by
    calc A i = ∑ j, firstEigenmatrix A E j i •
          (((Fintype.card X : ℂ)⁻¹) • ∑ s, secondEigenmatrix A E s j • A s) := by
          rw [hE.adj_eq_sum_firstEigenmatrix i]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [hE.idempotent_eq_sum_secondEigenmatrix j]
      _ = ∑ s, (((Fintype.card X : ℂ)⁻¹) *
            ∑ j, secondEigenmatrix A E s j * firstEigenmatrix A E j i) • A s := by
          simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [← Finset.sum_smul, Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = _ := rfl
  have hdiff : ∑ s, ((((Fintype.card X : ℂ)⁻¹) *
      (secondEigenmatrix A E * firstEigenmatrix A E) s i) -
      (if s = i then (1 : ℂ) else 0)) • A s = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib]
    rw [← hAi, Finset.sum_eq_single i (fun s _ hs ↦ by simp [hs]) (by simp)]; simp
  have hcoeff := sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hA.linearIndependent _ hdiff r)
  by_cases hri : r = i
  · subst hri
    simp only [↓reduceIte, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hcoeff ⊢
    exact ((inv_mul_eq_one₀ hcard_ne).mp hcoeff).symm
  · simp only [hri, ↓reduceIte, Matrix.smul_apply, Matrix.one_apply_ne hri, smul_eq_mul,
      mul_zero] at hcoeff ⊢
    exact (_root_.mul_eq_zero.mp hcoeff).resolve_left (inv_ne_zero hcard_ne)

/-- Diagonal column of $P$: $P_{j, i_0} = 1$. -/
lemma firstEigenmatrix_i₀ (hE : hA.IsPrimitiveIdempotentBasis j₀ E) (j : J) :
    firstEigenmatrix A E j i₀ = 1 := by
  rw [firstEigenmatrix_apply, hA.apply_i₀, Matrix.one_mul]
  exact inv_mul_cancel₀ (hE.trace_ne_zero j)

/-- Trivial row of $P$: $P_{j_0, i} = k_i$. -/
lemma firstEigenmatrix_j₀ (hE : hA.IsPrimitiveIdempotentBasis j₀ E) (i : I) :
    firstEigenmatrix A E j₀ i = (valency A i : ℂ) := by
  have htr : (E j₀).trace = 1 := by rw [hE.trace_eq_multiplicity, hE.multiplicity_j₀, Nat.cast_one]
  have hcard_ne : (Fintype.card X : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr hA.nonempty_vertex).ne'
  rw [firstEigenmatrix_apply, htr, inv_one, one_mul, hE.apply_j₀, Matrix.mul_smul,
    hA.mul_allOnes, smul_smul, Matrix.trace_smul]
  simp only [Matrix.trace, Matrix.diag_apply, allOnes_apply, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, smul_eq_mul]; field_simp [hcard_ne]

/-- Diagonal row of $Q$: $Q_{i_0, j} = m_j$. -/
lemma secondEigenmatrix_i₀ (hE : hA.IsPrimitiveIdempotentBasis j₀ E) (j : J) :
    secondEigenmatrix A E i₀ j = (AssociationScheme.multiplicity (E j) : ℂ) := by
  rw [secondEigenmatrix_apply, hA.valency_i₀, hA.apply_i₀, Matrix.conjTranspose_one,
    Matrix.one_mul, hE.trace_eq_multiplicity j]; simp

/-- Trivial column of $Q$: $Q_{i, j_0} = 1$. -/
lemma secondEigenmatrix_j₀ (hE : hA.IsPrimitiveIdempotentBasis j₀ E) (i : I) :
    secondEigenmatrix A E i j₀ = 1 := by
  have hk_ne : (valency A i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hA.valency_pos i).ne'
  have hcard_ne : (Fintype.card X : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr hA.nonempty_vertex).ne'
  rw [secondEigenmatrix_apply, hA.conjTranspose_eq, hE.apply_j₀, Matrix.mul_smul,
    hA.mul_allOnes, hA.valency_transposeIndex, smul_smul, Matrix.trace_smul]
  simp only [Matrix.trace, Matrix.diag_apply, allOnes_apply, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, smul_eq_mul]; field_simp [hk_ne, hcard_ne]

/-- Conjugation law for $P$: $P_{j, i'} = \overline{P_{j, i}}$. -/
lemma firstEigenmatrix_transposeIndex (hE : hA.IsPrimitiveIdempotentBasis j₀ E) (j : J) (i : I) :
    firstEigenmatrix A E j (hA.transposeIndex i) = star (firstEigenmatrix A E j i) := by
  have hmul := congr_arg Matrix.conjTranspose (hE.adj_mul_idempotent i j)
  rw [Matrix.conjTranspose_mul, (hE.isHermitian j).eq, hA.conjTranspose_eq,
    Matrix.conjTranspose_smul, (hE.isHermitian j).eq, hE.idempotent_mul_adj] at hmul
  exact sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, sub_eq_zero]; exact hmul)).resolve_right
    (hE.ne_zero j))

/-- Reciprocity identity: $\overline{P_{j, i}} m_j = k_i Q_{i, j}$. -/
theorem reciprocity (hE : hA.IsPrimitiveIdempotentBasis j₀ E) (i : I) (j : J) :
    star (firstEigenmatrix A E j i) * (AssociationScheme.multiplicity (E j) : ℂ) =
      (valency A i : ℂ) * secondEigenmatrix A E i j := by
  have hk_ne : (valency A i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hA.valency_pos i).ne'
  rw [secondEigenmatrix_apply, ← mul_assoc, mul_inv_cancel₀ hk_ne, one_mul,
    hA.conjTranspose_eq, hE.adj_mul_idempotent, Matrix.trace_smul, smul_eq_mul,
    hE.firstEigenmatrix_transposeIndex, hE.trace_eq_multiplicity]

/-- Conjugation law for $Q$: $Q_{i', j} = \overline{Q_{i, j}}$. -/
lemma secondEigenmatrix_transposeIndex (hE : hA.IsPrimitiveIdempotentBasis j₀ E) (i : I) (j : J) :
    secondEigenmatrix A E (hA.transposeIndex i) j = star (secondEigenmatrix A E i j) := by
  have hk_ne : (valency A i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hA.valency_pos i).ne'
  have h1 := hE.reciprocity (hA.transposeIndex i) j
  rw [hA.valency_transposeIndex, hE.firstEigenmatrix_transposeIndex, star_star] at h1
  have h2 := congr_arg star (hE.reciprocity i j)
  simp only [star_mul', Complex.star_def, Complex.conj_natCast] at h2
  exact mul_left_cancel₀ hk_ne (by rw [← h1]; simpa [Complex.star_def, mul_comm] using h2)

/-- In a symmetric association scheme, every entry of $P$ is real. -/
lemma im_firstEigenmatrix_eq_zero_of_isSymm (hsym : IsSymmAssociationScheme i₀ A)
    (hE : hsym.1.IsPrimitiveIdempotentBasis j₀ E) (j : J) (i : I) :
    (firstEigenmatrix A E j i).im = 0 := by
  refine Complex.conj_eq_iff_im.mp ?_
  have h := hE.firstEigenmatrix_transposeIndex j i
  rw [hsym.1.transposeIndex_eq_self_of_isSymm (hsym.isSymm i)] at h
  exact h.symm

/-- In a symmetric association scheme, every entry of $Q$ is real. -/
lemma im_secondEigenmatrix_eq_zero_of_isSymm (hsym : IsSymmAssociationScheme i₀ A)
    (hE : hsym.1.IsPrimitiveIdempotentBasis j₀ E) (i : I) (j : J) :
    (secondEigenmatrix A E i j).im = 0 := by
  refine Complex.conj_eq_iff_im.mp ?_
  have h := hE.secondEigenmatrix_transposeIndex i j
  rw [hsym.1.transposeIndex_eq_self_of_isSymm (hsym.isSymm i)] at h
  exact h.symm

/-- Spectral bound $|P_{j, i}| \le k_i$. -/
theorem norm_firstEigenmatrix_le_valency (hE : hA.IsPrimitiveIdempotentBasis j₀ E) (j : J) (i : I) :
    ‖firstEigenmatrix A E j i‖ ≤ (valency A i : ℝ) := by
  have hex : ∃ y : X, (E j).mulVecLin (Pi.single y 1) ≠ 0 := by
    by_contra! hall
    refine hE.ne_zero j (Matrix.ext fun x y ↦ ?_)
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single] using congr_fun (hall y) x
  obtain ⟨y, hy⟩ := hex
  let v : X → ℂ := E j *ᵥ Pi.single y 1
  have hv_eig : A i *ᵥ v = firstEigenmatrix A E j i • v := by
    dsimp only [v]; rw [Matrix.mulVec_mulVec, hE.adj_mul_idempotent, Matrix.smul_mulVec]
  obtain ⟨x₀, _, hx₀_max⟩ := Finset.exists_max_image Finset.univ (fun x : X ↦ ‖v x‖)
    ⟨y, Finset.mem_univ y⟩
  have hx₀_pos : 0 < ‖v x₀‖ := by
    by_contra hle
    exact hy (funext fun x ↦ norm_eq_zero.mp (le_antisymm
      ((hx₀_max x (Finset.mem_univ x)).trans_eq (le_antisymm (not_lt.mp hle) (norm_nonneg _)))
      (norm_nonneg _)))
  have hmul_le : ‖firstEigenmatrix A E j i‖ * ‖v x₀‖ ≤ (valency A i : ℝ) * ‖v x₀‖ := by
    calc ‖firstEigenmatrix A E j i‖ * ‖v x₀‖
        = ‖(A i *ᵥ v) x₀‖ := by rw [hv_eig, Pi.smul_apply, smul_eq_mul, norm_mul]
      _ ≤ ∑ z, ‖A i x₀ z * v z‖ := norm_sum_le _ _
      _ ≤ ∑ z, ‖A i x₀ z‖ * ‖v x₀‖ := Finset.sum_le_sum fun z _ ↦ by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hx₀_max z (Finset.mem_univ z)) (norm_nonneg _)
      _ = (∑ z, ‖A i x₀ z‖) * ‖v x₀‖ := (Finset.sum_mul _ _ _).symm
      _ = (valency A i : ℝ) * ‖v x₀‖ := by
          congr 1; classical
          have hterm : ∀ z, ‖A i x₀ z‖ = if A i x₀ z = 1 then (1 : ℝ) else 0 := fun z ↦ by
            rcases hA.isZeroOneMatrix i x₀ z with h0 | h1
            · simp [h0]
            · simp [h1]
          simp_rw [hterm, Finset.sum_boole, ← hA.card_row_eq_valency i x₀]
  exact le_of_mul_le_mul_right hmul_le hx₀_pos

/-- Row orthogonality: $m_j \sum_{i \in I} k_i^{-1} P_{\ell, i} \overline{P_{j, i}} =
\delta_{j, \ell} |X|$. -/
theorem row_orthogonality (hE : hA.IsPrimitiveIdempotentBasis j₀ E) (j l : J) :
    (AssociationScheme.multiplicity (E j) : ℂ) *
      ∑ i, ((valency A i : ℂ)⁻¹) * firstEigenmatrix A E l i * star (firstEigenmatrix A E j i) =
      if j = l then (Fintype.card X : ℂ) else 0 := by
  have heval := congr_fun (congr_fun hE.firstEigenmatrix_mul_secondEigenmatrix l) j
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at heval
  have hterm : ∀ i : I, firstEigenmatrix A E l i * secondEigenmatrix A E i j =
      (AssociationScheme.multiplicity (E j) : ℂ) *
        (((valency A i : ℂ)⁻¹) * firstEigenmatrix A E l i * star (firstEigenmatrix A E j i)) := by
    intro i
    have hk_ne : (valency A i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hA.valency_pos i).ne'
    have hQ : secondEigenmatrix A E i j =
        ((valency A i : ℂ)⁻¹) *
          (star (firstEigenmatrix A E j i) * (AssociationScheme.multiplicity (E j) : ℂ)) := by
      rw [hE.reciprocity i j, ← mul_assoc, inv_mul_cancel₀ hk_ne, one_mul]
    rw [hQ]; ring
  simp_rw [hterm, ← Finset.mul_sum] at heval
  rw [heval]; by_cases hjl : j = l
  · subst hjl; simp
  · simp [hjl, Ne.symm hjl]

/-- Column orthogonality: $\sum_{j \in J} m_j \overline{P_{j, i}} P_{j, r} =
\delta_{i, r} |X| k_i$. -/
theorem col_orthogonality [DecidableEq I] (hE : hA.IsPrimitiveIdempotentBasis j₀ E) (i r : I) :
    ∑ j, (AssociationScheme.multiplicity (E j) : ℂ) *
        star (firstEigenmatrix A E j i) * firstEigenmatrix A E j r =
      if i = r then (Fintype.card X : ℂ) * (valency A i : ℂ) else 0 := by
  have heval := congr_fun (congr_fun hE.secondEigenmatrix_mul_firstEigenmatrix i) r
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at heval
  have hmul := congr_arg ((valency A i : ℂ) * ·) heval
  rw [Finset.mul_sum] at hmul
  have hterm : ∀ j : J, (valency A i : ℂ) * (secondEigenmatrix A E i j * firstEigenmatrix A E j r) =
      (AssociationScheme.multiplicity (E j) : ℂ) *
        star (firstEigenmatrix A E j i) * firstEigenmatrix A E j r :=
    fun j ↦ by rw [← mul_assoc, ← hE.reciprocity i j]; ring
  simp_rw [hterm] at hmul; rw [hmul]
  by_cases hir : i = r
  · subst hir; simp [mul_comm]
  · simp [hir]

/-- Dual column orthogonality for $Q$:
$\sum_{j \in J} m_j^{-1} Q_{i, j} \overline{Q_{r, j}} = \delta_{i, r} |X| k_i^{-1}$. -/
theorem secondEigenmatrix_orthogonality [DecidableEq I]
    (hE : hA.IsPrimitiveIdempotentBasis j₀ E) (i r : I) :
    ∑ j, ((AssociationScheme.multiplicity (E j) : ℂ)⁻¹) * secondEigenmatrix A E i j *
        star (secondEigenmatrix A E r j) =
      if i = r then (Fintype.card X : ℂ) * ((valency A i : ℂ)⁻¹) else 0 := by
  have hki_ne : (valency A i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hA.valency_pos i).ne'
  have hkr_ne : (valency A r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hA.valency_pos r).ne'
  have hterm : ∀ j : J, ((AssociationScheme.multiplicity (E j) : ℂ)⁻¹) *
      secondEigenmatrix A E i j * star (secondEigenmatrix A E r j) =
      (((valency A i : ℂ) * (valency A r : ℂ))⁻¹) *
        ((AssociationScheme.multiplicity (E j) : ℂ) * star (firstEigenmatrix A E j i) *
          firstEigenmatrix A E j r) := fun j ↦ by
    have hm_ne : (AssociationScheme.multiplicity (E j) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (hE.multiplicity_pos j).ne'
    have hQi : secondEigenmatrix A E i j =
        ((valency A i : ℂ)⁻¹) *
          (star (firstEigenmatrix A E j i) * (AssociationScheme.multiplicity (E j) : ℂ)) := by
      rw [hE.reciprocity i j, ← mul_assoc, inv_mul_cancel₀ hki_ne, one_mul]
    have hQr : star (secondEigenmatrix A E r j) =
        ((valency A r : ℂ)⁻¹) *
          (firstEigenmatrix A E j r * (AssociationScheme.multiplicity (E j) : ℂ)) := by
      have h := congr_arg star (hE.reciprocity r j)
      simp only [star_mul', Complex.star_def, Complex.conj_natCast] at h
      have h' : (valency A r : ℂ) * star (secondEigenmatrix A E r j) =
          firstEigenmatrix A E j r * (AssociationScheme.multiplicity (E j) : ℂ) := by
        simpa [Complex.star_def, mul_comm] using h.symm
      rw [← h', ← mul_assoc, inv_mul_cancel₀ hkr_ne, one_mul]
    rw [hQi, hQr]; field_simp [hki_ne, hkr_ne, hm_ne]
  simp_rw [hterm, ← Finset.mul_sum, hE.col_orthogonality]
  by_cases hir : i = r
  · subst hir; simp only [↓reduceIte]; field_simp [hki_ne]
  · simp [hir]

/-- **Biggs multiplicity formula**:
$m_j = \frac{|X|}{\sum_{i \in I} k_i^{-1} \|P_{j, i}\|^2}$. -/
theorem biggs_multiplicity (hE : hA.IsPrimitiveIdempotentBasis j₀ E) (j : J) :
    (AssociationScheme.multiplicity (E j) : ℝ) =
      (Fintype.card X : ℝ) /
        ∑ i, ((valency A i : ℝ)⁻¹) * ‖firstEigenmatrix A E j i‖ ^ 2 := by
  have hrow := hE.row_orthogonality j j
  simp only [↓reduceIte] at hrow
  have hsum_cast : (∑ i, ((valency A i : ℂ)⁻¹) * firstEigenmatrix A E j i *
      star (firstEigenmatrix A E j i)) =
      ((∑ i, ((valency A i : ℝ)⁻¹) * ‖firstEigenmatrix A E j i‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_assoc, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; simp
  rw [hsum_cast] at hrow
  have hreal : (AssociationScheme.multiplicity (E j) : ℝ) *
      (∑ i, ((valency A i : ℝ)⁻¹) * ‖firstEigenmatrix A E j i‖ ^ 2) = (Fintype.card X : ℝ) := by
    exact_mod_cast hrow
  have hden_pos : 0 < ∑ i, ((valency A i : ℝ)⁻¹) * ‖firstEigenmatrix A E j i‖ ^ 2 := by
    have hle := Finset.single_le_sum (fun i _ ↦ by positivity :
      ∀ i ∈ Finset.univ, 0 ≤ ((valency A i : ℝ)⁻¹) * ‖firstEigenmatrix A E j i‖ ^ 2)
      (Finset.mem_univ i₀)
    have h1 : ((valency A i₀ : ℝ)⁻¹) * ‖firstEigenmatrix A E j i₀‖ ^ 2 = 1 := by
      rw [hA.valency_i₀, hE.firstEigenmatrix_i₀]; simp
    linarith
  exact eq_div_of_mul_eq hden_pos.ne' hreal

end IsAssociationScheme.IsPrimitiveIdempotentBasis
end OrthogonalityAndBiggs

section IntersectionDiagonalizationAndCertification
variable {X I J : Type*} [Fintype X] [DecidableEq X] [Fintype I]
  [Fintype J] [DecidableEq J] {i₀ : I} {A : I → Matrix X X ℂ}
  {hA : IsAssociationScheme i₀ A} {j₀ : J} {E : J → Matrix X X ℂ}
namespace IsAssociationScheme.IsPrimitiveIdempotentBasis

/-- Right eigenmatrix equation for intersection matrices:
$L_i Q = Q\,\mathrm{diag}(P_{j, i})_{j \in J}$. -/
theorem intersectionMatrix_mul_secondEigenmatrix (hE : hA.IsPrimitiveIdempotentBasis j₀ E) (i : I) :
    intersectionMatrix A i * secondEigenmatrix A E =
      secondEigenmatrix A E * Matrix.diagonal (fun j ↦ firstEigenmatrix A E j i) := by
  have hcard_ne : (Fintype.card X : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr hA.nonempty_vertex).ne'
  ext k j
  have h1 : A i * E j = ((Fintype.card X : ℂ)⁻¹) •
      ∑ u, (∑ r, (intersectionNumber A i r u : ℂ) * secondEigenmatrix A E r j) • A u := by
    calc A i * E j = ((Fintype.card X : ℂ)⁻¹) •
          ∑ r, secondEigenmatrix A E r j • ∑ u, (intersectionNumber A i r u : ℂ) • A u := by
          rw [hE.idempotent_eq_sum_secondEigenmatrix j, Matrix.mul_smul, Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun r _ ↦ by
            rw [Matrix.mul_smul, hA.mul_eq_sum_intersectionNumber i r]
      _ = ((Fintype.card X : ℂ)⁻¹) •
            ∑ u, (∑ r, (intersectionNumber A i r u : ℂ) * secondEigenmatrix A E r j) • A u := by
          congr 1; simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [← Finset.sum_smul]
          congr 1; exact Finset.sum_congr rfl fun r _ ↦ by ring
  have h2 : A i * E j = ((Fintype.card X : ℂ)⁻¹) •
      ∑ u, (secondEigenmatrix A E u j * firstEigenmatrix A E j i) • A u := by
    rw [hE.adj_mul_idempotent, hE.idempotent_eq_sum_secondEigenmatrix j, smul_comm, Finset.smul_sum]
    congr 1; exact Finset.sum_congr rfl fun u _ ↦ by rw [smul_smul, mul_comm]
  have hdiff : ∑ u, ((∑ r, (intersectionNumber A i r u : ℂ) * secondEigenmatrix A E r j) -
      (secondEigenmatrix A E u j * firstEigenmatrix A E j i)) • A u = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (smul_right_injective (Matrix X X ℂ) (inv_ne_zero hcard_ne)
      (h1.symm.trans h2))
  have hcoeff := sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hA.linearIndependent _ hdiff k)
  rw [Matrix.mul_diagonal, Matrix.mul_apply]
  simpa only [intersectionMatrix_apply] using hcoeff

/-- Left eigenmatrix equation for intersection matrices:
$P L_i = \mathrm{diag}(P_{j, i})_{j \in J}\,P$. -/
theorem firstEigenmatrix_mul_intersectionMatrix (hE : hA.IsPrimitiveIdempotentBasis j₀ E) (i : I) :
    firstEigenmatrix A E * intersectionMatrix A i =
      Matrix.diagonal (fun j ↦ firstEigenmatrix A E j i) * firstEigenmatrix A E := by
  classical
  have hcard_ne : (Fintype.card X : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr hA.nonempty_vertex).ne'
  have h := congr_arg (fun M ↦ firstEigenmatrix A E * M * firstEigenmatrix A E)
    (hE.intersectionMatrix_mul_secondEigenmatrix i)
  have hL : firstEigenmatrix A E * (intersectionMatrix A i * secondEigenmatrix A E) *
      firstEigenmatrix A E =
      (Fintype.card X : ℂ) • (firstEigenmatrix A E * intersectionMatrix A i) := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hE.secondEigenmatrix_mul_firstEigenmatrix,
      Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul]
  have hR : firstEigenmatrix A E *
      (secondEigenmatrix A E * Matrix.diagonal (fun j ↦ firstEigenmatrix A E j i)) *
      firstEigenmatrix A E =
      (Fintype.card X : ℂ) •
        (Matrix.diagonal (fun j ↦ firstEigenmatrix A E j i) * firstEigenmatrix A E) := by
    rw [← Matrix.mul_assoc (firstEigenmatrix A E), hE.firstEigenmatrix_mul_secondEigenmatrix]
    simp [Matrix.smul_mul]
  exact smul_right_injective (Matrix J I ℂ) hcard_ne (hL.symm.trans (h.trans hR))

/-- Characteristic polynomial of the $i$-th intersection matrix:
$\det(t I_I - L_i) = \prod_{j \in J} (t - P_{j, i})$. -/
theorem charpoly_intersectionMatrix [DecidableEq I]
    (hE : hA.IsPrimitiveIdempotentBasis j₀ E) (i : I) :
    (intersectionMatrix A i).charpoly =
      ∏ j, (Polynomial.X - Polynomial.C (firstEigenmatrix A E j i)) := by
  have hcard_ne : (Fintype.card X : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr hA.nonempty_vertex).ne'
  let e : I ≃ J := Fintype.equivOfCardEq hE.card_eq.symm
  let P' : Matrix I I ℂ := Matrix.of fun r s ↦ firstEigenmatrix A E (e r) s
  let Q' : Matrix I I ℂ := ((Fintype.card X : ℂ)⁻¹) •
      Matrix.of fun s r ↦ secondEigenmatrix A E s (e r)
  have hPQ' : P' * Q' = 1 := by
    ext r₁ r₂
    have he := congr_fun (congr_fun hE.firstEigenmatrix_mul_secondEigenmatrix (e r₁)) (e r₂)
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at he
    have hmul : (P' * Q') r₁ r₂ = ((Fintype.card X : ℂ)⁻¹) *
        ∑ s, firstEigenmatrix A E (e r₁) s * secondEigenmatrix A E s (e r₂) := by
      simp only [P', Q', Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ by ring
    rw [hmul, he]; by_cases h12 : r₁ = r₂
    · subst h12; simp [inv_mul_cancel₀ hcard_ne]
    · simp [h12, e.injective.ne h12]
  have hQP' : Q' * P' = 1 := by
    ext s₁ s₂
    have he := congr_fun (congr_fun hE.secondEigenmatrix_mul_firstEigenmatrix s₁) s₂
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at he
    have hmul : (Q' * P') s₁ s₂ = ((Fintype.card X : ℂ)⁻¹) *
        ∑ r, secondEigenmatrix A E s₁ (e r) * firstEigenmatrix A E (e r) s₂ := by
      simp only [P', Q', Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hmul, Equiv.sum_comp e (fun j ↦ secondEigenmatrix A E s₁ j * firstEigenmatrix A E j s₂), he]
    by_cases h12 : s₁ = s₂
    · subst h12; simp [inv_mul_cancel₀ hcard_ne]
    · simp [h12]
  let uP : (Matrix I I ℂ)ˣ := ⟨P', Q', hPQ', hQP'⟩
  have hconj : (uP : Matrix I I ℂ) * intersectionMatrix A i * (uP : Matrix I I ℂ)⁻¹ =
      Matrix.diagonal (fun r ↦ firstEigenmatrix A E (e r) i) := by
    have hPL : P' * intersectionMatrix A i =
        Matrix.diagonal (fun r ↦ firstEigenmatrix A E (e r) i) * P' := by
      ext r s
      have h := congr_fun (congr_fun (hE.firstEigenmatrix_mul_intersectionMatrix i) (e r)) s
      rw [Matrix.diagonal_mul] at h ⊢
      simpa only [P', Matrix.mul_apply, Matrix.of_apply] using h
    have hinv : (uP : Matrix I I ℂ)⁻¹ = Q' := Matrix.inv_eq_right_inv hPQ'
    rw [hinv]
    calc P' * intersectionMatrix A i * Q'
        = Matrix.diagonal (fun r ↦ firstEigenmatrix A E (e r) i) * (P' * Q') := by
          rw [hPL, Matrix.mul_assoc]
      _ = Matrix.diagonal (fun r ↦ firstEigenmatrix A E (e r) i) := by rw [hPQ', Matrix.mul_one]
  have hcp := Matrix.charpoly_units_conj uP (intersectionMatrix A i)
  rw [hconj, Matrix.charpoly_diagonal] at hcp
  rw [← hcp]
  exact Equiv.prod_comp e (fun j ↦ Polynomial.X - Polynomial.C (firstEigenmatrix A E j i))

/-- Character classification: every unital function $v : I \to \mathbb{C}$ ($v(i_0) = 1$)
satisfying $\sum_{s \in I} v(s) p_{ir}^s = v(i) v(r)$ equals a unique row $(P_{j, i})_{i \in I}$
of the first eigenmatrix. -/
theorem existsUnique_eq_firstEigenmatrix_row (hE : hA.IsPrimitiveIdempotentBasis j₀ E)
    {v : I → ℂ} (hv₀ : v i₀ = 1)
    (hvmul : ∀ i r, ∑ s, v s * (intersectionNumber A i r s : ℂ) = v i * v r) :
    ∃! j : J, ∀ i, v i = firstEigenmatrix A E j i := by
  let φ : hA.boseMesnerSubmodule →ₗ[ℂ] ℂ := hA.boseMesnerBasis.constr ℂ v
  have hφ_adj : ∀ i, φ ⟨A i, hA.apply_mem_boseMesnerSubmodule i⟩ = v i := fun i ↦ by
    have hb : (⟨A i, hA.apply_mem_boseMesnerSubmodule i⟩ : hA.boseMesnerSubmodule) =
        hA.boseMesnerBasis i := Subtype.ext (hA.coe_boseMesnerBasis i).symm
    rw [hb, Module.Basis.constr_basis]
  have hφ_one : φ ⟨1, hA.one_mem_boseMesnerSubmodule⟩ = 1 := by
    have h1 : (⟨1, hA.one_mem_boseMesnerSubmodule⟩ : hA.boseMesnerSubmodule) =
        ⟨A i₀, hA.apply_mem_boseMesnerSubmodule i₀⟩ := Subtype.ext hA.apply_i₀.symm
    rw [h1, hφ_adj, hv₀]
  have hφ_mul : ∀ M N : hA.boseMesnerSubmodule,
      φ ⟨(M : Matrix X X ℂ) * (N : Matrix X X ℂ),
        hA.mul_mem_boseMesnerSubmodule M.property N.property⟩ = φ M * φ N := fun M N ↦ by
    obtain ⟨c, hc⟩ := hA.mem_boseMesnerSubmodule_iff.mp M.property
    obtain ⟨d, hd⟩ := hA.mem_boseMesnerSubmodule_iff.mp N.property
    have hMeq : M = ∑ i, c i • ⟨A i, hA.apply_mem_boseMesnerSubmodule i⟩ :=
      Subtype.ext (by simpa using hc)
    have hNeq : N = ∑ r, d r • ⟨A r, hA.apply_mem_boseMesnerSubmodule r⟩ :=
      Subtype.ext (by simpa using hd)
    have hprod : (⟨(M : Matrix X X ℂ) * (N : Matrix X X ℂ),
        hA.mul_mem_boseMesnerSubmodule M.property N.property⟩ : hA.boseMesnerSubmodule) =
        ∑ i, ∑ r, (c i * d r) • ∑ s, (intersectionNumber A i r s : ℂ) •
          (⟨A s, hA.apply_mem_boseMesnerSubmodule s⟩ : hA.boseMesnerSubmodule) := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, SetLike.val_smul]
      rw [hc, hd, Finset.sum_mul]
      simp only [Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        hA.mul_eq_sum_intersectionNumber]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ by rw [mul_comm (d r)]
    rw [hprod, hMeq, hNeq, map_sum, map_sum, map_sum]
    simp_rw [map_sum, map_smul, hφ_adj, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    have hsum : φ (∑ s, (intersectionNumber A i r s : ℂ) •
        (⟨A s, hA.apply_mem_boseMesnerSubmodule s⟩ : hA.boseMesnerSubmodule)) = v i * v r := by
      rw [map_sum]
      simp_rw [map_smul, hφ_adj, smul_eq_mul]
      rw [← hvmul i r]; exact Finset.sum_congr rfl fun s _ ↦ mul_comm _ _
    rw [hsum]; ring
  let α : J → ℂ := fun j ↦ φ ⟨E j, hE.mem_boseMesner j⟩
  have hα_sum : ∑ j, α j = 1 := by
    have hsumE : (∑ j, (⟨E j, hE.mem_boseMesner j⟩ : hA.boseMesnerSubmodule)) =
        ⟨1, hA.one_mem_boseMesnerSubmodule⟩ := Subtype.ext (by simpa using hE.sum_eq_one)
    rw [← map_sum, hsumE, hφ_one]
  have hα_mul : ∀ j l, α j * α l = if j = l then α j else 0 := fun j l ↦ by
    dsimp [α]; rw [← hφ_mul]
    have hEq : (⟨E j * E l, hA.mul_mem_boseMesnerSubmodule (hE.mem_boseMesner j)
        (hE.mem_boseMesner l)⟩ : hA.boseMesnerSubmodule) =
        if j = l then ⟨E j, hE.mem_boseMesner j⟩ else 0 := by
      by_cases hjl : j = l <;> apply Subtype.ext <;> simp [hE.mul_eq, hjl]
    rw [hEq]; by_cases hjl : j = l <;> simp [hjl]
  have hex : ∃ j₁ : J, α j₁ ≠ 0 := by
    by_contra! hall
    exact one_ne_zero (hα_sum.symm.trans (Finset.sum_eq_zero fun j _ ↦ hall j))
  obtain ⟨j₁, hj₁_ne⟩ := hex
  have hα_one : α j₁ = 1 := by
    have hsq := hα_mul j₁ j₁; simp only [↓reduceIte] at hsq
    exact sub_eq_zero.mp ((_root_.mul_eq_zero.mp
      (by linear_combination hsq : α j₁ * (α j₁ - 1) = 0)).resolve_left hj₁_ne)
  have hα_zero : ∀ l ≠ j₁, α l = 0 := fun l hl ↦ by
    have h0 := hα_mul j₁ l; simpa [Ne.symm hl, hα_one] using h0
  have hv_eq : ∀ i, v i = firstEigenmatrix A E j₁ i := fun i ↦ by
    have hAi : (⟨A i, hA.apply_mem_boseMesnerSubmodule i⟩ : hA.boseMesnerSubmodule) =
        ∑ l, firstEigenmatrix A E l i • ⟨E l, hE.mem_boseMesner l⟩ :=
      Subtype.ext (by simpa using hE.adj_eq_sum_firstEigenmatrix i)
    rw [← hφ_adj i, hAi, map_sum]; simp_rw [map_smul, smul_eq_mul]
    rw [Finset.sum_eq_single j₁ (fun l _ hl ↦ by
      have hz : φ ⟨E l, hE.mem_boseMesner l⟩ = 0 := hα_zero l hl
      rw [hz, mul_zero]) (by simp)]
    have h1 : φ ⟨E j₁, hE.mem_boseMesner j₁⟩ = 1 := hα_one
    rw [h1, mul_one]
  refine ⟨j₁, hv_eq, fun j₂ hj₂ ↦ ?_⟩
  have hcard_ne : (Fintype.card X : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr hA.nonempty_vertex).ne'
  by_contra hne
  have hrow_eq : ∀ i, firstEigenmatrix A E j₂ i = firstEigenmatrix A E j₁ i :=
    fun i ↦ (hj₂ i).symm.trans (hv_eq i)
  have heq : (firstEigenmatrix A E * secondEigenmatrix A E) j₂ j₁ =
      (firstEigenmatrix A E * secondEigenmatrix A E) j₁ j₁ := by
    simp only [Matrix.mul_apply, hrow_eq]
  rw [congr_fun (congr_fun hE.firstEigenmatrix_mul_secondEigenmatrix j₁) j₁,
    congr_fun (congr_fun hE.firstEigenmatrix_mul_secondEigenmatrix j₂) j₁] at heq
  simp [hne] at heq
  exact hcard_ne heq.symm

end IsAssociationScheme.IsPrimitiveIdempotentBasis

/-- **Eigenmatrix certification**: if $M \in \mathrm{Mat}_{K \times I}(\mathbb{C})$ has pairwise
distinct rows, $|K| = |I|$, $M_{k, i_0} = 1$, $M_{k_0, i} = k_i$, and
$M L_i = \mathrm{diag}(M_{k, i})\,M$ for all $i \in I$, then there exists a primitive idempotent
basis $(E_k)_{k \in K}$ with distinguished index $k_0$ whose first eigenmatrix is $M$. -/
theorem IsCommAssociationScheme.exists_primitiveIdempotentBasis_of_mul_intersectionMatrix
    {K : Type*} [Fintype K] [DecidableEq K] (hcomm : IsCommAssociationScheme i₀ A)
    (hcard : Fintype.card K = Fintype.card I) (k₀ : K) (M : Matrix K I ℂ)
    (hrow_inj : Function.Injective fun k : K ↦ fun i : I ↦ M k i)
    (hi₀ : ∀ k, M k i₀ = 1) (hk₀ : ∀ i, M k₀ i = (valency A i : ℂ))
    (hmul : ∀ i, M * intersectionMatrix A i = Matrix.diagonal (fun k ↦ M k i) * M) :
    ∃ E : K → Matrix X X ℂ,
      hcomm.1.IsPrimitiveIdempotentBasis k₀ E ∧ firstEigenmatrix A E = M := by
  classical
  obtain ⟨E₀, hE₀⟩ := hcomm.exists_primitiveIdempotentBasis
  have hex : ∀ k : K, ∃! j : I, ∀ i, M k i = firstEigenmatrix A E₀ j i := fun k ↦
    hE₀.existsUnique_eq_firstEigenmatrix_row (hi₀ k) fun i r ↦ by
      have h := congr_fun (congr_fun (hmul i) k) r
      rw [Matrix.diagonal_mul] at h
      simpa only [Matrix.mul_apply, intersectionMatrix_apply] using h
  let σ : K → I := fun k ↦ (hex k).choose
  have hσ_spec : ∀ k i, M k i = firstEigenmatrix A E₀ (σ k) i := fun k ↦ (hex k).choose_spec.1
  have hσ_inj : Function.Injective σ := fun k₁ k₂ h ↦ hrow_inj (funext fun i ↦
    (hσ_spec k₁ i).trans
      ((congr_arg (fun j ↦ firstEigenmatrix A E₀ j i) h).trans (hσ_spec k₂ i).symm))
  let e : K ≃ I :=
    Equiv.ofBijective σ ((Fintype.bijective_iff_injective_and_card σ).mpr ⟨hσ_inj, hcard⟩)
  have he_k₀ : e k₀ = i₀ :=
    ((hex k₀).choose_spec.2 i₀ fun i ↦ (hk₀ i).trans (hE₀.firstEigenmatrix_j₀ i).symm).symm
  refine ⟨E₀ ∘ e, hE₀.reindex e he_k₀, Matrix.ext fun k i ↦ ?_⟩
  have hek : e k = σ k := rfl
  simpa only [firstEigenmatrix_apply, Function.comp_apply, hek] using (hσ_spec k i).symm

end IntersectionDiagonalizationAndCertification

section GraphSpectrum
variable {X I J : Type*} [Fintype X] [DecidableEq X] [Fintype I] [Fintype J] [DecidableEq J]
  {i₀ : I} {A : I → Matrix X X ℂ} {hA : IsAssociationScheme i₀ A} {j₀ : J} {E : J → Matrix X X ℂ}
namespace IsAssociationScheme.IsPrimitiveIdempotentBasis

/-- Characteristic polynomial of any linear combination of primitive idempotents:
$\det\bigl(t I_X - \sum_{j \in J} \mu_j E_j\bigr) = \prod_{j \in J} (t - \mu_j)^{m_j}$. -/
theorem charpoly_sum_smul (hE : hA.IsPrimitiveIdempotentBasis j₀ E) (μ : J → ℂ) :
    (∑ j, μ j • E j).charpoly =
      ∏ j, (Polynomial.X - Polynomial.C (μ j)) ^ AssociationScheme.multiplicity (E j) := by
  classical
  have hnorm : ∀ j : J, IsStarNormal (E j) := fun j ↦
    ⟨by rw [Matrix.star_eq_conjTranspose, (hE.isHermitian j).eq]⟩
  have hpair : Pairwise fun j l : J ↦ Commute (E j) (E l) := fun j l hjl ↦
    (hE.mul_eq_zero hjl).trans (hE.mul_eq_zero hjl.symm).symm
  obtain ⟨U, hU, d, hd⟩ :=
    TauCeti.exists_mem_unitaryGroup_forall_star_mul_mul_eq_diagonal E hnorm hpair
  have hstar_mul : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hmul_star : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hd_bool : ∀ j x, d j x = 0 ∨ d j x = 1 := fun j x ↦ by
    have hsq : Matrix.diagonal (d j) * Matrix.diagonal (d j) = Matrix.diagonal (d j) := by
      rw [← hd j]
      calc (star U * E j * U) * (star U * E j * U)
          = star U * (E j * (U * star U) * E j) * U := by simp only [Matrix.mul_assoc]
        _ = star U * E j * U := by rw [hmul_star, Matrix.mul_one, hE.mul_self j]
    have hxx := congr_fun (congr_fun hsq x) x
    simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq] at hxx
    exact (_root_.mul_eq_zero.mp (by linear_combination hxx : d j x * (d j x - 1) = 0)).imp_right
      sub_eq_zero.mp
  have hd_sum : ∀ x, ∑ j, d j x = 1 := fun x ↦ by
    have h1 : ∑ j, Matrix.diagonal (d j) = 1 := by
      calc ∑ j, Matrix.diagonal (d j)
          = ∑ j, star U * E j * U := Finset.sum_congr rfl fun j _ ↦ (hd j).symm
        _ = star U * (∑ j, E j) * U := by rw [Finset.mul_sum, Finset.sum_mul]
        _ = 1 := by rw [hE.sum_eq_one, Matrix.mul_one, hstar_mul]
    have hxx := congr_fun (congr_fun h1 x) x
    rw [Matrix.sum_apply, Matrix.one_apply_eq] at hxx
    simpa only [Matrix.diagonal_apply_eq] using hxx
  have hd_uniq : ∀ x : X, ∃! j : J, d j x = 1 := fun x ↦ by
    let s : Finset J := Finset.univ.filter fun j ↦ d j x = 1
    have hval : ∀ j, d j x = ((if j ∈ s then 1 else 0 : ℕ) : ℂ) := fun j ↦ by
      rcases hd_bool j x with h0 | h1
      · simp [s, h0]
      · simp [s, h1]
    have hcard1 : ((s.card : ℕ) : ℂ) = ((1 : ℕ) : ℂ) := by
      have hs : ∑ j : J, (if j ∈ s then (1 : ℕ) else 0) = s.card := by simp
      calc ((s.card : ℕ) : ℂ) = ((∑ j : J, if j ∈ s then (1 : ℕ) else 0 : ℕ) : ℂ) := by rw [hs]
        _ = ∑ j, d j x := by rw [Nat.cast_sum]; exact Finset.sum_congr rfl fun j _ ↦ (hval j).symm
        _ = 1 := hd_sum x
        _ = ((1 : ℕ) : ℂ) := Nat.cast_one.symm
    obtain ⟨j₁, hj₁⟩ := Finset.card_eq_one.mp (Nat.cast_injective hcard1)
    have hmem : ∀ j, d j x = 1 ↔ j = j₁ := fun j ↦ by simpa [s] using Finset.ext_iff.mp hj₁ j
    exact ⟨j₁, (hmem j₁).mpr rfl, fun j hj ↦ (hmem j).mp hj⟩
  let cls : X → J := fun x ↦ (hd_uniq x).choose
  have hcls : ∀ j x, d j x = if cls x = j then 1 else 0 := fun j x ↦ by
    by_cases h : cls x = j
    · simp only [h, ↓reduceIte]; exact h ▸ (hd_uniq x).choose_spec.1
    · simp only [h, ↓reduceIte]
      exact (hd_bool j x).resolve_right fun h1 ↦ h ((hd_uniq x).choose_spec.2 j h1).symm
  have hcard_cls : ∀ j : J, (Finset.univ.filter fun x : X ↦ cls x = j).card =
      AssociationScheme.multiplicity (E j) := fun j ↦ by
    apply Nat.cast_injective (R := ℂ)
    rw [← hE.trace_eq_multiplicity j]
    have htr : (E j).trace = (Matrix.diagonal (d j)).trace := by
      rw [← hd j, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hmul_star, Matrix.one_mul]
    rw [htr, Matrix.trace_diagonal]; simp [hcls]
  let uU : (Matrix X X ℂ)ˣ := ⟨star U, U, hstar_mul, hmul_star⟩
  have hconj : (uU : Matrix X X ℂ) * (∑ j, μ j • E j) * (uU : Matrix X X ℂ)⁻¹ =
      Matrix.diagonal (fun x ↦ μ (cls x)) := by
    have hinv : (uU : Matrix X X ℂ)⁻¹ = U := Matrix.inv_eq_right_inv hstar_mul
    rw [hinv]
    calc star U * (∑ j, μ j • E j) * U
        = ∑ j, μ j • Matrix.diagonal (d j) := by
          rw [Finset.mul_sum, Finset.sum_mul]; simp_rw [Matrix.mul_smul, Matrix.smul_mul, hd]
      _ = Matrix.diagonal (fun x ↦ μ (cls x)) := by
          ext x y; by_cases hxy : x = y
          · subst hxy
            simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq,
              smul_eq_mul, hcls]
            rw [Finset.sum_eq_single (cls x) (fun j _ hj ↦ by simp [Ne.symm hj]) (by simp)]; simp
          · simp [Matrix.sum_apply, Matrix.diagonal_apply_ne _ hxy]
  have hcp := Matrix.charpoly_units_conj uU (∑ j, μ j • E j)
  rw [hconj, Matrix.charpoly_diagonal] at hcp; rw [← hcp]
  calc ∏ x : X, (Polynomial.X - Polynomial.C (μ (cls x)))
      = ∏ j : J, ∏ x ∈ Finset.univ.filter (fun x : X ↦ cls x = j),
          (Polynomial.X - Polynomial.C (μ (cls x))) :=
        (Finset.prod_fiberwise_of_maps_to (g := cls) (fun _ _ ↦ Finset.mem_univ _) _).symm
    _ = ∏ j : J, ∏ _x ∈ Finset.univ.filter (fun x : X ↦ cls x = j),
          (Polynomial.X - Polynomial.C (μ j)) :=
        Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun x hx ↦ by
          rw [(Finset.mem_filter.mp hx).2]
    _ = ∏ j : J, (Polynomial.X - Polynomial.C (μ j)) ^ AssociationScheme.multiplicity (E j) :=
        Finset.prod_congr rfl fun j _ ↦ by rw [Finset.prod_const, hcard_cls j]

/-- Characteristic polynomial of a real symmetric matrix $M$ on $X$
whose complexification equals $\sum_{i \in S} c_i A_i$:
$\det(t I_X - M) = \prod_{j \in J} \bigl(t - \sum_{i \in S} c_i\,\mathrm{Re}(P_{j, i})\bigr)^{m_j}$.
-/
theorem charpoly_real_symm_eq (hE : hA.IsPrimitiveIdempotentBasis j₀ E)
    {M : Matrix X X ℝ} (hM : M.IsSymm) (S : Finset I) (c : I → ℝ)
    (hMc : M.map Complex.ofReal = ∑ i ∈ S, (c i : ℂ) • A i) :
    M.charpoly =
      ∏ j, (Polynomial.X - Polynomial.C (∑ i ∈ S, c i * (firstEigenmatrix A E j i).re)) ^
        AssociationScheme.multiplicity (E j) := by
  let μC : J → ℂ := fun j ↦ ∑ i ∈ S, (c i : ℂ) * firstEigenmatrix A E j i
  have hMc_E : M.map Complex.ofReal = ∑ j, μC j • E j := by
    rw [hMc]
    calc ∑ i ∈ S, (c i : ℂ) • A i
        = ∑ i ∈ S, (c i : ℂ) • ∑ j, firstEigenmatrix A E j i • E j :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hE.adj_eq_sum_firstEigenmatrix i]
      _ = ∑ j, (∑ i ∈ S, (c i : ℂ) * firstEigenmatrix A E j i) • E j := by
          simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_smul ..).symm
  have hμ_real : ∀ j,
      μC j = ((∑ i ∈ S, c i * (firstEigenmatrix A E j i).re : ℝ) : ℂ) := fun j ↦ by
    have hMherm : (M.map Complex.ofReal).IsHermitian := by
      ext x y
      simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def,
        Complex.conj_ofReal]
      exact congr_arg Complex.ofReal (hM.apply x y)
    have hmul : (M.map Complex.ofReal) * E j = μC j • E j := by
      rw [hMc_E, Finset.sum_mul]; simp_rw [Matrix.smul_mul, hE.mul_eq]
      rw [Finset.sum_eq_single j (fun l _ hl ↦ by simp [hl]) (by simp)]; simp
    have hconj := congr_arg Matrix.conjTranspose hmul
    rw [Matrix.conjTranspose_mul, hMherm.eq, (hE.isHermitian j).eq, Matrix.conjTranspose_smul,
      (hE.isHermitian j).eq] at hconj
    have hcomm_E : E j * M.map Complex.ofReal = μC j • E j := by
      rw [hMc_E, Finset.mul_sum]; simp_rw [Matrix.mul_smul, hE.mul_eq]
      rw [Finset.sum_eq_single j (fun l _ hl ↦ by simp [Ne.symm hl]) (by simp)]; simp
    have him : (μC j).im = 0 := Complex.conj_eq_iff_im.mp (sub_eq_zero.mp
      ((smul_eq_zero.mp (by rw [sub_smul, sub_eq_zero]; exact hconj.symm.trans hcomm_E))
        |>.resolve_right (hE.ne_zero j)))
    exact Complex.ext (by simp [μC]) (by simp [him])
  refine Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective ?_
  have hmap : M.charpoly.map (algebraMap ℝ ℂ) = (M.map (algebraMap ℝ ℂ)).charpoly :=
    (Matrix.charpoly_map M (algebraMap ℝ ℂ)).symm
  have hMmap : M.map (algebraMap ℝ ℂ) = M.map Complex.ofReal := rfl
  rw [hmap, hMmap, hMc_E, hE.charpoly_sum_smul, Polynomial.map_prod]
  exact Finset.prod_congr rfl fun j _ ↦ by
    rw [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    exact congrArg (fun z ↦ (Polynomial.X - Polynomial.C z) ^ AssociationScheme.multiplicity (E j))
      (hμ_real j)

/-- Algebraic root multiplicity of any $r \in \mathbb{R}$ in the characteristic polynomial of a
real symmetric Bose--Mesner matrix $M$ with complexification $\sum_{i \in S} c_i A_i$. -/
theorem root_count_charpoly_real_symm (hE : hA.IsPrimitiveIdempotentBasis j₀ E)
    {M : Matrix X X ℝ} (hM : M.IsSymm) (S : Finset I) (c : I → ℝ)
    (hMc : M.map Complex.ofReal = ∑ i ∈ S, (c i : ℂ) • A i) (r : ℝ) :
    M.charpoly.roots.count r =
      ∑ j ∈ Finset.univ.filter (fun j ↦ ∑ i ∈ S, c i * (firstEigenmatrix A E j i).re = r),
        AssociationScheme.multiplicity (E j) := by
  classical
  let μ : J → ℝ := fun j ↦ ∑ i ∈ S, c i * (firstEigenmatrix A E j i).re
  have hne : ∏ j : J, (Polynomial.X - Polynomial.C (μ j)) ^
      AssociationScheme.multiplicity (E j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
  rw [hE.charpoly_real_symm_eq hM S c hMc, Polynomial.roots_prod _ _ hne, Multiset.count_bind]
  have hterm : ∀ j : J, ((Polynomial.X - Polynomial.C (μ j)) ^
      AssociationScheme.multiplicity (E j)).roots.count r =
      if μ j = r then AssociationScheme.multiplicity (E j) else 0 := fun j ↦ by
    rw [Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.count_nsmul,
      Multiset.count_singleton]
    by_cases h : r = μ j
    · subst h; simp
    · simp [h, Ne.symm h]
  calc (Finset.univ.val.map fun j : J ↦
          ((Polynomial.X - Polynomial.C (μ j)) ^
            AssociationScheme.multiplicity (E j)).roots.count r).sum
      = ∑ j : J, ((Polynomial.X - Polynomial.C (μ j)) ^
          AssociationScheme.multiplicity (E j)).roots.count r := rfl
    _ = ∑ j : J, if μ j = r then AssociationScheme.multiplicity (E j) else 0 :=
        Finset.sum_congr rfl fun j _ ↦ hterm j
    _ = _ := by rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]

/-- Upper bound on the second largest eigenvalue $\lambda_2(M)$ of a real symmetric Bose--Mesner
matrix $M$ on $|X| \ge 2$ vertices: if $\mu_j \le B$ for all $j \ne j_0$, then
`hM.eigenvalues₀ ⟨1, _⟩ ≤ B`. -/
theorem eigenvalues₀_second_le (hE : hA.IsPrimitiveIdempotentBasis j₀ E)
    {M : Matrix X X ℝ} (hM : M.IsSymm) (S : Finset I) (c : I → ℝ)
    (hMc : M.map Complex.ofReal = ∑ i ∈ S, (c i : ℂ) • A i)
    (hn : 2 ≤ Fintype.card X) {B : ℝ}
    (hB : ∀ j ≠ j₀, ∑ i ∈ S, c i * (firstEigenmatrix A E j i).re ≤ B) :
    (Matrix.isHermitian_iff_isSymm.mpr hM).eigenvalues₀ ⟨1, by omega⟩ ≤ B := by
  classical
  let hH : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hM
  let μ : J → ℝ := fun j ↦ ∑ i ∈ S, c i * (firstEigenmatrix A E j i).re
  have hroots : M.charpoly.roots = Multiset.map hH.eigenvalues₀ Finset.univ.val := by
    simpa [Function.comp_def] using hH.roots_charpoly_eq_eigenvalues₀
  by_contra hgt; push Not at hgt
  have h01_le : (⟨0, by omega⟩ : Fin (Fintype.card X)) ≤ ⟨1, by omega⟩ :=
    Fin.mk_le_mk.mpr (Nat.zero_le 1)
  have hgt0 : B < hH.eigenvalues₀ ⟨0, by omega⟩ :=
    hgt.trans_le (hH.eigenvalues₀_antitone h01_le)
  let gtSet : Finset (Fin (Fintype.card X)) := Finset.univ.filter fun t ↦ B < hH.eigenvalues₀ t
  have hgt_ge2 : 2 ≤ gtSet.card := by
    have hsub : ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin (Fintype.card X))) ⊆ gtSet := by
      intro t ht; rcases Finset.mem_insert.mp ht with rfl | ht1
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt0⟩
      · rw [Finset.mem_singleton.mp ht1]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
    have hcard2 : ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin (Fintype.card X))).card = 2 :=
      Finset.card_pair fun heq ↦ Nat.zero_ne_one (congr_arg Fin.val heq)
    exact hcard2 ▸ Finset.card_le_card hsub
  have hcount_gt : Multiset.card (M.charpoly.roots.filter (B < ·)) = gtSet.card := by
    rw [hroots, Multiset.filter_map, Multiset.card_map]; rfl
  have hne : ∏ j : J, (Polynomial.X - Polynomial.C (μ j)) ^
      AssociationScheme.multiplicity (E j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
  have hcount_le1 : Multiset.card (M.charpoly.roots.filter (B < ·)) ≤ 1 := by
    rw [hE.charpoly_real_symm_eq hM S c hMc, Polynomial.roots_prod _ _ hne, Multiset.filter_bind,
      Multiset.card_bind]
    have hterm : ∀ j : J, Multiset.card
        ((((Polynomial.X - Polynomial.C (μ j)) ^ AssociationScheme.multiplicity (E j)).roots).filter
          (B < ·)) ≤
        if j = j₀ then 1 else 0 := fun j ↦ by
      rw [Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.filter_nsmul,
        Multiset.card_nsmul]
      by_cases hj : j = j₀
      · subst hj; simp only [↓reduceIte, hE.multiplicity_j₀]
        have hle1 : Multiset.card (Multiset.filter (fun x ↦ B < x) {μ j}) ≤
            Multiset.card ({μ j} : Multiset ℝ) :=
          Multiset.card_le_card (Multiset.filter_le _ _)
        simpa using hle1
      · simp only [hj, ↓reduceIte]
        have hfilt : Multiset.filter (fun x ↦ B < x) ({μ j} : Multiset ℝ) = 0 := by
          rw [Multiset.filter_singleton, ite_eq_right (not_lt.mpr (hB j hj))]; rfl
        simp [hfilt]
    calc (Multiset.map (Multiset.card ∘ fun a : J ↦
            Multiset.filter (fun x ↦ B < x)
              ((Polynomial.X - Polynomial.C (μ a)) ^ AssociationScheme.multiplicity (E a)).roots)
            Finset.univ.val).sum
        = ∑ j : J, Multiset.card
            ((((Polynomial.X - Polynomial.C (μ j)) ^
              AssociationScheme.multiplicity (E j)).roots).filter (B < ·)) := rfl
      _ ≤ ∑ j : J, (if j = j₀ then (1 : ℕ) else 0) := Finset.sum_le_sum fun j _ ↦ hterm j
      _ = 1 := by simp
  omega

/-- Lower bound on every eigenvalue of a real symmetric Bose--Mesner matrix $M$: if
$m \le \sum_{i \in S} c_i k_i$ and $m \le \mu_j$ for all $j \ne j_0$, then
$m \le \lambda_t(M)$ for all $t$. -/
theorem le_eigenvalues₀ (hE : hA.IsPrimitiveIdempotentBasis j₀ E)
    {M : Matrix X X ℝ} (hM : M.IsSymm) (S : Finset I) (c : I → ℝ)
    (hMc : M.map Complex.ofReal = ∑ i ∈ S, (c i : ℂ) • A i)
    {m : ℝ} (hm₀ : m ≤ ∑ i ∈ S, c i * (valency A i : ℝ))
    (hm : ∀ j ≠ j₀, m ≤ ∑ i ∈ S, c i * (firstEigenmatrix A E j i).re)
    (t : Fin (Fintype.card X)) :
    m ≤ (Matrix.isHermitian_iff_isSymm.mpr hM).eigenvalues₀ t := by
  let hH : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hM
  let μ : J → ℝ := fun j ↦ ∑ i ∈ S, c i * (firstEigenmatrix A E j i).re
  have hmem : hH.eigenvalues₀ t ∈ M.charpoly.roots := by
    have hroots : M.charpoly.roots = Multiset.map hH.eigenvalues₀ Finset.univ.val := by
      simpa [Function.comp_def] using hH.roots_charpoly_eq_eigenvalues₀
    rw [hroots]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ t)
  have hne : ∏ j : J, (Polynomial.X - Polynomial.C (μ j)) ^
      AssociationScheme.multiplicity (E j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
  rw [hE.charpoly_real_symm_eq hM S c hMc, Polynomial.roots_prod _ _ hne, Multiset.mem_bind] at hmem
  obtain ⟨j, _, hj_mem⟩ := hmem
  rw [Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.mem_nsmul] at hj_mem
  rw [Multiset.mem_singleton.mp hj_mem.2]
  by_cases hj : j = j₀
  · subst hj
    have hμ₀ : μ j = ∑ i ∈ S, c i * (valency A i : ℝ) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hE.firstEigenmatrix_j₀ i, Complex.natCast_re]
    exact hμ₀ ▸ hm₀
  · exact hm j hj

/-- Lower bound on the least sorted eigenvalue $\lambda_{|X|}(M)$ of a real symmetric Bose--Mesner
matrix $M$. -/
theorem le_eigenvalues₀_last (hE : hA.IsPrimitiveIdempotentBasis j₀ E)
    {M : Matrix X X ℝ} (hM : M.IsSymm) (S : Finset I) (c : I → ℝ)
    (hMc : M.map Complex.ofReal = ∑ i ∈ S, (c i : ℂ) • A i)
    {m : ℝ} (hm₀ : m ≤ ∑ i ∈ S, c i * (valency A i : ℝ))
    (hm : ∀ j ≠ j₀, m ≤ ∑ i ∈ S, c i * (firstEigenmatrix A E j i).re) :
    m ≤ (Matrix.isHermitian_iff_isSymm.mpr hM).eigenvalues₀
      ⟨Fintype.card X - 1, Nat.sub_lt (Fintype.card_pos_iff.mpr hA.nonempty_vertex) Nat.one_pos⟩ :=
  hE.le_eigenvalues₀ hM S c hMc hm₀ hm _

end IsAssociationScheme.IsPrimitiveIdempotentBasis
end GraphSpectrum

section CompleteSchemeEvaluation
namespace AssociationScheme
variable (X : Type*) [Fintype X] [DecidableEq X] [Nontrivial X]

/-- Multiplicities of the $1$-class complete scheme on $X$: $m_0 = 1$ and $m_1 = |X| - 1$. -/
theorem multiplicity_completeScheme :
    multiplicity (completeSchemeIdempotent X 0) = 1 ∧
    multiplicity (completeSchemeIdempotent X 1) = Fintype.card X - 1 := by
  have hE := isPrimitiveIdempotentBasis_completeSchemeIdempotent X
  have h0 : multiplicity (completeSchemeIdempotent X 0) = 1 := hE.multiplicity_j₀
  have hsum := hE.sum_multiplicity
  rw [Fin.sum_univ_two, h0] at hsum
  exact ⟨h0, by omega⟩

/-- First eigenmatrix of the $1$-class complete scheme on $X$:
$P = \begin{psmallmatrix} 1 & |X| - 1 \\ 1 & -1 \end{psmallmatrix}$. -/
theorem firstEigenmatrix_completeScheme :
    firstEigenmatrix (completeSchemeAdj X) (completeSchemeIdempotent X) 0 0 = 1 ∧
    firstEigenmatrix (completeSchemeAdj X) (completeSchemeIdempotent X) 0 1 =
      (Fintype.card X : ℂ) - 1 ∧
    firstEigenmatrix (completeSchemeAdj X) (completeSchemeIdempotent X) 1 0 = 1 ∧
    firstEigenmatrix (completeSchemeAdj X) (completeSchemeIdempotent X) 1 1 = -1 := by
  have hE := isPrimitiveIdempotentBasis_completeSchemeIdempotent X
  have hcard_ne : (Fintype.card X : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr inferInstance).ne'
  have hJJ : allOnes X ℂ * allOnes X ℂ = (Fintype.card X : ℂ) • allOnes X ℂ := by
    ext x y
    simp only [Matrix.mul_apply, Matrix.smul_apply, allOnes_apply, mul_one, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, smul_eq_mul]
  have hA1E0 : completeSchemeAdj X 1 * completeSchemeIdempotent X 0 =
      ((Fintype.card X : ℂ) - 1) • completeSchemeIdempotent X 0 := by
    rw [completeSchemeAdj_one, completeSchemeIdempotent_zero, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_smul, hJJ, smul_smul, sub_smul, one_smul]
    congr 1; ext x y; simp only [Matrix.smul_apply, smul_eq_mul, allOnes_apply, mul_one]
    field_simp [hcard_ne]
  have hA1E1 : completeSchemeAdj X 1 * completeSchemeIdempotent X 1 =
      (-1 : ℂ) • completeSchemeIdempotent X 1 := by
    have hJ : allOnes X ℂ * completeSchemeIdempotent X 1 = 0 := by
      rw [completeSchemeIdempotent_one, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul,
        hJJ, smul_smul, inv_mul_cancel₀ hcard_ne, one_smul, sub_self]
    rw [completeSchemeAdj_one, Matrix.sub_mul, Matrix.one_mul, hJ, zero_sub, neg_one_smul]
  refine ⟨hE.firstEigenmatrix_i₀ 0, ?_, hE.firstEigenmatrix_i₀ 1, ?_⟩
  · have hsub : (firstEigenmatrix (completeSchemeAdj X) (completeSchemeIdempotent X) 0 1 -
        ((Fintype.card X : ℂ) - 1)) • completeSchemeIdempotent X 0 = 0 := by
      rw [sub_smul, sub_eq_zero]; exact (hE.adj_mul_idempotent 1 0).symm.trans hA1E0
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (hE.ne_zero 0))
  · have hsub : (firstEigenmatrix (completeSchemeAdj X) (completeSchemeIdempotent X) 1 1 -
        (-1 : ℂ)) • completeSchemeIdempotent X 1 = 0 := by
      rw [sub_smul, sub_eq_zero]; exact (hE.adj_mul_idempotent 1 1).symm.trans hA1E1
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (hE.ne_zero 1))

/-- Second eigenmatrix of the $1$-class complete scheme on $X$:
$Q = \begin{psmallmatrix} 1 & |X| - 1 \\ 1 & -1 \end{psmallmatrix}$, showing that the complete
scheme is formally self-dual ($P = Q$). -/
theorem secondEigenmatrix_completeScheme :
    secondEigenmatrix (completeSchemeAdj X) (completeSchemeIdempotent X) =
      firstEigenmatrix (completeSchemeAdj X) (completeSchemeIdempotent X) := by
  have hE := isPrimitiveIdempotentBasis_completeSchemeIdempotent X
  obtain ⟨hm0, hm1⟩ := multiplicity_completeScheme X
  obtain ⟨h00, h01, h10, h11⟩ := firstEigenmatrix_completeScheme X
  have hk1 : (valency (completeSchemeAdj X) 1 : ℂ) = (Fintype.card X : ℂ) - 1 := by
    rw [← hE.firstEigenmatrix_j₀ 1, h01]
  have hk1_ne : (valency (completeSchemeAdj X) 1 : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr ((isSymmAssociationScheme_completeSchemeAdj X).1.valency_pos 1).ne'
  have hcard_ge : 1 ≤ Fintype.card X := Fintype.card_pos_iff.mpr inferInstance
  have hq00 : secondEigenmatrix (completeSchemeAdj X) (completeSchemeIdempotent X) 0 0 =
      firstEigenmatrix (completeSchemeAdj X) (completeSchemeIdempotent X) 0 0 := by
    rw [hE.secondEigenmatrix_i₀, hm0, h00, Nat.cast_one]
  have hq01 : secondEigenmatrix (completeSchemeAdj X) (completeSchemeIdempotent X) 0 1 =
      firstEigenmatrix (completeSchemeAdj X) (completeSchemeIdempotent X) 0 1 := by
    rw [hE.secondEigenmatrix_i₀, hm1, h01, Nat.cast_sub hcard_ge, Nat.cast_one]
  have hq10 : secondEigenmatrix (completeSchemeAdj X) (completeSchemeIdempotent X) 1 0 =
      firstEigenmatrix (completeSchemeAdj X) (completeSchemeIdempotent X) 1 0 := by
    rw [hE.secondEigenmatrix_j₀, h10]
  have hq11 : secondEigenmatrix (completeSchemeAdj X) (completeSchemeIdempotent X) 1 1 =
      firstEigenmatrix (completeSchemeAdj X) (completeSchemeIdempotent X) 1 1 := by
    have hrec := hE.reciprocity 1 1
    rw [h11, hm1, hk1, Nat.cast_sub hcard_ge, Nat.cast_one] at hrec
    rw [h11]
    exact mul_left_cancel₀ (hk1 ▸ hk1_ne) (by rw [← hrec]; simp [mul_comm])
  ext i j; fin_cases i <;> fin_cases j
  · exact hq00
  · exact hq01
  · exact hq10
  · exact hq11

end AssociationScheme
end CompleteSchemeEvaluation
