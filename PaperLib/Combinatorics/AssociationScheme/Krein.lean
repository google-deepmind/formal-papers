module

public import PaperLib.Combinatorics.AssociationScheme.Delsarte

import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Krein Parameters, Nonnegativity Conditions, Reindexing, and Numerical Self-Duality

This module develops the Hadamard-dual structure constants (Krein parameters) $q_{ij}^\ell$ of a
commutative association scheme $(A_r)_{r \in I}$ with primitive idempotent basis $(E_j)_{j \in J}$
on top of `PaperLib.Combinatorics.AssociationScheme.Delsarte`:

1. **Krein parameters and Hadamard closure**: `AssociationScheme.kreinParam`
   ($q_{ij}^\ell = |X|\,\mathrm{tr}(E_\ell)^{-1} \mathrm{tr}((E_i \odot E_j) E_\ell)$), the
   adjoint Hadamard orthogonality $A_r \odot A_s = \delta_{r, s} A_r$, Bose--Mesner closure under
   `Matrix.hadamard`, the expansion $E_i \odot E_j = |X|^{-1} \sum_\ell q_{ij}^\ell E_\ell$, and
   uniqueness of coefficients.
2. **Krein nonnegativity**: $q_{ij}^\ell = q_{ji}^\ell \in \mathbb{R}_{\ge 0}$ proved via Schur's
   product theorem (`Matrix.PosSemidef.hadamard`).
3. **Bannai--Ito formulas and identity laws**: explicit $Q$- and $P$-formulas for $q_{ij}^\ell$,
   the dual $Q$-formula for intersection numbers $p_{ij}^h$, symmetric reciprocity
   $m_\ell q_{ij}^\ell = m_j q_{i\ell}^j$, unit laws $q_{j_0, j}^\ell = \delta_{j, \ell}$, trace
   and total-sum identities $\sum_\ell q_{ij}^\ell m_\ell = m_i m_j$ and
   $\sum_{i, j} q_{ij}^\ell = |X|$, and symmetric diagonal formula
   $q_{ij}^{j_0} = \delta_{i, j} m_i$.
4. **Basis reindexing and numerical self-duality**: pointed reindexing invariance of eigenmatrices
   and Krein parameters (including permutation matrices $P' = T P$, $Q' = Q T^{-1}$),
   `IsAssociationScheme.IsPrimitiveIdempotentBasis.IsNumericallySelfDual`, and the implication
   from formal self-duality ($P = Q$) to numerical self-duality ($p_{ij}^h = q_{ij}^h$).
5. **Concrete witnesses**: Krein parameters and numerical self-duality on `completeSchemeAdj` and
   `cycleFourSchemeAdj`, plus a swapped-ordering counterexample on `cycleFourSchemeAdj`.

## Main declarations

* `AssociationScheme.kreinParam`: Krein parameter $q_{ij}^\ell \in \mathbb{C}$.
* `IsAssociationScheme.IsPrimitiveIdempotentBasis.hadamard_eq_smul_sum_kreinParam`,
  `IsAssociationScheme.IsPrimitiveIdempotentBasis.eq_kreinParam_of_hadamard_eq`,
  `AssociationScheme.kreinParam_comm`: Hadamard expansion and index symmetry.
* `IsAssociationScheme.IsPrimitiveIdempotentBasis.im_kreinParam_eq_zero`,
  `IsAssociationScheme.IsPrimitiveIdempotentBasis.re_kreinParam_nonneg`,
  `IsAssociationScheme.IsPrimitiveIdempotentBasis.kreinParam_eq_ofReal_re`: Krein nonnegativity.
* `IsAssociationScheme.IsPrimitiveIdempotentBasis.kreinParam_eq_sum_secondEigenmatrix`,
  `IsAssociationScheme.IsPrimitiveIdempotentBasis.kreinParam_eq_sum_firstEigenmatrix`,
  `IsAssociationScheme.IsPrimitiveIdempotentBasis.intersectionNumber_eq_sum_secondEigenmatrix`,
  `IsAssociationScheme.IsPrimitiveIdempotentBasis.multiplicity_mul_kreinParam_of_isSymm`,
  `IsAssociationScheme.IsPrimitiveIdempotentBasis.kreinParam_j₀_left`,
  `IsAssociationScheme.IsPrimitiveIdempotentBasis.kreinParam_j₀_right`,
  `IsAssociationScheme.IsPrimitiveIdempotentBasis.sum_multiplicity_mul_kreinParam`,
  `IsAssociationScheme.IsPrimitiveIdempotentBasis.sum_kreinParam`,
  `IsAssociationScheme.IsPrimitiveIdempotentBasis.kreinParam_j₀_upper_of_isSymm`:
  explicit formulas, reciprocity, and sum identities.
* `AssociationScheme.firstEigenmatrix_reindex`, `AssociationScheme.secondEigenmatrix_reindex`,
  `AssociationScheme.kreinParam_reindex`,
  `AssociationScheme.firstEigenmatrix_reindex_eq_permMatrix_mul`,
  `AssociationScheme.secondEigenmatrix_reindex_eq_mul_permMatrix_inv`: pointed reindexing laws.
* `IsAssociationScheme.IsPrimitiveIdempotentBasis.IsNumericallySelfDual`,
  `IsAssociationScheme.IsPrimitiveIdempotentBasis.IsFormallySelfDual.isNumericallySelfDual`:
  numerical self-duality and implication from formal self-duality.
* `AssociationScheme.kreinParam_completeScheme`,
  `AssociationScheme.isNumericallySelfDual_completeScheme`,
  `AssociationScheme.isNumericallySelfDual_cycleFourScheme`,
  `AssociationScheme.not_isNumericallySelfDual_cycleFourScheme_swap`: concrete scheme witnesses.

## References

* Kazumasa Nomura, Paul Terwilliger, *Formal self-duality and numerical self-duality for
  symmetric association schemes*, arXiv:2405.10491 (2024) (source licensed under CC0 1.0).
-/

@[expose] public section

open scoped Matrix
open AssociationScheme

section KreinDefAndReindex
namespace AssociationScheme

/-- The Krein parameter $q_{ij}^\ell = |X|\,\mathrm{tr}(E_\ell)^{-1}
\mathrm{tr}\bigl((E_i \odot E_j) E_\ell\bigr) \in \mathbb{C}$ associated with a family of
matrices $E : J \to \mathrm{Mat}_{X \times X}(\mathbb{C})$. -/
noncomputable def kreinParam {X J : Type*} [Fintype X] (E : J → Matrix X X ℂ)
    (i j l : J) : ℂ :=
  (Fintype.card X : ℂ) * (E l).trace⁻¹ * ((E i ⊙ E j) * E l).trace

/-- Definitional unfolding of `AssociationScheme.kreinParam`. -/
lemma kreinParam_def {X J : Type*} [Fintype X] (E : J → Matrix X X ℂ) (i j l : J) :
    kreinParam E i j l =
      (Fintype.card X : ℂ) * (E l).trace⁻¹ * ((E i ⊙ E j) * E l).trace := rfl

/-- Symmetry in the two lower indices: $q_{ij}^\ell = q_{ji}^\ell$. -/
lemma kreinParam_comm {X J : Type*} [Fintype X] (E : J → Matrix X X ℂ) (i j l : J) :
    kreinParam E i j l = kreinParam E j i l := by
  simp only [kreinParam_def, Matrix.hadamard_comm]

/-- Reindexing invariance of `AssociationScheme.kreinParam` along any map `e : K → J`. -/
@[simp, grind =] lemma kreinParam_reindex {X J K : Type*} [Fintype X]
    (E : J → Matrix X X ℂ) (e : K → J) (i j l : K) :
    kreinParam (E ∘ e) i j l = kreinParam E (e i) (e j) (e l) := rfl

/-- Reindexing entry formula for `firstEigenmatrix`: $(P')_{k, i} = P_{e(k), i}$. -/
@[simp, grind =] lemma firstEigenmatrix_reindex {X I J K : Type*} [Fintype X]
    (A : I → Matrix X X ℂ) (E : J → Matrix X X ℂ) (e : K → J) (k : K) (i : I) :
    firstEigenmatrix A (E ∘ e) k i = firstEigenmatrix A E (e k) i := rfl

/-- Reindexing entry formula for `secondEigenmatrix`: $(Q')_{i, k} = Q_{i, e(k)}$. -/
@[simp, grind =] lemma secondEigenmatrix_reindex {X I J K : Type*} [Fintype X]
    (A : I → Matrix X X ℂ) (E : J → Matrix X X ℂ) (e : K → J) (i : I) (k : K) :
    secondEigenmatrix A (E ∘ e) i k = secondEigenmatrix A E i (e k) := rfl

/-- Permutation-matrix law for the reindexed first eigenmatrix:
if $T_{a, b} = \delta_{\sigma(a), b}$, then $P' = T P$. -/
theorem firstEigenmatrix_reindex_eq_permMatrix_mul {X I J : Type*} [Fintype X]
    [Fintype J] [DecidableEq J] (A : I → Matrix X X ℂ) (E : J → Matrix X X ℂ)
    (σ : Equiv.Perm J) :
    firstEigenmatrix A (E ∘ σ) =
      (Matrix.of fun a b : J ↦ if σ a = b then (1 : ℂ) else 0) * firstEigenmatrix A E := by
  ext a i
  simp only [firstEigenmatrix_reindex, Matrix.mul_apply, Matrix.of_apply, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Permutation-matrix law for the reindexed second eigenmatrix:
if $T_{a, b} = \delta_{\sigma(a), b}$, then $Q' = Q T^{-1}$. -/
theorem secondEigenmatrix_reindex_eq_mul_permMatrix_inv {X I J : Type*} [Fintype X]
    [Fintype J] [DecidableEq J] (A : I → Matrix X X ℂ) (E : J → Matrix X X ℂ)
    (σ : Equiv.Perm J) :
    secondEigenmatrix A (E ∘ σ) =
      secondEigenmatrix A E * (Matrix.of fun a b : J ↦ if σ a = b then (1 : ℂ) else 0)⁻¹ := by
  let T : Matrix J J ℂ := Matrix.of fun a b ↦ if σ a = b then 1 else 0
  let Tinv : Matrix J J ℂ := Matrix.of fun a b ↦ if σ b = a then 1 else 0
  have hTTinv : T * Tinv = 1 := by
    ext a b
    simp only [T, Tinv, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ a)]
    · simp [σ.injective.eq_iff, eq_comm]
    · intro j _ hj; simp [Ne.symm hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hinv : T⁻¹ = Tinv := Matrix.inv_eq_right_inv hTTinv
  rw [show (Matrix.of fun a b : J ↦ if σ a = b then (1 : ℂ) else 0) = T from rfl, hinv]
  ext i b
  simp only [secondEigenmatrix_reindex, Tinv, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (σ b)]
  · simp
  · intro j _ hj; simp [Ne.symm hj]
  · intro h; exact absurd (Finset.mem_univ _) h

end AssociationScheme
end KreinDefAndReindex

section HadamardAndNonnegativity
variable {X I J : Type*} [Fintype X] [DecidableEq X] [Fintype I] [Fintype J] [DecidableEq J]
  {i₀ : I} {A : I → Matrix X X ℂ} {hA : IsAssociationScheme i₀ A} {j₀ : J} {E : J → Matrix X X ℂ}

namespace IsAssociationScheme

/-- Entrywise orthogonality of adjacency matrices: $A_r \odot A_s = \delta_{r, s} A_r$. -/
lemma hadamard_adj [DecidableEq I] (hA : IsAssociationScheme i₀ A) (r s : I) :
    A r ⊙ A s = if r = s then A r else 0 := by
  ext x y
  by_cases hrs : r = s
  · subst hrs
    rcases hA.isZeroOneMatrix r x y with h | h <;> simp [h]
  · simp only [hrs, ↓reduceIte, Matrix.hadamard_apply, Matrix.zero_apply]
    rcases hA.isZeroOneMatrix r x y with h0 | h1
    · simp [h0]
    · simp [apply_eq_zero_of_ne_of_sum_allOnes hA.isZeroOneMatrix hA.sum_eq_allOnes
        h1 (Ne.symm hrs)]

end IsAssociationScheme

namespace IsAssociationScheme.IsPrimitiveIdempotentBasis

/-- The Hadamard product $E_i \odot E_j$ of two primitive idempotents is an explicit linear
combination of the adjacency matrices $A_r$ via the second eigenmatrix $Q$. -/
lemma hadamard_eq_sum_secondEigenmatrix (hE : hA.IsPrimitiveIdempotentBasis j₀ E) (i j : J) :
    E i ⊙ E j = (((Fintype.card X : ℂ) ^ 2)⁻¹) •
      ∑ r, (secondEigenmatrix A E r i * secondEigenmatrix A E r j) • A r := by
  classical
  have hEi := hE.idempotent_eq_sum_secondEigenmatrix i
  have hEj := hE.idempotent_eq_sum_secondEigenmatrix j
  calc E i ⊙ E j
      = (((Fintype.card X : ℂ)⁻¹) • ∑ r, secondEigenmatrix A E r i • A r) ⊙
          (((Fintype.card X : ℂ)⁻¹) • ∑ s, secondEigenmatrix A E s j • A s) := by
          conv_lhs => rw [hEi, hEj]
    _ = ((Fintype.card X : ℂ)⁻¹ * (Fintype.card X : ℂ)⁻¹) •
          ((∑ r, secondEigenmatrix A E r i • A r) ⊙
            (∑ s, secondEigenmatrix A E s j • A s)) := by
          rw [Matrix.smul_hadamard, Matrix.hadamard_smul, smul_smul]
    _ = (((Fintype.card X : ℂ) ^ 2)⁻¹) •
          ∑ r, (secondEigenmatrix A E r i * secondEigenmatrix A E r j) • A r := by
          rw [show (Fintype.card X : ℂ)⁻¹ * (Fintype.card X : ℂ)⁻¹ =
              ((Fintype.card X : ℂ) ^ 2)⁻¹ by ring]
          congr 1
          ext x y
          simp only [Matrix.hadamard_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.mul_sum]
          have hpair : ∀ s : I,
              (secondEigenmatrix A E r i * A r x y) * (secondEigenmatrix A E s j * A s x y) =
                if r = s then
                  (secondEigenmatrix A E r i * secondEigenmatrix A E r j) * A r x y
                else 0 := fun s ↦ by
            have hadj := congr_fun (congr_fun (hA.hadamard_adj r s) x) y
            simp only [Matrix.hadamard_apply] at hadj
            by_cases hrs : r = s
            · subst hrs
              simp only [↓reduceIte] at hadj ⊢
              calc (secondEigenmatrix A E r i * A r x y) * (secondEigenmatrix A E r j * A r x y)
                  = (secondEigenmatrix A E r i * secondEigenmatrix A E r j) *
                      (A r x y * A r x y) := by ring
                _ = (secondEigenmatrix A E r i * secondEigenmatrix A E r j) * A r x y := by
                      rw [hadj]
            · simp only [hrs, ↓reduceIte, Matrix.zero_apply] at hadj ⊢
              calc (secondEigenmatrix A E r i * A r x y) * (secondEigenmatrix A E s j * A s x y)
                  = (secondEigenmatrix A E r i * secondEigenmatrix A E s j) *
                      (A r x y * A s x y) := by ring
                _ = 0 := by rw [hadj, mul_zero]
          simp_rw [hpair]
          simp

/-- The Bose--Mesner subspace is closed under the Hadamard product of primitive idempotents. -/
lemma hadamard_mem_boseMesner (hE : hA.IsPrimitiveIdempotentBasis j₀ E) (i j : J) :
    E i ⊙ E j ∈ hA.boseMesnerSubmodule := by
  rw [hE.hadamard_eq_sum_secondEigenmatrix i j]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun r _ ↦
    Submodule.smul_mem _ _ (hA.apply_mem_boseMesnerSubmodule r))

/-- Basis expansion of Hadamard products of primitive idempotents in terms of Krein parameters:
$E_i \odot E_j = |X|^{-1} \sum_{\ell \in J} q_{ij}^\ell E_\ell$. -/
theorem hadamard_eq_smul_sum_kreinParam (hE : hA.IsPrimitiveIdempotentBasis j₀ E) (i j : J) :
    E i ⊙ E j = ((Fintype.card X : ℂ)⁻¹) • ∑ l, kreinParam E i j l • E l := by
  have hcard_ne : (Fintype.card X : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr hA.nonempty_vertex).ne'
  have hmem : E i ⊙ E j ∈ Submodule.span ℂ (Set.range E) :=
    hE.span_eq.symm ▸ hE.hadamard_mem_boseMesner i j
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨c, hc⟩ := hmem
  have hc_eq : ∀ l : J, ((Fintype.card X : ℂ)⁻¹) * kreinParam E i j l = c l := fun l ↦ by
    have hmul : (E i ⊙ E j) * E l = c l • E l := by
      rw [← hc, Finset.sum_mul]; simp_rw [Matrix.smul_mul, hE.mul_eq]
      rw [Finset.sum_eq_single l (fun u _ hul ↦ by simp [hul]) (by simp)]; simp
    have htr := congr_arg Matrix.trace hmul
    rw [Matrix.trace_smul, smul_eq_mul] at htr
    rw [kreinParam_def, htr]
    have htne := hE.trace_ne_zero l
    field_simp [hcard_ne, htne]
  rw [← hc, Finset.smul_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [smul_smul, hc_eq l]

/-- Uniqueness of Krein parameters: any expansion $E_i \odot E_j = |X|^{-1} \sum_\ell q_\ell E_\ell$
forces $q_\ell = q_{ij}^\ell$. -/
theorem eq_kreinParam_of_hadamard_eq (hE : hA.IsPrimitiveIdempotentBasis j₀ E) {i j : J}
    {q : J → ℂ} (hq : E i ⊙ E j = ((Fintype.card X : ℂ)⁻¹) • ∑ l, q l • E l) (l : J) :
    q l = kreinParam E i j l := by
  have hcard_ne : (Fintype.card X : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr hA.nonempty_vertex).ne'
  have hdiff : ∑ u, (q u - kreinParam E i j u) • E u = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib, sub_eq_zero]
    exact smul_right_injective (Matrix X X ℂ) (inv_ne_zero hcard_ne)
      (hq.symm.trans (hE.hadamard_eq_smul_sum_kreinParam i j))
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hE.linearIndependent _ hdiff l)

open scoped ComplexOrder in
/-- Helper lemma extracting reality and nonnegativity of $q_{ij}^\ell$ via
`PosSemidef.hadamard`. -/
private lemma kreinParam_re_nonneg_and_im_zero (hE : hA.IsPrimitiveIdempotentBasis j₀ E)
    (i j l : J) : 0 ≤ (kreinParam E i j l).re ∧ (kreinParam E i j l).im = 0 := by
  have hpsd : (E i ⊙ E j).PosSemidef := (hE.posSemidef i).hadamard (hE.posSemidef j)
  have hex : ∃ y : X, (E l).mulVecLin (Pi.single y 1) ≠ 0 := by
    by_contra! hall
    refine hE.ne_zero l (Matrix.ext fun x y ↦ ?_)
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single] using congr_fun (hall y) x
  obtain ⟨y, hy⟩ := hex
  let u : X → ℂ := E l *ᵥ Pi.single y 1
  have hu_ne : u ≠ 0 := hy
  have hu_eig : ∀ r : J, E r *ᵥ u = if r = l then u else 0 := fun r ↦ by
    dsimp only [u]; rw [Matrix.mulVec_mulVec, hE.mul_eq r l]
    split_ifs with h
    · subst h; rfl
    · rw [Matrix.zero_mulVec]
  have hhad_u : (E i ⊙ E j) *ᵥ u = (((Fintype.card X : ℂ)⁻¹) * kreinParam E i j l) • u := by
    rw [hE.hadamard_eq_smul_sum_kreinParam i j, Matrix.smul_mulVec, Matrix.sum_mulVec]
    simp_rw [Matrix.smul_mulVec, hu_eig]
    rw [Finset.sum_eq_single l (fun r _ hr ↦ by simp [hr]) (by simp)]
    simp [smul_smul]
  have hquad : 0 ≤ star u ⬝ᵥ ((E i ⊙ E j) *ᵥ u) := hpsd.dotProduct_mulVec_nonneg u
  rw [hhad_u, dotProduct_smul, smul_eq_mul, mul_comm] at hquad
  set N : ℝ := ∑ x : X, ‖u x‖ ^ 2
  have hnorm_pos : 0 < N := by
    have hex_x : ∃ x : X, u x ≠ 0 := by
      by_contra! hall; exact hu_ne (funext hall)
    obtain ⟨x₀, hx₀⟩ := hex_x
    have hnonneg : ∀ x ∈ (Finset.univ : Finset X), 0 ≤ ‖u x‖ ^ 2 := fun x _ ↦ sq_nonneg _
    have hx₀_pos : 0 < ‖u x₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx₀)
    exact lt_of_lt_of_le hx₀_pos (Finset.single_le_sum hnonneg (Finset.mem_univ x₀))
  have hnorm_eq : star u ⬝ᵥ u = (N : ℂ) := by
    rw [dotProduct, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [Pi.star_apply, Complex.conj_mul']
  rw [hnorm_eq] at hquad
  have hcard_pos : (0 : ℝ) < Fintype.card X :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr hA.nonempty_vertex)
  have hquad_eq : ((N : ℂ) * (((Fintype.card X : ℂ)⁻¹) * kreinParam E i j l)) =
      (((N * (Fintype.card X : ℝ)⁻¹ : ℝ) : ℂ) * kreinParam E i j l) := by
    push_cast; ring
  rw [hquad_eq] at hquad
  obtain ⟨hre_mul, him_mul⟩ := Complex.nonneg_iff.mp hquad
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.mul_im, add_zero] at hre_mul him_mul
  have hc_pos : 0 < N * (Fintype.card X : ℝ)⁻¹ := mul_pos hnorm_pos (inv_pos.mpr hcard_pos)
  exact ⟨nonneg_of_mul_nonneg_right hre_mul hc_pos,
    (_root_.mul_eq_zero.mp him_mul.symm).resolve_left hc_pos.ne'⟩

/-- Every Krein parameter is real: $\mathrm{Im}(q_{ij}^\ell) = 0$. -/
lemma im_kreinParam_eq_zero (hE : hA.IsPrimitiveIdempotentBasis j₀ E) (i j l : J) :
    (kreinParam E i j l).im = 0 :=
  (hE.kreinParam_re_nonneg_and_im_zero i j l).2

/-- **Krein nonnegativity**: $\mathrm{Re}(q_{ij}^\ell) \ge 0$ for all $i, j, \ell \in J$. -/
theorem re_kreinParam_nonneg (hE : hA.IsPrimitiveIdempotentBasis j₀ E) (i j l : J) :
    0 ≤ (kreinParam E i j l).re :=
  (hE.kreinParam_re_nonneg_and_im_zero i j l).1

/-- Every Krein parameter equals the complex coercion of its real part. -/
lemma kreinParam_eq_ofReal_re (hE : hA.IsPrimitiveIdempotentBasis j₀ E) (i j l : J) :
    kreinParam E i j l = ((kreinParam E i j l).re : ℂ) :=
  Complex.ext rfl (hE.im_kreinParam_eq_zero i j l)

end IsAssociationScheme.IsPrimitiveIdempotentBasis
end HadamardAndNonnegativity

section FormulasAndIdentities
variable {X I J : Type*} [Fintype X] [DecidableEq X] [Fintype I] [Fintype J] [DecidableEq J]
  {i₀ : I} {A : I → Matrix X X ℂ} {hA : IsAssociationScheme i₀ A} {j₀ : J} {E : J → Matrix X X ℂ}

namespace IsAssociationScheme.IsPrimitiveIdempotentBasis

/-- **Bannai--Ito second-eigenmatrix formula for Krein parameters**:
$q_{ij}^\ell = \frac{1}{|X| m_\ell} \sum_{r \in I} k_r Q_{r, i} Q_{r, j} \overline{Q_{r, \ell}}$. -/
theorem kreinParam_eq_sum_secondEigenmatrix (hE : hA.IsPrimitiveIdempotentBasis j₀ E)
    (i j l : J) :
    kreinParam E i j l =
      (((Fintype.card X : ℂ) * (AssociationScheme.multiplicity (E l) : ℂ))⁻¹) *
        ∑ r, (valency A r : ℂ) * secondEigenmatrix A E r i * secondEigenmatrix A E r j *
          star (secondEigenmatrix A E r l) := by
  classical
  have hcard_ne : (Fintype.card X : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr hA.nonempty_vertex).ne'
  have hm_ne : (AssociationScheme.multiplicity (E l) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (hE.multiplicity_pos l).ne'
  have hEl_star : (E l)ᴴ = ((Fintype.card X : ℂ)⁻¹) •
      ∑ t, star (secondEigenmatrix A E t l) • (A t)ᴴ := by
    calc (E l)ᴴ
        = (((Fintype.card X : ℂ)⁻¹) • ∑ t, secondEigenmatrix A E t l • A t)ᴴ := by
          rw [← hE.idempotent_eq_sum_secondEigenmatrix l]
      _ = ((Fintype.card X : ℂ)⁻¹) • ∑ t, star (secondEigenmatrix A E t l) • (A t)ᴴ := by
          rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
          simp only [star_inv₀, Complex.star_def, Complex.conj_natCast, Matrix.conjTranspose_smul]
  have htr : ((E i ⊙ E j) * (E l)ᴴ).trace =
      (((Fintype.card X : ℂ) ^ 2)⁻¹) *
        ∑ r, (valency A r : ℂ) * secondEigenmatrix A E r i * secondEigenmatrix A E r j *
          star (secondEigenmatrix A E r l) := by
    rw [hE.hadamard_eq_sum_secondEigenmatrix i j, hEl_star, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Matrix.trace_smul, smul_eq_mul, Finset.sum_mul, Matrix.trace_sum]
    have hinner : ∀ r : I,
        (((secondEigenmatrix A E r i * secondEigenmatrix A E r j) • A r) *
          ∑ t, star (secondEigenmatrix A E t l) • (A t)ᴴ).trace =
          (Fintype.card X : ℂ) * ((valency A r : ℂ) * secondEigenmatrix A E r i *
            secondEigenmatrix A E r j * star (secondEigenmatrix A E r l)) := fun r ↦ by
      rw [Matrix.mul_sum, Matrix.trace_sum]
      simp_rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul,
        Matrix.trace_mul_comm (A r), hA.trace_conjTranspose_mul]
      rw [Finset.sum_eq_single r (fun t _ htr' ↦ by simp [htr']) (by simp)]
      simp only [↓reduceIte]; ring
    simp_rw [hinner, ← Finset.mul_sum]
    field_simp [hcard_ne]
  rw [kreinParam_def, hE.trace_eq_multiplicity l, ← (hE.isHermitian l).eq, htr]
  field_simp [hcard_ne, hm_ne]

/-- **Bannai--Ito first-eigenmatrix formula for Krein parameters**:
$q_{ij}^\ell = \frac{m_i m_j}{|X|} \sum_{r \in I} k_r^{-2}
\overline{P_{i, r}}\,\overline{P_{j, r}} P_{\ell, r}$. -/
theorem kreinParam_eq_sum_firstEigenmatrix (hE : hA.IsPrimitiveIdempotentBasis j₀ E)
    (i j l : J) :
    kreinParam E i j l =
      (((AssociationScheme.multiplicity (E i) * AssociationScheme.multiplicity (E j) : ℕ) : ℂ) /
        (Fintype.card X : ℂ)) *
        ∑ r, (((valency A r : ℂ) ^ 2)⁻¹) * star (firstEigenmatrix A E i r) *
          star (firstEigenmatrix A E j r) * firstEigenmatrix A E l r := by
  have hcard_ne : (Fintype.card X : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr hA.nonempty_vertex).ne'
  have hm_ne : (AssociationScheme.multiplicity (E l) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (hE.multiplicity_pos l).ne'
  have hQ_eq : ∀ (r : I) (u : J), secondEigenmatrix A E r u =
      ((valency A r : ℂ)⁻¹) * (star (firstEigenmatrix A E u r) *
        (AssociationScheme.multiplicity (E u) : ℂ)) := fun r u ↦ by
    have hk_ne : (valency A r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hA.valency_pos r).ne'
    rw [hE.reciprocity r u, ← mul_assoc, inv_mul_cancel₀ hk_ne, one_mul]
  have hQs_eq : ∀ r : I, star (secondEigenmatrix A E r l) =
      ((valency A r : ℂ)⁻¹) * (firstEigenmatrix A E l r *
        (AssociationScheme.multiplicity (E l) : ℂ)) := fun r ↦ by
    have h := congr_arg star (hQ_eq r l)
    simpa [star_inv₀, Complex.star_def] using h
  rw [hE.kreinParam_eq_sum_secondEigenmatrix i j l]
  have hterm : ∀ r : I, (valency A r : ℂ) * secondEigenmatrix A E r i * secondEigenmatrix A E r j *
      star (secondEigenmatrix A E r l) =
      ((AssociationScheme.multiplicity (E i) : ℂ) * (AssociationScheme.multiplicity (E j) : ℂ) *
        (AssociationScheme.multiplicity (E l) : ℂ)) *
        ((((valency A r : ℂ) ^ 2)⁻¹) * star (firstEigenmatrix A E i r) *
          star (firstEigenmatrix A E j r) * firstEigenmatrix A E l r) := fun r ↦ by
    have hk_ne : (valency A r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hA.valency_pos r).ne'
    rw [hQ_eq r i, hQ_eq r j, hQs_eq r]
    field_simp [hk_ne]
  simp_rw [hterm, ← Finset.mul_sum, Nat.cast_mul]
  field_simp [hcard_ne, hm_ne]

/-- For a symmetric association scheme, Krein parameters express cleanly in terms of $P$ without
conjugation:
$q_{ij}^\ell = \frac{m_i m_j}{|X|} \sum_{r \in I} k_r^{-2} P_{i, r} P_{j, r} P_{\ell, r}$. -/
theorem kreinParam_eq_sum_firstEigenmatrix_of_isSymm (hsym : IsSymmAssociationScheme i₀ A)
    (hE : hsym.1.IsPrimitiveIdempotentBasis j₀ E) (i j l : J) :
    kreinParam E i j l =
      (((AssociationScheme.multiplicity (E i) * AssociationScheme.multiplicity (E j) : ℕ) : ℂ) /
        (Fintype.card X : ℂ)) *
        ∑ r, (((valency A r : ℂ) ^ 2)⁻¹) * firstEigenmatrix A E i r *
          firstEigenmatrix A E j r * firstEigenmatrix A E l r := by
  rw [hE.kreinParam_eq_sum_firstEigenmatrix]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hsi : star (firstEigenmatrix A E i r) = firstEigenmatrix A E i r :=
    Complex.conj_eq_iff_im.mpr (im_firstEigenmatrix_eq_zero_of_isSymm hsym hE i r)
  have hsj : star (firstEigenmatrix A E j r) = firstEigenmatrix A E j r :=
    Complex.conj_eq_iff_im.mpr (im_firstEigenmatrix_eq_zero_of_isSymm hsym hE j r)
  rw [hsi, hsj]

/-- **Dual eigenmatrix formula for intersection numbers**:
$p_{ij}^h = \frac{k_i k_j}{|X|} \sum_{r \in J} m_r^{-2} Q_{i, r} Q_{j, r} \overline{Q_{h, r}}$. -/
theorem intersectionNumber_eq_sum_secondEigenmatrix
    (hE : hA.IsPrimitiveIdempotentBasis j₀ E) (i j h : I) :
    (intersectionNumber A i j h : ℂ) =
      (((valency A i * valency A j : ℕ) : ℂ) / (Fintype.card X : ℂ)) *
        ∑ r, (((AssociationScheme.multiplicity (E r) : ℂ) ^ 2)⁻¹) *
          secondEigenmatrix A E i r * secondEigenmatrix A E j r *
            star (secondEigenmatrix A E h r) := by
  classical
  have hcard_ne : (Fintype.card X : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr hA.nonempty_vertex).ne'
  have hk_ne : (valency A h : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hA.valency_pos h).ne'
  have hmul_E : A i * A j = ∑ r, (firstEigenmatrix A E r i * firstEigenmatrix A E r j) • E r := by
    calc A i * A j
        = (∑ r, firstEigenmatrix A E r i • E r) * (∑ s, firstEigenmatrix A E s j • E s) := by
          conv_lhs => rw [hE.adj_eq_sum_firstEigenmatrix i, hE.adj_eq_sum_firstEigenmatrix j]
      _ = ∑ r, (firstEigenmatrix A E r i * firstEigenmatrix A E r j) • E r := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.mul_sum]; simp_rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hE.mul_eq]
          rw [Finset.sum_eq_single r (fun s _ hrs ↦ by simp [Ne.symm hrs]) (by simp)]; simp
  have htr_L : ((A h)ᴴ * (A i * A j)).trace =
      (Fintype.card X : ℂ) * (valency A h : ℂ) * (intersectionNumber A i j h : ℂ) := by
    rw [hA.mul_eq_sum_intersectionNumber i j, Matrix.mul_sum, Matrix.trace_sum]
    simp_rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, hA.trace_conjTranspose_mul]
    rw [Finset.sum_eq_single h (fun r _ hr ↦ by simp [Ne.symm hr]) (by simp)]
    simp only [↓reduceIte]; ring
  have htr_R : ((A h)ᴴ * (A i * A j)).trace =
      ∑ r, firstEigenmatrix A E r i * firstEigenmatrix A E r j *
        ((valency A h : ℂ) * secondEigenmatrix A E h r) := by
    rw [hmul_E, Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, secondEigenmatrix_apply]
    field_simp [hk_ne]
  have hP_eq : ∀ (r : J) (u : I), firstEigenmatrix A E r u =
      ((AssociationScheme.multiplicity (E r) : ℂ)⁻¹) *
        (valency A u : ℂ) * star (secondEigenmatrix A E u r) := fun r u ↦ by
    have hm_ne : (AssociationScheme.multiplicity (E r) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (hE.multiplicity_pos r).ne'
    have hrec := congr_arg star (hE.reciprocity u r)
    have hrec' : firstEigenmatrix A E r u * (AssociationScheme.multiplicity (E r) : ℂ) =
        (valency A u : ℂ) * star (secondEigenmatrix A E u r) := by
      simpa [star_mul', star_natCast, mul_comm] using hrec
    exact (eq_mul_inv_iff_mul_eq₀ hm_ne).mpr hrec' |>.trans (by ring)
  have hmain : (intersectionNumber A i j h : ℂ) =
      (((valency A i * valency A j : ℕ) : ℂ) / (Fintype.card X : ℂ)) *
        ∑ r, (((AssociationScheme.multiplicity (E r) : ℂ) ^ 2)⁻¹) *
          star (secondEigenmatrix A E i r) * star (secondEigenmatrix A E j r) *
            secondEigenmatrix A E h r := by
    have heq := htr_L.symm.trans htr_R
    have hterm : ∀ r : J, firstEigenmatrix A E r i * firstEigenmatrix A E r j *
        ((valency A h : ℂ) * secondEigenmatrix A E h r) =
        ((valency A h : ℂ) * (valency A i : ℂ) * (valency A j : ℂ)) *
          ((((AssociationScheme.multiplicity (E r) : ℂ) ^ 2)⁻¹) *
            star (secondEigenmatrix A E i r) * star (secondEigenmatrix A E j r) *
              secondEigenmatrix A E h r) := fun r ↦ by
      have hm_ne : (AssociationScheme.multiplicity (E r) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (hE.multiplicity_pos r).ne'
      rw [hP_eq r i, hP_eq r j]; field_simp [hm_ne]
    simp_rw [hterm, ← Finset.mul_sum] at heq
    set S : ℂ := ∑ r, (((AssociationScheme.multiplicity (E r) : ℂ) ^ 2)⁻¹) *
      star (secondEigenmatrix A E i r) * star (secondEigenmatrix A E j r) *
        secondEigenmatrix A E h r
    rw [Nat.cast_mul]
    field_simp [hcard_ne]
    exact mul_left_cancel₀ hk_ne (by linear_combination heq)
  have hconj := congr_arg star hmain
  simpa [Complex.star_def, Nat.cast_mul, mul_assoc] using hconj

/-- For a symmetric association scheme, the dual $Q$-formula for intersection numbers holds
without conjugation:
$p_{ij}^h = \frac{k_i k_j}{|X|} \sum_{r \in J} m_r^{-2} Q_{i, r} Q_{j, r} Q_{h, r}$. -/
theorem intersectionNumber_eq_sum_secondEigenmatrix_of_isSymm
    (hsym : IsSymmAssociationScheme i₀ A) (hE : hsym.1.IsPrimitiveIdempotentBasis j₀ E)
    (i j h : I) :
    (intersectionNumber A i j h : ℂ) =
      (((valency A i * valency A j : ℕ) : ℂ) / (Fintype.card X : ℂ)) *
        ∑ r, (((AssociationScheme.multiplicity (E r) : ℂ) ^ 2)⁻¹) *
          secondEigenmatrix A E i r * secondEigenmatrix A E j r * secondEigenmatrix A E h r := by
  rw [hE.intersectionNumber_eq_sum_secondEigenmatrix]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hs : star (secondEigenmatrix A E h r) = secondEigenmatrix A E h r := by
    simpa [Complex.star_def] using
      Complex.conj_eq_iff_im.mpr (im_secondEigenmatrix_eq_zero_of_isSymm hsym hE h r)
  rw [hs]

/-- Symmetric reciprocity for Krein parameters: $m_\ell q_{ij}^\ell = m_j q_{i\ell}^j$. -/
theorem multiplicity_mul_kreinParam_of_isSymm (hsym : IsSymmAssociationScheme i₀ A)
    (hE : hsym.1.IsPrimitiveIdempotentBasis j₀ E) (i j l : J) :
    (AssociationScheme.multiplicity (E l) : ℂ) * kreinParam E i j l =
      (AssociationScheme.multiplicity (E j) : ℂ) * kreinParam E i l j := by
  rw [hE.kreinParam_eq_sum_firstEigenmatrix_of_isSymm hsym i j l,
    hE.kreinParam_eq_sum_firstEigenmatrix_of_isSymm hsym i l j]
  simp only [Nat.cast_mul]
  have hsum : ∑ r : I, (((valency A r : ℂ) ^ 2)⁻¹) * firstEigenmatrix A E i r *
      firstEigenmatrix A E j r * firstEigenmatrix A E l r =
      ∑ r : I, (((valency A r : ℂ) ^ 2)⁻¹) * firstEigenmatrix A E i r *
        firstEigenmatrix A E l r * firstEigenmatrix A E j r :=
    Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hsum]; ring

/-- Left identity law for Krein parameters: $q_{j_0, j}^\ell = \delta_{j, \ell}$. -/
lemma kreinParam_j₀_left (hE : hA.IsPrimitiveIdempotentBasis j₀ E) (j l : J) :
    kreinParam E j₀ j l = if j = l then 1 else 0 := by
  have hcard_ne : (Fintype.card X : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr hA.nonempty_vertex).ne'
  have hhad : E j₀ ⊙ E j = ((Fintype.card X : ℂ)⁻¹) • E j := by
    ext x y; simp [hE.apply_j₀, Matrix.hadamard_apply]
  have heq : E j₀ ⊙ E j = ((Fintype.card X : ℂ)⁻¹) •
      ∑ u, (if j = u then (1 : ℂ) else 0) • E u := by
    rw [hhad, Finset.sum_eq_single j (fun u _ huj ↦ by simp [Ne.symm huj]) (by simp)]
    simp
  exact (hE.eq_kreinParam_of_hadamard_eq heq l).symm

/-- Right identity law for Krein parameters: $q_{i, j_0}^\ell = \delta_{i, \ell}$. -/
lemma kreinParam_j₀_right (hE : hA.IsPrimitiveIdempotentBasis j₀ E) (i l : J) :
    kreinParam E i j₀ l = if i = l then 1 else 0 := by
  rw [kreinParam_comm]; exact hE.kreinParam_j₀_left i l

/-- Trace sum law for Krein parameters: $\sum_\ell q_{ij}^\ell m_\ell = m_i m_j$. -/
theorem sum_multiplicity_mul_kreinParam (hE : hA.IsPrimitiveIdempotentBasis j₀ E) (i j : J) :
    ∑ l, kreinParam E i j l * (AssociationScheme.multiplicity (E l) : ℂ) =
      (AssociationScheme.multiplicity (E i) * AssociationScheme.multiplicity (E j) : ℕ) := by
  classical
  have hcard_ne : (Fintype.card X : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr hA.nonempty_vertex).ne'
  have hdiag : ∀ (s : J) (x : X), E s x x =
      ((Fintype.card X : ℂ)⁻¹) * (AssociationScheme.multiplicity (E s) : ℂ) := fun s x ↦ by
    have hE_sum := congr_fun (congr_fun (hE.idempotent_eq_sum_secondEigenmatrix s) x) x
    simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul] at hE_sum
    rw [Finset.sum_eq_single i₀ (fun r _ hr ↦ by simp [hA.diag_apply_eq r x, hr]) (by simp)]
      at hE_sum
    rw [hA.diag_apply_eq i₀ x, hE.secondEigenmatrix_i₀ s] at hE_sum
    simpa using hE_sum
  have htr_lhs : (E i ⊙ E j).trace = ((Fintype.card X : ℂ)⁻¹) *
      ((AssociationScheme.multiplicity (E i) : ℂ) *
        (AssociationScheme.multiplicity (E j) : ℂ)) := by
    rw [Matrix.trace]
    simp_rw [Matrix.diag_apply, Matrix.hadamard_apply, hdiag, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    field_simp [hcard_ne]
  have htr_rhs : (E i ⊙ E j).trace = ((Fintype.card X : ℂ)⁻¹) *
      ∑ l, kreinParam E i j l * (AssociationScheme.multiplicity (E l) : ℂ) := by
    conv_lhs => rw [hE.hadamard_eq_smul_sum_kreinParam i j]
    rw [Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
    simp_rw [Matrix.trace_smul, smul_eq_mul, hE.trace_eq_multiplicity]
  rw [Nat.cast_mul]
  exact mul_left_cancel₀ (inv_ne_zero hcard_ne) (htr_rhs.symm.trans htr_lhs)

/-- Total column-row sum of Krein parameters: $\sum_{i, j \in J} q_{ij}^\ell = |X|$. -/
theorem sum_kreinParam (hE : hA.IsPrimitiveIdempotentBasis j₀ E) (l : J) :
    ∑ i, ∑ j, kreinParam E i j l = (Fintype.card X : ℂ) := by
  have hcard_ne : (Fintype.card X : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr hA.nonempty_vertex).ne'
  have h1 : (1 : Matrix X X ℂ) ⊙ (1 : Matrix X X ℂ) = 1 := by
    ext x y; by_cases hxy : x = y <;> simp [Matrix.hadamard_apply, Matrix.one_apply, hxy]
  have hexp : (1 : Matrix X X ℂ) = ((Fintype.card X : ℂ)⁻¹) •
      ∑ l, (∑ i, ∑ j, kreinParam E i j l) • E l := by
    calc (1 : Matrix X X ℂ) = (1 : Matrix X X ℂ) ⊙ (1 : Matrix X X ℂ) := h1.symm
      _ = (∑ i, E i) ⊙ (∑ j, E j) := by rw [hE.sum_eq_one]
      _ = ∑ i, ∑ j, E i ⊙ E j := by
          ext x y
          simp only [Matrix.hadamard_apply, Matrix.sum_apply, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_comm
      _ = ((Fintype.card X : ℂ)⁻¹) • ∑ i, ∑ j, ∑ l, kreinParam E i j l • E l := by
          simp_rw [hE.hadamard_eq_smul_sum_kreinParam, ← Finset.smul_sum]
      _ = ((Fintype.card X : ℂ)⁻¹) • ∑ l, (∑ i, ∑ j, kreinParam E i j l) • E l := by
          congr 1
          have hswap : ∀ i : J,
              ∑ j : J, ∑ u : J, kreinParam E i j u • E u =
                ∑ u : J, ∑ j : J, kreinParam E i j u • E u := fun _ ↦ Finset.sum_comm
          simp_rw [hswap]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          simp_rw [← Finset.sum_smul]
  have hdiff : ∑ u, ((∑ i, ∑ j, kreinParam E i j u) - (Fintype.card X : ℂ)) • E u = 0 := by
    simp_rw [sub_smul]
    rw [Finset.sum_sub_distrib, sub_eq_zero, ← Finset.smul_sum, hE.sum_eq_one]
    have hsm := congr_arg ((Fintype.card X : ℂ) • ·) hexp
    rw [smul_smul, mul_inv_cancel₀ hcard_ne, one_smul] at hsm
    exact hsm.symm
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hE.linearIndependent _ hdiff l)

/-- Symmetric diagonal Krein parameter identity: $q_{ij}^{j_0} = \delta_{i, j} m_j$. -/
theorem kreinParam_j₀_upper_of_isSymm (hsym : IsSymmAssociationScheme i₀ A)
    (hE : hsym.1.IsPrimitiveIdempotentBasis j₀ E) (i j : J) :
    kreinParam E i j j₀ = if i = j then (AssociationScheme.multiplicity (E j) : ℂ) else 0 := by
  have hcard_ne : (Fintype.card X : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr hsym.1.nonempty_vertex).ne'
  have hm_i : (AssociationScheme.multiplicity (E i) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (hE.multiplicity_pos i).ne'
  rw [hE.kreinParam_eq_sum_firstEigenmatrix_of_isSymm hsym i j j₀]
  have hterm : ∀ r : I, (((valency A r : ℂ) ^ 2)⁻¹) * firstEigenmatrix A E i r *
      firstEigenmatrix A E j r * firstEigenmatrix A E j₀ r =
      ((valency A r : ℂ)⁻¹) * firstEigenmatrix A E j r * firstEigenmatrix A E i r := fun r ↦ by
    have hk_ne : (valency A r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hsym.1.valency_pos r).ne'
    rw [hE.firstEigenmatrix_j₀ r]; field_simp [hk_ne]
  simp_rw [hterm]
  have hrow := hE.row_orthogonality i j
  have hsi : ∀ r : I, star (firstEigenmatrix A E i r) = firstEigenmatrix A E i r := fun r ↦
    Complex.conj_eq_iff_im.mpr (im_firstEigenmatrix_eq_zero_of_isSymm hsym hE i r)
  simp_rw [hsi] at hrow
  have hsum : ∑ r : I, ((valency A r : ℂ)⁻¹) * firstEigenmatrix A E j r * firstEigenmatrix A E i r =
      if i = j then (Fintype.card X : ℂ) / (AssociationScheme.multiplicity (E i) : ℂ)
      else 0 := by
    apply mul_left_cancel₀ hm_i
    rw [hrow]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; field_simp [hm_i]
    · simp [hij]
  rw [hsum, Nat.cast_mul]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]; field_simp [hcard_ne, hm_i]
  · simp [hij]

/-- In a symmetric scheme, multiplicities equal diagonal Krein parameters:
$m_i = q_{i, i}^{j_0}$. -/
lemma kreinParam_j₀_self_of_isSymm (hsym : IsSymmAssociationScheme i₀ A)
    (hE : hsym.1.IsPrimitiveIdempotentBasis j₀ E) (i : J) :
    kreinParam E i i j₀ = (AssociationScheme.multiplicity (E i) : ℂ) := by
  simp [hE.kreinParam_j₀_upper_of_isSymm hsym i i]

end IsAssociationScheme.IsPrimitiveIdempotentBasis
end FormulasAndIdentities

section NumericalSelfDuality
variable {X I : Type*} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
  {i₀ : I} {A : I → Matrix X X ℂ} {hA : IsAssociationScheme i₀ A} {E : I → Matrix X X ℂ}

namespace IsAssociationScheme.IsPrimitiveIdempotentBasis

/-- A primitive idempotent basis $(E_i)_{i \in I}$ (with distinguished index $i_0$) is
*numerically self-dual* if all intersection numbers equal the corresponding Krein parameters:
$p_{ij}^h = q_{ij}^h$ for all $h, i, j \in I$. -/
def IsNumericallySelfDual {E : I → Matrix X X ℂ}
    (_hE : hA.IsPrimitiveIdempotentBasis i₀ E) : Prop :=
  ∀ h i j : I, (intersectionNumber A i j h : ℂ) = kreinParam E i j h

/-- Unfolding characterization of `IsNumericallySelfDual`. -/
@[simp, grind =] lemma isNumericallySelfDual_iff {E : I → Matrix X X ℂ}
    (hE : hA.IsPrimitiveIdempotentBasis i₀ E) :
    hE.IsNumericallySelfDual ↔
      ∀ h i j : I, (intersectionNumber A i j h : ℂ) = kreinParam E i j h := Iff.rfl

/-- Real-valued characterization of `IsNumericallySelfDual`. -/
lemma isNumericallySelfDual_iff_re {E : I → Matrix X X ℂ}
    (hE : hA.IsPrimitiveIdempotentBasis i₀ E) :
    hE.IsNumericallySelfDual ↔
      ∀ h i j : I, (intersectionNumber A i j h : ℝ) = (kreinParam E i j h).re := by
  refine forall_congr' fun h ↦ forall_congr' fun i ↦ forall_congr' fun j ↦ ?_
  rw [hE.kreinParam_eq_ofReal_re i j h]
  exact ⟨fun hz ↦ by exact_mod_cast hz, fun hr ↦ by exact_mod_cast hr⟩

namespace IsNumericallySelfDual

/-- In a numerically self-dual scheme, multiplicities equal valencies: $m_i = k_i$. -/
lemma multiplicity_eq_valency {E : I → Matrix X X ℂ}
    {hE : hA.IsPrimitiveIdempotentBasis i₀ E} (hsym : IsSymmAssociationScheme i₀ A)
    (hnsd : hE.IsNumericallySelfDual) (i : I) :
    AssociationScheme.multiplicity (E i) = valency A i := by
  have h := hnsd i₀ i i
  have ht := hA.transposeIndex_eq_self_of_isSymm (hsym.isSymm i)
  have hv := hA.valency_eq_intersectionNumber i
  rw [ht] at hv
  rw [hE.kreinParam_j₀_self_of_isSymm hsym, ← hv] at h
  exact (Nat.cast_injective h).symm

end IsNumericallySelfDual

/-- **Formal self-duality implies numerical self-duality**: if $P = Q$, then
$p_{ij}^h = q_{ij}^h$ for all $h, i, j \in I$. -/
theorem IsFormallySelfDual.isNumericallySelfDual {E : I → Matrix X X ℂ}
    {hE : hA.IsPrimitiveIdempotentBasis i₀ E} (hsd : hE.IsFormallySelfDual) :
    hE.IsNumericallySelfDual := by
  intro h i j
  have hp := congr_arg star (hE.intersectionNumber_eq_sum_secondEigenmatrix i j h)
  have hPeqQ : secondEigenmatrix A E = firstEigenmatrix A E :=
    (hE.isFormallySelfDual_iff.mp hsd).symm
  have hm : ∀ r : I, (AssociationScheme.multiplicity (E r) : ℂ) = (valency A r : ℂ) := fun r ↦ by
    rw [hsd.multiplicity_eq_valency r]
  simp only [star_mul', star_div₀, star_inv₀, star_pow, star_sum, star_natCast, star_star,
    Nat.cast_mul, hPeqQ] at hp
  rw [hp, hE.kreinParam_eq_sum_firstEigenmatrix i j h]
  simp only [hm, Nat.cast_mul]

end IsAssociationScheme.IsPrimitiveIdempotentBasis
end NumericalSelfDuality

section ConcreteWitnesses
namespace AssociationScheme

/-- Explicit Krein parameters $q_{1, 1}^1 = |X| - 2$ for the $1$-class complete scheme on $X$. -/
theorem kreinParam_completeScheme (X : Type*) [Fintype X] [DecidableEq X] [Nontrivial X] :
    kreinParam (completeSchemeIdempotent X) 1 1 1 = (Fintype.card X : ℂ) - 2 := by
  have hsym := isSymmAssociationScheme_completeSchemeAdj X
  have hsd := isFormallySelfDual_completeScheme X
  have h := hsd.isNumericallySelfDual 1 1 1
  have h11 : completeSchemeAdj X 1 * completeSchemeAdj X 1 =
      ∑ k : Fin 2, (![((Fintype.card X : ℂ) - 1), (Fintype.card X : ℂ) - 2] k) •
        completeSchemeAdj X k := by
    ext x y
    have hm : (allOnes X ℂ * allOnes X ℂ) x y = Fintype.card X := by simp [Matrix.mul_apply]
    simp only [Fin.sum_univ_two, Fin.isValue, completeSchemeAdj_zero,
      completeSchemeAdj_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.sub_mul,
      Matrix.mul_sub, mul_one, one_mul, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      hm, allOnes_apply, smul_eq_mul]
    ring
  have hp := (hsym.1.eq_intersectionNumber_of_mul_eq_sum h11 1).symm
  simpa using h.symm.trans hp

/-- `completeSchemeIdempotent X` is numerically self-dual on any nontrivial finite set $X$. -/
theorem isNumericallySelfDual_completeScheme (X : Type*) [Fintype X] [DecidableEq X]
    [Nontrivial X] :
    (isPrimitiveIdempotentBasis_completeSchemeIdempotent X).IsNumericallySelfDual :=
  (isFormallySelfDual_completeScheme X).isNumericallySelfDual

/-- `cycleFourSchemeIdempotent` is numerically self-dual. -/
theorem isNumericallySelfDual_cycleFourScheme :
    isPrimitiveIdempotentBasis_cycleFourSchemeIdempotent.IsNumericallySelfDual :=
  isFormallySelfDual_cycleFourScheme.isNumericallySelfDual

/-- Sharpness witness: swapping the two non-trivial primitive idempotents of the $2$-class
Hamming scheme $H(2, 2)$ breaks numerical self-duality since $m'_1 = 1 \ne 2 = k_1$. -/
theorem not_isNumericallySelfDual_cycleFourScheme_swap :
    ¬ (isPrimitiveIdempotentBasis_cycleFourSchemeIdempotent.reindex (k₀ := 0)
        (Equiv.swap (1 : Fin 3) 2) (by decide)).IsNumericallySelfDual := by
  intro hnsd
  have hS := isSymmAssociationScheme_cycleFourSchemeAdj
  have hm := hnsd.multiplicity_eq_valency hS 1
  have hm1 : AssociationScheme.multiplicity ((cycleFourSchemeIdempotent ∘
      Equiv.swap (1 : Fin 3) 2) 1) = 1 := by
    rw [Function.comp_apply, Equiv.swap_apply_left]
    apply Nat.cast_injective (R := ℂ)
    rw [← isPrimitiveIdempotentBasis_cycleFourSchemeIdempotent.trace_eq_multiplicity 2,
      cycleFourSchemeIdempotent_two, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_sub]
    have htr : ∀ i : Fin 3, (cycleFourSchemeAdj i).trace = if i = 0 then 4 else 0 := fun i ↦ by
      simpa using hS.1.trace_eq i
    rw [htr 0, htr 1, htr 2]
    norm_num
  have hk1 : valency cycleFourSchemeAdj 1 = 2 := by
    have hP1 := firstEigenmatrix_cycleFourScheme.2.1
    have hval := isPrimitiveIdempotentBasis_cycleFourSchemeIdempotent.firstEigenmatrix_j₀ 1
    exact Nat.cast_injective (R := ℂ) (hval.symm.trans hP1)
  omega

end AssociationScheme
end ConcreteWitnesses
