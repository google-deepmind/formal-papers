module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Zero

/-!
# Eigenvalue Multiplicity Inequalities and Real-vs-Complex Root Accounting

This module establishes geometric-versus-algebraic eigenvalue multiplicity inequalities for square
matrices over arbitrary fields, together with complexification root-counting identities and a
concrete `2 × 2` real rotation witness, all proved under standard Lean axioms:

1. **Geometric vs. algebraic multiplicity over arbitrary fields**:
   for `A : Matrix (Fin m) (Fin m) K` over a field `K` and `μ : K`, the geometric multiplicity
   `Module.finrank K (Module.End.eigenspace A.mulVecLin μ)` is bounded above by the algebraic
   multiplicity `A.charpoly.rootMultiplicity μ`
   (`PaperLib.Matrix.finrank_eigenspace_le_rootMultiplicity`). Summing over any `S : Finset K`
   bounds the total geometric multiplicity by the sum of root multiplicities
   (`PaperLib.Matrix.sum_finrank_eigenspace_le_sum_rootMultiplicity`) and by the total root
   count `A.charpoly.roots.card` (`PaperLib.Matrix.sum_rootMultiplicity_le_card_roots`,
   `PaperLib.Matrix.sum_rootMultiplicity_le_card_roots_of_subset`,
   `PaperLib.Matrix.sum_finrank_eigenspace_le_count_roots`,
   `PaperLib.Matrix.sum_finrank_eigenspace_le_count_roots_of_subset`,
   `PaperLib.Matrix.sum_finrank_eigenspace_le_dim`).
2. **Real-vs-complex characteristic polynomial root accounting**:
   for `B : Matrix (Fin m) (Fin m) ℝ`, complexification commutes with `charpoly`
   (`PaperLib.Matrix.charpoly_map_complex`), yields `m` complex roots counted with multiplicity
   (`PaperLib.Matrix.card_roots_charpoly_complex`), preserves multiplicities of real scalars
   (`PaperLib.Matrix.rootMultiplicity_charpoly_complex_ofReal`), and is invariant under complex
   conjugation (`PaperLib.Matrix.rootMultiplicity_charpoly_complex_conj`). Consequently, non-real
   roots occur in conjugate pairs (`PaperLib.Matrix.card_nonreal_roots_charpoly_eq_two_mul`,
   `PaperLib.Matrix.even_card_nonreal_roots_charpoly`), real and non-real root counts sum to `m`
   (`PaperLib.Matrix.card_real_roots_add_nonreal_roots_charpoly`), and invertible real matrices
   have no zero eigenvalue (`PaperLib.Matrix.card_neg_roots_add_pos_roots_charpoly_of_isUnit`).
3. **Concrete `Fin 2` rotation witness**:
   the quarter-turn matrix `!![(0 : ℝ), -1; 1, 0]` has characteristic polynomial `X ^ 2 + 1`
   (`PaperLib.Matrix.charpoly_fin_two_rotation`), complex roots `{Complex.I, -Complex.I}`
   (`PaperLib.Matrix.roots_charpoly_complex_fin_two_rotation`), `2` non-real roots
   (`PaperLib.Matrix.card_nonreal_roots_charpoly_fin_two_rotation`), and `0` real roots
   (`PaperLib.Matrix.card_real_roots_charpoly_fin_two_rotation`).

## Main results

- `PaperLib.Matrix.finrank_eigenspace_le_rootMultiplicity`
- `PaperLib.Matrix.sum_finrank_eigenspace_le_sum_rootMultiplicity`
- `PaperLib.Matrix.sum_rootMultiplicity_le_card_roots`
- `PaperLib.Matrix.sum_rootMultiplicity_le_card_roots_of_subset`
- `PaperLib.Matrix.sum_finrank_eigenspace_le_count_roots`
- `PaperLib.Matrix.sum_finrank_eigenspace_le_count_roots_of_subset`
- `PaperLib.Matrix.sum_finrank_eigenspace_le_dim`
- `PaperLib.Matrix.charpoly_map_complex`
- `PaperLib.Matrix.card_roots_charpoly_complex`
- `PaperLib.Matrix.rootMultiplicity_charpoly_complex_ofReal`
- `PaperLib.Matrix.rootMultiplicity_charpoly_complex_conj`
- `PaperLib.Matrix.card_nonreal_roots_charpoly_eq_two_mul`
- `PaperLib.Matrix.even_card_nonreal_roots_charpoly`
- `PaperLib.Matrix.map_roots_charpoly_complex`
- `PaperLib.Matrix.card_real_roots_add_nonreal_roots_charpoly`
- `PaperLib.Matrix.card_neg_roots_add_pos_roots_charpoly_of_isUnit`
- `PaperLib.Matrix.charpoly_fin_two_rotation`
- `PaperLib.Matrix.roots_charpoly_complex_fin_two_rotation`
- `PaperLib.Matrix.card_nonreal_roots_charpoly_fin_two_rotation`
- `PaperLib.Matrix.card_real_roots_charpoly_fin_two_rotation`

## References

- Roger A. Horn and Charles R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press,
  2012/2013, `doi:10.1017/cbo9781139020411`, ISBN 978-0-521-54823-6.
- Sheldon Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024,
  `doi:10.1007/978-3-031-41026-0`, ISBN 978-3-031-41025-3.
* Andy Wathen, *On complex eigenvalues of a real nonsymmetric matrix*, arXiv:2503.18501 (2025)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Polynomial

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 1. Geometric vs. Algebraic Multiplicity Over Arbitrary Fields -/

section FieldMultiplicity

/-- For any square matrix `A` over a field `K` and any scalar `μ : K`, the geometric multiplicity
`Module.finrank K (Module.End.eigenspace A.mulVecLin μ)` is at most the algebraic multiplicity
`A.charpoly.rootMultiplicity μ`. -/
theorem finrank_eigenspace_le_rootMultiplicity {m : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin m) (Fin m) K) (μ : K) :
    Module.finrank K (Module.End.eigenspace A.mulVecLin μ) ≤ A.charpoly.rootMultiplicity μ := by
  rw [← _root_.Matrix.charpoly_mulVecLin]
  exact LinearMap.finrank_eigenspace_le A.mulVecLin μ

/-- For any square matrix `A` over a field `K` and any finite set `S : Finset K`, the sum of
geometric multiplicities over `S` is at most the sum of algebraic multiplicities over `S`. -/
theorem sum_finrank_eigenspace_le_sum_rootMultiplicity {m : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin m) (Fin m) K) (S : Finset K) :
    ∑ μ ∈ S, Module.finrank K (Module.End.eigenspace A.mulVecLin μ) ≤
      ∑ μ ∈ S, A.charpoly.rootMultiplicity μ :=
  Finset.sum_le_sum fun μ _ ↦ finrank_eigenspace_le_rootMultiplicity A μ

/-- For any square matrix `A` over a field `K` with decidable equality and any finite subset
`S ⊆ A.charpoly.roots.toFinset`, the sum of algebraic multiplicities over `S` is at most
`A.charpoly.roots.card`. -/
theorem sum_rootMultiplicity_le_card_roots_of_subset {m : ℕ} {K : Type*} [Field K] [DecidableEq K]
    (A : Matrix (Fin m) (Fin m) K) {S : Finset K} (hS : S ⊆ A.charpoly.roots.toFinset) :
    ∑ μ ∈ S, A.charpoly.rootMultiplicity μ ≤ A.charpoly.roots.card := by
  simp_rw [← Polynomial.count_roots]
  calc ∑ μ ∈ S, A.charpoly.roots.count μ
      ≤ ∑ μ ∈ A.charpoly.roots.toFinset, A.charpoly.roots.count μ :=
        Finset.sum_le_sum_of_subset hS
    _ = A.charpoly.roots.card := Multiset.toFinset_sum_count_eq A.charpoly.roots

/-- For any square matrix `A` over a field `K` and any finite set `S : Finset K`, the sum of
algebraic multiplicities over `S` is at most `A.charpoly.roots.card`. -/
theorem sum_rootMultiplicity_le_card_roots {m : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin m) (Fin m) K) (S : Finset K) :
    ∑ μ ∈ S, A.charpoly.rootMultiplicity μ ≤ A.charpoly.roots.card := by
  classical
  calc ∑ μ ∈ S, A.charpoly.rootMultiplicity μ
      = ∑ μ ∈ S ∩ A.charpoly.roots.toFinset, A.charpoly.rootMultiplicity μ := by
        refine (Finset.sum_subset Finset.inter_subset_left fun μ hμS hμ_not ↦ ?_).symm
        have hnot_mem : μ ∉ A.charpoly.roots := fun hmem ↦
          hμ_not (Finset.mem_inter.mpr ⟨hμS, Multiset.mem_toFinset.mpr hmem⟩)
        have hnot_root : ¬ A.charpoly.IsRoot μ := fun hroot ↦
          hnot_mem ((Polynomial.mem_roots A.charpoly_monic.ne_zero).mpr hroot)
        exact Polynomial.rootMultiplicity_eq_zero hnot_root
    _ ≤ A.charpoly.roots.card :=
        sum_rootMultiplicity_le_card_roots_of_subset A Finset.inter_subset_right

/-- For any square matrix `A` over a field `K` with decidable equality and any finite subset
`S ⊆ A.charpoly.roots.toFinset`, the sum of geometric multiplicities over `S` is at most
`A.charpoly.roots.card`. -/
theorem sum_finrank_eigenspace_le_count_roots_of_subset {m : ℕ} {K : Type*} [Field K]
    [DecidableEq K] (A : Matrix (Fin m) (Fin m) K) {S : Finset K}
    (hS : S ⊆ A.charpoly.roots.toFinset) :
    ∑ μ ∈ S, Module.finrank K (Module.End.eigenspace A.mulVecLin μ) ≤ A.charpoly.roots.card :=
  (sum_finrank_eigenspace_le_sum_rootMultiplicity A S).trans
    (sum_rootMultiplicity_le_card_roots_of_subset A hS)

/-- For any square matrix `A` over a field `K` and any finite set `S : Finset K`, the sum of
geometric multiplicities over `S` is at most `A.charpoly.roots.card`. -/
theorem sum_finrank_eigenspace_le_count_roots {m : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin m) (Fin m) K) (S : Finset K) :
    ∑ μ ∈ S, Module.finrank K (Module.End.eigenspace A.mulVecLin μ) ≤ A.charpoly.roots.card :=
  (sum_finrank_eigenspace_le_sum_rootMultiplicity A S).trans
    (sum_rootMultiplicity_le_card_roots A S)

/-- For any square matrix `A : Matrix (Fin m) (Fin m) K` over a field `K` and any finite set
`S : Finset K`, the sum of geometric multiplicities over `S` is at most `m`. -/
theorem sum_finrank_eigenspace_le_dim {m : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin m) (Fin m) K) (S : Finset K) :
    ∑ μ ∈ S, Module.finrank K (Module.End.eigenspace A.mulVecLin μ) ≤ m :=
  calc ∑ μ ∈ S, Module.finrank K (Module.End.eigenspace A.mulVecLin μ)
      ≤ A.charpoly.roots.card := sum_finrank_eigenspace_le_count_roots A S
    _ ≤ A.charpoly.natDegree := Polynomial.card_roots' A.charpoly
    _ = m := by rw [A.charpoly_natDegree_eq_dim, Fintype.card_fin]

end FieldMultiplicity

/-! ### 2. Real-vs-Complex Characteristic Polynomial Root Accounting -/

section RealComplexRoots

/-- Complexification commutes with taking the characteristic polynomial of a real matrix. -/
theorem charpoly_map_complex {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) :
    (B.map (algebraMap ℝ ℂ)).charpoly = B.charpoly.map (algebraMap ℝ ℂ) :=
  _root_.Matrix.charpoly_map B (algebraMap ℝ ℂ)

/-- The complexified characteristic polynomial of an `m × m` real matrix has `m` complex roots
counted with algebraic multiplicity. -/
theorem card_roots_charpoly_complex {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) :
    (B.map (algebraMap ℝ ℂ)).charpoly.roots.card = m := by
  rw [IsAlgClosed.card_roots_eq_natDegree, _root_.Matrix.charpoly_natDegree_eq_dim,
    Fintype.card_fin]

/-- Complexifying a real matrix preserves the algebraic multiplicity of every real scalar `r`. -/
theorem rootMultiplicity_charpoly_complex_ofReal {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) (r : ℝ) :
    (B.map (algebraMap ℝ ℂ)).charpoly.rootMultiplicity (r : ℂ) =
      B.charpoly.rootMultiplicity r := by
  rw [charpoly_map_complex B]
  exact (Polynomial.eq_rootMultiplicity_map (algebraMap ℝ ℂ).injective r).symm

/-- For any real matrix `B` and `μ : ℂ`, the algebraic multiplicity of `star μ` in the
complexified characteristic polynomial equals that of `μ`. -/
theorem rootMultiplicity_charpoly_complex_conj {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) (μ : ℂ) :
    (B.map (algebraMap ℝ ℂ)).charpoly.rootMultiplicity (star μ) =
      (B.map (algebraMap ℝ ℂ)).charpoly.rootMultiplicity μ := by
  rw [charpoly_map_complex B]
  have hcomm : (starRingEnd ℂ).comp (algebraMap ℝ ℂ) = algebraMap ℝ ℂ :=
    RingHom.ext fun r ↦ Complex.conj_ofReal r
  have hmap : (B.charpoly.map (algebraMap ℝ ℂ)).map (starRingEnd ℂ) =
      B.charpoly.map (algebraMap ℝ ℂ) := by
    rw [Polynomial.map_map, hcomm]
  have heq := Polynomial.eq_rootMultiplicity_map (p := B.charpoly.map (algebraMap ℝ ℂ))
    (starRingEnd ℂ).injective μ
  rw [hmap] at heq
  exact heq.symm

private lemma map_star_filter_pos_im_charpoly {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) :
    ((B.map (algebraMap ℝ ℂ)).charpoly.roots.filter (fun μ : ℂ ↦ 0 < μ.im)).map star =
      (B.map (algebraMap ℝ ℂ)).charpoly.roots.filter (fun μ : ℂ ↦ μ.im < 0) := by
  set M : Multiset ℂ := (B.map (algebraMap ℝ ℂ)).charpoly.roots
  ext z
  have hcount_star : ((M.filter (fun μ : ℂ ↦ 0 < μ.im)).map star).count z =
      (M.filter (fun μ : ℂ ↦ 0 < μ.im)).count (star z) := by
    conv_lhs => rw [← star_star z]
    exact Multiset.count_map_eq_count' star _ star_injective (star z)
  rw [hcount_star, Multiset.count_filter, Multiset.count_filter]
  have him : (0 < (star z).im) ↔ (z.im < 0) := by
    change 0 < -z.im ↔ z.im < 0
    exact neg_pos
  have hmult : M.count (star z) = M.count z := by
    simp only [M, Polynomial.count_roots]
    exact rootMultiplicity_charpoly_complex_conj B z
  by_cases h1 : 0 < (star z).im <;> by_cases h2 : z.im < 0
  · simp only [h1, h2, ↓reduceIte, hmult]
  · exact absurd (him.mp h1) h2
  · exact absurd (him.mpr h2) h1
  · simp only [h1, h2, ↓reduceIte]

/-- The number of non-real complex roots of `B.charpoly` (counted with multiplicity) equals twice
the number of complex roots in the open upper half-plane. -/
theorem card_nonreal_roots_charpoly_eq_two_mul {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) :
    ((B.map (algebraMap ℝ ℂ)).charpoly.roots.filter (fun μ : ℂ ↦ μ.im ≠ 0)).card =
      2 * ((B.map (algebraMap ℝ ℂ)).charpoly.roots.filter (fun μ : ℂ ↦ 0 < μ.im)).card := by
  set M : Multiset ℂ := (B.map (algebraMap ℝ ℂ)).charpoly.roots
  have hsplit : M.filter (fun μ : ℂ ↦ μ.im ≠ 0) =
      M.filter (fun μ : ℂ ↦ 0 < μ.im) + M.filter (fun μ : ℂ ↦ μ.im < 0) := by
    rw [← Multiset.filter_add_not (fun μ : ℂ ↦ 0 < μ.im) (M.filter (fun μ : ℂ ↦ μ.im ≠ 0)),
      Multiset.filter_filter, Multiset.filter_filter]
    congr 1
    · exact Multiset.filter_congr fun μ _ ↦
        ⟨fun h ↦ h.1, fun h ↦ ⟨h, ne_of_gt h⟩⟩
    · exact Multiset.filter_congr fun μ _ ↦
        ⟨fun h ↦ lt_of_le_of_ne (not_lt.mp h.1) h.2, fun h ↦ ⟨not_lt_of_gt h, ne_of_lt h⟩⟩
  have hcard_neg : (M.filter (fun μ : ℂ ↦ μ.im < 0)).card =
      (M.filter (fun μ : ℂ ↦ 0 < μ.im)).card := by
    rw [← map_star_filter_pos_im_charpoly B, Multiset.card_map]
  rw [hsplit, Multiset.card_add, hcard_neg, two_mul]

/-- The number of non-real complex roots of `B.charpoly` (counted with multiplicity) is even. -/
theorem even_card_nonreal_roots_charpoly {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) :
    Even ((B.map (algebraMap ℝ ℂ)).charpoly.roots.filter (fun μ : ℂ ↦ μ.im ≠ 0)).card := by
  rw [card_nonreal_roots_charpoly_eq_two_mul B]
  exact even_two_mul _

/-- Mapping the multiset of real roots of `B.charpoly` into `ℂ` yields the multiset of complex
roots of `B.charpoly` with zero imaginary part. -/
theorem map_roots_charpoly_complex {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) :
    B.charpoly.roots.map (algebraMap ℝ ℂ) =
      (B.map (algebraMap ℝ ℂ)).charpoly.roots.filter (fun μ : ℂ ↦ μ.im = 0) := by
  ext z
  rw [Multiset.count_filter]
  split_ifs with hz
  · have hz_eq : z = algebraMap ℝ ℂ z.re := Complex.ext rfl hz
    conv_lhs => rw [hz_eq]
    rw [Multiset.count_map_eq_count' (algebraMap ℝ ℂ) _ (algebraMap ℝ ℂ).injective z.re,
      Polynomial.count_roots, Polynomial.count_roots]
    conv_rhs => rw [hz_eq]
    exact (rootMultiplicity_charpoly_complex_ofReal B z.re).symm
  · rw [Multiset.count_eq_zero]
    intro hmem
    obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hmem
    exact hz rfl

/-- For any `m × m` real matrix `B`, the number of real roots of `B.charpoly` plus the number of
non-real complex roots of `B.charpoly` (both counted with multiplicity) equals `m`. -/
theorem card_real_roots_add_nonreal_roots_charpoly {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) :
    B.charpoly.roots.card +
      ((B.map (algebraMap ℝ ℂ)).charpoly.roots.filter (fun μ : ℂ ↦ μ.im ≠ 0)).card = m := by
  set M : Multiset ℂ := (B.map (algebraMap ℝ ℂ)).charpoly.roots
  have hreal : B.charpoly.roots.card = (M.filter (fun μ : ℂ ↦ μ.im = 0)).card := by
    rw [← Multiset.card_map (algebraMap ℝ ℂ) B.charpoly.roots,
      map_roots_charpoly_complex B]
  have hsplit : (M.filter (fun μ : ℂ ↦ μ.im = 0)).card +
      (M.filter (fun μ : ℂ ↦ μ.im ≠ 0)).card = M.card := by
    rw [← Multiset.card_add, Multiset.filter_add_not (fun μ : ℂ ↦ μ.im = 0) M]
  rw [hreal, hsplit, card_roots_charpoly_complex B]

/-- If `B : Matrix (Fin m) (Fin m) ℝ` is invertible (`IsUnit B`), then every real root of
`B.charpoly` is nonzero, so the counts of negative and positive real roots sum to
`B.charpoly.roots.card`. -/
theorem card_neg_roots_add_pos_roots_charpoly_of_isUnit {m : ℕ}
    (B : Matrix (Fin m) (Fin m) ℝ) (hB : IsUnit B) :
    (B.charpoly.roots.filter (· < 0)).card + (B.charpoly.roots.filter (0 < ·)).card =
      B.charpoly.roots.card := by
  have hdet_ne : B.det ≠ 0 := ((_root_.Matrix.isUnit_iff_isUnit_det B).mp hB).ne_zero
  have h0_not_mem : (0 : ℝ) ∉ B.charpoly.roots := by
    intro h0
    have hroot : B.charpoly.eval 0 = 0 :=
      (Polynomial.mem_roots B.charpoly_monic.ne_zero).mp h0
    have hdet_eq : B.det = (-1 : ℝ) ^ Fintype.card (Fin m) * B.charpoly.coeff 0 :=
      B.det_eq_sign_charpoly_coeff
    rw [Polynomial.coeff_zero_eq_eval_zero, hroot, mul_zero] at hdet_eq
    exact hdet_ne hdet_eq
  have hpos_eq : B.charpoly.roots.filter (fun x : ℝ ↦ ¬ x < 0) =
      B.charpoly.roots.filter (0 < ·) := by
    refine Multiset.filter_congr fun x hx ↦ ?_
    have hx0 : x ≠ 0 := fun h ↦ h0_not_mem (h ▸ hx)
    exact ⟨fun hnlt ↦ lt_of_le_of_ne (not_lt.mp hnlt) hx0.symm, not_lt_of_gt⟩
  rw [← hpos_eq, ← Multiset.card_add, Multiset.filter_add_not (· < 0) B.charpoly.roots]

end RealComplexRoots

/-! ### 3. Concrete `Fin 2` Rotation Witness -/

section FinTwoRotationWitness

/-- The `2 × 2` real quarter-turn matrix `!![(0 : ℝ), -1; 1, 0]` has characteristic polynomial
`X ^ 2 + 1`. -/
theorem charpoly_fin_two_rotation :
    (!![(0 : ℝ), -1; 1, 0]).charpoly = X ^ 2 + 1 := by
  rw [_root_.Matrix.charpoly_fin_two]
  have htr : (!![(0 : ℝ), -1; 1, 0]).trace = 0 := by
    simp [_root_.Matrix.trace, _root_.Matrix.diag]
  have hdet : (!![(0 : ℝ), -1; 1, 0]).det = 1 := by
    simp [_root_.Matrix.det_fin_two]
  rw [htr, hdet]
  simp

/-- The complexified characteristic polynomial of `!![(0 : ℝ), -1; 1, 0]` has multiset of roots
`{Complex.I, -Complex.I}`. -/
theorem roots_charpoly_complex_fin_two_rotation :
    ((!![(0 : ℝ), -1; 1, 0]).map (algebraMap ℝ ℂ)).charpoly.roots =
      {Complex.I, -Complex.I} := by
  rw [charpoly_map_complex, charpoly_fin_two_rotation]
  simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
  have hfac : (X ^ 2 + 1 : ℂ[X]) = (X - C Complex.I) * (X - C (-Complex.I)) := by
    have hI : C (Complex.I ^ 2) = C (-1 : ℂ) := by rw [Complex.I_sq]
    calc (X ^ 2 + 1 : ℂ[X])
        = X ^ 2 - C (-1 : ℂ) := by simp [sub_neg_eq_add]
      _ = X ^ 2 - C (Complex.I ^ 2) := by rw [hI]
      _ = (X - C Complex.I) * (X - C (-Complex.I)) := by rw [map_pow, map_neg]; ring
  rw [hfac, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
    (Polynomial.X_sub_C_ne_zero _)), Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  rfl

/-- The `2 × 2` real rotation `!![(0 : ℝ), -1; 1, 0]` has `2` non-real complex roots (`±I`). -/
theorem card_nonreal_roots_charpoly_fin_two_rotation :
    (((!![(0 : ℝ), -1; 1, 0]).map (algebraMap ℝ ℂ)).charpoly.roots.filter
      (fun μ : ℂ ↦ μ.im ≠ 0)).card = 2 := by
  rw [roots_charpoly_complex_fin_two_rotation]
  have h1 : Complex.I.im ≠ 0 := by simp
  have h2 : (-Complex.I).im ≠ 0 := by simp
  change (Multiset.filter (fun μ : ℂ ↦ μ.im ≠ 0) (Complex.I ::ₘ (-Complex.I) ::ₘ 0)).card = 2
  rw [Multiset.filter_cons, Multiset.filter_cons, Multiset.filter_zero]
  (split_ifs; simp_all)

/-- The `2 × 2` real rotation `!![(0 : ℝ), -1; 1, 0]` has `0` real roots. -/
theorem card_real_roots_charpoly_fin_two_rotation :
    (!![(0 : ℝ), -1; 1, 0]).charpoly.roots.card = 0 := by
  have hsum := card_real_roots_add_nonreal_roots_charpoly !![(0 : ℝ), -1; 1, 0]
  rw [card_nonreal_roots_charpoly_fin_two_rotation] at hsum
  omega

end FinTwoRotationWitness

end PaperLib.Matrix
