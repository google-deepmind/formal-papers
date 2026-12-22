/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic
public import TauCeti.Analysis.Matrix.FunctionalCalculus
public import TauCeti.Analysis.Matrix.MoorePenrose

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Characteristic-Polynomial Eigenvalue Identification and Pseudoinverse Trace

For Hermitian matrices over any `RCLike` scalar field `𝕜`, this module develops:

1. Characteristic-polynomial root-multiset identification for `IsHermitian.eigenvalues` and
   `IsHermitian.eigenvalues₀`, antitone spectrum recovery, and `eigenvalues₀` det/trace identities.
2. Functional-calculus spectral mapping (`IsHermitian.eigenvalues₀_cfc_multiset`), trace formulas,
   and pseudoinverse trace formulas for `Matrix.moorePenroseInverse`.
3. Positive-semidefinite rank-cutoff characterizations, rank-truncated sums and products, and
   `IsHermitian.trace_moorePenroseInverse_eq_sum_inv_of_rank`.
4. Explicit singular and non-singular real symmetric witnesses on `Fin 2` and `Fin 3`.

## Main declarations

* Charpoly, det, trace: `IsHermitian.multiset_map_eigenvalues₀_eq_eigenvalues`,
  `IsHermitian.multiset_map_eigenvalues_eq_of_charpoly`,
  `IsHermitian.multiset_map_eigenvalues₀_eq_of_charpoly`,
  `IsHermitian.card_eigenvalues₀_eq_of_charpoly`,
  `IsHermitian.eigenvalues₀_eq_of_charpoly_prod_antitone`,
  `IsHermitian.re_det_eq_prod_eigenvalues₀`, `IsHermitian.trace_eq_sum_eigenvalues₀`.
* Functional calculus and pseudoinverse trace: `IsHermitian.eigenvalues₀_cfc_multiset`,
  `IsHermitian.card_eigenvalues₀_cfc`, `IsHermitian.re_trace_cfc_eigenvalues₀`,
  `IsHermitian.moorePenroseInverse_eq_cfc_inv`, `IsHermitian.moorePenroseInverse`,
  `IsHermitian.eigenvalues₀_moorePenroseInverse_multiset`,
  `IsHermitian.trace_moorePenroseInverse`, `IsHermitian.trace_moorePenroseInverse_eq_sum_inv`,
  `IsHermitian.re_trace_moorePenroseInverse`.
* PSD rank cutoffs: `PosSemidef.eigenvalues₀_ne_zero_iff_lt_rank`,
  `IsHermitian.card_eigenvalues₀_ne_zero_eq_rank`,
  `IsHermitian.card_eigenvalues₀_pos_eq_rank_of_posSemidef`,
  `IsHermitian.sum_eigenvalues₀_eq_sum_fin_rank_of_posSemidef`,
  `IsHermitian.prod_eigenvalues₀_eq_prod_fin_rank_of_posSemidef`,
  `IsHermitian.trace_moorePenroseInverse_eq_sum_inv_of_rank`,
  `IsHermitian.re_trace_moorePenroseInverse_eq_sum_inv_of_rank`,
  `IsHermitian.trace_moorePenroseInverse_real_eq_sum_inv_of_rank`,
  `IsHermitian.prod_nonzero_eigenvalues₀_eq_of_posSemidef_rank`,
  `PosSemidef.prod_fin_rank_eigenvalues₀_pos`, `PosSemidef.re_trace_moorePenroseInverse_nonneg`.
* Witnesses: `exists_pseudoInverseTrace_witness_fin_two`,
  `exists_pseudoInverseTrace_witness_fin_three`.

## References

* Hao Li, Xinyi Chen, Hao Liu, *Hexagonal and k-hexagonal graph's normalized Laplacian spectrum
  and applications*, arXiv:2504.12781 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped ComplexOrder Finset Matrix Polynomial

namespace Matrix

section CharpolyIdentification

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- The multiset of sorted eigenvalues `eigenvalues₀` coincides with the multiset of
matrix-indexed eigenvalues `eigenvalues`. -/
theorem IsHermitian.multiset_map_eigenvalues₀_eq_eigenvalues {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) :
    Multiset.map hA.eigenvalues₀ Finset.univ.val =
      Multiset.map hA.eigenvalues Finset.univ.val := by
  have h0 := congrArg (Multiset.map (RCLike.re (K := 𝕜)))
    (hA.roots_charpoly_eq_eigenvalues₀.symm.trans hA.roots_charpoly_eq_eigenvalues)
  simpa only [Multiset.map_map, Function.comp_def, RCLike.ofReal_re] using h0

/-- If the characteristic polynomial of a Hermitian matrix `A` splits as
`∏ j : m, (X - C (d j : 𝕜))` for `d : m → ℝ`, the multiset of `hA.eigenvalues` equals that of
`d`. -/
theorem IsHermitian.multiset_map_eigenvalues_eq_of_charpoly {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    {d : m → ℝ}
    (hchar : A.charpoly = ∏ j : m, (Polynomial.X - Polynomial.C (d j : 𝕜))) :
    Multiset.map hA.eigenvalues Finset.univ.val = Multiset.map d Finset.univ.val := by
  have hroots : A.charpoly.roots = Multiset.map (RCLike.ofReal ∘ d) Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hmap := congrArg (Multiset.map (RCLike.re (K := 𝕜)))
    (hA.roots_charpoly_eq_eigenvalues.symm.trans hroots)
  simpa only [Multiset.map_map, Function.comp_def, RCLike.ofReal_re] using hmap

/-- If the characteristic polynomial of a Hermitian matrix `A` splits as
`∏ j : m, (X - C (d j : 𝕜))` for `d : m → ℝ`, the multiset of `hA.eigenvalues₀` equals that of
`d`. -/
theorem IsHermitian.multiset_map_eigenvalues₀_eq_of_charpoly {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) {d : m → ℝ}
    (hchar : A.charpoly = ∏ j : m, (Polynomial.X - Polynomial.C (d j : 𝕜))) :
    Multiset.map hA.eigenvalues₀ Finset.univ.val = Multiset.map d Finset.univ.val :=
  hA.multiset_map_eigenvalues₀_eq_eigenvalues.trans
    (hA.multiset_map_eigenvalues_eq_of_charpoly hchar)

/-- Characteristic-polynomial root-multiset equality transfers any decidable predicate count from
`d : m → ℝ` to the sorted eigenvalue enumeration `hA.eigenvalues₀`. -/
theorem IsHermitian.card_eigenvalues₀_eq_of_charpoly {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    {d : m → ℝ} (hchar : A.charpoly = ∏ j : m, (Polynomial.X - Polynomial.C (d j : 𝕜)))
    (P : ℝ → Prop) [DecidablePred P] :
    #{i : Fin (Fintype.card n) | P (hA.eigenvalues₀ i)} = #{j : m | P (d j)} := by
  have h := congrArg (fun s ↦ Multiset.card (Multiset.filter P s))
    (hA.multiset_map_eigenvalues₀_eq_of_charpoly hchar)
  simpa only [Multiset.filter_map, Multiset.card_map, Finset.card_def, Finset.filter_val,
    Function.comp_def] using h

/-- If a Hermitian matrix `A` has characteristic polynomial `∏ j, (X - C (d j : 𝕜))` with `d`
antitone on `Fin (Fintype.card n)`, then `hA.eigenvalues₀ = d`. -/
theorem IsHermitian.eigenvalues₀_eq_of_charpoly_prod_antitone {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) {d : Fin (Fintype.card n) → ℝ} (hd : Antitone d)
    (hchar : A.charpoly =
      ∏ j : Fin (Fintype.card n), (Polynomial.X - Polynomial.C (d j : 𝕜))) :
    hA.eigenvalues₀ = d := by
  have hmult := hA.multiset_map_eigenvalues₀_eq_of_charpoly hchar
  have hroots : A.charpoly.roots.map (RCLike.re (K := 𝕜)) = Multiset.map d Finset.univ.val := by
    rw [hA.roots_charpoly_eq_eigenvalues₀, Multiset.map_map]
    simpa only [Function.comp_def, RCLike.ofReal_re] using hmult
  apply List.ofFn_injective
  rw [← hA.sort_roots_charpoly_eq_eigenvalues₀, hroots, Fin.univ_val_map, Multiset.coe_sort]
  apply List.mergeSort_of_pairwise
  simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
  exact hd.sortedGE_ofFn

/-- The real part of the determinant of a Hermitian matrix equals the product of its sorted
eigenvalues `eigenvalues₀`. -/
theorem IsHermitian.re_det_eq_prod_eigenvalues₀ {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    RCLike.re A.det = ∏ i : Fin (Fintype.card n), hA.eigenvalues₀ i := by
  rw [hA.det_eq_prod_eigenvalues₀, ← map_prod (algebraMap ℝ 𝕜), RCLike.algebraMap_eq_ofReal,
    RCLike.ofReal_re]

/-- The trace of a Hermitian matrix equals the sum of its sorted eigenvalues `eigenvalues₀` cast
into `𝕜`. -/
theorem IsHermitian.trace_eq_sum_eigenvalues₀ {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    A.trace = ∑ i : Fin (Fintype.card n), (hA.eigenvalues₀ i : 𝕜) := by
  rw [hA.trace_eq_sum_eigenvalues]
  refine (Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)))
    (fun i ↦ (hA.eigenvalues₀ i : 𝕜)) (fun j ↦ (hA.eigenvalues j : 𝕜)) fun i ↦ ?_).symm
  rw [hA.eigenvalues_apply_equivOfCardEq]

end CharpolyIdentification

section FunctionalCalculusAndPseudoinverse

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Spectral mapping on sorted eigenvalue multisets: for any Hermitian matrix `A` and `f : ℝ → ℝ`,
the multiset of sorted eigenvalues of `cfc f A` equals the multiset of `f` applied to
`hA.eigenvalues₀`. -/
theorem IsHermitian.eigenvalues₀_cfc_multiset {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (f : ℝ → ℝ)
    (hA_cfc : (cfc f A).IsHermitian := IsSelfAdjoint.isHermitian IsSelfAdjoint.cfc) :
    Multiset.map hA_cfc.eigenvalues₀ Finset.univ.val =
      Multiset.map (f ∘ hA.eigenvalues₀) Finset.univ.val := by
  have hchar : (cfc f A).charpoly =
      ∏ i : n, (Polynomial.X - Polynomial.C (f (hA.eigenvalues i) : 𝕜)) := by
    rw [hA.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply, charpoly_mul_comm,
      ← Matrix.mul_assoc]
    have hunit : (star (hA.eigenvectorUnitary : Matrix n n 𝕜)) *
        (hA.eigenvectorUnitary : Matrix n n 𝕜) = 1 :=
      Unitary.coe_star_mul_self hA.eigenvectorUnitary
    rw [hunit, Matrix.one_mul, charpoly_diagonal]
    rfl
  rw [hA_cfc.multiset_map_eigenvalues₀_eq_of_charpoly hchar]
  simpa only [Multiset.map_map, Function.comp_def] using
    congrArg (Multiset.map f) hA.multiset_map_eigenvalues₀_eq_eigenvalues.symm

/-- Spectral-count transfer under real continuous functional calculus for `eigenvalues₀`. -/
theorem IsHermitian.card_eigenvalues₀_cfc {A : Matrix n n 𝕜} (hA : A.IsHermitian) (f : ℝ → ℝ)
    (hA_cfc : (cfc f A).IsHermitian := IsSelfAdjoint.isHermitian IsSelfAdjoint.cfc)
    (P : ℝ → Prop) [DecidablePred P] :
    #{i : Fin (Fintype.card n) | P (hA_cfc.eigenvalues₀ i)} =
      #{i : Fin (Fintype.card n) | P (f (hA.eigenvalues₀ i))} := by
  have h := congrArg (fun s ↦ Multiset.card (Multiset.filter P s))
    (hA.eigenvalues₀_cfc_multiset f hA_cfc)
  simpa only [Multiset.filter_map, Multiset.card_map, Finset.card_def, Finset.filter_val,
    Function.comp_def] using h

/-- Real part of `(cfc f A).trace` expressed via the sorted eigenvalues `eigenvalues₀`. -/
theorem IsHermitian.re_trace_cfc_eigenvalues₀ {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (f : ℝ → ℝ) :
    RCLike.re (cfc f A).trace = ∑ i : Fin (Fintype.card n), f (hA.eigenvalues₀ i) := by
  rw [hA.trace_cfc_eq_sum_eigenvalues₀ f, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ RCLike.ofReal_re (f (hA.eigenvalues₀ i))

/-- For a Hermitian matrix `A`, its Moore–Penrose inverse coincides with `cfc (fun x : ℝ ↦ x⁻¹) A`.
-/
theorem IsHermitian.moorePenroseInverse_eq_cfc_inv {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    A.moorePenroseInverse = cfc (fun x : ℝ ↦ x⁻¹) A := by
  symm
  refine Matrix.eq_moorePenroseInverse_of_penrose ?_ ?_ ?_ ?_
  · rw [hA.mul_cfc, hA.cfc_mul]
    calc cfc (fun x : ℝ ↦ x * x⁻¹ * x) A = cfc (fun x : ℝ ↦ x) A :=
          cfc_congr fun x _ ↦ mul_inv_mul_cancel x
      _ = A := cfc_id' ℝ A hA.isSelfAdjoint
  · rw [hA.cfc_mul, ← _root_.cfc_mul _ _ _ (A.finite_real_spectrum.continuousOn _)
      (A.finite_real_spectrum.continuousOn _)]
    exact cfc_congr fun x _ ↦ by simpa only [inv_inv] using mul_inv_mul_cancel x⁻¹
  · rw [hA.mul_cfc]; exact IsSelfAdjoint.isHermitian IsSelfAdjoint.cfc
  · rw [hA.cfc_mul]; exact IsSelfAdjoint.isHermitian IsSelfAdjoint.cfc

/-- The Moore–Penrose inverse of a Hermitian matrix is Hermitian. -/
theorem IsHermitian.moorePenroseInverse {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    A.moorePenroseInverse.IsHermitian := by
  rw [IsHermitian, ← moorePenroseInverse_conjTranspose, hA.eq]

/-- Multiset of sorted eigenvalues of `A.moorePenroseInverse` for Hermitian `A`. -/
theorem IsHermitian.eigenvalues₀_moorePenroseInverse_multiset {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) :
    Multiset.map hA.moorePenroseInverse.eigenvalues₀ Finset.univ.val =
      Multiset.map (fun i ↦ if hA.eigenvalues₀ i = 0 then 0 else (hA.eigenvalues₀ i)⁻¹)
        Finset.univ.val := by
  rw [IsHermitian.eigenvalues₀_congr hA.moorePenroseInverse_eq_cfc_inv
    hA.moorePenroseInverse (IsSelfAdjoint.isHermitian IsSelfAdjoint.cfc)]
  refine (hA.eigenvalues₀_cfc_multiset (fun x : ℝ ↦ x⁻¹)).trans
    (congrArg (fun g ↦ Multiset.map g Finset.univ.val) ?_)
  funext i
  by_cases hi : hA.eigenvalues₀ i = 0 <;> simp [hi]

/-- Trace of the Moore–Penrose pseudoinverse `A.moorePenroseInverse` as the sum of
reciprocals of nonzero sorted eigenvalues (with `0` for zero eigenvalues). -/
theorem IsHermitian.trace_moorePenroseInverse {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    A.moorePenroseInverse.trace =
      ∑ i : Fin (Fintype.card n),
        if hA.eigenvalues₀ i = 0 then 0 else ((hA.eigenvalues₀ i)⁻¹ : 𝕜) := by
  rw [hA.moorePenroseInverse_eq_cfc_inv, hA.trace_cfc_eq_sum_eigenvalues₀ (fun x : ℝ ↦ x⁻¹)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : hA.eigenvalues₀ i = 0 <;> simp [hi, RCLike.algebraMap_eq_ofReal]

/-- Trace of `A.moorePenroseInverse` expressed using Mathlib's totalized inverse (`0⁻¹ = 0`). -/
theorem IsHermitian.trace_moorePenroseInverse_eq_sum_inv {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) :
    A.moorePenroseInverse.trace =
      ∑ i : Fin (Fintype.card n), ((hA.eigenvalues₀ i)⁻¹ : 𝕜) := by
  rw [hA.moorePenroseInverse_eq_cfc_inv, hA.trace_cfc_eq_sum_eigenvalues₀ (fun x : ℝ ↦ x⁻¹)]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [RCLike.algebraMap_eq_ofReal]

/-- Real scalar identity for the trace of `A.moorePenroseInverse`. -/
theorem IsHermitian.re_trace_moorePenroseInverse {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    RCLike.re A.moorePenroseInverse.trace =
      ∑ i : Fin (Fintype.card n), (hA.eigenvalues₀ i)⁻¹ := by
  rw [hA.moorePenroseInverse_eq_cfc_inv, hA.re_trace_cfc_eigenvalues₀ (fun x : ℝ ↦ x⁻¹)]

end FunctionalCalculusAndPseudoinverse

section PosSemidefRankCutoff

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- For a positive-semidefinite matrix `A`, `eigenvalues₀ i` is nonzero iff `i < A.rank`. -/
theorem PosSemidef.eigenvalues₀_ne_zero_iff_lt_rank {A : Matrix n n 𝕜} (hA : A.PosSemidef)
    (i : Fin (Fintype.card n)) :
    hA.isHermitian.eigenvalues₀ i ≠ 0 ↔ (i : ℕ) < A.rank := by
  rw [← hA.eigenvalues₀_pos_iff i]
  exact ⟨fun hne ↦ lt_of_le_of_ne (hA.eigenvalues₀_nonneg i) hne.symm, fun hpos ↦ hpos.ne'⟩

/-- For any Hermitian matrix `A`, the number of nonzero sorted eigenvalues equals `A.rank`. -/
theorem IsHermitian.card_eigenvalues₀_ne_zero_eq_rank {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    #{i : Fin (Fintype.card n) | hA.eigenvalues₀ i ≠ 0} = A.rank := by
  rw [hA.rank_eq_card_non_zero_eigenvalues₀, Fintype.card_subtype]

/-- For a positive-semidefinite matrix `A`, the number of positive sorted eigenvalues equals
`A.rank`. -/
theorem IsHermitian.card_eigenvalues₀_pos_eq_rank_of_posSemidef {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hpsd : A.PosSemidef) :
    #{i : Fin (Fintype.card n) | 0 < hA.eigenvalues₀ i} = A.rank := by
  rw [← hA.card_eigenvalues₀_ne_zero_eq_rank]
  refine Finset.card_bij (fun i _ ↦ i) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ h)
    (fun i hi ↦ ⟨i, ?_, rfl⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.ne'
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact lt_of_le_of_ne (hpsd.eigenvalues₀_nonneg i) hi.symm

/-- Any function `f : ℝ → M` vanishing at `0` sums over all sorted eigenvalues of a
positive-semidefinite matrix `A` to its sum over the first `A.rank` eigenvalues. -/
theorem IsHermitian.sum_eigenvalues₀_eq_sum_fin_rank_of_posSemidef {M : Type*} [AddCommMonoid M]
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) {f : ℝ → M} (hf0 : f 0 = 0) :
    ∑ i : Fin (Fintype.card n), f (hA.isHermitian.eigenvalues₀ i) =
      ∑ i : Fin A.rank,
        f (hA.isHermitian.eigenvalues₀ ⟨i.val, lt_of_lt_of_le i.isLt A.rank_le_card_height⟩) := by
  let e := finCongr (Nat.add_sub_of_le A.rank_le_card_height)
  rw [← Fintype.sum_equiv e (fun j ↦ f (hA.isHermitian.eigenvalues₀ (e j)))
    (fun i ↦ f (hA.isHermitian.eigenvalues₀ i)) fun _ ↦ rfl, Fin.sum_univ_add]
  have hzero : ∑ j : Fin (Fintype.card n - A.rank),
      f (hA.isHermitian.eigenvalues₀ (e (Fin.natAdd A.rank j))) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      rw [hA.eigenvalues₀_eq_zero_of_rank_le le_rfl _ (by simp [e]), hf0]
  rw [hzero, add_zero]
  exact Finset.sum_congr rfl fun i _ ↦
    congrArg (fun j ↦ f (hA.isHermitian.eigenvalues₀ j)) (Fin.ext (by simp [e]))

/-- Any function `f : ℝ → M` taking value `1` at `0` has product over all sorted eigenvalues of a
positive-semidefinite matrix `A` equal to its product over the first `A.rank` eigenvalues. -/
theorem IsHermitian.prod_eigenvalues₀_eq_prod_fin_rank_of_posSemidef {M : Type*} [CommMonoid M]
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) {f : ℝ → M} (hf0 : f 0 = 1) :
    ∏ i : Fin (Fintype.card n), f (hA.isHermitian.eigenvalues₀ i) =
      ∏ i : Fin A.rank,
        f (hA.isHermitian.eigenvalues₀ ⟨i.val, lt_of_lt_of_le i.isLt A.rank_le_card_height⟩) := by
  let e := finCongr (Nat.add_sub_of_le A.rank_le_card_height)
  rw [← Fintype.prod_equiv e (fun j ↦ f (hA.isHermitian.eigenvalues₀ (e j)))
    (fun i ↦ f (hA.isHermitian.eigenvalues₀ i)) fun _ ↦ rfl, Fin.prod_univ_add]
  have hone : ∏ j : Fin (Fintype.card n - A.rank),
      f (hA.isHermitian.eigenvalues₀ (e (Fin.natAdd A.rank j))) = 1 :=
    Finset.prod_eq_one fun j _ ↦ by
      rw [hA.eigenvalues₀_eq_zero_of_rank_le le_rfl _ (by simp [e]), hf0]
  rw [hone, mul_one]
  exact Finset.prod_congr rfl fun i _ ↦
    congrArg (fun j ↦ f (hA.isHermitian.eigenvalues₀ j)) (Fin.ext (by simp [e]))

/-- For a positive-semidefinite matrix `A`, `A.moorePenroseInverse.trace` equals the sum of
reciprocals of its first `A.rank` sorted eigenvalues, cast into `𝕜`. -/
theorem IsHermitian.trace_moorePenroseInverse_eq_sum_inv_of_rank {A : Matrix n n 𝕜}
    (hA : A.PosSemidef) :
    A.moorePenroseInverse.trace =
      ∑ i : Fin A.rank,
        ((hA.isHermitian.eigenvalues₀
          ⟨i.val, lt_of_lt_of_le i.isLt A.rank_le_card_height⟩)⁻¹ : 𝕜) := by
  rw [hA.isHermitian.trace_moorePenroseInverse_eq_sum_inv]
  exact IsHermitian.sum_eigenvalues₀_eq_sum_fin_rank_of_posSemidef hA
    (f := fun x : ℝ ↦ (x : 𝕜)⁻¹) (by simp)

/-- Real-part rank-truncated trace formula for the pseudoinverse of a positive-semidefinite matrix.
-/
theorem IsHermitian.re_trace_moorePenroseInverse_eq_sum_inv_of_rank {A : Matrix n n 𝕜}
    (hA : A.PosSemidef) :
    RCLike.re A.moorePenroseInverse.trace =
      ∑ i : Fin A.rank,
        (hA.isHermitian.eigenvalues₀ ⟨i.val, lt_of_lt_of_le i.isLt A.rank_le_card_height⟩)⁻¹ := by
  rw [hA.isHermitian.re_trace_moorePenroseInverse]
  exact IsHermitian.sum_eigenvalues₀_eq_sum_fin_rank_of_posSemidef hA
    (f := fun x : ℝ ↦ x⁻¹) _root_.inv_zero

/-- For a real symmetric positive-semidefinite matrix `A`, `A.moorePenroseInverse.trace` equals
the sum of reciprocals of its first `A.rank` sorted eigenvalues. -/
theorem IsHermitian.trace_moorePenroseInverse_real_eq_sum_inv_of_rank {A : Matrix n n ℝ}
    (hA : A.PosSemidef) :
    A.moorePenroseInverse.trace =
      ∑ i : Fin A.rank,
        (hA.isHermitian.eigenvalues₀ ⟨i.val, lt_of_lt_of_le i.isLt A.rank_le_card_height⟩)⁻¹ :=
  IsHermitian.re_trace_moorePenroseInverse_eq_sum_inv_of_rank hA

/-- For a positive-semidefinite matrix `A`, the product of its nonzero sorted eigenvalues equals the
product of its first `A.rank` sorted eigenvalues. -/
theorem IsHermitian.prod_nonzero_eigenvalues₀_eq_of_posSemidef_rank {A : Matrix n n 𝕜}
    (hA : A.PosSemidef) :
    ∏ i ∈ Finset.univ.filter (fun i ↦ hA.isHermitian.eigenvalues₀ i ≠ 0),
        hA.isHermitian.eigenvalues₀ i =
      ∏ i : Fin A.rank,
        hA.isHermitian.eigenvalues₀ ⟨i.val, lt_of_lt_of_le i.isLt A.rank_le_card_height⟩ := by
  refine Finset.prod_bij
    (fun (i : Fin (Fintype.card n)) hi ↦
      ⟨i.val, (hA.eigenvalues₀_ne_zero_iff_lt_rank i).mp (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ hij ↦ Fin.ext (congrArg (Fin.val (n := A.rank)) hij))
    (fun j _ ↦ ⟨⟨j.val, lt_of_lt_of_le j.isLt A.rank_le_card_height⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hA.eigenvalues₀_ne_zero_iff_lt_rank _).mpr j.isLt⟩,
      Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)

/-- The product of the first `A.rank` sorted eigenvalues of a positive-semidefinite matrix is
strictly positive. -/
theorem PosSemidef.prod_fin_rank_eigenvalues₀_pos {A : Matrix n n 𝕜} (hA : A.PosSemidef) :
    0 < ∏ i : Fin A.rank,
      hA.isHermitian.eigenvalues₀ ⟨i.val, lt_of_lt_of_le i.isLt A.rank_le_card_height⟩ :=
  Finset.prod_pos fun i _ ↦ (hA.eigenvalues₀_pos_iff _).mpr i.isLt

/-- The real part of the trace of the pseudoinverse of a positive-semidefinite matrix is
nonnegative. -/
theorem PosSemidef.re_trace_moorePenroseInverse_nonneg {A : Matrix n n 𝕜}
    (hA : A.PosSemidef) :
    0 ≤ RCLike.re A.moorePenroseInverse.trace := by
  rw [IsHermitian.re_trace_moorePenroseInverse_eq_sum_inv_of_rank hA]
  exact Finset.sum_nonneg fun i _ ↦
    inv_nonneg.mpr (le_of_lt ((hA.eigenvalues₀_pos_iff _).mpr i.isLt))

end PosSemidefRankCutoff

section Witnesses

private lemma fin_two_antitone {a b : ℝ} (hab : b ≤ a) :
    Antitone (fun i : Fin 2 ↦ if i = 0 then a else b) := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all

private lemma fin_three_antitone {a b c : ℝ} (hab : b ≤ a) (hbc : c ≤ b) :
    Antitone (fun i : Fin 3 ↦ if i = 0 then a else if i = 1 then b else c) := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [le_trans hbc hab]

private lemma sum_fin_rank_two {g : Fin (Fintype.card (Fin 3)) → ℝ} {r : ℕ} (hr : r = 2)
    (h : r ≤ Fintype.card (Fin 3)) :
    (∑ i : Fin r, g ⟨i.val, lt_of_lt_of_le i.isLt h⟩) = g 0 + g 1 := by
  subst hr; rw [Fin.sum_univ_two]; rfl

private lemma prod_fin_rank_two {g : Fin (Fintype.card (Fin 3)) → ℝ} {r : ℕ} (hr : r = 2)
    (h : r ≤ Fintype.card (Fin 3)) :
    (∏ i : Fin r, g ⟨i.val, lt_of_lt_of_le i.isLt h⟩) = g 0 * g 1 := by
  subst hr; rw [Fin.prod_univ_two]; rfl

/-- Explicit `Fin 2` witnesses over `ℝ`: non-singular symmetric positive-definite `A` with
eigenvalues `3, 1` (`det = 3`, `trace = 4`, `rank = 2`, `A⁺.trace = 4 / 3`) and singular rank-1
positive-semidefinite `B` with eigenvalues `2, 0` (`det = 0`, `trace = 2`, `rank = 1`,
`B⁺.trace = 1 / 2`). -/
theorem exists_pseudoInverseTrace_witness_fin_two :
    ∃ (A B : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.IsHermitian) (hB : B.IsHermitian),
      A.PosDef ∧ A.det = 3 ∧ A.trace = 4 ∧ A.rank = 2 ∧
      hA.eigenvalues₀ = (fun i : Fin 2 ↦ if i = 0 then 3 else 1) ∧
      A.moorePenroseInverse.trace = (4 : ℝ) / 3 ∧
      B.PosSemidef ∧ B.det = 0 ∧ B.trace = 2 ∧ B.rank = 1 ∧
      hB.eigenvalues₀ = (fun i : Fin 2 ↦ if i = 0 then 2 else 0) ∧
      B.moorePenroseInverse.trace = (2 : ℝ)⁻¹ := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else 1
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  have hA : A.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hB : B.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  let dA : Fin 2 → ℝ := fun i ↦ if i = 0 then 3 else 1
  let dB : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 0
  have heigA : hA.eigenvalues₀ = dA := by
    refine hA.eigenvalues₀_eq_of_charpoly_prod_antitone (fin_two_antitone (by norm_num)) ?_
    change A.charpoly = ∏ j : Fin 2, (Polynomial.X - Polynomial.C (dA j))
    rw [Matrix.charpoly, Matrix.det_fin_two, Fin.prod_univ_two]
    simp [A, dA, Matrix.charmatrix, map_ofNat]; ring
  have heigB : hB.eigenvalues₀ = dB := by
    refine hB.eigenvalues₀_eq_of_charpoly_prod_antitone (fin_two_antitone (by norm_num)) ?_
    change B.charpoly = ∏ j : Fin 2, (Polynomial.X - Polynomial.C (dB j))
    rw [Matrix.charpoly, Matrix.det_fin_two, Fin.prod_univ_two]
    simp [B, dB, Matrix.charmatrix, map_ofNat]; ring
  refine ⟨A, B, hA, hB, ?_, ?_, ?_, ?_, heigA, ?_, ?_, ?_, ?_, ?_, heigB, ?_⟩
  · exact hA.posDef_iff_eigenvalues₀_pos.mpr fun (i : Fin 2) ↦ by
      rw [heigA]; fin_cases i <;> norm_num [dA]
  · rw [show A.det = ∏ i : Fin 2, hA.eigenvalues₀ i from hA.re_det_eq_prod_eigenvalues₀, heigA,
      Fin.prod_univ_two]; norm_num [dA]
  · rw [← show (∑ i : Fin 2, hA.eigenvalues₀ i) = A.trace from hA.sum_eigenvalues₀_eq_re_trace,
      heigA, Fin.sum_univ_two]; norm_num [dA]
  · classical
    rw [← hA.card_eigenvalues₀_ne_zero_eq_rank, heigA]
    change #{i : Fin 2 | dA i ≠ 0} = 2; rw [Finset.card_filter, Fin.sum_univ_two]; norm_num [dA]
  · rw [show A.moorePenroseInverse.trace = ∑ i : Fin 2, (hA.eigenvalues₀ i)⁻¹ from
      hA.re_trace_moorePenroseInverse, heigA, Fin.sum_univ_two]; norm_num [dA]
  · exact hB.posSemidef_iff_eigenvalues₀_nonneg.mpr fun (i : Fin 2) ↦ by
      rw [heigB]; fin_cases i <;> norm_num [dB]
  · rw [show B.det = ∏ i : Fin 2, hB.eigenvalues₀ i from hB.re_det_eq_prod_eigenvalues₀, heigB,
      Fin.prod_univ_two]; norm_num [dB]
  · rw [← show (∑ i : Fin 2, hB.eigenvalues₀ i) = B.trace from hB.sum_eigenvalues₀_eq_re_trace,
      heigB, Fin.sum_univ_two]; norm_num [dB]
  · classical
    rw [← hB.card_eigenvalues₀_ne_zero_eq_rank, heigB]
    change #{i : Fin 2 | dB i ≠ 0} = 1; rw [Finset.card_filter, Fin.sum_univ_two]; norm_num [dB]
  · rw [show B.moorePenroseInverse.trace = ∑ i : Fin 2, (hB.eigenvalues₀ i)⁻¹ from
      hB.re_trace_moorePenroseInverse, heigB, Fin.sum_univ_two]; norm_num [dB]

/-- Explicit `Fin 3` witnesses over `ℝ`: singular path-graph Laplacian `L` with eigenvalues
`3, 1, 0` (`det = 0`, `trace = 4`, `rank = 2`, `L⁺.trace = 4 / 3`, nonzero-eigenvalue product `3`),
and non-singular shifted Laplacian `A = L + 1` with eigenvalues `4, 2, 1` (`det = 8`, `trace = 7`,
`rank = 3`, `A⁺.trace = 7 / 4`). -/
theorem exists_pseudoInverseTrace_witness_fin_three :
    ∃ (L A : Matrix (Fin 3) (Fin 3) ℝ) (hL : L.IsHermitian) (hA : A.IsHermitian),
      L.PosSemidef ∧ L.det = 0 ∧ L.trace = 4 ∧ L.rank = 2 ∧
      hL.eigenvalues₀ = (fun i : Fin 3 ↦ if i = 0 then 3 else if i = 1 then 1 else 0) ∧
      L.moorePenroseInverse.trace = (4 : ℝ) / 3 ∧
      (∏ i : Fin L.rank,
        hL.eigenvalues₀ ⟨i.val, lt_of_lt_of_le i.isLt L.rank_le_card_height⟩) = 3 ∧
      A.PosDef ∧ A.det = 8 ∧ A.trace = 7 ∧ A.rank = 3 ∧
      hA.eigenvalues₀ = (fun i : Fin 3 ↦ if i = 0 then 4 else if i = 1 then 2 else 1) ∧
      A.moorePenroseInverse.trace = (7 : ℝ) / 4 := by
  let L : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
    if i = j then (if i = 1 then 2 else 1)
    else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -1 else 0
  let A : Matrix (Fin 3) (Fin 3) ℝ := L + 1
  have hL : L.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [L]
  have hA : A.IsHermitian := hL.add isHermitian_one
  let dL : Fin 3 → ℝ := fun i ↦ if i = 0 then 3 else if i = 1 then 1 else 0
  let dA : Fin 3 → ℝ := fun i ↦ if i = 0 then 4 else if i = 1 then 2 else 1
  have heigL : hL.eigenvalues₀ = dL := by
    refine hL.eigenvalues₀_eq_of_charpoly_prod_antitone
      (fin_three_antitone (by norm_num) (by norm_num)) ?_
    change L.charpoly = ∏ j : Fin 3, (Polynomial.X - Polynomial.C (dL j))
    rw [Matrix.charpoly, Matrix.det_fin_three, Fin.prod_univ_three]
    simp [L, dL, Matrix.charmatrix, map_ofNat]; ring
  have heigA : hA.eigenvalues₀ = dA := by
    refine hA.eigenvalues₀_eq_of_charpoly_prod_antitone
      (fin_three_antitone (by norm_num) (by norm_num)) ?_
    change A.charpoly = ∏ j : Fin 3, (Polynomial.X - Polynomial.C (dA j))
    rw [Matrix.charpoly, Matrix.det_fin_three, Fin.prod_univ_three]
    simp [A, L, dA, Matrix.charmatrix, map_ofNat]; ring
  have hL_psd : L.PosSemidef := hL.posSemidef_iff_eigenvalues₀_nonneg.mpr fun (i : Fin 3) ↦ by
    rw [heigL]; fin_cases i <;> norm_num [dL]
  have hL_rk : L.rank = 2 := by
    classical
    rw [← hL.card_eigenvalues₀_ne_zero_eq_rank, heigL]
    change #{i : Fin 3 | dL i ≠ 0} = 2; rw [Finset.card_filter, Fin.sum_univ_three]; norm_num [dL]
  refine ⟨L, A, hL, hA, hL_psd, ?_, ?_, hL_rk, heigL, ?_, ?_, ?_, ?_, ?_, ?_, heigA, ?_⟩
  · rw [show L.det = ∏ i : Fin 3, hL.eigenvalues₀ i from hL.re_det_eq_prod_eigenvalues₀, heigL,
      Fin.prod_univ_three]; norm_num [dL]
  · rw [← show (∑ i : Fin 3, hL.eigenvalues₀ i) = L.trace from hL.sum_eigenvalues₀_eq_re_trace,
      heigL, Fin.sum_univ_three]; norm_num [dL]
  · rw [IsHermitian.trace_moorePenroseInverse_real_eq_sum_inv_of_rank hL_psd, heigL,
      sum_fin_rank_two (g := fun i ↦ (dL i)⁻¹) hL_rk L.rank_le_card_height]
    change (dL 0)⁻¹ + (dL 1)⁻¹ = 4 / 3; norm_num [dL]
  · rw [heigL, prod_fin_rank_two (g := dL) hL_rk L.rank_le_card_height]
    change dL 0 * dL 1 = 3; norm_num [dL]
  · exact hA.posDef_iff_eigenvalues₀_pos.mpr fun (i : Fin 3) ↦ by
      rw [heigA]; fin_cases i <;> norm_num [dA]
  · rw [show A.det = ∏ i : Fin 3, hA.eigenvalues₀ i from hA.re_det_eq_prod_eigenvalues₀, heigA,
      Fin.prod_univ_three]; norm_num [dA]
  · rw [← show (∑ i : Fin 3, hA.eigenvalues₀ i) = A.trace from hA.sum_eigenvalues₀_eq_re_trace,
      heigA, Fin.sum_univ_three]; norm_num [dA]
  · classical
    rw [← hA.card_eigenvalues₀_ne_zero_eq_rank, heigA]
    change #{i : Fin 3 | dA i ≠ 0} = 3; rw [Finset.card_filter, Fin.sum_univ_three]; norm_num [dA]
  · rw [show A.moorePenroseInverse.trace = ∑ i : Fin 3, (hA.eigenvalues₀ i)⁻¹ from
      hA.re_trace_moorePenroseInverse, heigA, Fin.sum_univ_three]; norm_num [dA]

end Witnesses

end Matrix
