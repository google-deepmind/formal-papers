/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.ExteriorPower.Basis

import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import TauCeti.LinearAlgebra.Charpoly.Quotient
import TauCeti.LinearAlgebra.ExtensionBasis
import TauCeti.LinearAlgebra.ExteriorPower.BaseChange
import TauCeti.LinearAlgebra.ExteriorPower.Basis

/-!
# Triangularization and Characteristic Polynomials of Exterior Powers

This module establishes upper triangularization of endomorphisms whose characteristic polynomial
splits over a field, together with the induced upper-triangularity and characteristic-polynomial
factorization on exterior powers, proved under standard Lean axioms:

1. **Upper triangularization under splitting**: over any field `K`, every endomorphism
   `f : Module.End K V` of a finite-dimensional space `V` whose characteristic polynomial
   `f.charpoly` splits admits an ordered basis `b : Module.Basis (Fin (Module.finrank K V)) K V`
   in which `LinearMap.toMatrix b b f` is upper triangular. Over any commutative ring `R`, any
   finite ordered basis in which `LinearMap.toMatrix b b f` is upper triangular yields
   `f.charpoly = ∏ i, (X - C (LinearMap.toMatrix b b f i i))`, and over an integral domain `R`
   identifies `f.charpoly.roots` with the multiset of diagonal entries.
2. **Upper-triangularity and characteristic polynomial of `exteriorPower.map p f`**: ordering
   `p`-element subsets of `Fin n` by their binary weight `∑ i ∈ s, 2 ^ (i : ℕ)`, any endomorphism
   `f` whose matrix in a `Fin n`-indexed basis `b` is upper triangular induces an upper-triangular
   matrix on `⋀[R]^p M` in the exterior-power basis `b.exteriorPower p`, with diagonal entries
   `∏ i ∈ s, LinearMap.toMatrix b b f i i` and characteristic polynomial
   `∏ s, (X - C (∏ i ∈ s, LinearMap.toMatrix b b f i i))`.
3. **Base change, splitting, and roots of exterior-power characteristic polynomials**:
   compatibility with scalar extension, the split-polynomial factorization of
   `(exteriorPower.map p f).charpoly` into linear factors over `p`-element submultisets of
   `f.charpoly.roots` over arbitrary integral domains and algebraically closed fields, together
   with root and eigenvalue characterizations.
4. **Non-vacuity and sharpness witnesses over `ℚ`**: a non-diagonal upper-triangular `3 × 3` matrix
   on `Fin 3 → ℚ`, a `2 × 2` nilpotent Jordan shear whose second exterior power has characteristic
   polynomial `X`, and the `2 × 2` quarter-turn rotation witnessing necessity of the splitting
   hypothesis.

## Main results

* `LinearMap.exists_basis_isUpperTriangular_of_splits`
* `LinearMap.charpoly_eq_prod_X_sub_diag_of_isUpperTriangular`
* `LinearMap.roots_charpoly_eq_diag_of_isUpperTriangular`
* `LinearMap.toMatrix_exteriorPower_map_eq_zero_of_isUpperTriangular`
* `LinearMap.toMatrix_exteriorPower_map_diag_of_isUpperTriangular`
* `LinearMap.charpoly_exteriorPower_map_of_isUpperTriangular`
* `LinearMap.charpoly_exteriorPower_map_baseChange`
* `LinearMap.charpoly_exteriorPower_map_of_splits`
* `LinearMap.splits_charpoly_exteriorPower_map_of_splits`
* `LinearMap.roots_charpoly_exteriorPower_map_of_splits`
* `LinearMap.charpoly_exteriorPower_map`
* `LinearMap.roots_charpoly_exteriorPower_map`
* `LinearMap.isRoot_charpoly_exteriorPower_map_iff_of_splits`
* `LinearMap.isRoot_charpoly_exteriorPower_map_iff`
* `LinearMap.hasEigenvalue_exteriorPower_map_iff_of_splits`
* `LinearMap.hasEigenvalue_exteriorPower_map_iff`
* `LinearMap.exteriorPower_charpoly_upperTriangular_fin_three_rat_witness`
* `LinearMap.exteriorPower_charpoly_nilpotent_jordan_fin_two_rat_witness`
* `LinearMap.exteriorPower_charpoly_quarterTurn_non_split_rat_witness`

## References

* N. Bourbaki, *Algebra. I. Chapters 1–3*, Springer-Verlag, Berlin, 1998, ISBN 3-540-64243-9.
* F. R. Gantmacher, *The Theory of Matrices*, Chelsea Publishing Company, New York, 1959/1984.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, Cambridge,
  2013, doi:10.1017/cbo9781139020411, ISBN 978-0-521-54823-6.
* S. Lang, *Algebra*, rev. 3rd ed., Graduate Texts in Mathematics 211, Springer-Verlag, New York,
  2002, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
* John Cullinan, *Unisingular Specht Modules*, arXiv:2406.16558 (2024) (source licensed under CC
  BY 4.0).

## Tags

characteristic polynomial, upper triangularization, exterior power, compound matrix, eigenvalue
-/

public section

open Polynomial
open scoped TensorProduct

namespace LinearMap

/-! ### 1. Triangularization under splitting -/

section Triangularization

private lemma exists_basis_isUpperTriangular_of_splits_aux (d : ℕ) {K : Type*} [Field K] :
    ∀ {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V],
      Module.finrank K V = d → ∀ (f : Module.End K V), f.charpoly.Splits →
      ∃ b : Module.Basis (Fin d) K V, (LinearMap.toMatrix b b f).IsUpperTriangular := by
  induction d with
  | zero =>
    intro V _ _ _ hd f _
    refine ⟨Module.finBasisOfFinrankEq K V hd, ?_⟩
    intro i
    exact Fin.elim0 i
  | succ d ih =>
    intro V _ _ _ hd f hf
    have hdeg_pos : 0 < f.charpoly.degree := by
      rw [← Polynomial.natDegree_pos_iff_degree_pos, LinearMap.charpoly_natDegree, hd]
      exact Nat.succ_pos d
    have hdeg : f.charpoly.degree ≠ 0 := ne_of_gt hdeg_pos
    obtain ⟨μ, hμ⟩ := hf.exists_eval_eq_zero hdeg
    have heig : f.HasEigenvalue μ := (Module.End.hasEigenvalue_iff_isRoot_charpoly f μ).mpr hμ
    obtain ⟨v, hv⟩ := heig.exists_hasEigenvector
    have hv0 : v ≠ 0 := hv.2
    have hfv : f v = μ • v := hv.apply_eq_smul
    let P : Submodule K V := K ∙ v
    have hfP : P ≤ P.comap f := by
      intro x hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
      rw [Submodule.mem_comap, map_smul, hfv, smul_smul]
      exact Submodule.smul_mem P (c * μ) (Submodule.subset_span (Set.mem_singleton v))
    have hPrank : Module.finrank K P = 1 := finrank_span_singleton hv0
    have hQrank : Module.finrank K (V ⧸ P) = d := by
      have hadd := Submodule.finrank_quotient_add_finrank P
      omega
    have hdvd : (P.mapQ P f hfP).charpoly ∣ f.charpoly := by
      rw [LinearMap.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ P f hfP]
      exact dvd_mul_left _ _
    have hQsplits : (P.mapQ P f hfP).charpoly.Splits :=
      hf.of_dvd f.charpoly_monic.ne_zero hdvd
    obtain ⟨bq, hbq⟩ := ih hQrank (P.mapQ P f hfP) hQsplits
    let bp : Module.Basis (Fin 1) K P := Module.finBasisOfFinrankEq K P hPrank
    have hbp : (LinearMap.toMatrixAlgEquiv bp
        (f.restrict fun _ hx ↦ Submodule.mem_comap.mp (hfP hx))).IsUpperTriangular := by
      intro i j hij
      exfalso
      omega
    have hbq' : (LinearMap.toMatrixAlgEquiv bq (P.mapQ P f hfP)).IsUpperTriangular := hbq
    have hext := TauCeti.toMatrixAlgEquiv_extensionBasis_isUpperTriangular P bp bq hfP hbp hbq'
    let e : Fin (1 + d) ≃ Fin (d + 1) := finCongr (Nat.add_comm 1 d)
    refine ⟨(TauCeti.extensionBasis P bp bq).reindex e, ?_⟩
    intro i j hij
    have hij' : e.symm j < e.symm i := by
      rw [Fin.lt_def, finCongr_symm_apply_coe, finCongr_symm_apply_coe]
      exact hij
    rw [LinearMap.toMatrix_apply, Module.Basis.reindex_apply, Module.Basis.repr_reindex_apply,
      ← LinearMap.toMatrixAlgEquiv_apply]
    exact hext hij'

/-- Over any field `K`, every endomorphism `f` of a finite-dimensional space `V` whose
characteristic polynomial splits admits an ordered basis `b` of `V` indexed by
`Fin (Module.finrank K V)` in which `LinearMap.toMatrix b b f` is upper triangular. -/
theorem exists_basis_isUpperTriangular_of_splits {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (f : Module.End K V) (hf : f.charpoly.Splits) :
    ∃ b : Module.Basis (Fin (Module.finrank K V)) K V,
      (LinearMap.toMatrix b b f).IsUpperTriangular :=
  exists_basis_isUpperTriangular_of_splits_aux (Module.finrank K V) rfl f hf

/-- If `f : Module.End R M` has an upper-triangular matrix in a finite ordered basis `b`, then
its characteristic polynomial factors as `∏ i, (X - C (LinearMap.toMatrix b b f i i))`. -/
theorem charpoly_eq_prod_X_sub_diag_of_isUpperTriangular {R M ι : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
    [Fintype ι] [LinearOrder ι] (b : Module.Basis ι R M) (f : Module.End R M)
    (h : (LinearMap.toMatrix b b f).IsUpperTriangular) :
    f.charpoly = ∏ i : ι, (X - C (LinearMap.toMatrix b b f i i)) := by
  rw [← LinearMap.charpoly_toMatrix f b]
  exact Matrix.charpoly_of_isUpperTriangular (LinearMap.toMatrix b b f) h

/-- If `f : Module.End R M` over an integral domain `R` has an upper-triangular matrix in a
finite ordered basis `b`, then the multiset `f.charpoly.roots` equals the multiset of diagonal
entries of `LinearMap.toMatrix b b f`. -/
theorem roots_charpoly_eq_diag_of_isUpperTriangular {R M ι : Type*} [CommRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
    [Fintype ι] [LinearOrder ι] (b : Module.Basis ι R M) (f : Module.End R M)
    (h : (LinearMap.toMatrix b b f).IsUpperTriangular) :
    f.charpoly.roots = (Finset.univ : Finset ι).val.map fun i ↦ LinearMap.toMatrix b b f i i := by
  rw [charpoly_eq_prod_X_sub_diag_of_isUpperTriangular b f h, Finset.prod_eq_multiset_prod]
  have hmap : (Finset.univ : Finset ι).val.map (fun i ↦ X - C (LinearMap.toMatrix b b f i i)) =
      ((Finset.univ : Finset ι).val.map fun i ↦ LinearMap.toMatrix b b f i i).map
        (fun a ↦ X - C a) := by
    rw [Multiset.map_map]
    rfl
  rw [hmap]
  exact Polynomial.roots_multiset_prod_X_sub_C _

end Triangularization

/-! ### 2. Upper-triangularity and characteristic polynomial of `exteriorPower.map` -/

section ExteriorUpperTriangular

private def finsetBitWeight {n p : ℕ} (s : Set.powersetCard (Fin n) p) : ℕ :=
  ∑ i ∈ (s : Finset (Fin n)), 2 ^ (i : ℕ)

private lemma sum_two_pow_lt_two_pow {A : Finset ℕ} {m : ℕ} (hA : ∀ x ∈ A, x < m) :
    ∑ x ∈ A, 2 ^ x < 2 ^ m := by
  have hsub : A ⊆ Finset.range m := fun x hx ↦ Finset.mem_range.mpr (hA x hx)
  calc
    ∑ x ∈ A, 2 ^ x ≤ ∑ x ∈ Finset.range m, 2 ^ x :=
      Finset.sum_le_sum_of_subset hsub
    _ < 2 ^ m := by
      clear hA hsub A
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, pow_succ']
        omega

private lemma sum_two_pow_ne_of_max_mem_sdiff {A B : Finset ℕ} {m : ℕ}
    (hmBA : m ∈ B \ A) (hmax : ∀ x ∈ A \ B ∪ (B \ A), x ≤ m) :
    ∑ x ∈ A, 2 ^ x ≠ ∑ x ∈ B, 2 ^ x := by
  intro hAB
  have hmB : m ∈ B := (Finset.mem_sdiff.mp hmBA).1
  have hmA : m ∉ A := (Finset.mem_sdiff.mp hmBA).2
  have hsplit : ∀ C : Finset ℕ,
      ∑ x ∈ C, 2 ^ x =
        ∑ x ∈ C.filter (· < m), 2 ^ x + ∑ x ∈ C.filter (m ≤ ·), 2 ^ x := by
    intro C
    rw [← Finset.sum_filter_add_sum_filter_not C (· < m)]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext x
    simp [not_lt]
  have hge_eq : A.filter (m ≤ ·) = (B.filter (m ≤ ·)).erase m := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hxA, hmx⟩
      refine ⟨?_, ?_, hmx⟩
      · rintro rfl
        exact hmA hxA
      · by_contra hxB
        have hxm : x ≤ m := hmax x (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxA, hxB⟩))
        have hxeq : x = m := le_antisymm hxm hmx
        subst hxeq
        exact hmA hxA
    · rintro ⟨hxne, hxB, hmx⟩
      refine ⟨?_, hmx⟩
      by_contra hxA
      have hxm : x ≤ m := hmax x (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxB, hxA⟩))
      exact hxne (le_antisymm hxm hmx)
  have hm_mem_ge : m ∈ B.filter (m ≤ ·) := Finset.mem_filter.mpr ⟨hmB, le_rfl⟩
  have hsum_ge_B :
      ∑ x ∈ B.filter (m ≤ ·), 2 ^ x =
        2 ^ m + ∑ x ∈ (B.filter (m ≤ ·)).erase m, 2 ^ x :=
    (Finset.add_sum_erase _ _ hm_mem_ge).symm
  have hlow : ∑ x ∈ A.filter (· < m), 2 ^ x < 2 ^ m :=
    sum_two_pow_lt_two_pow fun x hx ↦ (Finset.mem_filter.mp hx).2
  have hA_eq := hsplit A
  have hB_eq := hsplit B
  rw [hge_eq] at hA_eq
  rw [hsum_ge_B] at hB_eq
  omega

private theorem finsetBitWeight_injective {n p : ℕ} :
    Function.Injective (finsetBitWeight (n := n) (p := p)) := by
  intro s t hst
  by_contra hne
  let sN : Finset ℕ := (s : Finset (Fin n)).map ⟨Fin.val, Fin.val_injective⟩
  let tN : Finset ℕ := (t : Finset (Fin n)).map ⟨Fin.val, Fin.val_injective⟩
  have hneN : sN ≠ tN := by
    intro heq
    apply hne
    apply Subtype.ext
    ext i
    have hmem : (i : ℕ) ∈ sN ↔ (i : ℕ) ∈ tN := by rw [heq]
    simpa [sN, tN] using hmem
  have hsN : finsetBitWeight s = ∑ x ∈ sN, 2 ^ x := by
    simp [finsetBitWeight, sN, Finset.sum_map]
  have htN : finsetBitWeight t = ∑ x ∈ tN, 2 ^ x := by
    simp [finsetBitWeight, tN, Finset.sum_map]
  have hsum : ∑ x ∈ sN, 2 ^ x = ∑ x ∈ tN, 2 ^ x := by rw [← hsN, ← htN, hst]
  let D : Finset ℕ := (sN \ tN) ∪ (tN \ sN)
  have hDne : D.Nonempty := by
    by_contra hDe
    rw [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty, Finset.sdiff_eq_empty_iff_subset,
      Finset.sdiff_eq_empty_iff_subset] at hDe
    exact hneN (Finset.Subset.antisymm hDe.1 hDe.2)
  let m : ℕ := D.max' hDne
  have hmD : m ∈ D := Finset.max'_mem D hDne
  have hmaxD : ∀ x ∈ D, x ≤ m := fun x hx ↦ Finset.le_max' D x hx
  rcases Finset.mem_union.mp hmD with hm_st | hm_ts
  · exact sum_two_pow_ne_of_max_mem_sdiff hm_st (fun x hx ↦ hmaxD x (Finset.mem_union.mp hx |>.elim
      (fun h ↦ Finset.mem_union_right _ h) (fun h ↦ Finset.mem_union_left _ h))) hsum.symm
  · exact sum_two_pow_ne_of_max_mem_sdiff hm_ts hmaxD hsum

private lemma perm_le_imp_eq_one {p : ℕ} (σ : Equiv.Perm (Fin p))
    (h : ∀ i : Fin p, i ≤ σ i) : σ = 1 := by
  by_contra hne
  have hlt : ∃ i : Fin p, i < σ i := by
    by_contra! hall
    apply hne
    ext i
    exact le_antisymm (hall i) (h i)
  obtain ⟨i₀, hi₀⟩ := hlt
  have hsum_lt :
      ∑ i : Fin p, (i : ℕ) < ∑ i : Fin p, (σ i : ℕ) :=
    Finset.sum_lt_sum (fun i _ ↦ h i) ⟨i₀, Finset.mem_univ i₀, hi₀⟩
  have hsum_eq : ∑ i : Fin p, (σ i : ℕ) = ∑ i : Fin p, (i : ℕ) :=
    Equiv.sum_comp σ fun i : Fin p ↦ (i : ℕ)
  omega

private lemma minor_perm_le_of_isUpperTriangular {R : Type*} [CommRing R] {n p : ℕ}
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsUpperTriangular)
    (α β : Fin p ↪o Fin n) (σ : Equiv.Perm (Fin p))
    (hσ : ∀ i : Fin p, A (α i) (β (σ i)) ≠ 0) :
    ∀ k : Fin p, α k ≤ β k := by
  intro k
  by_contra! hlt
  have hmap : ∀ j ∈ Finset.Ici k, σ j ∈ Finset.Ioi k := by
    intro j hj
    rw [Finset.mem_Ioi]
    have hkj : k ≤ j := Finset.mem_Ici.mp hj
    have hαβ : α j ≤ β (σ j) := by
      by_contra! hbad
      exact hσ j (hA hbad)
    have hlt_β : β k < β (σ j) := lt_of_lt_of_le (lt_of_lt_of_le hlt (α.monotone hkj)) hαβ
    exact β.lt_iff_lt.mp hlt_β
  have hcard_le : (Finset.Ici k).card ≤ (Finset.Ioi k).card :=
    Finset.card_le_card_of_injOn σ hmap (fun _ _ _ _ h ↦ σ.injective h)
  have hssub : Finset.Ioi k ⊂ Finset.Ici k := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun x hx ↦ Finset.mem_Ici.mpr (le_of_lt (Finset.mem_Ioi.mp hx)), ?_⟩
    intro heq
    have hk : k ∈ Finset.Ici k := Finset.mem_Ici.mpr le_rfl
    rw [← heq, Finset.mem_Ioi] at hk
    exact lt_irrefl k hk
  exact absurd (Finset.card_lt_card hssub) (not_lt.mpr hcard_le)

/-- In the exterior-power basis `b.exteriorPower p` of a `Fin n`-basis `b`, if
`LinearMap.toMatrix b b f` is upper triangular, then the `(s, t)` matrix entry of
`exteriorPower.map p f` vanishes whenever the binary weight `∑ i ∈ t, 2 ^ (i : ℕ)` is strictly
less than `∑ i ∈ s, 2 ^ (i : ℕ)`. -/
theorem toMatrix_exteriorPower_map_eq_zero_of_isUpperTriangular {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] {n : ℕ} (b : Module.Basis (Fin n) R M)
    (f : Module.End R M) (h : (LinearMap.toMatrix b b f).IsUpperTriangular)
    (p : ℕ) {s t : Set.powersetCard (Fin n) p}
    (hst : (∑ i ∈ (t : Finset (Fin n)), 2 ^ (i : ℕ)) <
      ∑ i ∈ (s : Finset (Fin n)), 2 ^ (i : ℕ)) :
    LinearMap.toMatrix (b.exteriorPower p) (b.exteriorPower p)
      (_root_.exteriorPower.map p f) s t = 0 := by
  rw [Module.Basis.toMatrix_exteriorPower_map, Matrix.det_apply]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  by_cases hprod : (∏ i : Fin p,
      LinearMap.toMatrix b b f (Set.powersetCard.ofFinEmbEquiv.symm s i)
        (Set.powersetCard.ofFinEmbEquiv.symm t (σ i))) = 0
  · simp only [Matrix.of_apply]
    rw [hprod, smul_zero]
  · exfalso
    have hσ : ∀ i : Fin p,
        LinearMap.toMatrix b b f (Set.powersetCard.ofFinEmbEquiv.symm s i)
          (Set.powersetCard.ofFinEmbEquiv.symm t (σ i)) ≠ 0 := by
      intro i hi
      exact hprod (Finset.prod_eq_zero (Finset.mem_univ i) hi)
    have hle := minor_perm_le_of_isUpperTriangular h
      (Set.powersetCard.ofFinEmbEquiv.symm s) (Set.powersetCard.ofFinEmbEquiv.symm t) σ hσ
    have hsum_le : finsetBitWeight s ≤ finsetBitWeight t := by
      simp only [finsetBitWeight, ← Set.powersetCard.sum_comp_ofFinEmbEquiv_symm]
      exact Finset.sum_le_sum fun k _ ↦ Nat.pow_le_pow_right (by omega) (hle k)
    exact not_lt.mpr hsum_le hst

/-- In the exterior-power basis `b.exteriorPower p` of a `Fin n`-basis `b`, if
`LinearMap.toMatrix b b f` is upper triangular, then the `(s, s)` diagonal matrix entry of
`exteriorPower.map p f` equals the product `∏ i ∈ s, LinearMap.toMatrix b b f i i`. -/
theorem toMatrix_exteriorPower_map_diag_of_isUpperTriangular {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] {n : ℕ} (b : Module.Basis (Fin n) R M)
    (f : Module.End R M) (h : (LinearMap.toMatrix b b f).IsUpperTriangular)
    (p : ℕ) (s : Set.powersetCard (Fin n) p) :
    LinearMap.toMatrix (b.exteriorPower p) (b.exteriorPower p)
      (_root_.exteriorPower.map p f) s s =
      ∏ i ∈ (s : Finset (Fin n)), LinearMap.toMatrix b b f i i := by
  rw [Module.Basis.toMatrix_exteriorPower_map, Matrix.det_apply]
  rw [Finset.sum_eq_single 1]
  · simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, id_eq, Matrix.of_apply]
    exact Set.powersetCard.prod_comp_ofFinEmbEquiv_symm s fun i ↦ LinearMap.toMatrix b b f i i
  · intro σ _ hne
    have hnot : ¬ ∀ i : Fin p, i ≤ σ i := fun hle ↦ hne (perm_le_imp_eq_one σ hle)
    push Not at hnot
    obtain ⟨i₀, hi₀⟩ := hnot
    have hα : Set.powersetCard.ofFinEmbEquiv.symm s (σ i₀) <
        Set.powersetCard.ofFinEmbEquiv.symm s i₀ :=
      (Set.powersetCard.ofFinEmbEquiv.symm s).lt_iff_lt.mpr hi₀
    have hzero : LinearMap.toMatrix b b f (Set.powersetCard.ofFinEmbEquiv.symm s i₀)
        (Set.powersetCard.ofFinEmbEquiv.symm s (σ i₀)) = 0 := h hα
    have hprod : (∏ i : Fin p, (Matrix.of fun i j ↦
        LinearMap.toMatrix b b f (Set.powersetCard.ofFinEmbEquiv.symm s j)
          (Set.powersetCard.ofFinEmbEquiv.symm s i)) (σ i) i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (by simpa using hzero)
    rw [hprod, smul_zero]
  · intro hmem
    exact absurd (Finset.mem_univ (1 : Equiv.Perm (Fin p))) hmem

/-- If `f : Module.End R M` has an upper-triangular matrix in a `Fin n`-indexed basis `b`, then
`(exteriorPower.map p f).charpoly` factors as
`∏ s : Set.powersetCard (Fin n) p, (X - C (∏ i ∈ s, LinearMap.toMatrix b b f i i))`. -/
theorem charpoly_exteriorPower_map_of_isUpperTriangular {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M] {n : ℕ}
    (b : Module.Basis (Fin n) R M) (f : Module.End R M)
    (h : (LinearMap.toMatrix b b f).IsUpperTriangular) (p : ℕ) :
    (_root_.exteriorPower.map p f).charpoly =
      ∏ s : Set.powersetCard (Fin n) p,
        (X - C (∏ i ∈ (s : Finset (Fin n)), LinearMap.toMatrix b b f i i)) := by
  let instOrd : LinearOrder (Set.powersetCard (Fin n) p) :=
    LinearOrder.lift' finsetBitWeight finsetBitWeight_injective
  have htri : @Matrix.IsUpperTriangular (Set.powersetCard (Fin n) p) R _ instOrd.toLT
      (LinearMap.toMatrix (b.exteriorPower p) (b.exteriorPower p)
        (_root_.exteriorPower.map p f)) := by
    intro s t hts
    have hts' : finsetBitWeight t < finsetBitWeight s := hts
    exact toMatrix_exteriorPower_map_eq_zero_of_isUpperTriangular b f h p hts'
  rw [← LinearMap.charpoly_toMatrix (_root_.exteriorPower.map p f) (b.exteriorPower p),
    @Matrix.charpoly_of_isUpperTriangular _ _ _ _ _ instOrd _ htri]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  rw [toMatrix_exteriorPower_map_diag_of_isUpperTriangular b f h p s]

end ExteriorUpperTriangular

/-! ### 3. Base change, splitting, and roots of exterior-power characteristic polynomials -/

section BaseChangeAndSplits

private lemma prod_powersetCard_coe {α β : Type*} [Fintype α] [CommMonoid β]
    (p : ℕ) (g : Finset α → β) :
    (∏ s : Set.powersetCard α p, g (s : Finset α)) =
      ∏ s ∈ (Finset.univ : Finset α).powersetCard p, g s :=
  Finset.prod_bij (fun s _ ↦ (s : Finset α))
    (fun s _ ↦ Finset.mem_powersetCard_univ.mpr s.prop)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun s hs ↦ ⟨⟨s, Finset.mem_powersetCard_univ.mp hs⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

/-- Extending scalars along an `R`-algebra `A` commutes with the characteristic polynomial of
`exteriorPower.map p f`. -/
theorem charpoly_exteriorPower_map_baseChange {R : Type*} (A : Type*) {M : Type*} [CommRing R]
    [CommRing A] [Algebra R A] [AddCommGroup M] [Module R M] [Module.Free R M]
    [Module.Finite R M] (f : Module.End R M) (p : ℕ) :
    (_root_.exteriorPower.map p (f.baseChange A)).charpoly =
      (_root_.exteriorPower.map p f).charpoly.map (algebraMap R A) := by
  let e : (⋀[A]^p (A ⊗[R] M)) ≃ₗ[A] A ⊗[R] (⋀[R]^p M) :=
    (exteriorPower.baseChangeEquiv R M A p).symm
  have hconj : e.conj (_root_.exteriorPower.map p (f.baseChange A)) =
      (_root_.exteriorPower.map p f).baseChange A := by
    refine LinearMap.ext fun y ↦ ?_
    rw [LinearEquiv.conj_apply]
    simp [e, TauCeti.exteriorPower.baseChangeEquiv_symm_map]
  rw [← e.charpoly_conj (_root_.exteriorPower.map p (f.baseChange A)), hconj,
    LinearMap.charpoly_baseChange]

private lemma charpoly_exteriorPower_map_of_splits_field {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {f : Module.End K V}
    (hf : f.charpoly.Splits) (p : ℕ) :
    (_root_.exteriorPower.map p f).charpoly =
      ((f.charpoly.roots.powersetCard p).map fun s ↦ X - C s.prod).prod := by
  classical
  obtain ⟨b, hb⟩ := exists_basis_isUpperTriangular_of_splits f hf
  rw [charpoly_exteriorPower_map_of_isUpperTriangular b f hb p,
    roots_charpoly_eq_diag_of_isUpperTriangular b f hb,
    Multiset.powersetCard_map, Multiset.map_map]
  let d : Fin (Module.finrank K V) → K := fun i ↦ LinearMap.toMatrix b b f i i
  rw [prod_powersetCard_coe p (fun s ↦ X - C (∏ i ∈ s, d i)), Finset.prod_eq_multiset_prod,
    ← Finset.map_val_val_powersetCard (Finset.univ : Finset (Fin (Module.finrank K V))) p,
    Multiset.map_map]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun s _ ↦ ?_)
  dsimp only [Function.comp_def, d]
  rw [Finset.prod_eq_multiset_prod]

/-- Over an integral domain `R`, if `f.charpoly` splits, then the characteristic polynomial of
`exteriorPower.map p f` factors as
`((f.charpoly.roots.powersetCard p).map fun s ↦ X - C s.prod).prod`. -/
theorem charpoly_exteriorPower_map_of_splits {R M : Type*} [CommRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
    {f : Module.End R M} (hf : f.charpoly.Splits) (p : ℕ) :
    (_root_.exteriorPower.map p f).charpoly =
      ((f.charpoly.roots.powersetCard p).map fun s ↦ X - C s.prod).prod := by
  let K := FractionRing R
  have hinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  apply Polynomial.map_injective (algebraMap R K) hinj
  have hfK : (f.baseChange K).charpoly.Splits := by
    rw [LinearMap.charpoly_baseChange]
    exact hf.map (algebraMap R K)
  rw [← charpoly_exteriorPower_map_baseChange K f p,
    charpoly_exteriorPower_map_of_splits_field hfK p,
    LinearMap.charpoly_baseChange, hf.roots_map_of_injective hinj,
    Multiset.powersetCard_map, Multiset.map_map,
    Polynomial.map_multiset_prod, Multiset.map_map]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun s _ ↦ ?_)
  dsimp only [Function.comp_def]
  rw [← map_multiset_prod (algebraMap R K) s, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_C]

/-- Over an integral domain `R`, if `f.charpoly` splits, then `(exteriorPower.map p f).charpoly`
also splits. -/
theorem splits_charpoly_exteriorPower_map_of_splits {R M : Type*} [CommRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
    {f : Module.End R M} (hf : f.charpoly.Splits) (p : ℕ) :
    (_root_.exteriorPower.map p f).charpoly.Splits := by
  rw [charpoly_exteriorPower_map_of_splits hf p]
  refine Polynomial.Splits.multisetProd fun q hq ↦ ?_
  obtain ⟨s, -, rfl⟩ := Multiset.mem_map.mp hq
  exact Polynomial.Splits.X_sub_C s.prod

/-- Over an integral domain `R`, if `f.charpoly` splits, then the characteristic roots of
`exteriorPower.map p f` are the `p`-fold products of the characteristic roots of `f`, counted
with multiplicity. -/
theorem roots_charpoly_exteriorPower_map_of_splits {R M : Type*} [CommRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
    {f : Module.End R M} (hf : f.charpoly.Splits) (p : ℕ) :
    (_root_.exteriorPower.map p f).charpoly.roots =
      (f.charpoly.roots.powersetCard p).map Multiset.prod := by
  rw [charpoly_exteriorPower_map_of_splits hf p]
  have hmap : ((f.charpoly.roots.powersetCard p).map fun s ↦ X - C s.prod) =
      ((f.charpoly.roots.powersetCard p).map Multiset.prod).map fun a ↦ X - C a := by
    rw [Multiset.map_map]
    rfl
  rw [hmap]
  exact Polynomial.roots_multiset_prod_X_sub_C _

/-- Over an algebraically closed field `K`, the characteristic polynomial of `exteriorPower.map p f`
factors as `((f.charpoly.roots.powersetCard p).map fun s ↦ X - C s.prod).prod`. -/
theorem charpoly_exteriorPower_map {K V : Type*} [Field K] [IsAlgClosed K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (f : Module.End K V) (p : ℕ) :
    (_root_.exteriorPower.map p f).charpoly =
      ((f.charpoly.roots.powersetCard p).map fun s ↦ X - C s.prod).prod :=
  charpoly_exteriorPower_map_of_splits (IsAlgClosed.splits _) p

/-- Over an algebraically closed field `K`, the characteristic roots of `exteriorPower.map p f`
are the `p`-fold products of the characteristic roots of `f`, counted with multiplicity. -/
theorem roots_charpoly_exteriorPower_map {K V : Type*} [Field K] [IsAlgClosed K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (f : Module.End K V) (p : ℕ) :
    (_root_.exteriorPower.map p f).charpoly.roots =
      (f.charpoly.roots.powersetCard p).map Multiset.prod :=
  roots_charpoly_exteriorPower_map_of_splits (IsAlgClosed.splits _) p

/-- Over an integral domain `R`, when `f.charpoly` splits, `μ` is a root of
`(exteriorPower.map p f).charpoly` if and only if `μ` is the product of some `p`-element
submultiset of `f.charpoly.roots`. -/
theorem isRoot_charpoly_exteriorPower_map_iff_of_splits {R M : Type*} [CommRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
    {f : Module.End R M} (hf : f.charpoly.Splits) (p : ℕ) (μ : R) :
    Polynomial.IsRoot (_root_.exteriorPower.map p f).charpoly μ ↔
      ∃ s ∈ f.charpoly.roots.powersetCard p, s.prod = μ := by
  rw [Polynomial.IsRoot.def, charpoly_exteriorPower_map_of_splits hf p,
    Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map]
  constructor
  · rintro ⟨q, hq, hq0⟩
    obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.mp hq
    refine ⟨s, hs, ?_⟩
    simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hq0
    exact hq0.symm
  · rintro ⟨s, hs, rfl⟩
    refine ⟨X - C s.prod, Multiset.mem_map.mpr ⟨s, hs, rfl⟩, ?_⟩
    simp

/-- Over an algebraically closed field `K`, `μ` is a root of `(exteriorPower.map p f).charpoly`
if and only if `μ` is the product of some `p`-element submultiset of `f.charpoly.roots`. -/
theorem isRoot_charpoly_exteriorPower_map_iff {K V : Type*} [Field K] [IsAlgClosed K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (f : Module.End K V) (p : ℕ) (μ : K) :
    Polynomial.IsRoot (_root_.exteriorPower.map p f).charpoly μ ↔
      ∃ s ∈ f.charpoly.roots.powersetCard p, s.prod = μ :=
  isRoot_charpoly_exteriorPower_map_iff_of_splits (IsAlgClosed.splits _) p μ

/-- Over a field `K`, when `f.charpoly` splits, `μ` is an eigenvalue of `exteriorPower.map p f`
if and only if `μ` is the product of some `p`-element submultiset of `f.charpoly.roots`. -/
theorem hasEigenvalue_exteriorPower_map_iff_of_splits {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {f : Module.End K V} (hf : f.charpoly.Splits) (p : ℕ) (μ : K) :
    Module.End.HasEigenvalue (_root_.exteriorPower.map p f) μ ↔
      ∃ s ∈ f.charpoly.roots.powersetCard p, s.prod = μ := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly,
    isRoot_charpoly_exteriorPower_map_iff_of_splits hf p μ]

/-- Over an algebraically closed field `K`, `μ` is an eigenvalue of `exteriorPower.map p f`
if and only if `μ` is the product of some `p`-element submultiset of `f.charpoly.roots`. -/
theorem hasEigenvalue_exteriorPower_map_iff {K V : Type*} [Field K] [IsAlgClosed K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (f : Module.End K V) (p : ℕ) (μ : K) :
    Module.End.HasEigenvalue (_root_.exteriorPower.map p f) μ ↔
      ∃ s ∈ f.charpoly.roots.powersetCard p, s.prod = μ :=
  hasEigenvalue_exteriorPower_map_iff_of_splits (IsAlgClosed.splits _) p μ

end BaseChangeAndSplits

/-! ### 4. Non-vacuity and sharpness witnesses over `ℚ` -/

section Witnesses

private lemma toMatrix_piBasisFun_mulVecLin {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    LinearMap.toMatrix (Pi.basisFun R (Fin n)) (Pi.basisFun R (Fin n)) A.mulVecLin = A := by
  rw [LinearMap.toMatrix_eq_toMatrix']
  simp

/-- Non-vacuity witness on `Fin 3 → ℚ`: the non-diagonal upper-triangular matrix
`![![2, 1, 0], ![0, 3, 1], ![0, 0, 5]]` has upper-triangular matrix in the standard basis,
`(exteriorPower.map 2 f).charpoly = (X - 6) * (X - 10) * (X - 15)`,
`(exteriorPower.map 3 f).charpoly = X - 30`, `10` is a characteristic root of
`exteriorPower.map 2 f`, and `2` is not. -/
theorem exteriorPower_charpoly_upperTriangular_fin_three_rat_witness :
    let A : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of ![![2, 1, 0], ![0, 3, 1], ![0, 0, 5]]
    let f : Module.End ℚ (Fin 3 → ℚ) := A.mulVecLin
    (LinearMap.toMatrix (Pi.basisFun ℚ (Fin 3)) (Pi.basisFun ℚ (Fin 3)) f).IsUpperTriangular ∧
      A 0 1 ≠ 0 ∧
      (_root_.exteriorPower.map 2 f).charpoly = (X - 6) * (X - 10) * (X - 15) ∧
      (_root_.exteriorPower.map 3 f).charpoly = X - 30 ∧
      Polynomial.IsRoot (_root_.exteriorPower.map 2 f).charpoly 10 ∧
      ¬ Polynomial.IsRoot (_root_.exteriorPower.map 2 f).charpoly 2 := by
  let A : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of ![![2, 1, 0], ![0, 3, 1], ![0, 0, 5]]
  let f : Module.End ℚ (Fin 3 → ℚ) := A.mulVecLin
  let b := Pi.basisFun ℚ (Fin 3)
  have hb : LinearMap.toMatrix b b f = A := toMatrix_piBasisFun_mulVecLin A
  have htri : (LinearMap.toMatrix b b f).IsUpperTriangular := by
    intro i j hij
    rw [hb]
    fin_cases i <;> fin_cases j <;> simp_all [A]
  have h01 : A 0 1 ≠ 0 := by
    simp [A]
  have hcp2 : (_root_.exteriorPower.map 2 f).charpoly = (X - 6) * (X - 10) * (X - 15) := by
    rw [charpoly_exteriorPower_map_of_isUpperTriangular b f htri 2, hb,
      prod_powersetCard_coe 2 (fun s ↦ X - C (∏ i ∈ s, A i i))]
    have hps : (Finset.univ : Finset (Fin 3)).powersetCard 2 =
        {{(0 : Fin 3), 1}, {(0 : Fin 3), 2}, {(1 : Fin 3), 2}} := by decide
    rw [hps, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_singleton, Finset.prod_pair (by decide), Finset.prod_pair (by decide),
      Finset.prod_pair (by decide)]
    simp only [A, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]
    norm_num
    simp only [map_ofNat]
    ring
  have hcp3 : (_root_.exteriorPower.map 3 f).charpoly = X - 30 := by
    rw [charpoly_exteriorPower_map_of_isUpperTriangular b f htri 3, hb,
      prod_powersetCard_coe 3 (fun s ↦ X - C (∏ i ∈ s, A i i))]
    have hps : (Finset.univ : Finset (Fin 3)).powersetCard 3 = {Finset.univ} := by decide
    rw [hps, Finset.prod_singleton, Fin.prod_univ_three]
    simp only [A, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]
    norm_num
    simp only [map_ofNat]
  have hr10 : Polynomial.IsRoot (_root_.exteriorPower.map 2 f).charpoly 10 := by
    rw [hcp2]
    simp [Polynomial.IsRoot]
  have hr2 : ¬ Polynomial.IsRoot (_root_.exteriorPower.map 2 f).charpoly 2 := by
    rw [hcp2]
    norm_num [Polynomial.IsRoot]
  exact ⟨htri, h01, hcp2, hcp3, hr10, hr2⟩

/-- Sharpness witness for non-semisimple split operators on `Fin 2 → ℚ`: the `2 × 2` nilpotent
Jordan matrix `J = ![![0, 1], ![0, 0]]` is non-zero (`f ≠ 0`, `f ^ 2 = 0`), has split
characteristic polynomial `X ^ 2`, and satisfies `(exteriorPower.map 2 f).charpoly = X`. -/
theorem exteriorPower_charpoly_nilpotent_jordan_fin_two_rat_witness :
    let J : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![0, 1], ![0, 0]]
    let f : Module.End ℚ (Fin 2 → ℚ) := J.mulVecLin
    f ≠ 0 ∧ f ^ 2 = 0 ∧ f.charpoly = X ^ 2 ∧
      (_root_.exteriorPower.map 2 f).charpoly = X := by
  let J : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![0, 1], ![0, 0]]
  let f : Module.End ℚ (Fin 2 → ℚ) := J.mulVecLin
  let b := Pi.basisFun ℚ (Fin 2)
  have hb : LinearMap.toMatrix b b f = J := toMatrix_piBasisFun_mulVecLin J
  have hne : f ≠ 0 := by
    intro h0
    have hev := LinearMap.congr_fun h0 (Pi.single 1 1)
    have h00 := congr_fun hev 0
    simp [f, J] at h00
  have hsq : f ^ 2 = 0 := by
    apply (LinearMap.toMatrix b b).injective
    rw [← LinearMap.toMatrix_pow, map_zero, hb]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, J]
  have htri : (LinearMap.toMatrix b b f).IsUpperTriangular := by
    intro i j hij
    rw [hb]
    fin_cases i <;> fin_cases j <;> simp_all [J]
  have hcp1 : f.charpoly = X ^ 2 := by
    rw [charpoly_eq_prod_X_sub_diag_of_isUpperTriangular b f htri]
    have hdiag : ∀ i : Fin 2, LinearMap.toMatrix b b f i i = 0 := by
      intro i
      rw [hb]
      fin_cases i <;> simp [J]
    simp [hdiag]
  have hcp2 : (_root_.exteriorPower.map 2 f).charpoly = X := by
    rw [charpoly_exteriorPower_map_of_isUpperTriangular b f htri 2, hb,
      prod_powersetCard_coe 2 (fun s ↦ X - C (∏ i ∈ s, J i i))]
    have hcard : (Finset.univ : Finset (Fin 2)).powersetCard 2 = {Finset.univ} := by decide
    rw [hcard, Finset.prod_singleton]
    have hzero : ∏ i : Fin 2, J i i = 0 := by
      simp [Fin.prod_univ_two, J]
    simp [hzero]
  exact ⟨hne, hsq, hcp1, hcp2⟩

/-- Sharpness witness for the splitting hypothesis over `ℚ`: the `2 × 2` quarter-turn rotation
`R = ![![0, -1], ![1, 0]]` on `Fin 2 → ℚ` has `f.charpoly = X ^ 2 + 1`, which does not split
over `ℚ`, admits no upper-triangularizing basis over `ℚ`, and satisfies
`(exteriorPower.map 2 f).charpoly = X - 1 ≠ 1`, whereas the root-product formula gives `1`. -/
theorem exteriorPower_charpoly_quarterTurn_non_split_rat_witness :
    let R : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![0, -1], ![1, 0]]
    let f : Module.End ℚ (Fin 2 → ℚ) := R.mulVecLin
    ¬ f.charpoly.Splits ∧
      (¬ ∃ b : Module.Basis (Fin 2) ℚ (Fin 2 → ℚ),
        (LinearMap.toMatrix b b f).IsUpperTriangular) ∧
      (_root_.exteriorPower.map 2 f).charpoly = X - 1 ∧
      ((f.charpoly.roots.powersetCard 2).map fun s ↦ X - C s.prod).prod = 1 := by
  let R : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![0, -1], ![1, 0]]
  let f : Module.End ℚ (Fin 2 → ℚ) := R.mulVecLin
  have hcp : f.charpoly = X ^ 2 + 1 := by
    rw [show f = R.mulVecLin from rfl, Matrix.charpoly_mulVecLin, Matrix.charpoly,
      Matrix.det_fin_two]
    simp [Matrix.charmatrix, R, sq]
  have hnsplit : ¬ f.charpoly.Splits := by
    intro hsp
    have hnat : f.charpoly.natDegree = 2 := by
      rw [hcp]
      compute_degree!
    have hdeg_pos : 0 < f.charpoly.degree :=
      Polynomial.natDegree_pos_iff_degree_pos.mp (by rw [hnat]; omega)
    obtain ⟨μ, hμ⟩ := hsp.exists_eval_eq_zero (ne_of_gt hdeg_pos)
    rw [hcp] at hμ
    simp only [eval_add, eval_pow, eval_X, eval_one] at hμ
    have hsq : 0 ≤ μ ^ 2 := sq_nonneg μ
    linarith
  have hnotri : ¬ ∃ b : Module.Basis (Fin 2) ℚ (Fin 2 → ℚ),
      (LinearMap.toMatrix b b f).IsUpperTriangular := by
    rintro ⟨b, hb⟩
    apply hnsplit
    rw [charpoly_eq_prod_X_sub_diag_of_isUpperTriangular b f hb]
    exact Polynomial.Splits.prod fun i _ ↦ Polynomial.Splits.X_sub_C _
  have hcp2 : (_root_.exteriorPower.map 2 f).charpoly = X - 1 := by
    have htop : _root_.exteriorPower.map 2 f = LinearMap.det f • LinearMap.id :=
      (Pi.basisFun ℚ (Fin 2)).map_exteriorPower_top_eq_det_smul f
    have hdet : LinearMap.det f = 1 := by
      rw [show f = R.mulVecLin from rfl, Matrix.det_mulVecLin, Matrix.det_fin_two]
      simp [R]
    rw [htop, hdet, one_smul, ← Module.End.one_eq_id, LinearMap.charpoly_one]
    have hrank : Module.finrank ℚ (⋀[ℚ]^2 (Fin 2 → ℚ)) = 1 := by
      rw [exteriorPower.finrank_eq, Module.finrank_fin_fun]
      norm_num
    rw [hrank, pow_one]
  have hroots0 : f.charpoly.roots = 0 := by
    rw [Multiset.eq_zero_iff_forall_notMem]
    intro μ hμ
    have hr := Polynomial.isRoot_of_mem_roots hμ
    rw [hcp, Polynomial.IsRoot.def, eval_add, eval_pow, eval_X, eval_one] at hr
    have hsq : 0 ≤ μ ^ 2 := sq_nonneg μ
    linarith
  have hpow0 : ((f.charpoly.roots.powersetCard 2).map fun s ↦ X - C s.prod).prod = 1 := by
    rw [hroots0, Multiset.powersetCard_zero_right, Multiset.map_zero, Multiset.prod_zero]
  exact ⟨hnsplit, hnotri, hcp2, hpow0⟩

end Witnesses

end LinearMap
