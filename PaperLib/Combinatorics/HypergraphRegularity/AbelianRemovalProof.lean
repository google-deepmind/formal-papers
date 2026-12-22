module

public import Mathlib.Basic.Real.Basic
public import TauCeti.LinearAlgebra.Matrix.MaximalMinor

import PaperLib.Combinatorics.HypergraphRegularity.PartiteSimplexRemoval
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Algebra.Module.Projective
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Logic.Equiv.Fintype
import TauCeti.LinearAlgebra.Basis.Exact
import TauCeti.LinearAlgebra.Matrix.Divisibility

/-!
# Proof of the Abelian-Group Linear-System Removal Lemma

Proves `Matrix.uniform_abelian_linear_removal_proof` and `Matrix.abelian_linear_removal_proof`
(the Král'–Serra–Vena 2013 linear-system removal lemma for finite abelian groups whose order is
coprime to `A.minorGcd.natAbs`, with `δ = δ(k, m, ε)` independent of `A` and `G`) in Lean with
standard axioms,
reducing to `LoebProduct.partite_hypergraph_removal`.

## Proof outline

1. **Two-sided unimodular invariance of `Matrix.minorGcd`** (`minorGcd_mul_unit_right`,
   `minorGcd_unit_mul_unit`): right multiplication by a unimodular matrix preserves `minorGcd`
   via `Matrix.dvd_det_submatrix_mul_mul`.
2. **Rectangular Smith diagonalization over `ℤ`** (`exists_rect_smith_factors`): for `k < m` and
   `A.minorGcd ≠ 0`, `Submodule.smithNormalForm` on `LinearMap.range A.mulVecLin` plus
   `Module.Basis.ofExactLift` yields unimodular `L`, `Q` and diagonal entries `d : Fin k → ℤ`
   with `(L * A * Q) i j = if i.1 = j.1 then d i else 0` and `(d i).natAbs ∣ A.minorGcd.natAbs`.
3. **Kernel parametrization** (`sol_eq_kernel_param`): setting `s := m - k`, the trailing `s`
   columns `B` of `Q` and trailing `s` rows `W` of `Q⁻¹` satisfy `W * B = 1`, `A * B = 0`, and
   induce a bijection `(Fin s → G) ≃ {x : Fin m → G | ∀ i, ∑ j, A i j • x j = 0}` whenever
   `Nat.Coprime (Fintype.card G) A.minorGcd.natAbs`.
4. **Hypergraph reduction (`s ≥ 2`)** (`kernel_removal_type0_of_delta`): for `V j := ker (L j)`
   where `L j w = ∑ r, B j r • w r`, the sum map `Φ : (∀ j, V j) →+ (Fin s → G)` is surjective
   (using `W * B = 1` and `s ≥ 2`) and every fiber `Φ⁻¹(z)` restricts bijectively onto the
   `(m - 1)`-edge fiber `M_j⁻¹(L j z)`. Choosing `δ₀` from `LoebProduct.partite_hypergraph_removal`
   at uniformity `m - 1` and parameter `ε / m` independently of `A` and `G` deletes at most
   `ε * |G|` elements from each `X j` while destroying all solutions.
5. **Universe transport and edge cases** (`uniform_abelian_linear_removal_proof`): transfers
   arbitrary `G : Type u` to `Fin (Fintype.card G) : Type` via `Equiv.addCommGroup` and handles
   `k = 0`, `m ≤ k`, `A.minorGcd = 0`, and `m - k = 1` directly.
-/

public section

namespace Matrix

open Finset

/-! ### Part 1: Two-sided unimodular invariance of `minorGcd` -/

private lemma minorGcd_dvd_det_submatrix {k m : ℕ} (A : Matrix (Fin k) (Fin m) ℤ)
    (f : Fin k → Fin k) (g : Fin k → Fin m) :
    A.minorGcd ∣ (A.submatrix f g).det := by
  by_cases hf : Function.Injective f
  swap
  · obtain ⟨i₁, i₂, hfeq, hne⟩ := Function.not_injective_iff.mp hf
    rw [Matrix.det_zero_of_row_eq hne (by ext j; simp [hfeq])]
    exact dvd_zero _
  by_cases hg : Function.Injective g
  swap
  · obtain ⟨j₁, j₂, hgeq, hne⟩ := Function.not_injective_iff.mp hg
    rw [Matrix.det_zero_of_column_eq hne (fun i ↦ by simp [hgeq])]
    exact dvd_zero _
  let σ : Equiv.Perm (Fin k) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
  have hsub : A.submatrix f g = (A.submatrix id g).submatrix σ id := by
    ext i j; rfl
  rw [hsub, Matrix.det_permute]
  exact dvd_mul_of_dvd_right (Matrix.minorGcd_dvd A ⟨g, hg⟩) _

private lemma minorGcd_dvd_mul_right {k m : ℕ} (A : Matrix (Fin k) (Fin m) ℤ)
    (M : Matrix (Fin m) (Fin m) ℤ) :
    A.minorGcd ∣ (A * M).minorGcd := by
  refine Matrix.dvd_minorGcd_iff.mpr fun e ↦ ?_
  have hmul : (A * M).submatrix id e =
      ((1 : Matrix (Fin k) (Fin k) ℤ) * A * M).submatrix id e := by simp
  rw [hmul]
  exact Matrix.dvd_det_submatrix_mul_mul (minorGcd_dvd_det_submatrix A) 1 M id e

private lemma minorGcd_mul_unit_right {k m : ℕ} (A : Matrix (Fin k) (Fin m) ℤ)
    (Q : Matrix (Fin m) (Fin m) ℤ) (hQ : IsUnit Q.det) :
    (A * Q).minorGcd = A.minorGcd := by
  refine dvd_antisymm_of_normalize_eq (Matrix.normalize_minorGcd _) (Matrix.normalize_minorGcd _)
    ?_ (minorGcd_dvd_mul_right A Q)
  have hinv : A * Q * Q⁻¹ = A := by
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv Q hQ, Matrix.mul_one]
  simpa [hinv] using minorGcd_dvd_mul_right (A * Q) Q⁻¹

private lemma minorGcd_unit_mul_unit {k m : ℕ} (L : Matrix (Fin k) (Fin k) ℤ)
    (A : Matrix (Fin k) (Fin m) ℤ) (Q : Matrix (Fin m) (Fin m) ℤ)
    (hL : IsUnit L.det) (hQ : IsUnit Q.det) :
    (L * A * Q).minorGcd = A.minorGcd := by
  rw [minorGcd_mul_unit_right (L * A) Q hQ]
  exact Matrix.minorGcd_unit_mul (Matrix.nonsingInvUnit L hL) A

/-! ### Part 2: Rectangular Smith diagonalization and kernel parametrization -/

private lemma exists_rect_smith_factors {k m : ℕ} (hkm : k < m)
    (A : Matrix (Fin k) (Fin m) ℤ) (hA : A.minorGcd ≠ 0) :
    ∃ (L : Matrix (Fin k) (Fin k) ℤ) (Q : Matrix (Fin m) (Fin m) ℤ) (d : Fin k → ℤ),
      IsUnit L.det ∧ IsUnit Q.det ∧
      (∀ (i : Fin k) (j : Fin m), (L * A * Q) i j = if i.val = j.val then d i else 0) ∧
      (∀ i : Fin k, (d i).natAbs ∣ A.minorGcd.natAbs) := by
  classical
  let f : (Fin m → ℤ) →ₗ[ℤ] (Fin k → ℤ) := A.mulVecLin
  let eSrc := Pi.basisFun ℤ (Fin m)
  let eDst := Pi.basisFun ℤ (Fin k)
  obtain ⟨n, snf⟩ := (LinearMap.range f).smithNormalForm eDst
  have hn_le_k : n ≤ k := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective snf.f snf.f.injective
  obtain ⟨s, hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  let K := LinearMap.ker f.rangeRestrict
  let bK := Module.Free.chooseBasis ℤ K
  let b := Module.Basis.ofExactLift K.injective_subtype
    (LinearMap.exact_subtype_ker_map f.rangeRestrict) bK snf.bN
    (fun j ↦ s (snf.bN j)) (fun j ↦ LinearMap.congr_fun hs (snf.bN j))
  let e₀ := b.indexEquiv eSrc
  obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_extending_pair
    (fun j : Fin n ↦ e₀ (Sum.inr j))
    (fun j : Fin n ↦ (⟨j.val, lt_of_lt_of_le j.isLt (le_trans hn_le_k hkm.le)⟩ : Fin m))
    (e₀.injective.comp Sum.inr_injective)
    (fun j₁ j₂ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair
    (fun j : Fin n ↦ (⟨j.val, lt_of_lt_of_le j.isLt hn_le_k⟩ : Fin k)) snf.f
    (fun j₁ j₂ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    snf.f.injective
  let e := e₀.trans τ
  let r := b.reindex e
  let c := snf.bM.reindex σ.symm
  let L : Matrix (Fin k) (Fin k) ℤ := c.toMatrix eDst
  let Q : Matrix (Fin m) (Fin m) ℤ := eSrc.toMatrix r
  have hL : IsUnit L.det := isUnit_det_of_right_inverse (c.toMatrix_mul_toMatrix_flip eDst)
  have hQ : IsUnit Q.det := isUnit_det_of_right_inverse (eSrc.toMatrix_mul_toMatrix_flip r)
  have hAmat : LinearMap.toMatrix eSrc eDst f = A := by
    ext i j
    simp only [LinearMap.toMatrix_apply, f, eSrc, eDst, Pi.basisFun_repr, Pi.basisFun_apply,
      Matrix.mulVecLin_apply, Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply]
  have hLAQ_eq : L * A * Q = LinearMap.toMatrix r c f := by
    rw [← hAmat]
    exact basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix r eSrc c eDst f
  have hEntry : ∀ (i : Fin k) (j : Fin m),
      (L * A * Q) i j = if h : j.val < n ∧ i.val = j.val then snf.a ⟨j.val, h.1⟩ else 0 := by
    intro i j
    rw [hLAQ_eq, LinearMap.toMatrix_apply]
    by_cases hj : j.val < n
    · let j' : Fin n := ⟨j.val, hj⟩
      have hej : e (Sum.inr j') = j := by
        ext
        simp only [e, Equiv.trans_apply, hτ j', j']
      have hrj : r j = b (Sum.inr j') := by
        simpa [r] using congrArg r hej.symm
      have hfrj : f (r j) = snf.a j' • c ⟨j.val, lt_of_lt_of_le hj hn_le_k⟩ := by
        have hσ' : σ ⟨j.val, lt_of_lt_of_le hj hn_le_k⟩ = snf.f j' := hσ j'
        rw [hrj]
        simp only [b, Module.Basis.ofExactLift_inr, c, Module.Basis.reindex_apply,
          Equiv.symm_symm, hσ']
        exact (congrArg Subtype.val (LinearMap.congr_fun hs (snf.bN j'))).trans (snf.snf j')
      rw [hfrj, map_smul, smul_apply, c.repr_self, smul_eq_mul, Finsupp.single_apply]
      by_cases hij : i.val = j.val
      · have hIdx : (⟨j.val, lt_of_lt_of_le hj hn_le_k⟩ : Fin k) = i := Fin.ext hij.symm
        simp [hj, hij, hIdx, j']
      · have hIdx : i ≠ (⟨j.val, lt_of_lt_of_le hj hn_le_k⟩ : Fin k) := fun h ↦
          hij (congrArg Fin.val h)
        simp [hj, hij, hIdx]
    · have hInl : ∃ u, e.symm j = Sum.inl u := by
        rcases hEj : e.symm j with u | j'
        · exact ⟨u, rfl⟩
        · exfalso
          have hjeq : j = e (Sum.inr j') := (e.symm_apply_eq.mp hEj)
          have hval : j.val = j'.val := by
            have := congrArg Fin.val hjeq
            simpa [e, hτ j'] using this
          exact hj (hval ▸ j'.isLt)
      rcases hInl with ⟨u, hu⟩
      have hfrj : f (r j) = 0 := by
        simp only [r, Module.Basis.reindex_apply, hu, b, Module.Basis.ofExactLift_inl]
        exact congrArg Subtype.val (bK u).property
      simp [hfrj, hj]
  have hnk : n = k := by
    by_contra hne
    have hn_lt : n < k := lt_of_le_of_ne hn_le_k hne
    have hzero : (L * A * Q).minorGcd = 0 := by
      rw [Matrix.minorGcd_eq_zero_iff]
      intro emb
      refine Matrix.det_eq_zero_of_row_eq_zero (⟨n, hn_lt⟩ : Fin k) fun j ↦ ?_
      simp only [Matrix.submatrix_apply, id_eq, hEntry]
      split_ifs with h
      · omega
      · rfl
    rw [minorGcd_unit_mul_unit L A Q hL hQ] at hzero
    exact hA hzero
  let d : Fin k → ℤ := fun i ↦ snf.a ⟨i.val, hnk.symm ▸ i.isLt⟩
  have hDiag : ∀ (i : Fin k) (j : Fin m), (L * A * Q) i j = if i.val = j.val then d i else 0 := by
    intro i j
    rw [hEntry i j]
    by_cases hij : i.val = j.val
    · have hj : j.val < n := by omega
      simp only [hj, hij, and_self, ↓reduceDIte, ↓reduceIte, d]
    · simp [hij]
  let D := L * A * Q
  have hProd_dvd_D : (∏ i : Fin k, d i) ∣ D.minorGcd := by
    refine Matrix.dvd_minorGcd_iff.mpr fun emb ↦ ?_
    by_cases hAll : ∀ i : Fin k, ∃ j : Fin k, (emb j).val = i.val
    · have hLt : ∀ j : Fin k, (emb j).val < k := by
        let g : Fin k → Fin k := fun i ↦ Classical.choose (hAll i)
        have hg_spec : ∀ i, (emb (g i)).val = i.val := fun i ↦ Classical.choose_spec (hAll i)
        have hg_inj : Function.Injective g := fun i₁ i₂ h ↦
          Fin.ext ((hg_spec i₁).symm.trans (by rw [h]; exact hg_spec i₂))
        have hg_surj : Function.Surjective g := Finite.injective_iff_surjective.mp hg_inj
        intro j
        obtain ⟨i, rfl⟩ := hg_surj j
        rw [hg_spec i]
        exact i.isLt
      let σe_fun : Fin k → Fin k := fun j ↦ ⟨(emb j).val, hLt j⟩
      have hσe_inj : Function.Injective σe_fun := fun j₁ j₂ h ↦
        emb.injective (Fin.ext (by simpa [σe_fun] using congrArg Fin.val h))
      let σe : Equiv.Perm (Fin k) :=
        Equiv.ofBijective σe_fun (Finite.injective_iff_bijective.mp hσe_inj)
      have hSub : D.submatrix id emb = (Matrix.diagonal d).submatrix id σe := by
        ext i j
        simp only [Matrix.submatrix_apply, id_eq, D, hDiag, Matrix.diagonal_apply, σe,
          Equiv.ofBijective_apply, σe_fun]
        by_cases hij : i = ⟨(emb j).val, hLt j⟩
        · simp [hij]
        · have hv : i.val ≠ (emb j).val := fun h ↦ hij (Fin.ext h)
          simp [hij, hv]
      rw [hSub, Matrix.det_permute', Matrix.det_diagonal]
      exact dvd_mul_of_dvd_right dvd_rfl _
    · push Not at hAll
      obtain ⟨i₀, hi₀⟩ := hAll
      rw [Matrix.det_eq_zero_of_row_eq_zero i₀ fun j ↦ by
        simp [D, hDiag, Ne.symm (hi₀ j)]]
      exact dvd_zero _
  have hD_dvd_prod : D.minorGcd ∣ ∏ i : Fin k, d i := by
    let emb₀ : Fin k ↪ Fin m :=
      ⟨fun i ↦ ⟨i.val, lt_trans i.isLt hkm⟩, fun _ _ h ↦ Fin.ext
          (by simpa using congrArg Fin.val h)⟩
    have hSub : D.submatrix id emb₀ = Matrix.diagonal d := by
      ext i j
      simp only [Matrix.submatrix_apply, id_eq, D, hDiag, Matrix.diagonal_apply]
      change (if i.val = j.val then d i else 0) = if i = j then d i else 0
      by_cases hij : i = j
      · subst hij; simp
      · have hv : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
        simp [hij, hv]
    simpa [hSub, Matrix.det_diagonal] using Matrix.minorGcd_dvd D emb₀
  have hNatAbsEq : A.minorGcd.natAbs = (∏ i : Fin k, d i).natAbs := by
    have hEqD : D.minorGcd = A.minorGcd := minorGcd_unit_mul_unit L A Q hL hQ
    rw [← hEqD]
    exact Int.natAbs_eq_natAbs_iff.mpr (Int.associated_iff.mp
      (associated_of_dvd_dvd hD_dvd_prod hProd_dvd_D))
  refine ⟨L, Q, d, hL, hQ, hDiag, fun i ↦ ?_⟩
  rw [hNatAbsEq]
  exact Int.natAbs_dvd_natAbs.mpr (Finset.dvd_prod_of_mem d (Finset.mem_univ i))

private lemma zMatVec_mul {p q r : ℕ} {G : Type*} [AddCommGroup G]
    (M : Matrix (Fin p) (Fin q) ℤ) (N : Matrix (Fin q) (Fin r) ℤ) (x : Fin r → G) (i : Fin p) :
    ∑ t : Fin r, (M * N) i t • x t = ∑ j : Fin q, M i j • ∑ t : Fin r, N j t • x t := by
  calc ∑ t : Fin r, (M * N) i t • x t
      = ∑ t : Fin r, ∑ j : Fin q, (M i j * N j t) • x t :=
          Finset.sum_congr rfl fun t _ ↦ by rw [Matrix.mul_apply, Finset.sum_smul]
    _ = ∑ t : Fin r, ∑ j : Fin q, M i j • (N j t • x t) :=
          Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [mul_zsmul]
    _ = ∑ j : Fin q, ∑ t : Fin r, M i j • (N j t • x t) := Finset.sum_comm
    _ = ∑ j : Fin q, M i j • ∑ t : Fin r, N j t • x t :=
          Finset.sum_congr rfl fun j _ ↦ Finset.smul_sum.symm

private lemma eq_zero_of_coprime_zsmul {G : Type*} [AddCommGroup G] [Fintype G]
    {c : ℤ} {g : G} (hcop : Nat.Coprime (Fintype.card G) c.natAbs) (hcg : c • g = 0) :
    g = 0 := by
  have hnat : c.natAbs • g = 0 := by
    rcases Int.natAbs_eq c with hc | hc
    · rw [← natCast_zsmul, ← hc, hcg]
    · have hneg : (-c) • g = 0 := by rw [neg_zsmul, hcg, neg_zero]
      rw [← natCast_zsmul, show (c.natAbs : ℤ) = -c by omega, hneg]
  have hdvd1 : addOrderOf g ∣ Fintype.card G :=
    addOrderOf_dvd_of_nsmul_eq_zero (card_nsmul_eq_zero (x := g))
  have hdvd2 : addOrderOf g ∣ c.natAbs := addOrderOf_dvd_of_nsmul_eq_zero hnat
  have hdvd : addOrderOf g ∣ Nat.gcd (Fintype.card G) c.natAbs := Nat.dvd_gcd hdvd1 hdvd2
  rw [hcop.gcd_eq_one] at hdvd
  exact AddMonoid.addOrderOf_eq_one_iff.mp (Nat.dvd_one.mp hdvd)

private lemma exists_kernel_matrices {k m : ℕ} (hkm : k < m)
    (A : Matrix (Fin k) (Fin m) ℤ) (hA : A.minorGcd ≠ 0) :
    ∃ (B : Matrix (Fin m) (Fin (m - k)) ℤ) (W : Matrix (Fin (m - k)) (Fin m) ℤ)
      (L : Matrix (Fin k) (Fin k) ℤ) (Q : Matrix (Fin m) (Fin m) ℤ) (d : Fin k → ℤ),
      IsUnit L.det ∧ IsUnit Q.det ∧ W * B = 1 ∧ A * B = 0 ∧
      (∀ (i : Fin k) (j : Fin m), (L * A * Q) i j = if i.val = j.val then d i else 0) ∧
      (∀ i : Fin k, (d i).natAbs ∣ A.minorGcd.natAbs) ∧
      (∀ (j : Fin m) (r : Fin (m - k)), B j r = Q j ⟨k + r.val, by omega⟩) ∧
      (∀ (r : Fin (m - k)) (j : Fin m), W r j = Q⁻¹ ⟨k + r.val, by omega⟩ j) := by
  obtain ⟨L, Q, d, hL, hQ, hDiag, hdvd⟩ := exists_rect_smith_factors hkm A hA
  let B : Matrix (Fin m) (Fin (m - k)) ℤ := Matrix.of fun j r ↦ Q j ⟨k + r.val, by omega⟩
  let W : Matrix (Fin (m - k)) (Fin m) ℤ := Matrix.of fun r j ↦ Q⁻¹ ⟨k + r.val, by omega⟩ j
  have hWB : W * B = 1 := by
    ext r₁ r₂
    have hmul : (W * B) r₁ r₂ = (Q⁻¹ * Q) ⟨k + r₁.val, by omega⟩ ⟨k + r₂.val, by omega⟩ := by
      simp [Matrix.mul_apply, W, B]
    rw [hmul, Matrix.nonsing_inv_mul Q hQ, Matrix.one_apply, Matrix.one_apply]
    by_cases hr : r₁ = r₂
    · subst hr; simp
    · have hne : (⟨k + r₁.val, by omega⟩ : Fin m) ≠ ⟨k + r₂.val, by omega⟩ := fun h ↦
        hr (Fin.ext (by have hv : k + r₁.val = k + r₂.val := congrArg Fin.val h; omega))
      simp [hr, hne]
  have hLAB : L * (A * B) = 0 := by
    ext i r
    have hmul : (L * (A * B)) i r = (L * A * Q) i ⟨k + r.val, by omega⟩ := by
      rw [← Matrix.mul_assoc]
      simp [Matrix.mul_apply, B]
    rw [hmul, hDiag, Matrix.zero_apply]
    have hne : i.val ≠ k + r.val := by omega
    simp [hne]
  have hAB : A * B = 0 := by
    calc A * B = (L⁻¹ * L) * (A * B) := by rw [Matrix.nonsing_inv_mul L hL, Matrix.one_mul]
      _ = L⁻¹ * (L * (A * B)) := Matrix.mul_assoc _ _ _
      _ = 0 := by rw [hLAB, Matrix.mul_zero]
  exact ⟨B, W, L, Q, d, hL, hQ, hWB, hAB, hDiag, hdvd, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

private lemma sol_eq_kernel_param {k m : ℕ} (hkm : k < m)
    {A : Matrix (Fin k) (Fin m) ℤ} {B : Matrix (Fin m) (Fin (m - k)) ℤ}
    {W : Matrix (Fin (m - k)) (Fin m) ℤ} {L : Matrix (Fin k) (Fin k) ℤ}
    {Q : Matrix (Fin m) (Fin m) ℤ} {d : Fin k → ℤ}
    (hQ : IsUnit Q.det)
    (hDiag : ∀ (i : Fin k) (j : Fin m), (L * A * Q) i j = if i.val = j.val then d i else 0)
    (hdvd : ∀ i : Fin k, (d i).natAbs ∣ A.minorGcd.natAbs)
    (hB : ∀ (j : Fin m) (r : Fin (m - k)), B j r = Q j ⟨k + r.val, by omega⟩)
    (hW : ∀ (r : Fin (m - k)) (j : Fin m), W r j = Q⁻¹ ⟨k + r.val, by omega⟩ j)
    {G : Type*} [AddCommGroup G] [Fintype G]
    (hcop : Nat.Coprime (Fintype.card G) A.minorGcd.natAbs)
    {x : Fin m → G} (hx : ∀ i, ∑ j, A i j • x j = 0) (j : Fin m) :
    x j = ∑ r : Fin (m - k), B j r • ∑ t : Fin m, W r t • x t := by
  let y : Fin m → G := fun u ↦ ∑ t : Fin m, Q⁻¹ u t • x t
  have hQy : ∀ u : Fin m, ∑ t : Fin m, Q u t • y t = x u := by
    intro u
    rw [← zMatVec_mul Q Q⁻¹ x u, Matrix.mul_nonsing_inv Q hQ]
    simp [Matrix.one_apply]
  have hy_zero : ∀ i : Fin k, y ⟨i.val, lt_trans i.isLt hkm⟩ = 0 := by
    intro i
    have hLAQy : ∑ t : Fin m, (L * A * Q) i t • y t = 0 := by
      rw [Matrix.mul_assoc, zMatVec_mul L (A * Q) y i]
      refine Finset.sum_eq_zero fun i' _ ↦ ?_
      rw [zMatVec_mul A Q y i']
      simp only [hQy, hx i', smul_zero]
    have hSingle : ∑ t : Fin m, (L * A * Q) i t • y t = d i • y ⟨i.val, lt_trans i.isLt hkm⟩ := by
      rw [Finset.sum_eq_single ⟨i.val, lt_trans i.isLt hkm⟩]
      · simp [hDiag]
      · intro t _ ht
        have hne : i.val ≠ t.val := fun h ↦ ht (Fin.ext h.symm)
        simp [hDiag, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hSingle] at hLAQy
    exact eq_zero_of_coprime_zsmul (hcop.coprime_dvd_right (hdvd i)) hLAQy
  have hSplit : ∑ t : Fin m, Q j t • y t =
      ∑ r : Fin (m - k), Q j ⟨k + r.val, by omega⟩ • y ⟨k + r.val, by omega⟩ := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : Fin m ↦ t.val < k)]
    have hLow : ∑ t ∈ Finset.univ.filter (fun t : Fin m ↦ t.val < k), Q j t • y t = 0 := by
      refine Finset.sum_eq_zero fun t ht ↦ ?_
      have htk : t.val < k := (Finset.mem_filter.mp ht).2
      have hyt : y t = 0 := by simpa using hy_zero ⟨t.val, htk⟩
      rw [hyt, smul_zero]
    rw [hLow, zero_add]
    refine Finset.sum_bij (fun t ht ↦ (⟨t.val - k, by
        have := (Finset.mem_filter.mp ht).2; omega⟩ : Fin (m - k))) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro t₁ ht₁ t₂ ht₂ heq
      have h1 : ¬ t₁.val < k := (Finset.mem_filter.mp ht₁).2
      have h2 : ¬ t₂.val < k := (Finset.mem_filter.mp ht₂).2
      have hv : t₁.val - k = t₂.val - k := congrArg Fin.val heq
      exact Fin.ext (by omega)
    · intro r _
      refine ⟨⟨k + r.val, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, ?_⟩
      exact Fin.ext (by simp)
    · intro t ht
      have htk : ¬ t.val < k := (Finset.mem_filter.mp ht).2
      have hEq : (⟨k + (t.val - k), by omega⟩ : Fin m) = t := Fin.ext (by dsimp only; omega)
      simp [hEq]
  rw [← hQy j, hSplit]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [hB j r]
  congr 1
  exact Finset.sum_congr rfl fun t _ ↦ by rw [hW r t]

private lemma card_sol_eq_card_kernel {k m : ℕ} (hkm : k < m)
    {A : Matrix (Fin k) (Fin m) ℤ} {B : Matrix (Fin m) (Fin (m - k)) ℤ}
    {W : Matrix (Fin (m - k)) (Fin m) ℤ} {L : Matrix (Fin k) (Fin k) ℤ}
    {Q : Matrix (Fin m) (Fin m) ℤ} {d : Fin k → ℤ}
    (hQ : IsUnit Q.det) (hWB : W * B = 1) (hAB : A * B = 0)
    (hDiag : ∀ (i : Fin k) (j : Fin m), (L * A * Q) i j = if i.val = j.val then d i else 0)
    (hdvd : ∀ i : Fin k, (d i).natAbs ∣ A.minorGcd.natAbs)
    (hB : ∀ (j : Fin m) (r : Fin (m - k)), B j r = Q j ⟨k + r.val, by omega⟩)
    (hW : ∀ (r : Fin (m - k)) (j : Fin m), W r j = Q⁻¹ ⟨k + r.val, by omega⟩ j)
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hcop : Nat.Coprime (Fintype.card G) A.minorGcd.natAbs) (X : Fin m → Finset G) :
    #{x ∈ Fintype.piFinset X | ∀ i, ∑ j, A i j • x j = 0} =
      #{z ∈ (Finset.univ : Finset (Fin (m - k) → G)) | ∀ j, ∑ r, B j r • z r ∈ X j} := by
  refine Finset.card_bij (fun x _ r ↦ ∑ t, W r t • x t) ?_ ?_ ?_
  · intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxX, hx0⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun j ↦ ?_⟩
    rw [← sol_eq_kernel_param hkm hQ hDiag hdvd hB hW hcop hx0 j]
    exact Fintype.mem_piFinset.mp hxX j
  · intro x₁ hx₁ x₂ hx₂ hEq
    funext j
    rw [sol_eq_kernel_param hkm hQ hDiag hdvd hB hW hcop (Finset.mem_filter.mp hx₁).2 j,
      sol_eq_kernel_param hkm hQ hDiag hdvd hB hW hcop (Finset.mem_filter.mp hx₂).2 j]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [congrFun hEq r]
  · intro z hz
    have hzX : ∀ j, ∑ r, B j r • z r ∈ X j := (Finset.mem_filter.mp hz).2
    refine ⟨fun j ↦ ∑ r, B j r • z r, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hzX,
      fun i ↦ ?_⟩, funext fun r ↦ ?_⟩
    · rw [← zMatVec_mul A B z i, hAB]
      simp
    · rw [← zMatVec_mul W B z r, hWB]
      simp [Matrix.one_apply]

/-! ### Part 3: Additive fiber counting and `(m - 1)`-uniform hypergraph reduction -/

private lemma card_fiber_mul_card_image {α β : Type*} [AddCommGroup α] [AddCommGroup β]
    [Fintype α] [DecidableEq β] (f : α →+ β) {b₀ : β}
    (hb₀ : b₀ ∈ Finset.univ.image f) :
    #{a ∈ (Finset.univ : Finset α) | f a = b₀} * #(Finset.univ.image f) = Fintype.card α := by
  obtain ⟨a₀, -, ha₀⟩ := Finset.mem_image.mp hb₀
  have hConst : ∀ b ∈ Finset.univ.image f,
      #{a ∈ (Finset.univ : Finset α) | f a = b} =
        #{a ∈ (Finset.univ : Finset α) | f a = b₀} := by
    intro b hb
    obtain ⟨a₁, -, ha₁⟩ := Finset.mem_image.mp hb
    refine Finset.card_bij (fun a _ ↦ a + (a₀ - a₁)) ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_filter] at ha ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [map_add, map_sub, ha.2, ha₀, ha₁, add_sub_cancel]
    · intro x₁ _ x₂ _ h
      exact add_right_cancel h
    · intro a ha
      rw [Finset.mem_filter] at ha
      refine ⟨a + (a₁ - a₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by abel⟩
      rw [map_add, map_sub, ha.2, ha₀, ha₁, add_sub_cancel]
  have hSum : ∑ b ∈ Finset.univ.image f, #{a ∈ (Finset.univ : Finset α) | f a = b} =
      Fintype.card α := by
    rw [Finset.sum_card_fiberwise_eq_card_filter,
      Finset.filter_true_of_mem fun a _ ↦ Finset.mem_image_of_mem f (Finset.mem_univ a),
      Finset.card_univ]
  rw [← hSum, Finset.sum_congr rfl hConst, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma sum_card_filter_fiber_le {α β : Type*} [DecidableEq β]
    (D : Finset α) (f : α → β) (S : Finset β) :
    ∑ b ∈ S, #{a ∈ D | f a = b} ≤ #D := by
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  exact Finset.card_filter_le D _

private lemma powersetCard_pred_iff {m : ℕ} (hm : 1 ≤ m) {e : Finset (Fin m)} :
    e ∈ (Finset.univ : Finset (Fin m)).powersetCard (m - 1) ↔
      ∃ j : Fin m, e = Finset.univ.erase j := by
  constructor
  · intro he
    have hcard : #e = m - 1 := (Finset.mem_powersetCard.mp he).2
    have hcompl : #(Finset.univ \ e) = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ e), Finset.card_univ, Fintype.card_fin,
        hcard]
      omega
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcompl
    refine ⟨j, ?_⟩
    ext t
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · intro ht htj
      subst htj
      have : t ∈ Finset.univ \ e := by rw [hj]; exact Finset.mem_singleton_self t
      exact (Finset.mem_sdiff.mp this).2 ht
    · intro hne
      by_contra ht
      have hmem : t ∈ Finset.univ \ e := Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, ht⟩
      rw [hj, Finset.mem_singleton] at hmem
      exact hne hmem
  · rintro ⟨j, rfl⟩
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]⟩

private lemma kernel_removal_type0_of_delta {k m s : ℕ} (hs : 2 ≤ s) (hkm : k + s = m)
    (B : Matrix (Fin m) (Fin s) ℤ) (W : Matrix (Fin s) (Fin m) ℤ) (hWB : W * B = 1)
    {ε δ : ℝ} (hε : 0 < ε)
    (hδ : ∀ (V : Fin m → Type) [∀ t, Fintype (V t)] [∀ t, Nonempty (V t)]
        (H : ∀ e : Finset (Fin m), Set (∀ t : e, V t)),
        ({x : ∀ t, V t | ∀ e ∈ (Finset.univ : Finset (Fin m)).powersetCard (m - 1),
            (fun t : e ↦ x t.val) ∈ H e}.ncard : ℝ) ≤
          δ * (Fintype.card (∀ t, V t) : ℝ) →
        ∃ D : ∀ e : Finset (Fin m), Set (∀ t : e, V t),
          (∀ e ∈ (Finset.univ : Finset (Fin m)).powersetCard (m - 1),
            ((D e).ncard : ℝ) ≤ (ε / (m : ℝ)) * (Fintype.card (∀ t : e, V t) : ℝ)) ∧
          ∀ x : ∀ t, V t, ∃ e ∈ (Finset.univ : Finset (Fin m)).powersetCard (m - 1),
            (fun t : e ↦ x t.val) ∉ H e \ D e)
    {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] (X : Fin m → Finset G)
    (hsol : (#{z ∈ (Finset.univ : Finset (Fin s → G)) | ∀ j, ∑ r, B j r • z r ∈ X j} : ℝ) ≤
      δ * (Fintype.card G : ℝ) ^ s) :
    ∃ X' : Fin m → Finset G, (∀ j, X' j ⊆ X j) ∧
      (∀ j, (#(X j \ X' j) : ℝ) ≤ ε * (Fintype.card G : ℝ)) ∧
      ∀ z : Fin s → G, ∃ j : Fin m, ∑ r, B j r • z r ∉ X' j := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  classical
  let L : Fin m → (Fin s → G) →+ G := fun j ↦
    { toFun := fun w ↦ ∑ r : Fin s, B j r • w r
      map_zero' := by simp
      map_add' := fun w₁ w₂ ↦ by simp [Finset.sum_add_distrib] }
  let V : Fin m → Type := fun j ↦ (L j).ker
  let Φ : (∀ j : Fin m, V j) →+ (Fin s → G) :=
    { toFun := fun x ↦ ∑ j : Fin m, (x j).val
      map_zero' := by simp
      map_add' := fun x₁ x₂ ↦ by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ rfl }
  have hΦ_surj : Function.Surjective Φ := by
    have hSingle : ∀ (r₁ : Fin s) (g : G), ∃ x : ∀ j : Fin m, V j, Φ x = Pi.single r₁ g := by
      intro r₁ g
      let r₂ : Fin s := ⟨(r₁.val + 1) % s, Nat.mod_lt _ (by omega)⟩
      have hr_ne : r₂ ≠ r₁ := by
        intro hEq
        have hv : (r₁.val + 1) % s = r₁.val := congrArg Fin.val hEq
        by_cases hlt : r₁.val + 1 < s
        · rw [Nat.mod_eq_of_lt hlt] at hv; omega
        · have htop : r₁.val + 1 = s := by omega
          rw [htop, Nat.mod_self] at hv; omega
      let p₁ : Fin s → G := Pi.single r₁ g
      let p₂ : Fin s → G := Pi.single r₂ g
      let u : Fin m → (Fin s → G) := fun j ↦ W r₂ j • (B j r₂ • p₁ - B j r₁ • p₂)
      have hu_ker : ∀ j : Fin m, u j ∈ (L j).ker := by
        intro j
        change L j (u j) = 0
        have hLs : ∀ r : Fin s, L j (Pi.single r g) = B j r • g := by
          intro r
          change ∑ r' : Fin s, B j r' • Pi.single r g r' = B j r • g
          rw [Finset.sum_eq_single r]
          · simp
          · intro r' _ hr'; simp [Pi.single_eq_of_ne hr']
          · intro h; exact absurd (Finset.mem_univ r) h
        change L j (W r₂ j • (B j r₂ • p₁ - B j r₁ • p₂)) = 0
        rw [map_zsmul, map_sub, map_zsmul, map_zsmul, hLs r₁, hLs r₂, ← mul_zsmul, ← mul_zsmul,
          mul_comm (B j r₂) (B j r₁), sub_self, smul_zero]
      refine ⟨fun j ↦ ⟨u j, hu_ker j⟩, ?_⟩
      change ∑ j : Fin m, W r₂ j • (B j r₂ • p₁ - B j r₁ • p₂) = p₁
      calc ∑ j : Fin m, W r₂ j • (B j r₂ • p₁ - B j r₁ • p₂)
          = ∑ j : Fin m, ((W r₂ j * B j r₂) • p₁ - (W r₂ j * B j r₁) • p₂) := by
            refine Finset.sum_congr rfl fun j _ ↦ by
              rw [smul_sub, ← mul_zsmul, ← mul_zsmul]
        _ = (∑ j : Fin m, W r₂ j * B j r₂) • p₁ - (∑ j : Fin m, W r₂ j * B j r₁) • p₂ := by
            rw [Finset.sum_sub_distrib, ← Finset.sum_smul, ← Finset.sum_smul]
        _ = (W * B) r₂ r₂ • p₁ - (W * B) r₂ r₁ • p₂ := by
            simp [Matrix.mul_apply]
        _ = p₁ := by
            rw [hWB, Matrix.one_apply_eq, Matrix.one_apply_ne hr_ne, one_zsmul, zero_zsmul,
              sub_zero]
    intro z
    choose xElem hxElem using fun r₁ : Fin s ↦ hSingle r₁ (z r₁)
    refine ⟨∑ r₁ : Fin s, xElem r₁, ?_⟩
    rw [map_sum]
    simp_rw [hxElem]
    ext r
    simp [Finset.sum_apply, Pi.single_apply]
  let ej : Fin m → Finset (Fin m) := fun j ↦ Finset.univ.erase j
  let M : ∀ j : Fin m, (∀ t : ej j, V t.val) →+ G := fun j ↦
    { toFun := fun w ↦ ∑ t : ej j, L j (w t).val
      map_zero' := by simp
      map_add' := fun w₁ w₂ ↦ by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun t _ ↦ map_add (L j) (w₁ t).val (w₂ t).val }
  have hM_restrict : ∀ (j : Fin m) (x : ∀ t : Fin m, V t),
      M j (fun t : ej j ↦ x t.val) = L j (Φ x) := by
    intro j x
    change ∑ t : ej j, L j (x t.val).val = L j (∑ t : Fin m, (x t).val)
    rw [map_sum, ← Finset.add_sum_erase Finset.univ (fun t : Fin m ↦ L j (x t).val)
      (Finset.mem_univ j)]
    have hxj : L j (x j).val = 0 := (x j).property
    rw [hxj, zero_add]
    exact Finset.sum_coe_sort (ej j) (fun t : Fin m ↦ L j (x t).val)
  let H : ∀ e : Finset (Fin m), Set (∀ t : e, V t.val) := fun e ↦
    {w | ∀ j : Fin m, j ∉ e → (∑ t : e, L j (w t).val) ∈ X j}
  have hMemH_ej : ∀ (j : Fin m) (w : ∀ t : ej j, V t.val), w ∈ H (ej j) ↔ M j w ∈ X j := by
    intro j w
    constructor
    · intro hw
      exact hw j (Finset.notMem_erase j Finset.univ)
    · intro hw j' hj'
      have hEq : j' = j := by
        by_contra hne
        exact hj' (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j'⟩)
      subst hEq
      exact hw
  let S : Finset (Fin s → G) := Finset.univ.filter fun z ↦ ∀ j : Fin m, L j z ∈ X j
  have hSimpEq : {x : ∀ t : Fin m, V t |
      ∀ e ∈ (Finset.univ : Finset (Fin m)).powersetCard (m - 1),
        (fun t : e ↦ x t.val) ∈ H e} = {x : ∀ t : Fin m, V t | Φ x ∈ S} := by
    ext x
    simp only [Set.mem_ofPred_eq, S, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hx j
      have hej : ej j ∈ (Finset.univ : Finset (Fin m)).powersetCard (m - 1) :=
        (powersetCard_pred_iff (by omega)).mpr ⟨j, rfl⟩
      rw [← hM_restrict j x]
      exact (hMemH_ej j _).mp (hx (ej j) hej)
    · intro hx e he
      obtain ⟨j, rfl⟩ := (powersetCard_pred_iff (by omega)).mp he
      exact (hMemH_ej j _).mpr (by rw [hM_restrict j x]; exact hx j)
  have hΦ_im : Finset.univ.image Φ = Finset.univ :=
    Finset.eq_univ_of_forall fun z ↦
      let ⟨x, hx⟩ := hΦ_surj z
      Finset.mem_image.mpr ⟨x, Finset.mem_univ x, hx⟩
  have hΦ_fiber : ∀ z : Fin s → G,
      #{x ∈ (Finset.univ : Finset (∀ t : Fin m, V t)) | Φ x = z} * (Fintype.card G) ^ s =
        Fintype.card (∀ t : Fin m, V t) := by
    intro z
    have h1 := card_fiber_mul_card_image Φ (b₀ := z) (by rw [hΦ_im]; exact Finset.mem_univ z)
    simpa [hΦ_im, Fintype.card_pi, Fintype.card_fin] using h1
  have hSimpNcard : ({x : ∀ t : Fin m, V t |
      ∀ e ∈ (Finset.univ : Finset (Fin m)).powersetCard (m - 1),
        (fun t : e ↦ x t.val) ∈ H e}.ncard : ℝ) ≤
      δ * (Fintype.card (∀ t : Fin m, V t) : ℝ) := by
    rw [hSimpEq, Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
    have hToFin : (Set.toFinite {x : ∀ t : Fin m, V t | Φ x ∈ S}).toFinset =
        Finset.univ.filter fun x ↦ Φ x ∈ S := by
      ext x; simp
    rw [hToFin]
    have hCardMul : #{x ∈ (Finset.univ : Finset (∀ t : Fin m, V t)) | Φ x ∈ S} *
        (Fintype.card G) ^ s = #S * Fintype.card (∀ t : Fin m, V t) := by
      rw [← Finset.sum_card_fiberwise_eq_card_filter (s := Finset.univ) (t := S) (g := Φ),
        Finset.sum_mul]
      calc ∑ z ∈ S, #{x ∈ (Finset.univ : Finset (∀ t : Fin m, V t)) | Φ x = z} *
              (Fintype.card G) ^ s
          = ∑ _z ∈ S, Fintype.card (∀ t : Fin m, V t) :=
            Finset.sum_congr rfl fun z _ ↦ hΦ_fiber z
        _ = #S * Fintype.card (∀ t : Fin m, V t) := by rw [Finset.sum_const, smul_eq_mul]
    have hG_pow_pos : (0 : ℝ) < (Fintype.card G : ℝ) ^ s := by
      have : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos (α := G)
      positivity
    have hCast : (#{x ∈ (Finset.univ : Finset (∀ t : Fin m, V t)) | Φ x ∈ S} : ℝ) *
        (Fintype.card G : ℝ) ^ s = (#S : ℝ) * (Fintype.card (∀ t : Fin m, V t) : ℝ) := by
      exact_mod_cast hCardMul
    have hS_le : (#S : ℝ) ≤ δ * (Fintype.card G : ℝ) ^ s := hsol
    nlinarith [show (0 : ℝ) ≤ (Fintype.card (∀ t : Fin m, V t) : ℝ) from Nat.cast_nonneg _]
  obtain ⟨D, hD_card, hD_hit⟩ := hδ V H hSimpNcard
  let Dj : ∀ j : Fin m, Finset (∀ t : ej j, V t.val) := fun j ↦
    Finset.univ.filter fun w ↦ w ∈ D (ej j)
  have hDj_card : ∀ j : Fin m,
      (#(Dj j) : ℝ) ≤ (ε / (m : ℝ)) * (Fintype.card (∀ t : ej j, V t.val) : ℝ) := by
    intro j
    have hej : ej j ∈ (Finset.univ : Finset (Fin m)).powersetCard (m - 1) :=
      (powersetCard_pred_iff (by omega)).mpr ⟨j, rfl⟩
    have hEq : #(Dj j) = (D (ej j)).ncard := by
      rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
      congr 1; ext w; simp [Dj]
    rw [hEq]
    exact hD_card (ej j) hej
  let R : Fin m → Finset G := fun j ↦
    (X j ∩ Finset.univ.image (M j)).filter fun g ↦
      Fintype.card (∀ t : ej j, V t.val) ≤
        m * #(Finset.univ.image (M j)) * #{w ∈ Dj j | M j w = g}
  refine ⟨fun j ↦ X j \ R j, fun _ ↦ Finset.sdiff_subset, fun j ↦ ?_, fun z ↦ ?_⟩
  · have hRsub : R j ⊆ X j := (Finset.filter_subset _ _).trans Finset.inter_subset_left
    rw [sdiff_sdiff_right_self, Finset.inter_eq_right.mpr hRsub]
    have hSumR : #(R j) * Fintype.card (∀ t : ej j, V t.val) ≤
        m * #(Finset.univ.image (M j)) * #(Dj j) := by
      calc #(R j) * Fintype.card (∀ t : ej j, V t.val)
          = ∑ _g ∈ R j, Fintype.card (∀ t : ej j, V t.val) := by
              rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ g ∈ R j, m * #(Finset.univ.image (M j)) * #{w ∈ Dj j | M j w = g} :=
              Finset.sum_le_sum fun g hg ↦ (Finset.mem_filter.mp hg).2
        _ = m * #(Finset.univ.image (M j)) * ∑ g ∈ R j, #{w ∈ Dj j | M j w = g} := by
              rw [Finset.mul_sum]
        _ ≤ m * #(Finset.univ.image (M j)) * #(Dj j) :=
              Nat.mul_le_mul_left _ (sum_card_filter_fiber_le (Dj j) (M j) (R j))
    have hVej_pos : (0 : ℝ) < (Fintype.card (∀ t : ej j, V t.val) : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := ∀ t : ej j, V t.val)
    have hIm_le : (#(Finset.univ.image (M j)) : ℝ) ≤ (Fintype.card G : ℝ) := by
      exact_mod_cast Finset.card_le_univ (Finset.univ.image (M j))
    have hSumR_real : (#(R j) : ℝ) * (Fintype.card (∀ t : ej j, V t.val) : ℝ) ≤
        (m : ℝ) * (#(Finset.univ.image (M j)) : ℝ) * (#(Dj j) : ℝ) := by
      exact_mod_cast hSumR
    have hStep : (m : ℝ) * (#(Finset.univ.image (M j)) : ℝ) * (#(Dj j) : ℝ) ≤
        ε * (Fintype.card G : ℝ) * (Fintype.card (∀ t : ej j, V t.val) : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left (hDj_card j)
        (mul_nonneg hm_pos.le (Nat.cast_nonneg #(Finset.univ.image (M j))))
      have hCancel : (m : ℝ) * (#(Finset.univ.image (M j)) : ℝ) *
          ((ε / (m : ℝ)) * (Fintype.card (∀ t : ej j, V t.val) : ℝ)) =
          ε * (#(Finset.univ.image (M j)) : ℝ) * (Fintype.card (∀ t : ej j, V t.val) : ℝ) := by
        field_simp [hm_pos.ne']
      rw [hCancel] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hIm_le hε.le) hVej_pos.le)
    nlinarith
  · by_contra hAll
    push Not at hAll
    have hFibBij : ∀ (j : Fin m) (P : (∀ t : ej j, V t.val) → Prop) [DecidablePred P],
        #{x ∈ (Finset.univ : Finset (∀ t : Fin m, V t)) |
            Φ x = z ∧ P (fun t : ej j ↦ x t.val)} =
          #{w ∈ (Finset.univ : Finset (∀ t : ej j, V t.val)) | M j w = L j z ∧ P w} := by
      intro j P _
      refine Finset.card_bij (fun x _ t ↦ x t.val) ?_ ?_ ?_
      · intro x hx
        rcases Finset.mem_filter.mp hx with ⟨-, hΦx, hPx⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by rw [hM_restrict j x, hΦx], hPx⟩
      · intro x₁ hx₁ x₂ hx₂ hEq
        have hΦ₁ : Φ x₁ = z := (Finset.mem_filter.mp hx₁).2.1
        have hΦ₂ : Φ x₂ = z := (Finset.mem_filter.mp hx₂).2.1
        funext t
        by_cases htj : t = j
        · subst htj
          apply Subtype.ext
          have hSum₁ : (x₁ t).val + ∑ u ∈ ej t, (x₁ u).val = z := by
            simpa [Φ, ej] using
              (Finset.add_sum_erase Finset.univ (fun u : Fin m ↦ (x₁ u).val)
                (Finset.mem_univ t)).trans hΦ₁
          have hSum₂ : (x₂ t).val + ∑ u ∈ ej t, (x₂ u).val = z := by
            simpa [Φ, ej] using
              (Finset.add_sum_erase Finset.univ (fun u : Fin m ↦ (x₂ u).val)
                (Finset.mem_univ t)).trans hΦ₂
          have hTail : ∑ u ∈ ej t, (x₁ u).val = ∑ u ∈ ej t, (x₂ u).val := by
            refine Finset.sum_congr rfl fun u hu ↦ ?_
            exact congrArg Subtype.val (congrFun hEq ⟨u, hu⟩)
          rw [hTail] at hSum₁
          exact add_right_cancel (hSum₁.trans hSum₂.symm)
        · exact congrFun hEq ⟨t, Finset.mem_erase.mpr ⟨htj, Finset.mem_univ t⟩⟩
      · intro w hw
        rcases Finset.mem_filter.mp hw with ⟨-, hMw, hPw⟩
        have hKer : z - ∑ t : ej j, (w t).val ∈ (L j).ker := by
          change L j (z - ∑ t : ej j, (w t).val) = 0
          rw [map_sub, map_sum]
          exact sub_eq_zero.mpr hMw.symm
        let x : ∀ t : Fin m, V t := fun t ↦
          if htj : t = j then htj.symm ▸ (⟨z - ∑ u : ej j, (w u).val, hKer⟩ : V j)
          else w ⟨t, Finset.mem_erase.mpr ⟨htj, Finset.mem_univ t⟩⟩
        have hx_rest : (fun t : ej j ↦ x t.val) = w := by
          funext t
          have hne : t.val ≠ j := (Finset.mem_erase.mp t.property).1
          simp [x, hne]
        have hx_sum : Φ x = z := by
          change ∑ t : Fin m, (x t).val = z
          rw [← Finset.add_sum_erase Finset.univ (fun t : Fin m ↦ (x t).val) (Finset.mem_univ j)]
          have hTail : ∑ t ∈ ej j, (x t).val = ∑ u : ej j, (w u).val := by
            rw [← Finset.sum_coe_sort (ej j) (fun t : Fin m ↦ (x t).val)]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            have hne : u.val ≠ j := (Finset.mem_erase.mp u.property).1
            simp [x, hne]
          change (x j).val + ∑ t ∈ ej j, (x t).val = z
          rw [hTail]
          simp only [x, ↓reduceDIte]
          exact sub_add_cancel z _
        exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_sum, hx_rest.symm ▸ hPw⟩, hx_rest⟩
    have hEachLt : ∀ j : Fin m,
        m * #{x ∈ (Finset.univ : Finset (∀ t : Fin m, V t)) |
            Φ x = z ∧ (fun t : ej j ↦ x t.val) ∈ D (ej j)} <
          #{x ∈ (Finset.univ : Finset (∀ t : Fin m, V t)) | Φ x = z} := by
      intro j
      have hMemX : L j z ∈ X j := (Finset.mem_sdiff.mp (hAll j)).1
      have hNotR : L j z ∉ R j := (Finset.mem_sdiff.mp (hAll j)).2
      obtain ⟨x₀, hx₀⟩ := hΦ_surj z
      have hMemIm : L j z ∈ Finset.univ.image (M j) :=
        Finset.mem_image.mpr ⟨fun t : ej j ↦ x₀ t.val, Finset.mem_univ _, by
          rw [hM_restrict j x₀, hx₀]⟩
      have hStrict : m * #(Finset.univ.image (M j)) * #{w ∈ Dj j | M j w = L j z} <
          Fintype.card (∀ t : ej j, V t.val) := by
        by_contra hGe
        push Not at hGe
        exact hNotR (Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hMemX, hMemIm⟩, hGe⟩)
      rw [← card_fiber_mul_card_image (M j) hMemIm] at hStrict
      have hImPos : 0 < #(Finset.univ.image (M j)) :=
        Finset.card_pos.mpr ⟨L j z, hMemIm⟩
      have hCancel : m * #{w ∈ Dj j | M j w = L j z} <
          #{w ∈ (Finset.univ : Finset (∀ t : ej j, V t.val)) | M j w = L j z} := by
        have hRearr : (m * #{w ∈ Dj j | M j w = L j z}) * #(Finset.univ.image (M j)) <
            #{w ∈ (Finset.univ : Finset (∀ t : ej j, V t.val)) | M j w = L j z} *
              #(Finset.univ.image (M j)) := by
          linarith
        exact Nat.lt_of_mul_lt_mul_right hRearr
      have hLhs : #{x ∈ (Finset.univ : Finset (∀ t : Fin m, V t)) |
          Φ x = z ∧ (fun t : ej j ↦ x t.val) ∈ D (ej j)} =
          #{w ∈ Dj j | M j w = L j z} := by
        rw [hFibBij j (fun w ↦ w ∈ D (ej j))]
        congr 1; ext w; simp [Dj, and_comm]
      have hRhs : #{x ∈ (Finset.univ : Finset (∀ t : Fin m, V t)) | Φ x = z} =
          #{w ∈ (Finset.univ : Finset (∀ t : ej j, V t.val)) | M j w = L j z} := by
        simpa using hFibBij j (fun _ ↦ True)
      rw [hLhs, hRhs]
      exact hCancel
    have hSumLt : ∑ j : Fin m, #{x ∈ (Finset.univ : Finset (∀ t : Fin m, V t)) |
        Φ x = z ∧ (fun t : ej j ↦ x t.val) ∈ D (ej j)} <
        #{x ∈ (Finset.univ : Finset (∀ t : Fin m, V t)) | Φ x = z} := by
      have hSumM : m * ∑ j : Fin m, #{x ∈ (Finset.univ : Finset (∀ t : Fin m, V t)) |
          Φ x = z ∧ (fun t : ej j ↦ x t.val) ∈ D (ej j)} <
          m * #{x ∈ (Finset.univ : Finset (∀ t : Fin m, V t)) | Φ x = z} := by
        rw [Finset.mul_sum]
        calc ∑ j : Fin m, m * #{x ∈ (Finset.univ : Finset (∀ t : Fin m, V t)) |
              Φ x = z ∧ (fun t : ej j ↦ x t.val) ∈ D (ej j)}
            < ∑ _j : Fin m, #{x ∈ (Finset.univ : Finset (∀ t : Fin m, V t)) | Φ x = z} :=
              Finset.sum_lt_sum_of_nonempty
                (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) (fun j _ ↦ hEachLt j)
          _ = m * #{x ∈ (Finset.univ : Finset (∀ t : Fin m, V t)) | Φ x = z} := by
              simp [Finset.sum_const]
      exact Nat.lt_of_mul_lt_mul_left hSumM
    have hCover : (Finset.univ.filter fun x : ∀ t : Fin m, V t ↦ Φ x = z) ⊆
        Finset.univ.biUnion fun j : Fin m ↦
          Finset.univ.filter fun x : ∀ t : Fin m, V t ↦
            Φ x = z ∧ (fun t : ej j ↦ x t.val) ∈ D (ej j) := by
      intro x hx
      have hΦx : Φ x = z := (Finset.mem_filter.mp hx).2
      obtain ⟨e, he, hNotDiff⟩ := hD_hit x
      obtain ⟨j, rfl⟩ := (powersetCard_pred_iff (by omega)).mp he
      have hInH : (fun t : ej j ↦ x t.val) ∈ H (ej j) :=
        (hMemH_ej j _).mpr (by rw [hM_restrict j x, hΦx]; exact (Finset.mem_sdiff.mp (hAll j)).1)
      have hInD : (fun t : ej j ↦ x t.val) ∈ D (ej j) := by
        by_contra hNotD
        exact hNotDiff ⟨hInH, hNotD⟩
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
        Finset.mem_filter.mpr ⟨Finset.mem_univ x, hΦx, hInD⟩⟩
    have hGe : #{x ∈ (Finset.univ : Finset (∀ t : Fin m, V t)) | Φ x = z} ≤
        ∑ j : Fin m, #{x ∈ (Finset.univ : Finset (∀ t : Fin m, V t)) |
          Φ x = z ∧ (fun t : ej j ↦ x t.val) ∈ D (ej j)} :=
      (Finset.card_le_card hCover).trans Finset.card_biUnion_le
    omega

/-! ### Part 4: Universe transfer and main theorem -/

private lemma transfer_removal_of_addEquiv.{u} {k m : ℕ} (A : Matrix (Fin k) (Fin m) ℤ)
    {ε δ : ℝ} {G₀ : Type} [AddCommGroup G₀] [Fintype G₀] [DecidableEq G₀]
    {G : Type u} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (φ : G₀ ≃+ G) (X : Fin m → Finset G)
    (hsol : (#{x ∈ Fintype.piFinset X | ∀ i, ∑ j, A i j • x j = 0} : ℝ) ≤
      δ * (Fintype.card G : ℝ) ^ ((m : ℤ) - (k : ℤ)))
    (hBase : ∀ X₀ : Fin m → Finset G₀,
      (#{x ∈ Fintype.piFinset X₀ | ∀ i, ∑ j, A i j • x j = 0} : ℝ) ≤
        δ * (Fintype.card G₀ : ℝ) ^ ((m : ℤ) - (k : ℤ)) →
      ∃ X₀' : Fin m → Finset G₀, (∀ j, X₀' j ⊆ X₀ j) ∧
        (∀ j, (#(X₀ j \ X₀' j) : ℝ) ≤ ε * (Fintype.card G₀ : ℝ)) ∧
        ∀ x ∈ Fintype.piFinset X₀', ∃ i, ∑ j, A i j • x j ≠ 0) :
    ∃ X' : Fin m → Finset G, (∀ j, X' j ⊆ X j) ∧
      (∀ j, (#(X j \ X' j) : ℝ) ≤ ε * (Fintype.card G : ℝ)) ∧
      ∀ x ∈ Fintype.piFinset X', ∃ i, ∑ j, A i j • x j ≠ 0 := by
  let X₀ : Fin m → Finset G₀ := fun j ↦ (X j).map φ.symm.toEquiv.toEmbedding
  have hCardG : Fintype.card G₀ = Fintype.card G := Fintype.card_congr φ.toEquiv
  have hSolEq : #{x ∈ Fintype.piFinset X₀ | ∀ i, ∑ j, A i j • x j = 0} =
      #{x ∈ Fintype.piFinset X | ∀ i, ∑ j, A i j • x j = 0} := by
    refine Finset.card_bij (fun x _ j ↦ φ (x j)) ?_ ?_ ?_
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxX, hx0⟩
      rw [Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
      · obtain ⟨g, hg, hgx⟩ := Finset.mem_map.mp (Fintype.mem_piFinset.mp hxX j)
        simpa [← hgx] using hg
      · have hmap := congrArg φ (hx0 i)
        simpa [map_sum, map_zsmul] using hmap
    · intro x₁ _ x₂ _ hEq
      funext j
      exact φ.injective (congrFun hEq j)
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxX, hx0⟩
      refine ⟨fun j ↦ φ.symm (x j), Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j ↦
        Finset.mem_map.mpr ⟨x j, Fintype.mem_piFinset.mp hxX j, rfl⟩, fun i ↦ ?_⟩,
        funext fun j ↦ φ.apply_symm_apply (x j)⟩
      have hmap := congrArg φ.symm (hx0 i)
      simpa [map_sum, map_zsmul] using hmap
  have hsol₀ : (#{x ∈ Fintype.piFinset X₀ | ∀ i, ∑ j, A i j • x j = 0} : ℝ) ≤
      δ * (Fintype.card G₀ : ℝ) ^ ((m : ℤ) - (k : ℤ)) := by
    rw [hSolEq, hCardG]; exact hsol
  obtain ⟨X₀', hSub₀, hCard₀, hNo₀⟩ := hBase X₀ hsol₀
  let X' : Fin m → Finset G := fun j ↦ (X₀' j).map φ.toEquiv.toEmbedding
  refine ⟨X', fun j g hg ↦ ?_, fun j ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨g₀, hg₀, rfl⟩ := Finset.mem_map.mp hg
    obtain ⟨g', hg', hEq⟩ := Finset.mem_map.mp (hSub₀ j hg₀)
    simpa [← hEq] using hg'
  · have hSdiff : X j \ X' j = (X₀ j \ X₀' j).map φ.toEquiv.toEmbedding := by
      ext g
      simp only [Finset.mem_sdiff, Finset.mem_map, Equiv.coe_toEmbedding, X', X₀]
      constructor
      · rintro ⟨hgX, hgNot⟩
        refine ⟨φ.symm g, ⟨⟨g, hgX, rfl⟩, fun h ↦ hgNot ⟨φ.symm g, h, φ.apply_symm_apply g⟩⟩,
          φ.apply_symm_apply g⟩
      · rintro ⟨g₀, ⟨⟨g', hg'X, hEq'⟩, hg₀Not⟩, rfl⟩
        have hg' : φ g₀ = g' := by
          simpa using congrArg φ hEq'.symm
        exact ⟨hg' ▸ hg'X, fun ⟨g₁, hg₁, hEq₁⟩ ↦ hg₀Not (φ.injective hEq₁ ▸ hg₁)⟩
    rw [hSdiff, Finset.card_map, ← hCardG]
    exact hCard₀ j
  · let x₀ : Fin m → G₀ := fun j ↦ φ.symm (x j)
    have hx₀ : x₀ ∈ Fintype.piFinset X₀' := by
      rw [Fintype.mem_piFinset]
      intro j
      obtain ⟨g₀, hg₀, hEq⟩ := Finset.mem_map.mp (Fintype.mem_piFinset.mp hx j)
      simpa [x₀, ← hEq] using hg₀
    obtain ⟨i, hi⟩ := hNo₀ x₀ hx₀
    refine ⟨i, fun hZero ↦ hi ?_⟩
    have hmap := congrArg φ.symm hZero
    simpa [x₀, map_sum, map_zsmul] using hmap

/-- **Uniform Abelian-Group Linear-System Removal Lemma** (Král'–Serra–Vena 2013): complete
proof (under standard Lean axioms) matching `Matrix.uniform_abelian_linear_removal`, with `δ`
depending only on
`(k, m, ε)` (uniform in the integer matrix `A` and coprime finite abelian group `G`). -/
theorem uniform_abelian_linear_removal_proof.{u} (k m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (A : Matrix (Fin k) (Fin m) ℤ)
        {G : Type u} [AddCommGroup G] [Fintype G] [DecidableEq G],
        Nat.Coprime (Fintype.card G) A.minorGcd.natAbs →
        ∀ X : Fin m → Finset G,
          (#{x ∈ Fintype.piFinset X | ∀ i, ∑ j, A i j • x j = 0} : ℝ) ≤
            δ * (Fintype.card G : ℝ) ^ ((m : ℤ) - (k : ℤ)) →
          ∃ X' : Fin m → Finset G, (∀ j, X' j ⊆ X j) ∧
            (∀ j, (#(X j \ X' j) : ℝ) ≤ ε * (Fintype.card G : ℝ)) ∧
            ∀ x ∈ Fintype.piFinset X', ∃ i, ∑ j, A i j • x j ≠ 0 := by
  have hZeroOrLt : ∀ (A : Matrix (Fin k) (Fin m) ℤ)
      {G : Type u} [AddCommGroup G] [Fintype G] [DecidableEq G]
      (X : Fin m → Finset G),
      (#{x ∈ Fintype.piFinset X | ∀ i, ∑ j, A i j • x j = 0} : ℝ) < 1 →
      ∃ X' : Fin m → Finset G, (∀ j, X' j ⊆ X j) ∧
        (∀ j, (#(X j \ X' j) : ℝ) ≤ ε * (Fintype.card G : ℝ)) ∧
        ∀ x ∈ Fintype.piFinset X', ∃ i, ∑ j, A i j • x j ≠ 0 := by
    intro A G _ _ _ X hLtOne
    have hZeroCard : #{x ∈ Fintype.piFinset X | ∀ i, ∑ j, A i j • x j = 0} = 0 := by
      have : #{x ∈ Fintype.piFinset X | ∀ i, ∑ j, A i j • x j = 0} < 1 := by
        exact_mod_cast hLtOne
      omega
    refine ⟨X, fun _ ↦ Subset.rfl, fun j ↦ by
      simp only [Finset.sdiff_self, Finset.card_empty, CharP.cast_eq_zero]; positivity,
      fun x hx ↦ ?_⟩
    by_contra hAll
    push Not at hAll
    have hPos : 0 < #{x ∈ Fintype.piFinset X | ∀ i, ∑ j, A i j • x j = 0} :=
      Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hAll⟩⟩
    omega
  have hG1LtOne : ∀ {δ : ℝ} (A : Matrix (Fin k) (Fin m) ℤ)
      {G : Type u} [AddCommGroup G] [Fintype G] [DecidableEq G]
      (hcop : Nat.Coprime (Fintype.card G) A.minorGcd.natAbs) (hZero : A.minorGcd = 0)
      (X : Fin m → Finset G),
      δ ≤ 1 / 2 →
      (#{x ∈ Fintype.piFinset X | ∀ i, ∑ j, A i j • x j = 0} : ℝ) ≤
        δ * (Fintype.card G : ℝ) ^ ((m : ℤ) - (k : ℤ)) →
      (#{x ∈ Fintype.piFinset X | ∀ i, ∑ j, A i j • x j = 0} : ℝ) < 1 := by
    intro δ A G _ _ _ hcop hZero X hδ_le hsol
    have hG1 : Fintype.card G = 1 := by simpa [hZero] using hcop
    rw [hG1, Nat.cast_one, one_zpow, mul_one] at hsol
    linarith
  -- Case 1: `k = 0`
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · refine ⟨min (1 / 2) (ε ^ m), lt_min (by norm_num) (pow_pos hε m),
      fun A {G} _ _ _ _ X hsol ↦ ?_⟩
    have hall : ((Fintype.piFinset X).filter fun x ↦ ∀ i : Fin 0, ∑ j, A i j • x j = 0) =
        Fintype.piFinset X :=
      Finset.filter_true_of_mem fun _ _ i ↦ Fin.elim0 i
    rw [hall, Fintype.card_piFinset] at hsol
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simp only [Finset.univ_eq_empty, Finset.prod_empty, Nat.cast_one, CharP.cast_eq_zero,
        sub_zero, zpow_zero, mul_one] at hsol
      linarith [min_le_left (1 / 2) (ε ^ 0)]
    · simp only [CharP.cast_eq_zero, sub_zero, zpow_natCast, Nat.cast_prod] at hsol
      have hprod_le : (∏ j : Fin m, (#(X j) : ℝ)) ≤
          ∏ _ : Fin m, (ε * (Fintype.card G : ℝ)) := by
        calc (∏ j : Fin m, (#(X j) : ℝ))
            ≤ ε ^ m * (Fintype.card G : ℝ) ^ m :=
              hsol.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
          _ = (ε * (Fintype.card G : ℝ)) ^ m := (mul_pow _ _ m).symm
          _ = ∏ _ : Fin m, (ε * (Fintype.card G : ℝ)) := by simp
      have hex : ∃ j₀ : Fin m, (#(X j₀) : ℝ) ≤ ε * (Fintype.card G : ℝ) := by
        by_contra h_all
        push Not at h_all
        let j₀ : Fin m := ⟨0, hm_pos⟩
        have hc : 0 < ε * (Fintype.card G : ℝ) :=
          mul_pos hε (by exact_mod_cast Fintype.card_pos (α := G))
        have hp_pos : 0 < ∏ _ ∈ Finset.univ.erase j₀, (ε * (Fintype.card G : ℝ)) :=
          Finset.prod_pos fun _ _ ↦ hc
        have hp_le : (∏ _ ∈ Finset.univ.erase j₀, (ε * (Fintype.card G : ℝ))) ≤
            ∏ j ∈ Finset.univ.erase j₀, (#(X j) : ℝ) := by
          gcongr with j _; exact (h_all j).le
        have h1 := (Finset.mul_prod_erase Finset.univ (fun _ : Fin m ↦ ε * (Fintype.card G : ℝ))
          (Finset.mem_univ j₀)).symm
        have h2 := (Finset.mul_prod_erase Finset.univ (fun j : Fin m ↦ (#(X j) : ℝ))
          (Finset.mem_univ j₀)).symm
        have hj₀_lt := h_all j₀
        nlinarith
      rcases hex with ⟨j₀, hj₀⟩
      refine ⟨fun j ↦ if j = j₀ then ∅ else X j, fun j ↦ ?_, fun j ↦ ?_, fun x hx ↦ ?_⟩
      · by_cases hj : j = j₀ <;> simp [hj]
      · by_cases hj : j = j₀
        · simpa [hj] using hj₀
        · simp only [hj, ↓reduceIte, Finset.sdiff_self, Finset.card_empty, CharP.cast_eq_zero]
          positivity
      · exact absurd (by simpa using Fintype.mem_piFinset.mp hx j₀) (Finset.notMem_empty (x j₀))
  -- Case 2: `m ≤ k`
  by_cases hmk : m ≤ k
  · refine ⟨1 / 2, by norm_num, fun A {G} _ _ _ _ X hsol ↦ hZeroOrLt A X ?_⟩
    have hG_ge : (1 : ℝ) ≤ (Fintype.card G : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := G)
    have hPow_le : (Fintype.card G : ℝ) ^ ((m : ℤ) - (k : ℤ)) ≤ 1 :=
      zpow_le_one_of_nonpos₀ hG_ge (by omega)
    linarith
  have hkm : k < m := Nat.lt_of_not_ge hmk
  -- Case 3: `m - k = 1`
  by_cases hs1 : m - k = 1
  · refine ⟨min (1 / 2) ε, lt_min (by norm_num) hε, fun A {G} _ _ _ hcop X hsol ↦ ?_⟩
    by_cases hA_zero : A.minorGcd = 0
    · exact hZeroOrLt A X (hG1LtOne A hcop hA_zero X (min_le_left _ _) hsol)
    obtain ⟨B, W, L, Q, d, _, hQ, hWB, hAB, hDiag, hdvd, hB, hW⟩ :=
      exists_kernel_matrices hkm A hA_zero
    have hsol_eps : (#{x ∈ Fintype.piFinset X | ∀ i, ∑ j, A i j • x j = 0} : ℝ) ≤
        ε * (Fintype.card G : ℝ) ^ ((m : ℤ) - (k : ℤ)) :=
      hsol.trans (mul_le_mul_of_nonneg_right (min_le_right _ _)
        (zpow_nonneg (Nat.cast_nonneg _) _))
    have hExp : (m : ℤ) - (k : ℤ) = 1 := by omega
    rw [hExp, zpow_one, card_sol_eq_card_kernel hkm hQ hWB hAB hDiag hdvd hB hW hcop X]
      at hsol_eps
    let S := (Finset.univ : Finset (Fin (m - k) → G)).filter fun z ↦
      ∀ j, ∑ r, B j r • z r ∈ X j
    let j₀ : Fin m := ⟨0, by omega⟩
    let R₀ : Finset G := S.image fun z ↦ ∑ r, B j₀ r • z r
    refine ⟨fun j ↦ if j = j₀ then X j \ R₀ else X j,
      fun j ↦ by by_cases hj : j = j₀ <;> simp [hj, Finset.sdiff_subset],
      fun j ↦ ?_, fun x hx ↦ ?_⟩
    · by_cases hj : j = j₀
      · subst hj
        simp only [↓reduceIte, sdiff_sdiff_right_self]
        have hLe : #(X j₀ ∩ R₀) ≤ #S :=
          (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_image_le
        exact (Nat.cast_le.mpr hLe).trans hsol_eps
      · simp only [hj, ↓reduceIte, Finset.sdiff_self, Finset.card_empty, CharP.cast_eq_zero]
        positivity
    · by_contra hSol
      push Not at hSol
      let z : Fin (m - k) → G := fun r ↦ ∑ t, W r t • x t
      have hxEq : ∀ j, x j = ∑ r, B j r • z r :=
        sol_eq_kernel_param hkm hQ hDiag hdvd hB hW hcop hSol
      have hzS : z ∈ S := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ z, fun j ↦ ?_⟩
        rw [← hxEq j]
        have hxj := Fintype.mem_piFinset.mp hx j
        by_cases hj : j = j₀
        · subst hj; simpa using (Finset.mem_sdiff.mp (by simpa using hxj)).1
        · simpa [hj] using hxj
      have hInR₀ : x j₀ ∈ R₀ := Finset.mem_image.mpr ⟨z, hzS, (hxEq j₀).symm⟩
      have hNotR₀ : x j₀ ∉ R₀ :=
        (Finset.mem_sdiff.mp (by simpa using Fintype.mem_piFinset.mp hx j₀)).2
      exact hNotR₀ hInR₀
  -- Case 4: `2 ≤ m - k`
  have hs2 : 2 ≤ m - k := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := LoebProduct.partite_hypergraph_removal (m := m) (k := m - 1)
    (by omega) (by omega) (div_pos hε hm_pos)
  refine ⟨min (1 / 2) δ₀, lt_min (by norm_num) hδ₀_pos, fun A {G} _ _ _ hcop X hsol ↦ ?_⟩
  by_cases hA_zero : A.minorGcd = 0
  · exact hZeroOrLt A X (hG1LtOne A hcop hA_zero X (min_le_left _ _) hsol)
  obtain ⟨B, W, L, Q, d, _, hQ, hWB, hAB, hDiag, hdvd, hB, hW⟩ :=
    exists_kernel_matrices hkm A hA_zero
  have hsol_δ₀ : (#{x ∈ Fintype.piFinset X | ∀ i, ∑ j, A i j • x j = 0} : ℝ) ≤
      δ₀ * (Fintype.card G : ℝ) ^ ((m : ℤ) - (k : ℤ)) :=
    hsol.trans (mul_le_mul_of_nonneg_right (min_le_right _ _)
      (zpow_nonneg (Nat.cast_nonneg _) _))
  obtain ⟨G₀, instACG, instFin, ⟨φ⟩⟩ :=
    (show ∃ (G₀ : Type) (_ : AddCommGroup G₀) (_ : Fintype G₀), Nonempty (G₀ ≃+ G) from
      let e : Fin (Fintype.card G) ≃ G := (Fintype.equivFin G).symm
      ⟨Fin (Fintype.card G), e.addCommGroup, inferInstance, ⟨e.addEquiv⟩⟩)
  classical
  refine transfer_removal_of_addEquiv A φ X hsol_δ₀ fun X₀ hsol₀ ↦ ?_
  have hCardEq : Fintype.card G₀ = Fintype.card G := Fintype.card_congr φ.toEquiv
  have hcop₀ : Nat.Coprime (Fintype.card G₀) A.minorGcd.natAbs := hCardEq ▸ hcop
  have hExp : (m : ℤ) - (k : ℤ) = ((m - k : ℕ) : ℤ) := by omega
  rw [hExp, zpow_natCast, card_sol_eq_card_kernel hkm hQ hWB hAB hDiag hdvd hB hW hcop₀ X₀] at hsol₀
  obtain ⟨X₀', hSub₀, hCard₀, hNoK₀⟩ :=
    kernel_removal_type0_of_delta (k := k) (m := m) hs2 (by omega) B W hWB hε hδ₀ X₀ hsol₀
  refine ⟨X₀', hSub₀, hCard₀, fun x hx ↦ ?_⟩
  by_contra hAll
  push Not at hAll
  let z : Fin (m - k) → G₀ := fun r ↦ ∑ t, W r t • x t
  obtain ⟨j, hj⟩ := hNoK₀ z
  exact hj (sol_eq_kernel_param hkm hQ hDiag hdvd hB hW hcop₀ hAll j ▸
    Fintype.mem_piFinset.mp hx j)

/-- **Abelian-Group Linear-System Removal Lemma** (Král'–Serra–Vena 2013): complete under standard
  Lean axioms
proof matching the exact signature of `Matrix.abelian_linear_removal`. -/
theorem abelian_linear_removal_proof.{u} {k m : ℕ} (A : Matrix (Fin k) (Fin m) ℤ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {G : Type u} [AddCommGroup G] [Fintype G] [DecidableEq G],
        Nat.Coprime (Fintype.card G) A.minorGcd.natAbs →
        ∀ X : Fin m → Finset G,
          (#{x ∈ Fintype.piFinset X | ∀ i, ∑ j, A i j • x j = 0} : ℝ) ≤
            δ * (Fintype.card G : ℝ) ^ ((m : ℤ) - (k : ℤ)) →
          ∃ X' : Fin m → Finset G, (∀ j, X' j ⊆ X j) ∧
            (∀ j, (#(X j \ X' j) : ℝ) ≤ ε * (Fintype.card G : ℝ)) ∧
            ∀ x ∈ Fintype.piFinset X', ∃ i, ∑ j, A i j • x j ≠ 0 := by
  obtain ⟨δ, hδ_pos, hδ⟩ := uniform_abelian_linear_removal_proof.{u} k m hε
  exact ⟨δ, hδ_pos, fun {G} _ _ _ ↦ hδ A⟩

end Matrix
