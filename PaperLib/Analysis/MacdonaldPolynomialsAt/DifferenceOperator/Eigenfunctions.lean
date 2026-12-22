module

public import PaperLib.Analysis.MacdonaldPolynomialsAt.DifferenceOperator.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basic

import PaperLib.Analysis.MacdonaldPolynomialsAt.DifferenceOperator.Erasure
import TauCeti.Algebra.MvPolynomial.Monomial
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Symmetric

/-!
# Exact Polynomial Eigenfunctions of the Cleared Macdonald Difference Operator

This module establishes exact polynomial eigenfunction equations for the Vandermonde-cleared first
Macdonald difference operator `TauCeti.macdonaldClearedOp` over an arbitrary commutative ring:
elementary symmetric polynomials $e_r$ at general $(q, t)$, monomial symmetric polynomials $m_\mu$
at $t = 1$, and diagram and partition Schur polynomials at $t = q$, together with concrete `Fin 2`
witnesses over $\mathbb{Z}$.

## Main declarations

- `TauCeti.macdonaldClearedOp_esymm`: single-column eigenfunction equation for
  `MvPolynomial.esymm (Fin N) R r` ($r \le N$) at arbitrary $(q, t)$.
- `TauCeti.macdonaldClearedOp_one_right_msymm`: monomial symmetric eigenfunction equation for
  `MvPolynomial.msymm (Fin N) R μ` at $t = 1$.
- `TauCeti.macdonaldClearedOp_self_eq`, `TauCeti.macdonaldClearedOp_self_diagramSchurPoly`,
  `TauCeti.macdonaldClearedOp_self_schurPoly`: operator factorization and Schur eigenfunction
  equations along the diagonal $t = q$.
- `TauCeti.macdonaldClearedOp_esymm_fin_two_int_ne_zero`,
  `TauCeti.not_exists_eigenvalue_macdonaldClearedOp_X_zero_int`,
  `TauCeti.macdonaldClearedOp_self_schurPoly_fin_two_int_ne_zero`: `Fin 2` non-vacuity and
  non-tautology witnesses over $\mathbb{Z}$.

## Source correspondence

- reused from `TauCeti`
  (`TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant`).
- `TauCeti.macdonaldClearedOp_esymm`,
  `TauCeti.macdonaldClearedOp_one_right_msymm`, `TauCeti.macdonaldClearedOp_self_eq`,
  `TauCeti.macdonaldClearedOp_self_diagramSchurPoly`, `TauCeti.macdonaldClearedOp_self_schurPoly`.

## References

* Masatoshi Noumi, Ayako Sano, *An infinite family of higher-order difference operators that
  commute with Ruijsenaars operators of type A*, arXiv:2012.03135 (2021) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

namespace TauCeti

open MvPolynomial Finset

section Eigenfunctions

private theorem qShift_esymm_eq_add_qShift_zero {σ R : Type*} [Fintype σ] [CommRing R]
    (q : R) (i : σ) (r : ℕ) :
    MvPolynomial.qShift q i (MvPolynomial.esymm σ R r) =
      MvPolynomial.C q * MvPolynomial.esymm σ R r +
        MvPolynomial.C (1 - q) * MvPolynomial.qShift 0 i (MvPolynomial.esymm σ R r) := by
  classical
  rw [esymm, map_sum, map_sum, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun s _ ↦ ?_
  by_cases hi : i ∈ s
  · rw [← mul_prod_erase s _ hi, map_mul, map_mul, qShift_X_self, qShift_X_self, map_zero,
      zero_mul, zero_mul, mul_zero, add_zero]
    have hrest : qShift q i (∏ x ∈ s.erase i, (X x : MvPolynomial σ R)) =
        ∏ x ∈ s.erase i, X x := by
      rw [map_prod]; exact prod_congr rfl fun x hx ↦ qShift_X_of_ne q (ne_of_mem_erase hx)
    rw [hrest, mul_assoc]
  · have hfix : ∀ q' : R,
        qShift q' i (∏ x ∈ s, (X x : MvPolynomial σ R)) = ∏ x ∈ s, X x := fun q' ↦ by
      rw [map_prod]; exact prod_congr rfl fun x hx ↦ qShift_X_of_ne q' (fun h ↦ hi (h ▸ hx))
    rw [hfix q, hfix 0, ← add_mul, ← map_add]
    have h1 : q + (1 - q) = 1 := by ring
    rw [h1, map_one, one_mul]

/-- **Single-column eigenfunctions at general $(q, t)$.** For every $r \le N$ and arbitrary
parameters $q, t$ in a commutative ring $R$, the elementary symmetric polynomial $e_r$ is an
exact polynomial eigenfunction of `TauCeti.macdonaldClearedOp q t` with eigenvalue
`TauCeti.macdonaldEigenvalue N q t (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones r))`. -/
theorem macdonaldClearedOp_esymm {N r : ℕ} {R : Type*} [CommRing R] (hr : r ≤ N) (q t : R) :
    macdonaldClearedOp q t (MvPolynomial.esymm (Fin N) R r) =
      MvPolynomial.C
          (macdonaldEigenvalue N q t (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones r))) *
        vandermondeProd N R *
        MvPolynomial.esymm (Fin N) R r := by
  have hsplit : macdonaldClearedOp q t (esymm (Fin N) R r) =
      C q * macdonaldClearedOp 1 t (esymm (Fin N) R r) +
        C (1 - q) * macdonaldClearedOp 0 t (esymm (Fin N) R r) := by
    simp only [macdonaldClearedOp_apply, mul_sum]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [qShift_esymm_eq_add_qShift_zero q i r, qShift_one_left]; ring
  have hrow : ∀ i : ℕ,
      (_root_.YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones r)).rowLen i =
        if i < r then 1 else 0 := by
    intro i
    rw [_root_.YoungDiagram.rowLen_ofPartition, TauCeti.Nat.Partition.ones_parts]
    have hlen : ((Multiset.replicate r 1).sort (· ≥ ·)).length = r := by
      rw [Multiset.length_sort, Multiset.card_replicate]
    by_cases hi : i < r
    · have hi' : i < ((Multiset.replicate r 1).sort (· ≥ ·)).length := by omega
      rw [ite_eq_left hi, List.getD_eq_getElem _ _ hi']
      exact Multiset.eq_of_mem_replicate
        ((Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem hi'))
    · have hi' : ((Multiset.replicate r 1).sort (· ≥ ·)).length ≤ i := by omega
      rw [ite_eq_right hi, List.getD_eq_default _ _ hi']
  have heig : macdonaldEigenvalue N q t
        (_root_.YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones r)) =
      q * (∑ j : Fin N, t ^ (N - 1 - (j : ℕ))) +
        (1 - q) * (∑ m ∈ range (N - r), t ^ m) := by
    rw [macdonaldEigenvalue_def]
    have hterm : ∀ j : Fin N,
        q ^ (_root_.YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones r)).rowLen j *
          t ^ (N - 1 - (j : ℕ)) =
        q * t ^ (N - 1 - (j : ℕ)) +
          if r ≤ (j : ℕ) then (1 - q) * t ^ (N - 1 - (j : ℕ)) else 0 := by
      intro j; rw [hrow j]
      by_cases hj : (j : ℕ) < r
      · rw [ite_eq_left hj, ite_eq_right (not_le.mpr hj), pow_one, add_zero]
      · rw [ite_eq_right hj, ite_eq_left (not_lt.mp hj), pow_zero]; ring
    simp_rw [hterm, sum_add_distrib, ← mul_sum, ← sum_filter, ← mul_sum]
    congr 2
    refine sum_bij (fun (j : Fin N) _ ↦ N - 1 - (j : ℕ))
      (fun j hj ↦ by
        have hj' := (mem_filter.mp hj).2
        exact mem_range.mpr (by have := j.isLt; omega))
      (fun j₁ _ j₂ _ heq ↦ by
        have := j₁.isLt; have := j₂.isLt
        exact Fin.ext (by omega))
      (fun m hm ↦ by
        have hm' := mem_range.mp hm
        refine ⟨⟨N - 1 - m, by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
        · change r ≤ N - 1 - m; omega
        · change N - 1 - (N - 1 - m) = m; omega)
      (fun _ _ ↦ rfl)
  rw [hsplit, macdonaldClearedOp_one_left, macdonaldClearedOp_zero_esymm hr, heig, map_add,
    map_mul, map_mul]
  ring

/-- **Monomial symmetric eigenfunctions at $t = 1$.** For any partition $\mu \vdash n$ with at
most $N$ parts over a commutative ring $R$, the monomial symmetric polynomial $m_\mu$ is an exact
eigenfunction of `TauCeti.macdonaldClearedOp q 1` with eigenvalue
`TauCeti.macdonaldEigenvalue N q 1 (YoungDiagram.ofPartition μ)`. -/
theorem macdonaldClearedOp_one_right_msymm {N n : ℕ} {R : Type*} [CommRing R]
    (q : R) (μ : n.Partition) (hμ : μ.parts.card ≤ N) :
    macdonaldClearedOp q 1 (MvPolynomial.msymm (Fin N) R μ) =
      MvPolynomial.C (macdonaldEigenvalue N q 1 (YoungDiagram.ofPartition μ)) *
        vandermondeProd N R *
        MvPolynomial.msymm (Fin N) R μ := by
  have hrow_mset : Multiset.map (fun j : Fin N ↦ (_root_.YoungDiagram.ofPartition μ).rowLen j)
        (univ : Finset (Fin N)).val =
      μ.parts + Multiset.replicate (N - μ.parts.card) 0 := by
    have hlen : (μ.parts.sort (· ≥ ·)).length = μ.parts.card := Multiset.length_sort _
    have hval : Multiset.map (Fin.val : Fin N → ℕ) (univ : Finset (Fin N)).val =
        Multiset.range N := by
      rw [← Finset.range_val, ← Nat.Iio_eq_range, ← Fin.map_valEmbedding_univ, Finset.map_val]
      rfl
    have hreindex : Multiset.map (fun j : Fin N ↦ (_root_.YoungDiagram.ofPartition μ).rowLen j)
          (univ : Finset (Fin N)).val =
        ((List.range N).map fun i ↦ (μ.parts.sort (· ≥ ·)).getD i 0 : List ℕ) := by
      rw [Multiset.map_congr rfl (g := (fun i : ℕ ↦ (μ.parts.sort (· ≥ ·)).getD i 0) ∘ Fin.val)
        fun j _ ↦ by rw [_root_.YoungDiagram.rowLen_ofPartition]; rfl, ← Multiset.map_map, hval]
      rfl
    have hlist : ((List.range N).map fun i ↦ (μ.parts.sort (· ≥ ·)).getD i 0) =
        μ.parts.sort (· ≥ ·) ++ List.replicate (N - (μ.parts.sort (· ≥ ·)).length) 0 := by
      refine List.ext_getElem (by simp [hlen]; omega) fun i h₁ h₂ ↦ ?_
      rw [List.getElem_map, List.getElem_range]
      rcases lt_or_ge i (μ.parts.sort (· ≥ ·)).length with hi | hi
      · rw [List.getElem_append_left hi, List.getD_eq_getElem _ _ hi]
      · rw [List.getElem_append_right hi, List.getElem_replicate, List.getD_eq_default _ _ hi]
    rw [hreindex, hlist, ← Multiset.coe_add, Multiset.sort_eq, Multiset.coe_replicate, hlen]
  have hsum : ∑ i : Fin N, qShift q i (msymm (Fin N) R μ) =
      C (∑ j : Fin N, q ^ (_root_.YoungDiagram.ofPartition μ).rowLen j) *
        msymm (Fin N) R μ := by
    rw [msymm, Finset.mul_sum]
    conv_lhs => enter [2, i]; rw [map_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun s _ ↦ ?_
    rw [prod_map_X_eq_monomial]
    set d : Fin N →₀ ℕ := s.val.val.toFinsupp
    simp_rw [qShift_monomial, one_mul]
    rw [← map_sum (monomial d), C_mul_monomial, mul_one]
    congr 1
    have hd_parts : Multiset.map d d.support.val = μ.parts := by
      have hsup : d.support.val = s.val.val.dedup :=
        congrArg Finset.val (Multiset.toFinsupp_support s.val.val)
      have hofSym : (Nat.Partition.ofSym s.val).parts =
          s.val.val.dedup.map (fun a ↦ Multiset.count a s.val.val) := rfl
      rw [← s.property, hofSym, hsup]
      exact Multiset.map_congr rfl fun a _ ↦ Multiset.toFinsupp_apply s.val.val a
    have hd_card : d.support.card = μ.parts.card := by
      rw [← hd_parts, Multiset.card_map, Finset.card_def]
    have hd_mset : Multiset.map d (univ : Finset (Fin N)).val =
        μ.parts + Multiset.replicate (N - μ.parts.card) 0 := by
      have hval : (univ : Finset (Fin N)).val = d.support.val + d.supportᶜ.val := by
        rw [Finset.compl_eq_univ_sdiff, Finset.sdiff_val,
          add_tsub_cancel_of_le (Finset.val_le_iff.mpr d.support.subset_univ)]
      have hzero : Multiset.map d d.supportᶜ.val =
          Multiset.replicate (N - d.support.card) 0 := by
        rw [Multiset.map_congr rfl (g := fun _ ↦ (0 : ℕ)) fun x hx ↦
          Finsupp.notMem_support_iff.mp (Finset.mem_compl.mp hx), Multiset.map_const']
        exact congrArg (Multiset.replicate · 0)
          ((Finset.card_compl d.support).trans (by rw [Fintype.card_fin]))
      rw [hval, Multiset.map_add, hd_parts, hzero, hd_card]
    have hsum_eq := congrArg (fun m : Multiset ℕ ↦ (m.map (q ^ ·)).sum)
      (hd_mset.trans hrow_mset.symm)
    simpa only [Finset.sum_eq_multiset_sum, Multiset.map_map, Function.comp_def] using hsum_eq
  rw [macdonaldClearedOp_one_right, hsum, macdonaldEigenvalue_one_right]; ring

/-- **Operator factorization at $t = q$.** Along the Schur diagonal $t = q$, the $i$-th weight of
`TauCeti.macdonaldClearedOp q q` equals $T_{q, i}(\Delta_N(X))$, so
$\widetilde{D}_N^1(q, q)(f) = \sum_{i=0}^{N-1} T_{q, i}(f \cdot \Delta_N(X))$. -/
theorem macdonaldClearedOp_self_eq {N : ℕ} {R : Type*} [CommRing R]
    (q : R) (f : MvPolynomial (Fin N) R) :
    macdonaldClearedOp q q f =
      ∑ i : Fin N, MvPolynomial.qShift q i (f * vandermondeProd N R) := by
  rw [macdonaldClearedOp_apply]
  refine sum_congr rfl fun i _ ↦ ?_
  have hqvan : qShift q i (vandermondeProd N R) =
      (-1) ^ (i : ℕ) *
        (∏ k : Fin N, ∏ l ∈ (Ioi k).filter (fun l ↦ k ≠ i ∧ l ≠ i), (X k - X l)) *
        ∏ j ∈ univ.erase i, (C q * X i - X j) := by
    conv_lhs => rw [vandermondeProd_eq_mul_erase i]
    rw [map_mul, map_mul, map_pow, map_neg, map_one]
    congr 2
    · rw [map_prod]; refine prod_congr rfl fun k _ ↦ ?_
      rw [map_prod]; refine prod_congr rfl fun l hl ↦ ?_
      obtain ⟨hki, hli⟩ := (mem_filter.mp hl).2
      rw [map_sub, qShift_X_of_ne q hki, qShift_X_of_ne q hli]
    · rw [map_prod]; refine prod_congr rfl fun j hj ↦ ?_
      rw [map_sub, qShift_X_self, qShift_X_of_ne q (ne_of_mem_erase hj)]
  rw [map_mul, mul_comm (qShift q i f), hqvan]

private theorem sum_qShift_alternant {N : ℕ} {R : Type*} [CommRing R]
    (q : R) (α : Fin N → ℕ) :
    ∑ i : Fin N, MvPolynomial.qShift q i (alternant (Fin N) R α) =
      MvPolynomial.C (∑ j : Fin N, q ^ α j) * alternant (Fin N) R α := by
  rw [alternant_eq_sum]
  simp only [Units.smul_def, map_sum, map_zsmul]
  have hterm : ∀ (i : Fin N) (τ : Equiv.Perm (Fin N)),
      qShift q i (∏ j : Fin N, (X (τ j) : MvPolynomial (Fin N) R) ^ α j) =
        C (q ^ α (τ.symm i)) * ∏ j : Fin N, (X (τ j) : MvPolynomial (Fin N) R) ^ α j := by
    intro i τ
    conv_lhs => rw [← mul_prod_erase univ _ (mem_univ (τ.symm i))]
    conv_rhs =>
      rw [← mul_prod_erase univ (fun j : Fin N ↦ (X (τ j) : MvPolynomial (Fin N) R) ^ α j)
        (mem_univ (τ.symm i))]
    rw [map_mul, map_pow, Equiv.apply_symm_apply, qShift_X_self, mul_pow, ← map_pow,
      ← mul_assoc]
    congr 1; rw [map_prod]
    refine prod_congr rfl fun j hj ↦ ?_
    have hne : τ j ≠ i := fun h ↦ (ne_of_mem_erase hj) (by rw [← h, Equiv.symm_apply_apply])
    rw [map_pow, qShift_X_of_ne q hne]
  simp_rw [hterm]; rw [sum_comm]
  have hsum : ∀ τ : Equiv.Perm (Fin N),
      ∑ i : Fin N, (Equiv.Perm.sign τ : ℤ) •
          (C (q ^ α (τ.symm i)) * ∏ j : Fin N, (X (τ j) : MvPolynomial (Fin N) R) ^ α j) =
        C (∑ j : Fin N, q ^ α j) *
          ((Equiv.Perm.sign τ : ℤ) •
            ∏ j : Fin N, (X (τ j) : MvPolynomial (Fin N) R) ^ α j) := by
    intro τ
    rw [← smul_sum, mul_smul_comm, ← sum_mul, ← map_sum,
      Equiv.sum_comp τ.symm (fun j : Fin N ↦ q ^ α j)]
  simp_rw [hsum, ← mul_sum]; rw [map_sum]

/-- **Diagram Schur eigenfunctions at $t = q$.** For any Young diagram $\mu$ with at most $N$ rows
($\mu.\mathrm{colLen}\,0 \le N$) over a commutative ring $R$, the Schur polynomial
`TauCeti.diagramSchurPoly N R μ` is an exact eigenfunction of `TauCeti.macdonaldClearedOp q q`
with eigenvalue `TauCeti.macdonaldEigenvalue N q q μ`. -/
theorem macdonaldClearedOp_self_diagramSchurPoly {N : ℕ} {R : Type*} [CommRing R]
    (q : R) (μ : _root_.YoungDiagram) (hμ : μ.colLen 0 ≤ N) :
    macdonaldClearedOp q q (diagramSchurPoly N R μ) =
      MvPolynomial.C (macdonaldEigenvalue N q q μ) * vandermondeProd N R *
        diagramSchurPoly N R μ := by
  have hbialt : diagramSchurPoly N R μ * vandermondeProd N R =
      alternant (Fin N) R (fun j ↦ μ.betaNumber N j) := by
    rw [vandermondeProd_eq_alternant]
    exact diagramSchurPoly_mul_alternant N μ hμ
  rw [macdonaldClearedOp_self_eq, hbialt, sum_qShift_alternant, ← macdonaldEigenvalue_self,
    ← hbialt]
  ring

/-- **Partition Schur eigenfunctions at $t = q$.** For any partition $\mu \vdash n$ with at most
$N$ parts over a commutative ring $R$, the Schur polynomial `TauCeti.schurPoly (Fin N) R μ` is an
exact eigenfunction of `TauCeti.macdonaldClearedOp q q` with eigenvalue
`TauCeti.macdonaldEigenvalue N q q (YoungDiagram.ofPartition μ)`. -/
theorem macdonaldClearedOp_self_schurPoly {N n : ℕ} {R : Type*} [CommRing R]
    (q : R) (μ : n.Partition) (hμ : μ.parts.card ≤ N) :
    macdonaldClearedOp q q (schurPoly (Fin N) R μ) =
      MvPolynomial.C (macdonaldEigenvalue N q q (YoungDiagram.ofPartition μ)) *
        vandermondeProd N R * schurPoly (Fin N) R μ := by
  rw [schurPoly_eq_rename, rename_diagramSchurPoly]
  exact macdonaldClearedOp_self_diagramSchurPoly q (_root_.YoungDiagram.ofPartition μ)
    ((_root_.YoungDiagram.colLen_zero_ofPartition μ).trans_le hμ)

end Eigenfunctions

section Witnesses

/-- Non-vacuity witness on `Fin 2` over $\mathbb{Z}$: at $(q, t) = (2, 3)$, the single-column
elementary symmetric polynomial $e_1(X_0, X_1) = X_0 + X_1$ is a nonzero eigenfunction of
`TauCeti.macdonaldClearedOp` with nonzero output $7 (X_0 - X_1)(X_0 + X_1)$. -/
theorem macdonaldClearedOp_esymm_fin_two_int_ne_zero :
    macdonaldClearedOp (2 : ℤ) 3 (MvPolynomial.esymm (Fin 2) ℤ 1) =
        MvPolynomial.C 7 * vandermondeProd 2 ℤ * MvPolynomial.esymm (Fin 2) ℤ 1 ∧
      macdonaldClearedOp (2 : ℤ) 3 (MvPolynomial.esymm (Fin 2) ℤ 1) ≠ 0 := by
  have hsort : ((Multiset.replicate 1 1).sort (· ≥ ·)) = [1] := by simp
  have heig : macdonaldEigenvalue 2 (2 : ℤ) 3
      (_root_.YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones 1)) = 7 := by
    rw [macdonaldEigenvalue_two]
    have hr0 : (_root_.YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones 1)).rowLen 0 = 1 := by
      rw [_root_.YoungDiagram.rowLen_ofPartition, TauCeti.Nat.Partition.ones_parts, hsort]; rfl
    have hr1 : (_root_.YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones 1)).rowLen 1 = 0 := by
      rw [_root_.YoungDiagram.rowLen_ofPartition, TauCeti.Nat.Partition.ones_parts, hsort]; rfl
    rw [hr0, hr1]; norm_num
  have hmain := macdonaldClearedOp_esymm (N := 2) (r := 1) (R := ℤ) (by decide) 2 3
  rw [heig] at hmain
  refine ⟨hmain, fun h0 ↦ ?_⟩
  have heval := congrArg (MvPolynomial.eval ![1, 0]) (h0.symm.trans hmain)
  simp [vandermondeProd_two, esymm_one, Fin.sum_univ_two] at heval

/-- Non-tautology witness on `Fin 2` over $\mathbb{Z}$: $X_0 \in \mathbb{Z}[X_0, X_1]$ is not a
Vandermonde-cleared eigenfunction of `TauCeti.macdonaldClearedOp 2 3`. -/
theorem not_exists_eigenvalue_macdonaldClearedOp_X_zero_int :
    ¬ ∃ c : ℤ, macdonaldClearedOp (2 : ℤ) 3 (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) =
      MvPolynomial.C c * vandermondeProd 2 ℤ * MvPolynomial.X 0 := by
  rintro ⟨c, hc⟩
  have heval := congrArg (MvPolynomial.eval ![1, 1]) hc
  simp [macdonaldClearedOp_two_apply, vandermondeProd_two] at heval

/-- Non-vacuity witness on `Fin 2` over $\mathbb{Z}$ for
`TauCeti.macdonaldClearedOp_self_schurPoly`: for the single-row partition $\mu = (2) \vdash 2$ at
$q = 2$, the Schur polynomial $s_{(2)}$ has nonzero image under `TauCeti.macdonaldClearedOp 2 2`. -/
theorem macdonaldClearedOp_self_schurPoly_fin_two_int_ne_zero :
    macdonaldClearedOp (2 : ℤ) 2
        (schurPoly (Fin 2) ℤ (_root_.Nat.Partition.indiscrete 2)) ≠ 0 := by
  have hcard : (_root_.Nat.Partition.indiscrete 2).parts.card ≤ 2 := by
    rw [_root_.Nat.Partition.indiscrete_parts (by decide)]; simp
  have hmain := macdonaldClearedOp_self_schurPoly (N := 2) (R := ℤ) 2
    (_root_.Nat.Partition.indiscrete 2) hcard
  have hsort : (({2} : Multiset ℕ).sort (· ≥ ·)) = [2] := by simp
  have heig : macdonaldEigenvalue 2 (2 : ℤ) 2
      (_root_.YoungDiagram.ofPartition (_root_.Nat.Partition.indiscrete 2)) = 9 := by
    have hp := _root_.Nat.Partition.indiscrete_parts (n := 2) (by decide)
    have hr0 : (_root_.YoungDiagram.ofPartition (_root_.Nat.Partition.indiscrete 2)).rowLen 0 = 2 :=
      by rw [_root_.YoungDiagram.rowLen_ofPartition, hp, hsort]; rfl
    have hr1 : (_root_.YoungDiagram.ofPartition (_root_.Nat.Partition.indiscrete 2)).rowLen 1 = 0 :=
      by rw [_root_.YoungDiagram.rowLen_ofPartition, hp, hsort]; rfl
    rw [macdonaldEigenvalue_two, hr0, hr1]; norm_num
  have hC9 : (MvPolynomial.C 9 : MvPolynomial (Fin 2) ℤ) ≠ 0 := by simp
  have hvan : vandermondeProd 2 ℤ ≠ 0 := fun hz ↦ by
    have hv := congrArg (MvPolynomial.eval ![1, 0]) hz
    simp [vandermondeProd_two] at hv
  have hschur : schurPoly (Fin 2) ℤ (_root_.Nat.Partition.indiscrete 2) ≠ 0 := by
    rw [ne_eq, schurPoly_eq_zero_iff, Fintype.card_fin]
    exact not_lt.mpr
      ((_root_.YoungDiagram.colLen_ofPartition_indiscrete_le_one 2).trans (by decide))
  rw [hmain, heig]
  exact mul_ne_zero (mul_ne_zero hC9 hvan) hschur

end Witnesses

end TauCeti
