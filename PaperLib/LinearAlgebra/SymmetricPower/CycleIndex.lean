/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.SchurTriangular
public import PaperLib.LinearAlgebra.SymmetricPower.Polarization
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.GroupTheory.Perm.Partition
public import TauCeti.RingTheory.MvPolynomial.Symmetric.PowerSum.Basic

import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Basic

/-!
# Cycle-Index Trace Formula and Schur Eigenvalue Expansion for Symmetric Powers

This module develops the combinatorial partition centralizer product $z_\beta$, the Pólya–Frobenius
cycle-index expansion of the complete homogeneous symmetric polynomials $h_k$ in terms of power-sum
products $p_\beta$, the universe-polymorphic cycle-index trace formula
$$\mathrm{tr}(\mathrm{Sym}_\iota(f))
  = \sum_{\beta \vdash |\iota|} z_\beta^{-1} \prod_{m \in \beta} \mathrm{tr}(f^m)$$
(and its specialization $\mathrm{tr}(\vee^k f)$ on `Sym[K]^k V`) for endomorphisms of
finite-dimensional vector spaces over characteristic-zero fields under standard Lean axioms, and
the Schur upper-triangular eigenvalue formula
$\mathrm{tr}(\vee^k A) = h_k(T_{0,0}, \dots, T_{n-1,n-1})$ for complex square matrices.

## Main declarations

* `Nat.Partition.centralizerProd`, `Nat.Partition.centralizerProd_def`,
  `Nat.Partition.centralizerProd_pos`, `Nat.Partition.card_filter_perm_parts_mul_centralizerProd`,
  `Nat.Partition.centralizerProd_dvd_factorial`: partition centralizer product
  $z_\beta = \prod_j j^{m_j(\beta)} m_j(\beta)!$, positivity, permutation cycle-type fiber count,
  and divisibility of $k!$.
* `MvPolynomial.factorial_mul_hsymm_eq_sum_partition`, `MvPolynomial.hsymm_eq_sum_partition`:
  cycle-index expansions of $k!\, h_k$ over commutative rings and of $h_k$ over characteristic-zero
  fields.
* `SymmetricPower.trace_map_fintype_eq_sum_partition`,
  `SymmetricPower.trace_map_eq_sum_partition`: universe-polymorphic cycle-index trace formula for
  symmetric tensor powers over any characteristic-zero field.
* `SymmetricPower.trace_map_toEuclideanLin_eq_eval_hsymm`,
  `SymmetricPower.exists_trace_map_toEuclideanLin_eq_eval_hsymm`,
  `SymmetricPower.trace_map_fin_two_upperTriangular_witness`: Schur upper-triangular eigenvalue
  formula for traces of symmetric tensor powers of complex matrices and concrete $2 \times 2$
  non-normal verification.

## References

* H. A. Issa, B. Mourad, H. Abbas, *New applications to combinatorics and invariant matrix norms
  of an integral representation of natural powers of the numerical values*, arXiv:2106.03810
  (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped TensorProduct Matrix
open TauCeti

/-! ### Partition centralizer product and cycle-index expansion of $h_k$ -/

namespace Nat.Partition

/-- The centralizer product $z_\beta = \prod_j j^{m_j} m_j!$ of an integer partition
`β : k.Partition`, where $m_j$ is the multiplicity of part $j$ in $\beta$. -/
def centralizerProd {k : ℕ} (β : k.Partition) : ℕ :=
  ∏ j ∈ β.parts.toFinset, j ^ (β.parts.count j) * Nat.factorial (β.parts.count j)

/-- Definitional expansion of `Nat.Partition.centralizerProd`. -/
theorem centralizerProd_def {k : ℕ} (β : k.Partition) :
    β.centralizerProd =
      ∏ j ∈ β.parts.toFinset, j ^ (β.parts.count j) * Nat.factorial (β.parts.count j) := by
  rfl

/-- The centralizer product `β.centralizerProd` is strictly positive for every partition `β`. -/
theorem centralizerProd_pos {k : ℕ} (β : k.Partition) : 0 < β.centralizerProd := by
  rw [centralizerProd_def]
  refine Finset.prod_pos fun j hj ↦ ?_
  exact mul_pos (pow_pos (β.parts_pos (Multiset.mem_toFinset.mp hj)) _) (Nat.factorial_pos _)

/-- Orbit-stabilizer identity for cycle partitions in `Equiv.Perm α`: the number of permutations of
a finite type `α` with full cycle partition `β` multiplied by `β.centralizerProd` equals
`(|α|)!`. -/
theorem card_filter_perm_parts_mul_centralizerProd {α : Type*} [Fintype α] [DecidableEq α]
    (β : (Fintype.card α).Partition) :
    (Finset.univ.filter fun π : Equiv.Perm α ↦ π.partition = β).card * β.centralizerProd =
      Nat.factorial (Fintype.card α) := by
  classical
  rw [centralizerProd_def]
  let k := Fintype.card α
  let m : Multiset ℕ := β.parts.filter (2 ≤ ·)
  have hm_sum : m.sum ≤ k := by
    have hsub : ∀ s : Multiset ℕ, (s.filter (2 ≤ ·)).sum ≤ s.sum := by
      intro s
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        rw [Multiset.filter_cons]
        split_ifs <;> simp <;> omega
    exact (hsub β.parts).trans_eq β.parts_sum
  have hm_ge : ∀ a ∈ m, 2 ≤ a := fun a ha ↦ (Multiset.mem_filter.mp ha).2
  have hcount_one : β.parts.count 1 = k - m.sum := by
    have hsplit : β.parts = m + β.parts.filter (fun a ↦ ¬ 2 ≤ a) :=
      (Multiset.filter_add_not (2 ≤ ·) β.parts).symm
    have hfilt1 : β.parts.filter (fun a ↦ ¬ 2 ≤ a) =
        Multiset.replicate (β.parts.count 1) 1 := by
      ext a
      rw [Multiset.count_filter, Multiset.count_replicate]
      rcases lt_trichotomy a 1 with ha0 | rfl | ha2
      · obtain rfl : a = 0 := by omega
        simp [Multiset.count_eq_zero.mpr fun hp ↦ (β.parts_pos hp).ne' rfl]
      · simp
      · have h1a : 1 ≠ a := by omega
        have hnot : ¬ (¬ 2 ≤ a) := by omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot),
          ite_eq_right_iff.mpr (fun h ↦ absurd h h1a)]
    have hsum := congrArg Multiset.sum hsplit
    rw [β.parts_sum, hfilt1, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
      at hsum
    omega
  have hpart_iff : ∀ π : Equiv.Perm α, π.partition = β ↔ π.cycleType = m := by
    intro π
    constructor
    · rintro rfl
      exact Equiv.Perm.filter_parts_partition_eq_cycleType.symm
    · intro h
      ext a
      rcases lt_trichotomy a 1 with ha0 | rfl | ha2
      · obtain rfl : a = 0 := by omega
        rw [Multiset.count_eq_zero.mpr (fun hmem ↦ (π.partition.parts_pos hmem).ne' rfl),
          Multiset.count_eq_zero.mpr (fun hmem ↦ (β.parts_pos hmem).ne' rfl)]
      · rw [Equiv.Perm.count_one_parts_partition, ← Equiv.Perm.sum_cycleType, h, hcount_one]
      · have ha1 : a ≠ 1 := by omega
        rw [Equiv.Perm.count_parts_partition_of_ne_one _ ha1, h, Multiset.count_filter,
          ite_eq_left_iff.mpr (fun h2 ↦ absurd (by omega : 2 ≤ a) h2)]
  have hfilt_eq : (Finset.univ.filter fun π : Equiv.Perm α ↦ π.partition = β) =
      Finset.univ.filter fun π : Equiv.Perm α ↦ π.cycleType = m :=
    Finset.filter_congr fun π _ ↦ hpart_iff π
  have hcentralizer :
      (∏ j ∈ β.parts.toFinset, j ^ (β.parts.count j) * Nat.factorial (β.parts.count j)) =
      Nat.factorial (k - m.sum) * m.prod * ∏ n ∈ m.toFinset, Nat.factorial (m.count n) := by
    let f : ℕ → ℕ := fun j ↦ j ^ (β.parts.count j) * Nat.factorial (β.parts.count j)
    have hf1 : f 1 = Nat.factorial (k - m.sum) := by simp [f, hcount_one]
    have hinsert : (insert 1 β.parts.toFinset).prod f = β.parts.toFinset.prod f := by
      by_cases h1 : 1 ∈ β.parts.toFinset
      · rw [Finset.insert_eq_of_mem h1]
      · rw [Finset.prod_insert h1]
        have hc0 : β.parts.count 1 = 0 := Multiset.count_eq_zero.mpr (by simpa using h1)
        simp [f, hc0]
    have hsplit_prod : β.parts.toFinset.prod f =
        f 1 * ((insert 1 β.parts.toFinset).erase 1).prod f := by
      rw [← hinsert,
        ← Finset.mul_prod_erase (insert 1 β.parts.toFinset) f (Finset.mem_insert_self 1 _)]
    have herase_eq : (insert 1 β.parts.toFinset).erase 1 = m.toFinset := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_insert, Multiset.mem_toFinset, m, Multiset.mem_filter]
      constructor
      · rintro ⟨hj1, rfl | hj⟩
        · exact absurd rfl hj1
        · have hj_pos := β.parts_pos hj
          exact ⟨hj, by omega⟩
      · rintro ⟨hj, hj2⟩
        exact ⟨by omega, Or.inr hj⟩
    have hm_prod_eq : ((insert 1 β.parts.toFinset).erase 1).prod f =
        m.prod * ∏ n ∈ m.toFinset, Nat.factorial (m.count n) := by
      rw [herase_eq]
      have hcongr : m.toFinset.prod f =
          ∏ j ∈ m.toFinset, j ^ (m.count j) * Nat.factorial (m.count j) := by
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hj2 : 2 ≤ j := (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hj)).2
        simp [f, m, hj2]
      rw [hcongr, Finset.prod_mul_distrib, ← Finset.prod_multiset_count m]
    rw [show (∏ j ∈ β.parts.toFinset, j ^ (β.parts.count j) * Nat.factorial (β.parts.count j)) =
      β.parts.toFinset.prod f from rfl, hsplit_prod, hf1, hm_prod_eq, mul_assoc]
  rw [hfilt_eq, hcentralizer]
  have hperm := Equiv.Perm.card_of_cycleType_mul_eq α m
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hm_sum, hm_ge⟩ h)] at hperm
  simpa [k, mul_assoc] using hperm

/-- For every partition `β : k.Partition`, `β.centralizerProd` divides `Nat.factorial k`. -/
theorem centralizerProd_dvd_factorial {k : ℕ} (β : k.Partition) :
    β.centralizerProd ∣ Nat.factorial k := by
  let β' : (Fintype.card (Fin k)).Partition :=
    ⟨β.parts, β.parts_pos, β.parts_sum.trans (Fintype.card_fin k).symm⟩
  have h := card_filter_perm_parts_mul_centralizerProd β'
  have h1 : (Finset.univ.filter fun π : Equiv.Perm (Fin k) ↦ π.partition = β').card *
      β.centralizerProd = Nat.factorial k := by
    simpa [β', centralizerProd_def] using h
  exact ⟨(Finset.univ.filter fun π : Equiv.Perm (Fin k) ↦ π.partition = β').card,
    by rw [mul_comm]; exact h1.symm⟩

end Nat.Partition

namespace MvPolynomial

/-- Cycle-index expansion of $k!\, h_k$ over any commutative ring `R`:
$$k!\, h_k = \sum_{\beta \vdash k} \frac{k!}{z_\beta}\, p_\beta.$$ -/
theorem factorial_mul_hsymm_eq_sum_partition {σ R : Type*} [Fintype σ] [DecidableEq σ]
    [CommRing R] (k : ℕ) :
    MvPolynomial.C (Nat.factorial k : R) * hsymm σ R k =
      ∑ β : k.Partition,
        MvPolynomial.C ((Nat.factorial k / β.centralizerProd : ℕ) : R) * psumPart σ R β := by
  have hsum := TauCeti.sum_card_smul_psumPart_partition (α := Fin k) (σ := σ) R
    (fun _ : Unit ↦ k) (by simp)
  have hcard1 : ∀ π : Equiv.Perm (Fin k),
      (Finset.univ.filter fun c : Fin k → Unit ↦
        c ∘ π = c ∧ ∀ i : Unit, (Finset.univ.filter fun a ↦ c a = i).card = k).card = 1 := by
    intro π
    refine Finset.card_eq_one.mpr ⟨fun _ ↦ (), Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩⟩
    · simp
    · intro c _
      exact funext fun a ↦ Subsingleton.elim _ _
  have hsum1 : ∑ π : Equiv.Perm (Fin k), psumPart σ R π.partition =
      (Nat.factorial k : ℕ) • hsymm σ R k := by
    have hcongr : (∑ π : Equiv.Perm (Fin k),
        (Finset.univ.filter fun c : Fin k → Unit ↦
          c ∘ π = c ∧ ∀ i : Unit, (Finset.univ.filter fun a ↦ c a = i).card = k).card •
          psumPart σ R π.partition) =
        ∑ π : Equiv.Perm (Fin k), psumPart σ R π.partition := by
      refine Finset.sum_congr rfl fun π _ ↦ ?_
      rw [hcard1 π, one_nsmul]
    rw [← hcongr, hsum]
    simp
  rw [MvPolynomial.C_eq_natCast, ← nsmul_eq_mul, ← hsum1]
  let ePart : (Fintype.card (Fin k)).Partition ≃ k.Partition :=
    { toFun := fun p ↦ ⟨p.parts, p.parts_pos, p.parts_sum.trans (Fintype.card_fin k)⟩
      invFun := fun p ↦ ⟨p.parts, p.parts_pos, p.parts_sum.trans (Fintype.card_fin k).symm⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hfib : (∑ π : Equiv.Perm (Fin k), psumPart σ R π.partition) =
      ∑ β' : (Fintype.card (Fin k)).Partition,
        ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin k) ↦ π.partition = β'),
          psumPart σ R π.partition :=
    (Finset.sum_fiberwise Finset.univ Equiv.Perm.partition _).symm
  rw [hfib]
  refine Fintype.sum_equiv ePart _ _ fun β' ↦ ?_
  have hcongr : (∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin k) ↦ π.partition = β'),
      psumPart σ R π.partition) =
      ∑ _π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin k) ↦ π.partition = β'),
        psumPart σ R (ePart β') := by
    refine Finset.sum_congr rfl fun π hπ ↦ ?_
    rw [(Finset.mem_filter.mp hπ).2]
    rfl
  have hmul := Nat.Partition.card_filter_perm_parts_mul_centralizerProd β'
  have hmul' : (Finset.univ.filter fun π : Equiv.Perm (Fin k) ↦ π.partition = β').card *
      (ePart β').centralizerProd = Nat.factorial k := by
    simpa [ePart, Nat.Partition.centralizerProd_def] using hmul
  have hdiv : (Finset.univ.filter fun π : Equiv.Perm (Fin k) ↦ π.partition = β').card =
      Nat.factorial k / (ePart β').centralizerProd :=
    Nat.eq_div_of_mul_eq_left (ePart β').centralizerProd_pos.ne' hmul'
  rw [hcongr, Finset.sum_const, hdiv, nsmul_eq_mul, ← MvPolynomial.C_eq_natCast]

/-- Cycle-index expansion of $h_k$ over any field `K` of characteristic zero:
$$h_k = \sum_{\beta \vdash k} z_\beta^{-1}\, p_\beta.$$ -/
theorem hsymm_eq_sum_partition {σ K : Type*} [Fintype σ] [DecidableEq σ]
    [Field K] [CharZero K] (k : ℕ) :
    hsymm σ K k =
      ∑ β : k.Partition, MvPolynomial.C ((β.centralizerProd : K)⁻¹) * psumPart σ K β := by
  have hfac_ne : (Nat.factorial k : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have h := factorial_mul_hsymm_eq_sum_partition (σ := σ) (R := K) k
  have h1 : hsymm σ K k =
      MvPolynomial.C ((Nat.factorial k : K)⁻¹) *
        (MvPolynomial.C (Nat.factorial k : K) * hsymm σ K k) := by
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hfac_ne, map_one, one_mul]
  rw [h1, h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  have hz_ne : (β.centralizerProd : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr β.centralizerProd_pos.ne'
  rw [Nat.cast_div β.centralizerProd_dvd_factorial hz_ne, ← mul_assoc, ← map_mul]
  congr 2
  field_simp

end MvPolynomial

/-! ### Cycle-index trace formula and Schur eigenvalue expansion for `SymmetricPower.map` -/

namespace SymmetricPower

section TraceFormulas

private lemma sigma_path_ext {ι : Type*} {r : ℕ} {a c₁ c₂ : ι}
    {y₁ : { y : Fin (r + 1) → ι // y 0 = a ∧ y (Fin.last r) = c₁ }}
    {y₂ : { y : Fin (r + 1) → ι // y 0 = a ∧ y (Fin.last r) = c₂ }}
    (hc : c₁ = c₂) (hy : ∀ j : Fin (r + 1), y₁.val j = y₂.val j) :
    (⟨c₁, y₁⟩ : Σ c : ι, { y : Fin (r + 1) → ι // y 0 = a ∧ y (Fin.last r) = c }) = ⟨c₂, y₂⟩ := by
  subst hc
  congr 1
  exact Subtype.ext (funext hy)

private lemma sum_prod_cycle_matrix_eq_trace {K ι : Type*} [CommRing K]
    [Fintype ι] [DecidableEq ι] (M : Matrix ι ι K) :
    ∀ (r : ℕ) (a b : ι),
      (∑ x : { x : Fin (r + 1) → ι // x 0 = a ∧ x (Fin.last r) = b },
        ∏ j : Fin r, M (x.val j.castSucc) (x.val j.succ)) =
        (M ^ r) a b := by
  intro r
  induction r with
  | zero =>
    intro a b
    by_cases hab : a = b
    · subst hab
      have huniq : Unique { x : Fin 1 → ι // x 0 = a ∧ x (Fin.last 0) = a } :=
        { default := ⟨fun _ ↦ a, rfl, rfl⟩
          uniq := fun x ↦ Subtype.ext <| funext fun j ↦ by
            rw [Fin.fin_one_eq_zero j]
            exact x.property.1 }
      rw [Fintype.sum_unique]
      simp
    · have hempty : IsEmpty { x : Fin 1 → ι // x 0 = a ∧ x (Fin.last 0) = b } :=
        ⟨fun x ↦ hab (x.property.1.symm.trans x.property.2)⟩
      rw [pow_zero, Matrix.one_apply_ne hab]
      exact @Fintype.sum_empty { x : Fin 1 → ι // x 0 = a ∧ x (Fin.last 0) = b } K _ _ hempty _
  | succ r ih =>
    intro a b
    rw [pow_succ, Matrix.mul_apply]
    let e : { x : Fin (r + 2) → ι // x 0 = a ∧ x (Fin.last (r + 1)) = b } ≃
        Σ c : ι, { y : Fin (r + 1) → ι // y 0 = a ∧ y (Fin.last r) = c } :=
      { toFun := fun x ↦ ⟨x.val (Fin.last r).castSucc,
          ⟨fun j ↦ x.val j.castSucc, by simp [x.property.1], rfl⟩⟩
        invFun := fun ⟨c, y⟩ ↦ ⟨Fin.snoc y.val b,
          by simp [y.property.1], by simp⟩
        left_inv := fun x ↦ Subtype.ext <| funext fun j ↦ by
          cases j using Fin.lastCases with
          | last => simpa using x.property.2.symm
          | cast j => simp
        right_inv := fun ⟨c, y⟩ ↦
          sigma_path_ext (by simp [y.property.2]) fun j ↦ by simp }
    refine (Fintype.sum_equiv e _
      (fun p ↦ (∏ j : Fin r, M (p.2.val j.castSucc) (p.2.val j.succ)) * M p.1 b)
      fun x ↦ ?_).trans ?_
    · simp only [e, Equiv.coe_fn_mk, Fin.prod_univ_castSucc]
      congr 1
      change M (x.val (Fin.last r).castSucc) (x.val (Fin.last (r + 1))) = _
      rw [x.property.2]
    · rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [← ih a c, Finset.sum_mul]

private lemma sum_prod_cycle_eq_trace_pow {K ι : Type*} [CommRing K]
    [Fintype ι] [DecidableEq ι] (M : Matrix ι ι K) {m : ℕ} (hm : 0 < m) :
    (∑ x : Fin m → ι, ∏ j : Fin m, M (x j) (x ⟨(j.val + 1) % m, Nat.mod_lt _ hm⟩)) =
      (M ^ m).trace := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [Matrix.trace]
  simp_rw [Matrix.diag_apply, pow_succ, Matrix.mul_apply]
  let e : (Fin (r + 1) → ι) ≃
      Σ p : ι × ι, { x : Fin (r + 1) → ι // x 0 = p.1 ∧ x (Fin.last r) = p.2 } :=
    { toFun := fun x ↦ ⟨(x 0, x (Fin.last r)), ⟨x, rfl, rfl⟩⟩
      invFun := fun p ↦ p.2.val
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨a, b⟩, x⟩ ↦ by
        rcases x with ⟨x, hx0, hxl⟩
        dsimp only at hx0 hxl
        subst hx0 hxl
        rfl }
  refine (Fintype.sum_equiv e _
    (fun q ↦ (∏ j : Fin r, M (q.2.val j.castSucc) (q.2.val j.succ)) * M q.1.2 q.1.1)
    fun x ↦ ?_).trans ?_
  · simp only [e, Equiv.coe_fn_mk, Fin.prod_univ_castSucc]
    have hidx : ∀ j : Fin r,
        (⟨(j.castSucc.val + 1) % r.succ, Nat.mod_lt _ hm⟩ : Fin (r + 1)) = j.succ := by
      intro j
      have hj : j.castSucc.val < r := j.isLt
      exact Fin.ext (Nat.mod_eq_of_lt (by omega))
    have hidx_last :
        (⟨((Fin.last r).val + 1) % r.succ, Nat.mod_lt _ hm⟩ : Fin (r + 1)) = 0 :=
      Fin.ext (by simp)
    simp_rw [hidx, hidx_last]
  · rw [Fintype.sum_sigma, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    dsimp only
    rw [← Finset.sum_mul, sum_prod_cycle_matrix_eq_trace M r a b]

private lemma sum_prod_perm_eq_prod_trace_pow {K α ι : Type*} [CommRing K]
    [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι K) (σ : Equiv.Perm α) :
    (∑ w : α → ι, ∏ i : α, M (w i) (w (σ i))) =
      (σ.partition.parts.map fun m ↦ (M ^ m).trace).prod := by
  classical
  let Q := Quotient (Equiv.Perm.SameCycle.setoid σ)
  let q : α → Q := Quotient.mk (Equiv.Perm.SameCycle.setoid σ)
  have hq_σ : ∀ i : α, q (σ i) = q i := fun i ↦
    Quotient.sound (Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl σ i))
  have hparts : σ.partition.parts =
      (Finset.univ : Finset Q).val.map fun c ↦ Fintype.card { i : α // q i = c } := by
    have hfull : σ.partition.parts = σ.fullCycleType :=
      (Equiv.Perm.parts_partition (σ := σ)).trans (Equiv.Perm.fullCycleType_def σ).symm
    have h1 := Equiv.Perm.fullCycleType_eq_map_card_filter σ q
      (fun x y ↦ (Quotient.eq (r := Equiv.Perm.SameCycle.setoid σ)).symm)
    have h2 : (Finset.univ : Finset α).image q = Finset.univ :=
      Finset.image_univ_of_surjective Quotient.mk_surjective
    have h12 : ∀ {d₁ d₂ : DecidableEq Q},
        (@Finset.image α Q d₁ q Finset.univ).val.map
          (fun c ↦ (@Finset.filter α (fun i ↦ q i = c) (fun i ↦ d₁ (q i) c)
            Finset.univ).card) =
        (@Finset.image α Q d₂ q Finset.univ).val.map
          (fun c ↦ Fintype.card { i : α // q i = c }) := by
      intro d₁ d₂
      obtain rfl := Subsingleton.elim d₁ d₂
      exact Multiset.map_congr rfl fun c _ ↦ (Fintype.card_subtype _).symm
    exact hfull.trans (h1.trans (h12.trans (congrArg
      (fun s : Finset Q ↦ s.val.map fun c ↦ Fintype.card { i : α // q i = c }) h2)))
  rw [hparts, Multiset.map_map, Function.comp_def, ← Finset.prod_eq_multiset_prod]
  let eW : (α → ι) ≃ (∀ c : Q, { i : α // q i = c } → ι) :=
    { toFun := fun w c i ↦ w i.val
      invFun := fun u i ↦ u (q i) ⟨i, rfl⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun u ↦ funext fun c ↦ funext fun ⟨i, hi⟩ ↦ by subst hi; rfl }
  let stepMap (c : Q) (i : { i : α // q i = c }) : { i : α // q i = c } :=
    ⟨σ i.val, (hq_σ i.val).trans i.property⟩
  refine (Fintype.sum_equiv eW _
    (fun u ↦ ∏ c : Q, ∏ i : { i : α // q i = c }, M (u c i) (u c (stepMap c i)))
    fun w ↦ by
      rw [← (Equiv.sigmaFiberEquiv q).prod_comp (fun i ↦ M (w i) (w (σ i))), Fintype.prod_sigma]
      rfl).trans ?_
  rw [← Fintype.prod_sum fun c (v : { i : α // q i = c } → ι) ↦
      ∏ i : { i : α // q i = c }, M (v i) (v (stepMap c i))]
  refine Finset.prod_congr rfl fun c _ ↦ ?_
  induction c using Quotient.inductionOn with
  | _ i₀ =>
    set m := Fintype.card { i : α // q i = q i₀ }
    have hm_per : Function.minimalPeriod σ i₀ = m := by
      rw [← Equiv.Perm.ncard_setOf_sameCycle, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
      refine Fintype.card_congr (Equiv.subtypeEquivRight fun i ↦ ?_)
      change σ.SameCycle i₀ i ↔ q i = q i₀
      dsimp only [q]
      rw [Quotient.eq]
      exact Equiv.Perm.sameCycle_comm
    have hi₀_per : i₀ ∈ Function.periodicPts σ :=
      ⟨orderOf σ, orderOf_pos σ, by
        rw [Function.IsPeriodicPt, Function.IsFixedPt, Equiv.Perm.iterate_eq_pow,
          pow_orderOf_eq_one, Equiv.Perm.one_apply]⟩
    have hm_pos : 0 < m :=
      hm_per ▸ Function.minimalPeriod_pos_of_mem_periodicPts hi₀_per
    have hpow_mem : ∀ j : ℕ, q ((σ ^ j) i₀) = q i₀ := fun j ↦
      Quotient.sound ⟨-(j : ℤ), by
        rw [← zpow_natCast σ j, ← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel,
          zpow_zero, Equiv.Perm.one_apply]⟩
    let φFun : Fin m → { i : α // q i = q i₀ } :=
      fun j ↦ ⟨(σ ^ j.val) i₀, hpow_mem j.val⟩
    have hφ_inj : Function.Injective φFun := by
      intro j₁ j₂ hj
      have hval : (σ ^ j₁.val) i₀ = (σ ^ j₂.val) i₀ := Subtype.ext_iff.mp hj
      have hj1 : j₁.val ∈ Set.Iio (Function.minimalPeriod σ i₀) :=
        Set.mem_Iio.mpr (hm_per.symm ▸ j₁.isLt)
      have hj2 : j₂.val ∈ Set.Iio (Function.minimalPeriod σ i₀) :=
        Set.mem_Iio.mpr (hm_per.symm ▸ j₂.isLt)
      simpa only [Equiv.Perm.coe_pow] using
        Fin.ext (Function.iterate_injOn_Iio_minimalPeriod hj1 hj2 hval)
    have hφ_bij : Function.Bijective φFun :=
      (Fintype.bijective_iff_injective_and_card φFun).mpr ⟨hφ_inj, Fintype.card_fin m⟩
    let φ : Fin m ≃ { i : α // q i = q i₀ } := Equiv.ofBijective φFun hφ_bij
    let eV : ({ i : α // q i = q i₀ } → ι) ≃ (Fin m → ι) :=
      Equiv.arrowCongr φ.symm (Equiv.refl ι)
    rw [Fintype.sum_equiv eV _ _ fun v ↦ ?_]
    · exact sum_prod_cycle_eq_trace_pow M hm_pos
    · rw [← Equiv.prod_comp φ]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      dsimp only [eV]
      simp only [Equiv.arrowCongr_apply, Equiv.symm_symm, Equiv.coe_refl, id_eq,
        Function.comp_apply]
      refine congrArg (fun x ↦ M (v (φ j)) (v x)) (Subtype.ext ?_)
      change σ ((σ ^ j.val) i₀) = (σ ^ ((j.val + 1) % m)) i₀
      rw [← Equiv.Perm.mul_apply, ← pow_succ']
      by_cases hj1 : j.val + 1 < m
      · rw [Nat.mod_eq_of_lt hj1]
      · have heq_m : j.val + 1 = m := by omega
        rw [heq_m, Nat.mod_self, pow_zero, Equiv.Perm.one_apply, ← hm_per,
          ← Equiv.Perm.iterate_eq_pow]
        exact Function.iterate_minimalPeriod

universe u v in
/-- Universe-polymorphic cycle-index trace formula for symmetric tensor powers indexed by any finite
type `ι`: over any field `K` of characteristic zero and any finite-dimensional `K`-vector space `V`,
$$\mathrm{tr}(\mathrm{Sym}_\iota(f))
  = \sum_{\beta \vdash |\iota|} z_\beta^{-1} \prod_{m \in \beta} \mathrm{tr}(f^m).$$ -/
theorem trace_map_fintype_eq_sum_partition {K ι : Type u} {V : Type v}
    [Fintype ι] [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (f : V →ₗ[K] V) :
    LinearMap.trace K (Sym[K] ι V) (map (ι := ι) f) =
      ∑ β : (Fintype.card ι).Partition,
        ((β.centralizerProd : K)⁻¹) *
          (β.parts.map fun m ↦ LinearMap.trace K V (f ^ m)).prod := by
  classical
  set k := Fintype.card ι
  have hfac_ne : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  let b := Module.Free.chooseBasis K V
  let B := Basis.piTensorProduct (fun _ : ι ↦ b)
  have _ : Module.Free K (⨂[K] (_ : ι), V) := Module.Free.of_basis B
  have _ : Module.Finite K (⨂[K] (_ : ι), V) := Module.Finite.of_basis B
  let J : Sym[K] ι V →ₗ[K] (⨂[K] (_ : ι), V) := toTensorPower K ι V
  let P : (⨂[K] (_ : ι), V) →ₗ[K] Sym[K] ι V := (k.factorial : K)⁻¹ • mk K ι V
  let T : (⨂[K] (_ : ι), V) →ₗ[K] (⨂[K] (_ : ι), V) := PiTensorProduct.map fun _ : ι ↦ f
  have hPJ : P ∘ₗ J = LinearMap.id := by
    ext x
    dsimp only [P, J]
    rw [LinearMap.comp_apply, LinearMap.smul_apply, mk_toTensorPower,
      ← Nat.cast_smul_eq_nsmul K, smul_smul, inv_mul_cancel₀ hfac_ne, one_smul, LinearMap.id_apply]
  have hJ_map : J ∘ₗ map (ι := ι) f = T ∘ₗ J := by
    refine SymmetricPower.ext fun m ↦ ?_
    dsimp only [J, T]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, map_tprod, toTensorPower_tprod,
      toTensorPower_tprod, map_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    exact (PiTensorProduct.map_tprod (fun _ : ι ↦ f) (fun i ↦ m (σ i))).symm
  have hJP : J ∘ₗ P =
      (k.factorial : K)⁻¹ •
        ∑ σ : Equiv.Perm ι, (PiTensorProduct.reindex K (fun _ : ι ↦ V) σ).toLinearMap := by
    refine PiTensorProduct.ext <| MultilinearMap.ext fun y ↦ ?_
    dsimp only [J, P]
    rw [LinearMap.compMultilinearMap_apply, LinearMap.compMultilinearMap_apply,
      LinearMap.comp_apply, LinearMap.smul_apply, map_smul]
    change (k.factorial : K)⁻¹ • toTensorPower K ι V (⨂ₛ[K] i, y i) = _
    rw [toTensorPower_tprod]
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearEquiv.coe_toLinearMap,
      PiTensorProduct.reindex_tprod]
    congr 1
    exact (Equiv.sum_comp (Equiv.inv (Equiv.Perm ι)) fun σ ↦ ⨂ₜ[K] i, y (σ i)).symm
  have htr_retract : LinearMap.trace K (Sym[K] ι V) (map (ι := ι) f) =
      LinearMap.trace K (⨂[K] (_ : ι), V) (T ∘ₗ (J ∘ₗ P)) := by
    calc LinearMap.trace K (Sym[K] ι V) (map (ι := ι) f)
        = LinearMap.trace K (Sym[K] ι V) (map (ι := ι) f ∘ₗ (P ∘ₗ J)) := by
            rw [hPJ, LinearMap.comp_id]
      _ = LinearMap.trace K (Sym[K] ι V) ((map (ι := ι) f ∘ₗ P) ∘ₗ J) := by
            rw [← LinearMap.comp_assoc]
      _ = LinearMap.trace K (⨂[K] (_ : ι), V) (J ∘ₗ (map (ι := ι) f ∘ₗ P)) :=
            LinearMap.trace_comp_comm' J (map (ι := ι) f ∘ₗ P)
      _ = LinearMap.trace K (⨂[K] (_ : ι), V) ((J ∘ₗ map (ι := ι) f) ∘ₗ P) := by
            rw [← LinearMap.comp_assoc]
      _ = LinearMap.trace K (⨂[K] (_ : ι), V) ((T ∘ₗ J) ∘ₗ P) := by rw [hJ_map]
      _ = LinearMap.trace K (⨂[K] (_ : ι), V) (T ∘ₗ (J ∘ₗ P)) := by rw [LinearMap.comp_assoc]
  have hcomp_sum :
      T ∘ₗ (∑ σ : Equiv.Perm ι, (PiTensorProduct.reindex K (fun _ : ι ↦ V) σ).toLinearMap) =
      ∑ σ : Equiv.Perm ι, T ∘ₗ (PiTensorProduct.reindex K (fun _ : ι ↦ V) σ).toLinearMap := by
    ext y
    simp [LinearMap.sum_apply, map_sum]
  rw [htr_retract, hJP, LinearMap.comp_smul, map_smul, hcomp_sum, map_sum, smul_eq_mul]
  let M : Matrix (Module.Free.ChooseBasisIndex K V) (Module.Free.ChooseBasisIndex K V) K :=
    LinearMap.toMatrix b b f
  have htr_perm : ∀ σ : Equiv.Perm ι,
      LinearMap.trace K (⨂[K] (_ : ι), V)
          (T ∘ₗ (PiTensorProduct.reindex K (fun _ : ι ↦ V) σ).toLinearMap) =
        (σ.partition.parts.map fun m ↦ LinearMap.trace K V (f ^ m)).prod := by
    intro σ
    rw [LinearMap.trace_eq_matrix_trace K B]
    have hdiag : ∀ w : ι → Module.Free.ChooseBasisIndex K V,
        (LinearMap.toMatrix B B
          (T ∘ₗ (PiTensorProduct.reindex K (fun _ : ι ↦ V) σ).toLinearMap)) w w =
          ∏ i : ι, Mᵀ (w i) (w (σ i)) := by
      intro w
      rw [LinearMap.toMatrix_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        Basis.piTensorProduct_apply, PiTensorProduct.reindex_tprod]
      have hT_tprod : T (⨂ₜ[K] i, b (w (σ.symm i))) = ⨂ₜ[K] i, f (b (w (σ.symm i))) :=
        PiTensorProduct.map_tprod (fun _ : ι ↦ f) (fun i ↦ b (w (σ.symm i)))
      rw [hT_tprod, Basis.piTensorProduct_repr_tprod_apply]
      refine (Finset.prod_congr rfl fun i _ ↦ ?_).trans
        (Equiv.prod_comp σ.symm (fun i ↦ Mᵀ (w i) (w (σ i))))
      simp [M, LinearMap.toMatrix_apply]
    simp_rw [Matrix.trace, Matrix.diag_apply, hdiag, sum_prod_perm_eq_prod_trace_pow Mᵀ σ,
      ← Matrix.transpose_pow, Matrix.trace_transpose]
    congr 2
    ext m
    rw [LinearMap.toMatrix_pow b f m, ← LinearMap.trace_eq_matrix_trace K b]
  simp_rw [htr_perm]
  have hfib : (∑ σ : Equiv.Perm ι,
      (σ.partition.parts.map fun m ↦ LinearMap.trace K V (f ^ m)).prod) =
      ∑ β : (Fintype.card ι).Partition,
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm ι ↦ σ.partition = β),
          (σ.partition.parts.map fun m ↦ LinearMap.trace K V (f ^ m)).prod :=
    (Finset.sum_fiberwise Finset.univ Equiv.Perm.partition _).symm
  rw [hfib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  have hcongr : (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm ι ↦ σ.partition = β),
      (σ.partition.parts.map fun m ↦ LinearMap.trace K V (f ^ m)).prod) =
      ∑ _σ ∈ Finset.univ.filter (fun σ : Equiv.Perm ι ↦ σ.partition = β),
        (β.parts.map fun m ↦ LinearMap.trace K V (f ^ m)).prod :=
    Finset.sum_congr rfl fun σ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2]
  have hdiv : (Finset.univ.filter fun σ : Equiv.Perm ι ↦ σ.partition = β).card =
      k.factorial / β.centralizerProd :=
    Nat.eq_div_of_mul_eq_left β.centralizerProd_pos.ne'
      (Nat.Partition.card_filter_perm_parts_mul_centralizerProd β)
  rw [hcongr, Finset.sum_const, hdiv, nsmul_eq_mul]
  have hz_ne : (β.centralizerProd : K) ≠ 0 := Nat.cast_ne_zero.mpr β.centralizerProd_pos.ne'
  rw [Nat.cast_div β.centralizerProd_dvd_factorial hz_ne, div_eq_mul_inv,
    ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hfac_ne, one_mul]

section FinDegree

variable {K : Type} {V : Type*} [Field K] [CharZero K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Cycle-index trace formula for `Sym[K]^k V` (`Fin k`-indexed symmetric tensor powers):
$$\mathrm{tr}(\vee^k f)
  = \sum_{\beta \vdash k} z_\beta^{-1} \prod_{m \in \beta} \mathrm{tr}(f^m).$$ -/
theorem trace_map_eq_sum_partition (f : V →ₗ[K] V) (k : ℕ) :
    LinearMap.trace K (Sym[K]^k V) (map (ι := Fin k) f) =
      ∑ β : k.Partition,
        ((β.centralizerProd : K)⁻¹) *
          (β.parts.map fun m ↦ LinearMap.trace K V (f ^ m)).prod := by
  rw [trace_map_fintype_eq_sum_partition (ι := Fin k) f]
  let ePart : (Fintype.card (Fin k)).Partition ≃ k.Partition :=
    { toFun := fun p ↦ ⟨p.parts, p.parts_pos, p.parts_sum.trans (Fintype.card_fin k)⟩
      invFun := fun p ↦ ⟨p.parts, p.parts_pos, p.parts_sum.trans (Fintype.card_fin k).symm⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact Fintype.sum_equiv ePart _ _ fun p ↦ by
    simp [ePart, Nat.Partition.centralizerProd_def]

end FinDegree

/-- Schur upper-triangular eigenvalue formula for symmetric tensor power traces: if `U` is a
unitary matrix putting `T = star U * A * U` into upper-triangular form, then
$$\mathrm{tr}(\vee^k A) = h_k(T_{0,0}, \dots, T_{n-1,n-1}).$$ -/
theorem trace_map_toEuclideanLin_eq_eval_hsymm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ)
    {U : Matrix (Fin n) (Fin n) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hT : (star U * A * U).IsUpperTriangular) :
    LinearMap.trace ℂ (Sym[ℂ]^k (EuclideanSpace ℂ (Fin n)))
        (map (ι := Fin k) A.toEuclideanLin) =
      MvPolynomial.eval (Matrix.diag (star U * A * U)) (MvPolynomial.hsymm (Fin n) ℂ k) := by
  have hpow : ∀ m : ℕ, A.toEuclideanLin ^ m = (A ^ m).toEuclideanLin := by
    intro m
    induction m with
    | zero =>
      ext x i
      simp [Matrix.toEuclideanLin]
    | succ m ih =>
      rw [pow_succ, pow_succ, Module.End.mul_eq_comp, ih]
      ext x i
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  rw [trace_map_eq_sum_partition, MvPolynomial.hsymm_eq_sum_partition, MvPolynomial.eval_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [MvPolynomial.eval_mul, MvPolynomial.eval_C]
  congr 1
  rw [MvPolynomial.psumPart, map_multiset_prod, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun m _ ↦ ?_
  simp only [Function.comp_apply, MvPolynomial.psum, map_sum, map_pow, MvPolynomial.eval_X]
  have htr_pow : LinearMap.trace ℂ (EuclideanSpace ℂ (Fin n)) (A.toEuclideanLin ^ m) =
      (A ^ m).trace := by
    rw [hpow m, Matrix.toEuclideanLin_eq_toLin_orthonormal]
    exact Matrix.trace_toLin_eq (A ^ m) (EuclideanSpace.basisFun (Fin n) ℂ).toBasis
  rw [htr_pow, Matrix.trace_pow_eq_sum_diag_pow_of_mem_unitaryGroup_isUpperTriangular hU hT m]
  simp [Matrix.diag]

/-- Every complex square matrix `A` admits an upper-triangular matrix `T` (unitarily similar to `A`)
such that $\mathrm{tr}(\vee^k A) = h_k(\mathrm{diag}(T))$. -/
theorem exists_trace_map_toEuclideanLin_eq_eval_hsymm {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    ∃ T : Matrix (Fin n) (Fin n) ℂ, T.IsUpperTriangular ∧
      LinearMap.trace ℂ (Sym[ℂ]^k (EuclideanSpace ℂ (Fin n)))
          (map (ι := Fin k) A.toEuclideanLin) =
        MvPolynomial.eval (Matrix.diag T) (MvPolynomial.hsymm (Fin n) ℂ k) := by
  obtain ⟨U, hU, hT⟩ := Matrix.exists_mem_unitaryGroup_isUpperTriangular A
  exact ⟨star U * A * U, hT, trace_map_toEuclideanLin_eq_eval_hsymm A k hU hT⟩

/-- Concrete `Fin 2` verification of the symmetric-square trace formula on the non-normal
upper-triangular matrix $A = \begin{pmatrix} 2 & 1 \\ 0 & 3 \end{pmatrix}$: $A_{0,1} = 1 \neq 0$
and $\mathrm{tr}(\vee^2 A) = 2^2 + 2 \cdot 3 + 3^2 = 19$. -/
theorem trace_map_fin_two_upperTriangular_witness :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 2
      | 0, 1 => 1
      | 1, 0 => 0
      | 1, 1 => 3
    A 0 1 ≠ 0 ∧
      LinearMap.trace ℂ (Sym[ℂ]^2 (EuclideanSpace ℂ (Fin 2)))
          (map (ι := Fin 2) A.toEuclideanLin) = 19 := by
  intro A
  refine ⟨by norm_num [A], ?_⟩
  have hT : (star (1 : Matrix (Fin 2) (Fin 2) ℂ) * A * 1).IsUpperTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [A]
  rw [trace_map_toEuclideanLin_eq_eval_hsymm A 2 (Submonoid.one_mem _) hT,
    TauCeti.eval_hsymm_fin_two]
  norm_num [Finset.sum_range_succ, A, Matrix.diag]

end TraceFormulas

end SymmetricPower

end
