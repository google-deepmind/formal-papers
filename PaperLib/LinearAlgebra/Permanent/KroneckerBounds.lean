/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.LinearAlgebra.Matrix.Permutation

import Mathlib.Combinatorics.Hall.Finite

/-!
# Kronecker Product Permanent Inequalities

This module establishes Brualdi's two-sided permanent bounds for Kronecker products of matrices
with nonnegative entries over a linearly strict-ordered commutative semiring `R`:
$$
  \mathrm{per}(A)^{n_2}\, \mathrm{per}(B)^{n_1}
  \le \mathrm{per}(A \otimes B)
  \le (n_1 n_2)!\, \mathrm{per}(A)^{n_2}\, \mathrm{per}(B)^{n_1},
$$
following R. A. Brualdi, *Permanent of the direct product of matrices*, Pacific J. Math. **16**
(1966), 471–482.

## Main declarations

* `Matrix.exists_permMatrix_sum_eq_of_sum_eq`: Hall–König decomposition of an `n × n` matrix over
  `ℕ` with constant row and column sums `m` into a sum of `m` permutation matrices.
* `Matrix.kroneckerWreathPerm`, `Matrix.kroneckerWreathPerm_def`,
  `Matrix.kroneckerWreathPerm_apply`, `Matrix.kroneckerWreathPerm_symm_apply`,
  `Matrix.kroneckerWreathPerm_injective`, `Matrix.prod_kronecker_kroneckerWreathPerm`: wreath
  permutation embedding on `Fin n₁ × Fin n₂` and its product-splitting identity.
* `Matrix.pow_permanent_mul_pow_permanent_le_permanent_kronecker`: Brualdi's lower bound
  `A.permanent ^ n₂ * B.permanent ^ n₁ ≤ (A ⊗ₖ B).permanent`.
* `Matrix.permanent_kronecker_le_factorial_mul`: factorial upper bound
  `(A ⊗ₖ B).permanent ≤ ((n₁ * n₂).factorial : R) * (A.permanent ^ n₂ * B.permanent ^ n₁)`.
* `Matrix.exists_const_ge_one_permanent_kronecker_between`: bundled two-sided comparison with a
  constant `K ≥ 1`.
* `Matrix.permanent_reindex`, `Matrix.permanent_kronecker_comm`,
  `Matrix.permanent_kronecker_fin_one_left`, `Matrix.permanent_kronecker_fin_one_right`,
  `Matrix.permanent_allOnes`, `Matrix.permanent_kronecker_allOnes`,
  `Matrix.permanent_kronecker_all_ones_fin_two`: reindexing invariance, equality cases for
  `n₁ = 1` or `n₂ = 1`, all-ones formulas, and strict `2 × 2` inequality witness.

## References

* Anna A. Taranenko, *Products of multidimensional matrices, stochastic matrices, and
  permanents*, arXiv:2303.17278 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

open scoped Kronecker

/-! ### 1. Hall decomposition of integer doubly stochastic matrices -/

section HallDecomposition

private lemma permMatrix_nat_apply {n : ℕ} (π : Equiv.Perm (Fin n)) (i j : Fin n) :
    π.permMatrix ℕ i j = if π i = j then 1 else 0 := by
  by_cases h : π i = j
  · subst h
    simp
  · simp [h]

private lemma sum_permMatrix_nat_row {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    ∑ j : Fin n, π.permMatrix ℕ i j = 1 := by
  simp

private lemma sum_permMatrix_nat_col {n : ℕ} (π : Equiv.Perm (Fin n)) (j : Fin n) :
    ∑ i : Fin n, π.permMatrix ℕ i j = 1 := by
  calc
    ∑ i : Fin n, π.permMatrix ℕ i j
      = ∑ i : Fin n, (π.permMatrix ℕ)ᵀ j i := rfl
    _ = ∑ i : Fin n, Pi.single (π.symm j) (1 : ℕ) i := by
        rw [PEquiv.transpose_toMatrix_toPEquiv_apply]
    _ = 1 := by simp

private lemma exists_perm_le_of_sum_eq_succ {n k : ℕ} (K : Matrix (Fin n) (Fin n) ℕ)
    (hrow : ∀ i, ∑ j, K i j = k + 1) (hcol : ∀ j, ∑ i, K i j = k + 1) :
    ∃ π : Equiv.Perm (Fin n), ∀ i : Fin n, 1 ≤ K i (π i) := by
  let t : Fin n → Finset (Fin n) := fun i ↦ Finset.univ.filter fun j ↦ 0 < K i j
  have hhall : ∀ S : Finset (Fin n), S.card ≤ (S.biUnion t).card := by
    intro S
    let T : Finset (Fin n) := S.biUnion t
    have hzero : ∀ i ∈ S, ∀ j ∉ T, K i j = 0 := by
      intro i hi j hj
      have hj_not : j ∉ t i := fun hmem ↦ hj (Finset.mem_biUnion.mpr ⟨i, hi, hmem⟩)
      simp only [t, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hj_not
      exact hj_not
    have hrowS : ∑ i ∈ S, ∑ j ∈ T, K i j = S.card * (k + 1) := by
      calc
        ∑ i ∈ S, ∑ j ∈ T, K i j
          = ∑ i ∈ S, ∑ j : Fin n, K i j := Finset.sum_congr rfl fun i hi ↦
              Finset.sum_subset (Finset.subset_univ T) fun j _ hj ↦ hzero i hi j hj
        _ = ∑ _i ∈ S, (k + 1) := Finset.sum_congr rfl fun i _ ↦ hrow i
        _ = S.card * (k + 1) := by simp
    have hcolT : ∑ i ∈ S, ∑ j ∈ T, K i j ≤ T.card * (k + 1) := by
      calc
        ∑ i ∈ S, ∑ j ∈ T, K i j
          ≤ ∑ i : Fin n, ∑ j ∈ T, K i j := Finset.sum_le_sum_of_subset (Finset.subset_univ S)
        _ = ∑ j ∈ T, ∑ i : Fin n, K i j := Finset.sum_comm
        _ = ∑ _j ∈ T, (k + 1) := Finset.sum_congr rfl fun j _ ↦ hcol j
        _ = T.card * (k + 1) := by simp
    exact Nat.le_of_mul_le_mul_right (hrowS.symm.trans_le hcolT) (Nat.succ_pos k)
  obtain ⟨f, hfinj, hft⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hhall
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, rfl⟩),
    fun i ↦ Nat.succ_le_of_lt (by simpa [t] using hft i)⟩

/-- **Hall–König decomposition for nonnegative integer matrices**: every `n × n` matrix `K` over
`ℕ` whose row sums and column sums are all equal to `m` is a sum of `m` permutation matrices. -/
theorem exists_permMatrix_sum_eq_of_sum_eq {n : ℕ} (K : Matrix (Fin n) (Fin n) ℕ) (m : ℕ)
    (hrow : ∀ i, ∑ j, K i j = m) (hcol : ∀ j, ∑ i, K i j = m) :
    ∃ σ : Fin m → Equiv.Perm (Fin n), K = ∑ t : Fin m, (σ t).permMatrix ℕ := by
  induction m generalizing K with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    ext i j
    have hij : K i j = 0 := (Finset.sum_eq_zero_iff.mp (hrow i)) j (Finset.mem_univ j)
    simp [hij]
  | succ k ih =>
    obtain ⟨π, hπ⟩ := exists_perm_le_of_sum_eq_succ K hrow hcol
    let K' : Matrix (Fin n) (Fin n) ℕ := Matrix.of fun i j ↦ K i j - π.permMatrix ℕ i j
    have hle : ∀ i j : Fin n, π.permMatrix ℕ i j ≤ K i j := fun i j ↦ by
      rw [permMatrix_nat_apply]
      split_ifs with hij
      · exact hij ▸ hπ i
      · exact Nat.zero_le _
    have hadd : ∀ i j : Fin n, K' i j + π.permMatrix ℕ i j = K i j := fun i j ↦
      Nat.sub_add_cancel (hle i j)
    have hrow' : ∀ i : Fin n, ∑ j : Fin n, K' i j = k := fun i ↦ Nat.add_right_cancel <| by
      calc
        (∑ j : Fin n, K' i j) + 1
          = (∑ j : Fin n, K' i j) + (∑ j : Fin n, π.permMatrix ℕ i j) := by
            rw [sum_permMatrix_nat_row]
        _ = ∑ j : Fin n, (K' i j + π.permMatrix ℕ i j) := (Finset.sum_add_distrib).symm
        _ = ∑ j : Fin n, K i j := Finset.sum_congr rfl fun j _ ↦ hadd i j
        _ = k + 1 := hrow i
    have hcol' : ∀ j : Fin n, ∑ i : Fin n, K' i j = k := fun j ↦ Nat.add_right_cancel <| by
      calc
        (∑ i : Fin n, K' i j) + 1
          = (∑ i : Fin n, K' i j) + (∑ i : Fin n, π.permMatrix ℕ i j) := by
            rw [sum_permMatrix_nat_col]
        _ = ∑ i : Fin n, (K' i j + π.permMatrix ℕ i j) := (Finset.sum_add_distrib).symm
        _ = ∑ i : Fin n, K i j := Finset.sum_congr rfl fun i _ ↦ hadd i j
        _ = k + 1 := hcol j
    obtain ⟨σ', hσ'⟩ := ih K' hrow' hcol'
    let σ : Fin (k + 1) → Equiv.Perm (Fin n) := Fin.snoc (α := fun _ ↦ Equiv.Perm (Fin n)) σ' π
    refine ⟨σ, ?_⟩
    rw [Fin.sum_univ_castSucc]
    have hcast : ∑ t : Fin k, (σ t.castSucc).permMatrix ℕ = ∑ t : Fin k, (σ' t).permMatrix ℕ :=
      Finset.sum_congr rfl fun t _ ↦ by simp [σ]
    have hlast : (σ (Fin.last k)).permMatrix ℕ = π.permMatrix ℕ := by simp [σ]
    rw [hcast, hlast, ← hσ']
    ext i j
    rw [Matrix.add_apply]
    exact (hadd i j).symm

end HallDecomposition

/-! ### 2. Wreath embedding and Brualdi's lower bound -/

section LowerBound

/-- The wreath permutation on `Fin n₁ × Fin n₂` induced by a family `σ : Fin n₂ → Perm (Fin n₁)`
acting on the first coordinate according to the second coordinate's image under
`τ : Fin n₁ → Perm (Fin n₂)`. -/
def kroneckerWreathPerm {n₁ n₂ : ℕ} (σ : Fin n₂ → Equiv.Perm (Fin n₁))
    (τ : Fin n₁ → Equiv.Perm (Fin n₂)) : Equiv.Perm (Fin n₁ × Fin n₂) where
  toFun p := (σ (τ p.1 p.2) p.1, τ p.1 p.2)
  invFun q := ((σ q.2).symm q.1, (τ ((σ q.2).symm q.1)).symm q.2)
  left_inv p := by
    obtain ⟨i, r⟩ := p
    dsimp
    have hi : (σ (τ i r)).symm (σ (τ i r) i) = i := (σ (τ i r)).symm_apply_apply i
    simp [hi]
  right_inv q := by
    obtain ⟨j, s⟩ := q
    dsimp
    have hs : τ ((σ s).symm j) ((τ ((σ s).symm j)).symm s) = s :=
      (τ ((σ s).symm j)).apply_symm_apply s
    simp [hs]

/-- Definitional expansion of `Matrix.kroneckerWreathPerm`. -/
theorem kroneckerWreathPerm_def {n₁ n₂ : ℕ} (σ : Fin n₂ → Equiv.Perm (Fin n₁))
    (τ : Fin n₁ → Equiv.Perm (Fin n₂)) :
    kroneckerWreathPerm σ τ =
      { toFun := fun p ↦ (σ (τ p.1 p.2) p.1, τ p.1 p.2)
        invFun := fun q ↦ ((σ q.2).symm q.1, (τ ((σ q.2).symm q.1)).symm q.2)
        left_inv := (kroneckerWreathPerm σ τ).left_inv
        right_inv := (kroneckerWreathPerm σ τ).right_inv } :=
  rfl

/-- Evaluation of `Matrix.kroneckerWreathPerm σ τ` at `(i, r)`. -/
@[simp, grind =]
theorem kroneckerWreathPerm_apply {n₁ n₂ : ℕ} (σ : Fin n₂ → Equiv.Perm (Fin n₁))
    (τ : Fin n₁ → Equiv.Perm (Fin n₂)) (p : Fin n₁ × Fin n₂) :
    kroneckerWreathPerm σ τ p = (σ (τ p.1 p.2) p.1, τ p.1 p.2) :=
  rfl

/-- Evaluation of `(Matrix.kroneckerWreathPerm σ τ).symm` at `(j, s)`. -/
@[simp, grind =]
theorem kroneckerWreathPerm_symm_apply {n₁ n₂ : ℕ} (σ : Fin n₂ → Equiv.Perm (Fin n₁))
    (τ : Fin n₁ → Equiv.Perm (Fin n₂)) (q : Fin n₁ × Fin n₂) :
    (kroneckerWreathPerm σ τ).symm q = ((σ q.2).symm q.1, (τ ((σ q.2).symm q.1)).symm q.2) :=
  rfl

/-- The wreath map `(σ, τ) ↦ Matrix.kroneckerWreathPerm σ τ` is injective. -/
theorem kroneckerWreathPerm_injective {n₁ n₂ : ℕ} :
    Function.Injective
      (fun p : (Fin n₂ → Equiv.Perm (Fin n₁)) × (Fin n₁ → Equiv.Perm (Fin n₂)) ↦
        kroneckerWreathPerm p.1 p.2) := by
  rintro ⟨σ₁, τ₁⟩ ⟨σ₂, τ₂⟩ h
  have hτ : τ₁ = τ₂ := funext fun i ↦ Equiv.ext fun r ↦ by
    simpa using congrArg (fun π ↦ (π (i, r)).2) h
  subst hτ
  have hσ : σ₁ = σ₂ := funext fun s ↦ Equiv.ext fun i ↦ by
    have hir := congrArg (fun π ↦ (π (i, (τ₁ i).symm s)).1) h
    simpa only [kroneckerWreathPerm_apply, Equiv.apply_symm_apply] using hir
  subst hσ
  rfl

/-- Splitting identity for the Kronecker product diagonal evaluated along
`Matrix.kroneckerWreathPerm σ τ`. -/
theorem prod_kronecker_kroneckerWreathPerm {R : Type*} [CommSemiring R] {n₁ n₂ : ℕ}
    (A : Matrix (Fin n₁) (Fin n₁) R) (B : Matrix (Fin n₂) (Fin n₂) R)
    (σ : Fin n₂ → Equiv.Perm (Fin n₁)) (τ : Fin n₁ → Equiv.Perm (Fin n₂)) :
    ∏ p : Fin n₁ × Fin n₂, (A ⊗ₖ B) (kroneckerWreathPerm σ τ p) p =
      (∏ s : Fin n₂, ∏ i : Fin n₁, A (σ s i) i) * (∏ i : Fin n₁, ∏ r : Fin n₂, B (τ i r) r) := by
  rw [Fintype.prod_prod_type]
  simp_rw [kroneckerWreathPerm_apply, kronecker_apply, Finset.prod_mul_distrib]
  congr 1
  calc
    ∏ i : Fin n₁, ∏ r : Fin n₂, A (σ (τ i r) i) i
      = ∏ i : Fin n₁, ∏ s : Fin n₂, A (σ s i) i := Finset.prod_congr rfl fun i _ ↦
          Fintype.prod_equiv (τ i) (fun r ↦ A (σ (τ i r) i) i) (fun s ↦ A (σ s i) i) fun _ ↦ rfl
    _ = ∏ s : Fin n₂, ∏ i : Fin n₁, A (σ s i) i := Finset.prod_comm

/-- **Brualdi's lower bound for Kronecker permanents**: for matrices `A` (`n₁ × n₁`) and `B`
(`n₂ × n₂`) with nonnegative entries over a linearly strict-ordered commutative semiring `R`,
`A.permanent ^ n₂ * B.permanent ^ n₁ ≤ (A ⊗ₖ B).permanent`. -/
theorem pow_permanent_mul_pow_permanent_le_permanent_kronecker
    {R : Type*} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R]
    {n₁ n₂ : ℕ} {A : Matrix (Fin n₁) (Fin n₁) R} {B : Matrix (Fin n₂) (Fin n₂) R}
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j) :
    A.permanent ^ n₂ * B.permanent ^ n₁ ≤ (A ⊗ₖ B).permanent := by
  let W : (Fin n₂ → Equiv.Perm (Fin n₁)) × (Fin n₁ → Equiv.Perm (Fin n₂)) →
      Equiv.Perm (Fin n₁ × Fin n₂) := fun p ↦ kroneckerWreathPerm p.1 p.2
  have hpowA :
      A.permanent ^ n₂ =
        ∑ σ : Fin n₂ → Equiv.Perm (Fin n₁), ∏ s : Fin n₂, ∏ i : Fin n₁, A (σ s i) i :=
    Fintype.sum_pow (fun σ₀ : Equiv.Perm (Fin n₁) ↦ ∏ i : Fin n₁, A (σ₀ i) i) n₂
  have hpowB :
      B.permanent ^ n₁ =
        ∑ τ : Fin n₁ → Equiv.Perm (Fin n₂), ∏ i : Fin n₁, ∏ r : Fin n₂, B (τ i r) r :=
    Fintype.sum_pow (fun τ₀ : Equiv.Perm (Fin n₂) ↦ ∏ r : Fin n₂, B (τ₀ r) r) n₁
  have hlhs :
      A.permanent ^ n₂ * B.permanent ^ n₁ =
        ∑ π ∈ Finset.univ.image W, ∏ p : Fin n₁ × Fin n₂, (A ⊗ₖ B) (π p) p := by
    rw [hpowA, hpowB, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
    rw [Finset.sum_image
      (f := fun π : Equiv.Perm (Fin n₁ × Fin n₂) ↦ ∏ p : Fin n₁ × Fin n₂, (A ⊗ₖ B) (π p) p)
      (fun p _ q _ hpq ↦ kroneckerWreathPerm_injective hpq)]
    exact Finset.sum_congr rfl fun p _ ↦ (prod_kronecker_kroneckerWreathPerm A B p.1 p.2).symm
  rw [hlhs, Matrix.permanent]
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun π _ _ ↦ ?_
  exact Finset.prod_nonneg fun q _ ↦ mul_nonneg (hA _ _) (hB _ _)

end LowerBound

/-! ### 3. Marginal count matrices and the factorial upper bound -/

section UpperBound

private def leftMarginalMatrix {n₁ n₂ : ℕ} (π : Equiv.Perm (Fin n₁ × Fin n₂)) :
    Matrix (Fin n₁) (Fin n₁) ℕ :=
  Matrix.of fun j i ↦ (Finset.univ.filter fun r : Fin n₂ ↦ (π (i, r)).1 = j).card

private lemma sum_leftMarginalMatrix_row {n₁ n₂ : ℕ} (π : Equiv.Perm (Fin n₁ × Fin n₂))
    (j : Fin n₁) : ∑ i : Fin n₁, leftMarginalMatrix π j i = n₂ := by
  calc
    ∑ i : Fin n₁, leftMarginalMatrix π j i
      = ∑ i : Fin n₁, ∑ r : Fin n₂, (if (π (i, r)).1 = j then 1 else 0) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [leftMarginalMatrix, Matrix.of_apply, Finset.card_filter]
    _ = ∑ p : Fin n₁ × Fin n₂, (if (π p).1 = j then 1 else 0) :=
        (Fintype.sum_prod_type fun p : Fin n₁ × Fin n₂ ↦ if (π p).1 = j then 1 else 0).symm
    _ = ∑ q : Fin n₁ × Fin n₂, (if q.1 = j then 1 else 0) :=
        Fintype.sum_equiv π (fun p ↦ if (π p).1 = j then 1 else 0)
          (fun q ↦ if q.1 = j then 1 else 0) fun _ ↦ rfl
    _ = ∑ j' : Fin n₁, ∑ _s : Fin n₂, (if j' = j then 1 else 0) :=
        Fintype.sum_prod_type fun q : Fin n₁ × Fin n₂ ↦ if q.1 = j then 1 else 0
    _ = ∑ j' : Fin n₁, (if j' = j then n₂ else 0) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_ite,
          mul_one, mul_zero]
    _ = n₂ := by simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma sum_leftMarginalMatrix_col {n₁ n₂ : ℕ} (π : Equiv.Perm (Fin n₁ × Fin n₂))
    (i : Fin n₁) : ∑ j : Fin n₁, leftMarginalMatrix π j i = n₂ := by
  calc
    ∑ j : Fin n₁, leftMarginalMatrix π j i
      = ∑ j : Fin n₁, ∑ r : Fin n₂, (if (π (i, r)).1 = j then 1 else 0) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [leftMarginalMatrix, Matrix.of_apply, Finset.card_filter]
    _ = ∑ r : Fin n₂, ∑ j : Fin n₁, (if (π (i, r)).1 = j then 1 else 0) := Finset.sum_comm
    _ = ∑ _r : Fin n₂, 1 := by simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    _ = n₂ := by simp

private lemma prod_pow_le_permanent_pow {R : Type*} [CommSemiring R] [LinearOrder R]
    [IsStrictOrderedRing R] {n m : ℕ} {M : Matrix (Fin n) (Fin n) R}
    (hM : ∀ i j, 0 ≤ M i j) (K : Matrix (Fin n) (Fin n) ℕ)
    (hrow : ∀ i, ∑ j, K i j = m) (hcol : ∀ j, ∑ i, K i j = m) :
    (∏ i : Fin n, ∏ j : Fin n, M j i ^ K j i) ≤ M.permanent ^ m := by
  obtain ⟨σ₀, hσ₀⟩ := exists_permMatrix_sum_eq_of_sum_eq K m hrow hcol
  let σ : Fin m → Equiv.Perm (Fin n) := fun t ↦ (σ₀ t)⁻¹
  have hK : ∀ j i : Fin n, K j i = ∑ t : Fin m, if σ t i = j then 1 else 0 := fun j i ↦ by
    have hentry := congrArg (fun N : Matrix (Fin n) (Fin n) ℕ ↦ N j i) hσ₀
    rw [Matrix.sum_apply] at hentry
    refine hentry.trans (Finset.sum_congr rfl fun t _ ↦ ?_)
    rw [permMatrix_nat_apply]
    by_cases h : σ₀ t j = i
    · have h' : σ t i = j := by rw [← h]; exact (σ₀ t).symm_apply_apply j
      simp [h, h']
    · have h' : σ t i ≠ j := fun heq ↦ h (by rw [← heq]; exact (σ₀ t).apply_symm_apply i)
      simp [h, h']
  have hprod :
      (∏ i : Fin n, ∏ j : Fin n, M j i ^ K j i) = ∏ t : Fin m, ∏ i : Fin n, M (σ t i) i := by
    calc
      ∏ i : Fin n, ∏ j : Fin n, M j i ^ K j i
        = ∏ i : Fin n, ∏ j : Fin n, ∏ t : Fin m, (if σ t i = j then M j i else 1) := by
          refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
          rw [hK j i, ← Finset.prod_pow_eq_pow_sum]
          refine Finset.prod_congr rfl fun t _ ↦ ?_
          split_ifs <;> simp
      _ = ∏ i : Fin n, ∏ t : Fin m, ∏ j : Fin n, (if σ t i = j then M j i else 1) :=
          Finset.prod_congr rfl fun _ _ ↦ Finset.prod_comm
      _ = ∏ t : Fin m, ∏ i : Fin n, ∏ j : Fin n, (if σ t i = j then M j i else 1) :=
          Finset.prod_comm
      _ = ∏ t : Fin m, ∏ i : Fin n, M (σ t i) i := by
          refine Finset.prod_congr rfl fun t _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
          rw [Finset.prod_eq_single (σ t i)]
          · simp
          · intro j _ hj
            simp [hj.symm]
          · intro h
            exact (h (Finset.mem_univ (σ t i))).elim
  rw [hprod]
  have hterm :
      ∀ t ∈ (Finset.univ : Finset (Fin m)),
        (∏ i : Fin n, M (σ t i) i) ≤ M.permanent := fun t _ ↦ by
    rw [Matrix.permanent]
    exact Finset.single_le_sum (f := fun π : Equiv.Perm (Fin n) ↦ ∏ i : Fin n, M (π i) i)
      (fun π _ ↦ Finset.prod_nonneg fun i _ ↦ hM _ _) (Finset.mem_univ (σ t))
  calc
    ∏ t : Fin m, ∏ i : Fin n, M (σ t i) i
      ≤ ∏ _t : Fin m, M.permanent :=
        Finset.prod_le_prod₀ (fun t _ ↦ Finset.prod_nonneg fun i _ ↦ hM _ _) hterm
    _ = M.permanent ^ m := by simp

private lemma prod_left_le_permanent_pow {R : Type*} [CommSemiring R] [LinearOrder R]
    [IsStrictOrderedRing R] {n₁ n₂ : ℕ} {A : Matrix (Fin n₁) (Fin n₁) R}
    (hA : ∀ i j, 0 ≤ A i j) (π : Equiv.Perm (Fin n₁ × Fin n₂)) :
    (∏ p : Fin n₁ × Fin n₂, A (π p).1 p.1) ≤ A.permanent ^ n₂ := by
  have hgroup :
      (∏ p : Fin n₁ × Fin n₂, A (π p).1 p.1) =
        ∏ i : Fin n₁, ∏ j : Fin n₁, A j i ^ leftMarginalMatrix π j i := by
    rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := fun r : Fin n₂ ↦ (π (i, r)).1) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hconst :
        ∏ r ∈ Finset.univ.filter (fun r : Fin n₂ ↦ (π (i, r)).1 = j), A (π (i, r)).1 i =
          ∏ _r ∈ Finset.univ.filter (fun r : Fin n₂ ↦ (π (i, r)).1 = j), A j i :=
      Finset.prod_congr rfl fun r hr ↦ by rw [(Finset.mem_filter.mp hr).2]
    rw [hconst, Finset.prod_const]
    rfl
  rw [hgroup]
  exact prod_pow_le_permanent_pow hA (leftMarginalMatrix π)
    (sum_leftMarginalMatrix_row π) (sum_leftMarginalMatrix_col π)

private lemma prod_right_le_permanent_pow {R : Type*} [CommSemiring R] [LinearOrder R]
    [IsStrictOrderedRing R] {n₁ n₂ : ℕ} {B : Matrix (Fin n₂) (Fin n₂) R}
    (hB : ∀ i j, 0 ≤ B i j) (π : Equiv.Perm (Fin n₁ × Fin n₂)) :
    (∏ p : Fin n₁ × Fin n₂, B (π p).2 p.2) ≤ B.permanent ^ n₁ := by
  let e : Fin n₁ × Fin n₂ ≃ Fin n₂ × Fin n₁ := Equiv.prodComm (Fin n₁) (Fin n₂)
  have hswap :
      (∏ p : Fin n₁ × Fin n₂, B (π p).2 p.2) =
        ∏ q : Fin n₂ × Fin n₁, B ((e.permCongr π) q).1 q.1 :=
    Fintype.prod_equiv e (fun p ↦ B (π p).2 p.2)
      (fun q ↦ B ((e.permCongr π) q).1 q.1) fun p ↦ by simp [e]
  rw [hswap]
  exact prod_left_le_permanent_pow hB (e.permCongr π)

/-- **Factorial upper bound for Kronecker permanents**: for matrices `A` (`n₁ × n₁`) and `B`
(`n₂ × n₂`) with nonnegative entries over a linearly strict-ordered commutative semiring `R`,
`(A ⊗ₖ B).permanent ≤ ((n₁ * n₂).factorial : R) * (A.permanent ^ n₂ * B.permanent ^ n₁)`. -/
theorem permanent_kronecker_le_factorial_mul
    {R : Type*} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R]
    {n₁ n₂ : ℕ} {A : Matrix (Fin n₁) (Fin n₁) R} {B : Matrix (Fin n₂) (Fin n₂) R}
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j) :
    (A ⊗ₖ B).permanent ≤ ((n₁ * n₂).factorial : R) * (A.permanent ^ n₂ * B.permanent ^ n₁) := by
  have hterm :
      ∀ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin n₁ × Fin n₂))),
        (∏ p : Fin n₁ × Fin n₂, (A ⊗ₖ B) (π p) p) ≤ A.permanent ^ n₂ * B.permanent ^ n₁ := by
    intro π _
    have hsplit :
        (∏ p : Fin n₁ × Fin n₂, (A ⊗ₖ B) (π p) p) =
          (∏ p : Fin n₁ × Fin n₂, A (π p).1 p.1) * (∏ p : Fin n₁ × Fin n₂, B (π p).2 p.2) := by
      simp_rw [show ∀ p : Fin n₁ × Fin n₂, (A ⊗ₖ B) (π p) p = A (π p).1 p.1 * B (π p).2 p.2
        from fun _ ↦ rfl]
      exact Finset.prod_mul_distrib
    rw [hsplit]
    have h1_nonneg : 0 ≤ ∏ p : Fin n₁ × Fin n₂, A (π p).1 p.1 :=
      Finset.prod_nonneg fun p _ ↦ hA _ _
    have h2_nonneg : 0 ≤ ∏ p : Fin n₁ × Fin n₂, B (π p).2 p.2 :=
      Finset.prod_nonneg fun p _ ↦ hB _ _
    exact mul_le_mul (prod_left_le_permanent_pow hA π) (prod_right_le_permanent_pow hB π)
      h2_nonneg (h1_nonneg.trans (prod_left_le_permanent_pow hA π))
  calc
    (A ⊗ₖ B).permanent
      = ∑ π : Equiv.Perm (Fin n₁ × Fin n₂), ∏ p : Fin n₁ × Fin n₂, (A ⊗ₖ B) (π p) p := rfl
    _ ≤ ∑ _π : Equiv.Perm (Fin n₁ × Fin n₂), (A.permanent ^ n₂ * B.permanent ^ n₁) :=
        Finset.sum_le_sum hterm
    _ = ((n₁ * n₂).factorial : R) * (A.permanent ^ n₂ * B.permanent ^ n₁) := by
        simp [Fintype.card_perm]

/-- **Two-sided Kronecker permanent comparison**: for matrices `A` (`n₁ × n₁`) and `B`
(`n₂ × n₂`) with nonnegative entries over a linearly strict-ordered commutative semiring `R`,
there exists `K ≥ 1` in `R` sandwiching `(A ⊗ₖ B).permanent` between
`A.permanent ^ n₂ * B.permanent ^ n₁` and `K * (A.permanent ^ n₂ * B.permanent ^ n₁)`. -/
theorem exists_const_ge_one_permanent_kronecker_between
    {R : Type*} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R]
    {n₁ n₂ : ℕ} {A : Matrix (Fin n₁) (Fin n₁) R} {B : Matrix (Fin n₂) (Fin n₂) R}
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j) :
    ∃ K : R, 1 ≤ K ∧
      A.permanent ^ n₂ * B.permanent ^ n₁ ≤ (A ⊗ₖ B).permanent ∧
      (A ⊗ₖ B).permanent ≤ K * (A.permanent ^ n₂ * B.permanent ^ n₁) :=
  ⟨((n₁ * n₂).factorial : R), Nat.one_le_cast.mpr (Nat.factorial_pos _),
    pow_permanent_mul_pow_permanent_le_permanent_kronecker hA hB,
    permanent_kronecker_le_factorial_mul hA hB⟩

end UpperBound

/-! ### 4. Reindexing invariance, equality cases, and strictness witnesses -/

section Witnesses

/-- Reindexing the rows and columns of a square matrix by arbitrary bijections `e₁, e₂ : m ≃ n`
preserves its permanent. -/
theorem permanent_reindex {R m n : Type*} [CommSemiring R] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (e₁ e₂ : m ≃ n) (M : Matrix m m R) :
    (M.reindex e₁ e₂).permanent = M.permanent := by
  let φ : Equiv.Perm m ≃ Equiv.Perm n :=
    { toFun := fun σ ↦ e₂.symm.trans (σ.trans e₁)
      invFun := fun τ ↦ e₂.trans (τ.trans e₁.symm)
      left_inv := fun σ ↦ by ext i; simp
      right_inv := fun τ ↦ by ext j; simp }
  rw [Matrix.permanent, Matrix.permanent]
  refine (Fintype.sum_equiv φ _ _ fun σ ↦ ?_).symm
  refine Fintype.prod_equiv e₂ (fun i ↦ M (σ i) i)
    (fun j ↦ (M.reindex e₁ e₂) (φ σ j) j) fun i ↦ ?_
  simp [φ, Matrix.reindex_apply]

/-- The permanent of a Kronecker product is symmetric in the two factors:
`(A ⊗ₖ B).permanent = (B ⊗ₖ A).permanent`. -/
theorem permanent_kronecker_comm {R l m : Type*} [CommSemiring R] [Fintype l] [Fintype m]
    [DecidableEq l] [DecidableEq m] (A : Matrix l l R) (B : Matrix m m R) :
    (A ⊗ₖ B).permanent = (B ⊗ₖ A).permanent := by
  let e : l × m ≃ m × l := Equiv.prodComm l m
  have hre : (A ⊗ₖ B).reindex e e = B ⊗ₖ A := by
    ext ⟨i₂, i₁⟩ ⟨j₂, j₁⟩; simp [e, Matrix.reindex_apply, mul_comm]
  rw [← hre, permanent_reindex]

/-- Equality witness when `n₁ = 1`: for any `1 × 1` matrix `A` and `n₂ × n₂` matrix `B` over any
commutative semiring `R`, `(A ⊗ₖ B).permanent = A.permanent ^ n₂ * B.permanent ^ 1`. -/
theorem permanent_kronecker_fin_one_left {R : Type*} [CommSemiring R] {n₂ : ℕ}
    (A : Matrix (Fin 1) (Fin 1) R) (B : Matrix (Fin n₂) (Fin n₂) R) :
    (A ⊗ₖ B).permanent = A.permanent ^ n₂ * B.permanent ^ 1 := by
  let e : Fin 1 × Fin n₂ ≃ Fin n₂ :=
    { toFun := Prod.snd, invFun := fun j ↦ (0, j),
      left_inv := fun ⟨i, j⟩ ↦ Prod.ext (Subsingleton.elim _ _) rfl, right_inv := fun _ ↦ rfl }
  have hre : (A ⊗ₖ B).reindex e e = A 0 0 • B := by ext i j; simp [e, Matrix.reindex_apply]
  rw [← permanent_reindex e e (A ⊗ₖ B), hre, Matrix.permanent_smul, Fintype.card_fin,
    Matrix.permanent_unique A, Fin.default_eq_zero, pow_one]

/-- Equality witness when `n₂ = 1`: for any `n₁ × n₁` matrix `A` and `1 × 1` matrix `B` over any
commutative semiring `R`, `(A ⊗ₖ B).permanent = A.permanent ^ 1 * B.permanent ^ n₁`. -/
theorem permanent_kronecker_fin_one_right {R : Type*} [CommSemiring R] {n₁ : ℕ}
    (A : Matrix (Fin n₁) (Fin n₁) R) (B : Matrix (Fin 1) (Fin 1) R) :
    (A ⊗ₖ B).permanent = A.permanent ^ 1 * B.permanent ^ n₁ := by
  rw [permanent_kronecker_comm, permanent_kronecker_fin_one_left, mul_comm]

/-- The permanent of the `n × n` all-ones matrix over a commutative semiring `R` equals `n!`. -/
theorem permanent_allOnes (R : Type*) [CommSemiring R] (n : ℕ) :
    (Matrix.of fun _ _ : Fin n ↦ (1 : R)).permanent = (n.factorial : R) := by
  simp [Matrix.permanent, Fintype.card_perm]

/-- The permanent of the Kronecker product of the `n₁ × n₁` and `n₂ × n₂` all-ones matrices
equals `(n₁ * n₂)!`. -/
theorem permanent_kronecker_allOnes (R : Type*) [CommSemiring R] (n₁ n₂ : ℕ) :
    ((Matrix.of fun _ _ : Fin n₁ ↦ (1 : R)) ⊗ₖ
      (Matrix.of fun _ _ : Fin n₂ ↦ (1 : R))).permanent = ((n₁ * n₂).factorial : R) := by
  simp [Matrix.permanent, Fintype.card_perm]

/-- Strictness witness on `2 × 2` all-ones matrices over `ℚ`:
`J.permanent ^ 2 * J.permanent ^ 2 = 16 < 24 = (J ⊗ₖ J).permanent < 24 * 16`. -/
theorem permanent_kronecker_all_ones_fin_two :
    let J : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun _ _ ↦ 1
    J.permanent ^ 2 * J.permanent ^ 2 = (16 : ℚ) ∧
      (J ⊗ₖ J).permanent = (24 : ℚ) ∧
      (16 : ℚ) < 24 ∧
      J.permanent ^ 2 * J.permanent ^ 2 < (J ⊗ₖ J).permanent ∧
      (J ⊗ₖ J).permanent < ((2 * 2).factorial : ℚ) * (J.permanent ^ 2 * J.permanent ^ 2) := by
  intro J
  have hJ : J.permanent = 2 := by rw [permanent_allOnes]; norm_num
  have hJJ : (J ⊗ₖ J).permanent = 24 := by rw [permanent_kronecker_allOnes]; norm_num
  refine ⟨?_, hJJ, by norm_num, ?_, ?_⟩ <;> simp only [hJ, hJJ] <;> norm_num

end Witnesses

end Matrix
