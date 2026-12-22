module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Vandermonde

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Folded Wronskian Criterion and Subspace-Design Rank-Deficit Bound

This module develops the Guruswami–Kopparty (2016) folded Wronskian linear-independence
criterion and the folded Reed–Solomon subspace-design rank-deficit theorem over arbitrary fields:

* `InformationTheory.foldedWronskianMatrix`, `InformationTheory.foldedWronskian`: the $d \times d$
  folded Wronskian matrix with $(r, s)$-entry $p_s(\gamma^r X)$ and its determinant
  $W_\gamma(p_0, \dots, p_{d-1})$.
* `InformationTheory.foldedWronskian_eq_zero_of_not_linearIndependent`,
  `InformationTheory.foldedWronskian_ne_zero_of_injective_natDegree`,
  `InformationTheory.foldedWronskian_ne_zero_of_linearIndependent`,
  `InformationTheory.linearIndependent_iff_foldedWronskian_ne_zero`: the folded Wronskian criterion
  characterizing $F$-linear independence of polynomials in $F[X]_{< K}$ when
  $t \mapsto \gamma^t$ is injective on $\mathrm{Fin}\,K$ (in particular when
  $K \le \mathrm{ord}(\gamma)$).
* `InformationTheory.blockEvalMatrix`, `InformationTheory.natDegree_foldedWronskian_le`,
  `InformationTheory.pow_sub_rank_dvd_foldedWronskian`,
  `InformationTheory.sum_sub_rank_blockEvalMatrix_le`: the folded evaluation block matrices
  $A_i \in F^{m \times d}$ with $(j, s)$-entry $h_s(\gamma^{i m + j})$, divisibility of
  $W_\gamma(h)$ by $(X - \gamma^{i m + j})^{d - \mathrm{rank}(A_i)}$, and the Guruswami–Kopparty
  rank-deficit bound $(m - d + 1) \sum_{i < N} (d - \mathrm{rank}(A_i)) \le d K$.

## Main declarations

* `InformationTheory.foldedWronskianMatrix`, `InformationTheory.foldedWronskianMatrix_def`,
  `InformationTheory.foldedWronskianMatrix_apply`, `InformationTheory.foldedWronskian`,
  `InformationTheory.foldedWronskian_def`, `InformationTheory.foldedWronskian_fin_zero`,
  `InformationTheory.foldedWronskian_fin_one`, `InformationTheory.foldedWronskian_comp_perm`,
  `InformationTheory.foldedWronskian_update_add_smul`,
  `InformationTheory.foldedWronskian_mul_matrix`.
* `InformationTheory.foldedWronskian_eq_zero_of_not_linearIndependent`,
  `InformationTheory.coeff_foldedWronskian_sum_natDegree`,
  `InformationTheory.foldedWronskian_ne_zero_of_injective_natDegree`,
  `InformationTheory.foldedWronskian_ne_zero_of_injOn_natDegree`,
  `InformationTheory.foldedWronskian_ne_zero_of_linearIndependent`,
  `InformationTheory.foldedWronskian_ne_zero_of_linearIndependent_of_le_orderOf`,
  `InformationTheory.linearIndependent_iff_foldedWronskian_ne_zero`.
* `InformationTheory.blockEvalMatrix`, `InformationTheory.blockEvalMatrix_def`,
  `InformationTheory.blockEvalMatrix_apply`, `InformationTheory.natDegree_foldedWronskian_le`,
  `InformationTheory.natDegree_foldedWronskian_lt`,
  `InformationTheory.pow_sub_rank_dvd_foldedWronskian`,
  `InformationTheory.sum_sub_rank_blockEvalMatrix_le`,
  `InformationTheory.sum_sub_rank_blockEvalMatrix_le_real`,
  `InformationTheory.sum_sub_rank_blockEvalMatrix_fin_one`,
  `InformationTheory.foldedWronskian_one_pair_eq_zero`,
  `InformationTheory.exists_nondegenerate_foldedWronskian_witness`.

## References

* Shashank Srivastava, *Improved List Size for Folded Reed-Solomon Codes*, arXiv:2410.09031
  (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Polynomial
open scoped BigOperators Matrix

namespace InformationTheory

/-! ### 1. Folded Wronskian matrix, determinant, and column-operation API -/

section FoldedWronskian

variable {F : Type*} [CommRing F]

/-- The `d × d` **folded Wronskian matrix** attached to `γ : F` and a tuple of polynomials
`p : Fin d → F[X]`, whose `(r, s)`-entry is `p s` composed with `C (γ ^ r) * X`. -/
def foldedWronskianMatrix (γ : F) {d : ℕ} (p : Fin d → F[X]) :
    Matrix (Fin d) (Fin d) F[X] :=
  Matrix.of fun (r s : Fin d) ↦ (p s).comp (Polynomial.C (γ ^ (r : ℕ)) * Polynomial.X)

/-- Explicit matrix constructor equation for `foldedWronskianMatrix`. -/
theorem foldedWronskianMatrix_def (γ : F) {d : ℕ} (p : Fin d → F[X]) :
    foldedWronskianMatrix γ p =
      Matrix.of fun (r s : Fin d) ↦
        (p s).comp (Polynomial.C (γ ^ (r : ℕ)) * Polynomial.X) := (rfl)

/-- Entrywise evaluation of `foldedWronskianMatrix γ p` at row `r` and column `s`. -/
@[simp, grind =]
theorem foldedWronskianMatrix_apply (γ : F) {d : ℕ} (p : Fin d → F[X]) (r s : Fin d) :
    foldedWronskianMatrix γ p r s =
      (p s).comp (Polynomial.C (γ ^ (r : ℕ)) * Polynomial.X) := (rfl)

/-- The **folded Wronskian** `W_γ(p) ∈ F[X]` of a tuple of polynomials `p : Fin d → F[X]`,
defined as the determinant of `foldedWronskianMatrix γ p`. -/
def foldedWronskian (γ : F) {d : ℕ} (p : Fin d → F[X]) : F[X] :=
  (foldedWronskianMatrix γ p).det

/-- Defining determinant equation for `foldedWronskian`. -/
theorem foldedWronskian_def (γ : F) {d : ℕ} (p : Fin d → F[X]) :
    foldedWronskian γ p = (foldedWronskianMatrix γ p).det := (rfl)

/-- For an empty tuple `p : Fin 0 → F[X]`, the folded Wronskian is `1`. -/
@[simp]
theorem foldedWronskian_fin_zero (γ : F) (p : Fin 0 → F[X]) :
    foldedWronskian γ p = 1 := by
  rw [foldedWronskian_def, Matrix.det_fin_zero]

/-- For a singleton tuple `p : Fin 1 → F[X]`, the folded Wronskian is `p 0`. -/
@[simp]
theorem foldedWronskian_fin_one (γ : F) (p : Fin 1 → F[X]) :
    foldedWronskian γ p = p 0 := by
  rw [foldedWronskian_def, Matrix.det_fin_one, foldedWronskianMatrix_apply]
  simp

/-- Permuting the polynomial tuple by `σ : Equiv.Perm (Fin d)` scales `foldedWronskian γ p` by
`Equiv.Perm.sign σ`. -/
theorem foldedWronskian_comp_perm (γ : F) {d : ℕ} (p : Fin d → F[X])
    (σ : Equiv.Perm (Fin d)) :
    foldedWronskian γ (p ∘ σ) = Equiv.Perm.sign σ • foldedWronskian γ p := by
  rw [foldedWronskian_def, foldedWronskian_def]
  have hmat : foldedWronskianMatrix γ (p ∘ σ) =
      (foldedWronskianMatrix γ p).submatrix id σ := by
    ext r s
    simp
  rw [hmat, Matrix.det_permute' σ, Units.smul_def, zsmul_eq_mul]

/-- Right-multiplying the polynomial tuple `p` by a scalar matrix `U : Matrix (Fin d) (Fin d) F`
scales `foldedWronskian γ p` by `Polynomial.C U.det`. -/
theorem foldedWronskian_mul_matrix (γ : F) {d : ℕ} (p : Fin d → F[X])
    (U : Matrix (Fin d) (Fin d) F) :
    foldedWronskian γ (fun s ↦ ∑ s', U s' s • p s') =
      Polynomial.C U.det * foldedWronskian γ p := by
  rw [foldedWronskian_def, foldedWronskian_def]
  have hmat : foldedWronskianMatrix γ (fun s ↦ ∑ s', U s' s • p s') =
      foldedWronskianMatrix γ p * (Polynomial.C : F →+* F[X]).mapMatrix U := by
    refine Matrix.ext fun r s ↦ ?_
    rw [foldedWronskianMatrix_apply, Matrix.mul_apply, Polynomial.sum_comp]
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Polynomial.smul_eq_C_mul,
      Polynomial.mul_comp, Polynomial.C_comp, mul_comm, foldedWronskianMatrix_apply]
  rw [hmat, Matrix.det_mul, RingHom.map_det (Polynomial.C : F →+* F[X]) U, mul_comm]

/-- Adding a scalar multiple `c • p i` to a distinct column `p j` (`i ≠ j`) leaves
`foldedWronskian γ p` unchanged. -/
theorem foldedWronskian_update_add_smul (γ : F) {d : ℕ} (p : Fin d → F[X])
    {i j : Fin d} (hij : i ≠ j) (c : F) :
    foldedWronskian γ (Function.update p j (p j + c • p i)) = foldedWronskian γ p := by
  rw [foldedWronskian_def, foldedWronskian_def]
  have hmat : foldedWronskianMatrix γ (Function.update p j (p j + c • p i)) =
      Matrix.updateCol (foldedWronskianMatrix γ p) j fun r ↦
        foldedWronskianMatrix γ p r j + Polynomial.C c • foldedWronskianMatrix γ p r i := by
    ext r s
    by_cases hs : s = j
    · subst hs
      simp [Matrix.updateCol_self, Polynomial.add_comp, Polynomial.smul_eq_C_mul,
        Polynomial.mul_comp]
    · simp [hs]
  rw [hmat, Matrix.det_updateCol_add_smul_self (foldedWronskianMatrix γ p) hij.symm]

end FoldedWronskian

/-! ### 2. Folded Wronskian criterion for linear independence -/

section WronskianCriterion

/-- If `p : Fin d → R[X]` is linearly dependent over an integral domain `R`, then
`foldedWronskian γ p = 0`. -/
theorem foldedWronskian_eq_zero_of_not_linearIndependent {R : Type*} [CommRing R] [IsDomain R]
    (γ : R) {d : ℕ} {p : Fin d → R[X]} (hp : ¬ LinearIndependent R p) :
    foldedWronskian γ p = 0 := by
  rw [Fintype.not_linearIndependent_iff] at hp
  obtain ⟨c, hc_sum, s₀, hs₀⟩ := hp
  let M := foldedWronskianMatrix γ p
  let v : Fin d → R[X] := fun s ↦ Polynomial.C (c s)
  have hv : M.mulVec v = 0 := by
    funext r
    have hrow : (∑ s : Fin d, (p s).comp (Polynomial.C (γ ^ (r : ℕ)) * Polynomial.X) *
        Polynomial.C (c s)) = 0 := by
      have hcomp : (∑ s : Fin d, c s • p s).comp
          (Polynomial.C (γ ^ (r : ℕ)) * Polynomial.X) = 0 := by
        rw [hc_sum, Polynomial.zero_comp]
      rw [← hcomp, Polynomial.sum_comp]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Polynomial.smul_eq_C_mul, Polynomial.mul_comp, Polynomial.C_comp, mul_comm]
    simpa [M, v, Matrix.mulVec, dotProduct] using hrow
  have hadj : (M.adjugate * M).mulVec v = 0 := by
    rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at hadj
  have hentry : M.det * v s₀ = 0 := congrFun hadj s₀
  have hvs₀ : v s₀ ≠ 0 := Polynomial.C_ne_zero.mpr hs₀
  exact (mul_eq_zero.mp hentry).resolve_right hvs₀

private theorem coeff_finset_sum {R : Type*} [CommRing R] {ι : Type*}
    (s : Finset ι) (f : ι → R[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

private theorem coeff_comp_C_mul_X {R : Type*} [CommRing R] (q : R[X]) (c : R) (k : ℕ) :
    (q.comp (Polynomial.C c * Polynomial.X)).coeff k = q.coeff k * c ^ k := by
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ => simp [Polynomial.add_comp, hp₁, hp₂, add_mul]
  | monomial n a =>
    nth_rw 1 [← Polynomial.C_mul_X_pow_eq_monomial]
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp, mul_pow,
      ← Polynomial.C_pow, ← mul_assoc, ← map_mul, Polynomial.C_mul_X_pow_eq_monomial,
      Polynomial.coeff_monomial, Polynomial.coeff_monomial]
    simp only [Finsupp.single_apply]
    split_ifs with h
    · subst h; rfl
    · simp

private theorem natDegree_comp_C_mul_X_le {R : Type*} [CommRing R] (q : R[X]) (c : R) :
    (q.comp (Polynomial.C c * Polynomial.X)).natDegree ≤ q.natDegree := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [coeff_comp_C_mul_X, Polynomial.coeff_eq_zero_of_natDegree_lt hk, zero_mul]

private theorem coeff_mul_add_of_natDegree_le {R : Type*} [CommRing R]
    {g h : R[X]} {a b : ℕ} (hg : g.natDegree ≤ a) (hh : h.natDegree ≤ b) :
    (g * h).coeff (a + b) = g.coeff a * h.coeff b := by
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_single (a, b) ?_ ?_
  · rintro ⟨x₁, x₂⟩ hx hne
    rw [Finset.mem_antidiagonal] at hx
    rcases lt_or_ge a x₁ with ha | ha
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hg ha), zero_mul]
    · have hne1 : x₁ ≠ a ∨ x₂ ≠ b := by
        contrapose! hne
        exact Prod.ext hne.1 hne.2
      have hb : b < x₂ := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hh hb), mul_zero]
  · intro hab
    exact False.elim (hab (Finset.mem_antidiagonal.mpr rfl))

private theorem natDegree_prod_le_sum_of_le {R : Type*} [CommRing R] {ι : Type*}
    (s : Finset ι) (f : ι → R[X]) (m : ι → ℕ) (hm : ∀ i ∈ s, (f i).natDegree ≤ m i) :
    (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, m i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    refine (Polynomial.natDegree_mul_le).trans ?_
    exact add_le_add (hm a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hm i (Finset.mem_insert_of_mem hi))

private theorem coeff_prod_sum_of_natDegree_le {R : Type*} [CommRing R] {ι : Type*}
    (s : Finset ι) (f : ι → R[X]) (m : ι → ℕ) (hm : ∀ i ∈ s, (f i).natDegree ≤ m i) :
    (∏ i ∈ s, f i).coeff (∑ i ∈ s, m i) = ∏ i ∈ s, (f i).coeff (m i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
    have hdeg_a : (f a).natDegree ≤ m a := hm a (Finset.mem_insert_self a s)
    have hdeg_s : (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, m i :=
      natDegree_prod_le_sum_of_le s f m fun i hi ↦ hm i (Finset.mem_insert_of_mem hi)
    rw [coeff_mul_add_of_natDegree_le hdeg_a hdeg_s,
      ih fun i hi ↦ hm i (Finset.mem_insert_of_mem hi)]

/-- Coefficient of `foldedWronskian γ p` at degree `∑ s, (p s).natDegree` equals the product of the
leading coefficients of `p s` times the Vandermonde determinant of `s ↦ γ ^ (p s).natDegree`. -/
theorem coeff_foldedWronskian_sum_natDegree {F : Type*} [CommRing F] (γ : F) {d : ℕ}
    (p : Fin d → F[X]) :
    (foldedWronskian γ p).coeff (∑ s : Fin d, (p s).natDegree) =
      (∏ s : Fin d, (p s).leadingCoeff) *
        (Matrix.vandermonde fun s ↦ γ ^ (p s).natDegree).det := by
  let n : Fin d → ℕ := fun s ↦ (p s).natDegree
  rw [foldedWronskian_def, ← Matrix.det_transpose, Matrix.det_apply, coeff_finset_sum]
  have hterm : ∀ σ : Equiv.Perm (Fin d),
      (Equiv.Perm.sign σ • ∏ r : Fin d, (foldedWronskianMatrix γ p)ᵀ (σ r) r).coeff
        (∑ s : Fin d, n s) =
      (∏ s : Fin d, (p s).leadingCoeff) *
        (Equiv.Perm.sign σ • ∏ r : Fin d, (γ ^ n (σ r)) ^ (r : ℕ)) := by
    intro σ
    rw [Units.smul_def, zsmul_eq_mul, Polynomial.coeff_intCast_mul]
    have hsum_eq : (∑ s : Fin d, n s) = ∑ r : Fin d, n (σ r) :=
      (Equiv.sum_comp σ n).symm
    rw [hsum_eq]
    have hdeg : ∀ r ∈ (Finset.univ : Finset (Fin d)),
        ((foldedWronskianMatrix γ p)ᵀ (σ r) r).natDegree ≤ n (σ r) := fun r _ ↦ by
      rw [Matrix.transpose_apply, foldedWronskianMatrix_apply]
      exact natDegree_comp_C_mul_X_le (p (σ r)) (γ ^ (r : ℕ))
    rw [coeff_prod_sum_of_natDegree_le Finset.univ _ _ hdeg]
    have hprod_entry :
        (∏ r : Fin d, ((foldedWronskianMatrix γ p)ᵀ (σ r) r).coeff (n (σ r))) =
        (∏ s : Fin d, (p s).leadingCoeff) * ∏ r : Fin d, (γ ^ n (σ r)) ^ (r : ℕ) := by
      have h1 : ∀ r : Fin d,
          ((foldedWronskianMatrix γ p)ᵀ (σ r) r).coeff (n (σ r)) =
            (p (σ r)).leadingCoeff * (γ ^ n (σ r)) ^ (r : ℕ) := by
        intro r
        rw [Matrix.transpose_apply, foldedWronskianMatrix_apply, coeff_comp_C_mul_X,
          Polynomial.leadingCoeff, ← pow_mul, ← pow_mul, mul_comm (r : ℕ)]
      simp_rw [h1, Finset.prod_mul_distrib]
      congr 1
      exact Equiv.prod_comp σ fun s ↦ (p s).leadingCoeff
    rw [hprod_entry, Units.smul_def, zsmul_eq_mul, mul_left_comm]
  have hsum_terms :
      (∑ σ : Equiv.Perm (Fin d),
        (Equiv.Perm.sign σ • ∏ r : Fin d, (foldedWronskianMatrix γ p)ᵀ (σ r) r).coeff
          (∑ s : Fin d, n s)) =
      ∑ σ : Equiv.Perm (Fin d),
        (∏ s : Fin d, (p s).leadingCoeff) *
          (Equiv.Perm.sign σ • ∏ r : Fin d, (γ ^ n (σ r)) ^ (r : ℕ)) :=
    Finset.sum_congr rfl fun σ _ ↦ hterm σ
  rw [hsum_terms, ← Finset.mul_sum]
  congr 1
  rw [Matrix.det_apply]
  rfl

/-- If polynomials `p : Fin d → F[X]` over a field `F` are nonzero and the values
`γ ^ (p s).natDegree` are pairwise distinct, then `foldedWronskian γ p ≠ 0`. -/
theorem foldedWronskian_ne_zero_of_injective_natDegree {F : Type*} [Field F] (γ : F)
    {d : ℕ} {p : Fin d → F[X]} (hp0 : ∀ s, p s ≠ 0)
    (hinj : Function.Injective fun s ↦ γ ^ (p s).natDegree) :
    foldedWronskian γ p ≠ 0 := by
  intro hzero
  have hcoeff : (foldedWronskian γ p).coeff (∑ s : Fin d, (p s).natDegree) = 0 := by
    rw [hzero, Polynomial.coeff_zero]
  rw [coeff_foldedWronskian_sum_natDegree] at hcoeff
  have hlead : (∏ s : Fin d, (p s).leadingCoeff) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun s _ ↦ Polynomial.leadingCoeff_ne_zero.mpr (hp0 s)
  have hvand : (Matrix.vandermonde fun s ↦ γ ^ (p s).natDegree).det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr hinj
  exact mul_ne_zero hlead hvand hcoeff

/-- Variant of `foldedWronskian_ne_zero_of_injective_natDegree` assuming separately that
`s ↦ (p s).natDegree` is injective and `n ↦ γ ^ n` is injective on the range of degrees. -/
theorem foldedWronskian_ne_zero_of_injOn_natDegree {F : Type*} [Field F] (γ : F)
    {d : ℕ} {p : Fin d → F[X]} (hp0 : ∀ s, p s ≠ 0)
    (hinj_deg : Function.Injective fun s ↦ (p s).natDegree)
    (hinj_pow : Set.InjOn (fun n : ℕ ↦ γ ^ n) (Set.range fun s ↦ (p s).natDegree)) :
    foldedWronskian γ p ≠ 0 :=
  foldedWronskian_ne_zero_of_injective_natDegree γ hp0 fun s₁ s₂ hs ↦
    hinj_deg (hinj_pow (Set.mem_range_self s₁) (Set.mem_range_self s₂) hs)

private theorem linearIndependent_update_add_smul {F : Type*} [Field F] {V : Type*}
    [AddCommGroup V] [Module F V] {d : ℕ} {p : Fin d → V}
    (hp : LinearIndependent F p) {i j : Fin d} (hij : i ≠ j) (c : F) :
    LinearIndependent F (Function.update p j (p j + c • p i)) := by
  rw [Fintype.linearIndependent_iff] at hp ⊢
  intro a ha
  have hsum : (∑ s : Fin d, a s • Function.update p j (p j + c • p i) s) =
      ∑ s : Fin d, (if s = i then a i + a j * c else a s) • p s := by
    have h1 : ∀ s : Fin d, a s • Function.update p j (p j + c • p i) s =
        a s • p s + if s = j then (a j * c) • p i else 0 := by
      intro s
      by_cases hs : s = j
      · subst hs
        simp [smul_add, mul_smul]
      · simp [hs]
    have h2 : ∀ s : Fin d, (if s = i then a i + a j * c else a s) • p s =
        a s • p s + if s = i then (a j * c) • p i else 0 := by
      intro s
      by_cases hs : s = i
      · subst hs
        simp [add_smul]
      · simp [hs]
    simp_rw [h1, h2, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
  rw [hsum] at ha
  have hcoeff := hp _ ha
  have haj : a j = 0 := by
    have hj := hcoeff j
    simpa [hij.symm] using hj
  intro s
  by_cases hs : s = i
  · subst hs
    have hi := hcoeff s
    simpa [haj] using hi
  · have h := hcoeff s
    simpa [hs] using h

private theorem natDegree_add_smul_leadingCoeff_lt {F : Type*} [Field F] {p q : F[X]}
    (hp0 : p ≠ 0) (hdeg : p.natDegree = q.natDegree)
    (hsum0 : q + (-(q.leadingCoeff / p.leadingCoeff)) • p ≠ 0) :
    (q + (-(q.leadingCoeff / p.leadingCoeff)) • p).natDegree < q.natDegree := by
  let c : F := -(q.leadingCoeff / p.leadingCoeff)
  let r : F[X] := q + c • p
  have hr0 : r ≠ 0 := hsum0
  have hr_deg : r.degree ≤ (q.natDegree : WithBot ℕ) := by
    refine (Polynomial.degree_add_le q (c • p)).trans (max_le ?_ ?_)
    · exact Polynomial.degree_le_natDegree
    · exact (Polynomial.degree_smul_le c p).trans
        (by rw [← hdeg]; exact Polynomial.degree_le_natDegree)
  have hr_nat : r.natDegree ≤ q.natDegree :=
    Polynomial.natDegree_le_of_degree_le hr_deg
  refine lt_of_le_of_ne hr_nat fun h_eq ↦ ?_
  have hcoeff_zero : r.coeff q.natDegree = 0 := by
    simp only [r, c, Polynomial.coeff_add, Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul]
    rw [Polynomial.coeff_natDegree]
    nth_rw 1 [← hdeg]
    rw [Polynomial.coeff_natDegree]
    have hp_lead : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp0
    field_simp
    ring
  have hcoeff_ne : r.coeff q.natDegree ≠ 0 := by
    rw [← h_eq]
    exact Polynomial.leadingCoeff_ne_zero.mpr hr0
  exact hcoeff_ne hcoeff_zero

private theorem foldedWronskian_ne_zero_aux {F : Type*} [Field F] (γ : F) {K d : ℕ}
    (hinj : Function.Injective fun t : Fin K ↦ γ ^ (t : ℕ)) :
    ∀ (N : ℕ) (p : Fin d → F[X]),
      (∑ s : Fin d, (p s).natDegree) = N →
      LinearIndependent F p →
      (∀ s, p s ∈ Polynomial.degreeLT F K) →
      foldedWronskian γ p ≠ 0 := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro p hN hp hdeg
    have hp0 : ∀ s : Fin d, p s ≠ 0 := fun s ↦ hp.ne_zero s
    by_cases hinj_deg : Function.Injective fun s ↦ (p s).natDegree
    · have hlt : ∀ s : Fin d, (p s).natDegree < K := fun s ↦
        (Polynomial.natDegree_lt_iff_degree_lt (hp0 s)).mpr (Polynomial.mem_degreeLT.mp (hdeg s))
      have hinj_pow : Function.Injective fun s ↦ γ ^ (p s).natDegree := by
        intro s₁ s₂ hs
        have hfin : (⟨(p s₁).natDegree, hlt s₁⟩ : Fin K) = ⟨(p s₂).natDegree, hlt s₂⟩ :=
          hinj hs
        exact hinj_deg (Fin.mk.inj hfin)
      exact foldedWronskian_ne_zero_of_injective_natDegree γ hp0 hinj_pow
    · rw [Function.not_injective_iff] at hinj_deg
      obtain ⟨i, j, hdeg_eq, hij⟩ := hinj_deg
      let c : F := -((p j).leadingCoeff / (p i).leadingCoeff)
      let p' : Fin d → F[X] := Function.update p j (p j + c • p i)
      have hp' : LinearIndependent F p' := linearIndependent_update_add_smul hp hij c
      have hp'j0 : p' j ≠ 0 := hp'.ne_zero j
      have hdeg' : ∀ s : Fin d, p' s ∈ Polynomial.degreeLT F K := by
        intro s
        by_cases hs : s = j
        · subst hs
          simp only [p', Function.update_self]
          exact Submodule.add_mem _ (hdeg s) (Submodule.smul_mem _ c (hdeg i))
        · simp only [p', Function.update_of_ne hs]
          exact hdeg s
      have hlt_j : (p' j).natDegree < (p j).natDegree := by
        simpa [p', Function.update_self, c] using
          natDegree_add_smul_leadingCoeff_lt (hp0 i) hdeg_eq
            (by simpa [p', Function.update_self, c] using hp'j0)
      have hsum_lt : (∑ s : Fin d, (p' s).natDegree) < N := by
        rw [← hN]
        refine Finset.sum_lt_sum (fun s _ ↦ ?_) ⟨j, Finset.mem_univ j, hlt_j⟩
        by_cases hs : s = j
        · subst hs
          exact le_of_lt hlt_j
        · simp [p', hs]
      have hw' : foldedWronskian γ p' ≠ 0 :=
        ih (∑ s : Fin d, (p' s).natDegree) hsum_lt p' rfl hp' hdeg'
      have hw_eq : foldedWronskian γ p' = foldedWronskian γ p :=
        foldedWronskian_update_add_smul γ p hij c
      rwa [hw_eq] at hw'

/-- **Folded Wronskian criterion** (Guruswami–Kopparty): if `p : Fin d → F[X]` is linearly
independent over a field `F`, each `p s` lies in `Polynomial.degreeLT F K`, and
`t ↦ γ ^ t` is injective on `Fin K`, then `foldedWronskian γ p ≠ 0`. -/
theorem foldedWronskian_ne_zero_of_linearIndependent {F : Type*} [Field F] (γ : F)
    {K d : ℕ} {p : Fin d → F[X]} (hp : LinearIndependent F p)
    (hdeg : ∀ s, p s ∈ Polynomial.degreeLT F K)
    (hinj : Function.Injective fun t : Fin K ↦ γ ^ (t : ℕ)) :
    foldedWronskian γ p ≠ 0 :=
  foldedWronskian_ne_zero_aux γ hinj (∑ s : Fin d, (p s).natDegree) p rfl hp hdeg

/-- Corollary of the folded Wronskian criterion when `γ ≠ 0` and `K ≤ orderOf γ`: if
`p : Fin d → F[X]` is linearly independent and each `p s ∈ Polynomial.degreeLT F K`, then
`foldedWronskian γ p ≠ 0`. -/
theorem foldedWronskian_ne_zero_of_linearIndependent_of_le_orderOf {F : Type*} [Field F]
    {γ : F} (hγ : γ ≠ 0) {K d : ℕ} (hK : K ≤ orderOf γ) {p : Fin d → F[X]}
    (hp : LinearIndependent F p) (hdeg : ∀ s, p s ∈ Polynomial.degreeLT F K) :
    foldedWronskian γ p ≠ 0 := by
  let u : Fˣ := Units.mk0 γ hγ
  have hKu : K ≤ orderOf u := by
    rwa [← orderOf_units (y := u)]
  have hinj : Function.Injective fun t : Fin K ↦ γ ^ (t : ℕ) := by
    intro t₁ t₂ ht
    rcases Nat.eq_zero_or_pos (orderOf u) with hord | hord
    · omega
    · have h1 : (t₁ : ℕ) ∈ Set.Iio (orderOf u) := lt_of_lt_of_le t₁.isLt hKu
      have h2 : (t₂ : ℕ) ∈ Set.Iio (orderOf u) := lt_of_lt_of_le t₂.isLt hKu
      have hu_pow : u ^ (t₁ : ℕ) = u ^ (t₂ : ℕ) := Units.ext (by simpa [u] using ht)
      exact Fin.ext (pow_injOn_Iio_orderOf h1 h2 hu_pow)
  exact foldedWronskian_ne_zero_of_linearIndependent γ hp hdeg hinj

/-- Full equivalence characterizing `F`-linear independence of `p : Fin d → F[X]` in
`Polynomial.degreeLT F K` via nonvanishing of `foldedWronskian γ p`, assuming `t ↦ γ ^ t` is
injective on `Fin K`. -/
theorem linearIndependent_iff_foldedWronskian_ne_zero {F : Type*} [Field F] (γ : F)
    {K d : ℕ} {p : Fin d → F[X]} (hdeg : ∀ s, p s ∈ Polynomial.degreeLT F K)
    (hinj : Function.Injective fun t : Fin K ↦ γ ^ (t : ℕ)) :
    LinearIndependent F p ↔ foldedWronskian γ p ≠ 0 := by
  refine ⟨fun hp ↦ foldedWronskian_ne_zero_of_linearIndependent γ hp hdeg hinj, fun hw ↦ ?_⟩
  by_contra hp_not
  exact hw (foldedWronskian_eq_zero_of_not_linearIndependent γ hp_not)

end WronskianCriterion

/-! ### 3. Block evaluation matrices and subspace-design rank-deficit theorem -/

section SubspaceDesignRankDeficit

/-- The `m × d` **folded block evaluation matrix** `A_i` attached to `γ : F`, block length `m`,
block count `N`, polynomial tuple `h : Fin d → F[X]`, and block index `i : Fin N`, with
`(j, s)`-entry `h_s(γ^{i m + j})`. -/
def blockEvalMatrix {F : Type*} [CommRing F] (γ : F) (m N : ℕ) {d : ℕ}
    (h : Fin d → F[X]) (i : Fin N) : Matrix (Fin m) (Fin d) F :=
  Matrix.of fun (j : Fin m) (s : Fin d) ↦ (h s).eval (γ ^ ((i : ℕ) * m + (j : ℕ)))

/-- Explicit matrix constructor equation for `blockEvalMatrix`. -/
theorem blockEvalMatrix_def {F : Type*} [CommRing F] (γ : F) (m N : ℕ) {d : ℕ}
    (h : Fin d → F[X]) (i : Fin N) :
    blockEvalMatrix γ m N h i =
      Matrix.of fun (j : Fin m) (s : Fin d) ↦
        (h s).eval (γ ^ ((i : ℕ) * m + (j : ℕ))) := (rfl)

/-- Entrywise evaluation of `blockEvalMatrix γ m N h i` at row `j` and column `s`. -/
@[simp, grind =]
theorem blockEvalMatrix_apply {F : Type*} [CommRing F] (γ : F) (m N : ℕ) {d : ℕ}
    (h : Fin d → F[X]) (i : Fin N) (j : Fin m) (s : Fin d) :
    blockEvalMatrix γ m N h i j s = (h s).eval (γ ^ ((i : ℕ) * m + (j : ℕ))) := (rfl)

private theorem natDegree_le_sub_one_of_mem_degreeLT {F : Type*} [Field F] {K : ℕ}
    {f : F[X]} (hf : f ∈ Polynomial.degreeLT F K) : f.natDegree ≤ K - 1 := by
  by_cases hf0 : f = 0
  · simp [hf0]
  · have hlt : f.natDegree < K :=
      (Polynomial.natDegree_lt_iff_degree_lt hf0).mpr (Polynomial.mem_degreeLT.mp hf)
    omega

/-- If every polynomial `h s` (`s : Fin d`) belongs to `Polynomial.degreeLT F K`, then
`(foldedWronskian γ h).natDegree ≤ d * (K - 1)`. -/
theorem natDegree_foldedWronskian_le {F : Type*} [Field F] (γ : F) {d K : ℕ}
    {h : Fin d → F[X]} (hh : ∀ s, h s ∈ Polynomial.degreeLT F K) :
    (foldedWronskian γ h).natDegree ≤ d * (K - 1) := by
  rw [foldedWronskian_def, ← Matrix.det_transpose, Matrix.det_apply]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  refine Finset.sup_le fun σ _ ↦ ?_
  refine (Polynomial.natDegree_smul_le _ _).trans ?_
  have hle : ∀ r ∈ (Finset.univ : Finset (Fin d)),
      ((foldedWronskianMatrix γ h)ᵀ (σ r) r).natDegree ≤ K - 1 := fun r _ ↦ by
    rw [Matrix.transpose_apply, foldedWronskianMatrix_apply]
    exact (natDegree_comp_C_mul_X_le (h (σ r)) (γ ^ (r : ℕ))).trans
      (natDegree_le_sub_one_of_mem_degreeLT (hh (σ r)))
  refine (natDegree_prod_le_sum_of_le Finset.univ _ _ hle).trans ?_
  simp

/-- Strict degree bound `(foldedWronskian γ h).natDegree < d * K` when `1 ≤ d`, `1 ≤ K`, and
`∀ s, h s ∈ Polynomial.degreeLT F K`. -/
theorem natDegree_foldedWronskian_lt {F : Type*} [Field F] (γ : F) {d K : ℕ}
    (hd : 1 ≤ d) (hK : 1 ≤ K) {h : Fin d → F[X]} (hh : ∀ s, h s ∈ Polynomial.degreeLT F K) :
    (foldedWronskian γ h).natDegree < d * K := by
  refine (natDegree_foldedWronskian_le γ hh).trans_lt ?_
  have h1 : d * (K - 1) = d * K - d := by rw [Nat.mul_sub_left_distrib, mul_one]
  have h2 : d ≤ d * K := Nat.le_mul_of_pos_right d hK
  omega

private theorem pow_card_dvd_det_of_forall_col_dvd {R : Type*} [CommRing R] {d : ℕ}
    (M : Matrix (Fin d) (Fin d) R) (q : R) (S : Finset (Fin d))
    (hS : ∀ c ∈ S, ∀ r : Fin d, q ∣ M r c) :
    q ^ S.card ∣ M.det := by
  rw [Matrix.det_apply]
  refine Finset.dvd_sum fun σ _ ↦ ?_
  have hterm_dvd : q ^ S.card ∣ ∏ c : Fin d, M (σ c) c := by
    rw [← Finset.prod_mul_prod_compl S]
    refine dvd_mul_of_dvd_left ?_ _
    have hdvd : (∏ _c ∈ S, q) ∣ ∏ c ∈ S, M (σ c) c :=
      Finset.prod_dvd_prod_of_dvd (f := fun _ ↦ q) (g := fun c ↦ M (σ c) c)
        fun c hc ↦ hS c hc (σ c)
    simpa using hdvd
  rw [Units.smul_def, zsmul_eq_mul]
  exact dvd_mul_of_dvd_right hterm_dvd _

private theorem exists_inv_matrix_mul_zero_cols {F : Type*} [Field F] {d : ℕ}
    (A : Matrix (Fin d) (Fin d) F) :
    ∃ (U : Matrix (Fin d) (Fin d) F) (S : Finset (Fin d)),
      U.det ≠ 0 ∧ d - A.rank ≤ S.card ∧ ∀ c ∈ S, ∀ r : Fin d, (A * U) r c = 0 := by
  classical
  let Kker : Submodule F (Fin d → F) := LinearMap.ker A.mulVecLin
  let bK := Module.Free.chooseBasis F Kker
  let ιK := Module.Free.ChooseBasisIndex F Kker
  let _ := Fintype.ofFinite ιK
  let v : ιK → (Fin d → F) := fun t ↦ (bK t : Fin d → F)
  have hv : LinearIndependent F v :=
    bK.linearIndependent.map' Kker.subtype (Submodule.ker_subtype Kker)
  let bExt := Module.Basis.extend hv.linearIndepOn_id
  let ιExt := hv.linearIndepOn_id.extend (Set.subset_univ (Set.range v))
  let _ := FiniteDimensional.fintypeBasisIndex bExt
  have hcard : Fintype.card ιExt = d := by
    rw [← Module.finrank_eq_card_basis bExt, Module.finrank_fin_fun]
  let e : ιExt ≃ Fin d := (Fintype.equivFin ιExt).trans (Fin.castOrderIso hcard).toEquiv
  let B : Module.Basis (Fin d) F (Fin d → F) := bExt.reindex e
  let Bstd : Module.Basis (Fin d) F (Fin d → F) := Pi.basisFun F (Fin d)
  let U : Matrix (Fin d) (Fin d) F := Bstd.toMatrix B
  have hU_det : U.det ≠ 0 := by
    have hmul : U * B.toMatrix Bstd = 1 := Module.Basis.toMatrix_mul_toMatrix_flip Bstd B
    have hdet : U.det * (B.toMatrix Bstd).det = 1 := by
      rw [← Matrix.det_mul, hmul, Matrix.det_one]
    exact left_ne_zero_of_mul_eq_one hdet
  let S : Finset (Fin d) := Finset.univ.filter fun c ↦ B c ∈ Kker
  refine ⟨U, S, hU_det, ?_, ?_⟩
  · have hrk : A.rank + Module.finrank F Kker = d := by
      rw [← Matrix.finrank_range_mulVecLin, LinearMap.finrank_range_add_finrank_ker,
        Module.finrank_fin_fun]
    have hfinK : Module.finrank F Kker = Fintype.card ιK := Module.finrank_eq_card_basis bK
    let xt : ιK → ιExt := fun t ↦
      ⟨v t, hv.linearIndepOn_id.subset_extend (Set.subset_univ (Set.range v))
        (Set.mem_range_self t)⟩
    let f : ιK → Fin d := fun t ↦ e (xt t)
    have hf_inj : Function.Injective f := by
      intro t₁ t₂ ht
      have hxt : xt t₁ = xt t₂ := e.injective ht
      exact hv.injective (congrArg (fun x : ιExt ↦ (x : Fin d → F)) hxt)
    have hf_mem : ∀ t : ιK, f t ∈ S := by
      intro t
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hB : B (f t) = v t := by
        dsimp [B, f]
        rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply]
        exact Module.Basis.extend_apply_self hv.linearIndepOn_id (xt t)
      rw [hB]
      exact (bK t).property
    have hcard_le : Fintype.card ιK ≤ S.card := by
      calc Fintype.card ιK = (Finset.univ.image f).card :=
            (Finset.card_image_of_injective Finset.univ hf_inj).symm
        _ ≤ S.card := Finset.card_le_card fun c hc ↦ by
            obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hc
            exact hf_mem t
    omega
  · intro c hc r
    rw [Finset.mem_filter] at hc
    have hker : A.mulVec (B c) = 0 := LinearMap.mem_ker.mp hc.2
    have hcol : (A * U) r c = A.mulVec (B c) r := by
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, U, Bstd,
        Module.Basis.toMatrix_apply, Pi.basisFun_repr]
    rw [hcol, hker, Pi.zero_apply]

/-- **Subspace-design divisibility lemma** (Guruswami–Kopparty): for `1 ≤ d ≤ m`, `i : Fin N`,
and `j : Fin (m - d + 1)`, the linear polynomial `X - C (γ ^ (i * m + j))` raised to the rank
deficit `d - (blockEvalMatrix γ m N h i).rank` divides `foldedWronskian γ h`. -/
theorem pow_sub_rank_dvd_foldedWronskian {F : Type*} [Field F] (γ : F) (m N : ℕ)
    {d : ℕ} (h : Fin d → F[X]) (hd : 1 ≤ d) (hdm : d ≤ m) (i : Fin N)
    (j : Fin (m - d + 1)) :
    (Polynomial.X - Polynomial.C (γ ^ ((i : ℕ) * m + (j : ℕ)))) ^
        (d - (blockEvalMatrix γ m N h i).rank) ∣
      foldedWronskian γ h := by
  let B := blockEvalMatrix γ m N h i
  let rowIdx : Fin d → Fin m := fun r ↦
    ⟨(j : ℕ) + (r : ℕ), by
      have hd1 : 1 + (d - 1) = d := Nat.add_sub_of_le hd
      have hdm1 : m - d + d = m := Nat.sub_add_cancel hdm
      omega⟩
  let Aij : Matrix (Fin d) (Fin d) F := B.submatrix rowIdx id
  have hrk_le : Aij.rank ≤ B.rank := by
    let P : Matrix (Fin d) (Fin m) F :=
      Matrix.of fun r k ↦ if rowIdx r = k then (1 : F) else 0
    have hAij : Aij = P * B := by
      ext r s
      simp [Aij, P, Matrix.mul_apply]
    rw [hAij]
    exact Matrix.rank_mul_le_right P B
  obtain ⟨U, S, hU_det, hS_card, hAU_zero⟩ := exists_inv_matrix_mul_zero_cols Aij
  let α : F := γ ^ ((i : ℕ) * m + (j : ℕ))
  let h' : Fin d → F[X] := fun c ↦ ∑ s : Fin d, U s c • h s
  have hdvd_S : (Polynomial.X - Polynomial.C α) ^ S.card ∣ foldedWronskian γ h' := by
    rw [foldedWronskian_def]
    refine pow_card_dvd_det_of_forall_col_dvd _ _ S fun c hc r ↦ ?_
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, foldedWronskianMatrix_apply,
      Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    have hpow : γ ^ (r : ℕ) * α = γ ^ ((i : ℕ) * m + (j : ℕ) + (r : ℕ)) := by
      dsimp [α]
      rw [← pow_add, add_comm (r : ℕ)]
    rw [hpow]
    change Polynomial.evalRingHom (γ ^ ((i : ℕ) * m + (j : ℕ) + (r : ℕ)))
      (∑ s : Fin d, U s c • h s) = 0
    rw [map_sum]
    have hsum_eq :
        (∑ s : Fin d, Polynomial.evalRingHom (γ ^ ((i : ℕ) * m + (j : ℕ) + (r : ℕ)))
          (U s c • h s)) =
        (Aij * U) r c := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp [Aij, B, rowIdx, Polynomial.smul_eq_C_mul, mul_comm, add_assoc]
    rw [hsum_eq, hAU_zero c hc r]
  have hdef_le : d - B.rank ≤ S.card := le_trans (Nat.sub_le_sub_left hrk_le d) hS_card
  have hdvd_h' : (Polynomial.X - Polynomial.C α) ^ (d - B.rank) ∣ foldedWronskian γ h' :=
    dvd_trans (pow_dvd_pow _ hdef_le) hdvd_S
  rw [foldedWronskian_mul_matrix] at hdvd_h'
  obtain ⟨q, hq⟩ := hdvd_h'
  refine ⟨Polynomial.C U.det⁻¹ * q, ?_⟩
  calc foldedWronskian γ h
      = Polynomial.C U.det⁻¹ * (Polynomial.C U.det * foldedWronskian γ h) := by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hU_det, map_one, one_mul]
    _ = Polynomial.C U.det⁻¹ * ((Polynomial.X - Polynomial.C α) ^ (d - B.rank) * q) := by
          rw [hq]
    _ = (Polynomial.X - Polynomial.C α) ^ (d - B.rank) * (Polynomial.C U.det⁻¹ * q) := by
          ring

/-- **Guruswami–Kopparty subspace-design rank-deficit theorem** (natural-number form): if
`1 ≤ d ≤ m`, `K ≤ m * N`, `t ↦ γ ^ t` is injective on `Fin (m * N)`, `h : Fin d → F[X]` is
`F`-linearly independent, and every `h s ∈ Polynomial.degreeLT F K`, then
`(m - d + 1) * ∑ i : Fin N, (d - (blockEvalMatrix γ m N h i).rank) ≤ d * K`. -/
theorem sum_sub_rank_blockEvalMatrix_le {F : Type*} [Field F] (γ : F) (m N K : ℕ)
    {d : ℕ} (h : Fin d → F[X]) (hd : 1 ≤ d) (hdm : d ≤ m) (hK : K ≤ m * N)
    (hinj : Function.Injective fun t : Fin (m * N) ↦ γ ^ (t : ℕ))
    (hdeg : ∀ s, h s ∈ Polynomial.degreeLT F K) (hh : LinearIndependent F h) :
    (m - d + 1) * ∑ i : Fin N, (d - (blockEvalMatrix γ m N h i).rank) ≤ d * K := by
  have hinjK : Function.Injective fun t : Fin K ↦ γ ^ (t : ℕ) := by
    intro t₁ t₂ ht
    exact Fin.ext (Fin.mk.inj (hinj (by simpa using ht :
      γ ^ ((Fin.castLE hK t₁ : Fin (m * N)) : ℕ) =
      γ ^ ((Fin.castLE hK t₂ : Fin (m * N)) : ℕ))))
  have hw0 : foldedWronskian γ h ≠ 0 :=
    foldedWronskian_ne_zero_of_linearIndependent γ hh hdeg hinjK
  let α : Fin N × Fin (m - d + 1) → F := fun x ↦ γ ^ ((x.1 : ℕ) * m + (x.2 : ℕ))
  have hα_inj : Function.Injective α := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hα
    have hj₁m : (j₁ : ℕ) < m := by omega
    have hj₂m : (j₂ : ℕ) < m := by omega
    have hlt₁ : (i₁ : ℕ) * m + (j₁ : ℕ) < m * N := by nlinarith [i₁.isLt, hj₁m]
    have hlt₂ : (i₂ : ℕ) * m + (j₂ : ℕ) < m * N := by nlinarith [i₂.isLt, hj₂m]
    have heq : (i₁ : ℕ) * m + (j₁ : ℕ) = (i₂ : ℕ) * m + (j₂ : ℕ) :=
      Fin.mk.inj (hinj (by simpa [α] using hα :
        γ ^ ((⟨(i₁ : ℕ) * m + (j₁ : ℕ), hlt₁⟩ : Fin (m * N)) : ℕ) =
        γ ^ ((⟨(i₂ : ℕ) * m + (j₂ : ℕ), hlt₂⟩ : Fin (m * N)) : ℕ)))
    have hi : (i₁ : ℕ) = (i₂ : ℕ) := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have h1 : ((i₁ : ℕ) + 1) * m ≤ (i₂ : ℕ) * m := Nat.mul_le_mul_right m hlt
        rw [add_mul, one_mul] at h1
        omega
      · have h1 : ((i₂ : ℕ) + 1) * m ≤ (i₁ : ℕ) * m := Nat.mul_le_mul_right m hlt
        rw [add_mul, one_mul] at h1
        omega
    have hj : (j₁ : ℕ) = (j₂ : ℕ) := by
      rw [hi] at heq
      omega
    exact Prod.ext (Fin.ext hi) (Fin.ext hj)
  let e : Fin N × Fin (m - d + 1) → ℕ :=
    fun x ↦ d - (blockEvalMatrix γ m N h x.1).rank
  let P : F[X] :=
    ∏ x : Fin N × Fin (m - d + 1), (Polynomial.X - Polynomial.C (α x)) ^ e x
  have hcop_lin : ∀ a b : F, a ≠ b →
      IsCoprime (Polynomial.X - Polynomial.C a) (Polynomial.X - Polynomial.C b) := by
    intro a b hab
    refine ⟨-Polynomial.C (a - b)⁻¹, Polynomial.C (a - b)⁻¹, ?_⟩
    have hsub : -Polynomial.C (a - b)⁻¹ * (Polynomial.X - Polynomial.C a) +
        Polynomial.C (a - b)⁻¹ * (Polynomial.X - Polynomial.C b) =
        Polynomial.C ((a - b)⁻¹ * (a - b)) := by
      rw [map_mul, map_sub]
      ring
    rw [hsub, inv_mul_cancel₀ (sub_ne_zero.mpr hab), map_one]
  have hcop : Pairwise fun x y : Fin N × Fin (m - d + 1) ↦
      IsCoprime ((Polynomial.X - Polynomial.C (α x)) ^ e x)
        ((Polynomial.X - Polynomial.C (α y)) ^ e y) :=
    fun _ _ hxy ↦ (hcop_lin _ _ (hα_inj.ne hxy)).pow
  have hPdvd : P ∣ foldedWronskian γ h :=
    Finset.prod_dvd_of_coprime (fun _ _ _ _ hxy ↦ hcop hxy) fun x _ ↦
      pow_sub_rank_dvd_foldedWronskian γ m N h hd hdm x.1 x.2
  have hP_deg : P.natDegree = ∑ x : Fin N × Fin (m - d + 1), e x := by
    have hmon : ∀ x : Fin N × Fin (m - d + 1),
        ((Polynomial.X - Polynomial.C (α x)) ^ e x).Monic :=
      fun x ↦ (Polynomial.monic_X_sub_C (α x)).pow (e x)
    dsimp [P]
    rw [Polynomial.natDegree_prod_of_monic Finset.univ _ fun x _ ↦ hmon x]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  have hsum_eq : (∑ x : Fin N × Fin (m - d + 1), e x) =
      (m - d + 1) * ∑ i : Fin N, (d - (blockEvalMatrix γ m N h i).rank) := by
    rw [Fintype.sum_prod_type]
    simp only [e, Finset.sum_const, Finset.card_fin, smul_eq_mul]
    rw [← Finset.mul_sum]
  have hle_deg : P.natDegree ≤ (foldedWronskian γ h).natDegree :=
    Polynomial.natDegree_le_of_dvd hPdvd hw0
  have hw_deg : (foldedWronskian γ h).natDegree ≤ d * K :=
    (natDegree_foldedWronskian_le γ hdeg).trans (Nat.mul_le_mul_left d (Nat.sub_le K 1))
  omega

/-- Real-valued **Guruswami–Kopparty subspace-design rank-deficit bound**: under the hypotheses of
`sum_sub_rank_blockEvalMatrix_le`,
`∑ i : Fin N, ((d : ℝ) - (blockEvalMatrix γ m N h i).rank) ≤ (d : ℝ) * K / (m - d + 1)`. -/
theorem sum_sub_rank_blockEvalMatrix_le_real {F : Type*} [Field F] (γ : F) (m N K : ℕ)
    {d : ℕ} (h : Fin d → F[X]) (hd : 1 ≤ d) (hdm : d ≤ m) (hK : K ≤ m * N)
    (hinj : Function.Injective fun t : Fin (m * N) ↦ γ ^ (t : ℕ))
    (hdeg : ∀ s, h s ∈ Polynomial.degreeLT F K) (hh : LinearIndependent F h) :
    ∑ i : Fin N, ((d : ℝ) - (blockEvalMatrix γ m N h i).rank) ≤
      (d : ℝ) * K / (m - d + 1) := by
  have hnat := sum_sub_rank_blockEvalMatrix_le γ m N K h hd hdm hK hinj hdeg hh
  have hreal : ((m - d + 1 : ℕ) : ℝ) *
      ∑ i : Fin N, ((d - (blockEvalMatrix γ m N h i).rank : ℕ) : ℝ) ≤ (d : ℝ) * K := by
    exact_mod_cast hnat
  have hrk_le : ∀ i : Fin N, (blockEvalMatrix γ m N h i).rank ≤ d := fun i ↦ by
    simpa using (blockEvalMatrix γ m N h i).rank_le_card_width
  have hsum_cast :
      (∑ i : Fin N, ((d - (blockEvalMatrix γ m N h i).rank : ℕ) : ℝ)) =
      ∑ i : Fin N, ((d : ℝ) - (blockEvalMatrix γ m N h i).rank) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Nat.cast_sub (hrk_le i)]
  have hden_cast : ((m - d + 1 : ℕ) : ℝ) = (m : ℝ) - (d : ℝ) + 1 := by
    rw [Nat.cast_add, Nat.cast_sub hdm, Nat.cast_one]
  have hden_pos : (0 : ℝ) < (m : ℝ) - (d : ℝ) + 1 := by
    rw [← hden_cast]
    exact Nat.cast_pos.mpr (Nat.succ_pos _)
  rw [hsum_cast, hden_cast] at hreal
  exact (le_div_iff₀' hden_pos).mpr hreal

end SubspaceDesignRankDeficit

/-! ### 4. Base-case specialization (`d = 1`), non-vacuity, and sharpness witness -/

section BaseCaseAndWitness

/-- Base-case (`d = 1`) specialization of the subspace-design rank-deficit bound: a nonzero
polynomial `f ∈ Polynomial.degreeLT F K` satisfies
`m * ∑ i : Fin N, (1 - (blockEvalMatrix γ m N ![f] i).rank) ≤ K`. -/
theorem sum_sub_rank_blockEvalMatrix_fin_one {F : Type*} [Field F] (γ : F) (m N K : ℕ)
    (hm : 1 ≤ m) (hK : K ≤ m * N)
    (hinj : Function.Injective fun t : Fin (m * N) ↦ γ ^ (t : ℕ))
    {f : F[X]} (hf0 : f ≠ 0) (hfdeg : f ∈ Polynomial.degreeLT F K) :
    m * ∑ i : Fin N, (1 - (blockEvalMatrix γ m N ![f] i).rank) ≤ K := by
  have hli : LinearIndependent F (![f] : Fin 1 → F[X]) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc s
    fin_cases s
    have hc0 : c 0 • f = 0 := by simpa using hc
    exact (smul_eq_zero.mp hc0).resolve_right hf0
  have hdeg : ∀ s : Fin 1, (![f] : Fin 1 → F[X]) s ∈ Polynomial.degreeLT F K := fun s ↦ by
    fin_cases s
    exact hfdeg
  have hres := sum_sub_rank_blockEvalMatrix_le γ m N K ![f] le_rfl hm hK hinj hdeg hli
  have hm1 : m - 1 + 1 = m := by omega
  simpa [hm1] using hres

/-- Sharpness witness for the folded Wronskian criterion: when `γ = 1` over any field `F`,
the pair `p = ![1, Polynomial.X]` is `F`-linearly independent in `Polynomial.degreeLT F 2`, yet
its folded Wronskian vanishes identically (`foldedWronskian (1 : F) ![1, Polynomial.X] = 0`),
demonstrating that injectivity of `t ↦ γ ^ t` is essential. -/
theorem foldedWronskian_one_pair_eq_zero {F : Type*} [Field F] :
    LinearIndependent F (![1, Polynomial.X] : Fin 2 → F[X]) ∧
      foldedWronskian (1 : F) (![1, Polynomial.X] : Fin 2 → F[X]) = 0 := by
  refine ⟨?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 : c 0 = 0 := by
      have hc0 := congrArg (fun q : F[X] ↦ q.coeff 0) hc
      simpa [Fin.sum_univ_two] using hc0
    have h1 : c 1 = 0 := by
      have hc1 := congrArg (fun q : F[X] ↦ q.coeff 1) hc
      simpa [Fin.sum_univ_two, Polynomial.coeff_one] using hc1
    intro s
    fin_cases s <;> assumption
  · rw [foldedWronskian_def, Matrix.det_fin_two]
    simp

local instance instFactPrimeSevenWronskian : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Constructive non-vacuity witness over `ZMod 7` (`γ = 3`, `m = 3`, `N = 2`, `d = 2`, `K = 4`)
showing that the hypotheses of `sum_sub_rank_blockEvalMatrix_le` are jointly inhabited on a
non-degenerate finite-field instance. -/
theorem exists_nondegenerate_foldedWronskian_witness :
    ∃ (F : Type) (_ : Field F) (γ : F) (p : Fin 2 → F[X]),
      (∀ s, p s ∈ Polynomial.degreeLT F 4) ∧
      Function.Injective (fun t : Fin 6 ↦ γ ^ (t : ℕ)) ∧
      LinearIndependent F p ∧
      foldedWronskian γ p ≠ 0 := by
  have hinj : Function.Injective fun t : Fin 6 ↦ (3 : ZMod 7) ^ (t : ℕ) := by decide
  have hinj4 : Function.Injective fun t : Fin 4 ↦ (3 : ZMod 7) ^ (t : ℕ) := by decide
  have hdeg : ∀ s : Fin 2, (![1, Polynomial.X] : Fin 2 → (ZMod 7)[X]) s ∈
      Polynomial.degreeLT (ZMod 7) 4 := by
    intro s
    fin_cases s <;> simp [Polynomial.mem_degreeLT]
  exact ⟨ZMod 7, inferInstance, (3 : ZMod 7), ![1, Polynomial.X], hdeg, hinj,
    foldedWronskian_one_pair_eq_zero.1,
    foldedWronskian_ne_zero_of_linearIndependent (3 : ZMod 7)
      foldedWronskian_one_pair_eq_zero.1 hdeg hinj4⟩

end BaseCaseAndWitness

end InformationTheory
