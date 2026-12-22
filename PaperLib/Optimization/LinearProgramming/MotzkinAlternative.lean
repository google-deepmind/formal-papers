module

public import PaperLib.Optimization.IntegerProgramming.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Motzkin's Theorem of the Alternative

Classical homogeneous and inhomogeneous (affine) forms of Motzkin's theorem of the alternative for
strict and non-strict finite systems of linear inequalities over linearly ordered fields and
finite-dimensional real inner product spaces.

## Main declarations

- `LinearProgramming.exists_forall_lt_zero_and_le_zero_iff`: homogeneous Motzkin theorem of the
  alternative over a linearly ordered field `K`.
- `LinearProgramming.exists_dual_of_not_exists_lt_zero_and_le_zero`:
  extracting dual multipliers $(\lambda, \mu) \ge 0$ with $\lambda \ne 0$ and
  $A^\top \lambda + C^\top \mu = 0$ from infeasibility of $Ax < 0, Cx \le 0$.
- `LinearProgramming.xor_exists_mulVec_lt_zero_and_le_zero`: exclusive-or form of homogeneous
  Motzkin's theorem.
- `LinearProgramming.exists_mulVec_add_lt_zero_and_le_zero_iff`: inhomogeneous (affine) Motzkin
  theorem of the alternative for $Ax + b < 0, Cx + d \le 0$ assuming feasibility of $Cx + d \le 0$.
- `LinearProgramming.exists_dual_of_not_exists_add_lt_zero_and_le_zero`:
  extracting affine Motzkin multipliers.
- `LinearProgramming.exists_nonneg_dual_sum_of_not_exists_inner_lt_zero_and_le_zero`,
  `LinearProgramming.exists_nonneg_dual_sum_of_not_exists_inner_add_lt_zero_and_le_zero`:
  homogeneous and inhomogeneous Motzkin alternatives in finite-dimensional real inner product
  spaces.
- `LinearProgramming.exists_homogeneous_motzkin_witness_fin2`,
  `LinearProgramming.exists_affine_motzkin_sharpness_witness`: non-vacuity and hypothesis sharpness
  witnesses showing necessity of the `C *ᵥ x₀ + d ≤ 0` feasibility assumption.

## References

* Nguyen Van Tuyen, *On second-order Karush--Kuhn--Tucker optimality conditions for $C^{1,1}$
  vector optimization problems*, arXiv:2503.00927 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix InnerProductSpace

namespace LinearProgramming

section Homogeneous

private lemma dotProduct_mulVec_eq {r s K : Type*} [Fintype r] [Fintype s]
    [CommSemiring K] (M : Matrix r s K) (u : r → K) (x : s → K) :
    u ⬝ᵥ (M *ᵥ x) = (Mᵀ *ᵥ u) ⬝ᵥ x := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

variable {m p n K : Type*} [Fintype m] [Fintype p] [Fintype n]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private theorem exists_tucker_pos_strict_nonneg_homogeneous
    (A : Matrix m n K) (C : Matrix p n K)
    (h : ¬ ∃ x : n → K, (∀ l, (A *ᵥ x) l < 0) ∧ (∀ i, (C *ᵥ x) i ≤ 0)) :
    ∃ (lam : m → K) (μ : p → K),
      (∀ l, 0 ≤ lam l) ∧ lam ≠ 0 ∧ (∀ i, 0 ≤ μ i) ∧
      Aᵀ *ᵥ lam + Cᵀ *ᵥ μ = 0 := by
  classical
  let D : Matrix (m ⊕ p) n K := Matrix.of fun r j ↦ match r with
    | .inl l => A l j
    | .inr i => C i j
  let d : m ⊕ p → K := Sum.elim (fun _ ↦ (-1 : K)) 0
  have hD_infeas : ¬ ∃ x : n → K, D *ᵥ x ≤ d := by
    rintro ⟨x, hx⟩
    refine h ⟨x, fun l ↦ ?_, fun i ↦ ?_⟩
    · have hl := hx (.inl l)
      simp only [D, d, Matrix.mulVec, dotProduct, Matrix.of_apply, Sum.elim_inl] at hl
      exact lt_of_le_of_lt hl (by norm_num)
    · simpa [D, d, Matrix.mulVec, dotProduct] using hx (.inr i)
  have hD_dual : ∃ w : m ⊕ p → K, 0 ≤ w ∧ Dᵀ *ᵥ w = 0 ∧ w ⬝ᵥ d < 0 := by
    by_contra hno
    exact hD_infeas ((D.exists_mulVec_le_iff_not_exists_dual d).mpr hno)
  obtain ⟨w, hw_nn, hDw, hwd⟩ := hD_dual
  let lam : m → K := fun l ↦ w (.inl l)
  let μ : p → K := fun i ↦ w (.inr i)
  refine ⟨lam, μ, fun l ↦ hw_nn (.inl l), ?_, fun i ↦ hw_nn (.inr i), ?_⟩
  · intro hlam0
    have hdot : w ⬝ᵥ d = 0 := by
      simp only [dotProduct, d, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_neg, mul_one]
      have hlam_zero : ∀ l, w (.inl l) = 0 := fun l ↦ congrFun hlam0 l
      simp [hlam_zero]
    rw [hdot] at hwd
    exact lt_irrefl 0 hwd
  · ext j
    have hj := congrFun hDw j
    simpa [D, lam, μ, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Fintype.sum_sum_type] using hj

/-- **Homogeneous Motzkin theorem of the alternative** over any linearly ordered field `K`:
for `A : Matrix m n K` and `C : Matrix p n K`, the linear system `A *ᵥ x < 0`, `C *ᵥ x ≤ 0` has
a solution `x : n → K` if and only if there do not exist nonnegative vectors `lam : m → K`
(`lam ≠ 0`) and `μ : p → K` satisfying `Aᵀ *ᵥ lam + Cᵀ *ᵥ μ = 0`. -/
theorem exists_forall_lt_zero_and_le_zero_iff
    (A : Matrix m n K) (C : Matrix p n K) :
    (∃ x : n → K, (∀ l, (A *ᵥ x) l < 0) ∧ (∀ i, (C *ᵥ x) i ≤ 0)) ↔
      ¬ ∃ (lam : m → K) (μ : p → K),
        (∀ l, 0 ≤ lam l) ∧ lam ≠ 0 ∧ (∀ i, 0 ≤ μ i) ∧ Aᵀ *ᵥ lam + Cᵀ *ᵥ μ = 0 := by
  constructor
  · classical
    rintro ⟨x, hAx, hCx⟩ ⟨lam, μ, hlam_nn, hlam_ne, hμ_nn, hsum⟩
    have hpair : lam ⬝ᵥ (A *ᵥ x) + μ ⬝ᵥ (C *ᵥ x) = 0 := by
      rw [dotProduct_mulVec_eq, dotProduct_mulVec_eq, ← add_dotProduct, hsum, zero_dotProduct]
    have hlam_pos : ∃ l₀, 0 < lam l₀ := by
      by_contra hno
      push Not at hno
      exact hlam_ne (funext fun l ↦ le_antisymm (hno l) (hlam_nn l))
    obtain ⟨l₀, hl₀⟩ := hlam_pos
    have hsum_le : ∑ l ∈ Finset.univ.erase l₀, lam l * (A *ᵥ x) l ≤ 0 :=
      Finset.sum_nonpos fun l _ ↦ mul_nonpos_of_nonneg_of_nonpos (hlam_nn l) (hAx l).le
    have h1 : lam ⬝ᵥ (A *ᵥ x) < 0 := by
      rw [dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ l₀)]
      exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg hl₀ (hAx l₀)) hsum_le
    have h2 : μ ⬝ᵥ (C *ᵥ x) ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hμ_nn i) (hCx i)
    linarith
  · intro hdual
    by_contra hprimal
    exact hdual (exists_tucker_pos_strict_nonneg_homogeneous A C hprimal)

/-- **Homogeneous Motzkin dual extraction**: if the homogeneous system
`A *ᵥ x < 0`, `C *ᵥ x ≤ 0` has no solution, then there exist `lam ≥ 0` (`lam ≠ 0`) and `μ ≥ 0`
with `Aᵀ *ᵥ lam + Cᵀ *ᵥ μ = 0`. -/
theorem exists_dual_of_not_exists_lt_zero_and_le_zero
    {A : Matrix m n K} {C : Matrix p n K}
    (h : ¬ ∃ x : n → K, (∀ l, (A *ᵥ x) l < 0) ∧ (∀ i, (C *ᵥ x) i ≤ 0)) :
    ∃ (lam : m → K) (μ : p → K),
      (∀ l, 0 ≤ lam l) ∧ lam ≠ 0 ∧ (∀ i, 0 ≤ μ i) ∧ Aᵀ *ᵥ lam + Cᵀ *ᵥ μ = 0 :=
  not_not.mp ((exists_forall_lt_zero_and_le_zero_iff A C).not.mp h)

/-- Exclusive-or form of the homogeneous Motzkin theorem of the alternative. -/
theorem xor_exists_mulVec_lt_zero_and_le_zero
    (A : Matrix m n K) (C : Matrix p n K) :
    Xor (∃ x : n → K, (∀ l, (A *ᵥ x) l < 0) ∧ (∀ i, (C *ᵥ x) i ≤ 0))
      (∃ (lam : m → K) (μ : p → K),
        (∀ l, 0 ≤ lam l) ∧ lam ≠ 0 ∧ (∀ i, 0 ≤ μ i) ∧ Aᵀ *ᵥ lam + Cᵀ *ᵥ μ = 0) :=
  xor_iff_iff_not.mpr (exists_forall_lt_zero_and_le_zero_iff A C)

end Homogeneous

section Affine

variable {m p n K : Type*} [Fintype m] [Fintype p] [Fintype n]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Inhomogeneous (affine) Motzkin theorem of the alternative** over any linearly ordered field
`K`: assuming `C *ᵥ x₀ + d ≤ 0` is feasible (`∃ x₀, ∀ i, (C *ᵥ x₀) i + d i ≤ 0`), the affine system
`A *ᵥ x + b < 0`, `C *ᵥ x + d ≤ 0` has a solution `x` if and only if there do not exist
`lam : m → K` (`lam ≥ 0`, `lam ≠ 0`) and `μ : p → K` (`μ ≥ 0`) such that
`Aᵀ *ᵥ lam + Cᵀ *ᵥ μ = 0` and `0 ≤ lam ⬝ᵥ b + μ ⬝ᵥ d`. -/
theorem exists_mulVec_add_lt_zero_and_le_zero_iff
    (A : Matrix m n K) (b : m → K) {C : Matrix p n K} {d : p → K}
    (hC_feas : ∃ x₀ : n → K, ∀ i, (C *ᵥ x₀) i + d i ≤ 0) :
    (∃ x : n → K, (∀ l, (A *ᵥ x) l + b l < 0) ∧ (∀ i, (C *ᵥ x) i + d i ≤ 0)) ↔
      ¬ ∃ (lam : m → K) (μ : p → K),
        (∀ l, 0 ≤ lam l) ∧ lam ≠ 0 ∧ (∀ i, 0 ≤ μ i) ∧
        Aᵀ *ᵥ lam + Cᵀ *ᵥ μ = 0 ∧ 0 ≤ lam ⬝ᵥ b + μ ⬝ᵥ d := by
  constructor
  · classical
    rintro ⟨x, hAx, hCx⟩ ⟨lam, μ, hlam_nn, hlam_ne, hμ_nn, hsum, hrhs⟩
    have hlam_pos : ∃ l₀, 0 < lam l₀ := by
      by_contra hno
      push Not at hno
      exact hlam_ne (funext fun l ↦ le_antisymm (hno l) (hlam_nn l))
    obtain ⟨l₀, hl₀⟩ := hlam_pos
    have hsum_le : ∑ l ∈ Finset.univ.erase l₀, lam l * ((A *ᵥ x) l + b l) ≤ 0 :=
      Finset.sum_nonpos fun l _ ↦ mul_nonpos_of_nonneg_of_nonpos (hlam_nn l) (hAx l).le
    have h1 : ∑ l, lam l * ((A *ᵥ x) l + b l) < 0 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ l₀)]
      exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg hl₀ (hAx l₀)) hsum_le
    have h2 : ∑ i, μ i * ((C *ᵥ x) i + d i) ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hμ_nn i) (hCx i)
    have hpair :
        (∑ l, lam l * ((A *ᵥ x) l + b l)) + ∑ i, μ i * ((C *ᵥ x) i + d i) =
          (Aᵀ *ᵥ lam + Cᵀ *ᵥ μ) ⬝ᵥ x + (lam ⬝ᵥ b + μ ⬝ᵥ d) := by
      have hl : ∑ l, lam l * ((A *ᵥ x) l + b l) = (Aᵀ *ᵥ lam) ⬝ᵥ x + lam ⬝ᵥ b := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        congr 1
        exact dotProduct_mulVec_eq A lam x
      have hi : ∑ i, μ i * ((C *ᵥ x) i + d i) = (Cᵀ *ᵥ μ) ⬝ᵥ x + μ ⬝ᵥ d := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        congr 1
        exact dotProduct_mulVec_eq C μ x
      rw [hl, hi, add_dotProduct]
      ring
    rw [hsum, zero_dotProduct, zero_add] at hpair
    linarith
  · intro hdual
    by_contra hprimal
    let A' : Matrix (m ⊕ Unit) (n ⊕ Unit) K := Matrix.of fun r j ↦
      match r, j with
      | .inl l, .inl k => A l k
      | .inl l, .inr () => b l
      | .inr (), .inl _ => 0
      | .inr (), .inr () => -1
    let C' : Matrix p (n ⊕ Unit) K := Matrix.of fun i j ↦
      match j with
      | .inl k => C i k
      | .inr () => d i
    have hhom_infeas : ¬ ∃ z : n ⊕ Unit → K,
        (∀ r, (A' *ᵥ z) r < 0) ∧ (∀ i, (C' *ᵥ z) i ≤ 0) := by
      rintro ⟨z, hzA, hzC⟩
      let t : K := z (.inr ())
      have ht_pos : 0 < t := by
        have hunit := hzA (.inr ())
        simp only [A', Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
          Matrix.of_apply, zero_mul, Finset.sum_const_zero, zero_add] at hunit
        linarith
      let x : n → K := fun k ↦ t⁻¹ * z (.inl k)
      refine hprimal ⟨x, fun l ↦ ?_, fun i ↦ ?_⟩
      · have hl := hzA (.inl l)
        simp only [A', Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
          Matrix.of_apply] at hl
        have hmul : t * ((A *ᵥ x) l + b l) = (∑ k : n, A l k * z (.inl k)) + b l * t := by
          simp only [x, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_add]
          congr 1
          · exact Finset.sum_congr rfl fun k _ ↦ by
              calc t * (A l k * (t⁻¹ * z (.inl k))) = (t * t⁻¹) * (A l k * z (.inl k)) := by ring
                _ = A l k * z (.inl k) := by rw [mul_inv_cancel₀ ht_pos.ne', one_mul]
          · ring
        nlinarith [hl]
      · have hi := hzC i
        simp only [C', Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
          Matrix.of_apply] at hi
        have hmul : t * ((C *ᵥ x) i + d i) = (∑ k : n, C i k * z (.inl k)) + d i * t := by
          simp only [x, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_add]
          congr 1
          · exact Finset.sum_congr rfl fun k _ ↦ by
              calc t * (C i k * (t⁻¹ * z (.inl k))) = (t * t⁻¹) * (C i k * z (.inl k)) := by ring
                _ = C i k * z (.inl k) := by rw [mul_inv_cancel₀ ht_pos.ne', one_mul]
          · ring
        have hnonpos : t * ((C *ᵥ x) i + d i) ≤ 0 := hmul ▸ hi
        exact nonpos_of_mul_nonpos_right hnonpos ht_pos
    obtain ⟨w, μ, hw_nn, hw_ne, hμ_nn, hsum⟩ :=
      exists_dual_of_not_exists_lt_zero_and_le_zero hhom_infeas
    let lam : m → K := fun l ↦ w (.inl l)
    let s : K := w (.inr ())
    have hs_nn : 0 ≤ s := hw_nn (.inr ())
    have hAC_eq : Aᵀ *ᵥ lam + Cᵀ *ᵥ μ = 0 := by
      ext k
      have hk := congrFun hsum (.inl k)
      simpa [A', C', lam, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Fintype.sum_sum_type] using hk
    have hbd_eq : lam ⬝ᵥ b + μ ⬝ᵥ d = s := by
      have hu := congrFun hsum (.inr ())
      simp only [A', C', Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
        Fintype.sum_sum_type, Fintype.sum_unique, Pi.add_apply, Pi.zero_apply] at hu
      change (∑ l : m, b l * lam l) + (-1 * s) + (∑ i : p, d i * μ i) = 0 at hu
      have hcomm1 : ∑ l : m, b l * lam l = lam ⬝ᵥ b :=
        Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
      have hcomm2 : ∑ i : p, d i * μ i = μ ⬝ᵥ d :=
        Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      linarith
    have hlam_ne : lam ≠ 0 := by
      intro hlam0
      have hs_pos : 0 < s := by
        rcases hs_nn.eq_or_lt with hs0 | hs_pos
        · exfalso
          apply hw_ne
          ext r
          rcases r with l | u
          · exact congrFun hlam0 l
          · cases u; exact hs0.symm
        · exact hs_pos
      obtain ⟨x₀, hx₀⟩ := hC_feas
      have hCx₀ : ∑ i, μ i * ((C *ᵥ x₀) i + d i) ≤ 0 :=
        Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hμ_nn i) (hx₀ i)
      have hC_eq : Cᵀ *ᵥ μ = 0 := by
        have hA0 : Aᵀ *ᵥ lam = 0 := by rw [hlam0, Matrix.mulVec_zero]
        simpa [hA0] using hAC_eq
      have hpair : ∑ i, μ i * ((C *ᵥ x₀) i + d i) = (Cᵀ *ᵥ μ) ⬝ᵥ x₀ + μ ⬝ᵥ d := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        congr 1
        exact dotProduct_mulVec_eq C μ x₀
      rw [hC_eq, zero_dotProduct, zero_add] at hpair
      have hμd : μ ⬝ᵥ d = s := by
        simpa [hlam0, dotProduct] using hbd_eq
      linarith
    exact hdual ⟨lam, μ, fun l ↦ hw_nn (.inl l), hlam_ne, hμ_nn, hAC_eq, hbd_eq ▸ hs_nn⟩

/-- **Affine Motzkin dual extraction**: if `C *ᵥ x₀ + d ≤ 0` is feasible and
`A *ᵥ x + b < 0`, `C *ᵥ x + d ≤ 0` has no solution, then there exist `lam ≥ 0` (`lam ≠ 0`) and
`μ ≥ 0` with `Aᵀ *ᵥ lam + Cᵀ *ᵥ μ = 0` and `0 ≤ lam ⬝ᵥ b + μ ⬝ᵥ d`. -/
theorem exists_dual_of_not_exists_add_lt_zero_and_le_zero
    {A : Matrix m n K} {b : m → K} {C : Matrix p n K} {d : p → K}
    (hC_feas : ∃ x₀ : n → K, ∀ i, (C *ᵥ x₀) i + d i ≤ 0)
    (h : ¬ ∃ x : n → K, (∀ l, (A *ᵥ x) l + b l < 0) ∧ (∀ i, (C *ᵥ x) i + d i ≤ 0)) :
    ∃ (lam : m → K) (μ : p → K),
      (∀ l, 0 ≤ lam l) ∧ lam ≠ 0 ∧ (∀ i, 0 ≤ μ i) ∧
      Aᵀ *ᵥ lam + Cᵀ *ᵥ μ = 0 ∧ 0 ≤ lam ⬝ᵥ b + μ ⬝ᵥ d :=
  not_not.mp ((exists_mulVec_add_lt_zero_and_le_zero_iff A b hC_feas).not.mp h)

end Affine

section InnerProduct

/-- **Homogeneous Motzkin alternative in a finite-dimensional real inner product space**:
if `L` and `I` are finite index sets and the system
`⟪a l, v⟫ < 0` (`l ∈ L`), `⟪c i, v⟫ ≤ 0` (`i ∈ I`) has no solution `v : H`, then there exist
`lam : L → ℝ` (`0 ≤ lam l`, `lam ≠ 0`) and `μ : I → ℝ` (`0 ≤ μ i`) such that
`∑ l, lam l • a l + ∑ i, μ i • c i = 0`. -/
theorem exists_nonneg_dual_sum_of_not_exists_inner_lt_zero_and_le_zero
    {H L I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [Fintype L] [Fintype I]
    {a : L → H} {c : I → H}
    (h : ¬ ∃ v : H, (∀ l, ⟪a l, v⟫_ℝ < 0) ∧ (∀ i, ⟪c i, v⟫_ℝ ≤ 0)) :
    ∃ (lam : L → ℝ) (μ : I → ℝ),
      (∀ l, 0 ≤ lam l) ∧ lam ≠ 0 ∧ (∀ i, 0 ≤ μ i) ∧
      ∑ l, lam l • a l + ∑ i, μ i • c i = 0 := by
  classical
  let onb := stdOrthonormalBasis ℝ H
  let A : Matrix L (Fin (Module.finrank ℝ H)) ℝ := Matrix.of fun l k ↦ onb.repr (a l) k
  let C : Matrix I (Fin (Module.finrank ℝ H)) ℝ := Matrix.of fun i k ↦ onb.repr (c i) k
  have hinner_A (l : L) (v : H) : (A *ᵥ (onb.repr v).ofLp) l = ⟪a l, v⟫_ℝ := by
    rw [← onb.repr.inner_map_map (a l) v, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [A, Matrix.mulVec, dotProduct, Matrix.of_apply, star_trivial]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hinner_C (i : I) (v : H) : (C *ᵥ (onb.repr v).ofLp) i = ⟪c i, v⟫_ℝ := by
    rw [← onb.repr.inner_map_map (c i) v, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [C, Matrix.mulVec, dotProduct, Matrix.of_apply, star_trivial]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hmat : ¬ ∃ x : Fin (Module.finrank ℝ H) → ℝ,
      (∀ l, (A *ᵥ x) l < 0) ∧ (∀ i, (C *ᵥ x) i ≤ 0) := by
    rintro ⟨x, hxA, hxC⟩
    let v : H := onb.repr.symm (WithLp.toLp 2 x)
    have hvx : (onb.repr v).ofLp = x := by simp [v]
    refine h ⟨v, fun l ↦ ?_, fun i ↦ ?_⟩
    · have hl := hxA l
      rwa [← hvx, hinner_A l v] at hl
    · have hi := hxC i
      rwa [← hvx, hinner_C i v] at hi
  obtain ⟨lam, μ, hlam_nn, hlam_ne, hμ_nn, hsum⟩ :=
    exists_dual_of_not_exists_lt_zero_and_le_zero hmat
  refine ⟨lam, μ, hlam_nn, hlam_ne, hμ_nn, ?_⟩
  apply onb.repr.injective
  rw [map_zero, map_add, map_sum, map_sum]
  ext k
  have hk := congrFun hsum k
  simpa [A, C, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm] using hk

/-- **Inhomogeneous Motzkin alternative in a finite-dimensional real inner product space**:
if `L` and `I` are finite index sets, there exists `v₀ : H` with `⟪c i, v₀⟫ + β i ≤ 0` for all `i`,
and the system `⟪a l, v⟫ + α l < 0`, `⟪c i, v⟫ + β i ≤ 0` has no solution `v : H`, then there exist
`lam : L → ℝ` (`0 ≤ lam l`, `lam ≠ 0`) and `μ : I → ℝ` (`0 ≤ μ i`) such that
`∑ l, lam l • a l + ∑ i, μ i • c i = 0` and `0 ≤ ∑ l, lam l * α l + ∑ i, μ i * β i`. -/
theorem exists_nonneg_dual_sum_of_not_exists_inner_add_lt_zero_and_le_zero
    {H L I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [Fintype L] [Fintype I]
    {a : L → H} {α : L → ℝ} {c : I → H} {β : I → ℝ}
    (hC_feas : ∃ v₀ : H, ∀ i, ⟪c i, v₀⟫_ℝ + β i ≤ 0)
    (h : ¬ ∃ v : H, (∀ l, ⟪a l, v⟫_ℝ + α l < 0) ∧ (∀ i, ⟪c i, v⟫_ℝ + β i ≤ 0)) :
    ∃ (lam : L → ℝ) (μ : I → ℝ),
      (∀ l, 0 ≤ lam l) ∧ lam ≠ 0 ∧ (∀ i, 0 ≤ μ i) ∧
      ∑ l, lam l • a l + ∑ i, μ i • c i = 0 ∧
      0 ≤ ∑ l, lam l * α l + ∑ i, μ i * β i := by
  classical
  let onb := stdOrthonormalBasis ℝ H
  let A : Matrix L (Fin (Module.finrank ℝ H)) ℝ := Matrix.of fun l k ↦ onb.repr (a l) k
  let C : Matrix I (Fin (Module.finrank ℝ H)) ℝ := Matrix.of fun i k ↦ onb.repr (c i) k
  have hinner_A (l : L) (v : H) : (A *ᵥ (onb.repr v).ofLp) l = ⟪a l, v⟫_ℝ := by
    rw [← onb.repr.inner_map_map (a l) v, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [A, Matrix.mulVec, dotProduct, Matrix.of_apply, star_trivial]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hinner_C (i : I) (v : H) : (C *ᵥ (onb.repr v).ofLp) i = ⟪c i, v⟫_ℝ := by
    rw [← onb.repr.inner_map_map (c i) v, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [C, Matrix.mulVec, dotProduct, Matrix.of_apply, star_trivial]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hC_mat : ∃ x₀ : Fin (Module.finrank ℝ H) → ℝ, ∀ i, (C *ᵥ x₀) i + β i ≤ 0 := by
    obtain ⟨v₀, hv₀⟩ := hC_feas
    exact ⟨(onb.repr v₀).ofLp, fun i ↦ (hinner_C i v₀).symm ▸ hv₀ i⟩
  have hmat : ¬ ∃ x : Fin (Module.finrank ℝ H) → ℝ,
      (∀ l, (A *ᵥ x) l + α l < 0) ∧ (∀ i, (C *ᵥ x) i + β i ≤ 0) := by
    rintro ⟨x, hxA, hxC⟩
    let v : H := onb.repr.symm (WithLp.toLp 2 x)
    have hvx : (onb.repr v).ofLp = x := by simp [v]
    refine h ⟨v, fun l ↦ ?_, fun i ↦ ?_⟩
    · have hl := hxA l
      rwa [← hvx, hinner_A l v] at hl
    · have hi := hxC i
      rwa [← hvx, hinner_C i v] at hi
  obtain ⟨lam, μ, hlam_nn, hlam_ne, hμ_nn, hsum, hrhs⟩ :=
    exists_dual_of_not_exists_add_lt_zero_and_le_zero hC_mat hmat
  refine ⟨lam, μ, hlam_nn, hlam_ne, hμ_nn, ?_, hrhs⟩
  apply onb.repr.injective
  rw [map_zero, map_add, map_sum, map_sum]
  ext k
  have hk := congrFun hsum k
  simpa [A, C, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm] using hk

end InnerProduct

section Witnesses

/-- Concrete `Fin 2` homogeneous Motzkin witness: primal infeasibility of `x₁ + x₂ < 0` with
`-x₁ ≤ 0, -x₂ ≤ 0` and dual certificate `λ = (1)`, `μ = (1, 1)`. -/
theorem exists_homogeneous_motzkin_witness_fin2 :
    let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then -1 else 0
    (¬ ∃ x : Fin 2 → ℝ, (∀ l, (A *ᵥ x) l < 0) ∧ (∀ i, (C *ᵥ x) i ≤ 0)) ∧
    ∃ (lam : Fin 1 → ℝ) (μ : Fin 2 → ℝ),
      (∀ l, 0 ≤ lam l) ∧ lam ≠ 0 ∧ (∀ i, 0 ≤ μ i) ∧ Aᵀ *ᵥ lam + Cᵀ *ᵥ μ = 0 := by
  intro A C
  have hinfeas : ¬ ∃ x : Fin 2 → ℝ, (∀ l, (A *ᵥ x) l < 0) ∧ (∀ i, (C *ᵥ x) i ≤ 0) := by
    rintro ⟨x, hxA, hxC⟩
    have hA0 := hxA 0
    have hC0 := hxC 0
    have hC1 := hxC 1
    simp only [A, C, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_two,
      Fin.isValue] at hA0 hC0 hC1
    norm_num at hC0 hC1
    linarith
  exact ⟨hinfeas, exists_dual_of_not_exists_lt_zero_and_le_zero hinfeas⟩

/-- Sharpness witness for the affine Motzkin alternative: without the `∃ x₀, C *ᵥ x₀ + d ≤ 0`
feasibility assumption, the primal system can be infeasible (`0 * x + 1 ≤ 0`) while no dual
certificate with `lam ≠ 0` exists (`A = (1)`, `b = (0)`, `C = (0)`, `d = (1)` forces `λ = 0`). -/
theorem exists_affine_motzkin_sharpness_witness :
    let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let b : Fin 1 → ℝ := fun _ ↦ 0
    let C : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 0
    let d : Fin 1 → ℝ := fun _ ↦ 1
    (¬ ∃ x : Fin 1 → ℝ, (∀ l, (A *ᵥ x) l + b l < 0) ∧ (∀ i, (C *ᵥ x) i + d i ≤ 0)) ∧
    (¬ ∃ x₀ : Fin 1 → ℝ, ∀ i, (C *ᵥ x₀) i + d i ≤ 0) ∧
    (¬ ∃ (lam : Fin 1 → ℝ) (μ : Fin 1 → ℝ),
      (∀ l, 0 ≤ lam l) ∧ lam ≠ 0 ∧ (∀ i, 0 ≤ μ i) ∧
      Aᵀ *ᵥ lam + Cᵀ *ᵥ μ = 0 ∧ 0 ≤ lam ⬝ᵥ b + μ ⬝ᵥ d) := by
  intro A b C d
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨x, _, hxC⟩
    have h0 := hxC 0
    simp only [C, d, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_one,
      zero_mul, zero_add] at h0
    norm_num at h0
  · rintro ⟨x₀, hx₀⟩
    have h0 := hx₀ 0
    simp only [C, d, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_one,
      zero_mul, zero_add] at h0
    norm_num at h0
  · rintro ⟨lam, μ, -, hlam_ne, -, hsum, -⟩
    have h0 := congrFun hsum 0
    simp only [A, C, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
      Fin.sum_univ_one, Pi.add_apply, Pi.zero_apply, one_mul, zero_mul, add_zero] at h0
    exact hlam_ne (funext fun l ↦ by fin_cases l; exact h0)

end Witnesses

end LinearProgramming
