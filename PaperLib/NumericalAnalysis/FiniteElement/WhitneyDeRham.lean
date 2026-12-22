module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Dimensional Whitney Mixed Finite Element De Rham Complex and Discrete Hodge Laplacian

Paper-independent matrix and algebraic foundations for the lowest-order 1D Whitney de Rham
pair $\mathrm{dg}\mathbf{P}_0 \times \mathbf{P}_1$ on a uniform mesh of $M$ subintervals of
step size $h$: mass matrices $\mathbf{M}_{\mathcal{V}}$ and $\mathbf{M}_{\mathcal{Q}}$,
oriented incidence matrix $\delta$, strong derivative matrix $\mathbf{D}$, cumulative right
inverse $\mathbf{L}_1$ of $\delta$, discrete Hodge Laplacian
$\mathbf{L} = \delta \mathbf{M}_{\mathcal{V}}^{-1} \delta^\top$, discrete Poincaré and inf-sup
inequalities, and discrete Abel summation by parts.

## Main declarations

* `FiniteElement.WhitneyDeRham.massVMatrix`, `FiniteElement.WhitneyDeRham.massQMatrix`,
  `FiniteElement.WhitneyDeRham.incidenceMatrix`, `FiniteElement.WhitneyDeRham.derivMatrix`,
  `FiniteElement.WhitneyDeRham.lowerCumSum`, `FiniteElement.WhitneyDeRham.hodgeLaplacian`:
  canonical finite element matrices for the 1D $\mathrm{dg}\mathbf{P}_0 \times \mathbf{P}_1$ pair.
* `FiniteElement.WhitneyDeRham.massQMatrix_mul_derivMatrix`:
  exact factorization $\mathbf{M}_{\mathcal{Q}} \mathbf{D} = \delta$.
* `FiniteElement.WhitneyDeRham.incidenceMatrix_mul_lowerCumSum`:
  exact right-inverse identity $\delta \mathbf{L}_1 = \mathbf{I}_M$.
* `FiniteElement.WhitneyDeRham.massVMatrix_posDef`,
  `FiniteElement.WhitneyDeRham.massVMatrix_inv_quad_ge`:
  symmetric positive definiteness and spectral quadratic bounds for $\mathbf{M}_{\mathcal{V}}$.
* `FiniteElement.WhitneyDeRham.hodgeLaplacian_posDef`,
  `FiniteElement.WhitneyDeRham.hodgeLaplacian_schur_solve`:
  symmetric positive definiteness and mixed Schur complement solve for $\mathbf{L}$.
* `FiniteElement.WhitneyDeRham.discrete_poincare_1d`,
  `FiniteElement.WhitneyDeRham.discrete_poincare_ineq`:
  mesh-independent discrete Poincaré inequality
  $\hat{u}^\top \mathbf{M}_{\mathcal{Q}} \hat{u} \le C_p \hat{u}^\top \mathbf{L} \hat{u}$ with
  $C_p = \frac{M+1}{2M}(Mh)^2$.
* `FiniteElement.WhitneyDeRham.discrete_inf_sup_1d`:
  explicit discrete inf-sup stability for $\delta$ with zero left boundary condition.
* `FiniteElement.WhitneyDeRham.abel_summation_p0_p1`:
  discrete Abel summation-by-parts identity pairing cell values and nodal differences.

## References

* Brooks Kinch, Xiaozhe Hu, Yilong Huang, Martine Dyring Hansen, Sunniva Meltzer, et al., *A
  Hybridizable Neural Time Integrator for Stable Autoregressive Forecasting*, arXiv:2604.21101
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace FiniteElement.WhitneyDeRham

open Matrix Finset
open scoped BigOperators

private lemma sum_eq_add_of_pair {ι : Type*} [Fintype ι] (a b : ι) (hab : a ≠ b)
    (f : ι → ℝ) (h0 : ∀ x, x ≠ a → x ≠ b → f x = 0) :
    ∑ x : ι, f x = f a + f b := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset ι)) (fun x _ hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    exact h0 x hx.1 hx.2), Finset.sum_pair hab]

private lemma sum_eq_add_of_triple {ι : Type*} [Fintype ι] (a b c : ι)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (f : ι → ℝ) (h0 : ∀ x, x ≠ a → x ≠ b → x ≠ c → f x = 0) :
    ∑ x : ι, f x = f a + f b + f c := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ ({a, b, c} : Finset ι)) (fun x _ hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    exact h0 x hx.1 hx.2.1 hx.2.2)]
  rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, add_assoc]

private lemma sum_mul_sq_le_sq_mul_sq {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    (∑ i ∈ s, f i * g i) ^ 2 ≤ (∑ i ∈ s, f i ^ 2) * ∑ i ∈ s, g i ^ 2 := by
  have h0 : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i * g j - f j * g i) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp : ∑ i ∈ s, ∑ j ∈ s, (f i * g j - f j * g i) ^ 2 =
      ∑ i ∈ s, ∑ j ∈ s,
        (f i ^ 2 * g j ^ 2 + f j ^ 2 * g i ^ 2 - 2 * ((f i * g i) * (f j * g j))) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hexp] at h0
  simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at h0
  set A := ∑ i ∈ s, f i ^ 2
  set B := ∑ i ∈ s, g i ^ 2
  set C := ∑ i ∈ s, f i * g i
  have hB : ∑ x ∈ s, A * g x ^ 2 = A * B := by rw [← Finset.mul_sum]
  rw [hB] at h0
  nlinarith

private lemma sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have h := sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) f
  simpa using h

private lemma two_mul_sum_range_succ (n : ℕ) :
    2 * ∑ i ∈ Finset.range n, (i + 1) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    linarith

private lemma two_mul_sum_range (n : ℕ) :
    2 * ∑ i ∈ Finset.range (n + 1), i = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    linarith

/-! ### Elementary 1D Mixed Finite Element Matrices -/

/-- Tridiagonal $\mathbf{P}_1$ nodal mass matrix $\mathbf{M}_{\mathcal{V}}$ of size
`(M + 1) × (M + 1)` on a uniform grid of mesh size `h`, assembled from local cell mass
matrices $\frac{h}{6}\begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$ over $M$ subintervals. -/
def massVMatrix (M : ℕ) (h : ℝ) : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ :=
  Matrix.of fun r c ↦
    (if r = c then
      (if (r : ℕ) = 0 then 0 else h / 3) + (if (r : ℕ) = M then 0 else h / 3)
    else 0) +
    (if (r : ℕ) + 1 = (c : ℕ) then h / 6 else 0) +
    (if (c : ℕ) + 1 = (r : ℕ) then h / 6 else 0)

@[simp]
theorem massVMatrix_apply (M : ℕ) (h : ℝ) (r c : Fin (M + 1)) :
    massVMatrix M h r c =
      (if r = c then
        (if (r : ℕ) = 0 then 0 else h / 3) + (if (r : ℕ) = M then 0 else h / 3)
      else 0) +
      (if (r : ℕ) + 1 = (c : ℕ) then h / 6 else 0) +
      (if (c : ℕ) + 1 = (r : ℕ) then h / 6 else 0) := rfl

/-- Explicit tridiagonal entry formula for `massVMatrix` when `0 < M`. -/
theorem massVMatrix_apply_of_pos {M : ℕ} (hM : 0 < M) (h : ℝ) (r c : Fin (M + 1)) :
    massVMatrix M h r c =
      if r = c then
        if (r : ℕ) = 0 ∨ (r : ℕ) = M then h / 3 else 2 * h / 3
      else if (r : ℕ) + 1 = (c : ℕ) ∨ (c : ℕ) + 1 = (r : ℕ) then
        h / 6
      else 0 := by
  simp only [massVMatrix, of_apply]
  by_cases hrc : r = c
  · subst hrc
    have hlt : ¬ ((r : ℕ) + 1 = (r : ℕ)) := by omega
    simp only [↓reduceIte, hlt, add_zero]
    split_ifs <;> first | exact False.elim (by omega) | ring
  · have hval : (r : ℕ) ≠ (c : ℕ) := fun h0 ↦ hrc (Fin.ext h0)
    simp only [hrc, ↓reduceIte, zero_add]
    split_ifs <;> first | exact False.elim (by omega) | ring

/-- Piecewise constant $\mathrm{dg}\mathbf{P}_0$ cell mass matrix
$\mathbf{M}_{\mathcal{Q}} = h \mathbf{I}_M$. -/
def massQMatrix (M : ℕ) (h : ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  h • (1 : Matrix (Fin M) (Fin M) ℝ)

@[simp]
theorem massQMatrix_apply (M : ℕ) (h : ℝ) (a c : Fin M) :
    massQMatrix M h a c = if a = c then h else 0 := by
  simp [massQMatrix, Matrix.one_apply]

/-- Oriented 1D cell-boundary incidence matrix $\delta \in \mathbb{R}^{M \times (M + 1)}$
mapping nodal values to cell differences `J_{a+1} - J_a`. -/
def incidenceMatrix (M : ℕ) : Matrix (Fin M) (Fin (M + 1)) ℝ :=
  Matrix.of fun a c ↦
    if (c : ℕ) = (a : ℕ) + 1 then 1
    else if (c : ℕ) = (a : ℕ) then -1
    else 0

@[simp]
theorem incidenceMatrix_apply (M : ℕ) (a : Fin M) (c : Fin (M + 1)) :
    incidenceMatrix M a c =
      if (c : ℕ) = (a : ℕ) + 1 then 1
      else if (c : ℕ) = (a : ℕ) then -1
      else 0 := rfl

/-- Piecewise linear derivative matrix $\mathbf{D} \in \mathbb{R}^{M \times (M + 1)}$ with
entries `± 1 / h`. -/
def derivMatrix (M : ℕ) (h : ℝ) : Matrix (Fin M) (Fin (M + 1)) ℝ :=
  Matrix.of fun a c ↦
    if (c : ℕ) = (a : ℕ) + 1 then 1 / h
    else if (c : ℕ) = (a : ℕ) then -1 / h
    else 0

@[simp]
theorem derivMatrix_apply (M : ℕ) (h : ℝ) (a : Fin M) (c : Fin (M + 1)) :
    derivMatrix M h a c =
      if (c : ℕ) = (a : ℕ) + 1 then 1 / h
      else if (c : ℕ) = (a : ℕ) then -1 / h
      else 0 := rfl

/-- Strictly lower-triangular cumulative sum matrix $\mathbf{L}_1 \in \mathbb{R}^{(M + 1) \times M}$
with `(L_1)_{r, c} = 1` for `c < r` and `0` otherwise. -/
def lowerCumSum (M : ℕ) : Matrix (Fin (M + 1)) (Fin M) ℝ :=
  Matrix.of fun r c ↦ if (c : ℕ) < (r : ℕ) then 1 else 0

@[simp]
theorem lowerCumSum_apply (M : ℕ) (r : Fin (M + 1)) (c : Fin M) :
    lowerCumSum M r c = if (c : ℕ) < (r : ℕ) then 1 else 0 := rfl

/-- Discrete Hodge Laplacian $\mathbf{L} = \delta \mathbf{M}_{\mathcal{V}}^{-1} \delta^\top$
on cell variables $\mathbb{R}^M$. -/
def hodgeLaplacian (M : ℕ) (h : ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  incidenceMatrix M * (massVMatrix M h)⁻¹ * (incidenceMatrix M)ᵀ

theorem hodgeLaplacian_def (M : ℕ) (h : ℝ) :
    hodgeLaplacian M h = incidenceMatrix M * (massVMatrix M h)⁻¹ * (incidenceMatrix M)ᵀ := rfl

/-- Exact matrix factorization $\mathbf{M}_{\mathcal{Q}} \mathbf{D} = \delta$ for `h ≠ 0`. -/
theorem massQMatrix_mul_derivMatrix (M : ℕ) {h : ℝ} (hh : h ≠ 0) :
    massQMatrix M h * derivMatrix M h = incidenceMatrix M := by
  ext a c
  simp only [massQMatrix, derivMatrix, incidenceMatrix, Matrix.smul_mul, Matrix.one_mul,
    Matrix.smul_apply, of_apply, smul_eq_mul]
  split_ifs
  · field_simp [hh]
  · field_simp [hh]
  · simp

/-- Right-inverse property $\delta \mathbf{L}_1 = \mathbf{I}_M$. -/
theorem incidenceMatrix_mul_lowerCumSum (M : ℕ) :
    incidenceMatrix M * lowerCumSum M = 1 := by
  ext a c
  simp only [Matrix.mul_apply, incidenceMatrix, lowerCumSum, of_apply, Matrix.one_apply]
  rw [sum_eq_add_of_pair ⟨(a : ℕ) + 1, by omega⟩ ⟨(a : ℕ), by omega⟩ (by simp [Fin.ext_iff])]
  · have hne : (a : ℕ) ≠ (a : ℕ) + 1 := by omega
    simp only [hne, ↓reduceIte]
    by_cases hac : a = c
    · subst hac; simp
    · by_cases hlt : (c : ℕ) < (a : ℕ)
      · have hlt2 : (c : ℕ) < (a : ℕ) + 1 := by omega
        simp [hac, hlt, hlt2]
      · have hge : ¬ (c : ℕ) < (a : ℕ) + 1 := by omega
        simp [hac, hlt, hge]
  · intro x hx1 hx2
    have hne1 : (x : ℕ) ≠ (a : ℕ) + 1 := fun h0 ↦ hx1 (Fin.ext h0)
    have hne2 : (x : ℕ) ≠ (a : ℕ) := fun h0 ↦ hx2 (Fin.ext h0)
    simp [hne1, hne2]

/-! ### Properties of `massVMatrix` -/

/-- Symmetry of the $\mathbf{P}_1$ nodal mass matrix `massVMatrix`. -/
theorem massVMatrix_isSymm (M : ℕ) (h : ℝ) : (massVMatrix M h).IsSymm := by
  ext r c
  simp only [transpose_apply, massVMatrix, of_apply]
  by_cases hrc : r = c
  · subst hrc; simp
  · have hcr : c ≠ r := Ne.symm hrc
    simp only [hrc, hcr, ↓reduceIte, add_comm, add_left_comm]

/-- Cell-by-cell bilinear form identity for `massVMatrix`:
`v^T M_V w = ∑_{k=0}^{M-1} ((h/3)v_k w_k + (h/6)v_k w_{k+1} +`
`(h/6)v_{k+1} w_k + (h/3)v_{k+1} w_{k+1})`. -/
theorem massVMatrix_bilinear_eq (M : ℕ) (h : ℝ) (v w : Fin (M + 1) → ℝ) :
    dotProduct v (massVMatrix M h *ᵥ w) =
      ∑ k : Fin M, ((h / 3) * (v k.castSucc * w k.castSucc) +
        (h / 6) * (v k.castSucc * w k.succ) +
        (h / 6) * (v k.succ * w k.castSucc) +
        (h / 3) * (v k.succ * w k.succ)) := by
  simp only [dotProduct, mulVec, massVMatrix, of_apply]
  have hrow : ∀ r : Fin (M + 1),
      v r * ∑ c : Fin (M + 1),
        ((if r = c then
            (if (r : ℕ) = 0 then 0 else h / 3) + (if (r : ℕ) = M then 0 else h / 3)
          else 0) +
          (if (r : ℕ) + 1 = (c : ℕ) then h / 6 else 0) +
          (if (c : ℕ) + 1 = (r : ℕ) then h / 6 else 0)) * w c =
        (if (r : ℕ) = 0 then 0 else (h / 3) * (v r * w r)) +
        (if (r : ℕ) = M then 0 else (h / 3) * (v r * w r)) +
        (if hrM : (r : ℕ) = M then 0 else (h / 6) * (v r * w ⟨(r : ℕ) + 1, by omega⟩)) +
        (if hr0 : (r : ℕ) = 0 then 0 else (h / 6) * (v r * w ⟨(r : ℕ) - 1, by omega⟩)) := by
    intro r
    have hr_le : (r : ℕ) ≤ M := Nat.le_of_lt_succ r.isLt
    simp only [add_mul, Finset.sum_add_distrib]
    have s1 : ∑ c : Fin (M + 1),
        (if r = c then
          (if (r : ℕ) = 0 then 0 else h / 3) + (if (r : ℕ) = M then 0 else h / 3)
        else 0) * w c =
        ((if (r : ℕ) = 0 then 0 else h / 3) + (if (r : ℕ) = M then 0 else h / 3)) * w r := by
      rw [Finset.sum_eq_single r]
      · simp
      · intro c _ hcr; simp [hcr.symm]
      · intro hmem; exact absurd (Finset.mem_univ r) hmem
    have s2 : ∑ c : Fin (M + 1), (if (r : ℕ) + 1 = (c : ℕ) then h / 6 else 0) * w c =
        if hrM : (r : ℕ) = M then 0 else (h / 6) * w ⟨(r : ℕ) + 1, by omega⟩ := by
      by_cases hrM : (r : ℕ) = M
      · simp only [hrM, ↓reduceDIte]
        exact Finset.sum_eq_zero fun c _ ↦ by
          have hne : ¬ (M + 1 = (c : ℕ)) := by omega
          simp [hne]
      · simp only [hrM, ↓reduceDIte]
        rw [Finset.sum_eq_single ⟨(r : ℕ) + 1, by omega⟩]
        · simp
        · intro c _ hc
          have hne : ¬ ((r : ℕ) + 1 = (c : ℕ)) := fun h0 ↦ hc (Fin.ext h0.symm)
          simp [hne]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have s3 : ∑ c : Fin (M + 1), (if (c : ℕ) + 1 = (r : ℕ) then h / 6 else 0) * w c =
        if hr0 : (r : ℕ) = 0 then 0 else (h / 6) * w ⟨(r : ℕ) - 1, by omega⟩ := by
      by_cases hr0 : (r : ℕ) = 0
      · simp only [hr0, ↓reduceDIte]
        exact Finset.sum_eq_zero fun c _ ↦ by simp
      · simp only [hr0, ↓reduceDIte]
        rw [Finset.sum_eq_single ⟨(r : ℕ) - 1, by omega⟩]
        · have hsub : (r : ℕ) - 1 + 1 = (r : ℕ) := by omega
          simp [hsub]
        · intro c _ hc
          have hcval : (c : ℕ) ≠ (r : ℕ) - 1 := fun h0 ↦ hc (Fin.ext h0)
          have hne : ¬ ((c : ℕ) + 1 = (r : ℕ)) := by omega
          simp [hne]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [s1, s2, s3]
    split_ifs <;> ring
  simp_rw [hrow, Finset.sum_add_distrib]
  have t1 : ∑ r : Fin (M + 1), (if (r : ℕ) = 0 then 0 else (h / 3) * (v r * w r)) =
      ∑ k : Fin M, (h / 3) * (v k.succ * w k.succ) := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, ↓reduceIte, zero_add, Fin.val_succ]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : ¬ ((k : ℕ) + 1 = 0) := by omega
    simp only [hk, ↓reduceIte]
  have t2 : ∑ r : Fin (M + 1), (if (r : ℕ) = M then 0 else (h / 3) * (v r * w r)) =
      ∑ k : Fin M, (h / 3) * (v k.castSucc * w k.castSucc) := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_last, ↓reduceIte, add_zero, Fin.val_castSucc]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : (k : ℕ) ≠ M := Nat.ne_of_lt k.isLt
    simp only [hk, ↓reduceIte]
  have t3 : ∑ r : Fin (M + 1),
      (if hrM : (r : ℕ) = M then 0 else (h / 6) * (v r * w ⟨(r : ℕ) + 1, by omega⟩)) =
      ∑ k : Fin M, (h / 6) * (v k.castSucc * w k.succ) := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_last, ↓reduceDIte, add_zero, Fin.val_castSucc]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : (k : ℕ) ≠ M := Nat.ne_of_lt k.isLt
    simp only [hk, ↓reduceDIte]
    rfl
  have t4 : ∑ r : Fin (M + 1),
      (if hr0 : (r : ℕ) = 0 then 0 else (h / 6) * (v r * w ⟨(r : ℕ) - 1, by omega⟩)) =
      ∑ k : Fin M, (h / 6) * (v k.succ * w k.castSucc) := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, ↓reduceDIte, zero_add, Fin.val_succ, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : ¬ ((k : ℕ) + 1 = 0) := by omega
    simp only [hk, ↓reduceDIte]
    rfl
  rw [t1, t2, t3, t4]
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Quadratic form expansion for `massVMatrix`:
`v^T M_V v = (h / 6) * ∑_{k=0}^{M-1} (v_k^2 + v_{k+1}^2 + (v_k + v_{k+1})^2)`. -/
theorem massVMatrix_quad_eq (M : ℕ) (h : ℝ) (v : Fin (M + 1) → ℝ) :
    dotProduct v (massVMatrix M h *ᵥ v) =
      (h / 6) * ∑ k : Fin M, (v k.castSucc ^ 2 + v k.succ ^ 2 + (v k.castSucc + v k.succ) ^ 2) := by
  rw [massVMatrix_bilinear_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Symmetric positive definiteness of `massVMatrix` for `0 < M` and `0 < h`. -/
theorem massVMatrix_posDef {M : ℕ} (hM : 0 < M) {h : ℝ} (hh : 0 < h) :
    (massVMatrix M h).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨massVMatrix_isSymm M h, fun v hv ↦ ?_⟩
  simp only [star_trivial]
  rw [massVMatrix_quad_eq]
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv
  have hcell : ∃ k₀ : Fin M,
      0 < v k₀.castSucc ^ 2 + v k₀.succ ^ 2 + (v k₀.castSucc + v k₀.succ) ^ 2 := by
    by_cases hjM : (j₀ : ℕ) < M
    · refine ⟨⟨j₀, hjM⟩, ?_⟩
      have hpos : 0 < v (⟨j₀, hjM⟩ : Fin M).castSucc ^ 2 := sq_pos_of_ne_zero hj₀
      positivity
    · have hjpos : 0 < (j₀ : ℕ) := by omega
      have hlt : (j₀ : ℕ) - 1 < M := by omega
      refine ⟨⟨(j₀ : ℕ) - 1, hlt⟩, ?_⟩
      have heq : (⟨(j₀ : ℕ) - 1, hlt⟩ : Fin M).succ = j₀ := Fin.ext (Nat.sub_add_cancel hjpos)
      have hpos : 0 < v (⟨(j₀ : ℕ) - 1, hlt⟩ : Fin M).succ ^ 2 := by
        rw [heq]; exact sq_pos_of_ne_zero hj₀
      positivity
  rcases hcell with ⟨k₀, hk₀⟩
  have hsum_pos :
      0 < ∑ k : Fin M, (v k.castSucc ^ 2 + v k.succ ^ 2 + (v k.castSucc + v k.succ) ^ 2) :=
    Finset.sum_pos' (fun k _ ↦ by positivity) ⟨k₀, Finset.mem_univ k₀, hk₀⟩
  positivity

/-- Upper quadratic bound `v^T M_V v ≤ h ∑ v_j^2` for `0 ≤ h`. -/
theorem massVMatrix_quad_le (M : ℕ) {h : ℝ} (hh : 0 ≤ h) (v : Fin (M + 1) → ℝ) :
    dotProduct v (massVMatrix M h *ᵥ v) ≤ h * ∑ j : Fin (M + 1), v j ^ 2 := by
  rw [massVMatrix_quad_eq]
  have hcell_le : ∀ k : Fin M,
      v k.castSucc ^ 2 + v k.succ ^ 2 + (v k.castSucc + v k.succ) ^ 2 ≤
        3 * (v k.castSucc ^ 2 + v k.succ ^ 2) := by
    intro k; linarith [sq_nonneg (v k.castSucc - v k.succ)]
  have hcast_le : ∑ k : Fin M, v k.castSucc ^ 2 ≤ ∑ j : Fin (M + 1), v j ^ 2 := by
    linarith [Fin.sum_univ_castSucc (fun j ↦ v j ^ 2), sq_nonneg (v (Fin.last M))]
  have hsucc_le : ∑ k : Fin M, v k.succ ^ 2 ≤ ∑ j : Fin (M + 1), v j ^ 2 := by
    linarith [Fin.sum_univ_succ (fun j ↦ v j ^ 2), sq_nonneg (v 0)]
  have hsum_le :
      ∑ k : Fin M, (v k.castSucc ^ 2 + v k.succ ^ 2 + (v k.castSucc + v k.succ) ^ 2) ≤
        6 * ∑ j : Fin (M + 1), v j ^ 2 := by
    calc ∑ k : Fin M, (v k.castSucc ^ 2 + v k.succ ^ 2 + (v k.castSucc + v k.succ) ^ 2)
        ≤ ∑ k : Fin M, 3 * (v k.castSucc ^ 2 + v k.succ ^ 2) :=
          Finset.sum_le_sum fun k _ ↦ hcell_le k
      _ = 3 * ((∑ k : Fin M, v k.castSucc ^ 2) + (∑ k : Fin M, v k.succ ^ 2)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ 3 * ((∑ j : Fin (M + 1), v j ^ 2) + (∑ j : Fin (M + 1), v j ^ 2)) := by
          linarith
      _ = 6 * ∑ j : Fin (M + 1), v j ^ 2 := by ring
  calc (h / 6) * ∑ k : Fin M, (v k.castSucc ^ 2 + v k.succ ^ 2 + (v k.castSucc + v k.succ) ^ 2)
      ≤ (h / 6) * (6 * ∑ j : Fin (M + 1), v j ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = h * ∑ j : Fin (M + 1), v j ^ 2 := by ring

/-- Lower quadratic bound `h⁻¹ ∑ w_j^2 ≤ w^T M_V⁻¹ w` for `0 < M` and `0 < h` by completing the
square on `0 ≤ (z - h⁻¹ • w)^T M_V (z - h⁻¹ • w)` where `z = M_V⁻¹ w`. -/
theorem massVMatrix_inv_quad_ge {M : ℕ} (hM : 0 < M) {h : ℝ} (hh : 0 < h)
    (w : Fin (M + 1) → ℝ) :
    h⁻¹ * ∑ j : Fin (M + 1), w j ^ 2 ≤ dotProduct w ((massVMatrix M h)⁻¹ *ᵥ w) := by
  have hpd := massVMatrix_posDef hM hh
  have hsym := massVMatrix_isSymm M h
  have hdet : IsUnit (massVMatrix M h).det := (Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit
  set z : Fin (M + 1) → ℝ := (massVMatrix M h)⁻¹ *ᵥ w
  have hMz : massVMatrix M h *ᵥ z = w := by
    simp [z, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet]
  have hquad_nn : ∀ u : Fin (M + 1) → ℝ, 0 ≤ dotProduct u (massVMatrix M h *ᵥ u) := by
    intro u
    by_cases hu : u = 0
    · simp [hu]
    · exact le_of_lt (by simpa [star_trivial] using hpd.dotProduct_mulVec_pos hu)
  have hu_nn := hquad_nn (z - h⁻¹ • w)
  have hMw_le : dotProduct w (massVMatrix M h *ᵥ w) ≤ h * ∑ j : Fin (M + 1), w j ^ 2 :=
    massVMatrix_quad_le M hh.le w
  have hzMw : dotProduct z (massVMatrix M h *ᵥ w) = ∑ j : Fin (M + 1), w j ^ 2 := by
    have h1 : dotProduct z (massVMatrix M h *ᵥ w) = dotProduct (z ᵥ* massVMatrix M h) w :=
      dotProduct_mulVec z (massVMatrix M h) w
    rw [h1, ← mulVec_transpose, hsym.eq, hMz]
    simp [dotProduct, sq]
  have hwMz : dotProduct w (massVMatrix M h *ᵥ z) = ∑ j : Fin (M + 1), w j ^ 2 := by
    rw [hMz]
    simp [dotProduct, sq]
  have hzMz : dotProduct z (massVMatrix M h *ᵥ z) = dotProduct w z := by
    rw [hMz, dotProduct_comm]
  have hsub_mul : massVMatrix M h *ᵥ (z - h⁻¹ • w) =
      massVMatrix M h *ᵥ z - h⁻¹ • (massVMatrix M h *ᵥ w) := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul]
  have hexp : dotProduct (z - h⁻¹ • w) (massVMatrix M h *ᵥ (z - h⁻¹ • w)) =
      dotProduct z (massVMatrix M h *ᵥ z) -
      h⁻¹ * dotProduct w (massVMatrix M h *ᵥ z) -
      h⁻¹ * dotProduct z (massVMatrix M h *ᵥ w) +
      (h⁻¹ * h⁻¹) * dotProduct w (massVMatrix M h *ᵥ w) := by
    rw [hsub_mul, dotProduct_sub, sub_dotProduct, sub_dotProduct, smul_dotProduct,
      dotProduct_smul, smul_dotProduct, dotProduct_smul]
    simp only [smul_eq_mul]
    ring
  rw [hexp, hzMz, hwMz, hzMw] at hu_nn
  have hterm : (h⁻¹ * h⁻¹) * dotProduct w (massVMatrix M h *ᵥ w) ≤
      h⁻¹ * ∑ j : Fin (M + 1), w j ^ 2 := by
    have hnn : 0 ≤ h⁻¹ * h⁻¹ := by positivity
    calc (h⁻¹ * h⁻¹) * dotProduct w (massVMatrix M h *ᵥ w)
        ≤ (h⁻¹ * h⁻¹) * (h * ∑ j : Fin (M + 1), w j ^ 2) :=
          mul_le_mul_of_nonneg_left hMw_le hnn
      _ = h⁻¹ * ∑ j : Fin (M + 1), w j ^ 2 := by
          field_simp [hh.ne']
  linarith

/-! ### Discrete Hodge Laplacian, Poincaré, Inf-Sup, and Abel Summation -/

/-- Injectivity of `delta^T` on `ℝ^M`: if `delta^T u = 0`, then `u = 0`. -/
theorem incidenceMatrix_transpose_mulVec_eq_zero {M : ℕ} {u : Fin M → ℝ}
    (hu : (incidenceMatrix M)ᵀ *ᵥ u = 0) : u = 0 := by
  obtain rfl | hM := Nat.eq_zero_or_pos M
  · ext k; exact Fin.elim0 k
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM.ne'
    ext k
    induction k using Fin.inductionOn with
    | zero =>
      have h0 := congrFun hu 0
      simp only [mulVec, dotProduct, transpose_apply, incidenceMatrix, of_apply,
        Pi.zero_apply] at h0
      rw [Finset.sum_eq_single 0] at h0
      · simp only [Fin.val_zero, zero_add] at h0
        norm_num at h0
        exact h0
      · intro a _ ha
        have ha0 : (a : ℕ) ≠ 0 := fun h0 ↦ ha (Fin.ext h0)
        simp [Ne.symm ha0]
      · intro hmem; exact absurd (Finset.mem_univ 0) hmem
    | succ k ih =>
      have hk := congrFun hu k.succ.castSucc
      simp only [mulVec, dotProduct, transpose_apply, incidenceMatrix, of_apply,
        Pi.zero_apply] at hk
      rw [sum_eq_add_of_pair k.castSucc k.succ (by simp [Fin.ext_iff])] at hk
      · have ih0 : u k.castSucc = 0 := ih
        simp only [Fin.val_succ, Fin.val_castSucc, ↓reduceIte, one_mul, ih0] at hk
        norm_num at hk
        exact hk
      · intro a ha1 ha2
        have h1 : (a : ℕ) ≠ (k : ℕ) := fun h0 ↦ ha1 (Fin.ext h0)
        have h2 : (a : ℕ) ≠ (k : ℕ) + 1 := fun h0 ↦ ha2 (Fin.ext h0)
        simp [Ne.symm h1, Ne.symm h2]

/-- Symmetric positive definiteness of the discrete Hodge Laplacian
`L = delta M_V⁻¹ delta^T` for `0 < M` and `0 < h`. -/
theorem hodgeLaplacian_posDef {M : ℕ} (hM : 0 < M) {h : ℝ} (hh : 0 < h) :
    (hodgeLaplacian M h).PosDef := by
  have hpd := massVMatrix_posDef hM hh
  have hinv_pd : (massVMatrix M h)⁻¹.PosDef := hpd.inv
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun u hu ↦ ?_⟩
  · ext a b
    have hsym : (massVMatrix M h)⁻¹.IsSymm := hinv_pd.1
    simp only [hodgeLaplacian, Matrix.mul_assoc, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_transpose, hsym.eq]
  · simp only [star_trivial]
    have hdt : (incidenceMatrix M)ᵀ *ᵥ u ≠ 0 :=
      fun h0 ↦ hu (incidenceMatrix_transpose_mulVec_eq_zero h0)
    have hquad : dotProduct u (hodgeLaplacian M h *ᵥ u) =
        dotProduct ((incidenceMatrix M)ᵀ *ᵥ u)
          ((massVMatrix M h)⁻¹ *ᵥ ((incidenceMatrix M)ᵀ *ᵥ u)) := by
      simp only [hodgeLaplacian, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
      rw [dotProduct_mulVec, ← mulVec_transpose]
    rw [hquad]
    simpa [star_trivial] using hinv_pd.dotProduct_mulVec_pos hdt

/-- Schur complement solution of the 1D mixed Galerkin Poisson system:
if `M_V J + delta^T u = b` and `delta J = M_Q f`, then
`L u = delta M_V⁻¹ b - M_Q f`. -/
theorem hodgeLaplacian_schur_solve {M : ℕ} (hM : 0 < M) {h : ℝ} (hh : 0 < h)
    (jHat : Fin (M + 1) → ℝ) (uHat fHat : Fin M → ℝ) (b : Fin (M + 1) → ℝ)
    (heq1 : massVMatrix M h *ᵥ jHat + (incidenceMatrix M)ᵀ *ᵥ uHat = b)
    (heq2 : incidenceMatrix M *ᵥ jHat = massQMatrix M h *ᵥ fHat) :
    hodgeLaplacian M h *ᵥ uHat =
      incidenceMatrix M *ᵥ ((massVMatrix M h)⁻¹ *ᵥ b) - massQMatrix M h *ᵥ fHat := by
  have hunit : IsUnit (massVMatrix M h) := (massVMatrix_posDef hM hh).isUnit
  have hdet : IsUnit (massVMatrix M h).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hj : jHat = (massVMatrix M h)⁻¹ *ᵥ (b - (incidenceMatrix M)ᵀ *ᵥ uHat) := by
    have h1 : massVMatrix M h *ᵥ jHat = b - (incidenceMatrix M)ᵀ *ᵥ uHat :=
      eq_sub_of_add_eq heq1
    rw [← h1, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  rw [hj, Matrix.mulVec_sub, Matrix.mulVec_sub] at heq2
  have hL : hodgeLaplacian M h *ᵥ uHat =
      incidenceMatrix M *ᵥ ((massVMatrix M h)⁻¹ *ᵥ ((incidenceMatrix M)ᵀ *ᵥ uHat)) := by
    simp only [hodgeLaplacian, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  rw [hL]
  exact eq_sub_of_add_eq (add_eq_of_eq_sub' heq2.symm)

/-- Discrete 1D Poincaré inequality on `Fin M`:
`∑_{k=0}^{M-1} u_k^2 ≤ (M * (M + 1) / 2) * ∑_r (delta^T u)_r^2`. -/
theorem discrete_poincare_1d (M : ℕ) (u : Fin M → ℝ) :
    ∑ k : Fin M, u k ^ 2 ≤
      ((M : ℝ) * ((M : ℝ) + 1) / 2) * ∑ r : Fin (M + 1), ((incidenceMatrix M)ᵀ *ᵥ u) r ^ 2 := by
  obtain rfl | hM := Nat.eq_zero_or_pos M
  · simp
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM.ne'
    have htel : ∀ k : Fin (m + 1),
        u k = -∑ j ∈ Finset.univ.filter (fun r : Fin (m + 2) ↦ (r : ℕ) ≤ (k : ℕ)),
          ((incidenceMatrix (m + 1))ᵀ *ᵥ u) j := by
      intro k
      induction k using Fin.inductionOn with
      | zero =>
        have h0 : ((incidenceMatrix (m + 1))ᵀ *ᵥ u) 0 = -u 0 := by
          simp only [mulVec, dotProduct, transpose_apply, incidenceMatrix, of_apply]
          rw [Finset.sum_eq_single 0]
          · simp
          · intro a _ ha; have ha0 : (a : ℕ) ≠ 0 := fun h0 ↦ ha (Fin.ext h0); simp [Ne.symm ha0]
          · intro hmem; exact absurd (Finset.mem_univ 0) hmem
        have hfilt : Finset.univ.filter (fun r : Fin (m + 2) ↦ (r : ℕ) ≤ 0) = {0} := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff, Fin.val_zero]
          omega
        have hval0 : ((0 : Fin (m + 1)) : ℕ) = 0 := rfl
        rw [hval0, hfilt, Finset.sum_singleton, h0, neg_neg]
      | succ k ih =>
        have hstep : ((incidenceMatrix (m + 1))ᵀ *ᵥ u) k.succ.castSucc =
            u k.castSucc - u k.succ := by
          simp only [mulVec, dotProduct, transpose_apply, incidenceMatrix, of_apply]
          rw [sum_eq_add_of_pair k.castSucc k.succ (by simp [Fin.ext_iff])]
          · simp; ring
          · intro a ha1 ha2
            have h1 : (a : ℕ) ≠ (k : ℕ) := fun h0 ↦ ha1 (Fin.ext h0)
            have h2 : (a : ℕ) ≠ (k : ℕ) + 1 := fun h0 ↦ ha2 (Fin.ext h0)
            simp [Ne.symm h1, Ne.symm h2]
        have hsplit : Finset.univ.filter (fun r : Fin (m + 2) ↦ (r : ℕ) ≤ (k : ℕ) + 1) =
            insert k.succ.castSucc
              (Finset.univ.filter (fun r : Fin (m + 2) ↦ (r : ℕ) ≤ (k : ℕ))) := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.val_castSucc, Fin.val_succ, Fin.ext_iff]
          omega
        have hnotmem : k.succ.castSucc ∉
            Finset.univ.filter (fun r : Fin (m + 2) ↦ (r : ℕ) ≤ (k : ℕ)) := by
          simp
        rw [Fin.val_succ, hsplit, Finset.sum_insert hnotmem, hstep]
        have ih' : u k.castSucc = -∑ j ∈ Finset.univ.filter
            (fun r : Fin (m + 2) ↦ (r : ℕ) ≤ (k : ℕ)),
            ((incidenceMatrix (m + 1))ᵀ *ᵥ u) j := ih
        linarith
    have hcell_bound : ∀ k : Fin (m + 1),
        u k ^ 2 ≤ (((k : ℕ) + 1 : ℕ) : ℝ) *
          ∑ r : Fin (m + 2), ((incidenceMatrix (m + 1))ᵀ *ᵥ u) r ^ 2 := by
      intro k
      let S := Finset.univ.filter (fun r : Fin (m + 2) ↦ (r : ℕ) ≤ (k : ℕ))
      have hcard : (S.card : ℝ) ≤ (((k : ℕ) + 1 : ℕ) : ℝ) := by
        have hsub : S.image Fin.val ⊆ Finset.range ((k : ℕ) + 1) := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hr
          exact Finset.mem_range.mpr (by omega)
        have hcard_nat : S.card ≤ (k : ℕ) + 1 := by
          calc S.card = (S.image Fin.val).card :=
              (Finset.card_image_of_injective _ Fin.val_injective).symm
            _ ≤ (Finset.range ((k : ℕ) + 1)).card := Finset.card_le_card hsub
            _ = (k : ℕ) + 1 := Finset.card_range _
        exact_mod_cast hcard_nat
      have hcs := sq_sum_le_card_mul_sum_sq (s := S)
        (f := fun r ↦ ((incidenceMatrix (m + 1))ᵀ *ᵥ u) r)
      have hsum_le : ∑ r ∈ S, ((incidenceMatrix (m + 1))ᵀ *ᵥ u) r ^ 2 ≤
          ∑ r : Fin (m + 2), ((incidenceMatrix (m + 1))ᵀ *ᵥ u) r ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun r _ _ ↦ sq_nonneg _)
      have hsq : u k ^ 2 = (∑ r ∈ S, ((incidenceMatrix (m + 1))ᵀ *ᵥ u) r) ^ 2 := by
        rw [htel k, neg_sq]
      rw [hsq]
      exact hcs.trans
        (mul_le_mul hcard hsum_le (Finset.sum_nonneg fun r _ ↦ sq_nonneg _) (by positivity))
    have htri : ∑ k : Fin (m + 1), (((k : ℕ) + 1 : ℕ) : ℝ) =
        ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1) / 2 := by
      have hnat : 2 * ∑ k : Fin (m + 1), ((k : ℕ) + 1) = (m + 1) * ((m + 1) + 1) := by
        rw [Fin.sum_univ_eq_sum_range (fun k ↦ k + 1) (m + 1)]
        exact two_mul_sum_range_succ (m + 1)
      have hcast : (2 : ℝ) * ∑ k : Fin (m + 1), (((k : ℕ) + 1 : ℕ) : ℝ) =
          ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1) := by
        exact_mod_cast hnat
      linarith
    calc ∑ k : Fin (m + 1), u k ^ 2
        ≤ ∑ k : Fin (m + 1), (((k : ℕ) + 1 : ℕ) : ℝ) *
            ∑ r : Fin (m + 2), ((incidenceMatrix (m + 1))ᵀ *ᵥ u) r ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ hcell_bound k
      _ = (∑ k : Fin (m + 1), (((k : ℕ) + 1 : ℕ) : ℝ)) *
            ∑ r : Fin (m + 2), ((incidenceMatrix (m + 1))ᵀ *ᵥ u) r ^ 2 := by
          rw [Finset.sum_mul]
      _ = (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1) / 2) *
            ∑ r : Fin (m + 2), ((incidenceMatrix (m + 1))ᵀ *ᵥ u) r ^ 2 := by
          rw [htri]

/-- Discrete Poincaré inequality for `hodgeLaplacian`:
`u^T M_Q u ≤ ((M + 1) / (2 * M) * (M * h)^2) * u^T L u` with mesh-independent constant
`C_p = (M + 1) / (2 * M) * (M * h)^2 ≤ (M * h)^2`. -/
theorem discrete_poincare_ineq {M : ℕ} (hM : 0 < M) {h : ℝ} (hh : 0 < h) (u : Fin M → ℝ) :
    dotProduct u (massQMatrix M h *ᵥ u) ≤
      (((M : ℝ) + 1) / (2 * (M : ℝ)) * ((M : ℝ) * h) ^ 2) *
        dotProduct u (hodgeLaplacian M h *ᵥ u) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hMQ : dotProduct u (massQMatrix M h *ᵥ u) = h * ∑ k : Fin M, u k ^ 2 := by
    simp only [massQMatrix, dotProduct, smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hL : dotProduct u (hodgeLaplacian M h *ᵥ u) =
      dotProduct ((incidenceMatrix M)ᵀ *ᵥ u)
        ((massVMatrix M h)⁻¹ *ᵥ ((incidenceMatrix M)ᵀ *ᵥ u)) := by
    simp only [hodgeLaplacian, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    rw [dotProduct_mulVec, ← mulVec_transpose]
  have hinv := massVMatrix_inv_quad_ge hM hh ((incidenceMatrix M)ᵀ *ᵥ u)
  have hpoinc := discrete_poincare_1d M u
  rw [hMQ, hL]
  have hconst : h * ((M : ℝ) * ((M : ℝ) + 1) / 2) =
      (((M : ℝ) + 1) / (2 * (M : ℝ)) * ((M : ℝ) * h) ^ 2) * h⁻¹ := by
    field_simp [hMpos.ne', hh.ne']
  calc h * ∑ k : Fin M, u k ^ 2
      ≤ h * (((M : ℝ) * ((M : ℝ) + 1) / 2) *
          ∑ r : Fin (M + 1), ((incidenceMatrix M)ᵀ *ᵥ u) r ^ 2) :=
        mul_le_mul_of_nonneg_left hpoinc hh.le
    _ = (((M : ℝ) + 1) / (2 * (M : ℝ)) * ((M : ℝ) * h) ^ 2) *
          (h⁻¹ * ∑ r : Fin (M + 1), ((incidenceMatrix M)ᵀ *ᵥ u) r ^ 2) := by
        rw [← mul_assoc, hconst, mul_assoc]
    _ ≤ (((M : ℝ) + 1) / (2 * (M : ℝ)) * ((M : ℝ) * h) ^ 2) *
          dotProduct ((incidenceMatrix M)ᵀ *ᵥ u)
            ((massVMatrix M h)⁻¹ *ᵥ ((incidenceMatrix M)ᵀ *ᵥ u)) :=
        mul_le_mul_of_nonneg_left hinv (by positivity)

/-- Explicit discrete inf-sup stability for the 1D $\mathrm{dg}\mathbf{P}_0 \times \mathbf{P}_1$
pair: for every `q : Fin M → ℝ`, choosing `v = L_1 (h • q)` gives `v 0 = 0`, exact divergence
`delta v = h • q` (so `q^T delta v = q^T M_Q q`), and `‖v‖_{L^2} ≤ C * ‖q‖_{L^2}` with `M`-uniform
bound via Cauchy–Schwarz on cumulative sums. -/
theorem discrete_inf_sup_1d (M : ℕ) (h : ℝ) (q : Fin M → ℝ) :
    let v : Fin (M + 1) → ℝ := lowerCumSum M *ᵥ (h • q)
    v 0 = 0 ∧
    incidenceMatrix M *ᵥ v = h • q ∧
    dotProduct q (incidenceMatrix M *ᵥ v) = dotProduct q (massQMatrix M h *ᵥ q) ∧
    ∑ r : Fin (M + 1), v r ^ 2 ≤ ((M : ℝ) * ((M : ℝ) + 1) / 2) * h ^ 2 * ∑ k : Fin M, q k ^ 2 := by
  dsimp only
  have hv0 : (lowerCumSum M *ᵥ (h • q)) 0 = 0 := by
    simp [mulVec, dotProduct, lowerCumSum]
  have hdiv : incidenceMatrix M *ᵥ (lowerCumSum M *ᵥ (h • q)) = h • q := by
    rw [Matrix.mulVec_mulVec, incidenceMatrix_mul_lowerCumSum, Matrix.one_mulVec]
  have hdot : dotProduct q (incidenceMatrix M *ᵥ (lowerCumSum M *ᵥ (h • q))) =
      dotProduct q (massQMatrix M h *ᵥ q) := by
    rw [hdiv, massQMatrix, smul_mulVec, Matrix.one_mulVec]
  have hbound : ∑ r : Fin (M + 1), (lowerCumSum M *ᵥ (h • q)) r ^ 2 ≤
      ((M : ℝ) * ((M : ℝ) + 1) / 2) * h ^ 2 * ∑ k : Fin M, q k ^ 2 := by
    have hrow : ∀ r : Fin (M + 1),
        (lowerCumSum M *ᵥ (h • q)) r ^ 2 ≤
          ((r : ℕ) : ℝ) * h ^ 2 * ∑ k : Fin M, q k ^ 2 := by
      intro r
      let S := Finset.univ.filter (fun k : Fin M ↦ (k : ℕ) < (r : ℕ))
      have hsum : (lowerCumSum M *ᵥ (h • q)) r = ∑ k ∈ S, h * q k := by
        simp only [mulVec, dotProduct, lowerCumSum, of_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        split_ifs <;> ring
      have hcard_nat : S.card ≤ (r : ℕ) := by
        have hsub : S.image Fin.val ⊆ Finset.range (r : ℕ) := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hk
          exact Finset.mem_range.mpr hk
        calc S.card = (S.image Fin.val).card :=
            (Finset.card_image_of_injective _ Fin.val_injective).symm
          _ ≤ (Finset.range (r : ℕ)).card := Finset.card_le_card hsub
          _ = (r : ℕ) := Finset.card_range _
      have hcard : (S.card : ℝ) ≤ ((r : ℕ) : ℝ) := by exact_mod_cast hcard_nat
      have hcs := sq_sum_le_card_mul_sum_sq (s := S) (f := fun k ↦ h * q k)
      have hsum_le : ∑ k ∈ S, (h * q k) ^ 2 ≤ h ^ 2 * ∑ k : Fin M, q k ^ 2 := by
        calc ∑ k ∈ S, (h * q k) ^ 2
            ≤ ∑ k : Fin M, (h * q k) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ sq_nonneg _)
          _ = h ^ 2 * ∑ k : Fin M, q k ^ 2 := by
              simp_rw [mul_pow, ← Finset.mul_sum]
      rw [hsum]
      calc (∑ k ∈ S, h * q k) ^ 2
          ≤ (S.card : ℝ) * ∑ k ∈ S, (h * q k) ^ 2 := hcs
        _ ≤ ((r : ℕ) : ℝ) * (h ^ 2 * ∑ k : Fin M, q k ^ 2) :=
            mul_le_mul hcard hsum_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
        _ = ((r : ℕ) : ℝ) * h ^ 2 * ∑ k : Fin M, q k ^ 2 := by ring
    have htri : ∑ r : Fin (M + 1), ((r : ℕ) : ℝ) = (M : ℝ) * ((M : ℝ) + 1) / 2 := by
      have hnat : 2 * ∑ r : Fin (M + 1), (r : ℕ) = M * (M + 1) := by
        rw [Fin.sum_univ_eq_sum_range (fun r ↦ r) (M + 1)]
        exact two_mul_sum_range M
      have hcast : (2 : ℝ) * ∑ r : Fin (M + 1), ((r : ℕ) : ℝ) = (M : ℝ) * ((M : ℝ) + 1) := by
        exact_mod_cast hnat
      linarith
    calc ∑ r : Fin (M + 1), (lowerCumSum M *ᵥ (h • q)) r ^ 2
        ≤ ∑ r : Fin (M + 1), ((r : ℕ) : ℝ) * h ^ 2 * ∑ k : Fin M, q k ^ 2 :=
          Finset.sum_le_sum fun r _ ↦ hrow r
      _ = (∑ r : Fin (M + 1), ((r : ℕ) : ℝ)) * (h ^ 2 * ∑ k : Fin M, q k ^ 2) := by
          simp_rw [mul_assoc, ← Finset.sum_mul]
      _ = ((M : ℝ) * ((M : ℝ) + 1) / 2) * h ^ 2 * ∑ k : Fin M, q k ^ 2 := by
          rw [htri]; ring
  exact ⟨hv0, hdiv, hdot, hbound⟩

/-- Abel summation-by-parts identity pairing piecewise constants `u : Fin M → ℝ` with nodal
differences `v_{k+1} - v_k`:
`∑_{k=0}^{M-1} u_k (v_{k+1} - v_k) =
  ∑_{k=0}^{M-2} (u_k - u_{k+1}) v_{k+1} + u_{M-1} v_M - u_0 v_0`. -/
theorem abel_summation_p0_p1 {M : ℕ} (hM : 0 < M) (u : Fin M → ℝ) (v : Fin (M + 1) → ℝ) :
    ∑ k : Fin M, u k * (v k.succ - v k.castSucc) =
      (∑ k : Fin (M - 1),
        (u ⟨(k : ℕ), by omega⟩ - u ⟨(k : ℕ) + 1, by omega⟩) * v ⟨(k : ℕ) + 1, by omega⟩) +
      u ⟨M - 1, by omega⟩ * v (Fin.last M) - u ⟨0, hM⟩ * v 0 := by
  have hsplit : ∑ k : Fin M, u k * (v k.succ - v k.castSucc) =
      (∑ k : Fin M, u k * v k.succ) - (∑ k : Fin M, u k * v k.castSucc) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  rw [hsplit]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM.ne'
  have h1 : ∑ k : Fin (m + 1), u k * v k.succ =
      (∑ k : Fin m, u k.castSucc * v k.castSucc.succ) + u (Fin.last m) * v (Fin.last (m + 1)) := by
    rw [Fin.sum_univ_castSucc]
    rfl
  have h2 : ∑ k : Fin (m + 1), u k * v k.castSucc =
      u 0 * v 0 + ∑ k : Fin m, u k.succ * v k.succ.castSucc := by
    rw [Fin.sum_univ_succ]
    rfl
  rw [h1, h2]
  have hdiff : (∑ k : Fin m, u k.castSucc * v k.castSucc.succ) -
      (∑ k : Fin m, u k.succ * v k.succ.castSucc) =
      ∑ k : Fin m, (u ⟨(k : ℕ), by omega⟩ - u ⟨(k : ℕ) + 1, by omega⟩) *
        v ⟨(k : ℕ) + 1, by omega⟩ := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hv : v k.castSucc.succ = v ⟨(k : ℕ) + 1, by omega⟩ := rfl
    have hv' : v k.succ.castSucc = v ⟨(k : ℕ) + 1, by omega⟩ := rfl
    have hu1 : u k.castSucc = u ⟨(k : ℕ), by omega⟩ := rfl
    have hu2 : u k.succ = u ⟨(k : ℕ) + 1, by omega⟩ := rfl
    rw [hv, hv', hu1, hu2]
    ring
  have hlast : u (Fin.last m) = u ⟨m.succ - 1, by omega⟩ := rfl
  have hzero : u 0 = u ⟨0, hM⟩ := rfl
  have hsum_eq : (∑ k : Fin m, (u ⟨(k : ℕ), by omega⟩ - u ⟨(k : ℕ) + 1, by omega⟩) *
      v ⟨(k : ℕ) + 1, by omega⟩) =
      (∑ k : Fin (m.succ - 1), (u ⟨(k : ℕ), by omega⟩ - u ⟨(k : ℕ) + 1, by omega⟩) *
      v ⟨(k : ℕ) + 1, by omega⟩) := rfl
  rw [hlast, hzero, ← hsum_eq]
  linarith

end FiniteElement.WhitneyDeRham
