module

public import PaperLib.LinearAlgebra.Matrix.ApproximateRankBounds

/-!
# Sylvester `{0, 1}` Hadamard Matrices and Quadratic Discrepancy Energy Bounds

Given the $\pm 1$ Sylvester Hadamard matrix $H_j \in M_{2^j \times 2^j}(\mathbb{R})$
(`Matrix.sylvesterMatrix j`), rescaling entries via $W_j = \frac{1}{2}(J_{2^j} + H_j)$ produces an
explicit symmetric $\{0, 1\}$ incidence matrix (`Matrix.sylvesterZeroOne j`) of order $2^j$. This
construction (Lovász--Spencer--Vesztergombi 1986; Chazelle 2000; Charikar--Newman--Nikolov 2011) is
a foundational lower-bound gadget in combinatorial discrepancy theory: while a $\{0, 1\}$ matrix
cannot uniformly amplify the initial coordinate $z_0$ against arbitrary cancellations, orthogonality
of the rows and columns of $H_j$ together with all-ones normalization of its initial row and column
forces $W_j$ to preserve at least $2^j / 4$ of the Euclidean energy across all remaining
coordinates $k \neq 0$.

Specifically, this module establishes:
1. **Sylvester `{0, 1}` Hadamard matrices** (`Matrix.sylvesterZeroOne`): entrywise formula,
   $\{0, 1\}$ and $[0, 1]$ value bounds, idempotence of entries, symmetry, and explicit $j = 0, 1$
   evaluations.
2. **Initial row/column normalization and column-sum orthogonality**: every entry in row $0$ or
   column $0$ of `Matrix.sylvesterMatrix j` (and `Matrix.sylvesterZeroOne j`) equals $1$
   (`Matrix.sylvesterMatrix_zero_left`, `Matrix.sylvesterMatrix_zero_right`), and summing row or
   column $k$ of `Matrix.sylvesterMatrix j` yields $2^j \delta_{k, 0}$
   (`Matrix.sum_sylvesterMatrix_eq_ite`, `Matrix.sum_sylvesterMatrix_row_eq_ite`).
3. **Exact quadratic energy identity and discrepancy lower bounds**: for every vector
   $z : \mathrm{Fin}(2^j) \to \mathbb{R}$,
   $$\sum_{i} (W_j z)_i^2
     = \frac{2^j}{4} \left( \left(\sum_k z_k + z_0\right)^2
       + \sum_{k \neq 0} z_k^2 \right)$$
   (`Matrix.sum_sq_sylvesterZeroOne_mulVec_eq`), immediately implying the coordinate-erased,
   nonzero-filtered, `Fin.succ`-reindexed, uniform coordinate-floor, and power-of-two existential
   $\{0, 1\}$ matrix energy lower bounds (`Matrix.exists_zeroOne_matrix_mulVec_sq_ge`,
   `Matrix.exists_zeroOne_matrix_mulVec_sq_ge_val_ne_zero`).
4. **Sharpness and non-vacuity witnesses at $j = 1$**: for $z = (1, -2)$ on $\mathrm{Fin}\, 2$,
   $\|W_1 z\|_2^2 = 2 = \frac{2}{4} z_1^2$ achieves exact equality in the $k \neq 0$ energy bound
   while strictly violating the unguarded full-norm bound
   $\|W_1 z\|_2^2 = 2 < \frac{5}{2} = \frac{2}{4}(z_0^2 + z_1^2)$
   (`Matrix.sylvesterZeroOne_one_sharp_witness`), and $z = (1, 0)$ satisfies
   $\|W_1 z\|_2^2 = 2 > 0$ (`Matrix.sylvesterZeroOne_one_pos_witness`).

## Main declarations

- `Matrix.sylvesterZeroOne`, `Matrix.sylvesterZeroOne_def`, `Matrix.sylvesterZeroOne_apply`,
  `Matrix.sylvesterZeroOne_entry_eq_zero_or_one`, `Matrix.sylvesterZeroOne_mem_Icc`,
  `Matrix.isSymm_sylvesterZeroOne`: Sylvester $\{0, 1\}$ Hadamard matrices of order $2^j$.
- `Matrix.sylvesterMatrix_zero_left`, `Matrix.sylvesterMatrix_zero_right`,
  `Matrix.sum_sylvesterMatrix_eq_ite`, `Matrix.sum_sylvesterMatrix_row_eq_ite`: all-ones initial
  row/column normalization and row/column sum orthogonality of `Matrix.sylvesterMatrix`.
- `Matrix.sum_sq_sylvesterZeroOne_mulVec_eq`: exact quadratic energy decomposition for
  `Matrix.sylvesterZeroOne j *ᵥ z`.
- `Matrix.mul_sum_sq_erase_zero_le_sum_sq_sylvesterZeroOne_mulVec`,
  `Matrix.mul_sum_sq_filter_ne_zero_le_sum_sq_sylvesterZeroOne_mulVec`,
  `Matrix.mul_sum_sq_succ_cast_le_sum_sq_sylvesterZeroOne_mulVec`,
  `Matrix.mul_pred_mul_sq_le_sum_sq_sylvesterZeroOne_mulVec`,
  `Matrix.exists_zeroOne_matrix_mulVec_sq_ge`,
  `Matrix.exists_zeroOne_matrix_mulVec_sq_ge_val_ne_zero`: $\{0, 1\}$ Hadamard quadratic energy
  lower bounds over $k \neq 0$.
- `Matrix.sylvesterZeroOne_one_sharp_witness`,
  `Matrix.exists_sylvesterZeroOne_one_sharp_witness`,
  `Matrix.sylvesterZeroOne_one_pos_witness`: concrete sharpness, $z_0$-exclusion necessity, and
  strict positivity witnesses at $j = 1$.

## References

* Pasin Manurangsi, Raghu Meka, *Tight Lower Bound for Multicolor Discrepancy*, arXiv:2504.18489
  (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

open scoped Matrix

/-! ### 1. Sylvester `{0, 1}` Hadamard Matrices -/

/-- The **Sylvester $\{0, 1\}$ Hadamard matrix** $W_j \in M_{2^j \times 2^j}(\mathbb{R})$ of order
$2^j$, defined entrywise by $W_{j,i,k} = \frac{1 + H_{j,i,k}}{2}$ where $H_j$ is
`Matrix.sylvesterMatrix j`. -/
noncomputable def sylvesterZeroOne (j : ℕ) : Matrix (Fin (2 ^ j)) (Fin (2 ^ j)) ℝ :=
  Matrix.of fun i k ↦ (1 + sylvesterMatrix j i k) / 2

/-- Definitional equation for `Matrix.sylvesterZeroOne`. -/
theorem sylvesterZeroOne_def (j : ℕ) :
    sylvesterZeroOne j = Matrix.of fun i k ↦ (1 + sylvesterMatrix j i k) / 2 :=
  rfl

/-- Entrywise evaluation of `Matrix.sylvesterZeroOne j`. -/
@[simp, grind =]
theorem sylvesterZeroOne_apply (j : ℕ) (i k : Fin (2 ^ j)) :
    sylvesterZeroOne j i k = (1 + sylvesterMatrix j i k) / 2 :=
  rfl

/-- Entry evaluation of `Matrix.sylvesterZeroOne 0`: the $1 \times 1$ matrix with entry $1$. -/
theorem sylvesterZeroOne_zero_apply (i k : Fin 1) : sylvesterZeroOne 0 i k = 1 := by
  norm_num [sylvesterZeroOne_apply]

/-- Entry evaluation of `Matrix.sylvesterZeroOne 1` as $\begin{pmatrix} 1 & 1 \\ 1 & 0
\end{pmatrix}$. -/
theorem sylvesterZeroOne_one_apply (i k : Fin 2) :
    sylvesterZeroOne 1 i k = if i = 1 ∧ k = 1 then 0 else 1 := by
  rw [sylvesterZeroOne_apply, sylvesterMatrix_one_apply]
  split_ifs <;> norm_num

/-- Every entry of `Matrix.sylvesterZeroOne j` is $0$ or $1$. -/
theorem sylvesterZeroOne_entry_eq_zero_or_one (j : ℕ) (i k : Fin (2 ^ j)) :
    sylvesterZeroOne j i k = 0 ∨ sylvesterZeroOne j i k = 1 := by
  rw [sylvesterZeroOne_apply]
  rcases sylvesterMatrix_entry_eq_one_or_neg_one j i k with h | h <;> norm_num [h]

/-- Every entry of `Matrix.sylvesterZeroOne j` is idempotent under squaring. -/
theorem sylvesterZeroOne_sq_entry (j : ℕ) (i k : Fin (2 ^ j)) :
    (sylvesterZeroOne j i k) ^ 2 = sylvesterZeroOne j i k := by
  rcases sylvesterZeroOne_entry_eq_zero_or_one j i k with h | h <;> rw [h] <;> norm_num

/-- Every entry of `Matrix.sylvesterZeroOne j` is nonnegative. -/
theorem sylvesterZeroOne_nonneg (j : ℕ) (i k : Fin (2 ^ j)) :
    0 ≤ sylvesterZeroOne j i k := by
  rcases sylvesterZeroOne_entry_eq_zero_or_one j i k with h | h
  · rw [h]
  · rw [h]
    norm_num

/-- Every entry of `Matrix.sylvesterZeroOne j` is at most $1$. -/
theorem sylvesterZeroOne_le_one (j : ℕ) (i k : Fin (2 ^ j)) :
    sylvesterZeroOne j i k ≤ 1 := by
  rcases sylvesterZeroOne_entry_eq_zero_or_one j i k with h | h
  · rw [h]
    norm_num
  · rw [h]

/-- Every entry of `Matrix.sylvesterZeroOne j` lies in the unit interval $[0, 1]$. -/
theorem sylvesterZeroOne_mem_Icc (j : ℕ) (i k : Fin (2 ^ j)) :
    sylvesterZeroOne j i k ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨sylvesterZeroOne_nonneg j i k, sylvesterZeroOne_le_one j i k⟩

/-- Every Sylvester $\{0, 1\}$ Hadamard matrix `Matrix.sylvesterZeroOne j` is symmetric. -/
theorem isSymm_sylvesterZeroOne (j : ℕ) : (sylvesterZeroOne j).IsSymm := by
  ext i k
  have h : sylvesterMatrix j k i = sylvesterMatrix j i k := by
    simpa only [Matrix.transpose_apply] using congrFun (congrFun (isSymm_sylvesterMatrix j) i) k
  simp only [Matrix.transpose_apply, sylvesterZeroOne_apply, h]

/-- Transposing `Matrix.sylvesterZeroOne j` leaves it unchanged. -/
@[simp]
theorem transpose_sylvesterZeroOne (j : ℕ) :
    (sylvesterZeroOne j)ᵀ = sylvesterZeroOne j :=
  (isSymm_sylvesterZeroOne j).eq

/-! ### 2. Initial Row/Column Normalization and Column-Sum Orthogonality -/

/-- Every entry in row $0$ of `Matrix.sylvesterMatrix j` equals $1$. -/
theorem sylvesterMatrix_zero_left (j : ℕ) (k : Fin (2 ^ j)) :
    sylvesterMatrix j 0 k = 1 := by
  induction j with
  | zero => exact sylvesterMatrix_zero_apply 0 k
  | succ j ih =>
      let z0 : Fin (2 ^ (j + 1)) := 0
      have h0 : (@finProdFinEquiv (2 ^ j) 2).symm (z0 : Fin (2 ^ j * 2)) = (0, 0) :=
        (@finProdFinEquiv (2 ^ j) 2).symm_apply_eq.mpr rfl
      have h0_fst : ((@finProdFinEquiv (2 ^ j) 2).symm (z0 : Fin (2 ^ j * 2))).1 = 0 :=
        congrArg Prod.fst h0
      have h0_snd : ((@finProdFinEquiv (2 ^ j) 2).symm (z0 : Fin (2 ^ j * 2))).2 = 0 :=
        congrArg Prod.snd h0
      change sylvesterMatrix (j + 1) z0 k = 1
      rw [sylvesterMatrix_succ_apply j z0 k, h0_fst, h0_snd, ih]
      simp only [zero_ne_one, false_and, ↓reduceIte, mul_one]

/-- Every entry in column $0$ of `Matrix.sylvesterMatrix j` equals $1$. -/
theorem sylvesterMatrix_zero_right (j : ℕ) (i : Fin (2 ^ j)) :
    sylvesterMatrix j i 0 = 1 := by
  have h : sylvesterMatrix j i 0 = sylvesterMatrix j 0 i := by
    simpa only [Matrix.transpose_apply] using congrFun (congrFun (isSymm_sylvesterMatrix j) 0) i
  rw [h, sylvesterMatrix_zero_left]

/-- Every entry in row $0$ of `Matrix.sylvesterZeroOne j` equals $1$. -/
theorem sylvesterZeroOne_zero_left (j : ℕ) (k : Fin (2 ^ j)) :
    sylvesterZeroOne j 0 k = 1 := by
  rw [sylvesterZeroOne_apply, sylvesterMatrix_zero_left]
  norm_num

/-- Every entry in column $0$ of `Matrix.sylvesterZeroOne j` equals $1$. -/
theorem sylvesterZeroOne_zero_right (j : ℕ) (i : Fin (2 ^ j)) :
    sylvesterZeroOne j i 0 = 1 := by
  rw [sylvesterZeroOne_apply, sylvesterMatrix_zero_right]
  norm_num

/-- Column-sum orthogonality of `Matrix.sylvesterMatrix j`: column $0$ sums to $2^j$ and every
nonzero column sums to $0$. -/
theorem sum_sylvesterMatrix_eq_ite (j : ℕ) (k : Fin (2 ^ j)) :
    ∑ i : Fin (2 ^ j), sylvesterMatrix j i k =
      if k = 0 then ((2 ^ j : ℕ) : ℝ) else 0 := by
  have hmul := congrFun (congrFun (sylvesterMatrix_mul_self j) 0) k
  simp only [Matrix.mul_apply, sylvesterMatrix_zero_left, one_mul, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, eq_comm (a := (0 : Fin (2 ^ j)))]
    at hmul
  exact hmul

/-- Row-sum orthogonality of `Matrix.sylvesterMatrix j`: row $0$ sums to $2^j$ and every nonzero
row sums to $0$. -/
theorem sum_sylvesterMatrix_row_eq_ite (j : ℕ) (i : Fin (2 ^ j)) :
    ∑ k : Fin (2 ^ j), sylvesterMatrix j i k =
      if i = 0 then ((2 ^ j : ℕ) : ℝ) else 0 := by
  have hsymm : ∀ k : Fin (2 ^ j), sylvesterMatrix j i k = sylvesterMatrix j k i := fun k ↦ by
    simpa only [Matrix.transpose_apply] using congrFun (congrFun (isSymm_sylvesterMatrix j) k) i
  simp_rw [hsymm]
  exact sum_sylvesterMatrix_eq_ite j i

/-- Column sums of `Matrix.sylvesterZeroOne j`: column $0$ sums to $2^j$ and every nonzero column
sums to $2^j / 2$. -/
theorem sum_sylvesterZeroOne_col_eq_ite (j : ℕ) (k : Fin (2 ^ j)) :
    ∑ i : Fin (2 ^ j), sylvesterZeroOne j i k =
      if k = 0 then (2 ^ j : ℝ) else (2 ^ j : ℝ) / 2 := by
  simp only [sylvesterZeroOne_apply, add_div, Finset.sum_add_distrib, ← Finset.sum_div,
    sum_sylvesterMatrix_eq_ite, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat]
  split_ifs <;> ring

/-- Row sums of `Matrix.sylvesterZeroOne j`: row $0$ sums to $2^j$ and every nonzero row sums to
$2^j / 2$. -/
theorem sum_sylvesterZeroOne_row_eq_ite (j : ℕ) (i : Fin (2 ^ j)) :
    ∑ k : Fin (2 ^ j), sylvesterZeroOne j i k =
      if i = 0 then (2 ^ j : ℝ) else (2 ^ j : ℝ) / 2 := by
  have hsymm : ∀ k : Fin (2 ^ j), sylvesterZeroOne j i k = sylvesterZeroOne j k i := fun k ↦ by
    simpa only [Matrix.transpose_apply] using congrFun (congrFun (isSymm_sylvesterZeroOne j) k) i
  simp_rw [hsymm]
  exact sum_sylvesterZeroOne_col_eq_ite j i

/-! ### 3. Quadratic Energy Identity and Discrepancy Lower Bounds -/

/-- Coordinate evaluation of `Matrix.sylvesterZeroOne j *ᵥ z` in terms of the total coordinate sum
and `Matrix.sylvesterMatrix j *ᵥ z`. -/
theorem sylvesterZeroOne_mulVec_apply (j : ℕ) (z : Fin (2 ^ j) → ℝ) (i : Fin (2 ^ j)) :
    (sylvesterZeroOne j *ᵥ z) i =
      (∑ k : Fin (2 ^ j), z k + (sylvesterMatrix j *ᵥ z) i) / 2 := by
  simp only [Matrix.mulVec, dotProduct, sylvesterZeroOne_apply]
  have hterm : ∀ k : Fin (2 ^ j),
      (1 + sylvesterMatrix j i k) / 2 * z k =
        (z k + sylvesterMatrix j i k * z k) / 2 := fun k ↦ by ring
  simp_rw [hterm, ← Finset.sum_div, Finset.sum_add_distrib]

/-- Summing the entries of `Matrix.sylvesterMatrix j *ᵥ z` isolates the initial coordinate scaled
by $2^j$. -/
theorem sum_sylvesterMatrix_mulVec (j : ℕ) (z : Fin (2 ^ j) → ℝ) :
    ∑ i : Fin (2 ^ j), (sylvesterMatrix j *ᵥ z) i = (2 ^ j : ℝ) * z 0 := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  have hcol : ∀ k : Fin (2 ^ j),
      ∑ i : Fin (2 ^ j), sylvesterMatrix j i k * z k =
        (if k = 0 then ((2 ^ j : ℕ) : ℝ) else 0) * z k := fun k ↦ by
    rw [← Finset.sum_mul, sum_sylvesterMatrix_eq_ite]
  simp_rw [hcol, ite_mul, zero_mul]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Nat.cast_pow, Nat.cast_ofNat]

/-- Parseval / orthogonality energy identity for `Matrix.sylvesterMatrix j *ᵥ z`:
$\|H_j z\|_2^2 = 2^j \|z\|_2^2$. -/
theorem sum_sq_sylvesterMatrix_mulVec (j : ℕ) (z : Fin (2 ^ j) → ℝ) :
    ∑ i : Fin (2 ^ j), (sylvesterMatrix j *ᵥ z) i ^ 2 =
      (2 ^ j : ℝ) * ∑ k : Fin (2 ^ j), (z k) ^ 2 := by
  have hvec : sylvesterMatrix j *ᵥ z = z ᵥ* sylvesterMatrix j := by
    rw [← Matrix.mulVec_transpose, (isSymm_sylvesterMatrix j).eq]
  calc
    ∑ i : Fin (2 ^ j), (sylvesterMatrix j *ᵥ z) i ^ 2
      = (sylvesterMatrix j *ᵥ z) ⬝ᵥ (sylvesterMatrix j *ᵥ z) := by
          simp only [dotProduct, sq]
    _ = (z ᵥ* sylvesterMatrix j) ⬝ᵥ (sylvesterMatrix j *ᵥ z) := by
          rw [hvec]
    _ = (z ᵥ* (sylvesterMatrix j * sylvesterMatrix j)) ⬝ᵥ z := by
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
    _ = (2 ^ j : ℝ) * ∑ k : Fin (2 ^ j), (z k) ^ 2 := by
          rw [sylvesterMatrix_mul_self, Matrix.vecMul_smul, Matrix.vecMul_one, smul_dotProduct]
          simp only [dotProduct, sq, smul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

/-- **Exact quadratic energy identity** for the Sylvester $\{0, 1\}$ Hadamard matrix
`Matrix.sylvesterZeroOne j`: for every vector $z : \mathrm{Fin}(2^j) \to \mathbb{R}$,
$$\sum_{i} (W_j z)_i^2 = \frac{2^j}{4} \left(\left(\sum_k z_k + z_0\right)^2
  + \sum_{k \in \mathrm{univ} \setminus \{0\}} z_k^2\right).$$ -/
theorem sum_sq_sylvesterZeroOne_mulVec_eq (j : ℕ) (z : Fin (2 ^ j) → ℝ) :
    ∑ i : Fin (2 ^ j), (sylvesterZeroOne j *ᵥ z) i ^ 2 =
      ((2 ^ j : ℝ) / 4) *
        ((∑ k : Fin (2 ^ j), z k + z 0) ^ 2 +
          ∑ k ∈ Finset.univ.erase (0 : Fin (2 ^ j)), (z k) ^ 2) := by
  set s : ℝ := ∑ k : Fin (2 ^ j), z k
  have hterm : ∀ i : Fin (2 ^ j),
      (sylvesterZeroOne j *ᵥ z) i ^ 2 =
        (s ^ 2 + 2 * s * (sylvesterMatrix j *ᵥ z) i +
          (sylvesterMatrix j *ᵥ z) i ^ 2) / 4 := fun i ↦ by
    rw [sylvesterZeroOne_mulVec_apply]
    ring
  simp_rw [hterm, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    sum_sylvesterMatrix_mulVec, sum_sq_sylvesterMatrix_mulVec]
  have hsplit : ∑ k : Fin (2 ^ j), (z k) ^ 2 =
      (z 0) ^ 2 + ∑ k ∈ Finset.univ.erase (0 : Fin (2 ^ j)), (z k) ^ 2 :=
    (Finset.add_sum_erase Finset.univ (fun k ↦ (z k) ^ 2) (Finset.mem_univ 0)).symm
  rw [hsplit]
  push_cast
  ring

/-- **Sylvester `{0, 1}` Hadamard energy lower bound** (`Finset.erase` form): for every vector
$z : \mathrm{Fin}(2^j) \to \mathbb{R}$,
$\frac{2^j}{4} \sum_{k \neq 0} z_k^2 \le \sum_i (W_j z)_i^2$. -/
theorem mul_sum_sq_erase_zero_le_sum_sq_sylvesterZeroOne_mulVec (j : ℕ)
    (z : Fin (2 ^ j) → ℝ) :
    ((2 ^ j : ℝ) / 4) * ∑ k ∈ Finset.univ.erase (0 : Fin (2 ^ j)), (z k) ^ 2 ≤
      ∑ i : Fin (2 ^ j), (sylvesterZeroOne j *ᵥ z) i ^ 2 := by
  rw [sum_sq_sylvesterZeroOne_mulVec_eq]
  have hpow : (0 : ℝ) ≤ 2 ^ j := by positivity
  have hsq : (0 : ℝ) ≤ (∑ k : Fin (2 ^ j), z k + z 0) ^ 2 := sq_nonneg _
  nlinarith

/-- **Sylvester `{0, 1}` Hadamard energy lower bound** (`Finset.filter (· ≠ 0)` form). -/
theorem mul_sum_sq_filter_ne_zero_le_sum_sq_sylvesterZeroOne_mulVec (j : ℕ)
    (z : Fin (2 ^ j) → ℝ) :
    ((2 ^ j : ℝ) / 4) * ∑ k ∈ Finset.univ.filter (· ≠ (0 : Fin (2 ^ j))), (z k) ^ 2 ≤
      ∑ i : Fin (2 ^ j), (sylvesterZeroOne j *ᵥ z) i ^ 2 := by
  have hset : Finset.univ.filter (· ≠ (0 : Fin (2 ^ j))) =
      Finset.univ.erase (0 : Fin (2 ^ j)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
  rw [hset]
  exact mul_sum_sq_erase_zero_le_sum_sq_sylvesterZeroOne_mulVec j z

/-- Reindexing a sum over `Finset.univ.erase (0 : Fin (2 ^ j))` along `Fin.succ` from
`Fin (2 ^ j - 1)`. -/
theorem sum_erase_zero_eq_sum_succ_cast (j : ℕ) (f : Fin (2 ^ j) → ℝ) :
    ∑ k ∈ Finset.univ.erase (0 : Fin (2 ^ j)), f k =
      ∑ k : Fin (2 ^ j - 1), f (k.succ.cast (Nat.sub_add_cancel Nat.one_le_two_pow)) := by
  symm
  refine Finset.sum_bij
    (fun (k : Fin (2 ^ j - 1)) _ ↦ k.succ.cast (Nat.sub_add_cancel Nat.one_le_two_pow))
    (fun k _ ↦ ?_) (fun k₁ _ k₂ _ h ↦ ?_) (fun b hb ↦ ?_) (fun _ _ ↦ rfl)
  · rw [Finset.mem_erase]
    refine ⟨fun hk0 ↦ ?_, Finset.mem_univ _⟩
    have hval := congrArg Fin.val hk0
    simp only [Fin.val_cast, Fin.val_succ, Fin.val_zero] at hval
    omega
  · have hval := congrArg Fin.val h
    simp only [Fin.val_cast, Fin.val_succ] at hval
    exact Fin.ext (by omega)
  · rw [Finset.mem_erase] at hb
    have hb0 : 0 < b.val := Nat.pos_of_ne_zero fun hval ↦ hb.1 (Fin.ext hval)
    have hlt : b.val - 1 < 2 ^ j - 1 := by
      have := b.isLt
      omega
    refine ⟨⟨b.val - 1, hlt⟩, Finset.mem_univ _, Fin.ext ?_⟩
    simp only [Fin.val_cast, Fin.val_succ]
    omega

/-- **Sylvester `{0, 1}` Hadamard energy lower bound** (`Fin.succ` form over `Fin (2 ^ j - 1)`). -/
theorem mul_sum_sq_succ_cast_le_sum_sq_sylvesterZeroOne_mulVec (j : ℕ)
    (z : Fin (2 ^ j) → ℝ) :
    ((2 ^ j : ℝ) / 4) *
        ∑ k : Fin (2 ^ j - 1),
          (z (k.succ.cast (Nat.sub_add_cancel Nat.one_le_two_pow))) ^ 2 ≤
      ∑ i : Fin (2 ^ j), (sylvesterZeroOne j *ᵥ z) i ^ 2 := by
  rw [← sum_erase_zero_eq_sum_succ_cast j (fun k ↦ (z k) ^ 2)]
  exact mul_sum_sq_erase_zero_le_sum_sq_sylvesterZeroOne_mulVec j z

/-- Uniform coordinate-magnitude specialization: if $|z_k| \ge c \ge 0$ for every nonzero
coordinate $k \in \mathrm{Fin}(2^j)$, then
$\frac{2^j}{4} (2^j - 1) c^2 \le \sum_i (W_j z)_i^2$. -/
theorem mul_pred_mul_sq_le_sum_sq_sylvesterZeroOne_mulVec (j : ℕ) (z : Fin (2 ^ j) → ℝ)
    {c : ℝ} (hc : 0 ≤ c) (hz : ∀ k : Fin (2 ^ j), k ≠ 0 → c ≤ |z k|) :
    ((2 ^ j : ℝ) / 4) * (((2 ^ j : ℝ) - 1) * c ^ 2) ≤
      ∑ i : Fin (2 ^ j), (sylvesterZeroOne j *ᵥ z) i ^ 2 := by
  have hsum : ((2 ^ j : ℝ) - 1) * c ^ 2 ≤
      ∑ k ∈ Finset.univ.erase (0 : Fin (2 ^ j)), (z k) ^ 2 := by
    have hcard : ((Finset.univ.erase (0 : Fin (2 ^ j))).card : ℝ) = (2 ^ j : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
    have hzk := hz k hk0
    calc
      c ^ 2 ≤ |z k| ^ 2 := by gcongr
      _ = (z k) ^ 2 := sq_abs (z k)
  have hpow : (0 : ℝ) ≤ (2 ^ j : ℝ) / 4 := by positivity
  exact (mul_le_mul_of_nonneg_left hsum hpow).trans
    (mul_sum_sq_erase_zero_le_sum_sq_sylvesterZeroOne_mulVec j z)

/-- **Chazelle / Charikar--Newman--Nikolov Hadamard discrepancy lemma**: for every power-of-two
order $n = 2^j$, there exists a $\{0, 1\}$-valued matrix $W \in M_{n \times n}(\mathbb{R})$ such
that $\frac{n}{4} \sum_{i \neq 0} z_i^2 \le \sum_{i} (W z)_i^2$ for all $z \in \mathbb{R}^n$. -/
theorem exists_zeroOne_matrix_mulVec_sq_ge {n : ℕ} [NeZero n] (hn : ∃ j : ℕ, n = 2 ^ j) :
    ∃ W : Matrix (Fin n) (Fin n) ℝ,
      (∀ i k, W i k = 0 ∨ W i k = 1) ∧
      ∀ z : Fin n → ℝ,
        ((n : ℝ) / 4) * ∑ i ∈ Finset.univ.filter (· ≠ 0), (z i) ^ 2 ≤
          ∑ i : Fin n, (W *ᵥ z) i ^ 2 := by
  obtain ⟨j, rfl⟩ := hn
  refine ⟨sylvesterZeroOne j, sylvesterZeroOne_entry_eq_zero_or_one j, fun z ↦ ?_⟩
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    mul_sum_sq_filter_ne_zero_le_sum_sq_sylvesterZeroOne_mulVec j z

/-- Variant of `Matrix.exists_zeroOne_matrix_mulVec_sq_ge` without a `[NeZero n]` typeclass binder,
filtering nonzero coordinates via `(i : ℕ) ≠ 0`. -/
theorem exists_zeroOne_matrix_mulVec_sq_ge_val_ne_zero {n : ℕ} (hn : ∃ j : ℕ, n = 2 ^ j) :
    ∃ W : Matrix (Fin n) (Fin n) ℝ,
      (∀ i k, W i k = 0 ∨ W i k = 1) ∧
      ∀ z : Fin n → ℝ,
        ((n : ℝ) / 4) * ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) ≠ 0), (z i) ^ 2 ≤
          ∑ i : Fin n, (W *ᵥ z) i ^ 2 := by
  obtain ⟨j, rfl⟩ := hn
  refine ⟨sylvesterZeroOne j, sylvesterZeroOne_entry_eq_zero_or_one j, fun z ↦ ?_⟩
  have hflt : Finset.univ.filter (fun i : Fin (2 ^ j) ↦ (i : ℕ) ≠ 0) =
      Finset.univ.filter (· ≠ (0 : Fin (2 ^ j))) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Fin.ext_iff, Fin.val_zero]
  rw [hflt]
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    mul_sum_sq_filter_ne_zero_le_sum_sq_sylvesterZeroOne_mulVec j z

/-! ### 4. Concrete Sharpness and Non-Vacuity Witnesses at $j = 1$ -/

/-- Explicit row-$0$ action of `Matrix.sylvesterZeroOne 1`: $(W_1 z)_0 = z_0 + z_1$. -/
theorem sylvesterZeroOne_one_mulVec_zero (z : Fin 2 → ℝ) :
    (sylvesterZeroOne 1 *ᵥ z) 0 = z 0 + z 1 := by
  change ∑ k : Fin 2, sylvesterZeroOne 1 0 k * z k = z 0 + z 1
  rw [Fin.sum_univ_two, sylvesterZeroOne_one_apply, sylvesterZeroOne_one_apply]
  norm_num

/-- Explicit row-$1$ action of `Matrix.sylvesterZeroOne 1`: $(W_1 z)_1 = z_0$. -/
theorem sylvesterZeroOne_one_mulVec_one (z : Fin 2 → ℝ) :
    (sylvesterZeroOne 1 *ᵥ z) 1 = z 0 := by
  change ∑ k : Fin 2, sylvesterZeroOne 1 1 k * z k = z 0
  rw [Fin.sum_univ_two, sylvesterZeroOne_one_apply, sylvesterZeroOne_one_apply]
  norm_num

/-- **Sharpness and $z_0$-exclusion witness at $j = 1$**: for $z = (1, -2)$ on $\mathrm{Fin}\, 2$,
`Matrix.sylvesterZeroOne 1` satisfies $\|W_1 z\|_2^2 = 2 = \frac{2^1}{4} \sum_{k \neq 0} z_k^2$
(exact equality in `Matrix.mul_sum_sq_erase_zero_le_sum_sq_sylvesterZeroOne_mulVec`) while strictly
violating the full-sum bound $\|W_1 z\|_2^2 = 2 < \frac{5}{2} = \frac{2^1}{4} (z_0^2 + z_1^2)$. -/
theorem sylvesterZeroOne_one_sharp_witness :
    let z : Fin 2 → ℝ := fun i ↦ if i = 0 then (1 : ℝ) else -2
    ∑ i : Fin 2, (sylvesterZeroOne 1 *ᵥ z) i ^ 2 = 2 ∧
      ∑ i : Fin 2, (sylvesterZeroOne 1 *ᵥ z) i ^ 2 =
        ((2 ^ 1 : ℝ) / 4) * ∑ k ∈ Finset.univ.erase (0 : Fin 2), (z k) ^ 2 ∧
      ∑ i : Fin 2, (sylvesterZeroOne 1 *ᵥ z) i ^ 2 <
        ((2 ^ 1 : ℝ) / 4) * ∑ k : Fin 2, (z k) ^ 2 := by
  intro z
  have hz0 : z 0 = 1 := rfl
  have hz1 : z 1 = -2 := rfl
  have hlhs : ∑ i : Fin 2, (sylvesterZeroOne 1 *ᵥ z) i ^ 2 = 2 := by
    rw [Fin.sum_univ_two, sylvesterZeroOne_one_mulVec_zero, sylvesterZeroOne_one_mulVec_one,
      hz0, hz1]
    norm_num
  have herase : ∑ k ∈ Finset.univ.erase (0 : Fin 2), (z k) ^ 2 = 4 := by
    have hadd := Finset.add_sum_erase (Finset.univ : Finset (Fin 2)) (fun k ↦ (z k) ^ 2)
      (Finset.mem_univ 0)
    rw [Fin.sum_univ_two, hz0, hz1] at hadd
    linarith
  have hfull : ∑ k : Fin 2, (z k) ^ 2 = 5 := by
    rw [Fin.sum_univ_two, hz0, hz1]
    norm_num
  refine ⟨hlhs, ?_, ?_⟩
  · rw [hlhs, herase]
    norm_num
  · rw [hlhs, hfull]
    norm_num

/-- Existential packaging of the $j = 1$ sharpness and $z_0$-exclusion witness on `Fin (2 ^ 1)`. -/
theorem exists_sylvesterZeroOne_one_sharp_witness :
    ∃ z : Fin (2 ^ 1) → ℝ,
      ∑ i : Fin (2 ^ 1), (sylvesterZeroOne 1 *ᵥ z) i ^ 2 = 2 ∧
        ∑ i : Fin (2 ^ 1), (sylvesterZeroOne 1 *ᵥ z) i ^ 2 =
          ((2 ^ 1 : ℝ) / 4) * ∑ k ∈ Finset.univ.erase (0 : Fin (2 ^ 1)), (z k) ^ 2 ∧
        ∑ i : Fin (2 ^ 1), (sylvesterZeroOne 1 *ᵥ z) i ^ 2 <
          ((2 ^ 1 : ℝ) / 4) * ∑ k : Fin (2 ^ 1), (z k) ^ 2 :=
  ⟨fun i ↦ if i = 0 then (1 : ℝ) else -2, sylvesterZeroOne_one_sharp_witness⟩

/-- **Strict positivity witness at $j = 1$**: for $z = (1, 0)$ supported solely on coordinate $0$,
$\|W_1 z\|_2^2 = 2 > 0$ even though $\sum_{k \neq 0} z_k^2 = 0$. -/
theorem sylvesterZeroOne_one_pos_witness :
    let z : Fin 2 → ℝ := fun i ↦ if i = 0 then (1 : ℝ) else 0
    ∑ i : Fin 2, (sylvesterZeroOne 1 *ᵥ z) i ^ 2 = 2 ∧
      0 < ∑ i : Fin 2, (sylvesterZeroOne 1 *ᵥ z) i ^ 2 := by
  intro z
  have hz0 : z 0 = 1 := rfl
  have hz1 : z 1 = 0 := rfl
  have hlhs : ∑ i : Fin 2, (sylvesterZeroOne 1 *ᵥ z) i ^ 2 = 2 := by
    rw [Fin.sum_univ_two, sylvesterZeroOne_one_mulVec_zero, sylvesterZeroOne_one_mulVec_one,
      hz0, hz1]
    norm_num
  exact ⟨hlhs, by linarith⟩

end Matrix
