module

public import PaperLib.LinearAlgebra.Determinant.Condensation
public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import PaperLib.NumericalAnalysis.LinearAlgebra.InPlaceLU

import PaperLib.NumericalAnalysis.LinearAlgebra.Householder

/-!
# General Tridiagonal Matrices, the Thomas Algorithm, and Diagonal-Dominant Stability

General (nonsymmetric) `n × n` tridiagonal matrices, row diagonal-dominance criteria, the Thomas
`LU` algorithm, pivot non-breakdown and positivity under strict row diagonal dominance, Varah's
`ℓ_∞` stability bound, `O(n)` flop count, and `3 × 3` witnesses inside `namespace Matrix`.

## Main declarations

* `Matrix.tridiag`, `Matrix.tridiag_def`, `Matrix.tridiag_apply_self`, `Matrix.tridiag_subdiag`,
  `Matrix.tridiag_superdiag`, `Matrix.tridiag_eq_zero_of_dist_gt_one`, `Matrix.tridiag_transpose`,
  `Matrix.isTridiagonal_tridiag`, `Matrix.isTridiagonal_iff_exists_tridiag`,
  `Matrix.isSymm_tridiag_self`, `Matrix.mulVec_tridiag_apply`.
* `Matrix.offDiagRowSum_tridiag`, `Matrix.rowDomMargin_tridiag`,
  `Matrix.isRowDiagDominant_tridiag_iff`, `Matrix.isStrictlyRowDiagDominant_tridiag_iff`,
  `Matrix.isStrictlyRowDiagDominant_tridiag_of_bounds`, `Matrix.thomasPivotAux`,
  `Matrix.thomasPivots`, `Matrix.thomasForwardRhs`, `Matrix.thomasBackSubst`,
  `Matrix.thomasSolve`, `Matrix.thomasLowerFactor`, `Matrix.thomasUpperFactor`,
  `Matrix.thomasFlopCount`, `Matrix.thomasFlopCount_le`.
* `Matrix.thomasLowerFactor_isUnitLowerTriangular`, `Matrix.thomasUpperFactor_isUpperTriangular`,
  `Matrix.thomasLowerFactor_mul_thomasUpperFactor`, `Matrix.det_tridiag_eq_prod_thomasPivots`,
  `Matrix.tridiag_mulVec_thomasSolve`.
* `Matrix.norm_lt_norm_thomasPivots_of_isStrictlyRowDiagDominant`,
  `Matrix.norm_thomasPivots_pos_of_isStrictlyRowDiagDominant`,
  `Matrix.thomasPivots_ne_zero_of_isStrictlyRowDiagDominant`,
  `Matrix.thomasPivots_pos_of_isStrictlyRowDiagDominant`,
  `Matrix.abs_lt_thomasPivots_of_isStrictlyRowDiagDominant`,
  `Matrix.det_tridiag_pos_of_isStrictlyRowDiagDominant`,
  `Matrix.tridiag_mulVec_thomasSolve_of_isStrictlyRowDiagDominant`,
  `Matrix.thomasSolve_eq_inv_mulVec_of_isStrictlyRowDiagDominant`,
  `Matrix.norm_thomasSolve_le_of_pos_le_rowDomMargin`.
* `Matrix.exists_thomasPivots_zero_of_not_strictlyDiagDominant`,
  `Matrix.exists_isUnit_tridiag_thomasPivots_zero`.

## References

* Yuan Liu, Jianliang Qian, *High-order WENO-based semi-implicit Newton-type fast sweeping
  methods for static Hamilton-Jacobi equations*, arXiv:2608.01304 (2026) (source licensed under
  CC0 1.0).
-/

@[expose] public section

namespace Matrix

/-! ### 1. General Tridiagonal Matrices and Structural API -/

section TridiagZero

variable {R : Type*} [Zero R]

/-- General `n × n` tridiagonal matrix with main diagonal `a : Fin n → R`, subdiagonal
`b : Fin (n - 1) → R` at `(k + 1, k)`, and superdiagonal `c : Fin (n - 1) → R` at `(k, k + 1)`. -/
def tridiag (n : ℕ) (a : Fin n → R) (b c : Fin (n - 1) → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦
    if i = j then a i else if h₁ : i.val + 1 = j.val then c ⟨i.val, by omega⟩
    else if h₂ : j.val + 1 = i.val then b ⟨j.val, by omega⟩ else 0

/-- Definitional expansion of `Matrix.tridiag`. -/
theorem tridiag_def (n : ℕ) (a : Fin n → R) (b c : Fin (n - 1) → R) :
    tridiag n a b c = Matrix.of fun i j ↦
      if i = j then a i else if h₁ : i.val + 1 = j.val then c ⟨i.val, by omega⟩
      else if h₂ : j.val + 1 = i.val then b ⟨j.val, by omega⟩ else 0 := rfl

private lemma tridiag_apply_eq {n : ℕ} (a : Fin n → R) (b c : Fin (n - 1) → R) (i j : Fin n) :
    tridiag n a b c i j =
      if i = j then a i else if h₁ : i.val + 1 = j.val then c ⟨i.val, by omega⟩
      else if h₂ : j.val + 1 = i.val then b ⟨j.val, by omega⟩ else 0 := rfl

@[simp, grind =] theorem tridiag_apply_self {n : ℕ} (a : Fin n → R) (b c : Fin (n - 1) → R)
    (i : Fin n) : tridiag n a b c i i = a i := by simp [tridiag_apply_eq]

/-- Diagonal vector of `Matrix.tridiag`. -/
theorem tridiag_diag {n : ℕ} (a : Fin n → R) (b c : Fin (n - 1) → R) :
    diag (tridiag n a b c) = a := funext (tridiag_apply_self a b c)

@[simp, grind =] theorem tridiag_subdiag {n : ℕ} (a : Fin n → R) (b c : Fin (n - 1) → R)
    (i : Fin (n - 1)) : tridiag n a b c ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩ = b i := by
  rw [tridiag_apply_eq]; split_ifs with h0 h1 h2
  exacts [absurd h0 (Fin.ne_of_val_ne (by dsimp; omega)), by dsimp at h1; omega, rfl, absurd rfl h2]

@[simp, grind =] theorem tridiag_superdiag {n : ℕ} (a : Fin n → R) (b c : Fin (n - 1) → R)
    (i : Fin (n - 1)) : tridiag n a b c ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ = c i := by
  rw [tridiag_apply_eq]; split_ifs with h0 h1
  exacts [absurd h0 (Fin.ne_of_val_ne (by dsimp; omega)), rfl, absurd rfl h1, absurd rfl h1]

/-- Entrywise evaluation of `Matrix.tridiag` when `i ≠ j`, `i + 1 ≠ j`, and `j + 1 ≠ i`. -/
theorem tridiag_apply_of_not_adj {n : ℕ} (a : Fin n → R) (b c : Fin (n - 1) → R)
    {i j : Fin n} (hij : i ≠ j) (h1 : i.val + 1 ≠ j.val) (h2 : j.val + 1 ≠ i.val) :
    tridiag n a b c i j = 0 := by
  rw [tridiag_apply_eq]; simp only [hij, h1, h2, ↓reduceIte, ↓reduceDIte]

/-- Every matrix constructed via `Matrix.tridiag` satisfies `Matrix.IsTridiagonal`. -/
@[simp] theorem isTridiagonal_tridiag {n : ℕ} (a : Fin n → R) (b c : Fin (n - 1) → R) :
    (tridiag n a b c).IsTridiagonal := by
  rw [isTridiagonal_iff]; intro i j hij
  exact tridiag_apply_of_not_adj a b c (Fin.ne_of_val_ne (by omega)) (by omega) (by omega)

/-- Entries of `Matrix.tridiag` at distance `|i - j| > 1` vanish. -/
theorem tridiag_eq_zero_of_dist_gt_one {n : ℕ} (a : Fin n → R) (b c : Fin (n - 1) → R)
    {i j : Fin n} (h : 1 < ((i : ℤ) - (j : ℤ)).natAbs) : tridiag n a b c i j = 0 :=
  isTridiagonal_iff_natAbs.mp (isTridiagonal_tridiag a b c) i j h

@[simp, grind =] theorem tridiag_transpose {n : ℕ} (a : Fin n → R) (b c : Fin (n - 1) → R) :
    (tridiag n a b c)ᵀ = tridiag n a c b := by
  ext i j; rw [transpose_apply, tridiag_apply_eq, tridiag_apply_eq]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    by_cases h1 : i.val + 1 = j.val
    · simp [hij, hji, h1, show j.val + 1 ≠ i.val by omega]
    · by_cases h2 : j.val + 1 = i.val <;> simp [hij, hji, h1, h2]

/-- A square matrix on `Fin n` is tridiagonal iff it is of the form `Matrix.tridiag n a b c`. -/
theorem isTridiagonal_iff_exists_tridiag {n : ℕ} {A : Matrix (Fin n) (Fin n) R} :
    A.IsTridiagonal ↔ ∃ a b c, A = tridiag n a b c := by
  refine ⟨fun hA ↦ ?_, fun ⟨a, b, c, h⟩ ↦ h ▸ isTridiagonal_tridiag a b c⟩
  refine ⟨fun i ↦ A i i, fun i ↦ A ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩,
    fun i ↦ A ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩, ?_⟩
  ext ⟨iv, hiv⟩ ⟨jv, hjv⟩; rw [tridiag_apply_eq]; split_ifs with h0 h1 h2
  · simp [h0]
  · dsimp only at h1; congr 1; exact Fin.ext (by dsimp only; omega)
  · dsimp only at h2; congr 1; exact Fin.ext (by dsimp only; omega)
  · dsimp only at h1 h2; exact isTridiagonal_iff.mp hA ⟨iv, hiv⟩ ⟨jv, hjv⟩
      (by have hne : iv ≠ jv := fun h ↦ h0 (Fin.ext h); dsimp; omega)

end TridiagZero

/-- When the sub- and superdiagonal match, `Matrix.tridiag n a b b` is symmetric (`IsSymm`). -/
theorem isSymm_tridiag_self {n : ℕ} {R : Type*} [Zero R] (a : Fin n → R) (b : Fin (n - 1) → R) :
    (tridiag n a b b).IsSymm := tridiag_transpose a b b

private lemma sum_fin_tridiag_support {n : ℕ} {M : Type*} [AddCommMonoid M]
    (f : Fin n → M) (i : Fin n)
    (hf : ∀ j : Fin n, j ≠ i → i.val + 1 ≠ j.val → j.val + 1 ≠ i.val → f j = 0) :
    (∑ j : Fin n, f j) = (if h : 0 < i.val then f ⟨i.val - 1, by omega⟩ else 0) +
      f i + (if h : i.val + 1 < n then f ⟨i.val + 1, h⟩ else 0) := by
  have hsplit : (∑ j : Fin n, f j) =
      (∑ j : Fin n, if j.val + 1 = i.val then f j else 0) + (∑ j : Fin n, if j =
          i then f j else 0) +
        (∑ j : Fin n, if i.val + 1 = j.val then f j else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h1 : j.val + 1 = i.val
    · simp [h1, Fin.ne_of_val_ne (by omega : j.val ≠ i.val), show i.val + 1 ≠ j.val by omega]
    · by_cases hne : j = i
      · subst hne; simp
      · by_cases h2 : i.val + 1 = j.val <;> simp [h1, hne, h2, hf j hne _ h1]
  rw [hsplit]; congr 1
  · congr 1
    · split_ifs with hi0
      · rw [Finset.sum_eq_single ⟨i.val - 1, by omega⟩ (fun j _ hj ↦
            ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (by dsimp; omega)) hj)
          fun hm ↦ absurd (Finset.mem_univ _) hm]
        simp [show i.val - 1 + 1 = i.val by omega]
      · exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
    · simp
  · split_ifs with hin
    · rw [Finset.sum_eq_single ⟨i.val + 1, hin⟩ (fun j _ hj ↦
          ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h.symm) hj)
        fun hm ↦ absurd (Finset.mem_univ _) hm]; simp
    · exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega

/-- Row-wise matrix-vector action of `Matrix.tridiag`:
`(tridiag n a b c *ᵥ x) i = b (i - 1) * x (i - 1) + a i * x i + c i * x (i + 1)` with boundary
terms omitted at `i = 0` and `i = n - 1`. -/
theorem mulVec_tridiag_apply {n : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    (a : Fin n → R) (b c : Fin (n - 1) → R) (x : Fin n → R) (i : Fin n) :
    (tridiag n a b c *ᵥ x) i =
      (if h : 0 < i.val then b ⟨i.val - 1, by omega⟩ * x ⟨i.val - 1, by omega⟩ else 0) +
        a i * x i + (if h : i.val + 1 < n then c ⟨i.val, by omega⟩ * x ⟨i.val + 1, h⟩ else 0) := by
  rw [mulVec, dotProduct, sum_fin_tridiag_support (fun j ↦ tridiag n a b c i j * x j) i
    (fun j hj h1 h2 ↦ by rw [tridiag_apply_of_not_adj a b c hj.symm h1 h2, zero_mul]),
    tridiag_apply_self]
  congr 1
  · congr 1; split_ifs with hi0
    · have hsub := tridiag_subdiag a b c ⟨i.val - 1, by omega⟩
      rw [show (⟨i.val - 1 + 1, by omega⟩ : Fin n) = i from Fin.ext (by dsimp; omega)] at hsub
      rw [hsub]
    · rfl
  · split_ifs with hin
    · rw [tridiag_superdiag a b c ⟨i.val, by omega⟩]
    · rfl

/-! ### 2. Row Diagonal Dominance Criteria -/

section RowDiagDominance

variable {R : Type*} [SeminormedAddCommGroup R]

/-- Exact off-diagonal row sum of `Matrix.tridiag n a b c` at row `i`. -/
theorem offDiagRowSum_tridiag {n : ℕ} (a : Fin n → R) (b c : Fin (n - 1) → R) (i : Fin n) :
    (tridiag n a b c).offDiagRowSum i = (if h : 0 < i.val then ‖b ⟨i.val - 1, by omega⟩‖ else 0) +
      (if h : i.val + 1 < n then ‖c ⟨i.val, by omega⟩‖ else 0) := by
  let g : Fin n → ℝ := fun j ↦ if j = i then 0 else ‖tridiag n a b c i j‖
  have hfilt : (tridiag n a b c).offDiagRowSum i = ∑ j : Fin n, g j := by
    rw [offDiagRowSum_def, ← Finset.add_sum_erase Finset.univ g (Finset.mem_univ i),
      show g i = 0 by simp [g], zero_add]
    exact Finset.sum_congr rfl fun j hj ↦
      (ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hj).1).symm
  rw [hfilt, sum_fin_tridiag_support g i
    (fun j hj h1 h2 ↦ by simp [g, hj, tridiag_apply_of_not_adj a b c hj.symm h1 h2]),
    show g i = 0 by simp [g], add_zero]
  congr 1
  · split_ifs with hi0
    · have hsub := tridiag_subdiag a b c ⟨i.val - 1, by omega⟩
      rw [show (⟨i.val - 1 + 1, by omega⟩ : Fin n) = i from Fin.ext (by dsimp; omega)] at hsub
      dsimp only [g]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Fin.ne_of_val_ne (by dsimp; omega)), hsub]
    · rfl
  · split_ifs with hin
    · dsimp only [g]; rw [ite_eq_right_iff.mpr fun h ↦
        absurd h (Fin.ne_of_val_ne (by dsimp; omega)), tridiag_superdiag a b c ⟨i.val, by omega⟩]
    · rfl

/-- Exact row diagonal-dominance margin of `Matrix.tridiag n a b c` at row `i`. -/
theorem rowDomMargin_tridiag {n : ℕ} (a : Fin n → R) (b c : Fin (n - 1) → R) (i : Fin n) :
    (tridiag n a b c).rowDomMargin i = ‖a i‖ - ((if h : 0 < i.val then ‖b ⟨i.val - 1, by omega⟩‖
      else 0) + (if h : i.val + 1 < n then ‖c ⟨i.val, by omega⟩‖ else 0)) := by
  rw [rowDomMargin_def, offDiagRowSum_tridiag, tridiag_apply_self]

/-- Characterization of weak row diagonal dominance for `Matrix.tridiag`. -/
theorem isRowDiagDominant_tridiag_iff {n : ℕ} (a : Fin n → R) (b c : Fin (n - 1) → R) :
    (tridiag n a b c).IsRowDiagDominant ↔ ∀ i : Fin n, (if h : 0 < i.val then
      ‖b ⟨i.val - 1, by omega⟩‖ else 0) + (if h : i.val + 1 < n then ‖c ⟨i.val, by omega⟩‖ else 0) ≤
        ‖a i‖ := by simp only [isRowDiagDominant_iff, offDiagRowSum_tridiag, tridiag_apply_self]

/-- Characterization of strict row diagonal dominance for `Matrix.tridiag`. -/
theorem isStrictlyRowDiagDominant_tridiag_iff {n : ℕ} (a : Fin n → R) (b c : Fin (n - 1) → R) :
    (tridiag n a b c).IsStrictlyRowDiagDominant ↔ ∀ i : Fin n, (if h : 0 < i.val then
      ‖b ⟨i.val - 1, by omega⟩‖ else 0) + (if h : i.val + 1 < n then ‖c ⟨i.val, by omega⟩‖ else 0) <
        ‖a i‖ := by
  simp only [isStrictlyRowDiagDominant_iff, offDiagRowSum_tridiag, tridiag_apply_self]

/-- Boundary-interior sufficient criterion for strict row diagonal dominance of `Matrix.tridiag`
when `2 ≤ n`. -/
theorem isStrictlyRowDiagDominant_tridiag_of_bounds {n : ℕ} (hn : 2 ≤ n)
    {a : Fin n → R} {b c : Fin (n - 1) → R} (hfirst : ‖c ⟨0, by omega⟩‖ < ‖a ⟨0, by omega⟩‖)
    (hmid : ∀ k : Fin (n - 2),
      ‖b ⟨k.val, by omega⟩‖ + ‖c ⟨k.val + 1, by omega⟩‖ < ‖a ⟨k.val + 1, by omega⟩‖)
    (hlast : ‖b ⟨n - 2, by omega⟩‖ < ‖a ⟨n - 1, by omega⟩‖) :
    (tridiag n a b c).IsStrictlyRowDiagDominant := by
  rw [isStrictlyRowDiagDominant_tridiag_iff]; rintro ⟨iv, hiv⟩
  by_cases hi0 : iv = 0
  · subst hi0; simpa [show 0 + 1 < n by omega] using hfirst
  · by_cases hin : iv + 1 < n
    · have hk := hmid ⟨iv - 1, by omega⟩
      simp only [show iv - 1 + 1 = iv by omega] at hk; simpa [show 0 < iv by omega, hin] using hk
    · have hiv_eq : iv = n - 1 := by omega
      subst hiv_eq; simpa [show 0 < n - 1 by omega, show ¬ (n - 1 + 1 < n) by omega,
        show n - 1 - 1 = n - 2 by omega] using hlast

/-- For `n = 1`, `tridiag 1 a b c` is strictly row diagonally dominant iff `0 < ‖a 0‖`. -/
theorem isStrictlyRowDiagDominant_tridiag_one_iff (a : Fin 1 → R) (b c : Fin 0 → R) :
    (tridiag 1 a b c).IsStrictlyRowDiagDominant ↔ 0 < ‖a 0‖ := by
  rw [isStrictlyRowDiagDominant_tridiag_iff]
  exact ⟨fun h ↦ by simpa using h 0, fun h i ↦ by fin_cases i; simpa using h⟩

end RowDiagDominance

/-! ### 3. Thomas Algorithm Definitions, Recursive Equations, and Operation Count -/

section ThomasDefs

variable {K : Type*} [Field K]

/-- Auxiliary `ℕ`-indexed recursion computing the `k`-th modified Thomas pivot:
`w 0 = a 0` and `w (k + 1) = a (k + 1) - (b k * c k) / w k`. -/
def thomasPivotAux {n : ℕ} (a : Fin n → K) (b c : Fin (n - 1) → K) : ℕ → K
  | 0 => if h : 0 < n then a ⟨0, h⟩ else 0
  | k + 1 => if h : k + 1 < n then
      a ⟨k + 1, h⟩ - (b ⟨k, by omega⟩ * c ⟨k, by omega⟩) / thomasPivotAux a b c k else 0

@[simp] theorem thomasPivotAux_zero {n : ℕ} (h : 0 < n) (a : Fin n → K)
    (b c : Fin (n - 1) → K) : thomasPivotAux a b c 0 = a ⟨0, h⟩ := by simp [thomasPivotAux, h]

@[simp] theorem thomasPivotAux_succ {n : ℕ} {k : ℕ} (hk : k + 1 < n) (a : Fin n → K)
    (b c : Fin (n - 1) → K) : thomasPivotAux a b c (k + 1) = a ⟨k + 1, hk⟩ -
      (b ⟨k, by omega⟩ * c ⟨k, by omega⟩) / thomasPivotAux a b c k := by simp [thomasPivotAux, hk]

/-- Modified Thomas diagonal pivots `w : Fin n → K`: `w 0 = a 0`,
`w (k + 1) = a (k + 1) - (b k * c k) / w k`. -/
def thomasPivots {n : ℕ} (a : Fin n → K) (b c : Fin (n - 1) → K) (i : Fin n) : K :=
  thomasPivotAux a b c i.val

theorem thomasPivots_def {n : ℕ} (a : Fin n → K) (b c : Fin (n - 1) → K) :
    thomasPivots a b c = fun i ↦ thomasPivotAux a b c i.val := rfl

@[simp, grind =] theorem thomasPivots_zero {n : ℕ} [NeZero n] (a : Fin n → K)
    (b c : Fin (n - 1) → K) : thomasPivots a b c 0 = a 0 := by
  rw [thomasPivots, Fin.val_zero, thomasPivotAux_zero (NeZero.pos n)]; rfl

@[simp, grind =] theorem thomasPivots_succ {n : ℕ} (a : Fin n → K) (b c : Fin (n - 1) → K)
    (k : Fin (n - 1)) : thomasPivots a b c ⟨k.val + 1, by omega⟩ =
      a ⟨k.val + 1, by omega⟩ - (b k * c k) / thomasPivots a b c ⟨k.val, by omega⟩ := by
  rw [thomasPivots, thomasPivotAux_succ]; rfl

/-- Auxiliary `ℕ`-indexed recursion for the forward right-hand side sweep. -/
def thomasForwardRhsAux {n : ℕ} (a : Fin n → K) (b c : Fin (n - 1) → K)
    (d : Fin n → K) : ℕ → K
  | 0 => if h : 0 < n then d ⟨0, h⟩ else 0
  | k + 1 => if h : k + 1 < n then
      d ⟨k + 1, h⟩ - (b ⟨k, by omega⟩ / thomasPivotAux a b c k) * thomasForwardRhsAux a b c d k
    else 0

@[simp] theorem thomasForwardRhsAux_zero {n : ℕ} (h : 0 < n) (a : Fin n → K)
    (b c : Fin (n - 1) → K) (d : Fin n → K) : thomasForwardRhsAux a b c d 0 = d ⟨0, h⟩ := by
  simp [thomasForwardRhsAux, h]

@[simp] theorem thomasForwardRhsAux_succ {n : ℕ} {k : ℕ} (hk : k + 1 < n) (a : Fin n → K)
    (b c : Fin (n - 1) → K) (d : Fin n → K) : thomasForwardRhsAux a b c d (k + 1) = d ⟨k + 1, hk⟩ -
      (b ⟨k, by omega⟩ / thomasPivotAux a b c k) * thomasForwardRhsAux a b c d k := by
  simp [thomasForwardRhsAux, hk]

/-- Forward right-hand side sweep `y : Fin n → K`: `y 0 = d 0`,
`y (k + 1) = d (k + 1) - (b k / w k) * y k`. -/
def thomasForwardRhs {n : ℕ} (a : Fin n → K) (b c : Fin (n - 1) → K)
    (d : Fin n → K) (i : Fin n) : K := thomasForwardRhsAux a b c d i.val

theorem thomasForwardRhs_def {n : ℕ} (a : Fin n → K) (b c : Fin (n - 1) → K) (d : Fin n → K) :
    thomasForwardRhs a b c d = fun i ↦ thomasForwardRhsAux a b c d i.val := rfl

@[simp, grind =] theorem thomasForwardRhs_zero {n : ℕ} [NeZero n] (a : Fin n → K)
    (b c : Fin (n - 1) → K) (d : Fin n → K) : thomasForwardRhs a b c d 0 = d 0 := by
  rw [thomasForwardRhs, Fin.val_zero, thomasForwardRhsAux_zero (NeZero.pos n)]; rfl

@[simp, grind =] theorem thomasForwardRhs_succ {n : ℕ} (a : Fin n → K) (b c : Fin (n - 1) → K)
    (d : Fin n → K) (k : Fin (n - 1)) : thomasForwardRhs a b c d ⟨k.val + 1, by omega⟩ =
      d ⟨k.val + 1, by omega⟩ -
        (b k / thomasPivots a b c ⟨k.val, by omega⟩) *
          thomasForwardRhs a b c d ⟨k.val, by omega⟩ := by
  rw [thomasForwardRhs, thomasForwardRhsAux_succ]; rfl

/-- Auxiliary `ℕ`-indexed backward recursion computing entry `n - 1 - r` in back-substitution. -/
def thomasBackSubstAux {n : ℕ} (a : Fin n → K) (b c : Fin (n - 1) → K)
    (y : Fin n → K) : ℕ → K
  | 0 => if h : 0 < n then
      y ⟨n - 1, Nat.sub_lt h Nat.one_pos⟩ / thomasPivots a b c ⟨n - 1, Nat.sub_lt h Nat.one_pos⟩
    else 0
  | r + 1 => if h : r + 1 < n then let k := n - 1 - (r + 1)
      (y ⟨k, by omega⟩ - c ⟨k, by omega⟩ * thomasBackSubstAux a b c y r) /
        thomasPivots a b c ⟨k, by omega⟩ else 0

@[simp] theorem thomasBackSubstAux_zero {n : ℕ} (h : 0 < n) (a : Fin n → K)
    (b c : Fin (n - 1) → K) (y : Fin n → K) : thomasBackSubstAux a b c y 0 =
      y ⟨n - 1, Nat.sub_lt h Nat.one_pos⟩ /
        thomasPivots a b c ⟨n - 1, Nat.sub_lt h Nat.one_pos⟩ := by simp [thomasBackSubstAux, h]

@[simp] theorem thomasBackSubstAux_succ {n : ℕ} {r : ℕ} (hr : r + 1 < n) (a : Fin n → K)
    (b c : Fin (n - 1) → K) (y : Fin n → K) : thomasBackSubstAux a b c y (r + 1) =
      (y ⟨n - 1 - (r + 1), by omega⟩ - c ⟨n - 1 - (r + 1), by omega⟩ *
        thomasBackSubstAux a b c y r) / thomasPivots a b c ⟨n - 1 - (r + 1), by omega⟩ := by
  simp [thomasBackSubstAux, hr]

/-- Backward substitution `x : Fin n → K` solving `U *ᵥ x = y`:
`x (n - 1) = y (n - 1) / w (n - 1)` and `x k = (y k - c k * x (k + 1)) / w k`. -/
def thomasBackSubst {n : ℕ} (a : Fin n → K) (b c : Fin (n - 1) → K)
    (y : Fin n → K) (i : Fin n) : K := thomasBackSubstAux a b c y (n - 1 - i.val)

theorem thomasBackSubst_def {n : ℕ} (a : Fin n → K) (b c : Fin (n - 1) → K) (y : Fin n → K) :
    thomasBackSubst a b c y = fun i ↦ thomasBackSubstAux a b c y (n - 1 - i.val) := rfl

@[simp, grind =] theorem thomasBackSubst_last {n : ℕ} [NeZero n] (a : Fin n → K)
    (b c : Fin (n - 1) → K) (y : Fin n → K) :
    thomasBackSubst a b c y ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ =
      y ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ /
        thomasPivots a b c ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ := by
  rw [thomasBackSubst, Nat.sub_self, thomasBackSubstAux_zero (NeZero.pos n)]

@[simp, grind =] theorem thomasBackSubst_step {n : ℕ} (a : Fin n → K) (b c : Fin (n - 1) → K)
    (y : Fin n → K) (k : Fin (n - 1)) : thomasBackSubst a b c y ⟨k.val, by omega⟩ =
      (y ⟨k.val, by omega⟩ - c k * thomasBackSubst a b c y ⟨k.val + 1, by omega⟩) /
        thomasPivots a b c ⟨k.val, by omega⟩ := by
  rw [thomasBackSubst, thomasBackSubst]; have hk_lt : k.val < n - 1 := k.isLt; dsimp only
  rw [show n - 1 - k.val = (n - 1 - (k.val + 1)) + 1 by omega, thomasBackSubstAux_succ (by omega)]
  simp [show n - 1 - ((n - 1 - (k.val + 1)) + 1) = k.val by omega]

/-- Combined Thomas algorithm solver `thomasSolve a b c d = x` for `tridiag n a b c *ᵥ x = d`. -/
def thomasSolve {n : ℕ} (a : Fin n → K) (b c : Fin (n - 1) → K) (d : Fin n → K) : Fin n → K :=
  thomasBackSubst a b c (thomasForwardRhs a b c d)

theorem thomasSolve_def {n : ℕ} (a : Fin n → K) (b c : Fin (n - 1) → K) (d : Fin n → K) :
    thomasSolve a b c d = thomasBackSubst a b c (thomasForwardRhs a b c d) := rfl

/-- Unit lower bidiagonal Thomas LU factor `L` with `1` on the diagonal and `b k / w k` on
the subdiagonal `(k + 1, k)`. -/
def thomasLowerFactor {n : ℕ} (a : Fin n → K) (b c : Fin (n - 1) → K) :
    Matrix (Fin n) (Fin n) K := Matrix.of fun i j ↦ if i = j then 1 else
  if h : j.val + 1 = i.val then b ⟨j.val, by omega⟩ / thomasPivots a b c ⟨j.val, by omega⟩ else 0

theorem thomasLowerFactor_def {n : ℕ} (a : Fin n → K) (b c : Fin (n - 1) → K) :
    thomasLowerFactor a b c = Matrix.of fun i j ↦ if i = j then 1 else
      if h : j.val + 1 =
          i.val then b ⟨j.val, by omega⟩ / thomasPivots a b c ⟨j.val, by omega⟩ else 0 := rfl

private lemma thomasLowerFactor_apply_eq {n : ℕ} (a : Fin n → K) (b c : Fin (n - 1) → K)
    (i j : Fin n) : thomasLowerFactor a b c i j = if i = j then 1 else
      if h : j.val + 1 =
          i.val then b ⟨j.val, by omega⟩ / thomasPivots a b c ⟨j.val, by omega⟩ else 0 := rfl

@[simp, grind =] theorem thomasLowerFactor_apply_self {n : ℕ} (a : Fin n → K)
    (b c : Fin (n - 1) → K) (i : Fin n) : thomasLowerFactor a b c i i = 1 := by
  simp [thomasLowerFactor_apply_eq]

@[simp, grind =] theorem thomasLowerFactor_subdiag {n : ℕ} (a : Fin n → K)
    (b c : Fin (n - 1) → K) (k : Fin (n - 1)) :
    thomasLowerFactor a b c ⟨k.val + 1, by omega⟩ ⟨k.val, by omega⟩ =
      b k / thomasPivots a b c ⟨k.val, by omega⟩ := by
  rw [thomasLowerFactor_apply_eq]; split_ifs with h0 h1
  · exfalso; exact Fin.ne_of_val_ne (by dsimp; omega) h0
  · rfl
  · exact absurd rfl h1

/-- Off-band entries of `Matrix.thomasLowerFactor` vanish. -/
theorem thomasLowerFactor_apply_of_ne {n : ℕ} (a : Fin n → K) (b c : Fin (n - 1) → K)
    {i j : Fin n} (hij : i ≠ j) (h : j.val + 1 ≠ i.val) : thomasLowerFactor a b c i j = 0 := by
  rw [thomasLowerFactor_apply_eq]; simp [hij, h]

/-- Upper bidiagonal Thomas LU factor `U` with modified pivots `w i` on the diagonal and `c k` on
the superdiagonal `(k, k + 1)`. -/
def thomasUpperFactor {n : ℕ} (a : Fin n → K) (b c : Fin (n - 1) → K) :
    Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j ↦
    if i = j then thomasPivots a b c i else if h : i.val + 1 = j.val then c ⟨i.val, by omega⟩ else 0

theorem thomasUpperFactor_def {n : ℕ} (a : Fin n → K) (b c : Fin (n - 1) → K) :
    thomasUpperFactor a b c = Matrix.of fun i j ↦ if i = j then thomasPivots a b c i
      else if h : i.val + 1 = j.val then c ⟨i.val, by omega⟩ else 0 := rfl

private lemma thomasUpperFactor_apply_eq {n : ℕ} (a : Fin n → K) (b c : Fin (n - 1) → K)
    (i j : Fin n) : thomasUpperFactor a b c i j =
      if i = j then thomasPivots a b c i else if h : i.val + 1 =
          j.val then c ⟨i.val, by omega⟩ else 0 :=
  rfl

@[simp, grind =] theorem thomasUpperFactor_apply_self {n : ℕ} (a : Fin n → K)
    (b c : Fin (n - 1) → K) (i : Fin n) :
    thomasUpperFactor a b c i i = thomasPivots a b c i := by simp [thomasUpperFactor_apply_eq]

@[simp, grind =] theorem thomasUpperFactor_superdiag {n : ℕ} (a : Fin n → K)
    (b c : Fin (n - 1) → K) (k : Fin (n - 1)) :
    thomasUpperFactor a b c ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩ = c k := by
  rw [thomasUpperFactor_apply_eq]; split_ifs with h0 h1
  · exfalso; exact Fin.ne_of_val_ne (by dsimp; omega) h0
  · rfl
  · exact absurd rfl h1

/-- Off-band entries of `Matrix.thomasUpperFactor` vanish. -/
theorem thomasUpperFactor_apply_of_ne {n : ℕ} (a : Fin n → K) (b c : Fin (n - 1) → K)
    {i j : Fin n} (hij : i ≠ j) (h : i.val + 1 ≠ j.val) : thomasUpperFactor a b c i j = 0 := by
  rw [thomasUpperFactor_apply_eq]; simp [hij, h]

end ThomasDefs

section ThomasFlops

/-- Arithmetic operation count (scalar flops) of the Thomas algorithm in dimension `n`:
`0` for `n = 0`, and `5(n - 1) + 1 + 3(n - 1) = 8(n - 1) + 1` for `n ≥ 1`. -/
def thomasFlopCount (n : ℕ) : ℕ := if n = 0 then 0 else 8 * (n - 1) + 1

theorem thomasFlopCount_def (n : ℕ) :
    thomasFlopCount n = if n = 0 then 0 else 8 * (n - 1) + 1 := rfl

@[simp] theorem thomasFlopCount_zero : thomasFlopCount 0 = 0 := rfl

@[simp] theorem thomasFlopCount_one : thomasFlopCount 1 = 1 := rfl

/-- Closed form `8 * (n - 1) + 1` for `Matrix.thomasFlopCount` when `2 ≤ n`. -/
theorem thomasFlopCount_eq_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    thomasFlopCount n = 8 * (n - 1) + 1 := by
  rw [thomasFlopCount_def]; simp [show n ≠ 0 by omega]

/-- Linear complexity bound `thomasFlopCount n ≤ 8 * n` for all dimensions `n : ℕ`. -/
theorem thomasFlopCount_le (n : ℕ) : thomasFlopCount n ≤ 8 * n := by
  rw [thomasFlopCount_def]; split_ifs <;> omega

end ThomasFlops

/-! ### 4. Exact LU Factorization, Determinant Formula, and Linear Solve -/

section ThomasLU

variable {K : Type*} [Field K]

/-- The Thomas lower factor `Matrix.thomasLowerFactor a b c` is unit lower triangular. -/
theorem thomasLowerFactor_isUnitLowerTriangular {n : ℕ} (a : Fin n → K) (b c : Fin (n - 1) → K) :
    (thomasLowerFactor a b c).IsUnitLowerTriangular := by
  rw [isUnitLowerTriangular_def]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ thomasLowerFactor_apply_self a b c i⟩
  have hlt : i.val < j.val := hij
  exact thomasLowerFactor_apply_of_ne a b c (Fin.ne_of_val_ne (by omega)) (by omega)

/-- The Thomas upper factor `Matrix.thomasUpperFactor a b c` is upper triangular. -/
theorem thomasUpperFactor_isUpperTriangular {n : ℕ} (a : Fin n → K) (b c : Fin (n - 1) → K) :
    (thomasUpperFactor a b c).IsUpperTriangular := by
  intro i j hij; have hlt : j.val < i.val := hij
  exact thomasUpperFactor_apply_of_ne a b c (Fin.ne_of_val_ne (by omega)) (by omega)

private lemma sum_thomasLower_mul {n : ℕ} (a : Fin n → K) (b c : Fin (n - 1) → K)
    (f : Fin n → K) (i : Fin n) : (∑ m : Fin n, thomasLowerFactor a b c i m * f m) =
      (if h : 0 < i.val then (b ⟨i.val - 1, by omega⟩ / thomasPivots a b c ⟨i.val - 1, by omega⟩) *
        f ⟨i.val - 1, by omega⟩ else 0) + f i := by
  have hsum := sum_fin_tridiag_support (fun m ↦ thomasLowerFactor a b c i m * f m) i
    (fun m hm _ h2 ↦ by rw [thomasLowerFactor_apply_of_ne a b c hm.symm h2, zero_mul])
  have hsup0 : (if h : i.val + 1 < n then
      thomasLowerFactor a b c i ⟨i.val + 1, h⟩ * f ⟨i.val + 1, h⟩ else 0) = 0 := by
    split_ifs with hin <;> [rw [thomasLowerFactor_apply_of_ne a b c
      (Fin.ne_of_val_ne (by dsimp; omega)) (by dsimp; omega), zero_mul]; rfl]
  rw [hsum, hsup0, add_zero, thomasLowerFactor_apply_self, one_mul]
  congr 1; split_ifs with hi0
  · have hsub := thomasLowerFactor_subdiag a b c ⟨i.val - 1, by omega⟩
    rw [show (⟨i.val - 1 + 1, by omega⟩ : Fin n) = i from Fin.ext (by dsimp; omega)] at hsub
    rw [hsub]
  · rfl

private lemma sum_thomasUpper_mul {n : ℕ} (a : Fin n → K) (b c : Fin (n - 1) → K)
    (f : Fin n → K) (i : Fin n) :
    (∑ m : Fin n, thomasUpperFactor a b c i m * f m) = thomasPivots a b c i * f i +
      (if h : i.val + 1 < n then c ⟨i.val, by omega⟩ * f ⟨i.val + 1, h⟩ else 0) := by
  have hsum := sum_fin_tridiag_support (fun m ↦ thomasUpperFactor a b c i m * f m) i
    (fun m hm h1 _ ↦ by rw [thomasUpperFactor_apply_of_ne a b c hm.symm h1, zero_mul])
  have hsub0 : (if h : 0 < i.val then
      thomasUpperFactor a b c i ⟨i.val - 1, by omega⟩ * f ⟨i.val - 1, by omega⟩ else 0) = 0 := by
    split_ifs with hi0 <;> [rw [thomasUpperFactor_apply_of_ne a b c
      (Fin.ne_of_val_ne (by dsimp; omega)) (by dsimp; omega), zero_mul]; rfl]
  rw [hsum, hsub0, zero_add, thomasUpperFactor_apply_self]
  congr 1; split_ifs with hin
  · rw [thomasUpperFactor_superdiag a b c ⟨i.val, by omega⟩]
  · rfl

/-- **Exact Thomas LU factorization**: whenever all modified Thomas pivots `thomasPivots a b c k`
are nonzero, `thomasLowerFactor a b c * thomasUpperFactor a b c = tridiag n a b c`. -/
theorem thomasLowerFactor_mul_thomasUpperFactor {n : ℕ} {a : Fin n → K} {b c : Fin (n - 1) → K}
    (hw : ∀ k, thomasPivots a b c k ≠ 0) :
    thomasLowerFactor a b c * thomasUpperFactor a b c = tridiag n a b c := by
  ext ⟨iv, hiv⟩ ⟨jv, hjv⟩; rw [Matrix.mul_apply, sum_thomasLower_mul]
  rcases iv with _ | k
  · simp only [lt_irrefl, ↓reduceDIte, zero_add]
    by_cases hj0 : jv = 0
    · subst hj0; simp [thomasPivots, thomasPivotAux_zero hiv]
    · by_cases hj1 : jv = 1
      · subst hj1
        exact (thomasUpperFactor_superdiag a b c ⟨0, by omega⟩).trans
          (tridiag_superdiag a b c ⟨0, by omega⟩).symm
      · rw [thomasUpperFactor_apply_of_ne a b c (Fin.ne_of_val_ne (by dsimp; omega))
          (by dsimp; omega), tridiag_apply_of_not_adj a b c (Fin.ne_of_val_ne (by dsimp; omega))
          (by dsimp; omega) (by dsimp; omega)]
  · have hwk : thomasPivots a b c ⟨k, by omega⟩ ≠ 0 := hw _
    have hwpiv := thomasPivots_succ a b c ⟨k, by omega⟩; dsimp only at hwpiv
    simp only [Nat.succ_pos, ↓reduceDIte, Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
    by_cases hjk : jv = k
    · subst jv
      have hU2 : thomasUpperFactor a b c ⟨k + 1, hiv⟩ ⟨k, hjv⟩ = 0 :=
        thomasUpperFactor_apply_of_ne a b c (Fin.ne_of_val_ne (by dsimp; omega)) (by dsimp; omega)
      rw [hU2, add_zero, show (⟨k, hjv⟩ : Fin n) = ⟨(⟨k, by omega⟩ : Fin (n - 1)).val, by omega⟩
        from rfl, thomasUpperFactor_apply_self, div_mul_cancel₀ _ hwk,
        tridiag_subdiag a b c ⟨k, by omega⟩]
    · by_cases hjk1 : jv = k + 1
      · subst hjk1; rw [thomasUpperFactor_superdiag a b c ⟨k, by omega⟩,
          thomasUpperFactor_apply_self, tridiag_apply_self, hwpiv]; field_simp [hwk]; ring
      · by_cases hjk2 : jv = k + 2
        · subst hjk2; rw [thomasUpperFactor_apply_of_ne a b c (Fin.ne_of_val_ne (by dsimp; omega))
            (by dsimp; omega), mul_zero, zero_add,
            thomasUpperFactor_superdiag a b c ⟨k + 1, by omega⟩,
            tridiag_superdiag a b c ⟨k + 1, by omega⟩]
        · rw [thomasUpperFactor_apply_of_ne a b c (Fin.ne_of_val_ne (by dsimp; omega))
              (by dsimp; omega), thomasUpperFactor_apply_of_ne a b c
              (Fin.ne_of_val_ne (by dsimp; omega)) (by dsimp; omega),
            tridiag_apply_of_not_adj a b c (Fin.ne_of_val_ne (by dsimp; omega)) (by dsimp; omega)
              (by dsimp; omega), mul_zero, add_zero]

/-- **Determinant identity via Thomas pivots**: when all modified pivots are nonzero,
`(tridiag n a b c).det = ∏ k, thomasPivots a b c k`. -/
theorem det_tridiag_eq_prod_thomasPivots {n : ℕ} {a : Fin n → K} {b c : Fin (n - 1) → K}
    (hw : ∀ k, thomasPivots a b c k ≠ 0) :
    (tridiag n a b c).det = ∏ k : Fin n, thomasPivots a b c k := by
  rw [← thomasLowerFactor_mul_thomasUpperFactor hw, Matrix.det_mul,
    det_of_isUnitLowerTriangular (thomasLowerFactor_isUnitLowerTriangular a b c), one_mul,
    Matrix.det_of_isUpperTriangular (thomasUpperFactor_isUpperTriangular a b c)]
  exact Finset.prod_congr rfl fun k _ ↦ thomasUpperFactor_apply_self a b c k

/-- Forward sweep exactness: `thomasLowerFactor a b c *ᵥ thomasForwardRhs a b c d = d`. -/
theorem thomasLowerFactor_mulVec_thomasForwardRhs {n : ℕ} (a : Fin n → K)
    (b c : Fin (n - 1) → K) (d : Fin n → K) :
    thomasLowerFactor a b c *ᵥ thomasForwardRhs a b c d = d := by
  ext ⟨iv, hiv⟩; rw [mulVec, dotProduct, sum_thomasLower_mul]
  rcases iv with _ | k
  · simp [thomasForwardRhs, thomasForwardRhsAux_zero hiv]
  · have hsucc := thomasForwardRhs_succ a b c d ⟨k, by omega⟩
    simp only [Nat.succ_pos, ↓reduceDIte, Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
    dsimp only at hsucc; rw [hsucc]; ring

/-- Backward substitution exactness: when all modified pivots are nonzero,
`thomasUpperFactor a b c *ᵥ thomasBackSubst a b c y = y`. -/
theorem thomasUpperFactor_mulVec_thomasBackSubst {n : ℕ} {a : Fin n → K}
    {b c : Fin (n - 1) → K} (hw : ∀ k, thomasPivots a b c k ≠ 0) (y : Fin n → K) :
    thomasUpperFactor a b c *ᵥ thomasBackSubst a b c y = y := by
  ext ⟨iv, hiv⟩; rw [mulVec, dotProduct, sum_thomasUpper_mul]
  by_cases hin : iv + 1 < n
  · simp only [hin, ↓reduceDIte]
    have hstep := thomasBackSubst_step a b c y ⟨iv, by omega⟩
    dsimp only at hstep; rw [hstep, mul_div_cancel₀ _ (hw ⟨iv, hiv⟩), sub_add_cancel]
  · simp only [hin, ↓reduceDIte, add_zero]
    have : NeZero n := ⟨Nat.ne_zero_of_lt hiv⟩
    have hi_last : (⟨iv, hiv⟩ : Fin n) = ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hi_last, thomasBackSubst_last, ← hi_last, mul_div_cancel₀ _ (hw ⟨iv, hiv⟩)]

/-- **Exact linear solve correctness of the Thomas algorithm**: whenever all modified pivots
`thomasPivots a b c k` are nonzero, `tridiag n a b c *ᵥ thomasSolve a b c d = d`. -/
theorem tridiag_mulVec_thomasSolve {n : ℕ} {a : Fin n → K} {b c : Fin (n - 1) → K}
    (hw : ∀ k, thomasPivots a b c k ≠ 0) (d : Fin n → K) :
    tridiag n a b c *ᵥ thomasSolve a b c d = d := by
  rw [← thomasLowerFactor_mul_thomasUpperFactor hw, ← Matrix.mulVec_mulVec, thomasSolve_def,
    thomasUpperFactor_mulVec_thomasBackSubst hw, thomasLowerFactor_mulVec_thomasForwardRhs]

end ThomasLU

/-! ### 5. Pivot Stability, Real Positive Pivots, and Varah's `ℓ_∞` Bound -/

section PivotStability

variable {K : Type*} [NormedField K]

private lemma thomasPivotAux_norm_induction {n : ℕ} {a : Fin n → K} {b c : Fin (n - 1) → K}
    (hdom : (tridiag n a b c).IsStrictlyRowDiagDominant) : ∀ k : ℕ, k < n →
      0 < ‖thomasPivotAux a b c k‖ ∧
        ∀ hk1 : k + 1 < n, ‖c ⟨k, by omega⟩‖ < ‖thomasPivotAux a b c k‖ := by
  have hiff := (isStrictlyRowDiagDominant_tridiag_iff a b c).mp hdom; intro k; induction k with
  | zero =>
      intro hk; have h0 := hiff ⟨0, hk⟩; rw [thomasPivotAux_zero hk]
      simp only [Nat.not_lt_zero, ↓reduceDIte, zero_add] at h0
      by_cases hk1 : 0 + 1 < n
      · have h0' : ‖c ⟨0, by omega⟩‖ < ‖a ⟨0, hk⟩‖ := by simpa [hk1] using h0
        exact ⟨(norm_nonneg _).trans_lt h0', fun _ ↦ h0'⟩
      · exact ⟨by simpa [hk1] using h0, fun hc ↦ absurd hc hk1⟩
  | succ k ih =>
      intro hk1; obtain ⟨hwk_pos, hck_lt⟩ := ih (Nat.lt_of_succ_lt hk1)
      have hdiv_le : ‖(b ⟨k, by omega⟩ * c ⟨k, by omega⟩) / thomasPivotAux a b c k‖ ≤
          ‖b ⟨k, by omega⟩‖ := by
        rw [norm_div, norm_mul, mul_div_assoc]
        exact mul_le_of_le_one_right (norm_nonneg _) ((div_le_one hwk_pos).mpr (hck_lt hk1).le)
      have hrev : ‖a ⟨k + 1, hk1⟩‖ - ‖b ⟨k, by omega⟩‖ ≤ ‖thomasPivotAux a b c (k + 1)‖ := by
        rw [thomasPivotAux_succ hk1]; linarith [norm_sub_norm_le (a ⟨k + 1, hk1⟩)
          ((b ⟨k, by omega⟩ * c ⟨k, by omega⟩) / thomasPivotAux a b c k)]
      have hrow := hiff ⟨k + 1, hk1⟩; simp only [Nat.succ_pos, ↓reduceDIte] at hrow
      by_cases hk2 : k + 1 + 1 < n
      · have hlt : ‖c ⟨k + 1, by omega⟩‖ < ‖thomasPivotAux a b c (k + 1)‖ := by
          linarith [show ‖b ⟨k, by omega⟩‖ + ‖c ⟨k + 1, by omega⟩‖ < ‖a ⟨k + 1, hk1⟩‖ by
            simpa [hk2] using hrow]
        exact ⟨(norm_nonneg _).trans_lt hlt, fun _ ↦ hlt⟩
      · have hrow' : ‖b ⟨k, by omega⟩‖ < ‖a ⟨k + 1, hk1⟩‖ := by simpa [hk2] using hrow
        exact ⟨by linarith, fun hc ↦ absurd hc hk2⟩

/-- **Pivot stability theorem (superdiagonal domination)**: under strict row diagonal dominance
of `tridiag n a b c` over a normed field, `‖c k‖ < ‖thomasPivots a b c ⟨k.1, by omega⟩‖`. -/
theorem norm_lt_norm_thomasPivots_of_isStrictlyRowDiagDominant {n : ℕ} {a : Fin n → K}
    {b c : Fin (n - 1) → K} (hdom : (tridiag n a b c).IsStrictlyRowDiagDominant)
    (k : Fin (n - 1)) : ‖c k‖ < ‖thomasPivots a b c ⟨k.val, by omega⟩‖ :=
  (thomasPivotAux_norm_induction hdom k.val (by omega)).2 (by omega)

/-- **Pivot stability theorem (strictly positive norm)**: under strict row diagonal dominance of
`tridiag n a b c` over a normed field, every modified Thomas pivot satisfies `0 < ‖w k‖`. -/
theorem norm_thomasPivots_pos_of_isStrictlyRowDiagDominant {n : ℕ} {a : Fin n → K}
    {b c : Fin (n - 1) → K} (hdom : (tridiag n a b c).IsStrictlyRowDiagDominant) (k : Fin n) :
    0 < ‖thomasPivots a b c k‖ := (thomasPivotAux_norm_induction hdom k.val k.isLt).1

/-- Under strict row diagonal dominance over a normed field, every modified Thomas pivot is
nonzero (no breakdown occurs). -/
theorem thomasPivots_ne_zero_of_isStrictlyRowDiagDominant {n : ℕ} {a : Fin n → K}
    {b c : Fin (n - 1) → K} (hdom : (tridiag n a b c).IsStrictlyRowDiagDominant) (k : Fin n) :
    thomasPivots a b c k ≠ 0 :=
  norm_pos_iff.mp (norm_thomasPivots_pos_of_isStrictlyRowDiagDominant hdom k)

/-- **Unconditional Thomas solve under strict row diagonal dominance**: over any normed field,
strict row diagonal dominance guarantees `tridiag n a b c *ᵥ thomasSolve a b c d = d`. -/
theorem tridiag_mulVec_thomasSolve_of_isStrictlyRowDiagDominant {n : ℕ} {a : Fin n → K}
    {b c : Fin (n - 1) → K} (hdom : (tridiag n a b c).IsStrictlyRowDiagDominant)
    (d : Fin n → K) : tridiag n a b c *ᵥ thomasSolve a b c d = d :=
  tridiag_mulVec_thomasSolve (thomasPivots_ne_zero_of_isStrictlyRowDiagDominant hdom) d

/-- Over any normed field, under strict row diagonal dominance, `thomasSolve a b c d` coincides
with the inverse matrix-vector product `(tridiag n a b c)⁻¹ *ᵥ d`. -/
theorem thomasSolve_eq_inv_mulVec_of_isStrictlyRowDiagDominant {n : ℕ} {a : Fin n → K}
    {b c : Fin (n - 1) → K} (hdom : (tridiag n a b c).IsStrictlyRowDiagDominant)
    (d : Fin n → K) : thomasSolve a b c d = (tridiag n a b c)⁻¹ *ᵥ d := by
  have hdet : IsUnit (tridiag n a b c).det := hdom.det_ne_zero.isUnit
  calc thomasSolve a b c d = 1 *ᵥ thomasSolve a b c d := (one_mulVec _).symm
    _ = ((tridiag n a b c)⁻¹ * tridiag n a b c) *ᵥ thomasSolve a b c d := by
          rw [nonsing_inv_mul _ hdet]
    _ = (tridiag n a b c)⁻¹ *ᵥ (tridiag n a b c *ᵥ thomasSolve a b c d) := by rw [mulVec_mulVec]
    _ = (tridiag n a b c)⁻¹ *ᵥ d := by
          rw [tridiag_mulVec_thomasSolve_of_isStrictlyRowDiagDominant hdom]

/-- **Varah's `ℓ_∞` stability bound for the Thomas solve**: if `0 < δ` and every row dominance
margin of `tridiag n a b c` is at least `δ`, then `‖thomasSolve a b c d‖ ≤ δ⁻¹ * ‖d‖`. -/
theorem norm_thomasSolve_le_of_pos_le_rowDomMargin {n : ℕ} {a : Fin n → K}
    {b c : Fin (n - 1) → K} {δ : ℝ} (hδ : 0 < δ)
    (hA : ∀ i, δ ≤ (tridiag n a b c).rowDomMargin i) (d : Fin n → K) :
    ‖thomasSolve a b c d‖ ≤ δ⁻¹ * ‖d‖ := by
  have hdom := isStrictlyRowDiagDominant_of_pos_le_rowDomMargin hδ hA
  rw [thomasSolve_eq_inv_mulVec_of_isStrictlyRowDiagDominant hdom d]
  exact norm_inv_mulVec_le_of_pos_le_rowDomMargin hδ hA d

end PivotStability

section RealPositivePivots

private lemma thomasPivotAux_real_pos_induction {n : ℕ} {a : Fin n → ℝ} {b c : Fin (n - 1) → ℝ}
    (hdom : (tridiag n a b c).IsStrictlyRowDiagDominant) (ha : ∀ k, 0 < a k) :
    ∀ k : ℕ, k < n → 0 < thomasPivotAux a b c k ∧
        ∀ hk1 : k + 1 < n, |c ⟨k, by omega⟩| < thomasPivotAux a b c k := by
  have hiff := (isStrictlyRowDiagDominant_tridiag_iff a b c).mp hdom; intro k; induction k with
  | zero =>
      intro hk; have h0 := hiff ⟨0, hk⟩; have ha0 : 0 < a ⟨0, hk⟩ := ha ⟨0, hk⟩
      rw [thomasPivotAux_zero hk]
      simp only [Nat.not_lt_zero, ↓reduceDIte, zero_add, Real.norm_eq_abs, abs_of_pos ha0] at h0
      by_cases hk1 : 0 + 1 < n
      · exact ⟨ha0, fun _ ↦ by simpa [hk1] using h0⟩
      · exact ⟨ha0, fun hc ↦ absurd hc hk1⟩
  | succ k ih =>
      intro hk1; obtain ⟨hwk_pos, hck_lt⟩ := ih (Nat.lt_of_succ_lt hk1)
      have hfrac_le : (b ⟨k, by omega⟩ * c ⟨k, by omega⟩) / thomasPivotAux a b c k ≤
          |b ⟨k, by omega⟩| := by
        refine (le_abs_self _).trans ?_
        rw [abs_div, abs_mul, abs_of_pos hwk_pos, mul_div_assoc]
        exact mul_le_of_le_one_right (abs_nonneg _) ((div_le_one hwk_pos).mpr (hck_lt hk1).le)
      have ha_pos : 0 < a ⟨k + 1, hk1⟩ := ha ⟨k + 1, hk1⟩
      have hrow := hiff ⟨k + 1, hk1⟩
      simp only [Nat.succ_pos, ↓reduceDIte, Real.norm_eq_abs, abs_of_pos ha_pos] at hrow
      have hw_ge : a ⟨k + 1, hk1⟩ - |b ⟨k, by omega⟩| ≤ thomasPivotAux a b c (k + 1) := by
        rw [thomasPivotAux_succ hk1]; linarith
      by_cases hk2 : k + 1 + 1 < n
      · have hlt : |c ⟨k + 1, by omega⟩| < thomasPivotAux a b c (k + 1) := by
          linarith [show |b ⟨k, by omega⟩| + |c ⟨k + 1, by omega⟩| < a ⟨k + 1, hk1⟩ by
            simpa [hk2] using hrow]
        exact ⟨(abs_nonneg _).trans_lt hlt, fun _ ↦ hlt⟩
      · have hrow' : |b ⟨k, by omega⟩| < a ⟨k + 1, hk1⟩ := by simpa [hk2] using hrow
        exact ⟨by linarith, fun hc ↦ absurd hc hk2⟩

/-- **Real positive pivot preservation**: over `ℝ`, strict row diagonal dominance of
`tridiag n a b c` together with `0 < a k` implies `0 < thomasPivots a b c k`. -/
theorem thomasPivots_pos_of_isStrictlyRowDiagDominant {n : ℕ} {a : Fin n → ℝ}
    {b c : Fin (n - 1) → ℝ} (hdom : (tridiag n a b c).IsStrictlyRowDiagDominant)
    (ha : ∀ k, 0 < a k) (k : Fin n) : 0 < thomasPivots a b c k :=
  (thomasPivotAux_real_pos_induction hdom ha k.val k.isLt).1

/-- Over `ℝ`, under strict row diagonal dominance and `0 < a k`, every superdiagonal magnitude is
strictly bounded by the corresponding modified pivot: `|c k| < thomasPivots a b c ⟨k.1, _⟩`. -/
theorem abs_lt_thomasPivots_of_isStrictlyRowDiagDominant {n : ℕ} {a : Fin n → ℝ}
    {b c : Fin (n - 1) → ℝ} (hdom : (tridiag n a b c).IsStrictlyRowDiagDominant)
    (ha : ∀ k, 0 < a k) (k : Fin (n - 1)) : |c k| < thomasPivots a b c ⟨k.val, by omega⟩ :=
  (thomasPivotAux_real_pos_induction hdom ha k.val (by omega)).2 (by omega)

/-- Over `ℝ`, every strictly row diagonally dominant tridiagonal matrix with positive diagonal has
strictly positive determinant. -/
theorem det_tridiag_pos_of_isStrictlyRowDiagDominant {n : ℕ} {a : Fin n → ℝ}
    {b c : Fin (n - 1) → ℝ} (hdom : (tridiag n a b c).IsStrictlyRowDiagDominant)
    (ha : ∀ k, 0 < a k) : 0 < (tridiag n a b c).det := by
  rw [det_tridiag_eq_prod_thomasPivots (thomasPivots_ne_zero_of_isStrictlyRowDiagDominant hdom)]
  exact Finset.prod_pos fun k _ ↦ thomasPivots_pos_of_isStrictlyRowDiagDominant hdom ha k

end RealPositivePivots

/-! ### 6. Pivot-Breakdown Sharpness Witnesses -/

section Witnesses

/-- **Pivot-breakdown sharpness witness**: strict row diagonal dominance cannot be weakened to
weak row diagonal dominance. For `a = ![1, 1, 1]`, `b = ![1, 0]`, `c = ![1, 0]`, `tridiag 3 a b c`
is weakly row diagonally dominant and fails strict dominance, and `thomasPivots a b c 1 = 0`. -/
theorem exists_thomasPivots_zero_of_not_strictlyDiagDominant :
    ∃ (a : Fin 3 → ℝ) (b c : Fin 2 → ℝ), ¬ (tridiag 3 a b c).IsStrictlyRowDiagDominant ∧
      (tridiag 3 a b c).IsRowDiagDominant ∧ thomasPivots a b c 1 = 0 := by
  let a : Fin 3 → ℝ := ![1, 1, 1]; let b : Fin 2 → ℝ := ![1, 0]; let c : Fin 2 → ℝ := ![1, 0]
  have hnot : ¬ (tridiag 3 a b c).IsStrictlyRowDiagDominant := fun h ↦ by
    have h0 := (isStrictlyRowDiagDominant_tridiag_iff a b c).mp h 0; simp [a, c] at h0
  exact ⟨a, b, c, hnot, (isRowDiagDominant_tridiag_iff a b c).mpr fun i ↦ by
    fin_cases i <;> simp [a, b, c], by simp [thomasPivots, thomasPivotAux, a, b, c]⟩

/-- **Nonsingular pivot-breakdown witness**: even an invertible tridiagonal matrix can suffer
pivot breakdown without strict diagonal dominance. For `a = ![1, 1, 1]`, `b = ![1, 1]`,
`c = ![1, 1]`, `tridiag 3 a b c` has determinant `-1` (hence is a unit), yet
`thomasPivots a b c 1 = 0`. -/
theorem exists_isUnit_tridiag_thomasPivots_zero :
    ∃ (a : Fin 3 → ℝ) (b c : Fin 2 → ℝ), IsUnit (tridiag 3 a b c) ∧
      ¬ (tridiag 3 a b c).IsStrictlyRowDiagDominant ∧ thomasPivots a b c 1 = 0 := by
  let a : Fin 3 → ℝ := ![1, 1, 1]; let b : Fin 2 → ℝ := ![1, 1]; let c : Fin 2 → ℝ := ![1, 1]
  have hdet : (tridiag 3 a b c).det = -1 := by
    rw [det_fin_three]; simp [tridiag_apply_eq]; norm_num [a, b, c]
  have hnot : ¬ (tridiag 3 a b c).IsStrictlyRowDiagDominant := fun h ↦ by
    have h0 := (isStrictlyRowDiagDominant_tridiag_iff a b c).mp h 0; simp [a, c] at h0
  exact ⟨a, b, c, (isUnit_iff_isUnit_det _).mpr
    (by rw [hdet]; exact isUnit_iff_ne_zero.mpr (by norm_num)), hnot,
    by simp [thomasPivots, thomasPivotAux, a, b, c]⟩

end Witnesses

end Matrix

end

namespace Matrix

/- Concrete `3 × 3` nonsymmetric strictly row diagonally dominant solve check over `ℝ`:
`a = ![4, 5, 4]`, `b = ![-1, -2]`, `c = ![2, 1]`, `d = ![8, 12, 8]` yields `A ≠ Aᵀ`, uniform
row dominance margin `2`, `det A = 96`, exact Thomas solution `![1, 2, 3]`, and Varah bound
`‖thomasSolve a b c d‖ ≤ 2⁻¹ * ‖d‖`. -/
example :
    let a : Fin 3 → ℝ := ![4, 5, 4]; let b : Fin 2 → ℝ := ![-1, -2]
    let c : Fin 2 → ℝ := ![2, 1]; let d : Fin 3 → ℝ := ![8, 12, 8]
    let A := tridiag 3 a b c
    A ≠ Aᵀ ∧ A.IsTridiagonal ∧ A.IsStrictlyRowDiagDominant ∧
      (∀ i : Fin 3, 2 ≤ A.rowDomMargin i) ∧ A.det = 96 ∧
      thomasSolve a b c d = ![1, 2, 3] ∧ A *ᵥ thomasSolve a b c d = d ∧
      ‖thomasSolve a b c d‖ ≤ (2 : ℝ)⁻¹ * ‖d‖ := by
  dsimp only
  let a : Fin 3 → ℝ := ![4, 5, 4]; let b : Fin 2 → ℝ := ![-1, -2]
  let c : Fin 2 → ℝ := ![2, 1]; let d : Fin 3 → ℝ := ![8, 12, 8]
  have hnonsym : tridiag 3 a b c ≠ (tridiag 3 a b c)ᵀ := fun h ↦ by
    have h01 := congrFun (congrFun h 0) 1
    have hL : tridiag 3 a b c 0 1 = 2 := by simpa [c] using tridiag_superdiag a b c 0
    have hR : (tridiag 3 a b c)ᵀ 0 1 = -1 := by
      rw [transpose_apply]; simpa [b] using tridiag_subdiag a b c 0
    rw [hL, hR] at h01; norm_num at h01
  have hdom : (tridiag 3 a b c).IsStrictlyRowDiagDominant :=
    isStrictlyRowDiagDominant_tridiag_of_bounds (by decide) (by norm_num [a, c])
      (fun k ↦ by fin_cases k; norm_num [a, b, c]) (by norm_num [a, b])
  have hmargin : ∀ i : Fin 3, 2 ≤ (tridiag 3 a b c).rowDomMargin i := fun i ↦ by
    fin_cases i <;> simp [rowDomMargin_tridiag, a, b, c] <;> norm_num
  have hdet : (tridiag 3 a b c).det = 96 := by
    rw [det_tridiag_eq_prod_thomasPivots (thomasPivots_ne_zero_of_isStrictlyRowDiagDominant hdom),
      Fin.prod_univ_three]; simp [thomasPivots, thomasPivotAux, a, b, c]; norm_num
  have hsol : thomasSolve a b c d = ![1, 2, 3] := by
    ext i; fin_cases i <;> simp [thomasSolve_def, thomasBackSubst, thomasBackSubstAux,
      thomasForwardRhs, thomasForwardRhsAux, thomasPivots, thomasPivotAux, a, b, c, d] <;> norm_num
  exact ⟨hnonsym, isTridiagonal_tridiag a b c, hdom, hmargin, hdet, hsol,
    tridiag_mulVec_thomasSolve_of_isStrictlyRowDiagDominant hdom d,
    norm_thomasSolve_le_of_pos_le_rowDomMargin (by norm_num) hmargin d⟩

end Matrix
