module

public import PaperLib.NumericalAnalysis.Approximation.ChebyshevMatrix
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Dzyadyk's Explicit Formula for `(r + 1) × r` Best Uniform Approximation

This module develops V. K. Dzyadyk's closed-form solution for the discrete best uniform (`ℓ_∞`)
approximation problem `‖a - V *ᵥ u‖ → min` when `V ∈ ℝ^{(r + 1) × r}` is a Chebyshev matrix,
together with the determinantal identity for the orthogonal complement vector of an
`(r + 1) × r` orthonormal-column matrix and the resulting null-vector error formula.

## Main definitions

* `Matrix.omitRow`: row deletion `V.omitRow j` of an `(r + 1) × n` matrix.
* `Matrix.omitRowDet`: minor `D_j(V) = det(V.omitRow j)` of an `(r + 1) × r` matrix.
* `Matrix.signedOmitRowDet`: alternating cofactor vector `j ↦ (-1) ^ j * D_j(V)` in `ker(Vᵀ)`.
* `Matrix.dzyadykSubSol`: exact interpolant `(V.omitRow j)⁻¹ *ᵥ (a ∘ j.succAbove)` on the `r`
  rows other than `j`.
* `Matrix.dzyadykSol`: Dzyadyk's weighted combination of the `dzyadykSubSol` interpolants.

## Main results

* `Matrix.transpose_mulVec_signedOmitRowDet`: `Vᵀ *ᵥ V.signedOmitRowDet = 0`.
* `Matrix.IsChebyshev.dzyadykSubSol_mulVec_sub`: Dzyadyk's residual formula on the omitted row.
* `Matrix.IsChebyshev.isBestUniformApprox_dzyadykSol` and
  `Matrix.IsChebyshev.uniformApproxError_eq_dzyadyk`: Dzyadyk's explicit best approximant and
  minimal uniform error formula.
* `Matrix.orthogonal_lastCol_eq_signed_omitRowDet`: last column of an orthogonal matrix expressed
  through the signed row-omission minors of its first `r` columns.
* `Matrix.IsChebyshev.uniformApproxError_eq_div_sum_abs_of_transpose_mulVec_eq_zero`: minimal
  uniform error `|q ⬝ᵥ a| / ∑ k, |q k|` for any nonzero `q ∈ ker(Vᵀ)`.

## References

* V. K. Dzyadyk, *On the best approximation on classes of periodic functions defined by integrals
  of a linear combination of absolutely monotonic kernels*, Izv. Akad. Nauk SSSR Ser. Mat. 38
  (1974), 937–967; and *Introduction to the Theory of Uniform Approximation of Functions by
  Polynomials*, Nauka, 1977.
* Stanislav Morozov, Dmitry Zheltkov, Alexander Osinsky, *Accelerated alternating minimization
  algorithm for low-rank approximations in the Chebyshev norm*, arXiv:2410.05247 (2026) (source
  licensed under CC BY 4.0).
-/

open scoped Matrix

public section

namespace Matrix

/-! ### Row deletion, minors, and the alternating null vector -/

/-- Delete row `j` from a matrix with `r + 1` rows. -/
def omitRow {r : ℕ} {n α : Type*} (V : Matrix (Fin (r + 1)) n α) (j : Fin (r + 1)) :
    Matrix (Fin r) n α :=
  V.submatrix j.succAbove id

/-- Definitional unfolding of `Matrix.omitRow`. -/
theorem omitRow_def {r : ℕ} {n α : Type*} (V : Matrix (Fin (r + 1)) n α) (j : Fin (r + 1)) :
    V.omitRow j = V.submatrix j.succAbove id := by
  rfl

/-- Entrywise evaluation of `Matrix.omitRow`. -/
@[simp]
theorem omitRow_apply {r : ℕ} {n α : Type*} (V : Matrix (Fin (r + 1)) n α)
    (j : Fin (r + 1)) (i : Fin r) (k : n) :
    V.omitRow j i k = V (j.succAbove i) k := by
  rfl

/-- The `r × r` determinant obtained by omitting row `j` of an `(r + 1) × r` matrix. -/
def omitRowDet {r : ℕ} {R : Type*} [CommRing R]
    (V : Matrix (Fin (r + 1)) (Fin r) R) (j : Fin (r + 1)) : R :=
  (V.omitRow j).det

/-- Definitional unfolding of `Matrix.omitRowDet`. -/
theorem omitRowDet_def {r : ℕ} {R : Type*} [CommRing R]
    (V : Matrix (Fin (r + 1)) (Fin r) R) (j : Fin (r + 1)) :
    V.omitRowDet j = (V.omitRow j).det := by
  rfl

/-- Every `r × r` row-omission minor of a Chebyshev `(r + 1) × r` matrix is nonzero. -/
theorem IsChebyshev.omitRowDet_ne_zero {r : ℕ} {R : Type*} [CommRing R]
    {V : Matrix (Fin (r + 1)) (Fin r) R} (hV : V.IsChebyshev) (j : Fin (r + 1)) :
    V.omitRowDet j ≠ 0 :=
  (isChebyshev_iff.mp hV).2 ⟨j.succAbove, j.succAbove_right_injective⟩

/-- The `r × r` submatrix `V.omitRow j` of a Chebyshev `(r + 1) × r` matrix has nonzero
determinant. -/
theorem IsChebyshev.det_omitRow_ne_zero {r : ℕ} {R : Type*} [CommRing R]
    {V : Matrix (Fin (r + 1)) (Fin r) R} (hV : V.IsChebyshev) (j : Fin (r + 1)) :
    (V.omitRow j).det ≠ 0 :=
  hV.omitRowDet_ne_zero j

/-- The `ℓ₁` sum of row-omission minors of a real Chebyshev `(r + 1) × r` matrix is strictly
positive. -/
theorem IsChebyshev.sum_abs_omitRowDet_pos {r : ℕ}
    {V : Matrix (Fin (r + 1)) (Fin r) ℝ} (hV : V.IsChebyshev) :
    0 < ∑ j : Fin (r + 1), |V.omitRowDet j| :=
  Finset.sum_pos (fun j _ ↦ abs_pos.mpr (hV.omitRowDet_ne_zero j)) Finset.univ_nonempty

/-- The alternating signed row-omission minor vector `j ↦ (-1) ^ j * D_j(V)`. -/
def signedOmitRowDet {r : ℕ} {R : Type*} [CommRing R]
    (V : Matrix (Fin (r + 1)) (Fin r) R) : Fin (r + 1) → R :=
  fun j ↦ (-1 : R) ^ (j : ℕ) * V.omitRowDet j

/-- Definitional unfolding of `Matrix.signedOmitRowDet`. -/
theorem signedOmitRowDet_def {r : ℕ} {R : Type*} [CommRing R]
    (V : Matrix (Fin (r + 1)) (Fin r) R) :
    V.signedOmitRowDet = fun j : Fin (r + 1) ↦ (-1 : R) ^ (j : ℕ) * V.omitRowDet j := by
  rfl

/-- Coordinatewise evaluation of `Matrix.signedOmitRowDet`. -/
@[simp]
theorem signedOmitRowDet_apply {r : ℕ} {R : Type*} [CommRing R]
    (V : Matrix (Fin (r + 1)) (Fin r) R) (j : Fin (r + 1)) :
    V.signedOmitRowDet j = (-1 : R) ^ (j : ℕ) * V.omitRowDet j := by
  rfl

/-- Prepending a column `c` to an `(r + 1) × r` matrix has determinant equal to
`V.signedOmitRowDet ⬝ᵥ c`. -/
private theorem det_prependCol_eq_dotProduct_signedOmitRowDet {r : ℕ} {R : Type*} [CommRing R]
    (V : Matrix (Fin (r + 1)) (Fin r) R) (c : Fin (r + 1) → R) :
    (Matrix.of fun i : Fin (r + 1) ↦ Fin.cons (c i) (V i)).det =
      V.signedOmitRowDet ⬝ᵥ c := by
  let M : Matrix (Fin (r + 1)) (Fin (r + 1)) R :=
    Matrix.of fun i ↦ Fin.cons (c i) (V i)
  have hlap := Matrix.det_succ_column_zero M
  have hsub : ∀ i : Fin (r + 1), M.submatrix i.succAbove Fin.succ = V.omitRow i := by
    intro i
    ext a b
    simp [M, omitRow]
  change M.det = ∑ i : Fin (r + 1), V.signedOmitRowDet i * c i
  rw [hlap]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hsub i]
  simp only [M, of_apply, Fin.cons_zero, signedOmitRowDet_apply, omitRowDet_def]
  ring

/-- Laplace orthogonality identity: `Vᵀ *ᵥ V.signedOmitRowDet = 0`. -/
theorem transpose_mulVec_signedOmitRowDet {r : ℕ} {R : Type*} [CommRing R]
    (V : Matrix (Fin (r + 1)) (Fin r) R) :
    Vᵀ *ᵥ V.signedOmitRowDet = 0 := by
  ext l
  let M : Matrix (Fin (r + 1)) (Fin (r + 1)) R :=
    Matrix.of fun i ↦ Fin.cons (V i l) (V i)
  have hMzero : M.det = 0 := by
    refine Matrix.det_zero_of_column_eq (i := (0 : Fin (r + 1))) (j := l.succ)
      (Fin.succ_ne_zero l).symm ?_
    intro i
    simp [M]
  have hdot := det_prependCol_eq_dotProduct_signedOmitRowDet V (fun i ↦ V i l)
  change ∑ j : Fin (r + 1), V j l * V.signedOmitRowDet j = 0
  have hcomm : ∑ j : Fin (r + 1), V j l * V.signedOmitRowDet j =
      V.signedOmitRowDet ⬝ᵥ (fun i ↦ V i l) := by
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [hcomm, ← hdot]
  exact hMzero

/-- `V.signedOmitRowDet` is orthogonal to the column space of `V`. -/
theorem dotProduct_signedOmitRowDet_mulVec {r : ℕ} {R : Type*} [CommRing R]
    (V : Matrix (Fin (r + 1)) (Fin r) R) (u : Fin r → R) :
    V.signedOmitRowDet ⬝ᵥ (V *ᵥ u) = 0 := by
  rw [dotProduct_mulVec, ← mulVec_transpose, transpose_mulVec_signedOmitRowDet, zero_dotProduct]

/-- Subtracting any column combination `V *ᵥ u` leaves the dot product with `V.signedOmitRowDet`
unchanged. -/
theorem dotProduct_signedOmitRowDet_sub_mulVec {r : ℕ} {R : Type*} [CommRing R]
    (V : Matrix (Fin (r + 1)) (Fin r) R) (a : Fin (r + 1) → R) (u : Fin r → R) :
    V.signedOmitRowDet ⬝ᵥ (a - V *ᵥ u) = V.signedOmitRowDet ⬝ᵥ a := by
  rw [dotProduct_sub, dotProduct_signedOmitRowDet_mulVec, sub_zero]

/-- For a Chebyshev `(r + 1) × r` matrix over a field, the left nullspace `ker(Vᵀ)` is spanned by
`V.signedOmitRowDet`. -/
theorem IsChebyshev.exists_smul_signedOmitRowDet_of_transpose_mulVec_eq_zero
    {r : ℕ} {K : Type*} [Field K] {V : Matrix (Fin (r + 1)) (Fin r) K}
    (hV : V.IsChebyshev) {q : Fin (r + 1) → K} (hq : Vᵀ *ᵥ q = 0) :
    ∃ c : K, q = c • V.signedOmitRowDet := by
  have hd0 : V.signedOmitRowDet 0 ≠ 0 := by
    simp [hV.omitRowDet_ne_zero 0]
  refine ⟨q 0 / V.signedOmitRowDet 0, ?_⟩
  let c : K := q 0 / V.signedOmitRowDet 0
  let w : Fin (r + 1) → K := q - c • V.signedOmitRowDet
  have hw0 : w 0 = 0 := by
    simp only [w, c, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [div_mul_cancel₀ _ hd0, sub_self]
  have hwker : Vᵀ *ᵥ w = 0 := by
    simp only [w, mulVec_sub, mulVec_smul, hq, transpose_mulVec_signedOmitRowDet, smul_zero,
      sub_self]
  have hsubker : (V.omitRow 0)ᵀ *ᵥ (w ∘ (0 : Fin (r + 1)).succAbove) = 0 := by
    ext l
    have hl := congr_fun hwker l
    simp only [mulVec, dotProduct, transpose_apply, Pi.zero_apply] at hl ⊢
    rw [Fin.sum_univ_succ] at hl
    simpa [omitRow, hw0] using hl
  have hdetT : (V.omitRow 0)ᵀ.det ≠ 0 := by
    rw [det_transpose]
    exact hV.det_omitRow_ne_zero 0
  have hsubzero : w ∘ (0 : Fin (r + 1)).succAbove = 0 := by
    have hmul := congr_arg ((V.omitRow 0)ᵀ⁻¹ *ᵥ ·) hsubker
    rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetT),
      one_mulVec, mulVec_zero] at hmul
    exact hmul
  ext j
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · have h := hw0
    simp only [w, Pi.sub_apply] at h
    exact sub_eq_zero.mp h
  · have h := congr_fun hsubzero i
    simp only [Function.comp_apply, Fin.succAbove_zero, w, Pi.sub_apply, Pi.zero_apply] at h
    exact sub_eq_zero.mp h

/-- Every coordinate of a nonzero left nullvector of a Chebyshev `(r + 1) × r` matrix is
nonzero. -/
theorem IsChebyshev.apply_ne_zero_of_transpose_mulVec_eq_zero
    {r : ℕ} {K : Type*} [Field K] {V : Matrix (Fin (r + 1)) (Fin r) K}
    (hV : V.IsChebyshev) {q : Fin (r + 1) → K} (hq : Vᵀ *ᵥ q = 0) (hqne : q ≠ 0)
    (j : Fin (r + 1)) : q j ≠ 0 := by
  obtain ⟨c, rfl⟩ := hV.exists_smul_signedOmitRowDet_of_transpose_mulVec_eq_zero hq
  have hc : c ≠ 0 := by
    intro h0
    exact hqne (by simp [h0])
  simp only [Pi.smul_apply, smul_eq_mul, signedOmitRowDet_apply]
  exact mul_ne_zero hc (mul_ne_zero (pow_ne_zero _ (by norm_num)) (hV.omitRowDet_ne_zero j))

/-! ### Dzyadyk's explicit solution for `(r + 1) × r` Chebyshev approximation -/

/-- Exact interpolant `(V.omitRow j)⁻¹ *ᵥ (a ∘ j.succAbove)` solving `V.omitRow j *ᵥ u = a_{\j}`. -/
noncomputable def dzyadykSubSol {r : ℕ} {K : Type*} [Field K]
    (V : Matrix (Fin (r + 1)) (Fin r) K) (a : Fin (r + 1) → K) (j : Fin (r + 1)) : Fin r → K :=
  (V.omitRow j)⁻¹ *ᵥ (a ∘ j.succAbove)

/-- Definitional unfolding of `Matrix.dzyadykSubSol`. -/
theorem dzyadykSubSol_def {r : ℕ} {K : Type*} [Field K]
    (V : Matrix (Fin (r + 1)) (Fin r) K) (a : Fin (r + 1) → K) (j : Fin (r + 1)) :
    V.dzyadykSubSol a j = (V.omitRow j)⁻¹ *ᵥ (a ∘ j.succAbove) := by
  rfl

/-- `V.dzyadykSubSol a j` satisfies the `r × r` linear system obtained by omitting row `j`. -/
theorem IsChebyshev.omitRow_mulVec_dzyadykSubSol {r : ℕ} {K : Type*} [Field K]
    {V : Matrix (Fin (r + 1)) (Fin r) K} (hV : V.IsChebyshev)
    (a : Fin (r + 1) → K) (j : Fin (r + 1)) :
    V.omitRow j *ᵥ V.dzyadykSubSol a j = a ∘ j.succAbove := by
  rw [dzyadykSubSol_def, mulVec_mulVec,
    mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hV.det_omitRow_ne_zero j)), one_mulVec]

/-- For every row `i ≠ j`, `V *ᵥ V.dzyadykSubSol a j` matches `a i` exactly. -/
theorem IsChebyshev.mulVec_dzyadykSubSol_of_ne {r : ℕ} {K : Type*} [Field K]
    {V : Matrix (Fin (r + 1)) (Fin r) K} (hV : V.IsChebyshev)
    (a : Fin (r + 1) → K) {i j : Fin (r + 1)} (hij : i ≠ j) :
    (V *ᵥ V.dzyadykSubSol a j) i = a i := by
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
  have h := congr_fun (hV.omitRow_mulVec_dzyadykSubSol a j) k
  simpa [omitRow, mulVec, dotProduct] using h

/-- **Dzyadyk's theorem, part (i)**: residual of the `j`-th subproblem interpolant at the omitted
row `j`,
`(V *ᵥ û^{(j)})_j - a_j = ((-1)^{j+1} / D_j(V)) * ∑ k, (-1)^k * a_k * D_k(V)`. -/
theorem IsChebyshev.dzyadykSubSol_mulVec_sub {r : ℕ} {K : Type*} [Field K]
    {V : Matrix (Fin (r + 1)) (Fin r) K} (hV : V.IsChebyshev)
    (a : Fin (r + 1) → K) (j : Fin (r + 1)) :
    (V *ᵥ V.dzyadykSubSol a j) j - a j =
      ((-1 : K) ^ ((j : ℕ) + 1) / V.omitRowDet j) *
        ∑ k : Fin (r + 1), (-1 : K) ^ (k : ℕ) * a k * V.omitRowDet k := by
  have hdot := dotProduct_signedOmitRowDet_sub_mulVec V a (V.dzyadykSubSol a j)
  have hsingle : V.signedOmitRowDet ⬝ᵥ (a - V *ᵥ V.dzyadykSubSol a j) =
      V.signedOmitRowDet j * (a j - (V *ᵥ V.dzyadykSubSol a j) j) := by
    simp only [dotProduct, Pi.sub_apply]
    refine Finset.sum_eq_single j (fun i _ hij ↦ ?_) (fun h ↦ absurd (Finset.mem_univ j) h)
    rw [hV.mulVec_dzyadykSubSol_of_ne a hij, sub_self, mul_zero]
  have hrhs : V.signedOmitRowDet ⬝ᵥ a =
      ∑ k : Fin (r + 1), (-1 : K) ^ (k : ℕ) * a k * V.omitRowDet k := by
    simp only [dotProduct, signedOmitRowDet_apply]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsingle, hrhs] at hdot
  have hDj : V.omitRowDet j ≠ 0 := hV.omitRowDet_ne_zero j
  have hsign : (-1 : K) ^ ((j : ℕ) + 1) * (-1 : K) ^ (j : ℕ) = -1 := by
    rw [← pow_add, show (j : ℕ) + 1 + (j : ℕ) = 2 * (j : ℕ) + 1 by omega, pow_succ, pow_mul]
    norm_num
  have hkey : V.omitRowDet j * ((V *ᵥ V.dzyadykSubSol a j) j - a j) =
      (-1 : K) ^ ((j : ℕ) + 1) *
        ∑ k : Fin (r + 1), (-1 : K) ^ (k : ℕ) * a k * V.omitRowDet k := by
    calc V.omitRowDet j * ((V *ᵥ V.dzyadykSubSol a j) j - a j)
        = (-1 : K) ^ ((j : ℕ) + 1) *
            (((-1 : K) ^ (j : ℕ) * V.omitRowDet j) * (a j - (V *ᵥ V.dzyadykSubSol a j) j)) := by
          calc V.omitRowDet j * ((V *ᵥ V.dzyadykSubSol a j) j - a j)
              = -1 * (V.omitRowDet j * (a j - (V *ᵥ V.dzyadykSubSol a j) j)) := by ring
            _ = ((-1 : K) ^ ((j : ℕ) + 1) * (-1 : K) ^ (j : ℕ)) *
                  (V.omitRowDet j * (a j - (V *ᵥ V.dzyadykSubSol a j) j)) := by rw [hsign]
            _ = _ := by ring
      _ = (-1 : K) ^ ((j : ℕ) + 1) *
            ∑ k : Fin (r + 1), (-1 : K) ^ (k : ℕ) * a k * V.omitRowDet k := by
          rw [← signedOmitRowDet_apply, hdot]
  rw [div_mul_eq_mul_div, eq_div_iff hDj, mul_comm]
  exact hkey

/-- Dzyadyk's weighted-average candidate best uniform approximant for an `(r + 1) × r` real
matrix `V` and target vector `a`. -/
noncomputable def dzyadykSol {r : ℕ}
    (V : Matrix (Fin (r + 1)) (Fin r) ℝ) (a : Fin (r + 1) → ℝ) : Fin r → ℝ :=
  ∑ j : Fin (r + 1), (|V.omitRowDet j| / ∑ k : Fin (r + 1), |V.omitRowDet k|) •
    V.dzyadykSubSol a j

/-- Definitional unfolding of `Matrix.dzyadykSol`. -/
theorem dzyadykSol_def {r : ℕ}
    (V : Matrix (Fin (r + 1)) (Fin r) ℝ) (a : Fin (r + 1) → ℝ) :
    V.dzyadykSol a =
      ∑ j : Fin (r + 1), (|V.omitRowDet j| / ∑ k : Fin (r + 1), |V.omitRowDet k|) •
        V.dzyadykSubSol a j := by
  rfl

/-- Exact coordinatewise residual of `V.dzyadykSol a`. -/
theorem IsChebyshev.sub_mulVec_dzyadykSol_apply {r : ℕ}
    {V : Matrix (Fin (r + 1)) (Fin r) ℝ} (hV : V.IsChebyshev)
    (a : Fin (r + 1) → ℝ) (i : Fin (r + 1)) :
    a i - (V *ᵥ V.dzyadykSol a) i =
      ((∑ k : Fin (r + 1), (-1 : ℝ) ^ (k : ℕ) * V.omitRowDet k * a k) /
        (∑ k : Fin (r + 1), |V.omitRowDet k|)) *
        ((-1 : ℝ) ^ (i : ℕ) * |V.omitRowDet i| / V.omitRowDet i) := by
  set W : ℝ := ∑ k : Fin (r + 1), |V.omitRowDet k| with hWdef
  have hWpos : 0 < W := hV.sum_abs_omitRowDet_pos
  have hWne : W ≠ 0 := ne_of_gt hWpos
  have hsumw : ∑ j : Fin (r + 1), |V.omitRowDet j| / W = 1 := by
    rw [← Finset.sum_div, div_self hWne]
  have hmul : (V *ᵥ V.dzyadykSol a) i =
      ∑ j : Fin (r + 1), (|V.omitRowDet j| / W) * (V *ᵥ V.dzyadykSubSol a j) i := by
    rw [dzyadykSol_def, mulVec_sum]
    simp only [Finset.sum_apply, mulVec_smul, Pi.smul_apply, smul_eq_mul, hWdef]
  have hdiff : (V *ᵥ V.dzyadykSol a) i - a i =
      (|V.omitRowDet i| / W) * ((V *ᵥ V.dzyadykSubSol a i) i - a i) := by
    calc (V *ᵥ V.dzyadykSol a) i - a i
        = (∑ j : Fin (r + 1), (|V.omitRowDet j| / W) * (V *ᵥ V.dzyadykSubSol a j) i) -
            (∑ j : Fin (r + 1), |V.omitRowDet j| / W) * a i := by
          rw [hmul, hsumw, one_mul]
      _ = ∑ j : Fin (r + 1), (|V.omitRowDet j| / W) * ((V *ᵥ V.dzyadykSubSol a j) i - a i) := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (|V.omitRowDet i| / W) * ((V *ᵥ V.dzyadykSubSol a i) i - a i) := by
          refine Finset.sum_eq_single i (fun j _ hji ↦ ?_) (fun h ↦ absurd (Finset.mem_univ i) h)
          rw [hV.mulVec_dzyadykSubSol_of_ne a (Ne.symm hji), sub_self, mul_zero]
  have hsub := hV.dzyadykSubSol_mulVec_sub a i
  have hS : ∑ k : Fin (r + 1), (-1 : ℝ) ^ (k : ℕ) * a k * V.omitRowDet k =
      ∑ k : Fin (r + 1), (-1 : ℝ) ^ (k : ℕ) * V.omitRowDet k * a k :=
    Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hS] at hsub
  have hneg : a i - (V *ᵥ V.dzyadykSol a) i = -((V *ᵥ V.dzyadykSol a) i - a i) := by ring
  rw [hneg, hdiff, hsub, pow_succ]
  ring

/-- Product of the Dzyadyk residual `w_i = a_i - (V *ᵥ dzyadykSol V a)_i` with `D_i(V)` exhibits
exact sign alternation `(-1)^i`. -/
theorem IsChebyshev.sub_mulVec_dzyadykSol_mul_omitRowDet {r : ℕ}
    {V : Matrix (Fin (r + 1)) (Fin r) ℝ} (hV : V.IsChebyshev)
    (a : Fin (r + 1) → ℝ) (i : Fin (r + 1)) :
    (a i - (V *ᵥ V.dzyadykSol a) i) * V.omitRowDet i =
      ((∑ k : Fin (r + 1), (-1 : ℝ) ^ (k : ℕ) * V.omitRowDet k * a k) /
        (∑ k : Fin (r + 1), |V.omitRowDet k|)) *
        ((-1 : ℝ) ^ (i : ℕ) * |V.omitRowDet i|) := by
  rw [hV.sub_mulVec_dzyadykSol_apply a i]
  have hDi : V.omitRowDet i ≠ 0 := hV.omitRowDet_ne_zero i
  field_simp [hDi]

/-- Exact uniform residual norm of `V.dzyadykSol a`. -/
theorem IsChebyshev.norm_sub_mulVec_dzyadykSol {r : ℕ}
    {V : Matrix (Fin (r + 1)) (Fin r) ℝ} (hV : V.IsChebyshev) (a : Fin (r + 1) → ℝ) :
    ‖a - V *ᵥ V.dzyadykSol a‖ =
      |∑ k : Fin (r + 1), (-1 : ℝ) ^ (k : ℕ) * V.omitRowDet k * a k| /
        ∑ k : Fin (r + 1), |V.omitRowDet k| := by
  set S : ℝ := ∑ k : Fin (r + 1), (-1 : ℝ) ^ (k : ℕ) * V.omitRowDet k * a k
  set W : ℝ := ∑ k : Fin (r + 1), |V.omitRowDet k|
  have hWpos : 0 < W := hV.sum_abs_omitRowDet_pos
  have hcoord : ∀ i : Fin (r + 1), ‖(a - V *ᵥ V.dzyadykSol a) i‖ = |S| / W := by
    intro i
    rw [Pi.sub_apply, Real.norm_eq_abs, hV.sub_mulVec_dzyadykSol_apply a i]
    have hDi : |V.omitRowDet i| ≠ 0 := abs_ne_zero.mpr (hV.omitRowDet_ne_zero i)
    rw [abs_mul, abs_div, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_abs, div_self hDi, mul_one, abs_of_pos hWpos]
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (div_nonneg (abs_nonneg S) (le_of_lt hWpos))]
    intro i
    exact (hcoord i).le
  · calc |S| / W = ‖(a - V *ᵥ V.dzyadykSol a) 0‖ := (hcoord 0).symm
      _ ≤ ‖a - V *ᵥ V.dzyadykSol a‖ := norm_le_pi_norm _ 0

/-- **Dzyadyk's theorem, part (ii) (optimality)**: `V.dzyadykSol a` minimizes `‖a - V *ᵥ u‖` over
`u : Fin r → ℝ`. -/
theorem IsChebyshev.isBestUniformApprox_dzyadykSol {r : ℕ}
    {V : Matrix (Fin (r + 1)) (Fin r) ℝ} (hV : V.IsChebyshev) (a : Fin (r + 1) → ℝ) :
    V.IsBestUniformApprox a (V.dzyadykSol a) := by
  rw [isBestUniformApprox_iff]
  intro u
  rw [hV.norm_sub_mulVec_dzyadykSol a]
  set W : ℝ := ∑ k : Fin (r + 1), |V.omitRowDet k|
  have hWpos : 0 < W := hV.sum_abs_omitRowDet_pos
  rw [div_le_iff₀ hWpos]
  have hdot : ∑ k : Fin (r + 1), (-1 : ℝ) ^ (k : ℕ) * V.omitRowDet k * a k =
      V.signedOmitRowDet ⬝ᵥ (a - V *ᵥ u) := by
    rw [dotProduct_signedOmitRowDet_sub_mulVec]
    simp [dotProduct, signedOmitRowDet_apply]
  rw [hdot]
  calc |V.signedOmitRowDet ⬝ᵥ (a - V *ᵥ u)|
      = |∑ k : Fin (r + 1), V.signedOmitRowDet k * (a - V *ᵥ u) k| := rfl
    _ ≤ ∑ k : Fin (r + 1), |V.signedOmitRowDet k * (a - V *ᵥ u) k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin (r + 1), |V.omitRowDet k| * ‖a - V *ᵥ u‖ := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [abs_mul, signedOmitRowDet_apply, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        exact mul_le_mul_of_nonneg_left
          (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (a - V *ᵥ u) k) (abs_nonneg _)
    _ = ‖a - V *ᵥ u‖ * W := by rw [← Finset.sum_mul, mul_comm]

/-- For a Chebyshev `(r + 1) × r` matrix, `bestUniformApprox V a` equals `V.dzyadykSol a`. -/
theorem IsChebyshev.bestUniformApprox_eq_dzyadykSol {r : ℕ}
    {V : Matrix (Fin (r + 1)) (Fin r) ℝ} (hV : V.IsChebyshev) (a : Fin (r + 1) → ℝ) :
    V.bestUniformApprox a = V.dzyadykSol a :=
  hV.bestUniformApprox_eq (hV.isBestUniformApprox_dzyadykSol a)

/-- **Dzyadyk's theorem, part (ii) (error formula)**:
`uniformApproxError V a = |∑ j, (-1)^j * D_j(V) * a_j| / ∑ j, |D_j(V)|`. -/
theorem IsChebyshev.uniformApproxError_eq_dzyadyk {r : ℕ}
    {V : Matrix (Fin (r + 1)) (Fin r) ℝ} (hV : V.IsChebyshev) (a : Fin (r + 1) → ℝ) :
    V.uniformApproxError a =
      |∑ j : Fin (r + 1), (-1 : ℝ) ^ (j : ℕ) * V.omitRowDet j * a j| /
        ∑ j : Fin (r + 1), |V.omitRowDet j| := by
  have hnorm : ‖a - V *ᵥ V.dzyadykSol a‖ = V.uniformApproxError a :=
    (isBestUniformApprox_iff_norm_eq (V := V) (a := a) (u := V.dzyadykSol a)).mp
      (hV.isBestUniformApprox_dzyadykSol a)
  rw [← hnorm, hV.norm_sub_mulVec_dzyadykSol a]

/-! ### Orthogonal complement minor formula and null-vector error identity -/

/-- Algebraic orthogonal-complement minor formula over any commutative ring: if `Qhatᵀ * Qhat = 1`,
then the last column `Qhat k (Fin.last r)` equals
`(-1)^r * det(Qhat) * (-1)^k * D_k(Q)` where `Q` consists of the first `r` columns of `Qhat`. -/
theorem orthogonal_lastCol_eq_det_mul_signed_omitRowDet {r : ℕ} {R : Type*} [CommRing R]
    {Qhat : Matrix (Fin (r + 1)) (Fin (r + 1)) R} (hQ : Qhatᵀ * Qhat = 1) (k : Fin (r + 1)) :
    Qhat k (Fin.last r) =
      (-1 : R) ^ r * Qhat.det *
        ((-1 : R) ^ (k : ℕ) * (Qhat.submatrix id Fin.castSucc).omitRowDet k) := by
  have hadj : Qhat.adjugate = Qhat.det • Qhatᵀ := by
    calc Qhat.adjugate = (Qhatᵀ * Qhat) * Qhat.adjugate := by rw [hQ, one_mul]
      _ = Qhatᵀ * (Qhat * Qhat.adjugate) := Matrix.mul_assoc _ _ _
      _ = Qhatᵀ * (Qhat.det • (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) R)) := by rw [mul_adjugate]
      _ = Qhat.det • Qhatᵀ := by rw [Matrix.mul_smul, Matrix.mul_one]
  have hdet_sq : Qhat.det * Qhat.det = 1 := by
    calc Qhat.det * Qhat.det = Qhatᵀ.det * Qhat.det := by rw [det_transpose]
      _ = (Qhatᵀ * Qhat).det := (det_mul _ _).symm
      _ = 1 := by rw [hQ, det_one]
  have hEntry : Qhat.adjugate (Fin.last r) k = Qhat.det * Qhat k (Fin.last r) := by
    rw [hadj, Matrix.smul_apply, smul_eq_mul, transpose_apply]
  rw [adjugate_apply] at hEntry
  have hlap : (Qhat.updateRow k (Pi.single (Fin.last r) 1)).det =
      (-1 : R) ^ ((k : ℕ) + r) * (Qhat.submatrix id Fin.castSucc).omitRowDet k := by
    rw [Matrix.det_succ_row _ k]
    rw [Finset.sum_eq_single (Fin.last r)]
    · have hsub : (Qhat.updateRow k (Pi.single (Fin.last r) 1)).submatrix
          k.succAbove (Fin.last r).succAbove = (Qhat.submatrix id Fin.castSucc).omitRow k := by
        ext i j
        simp [omitRow]
      rw [hsub, updateRow_self, Pi.single_eq_same, mul_one, Fin.val_last, omitRowDet_def]
    · intro j _ hj
      rw [updateRow_self, Pi.single_eq_of_ne hj, mul_zero, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hlap] at hEntry
  calc Qhat k (Fin.last r)
      = (Qhat.det * Qhat.det) * Qhat k (Fin.last r) := by rw [hdet_sq, one_mul]
    _ = Qhat.det * (Qhat.det * Qhat k (Fin.last r)) := by ring
    _ = Qhat.det * ((-1 : R) ^ ((k : ℕ) + r) * (Qhat.submatrix id Fin.castSucc).omitRowDet k) := by
        rw [← hEntry]
    _ = (-1 : R) ^ r * Qhat.det *
          ((-1 : R) ^ (k : ℕ) * (Qhat.submatrix id Fin.castSucc).omitRowDet k) := by
        rw [pow_add]
        ring

/-- Real orthogonal-complement minor formula: if `Qhat ∈ O(r + 1, ℝ)` with first `r` columns `Q`
and last column `q'`, then
`q'_k = (-1)^r * sign(det Qhat) * (-1)^k * D_k(Q)` (matching the `1`-based sign factor
`(-1)^{n + k_1} = (-1)^{r + k}`). -/
theorem orthogonal_lastCol_eq_signed_omitRowDet {r : ℕ}
    {Qhat : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ} (hQ : Qhatᵀ * Qhat = 1) (k : Fin (r + 1)) :
    Qhat k (Fin.last r) =
      (-1 : ℝ) ^ r * Real.sign Qhat.det *
        ((-1 : ℝ) ^ (k : ℕ) * (Qhat.submatrix id Fin.castSucc).omitRowDet k) := by
  have hdet_sq : Qhat.det * Qhat.det = 1 := by
    calc Qhat.det * Qhat.det = Qhatᵀ.det * Qhat.det := by rw [det_transpose]
      _ = (Qhatᵀ * Qhat).det := (det_mul _ _).symm
      _ = 1 := by rw [hQ, det_one]
  have hsign : Real.sign Qhat.det = Qhat.det := by
    rcases mul_self_eq_one_iff.mp hdet_sq with h1 | hm1
    · rw [h1, Real.sign_one]
    · rw [hm1, Real.sign_neg, Real.sign_one]
  rw [hsign]
  exact orthogonal_lastCol_eq_det_mul_signed_omitRowDet hQ k

/-- Null-vector formula for the minimal uniform approximation error: if `V ∈ ℝ^{(r + 1) × r}` is
Chebyshev and `q ≠ 0` satisfies `Vᵀ *ᵥ q = 0`, then
`uniformApproxError V a = |q ⬝ᵥ a| / ∑ k, |q k|`. -/
theorem IsChebyshev.uniformApproxError_eq_div_sum_abs_of_transpose_mulVec_eq_zero {r : ℕ}
    {V : Matrix (Fin (r + 1)) (Fin r) ℝ} (hV : V.IsChebyshev) (a : Fin (r + 1) → ℝ)
    {q : Fin (r + 1) → ℝ} (hq : Vᵀ *ᵥ q = 0) (hqne : q ≠ 0) :
    V.uniformApproxError a = |q ⬝ᵥ a| / ∑ k : Fin (r + 1), |q k| := by
  obtain ⟨c, rfl⟩ := hV.exists_smul_signedOmitRowDet_of_transpose_mulVec_eq_zero hq
  have hc : c ≠ 0 := by
    intro h0
    exact hqne (by simp [h0])
  have hcabs : |c| ≠ 0 := abs_ne_zero.mpr hc
  rw [hV.uniformApproxError_eq_dzyadyk a]
  have hnum : |(c • V.signedOmitRowDet) ⬝ᵥ a| =
      |c| * |∑ j : Fin (r + 1), (-1 : ℝ) ^ (j : ℕ) * V.omitRowDet j * a j| := by
    rw [smul_dotProduct, smul_eq_mul, abs_mul]
    congr 2
  have hden : ∑ k : Fin (r + 1), |(c • V.signedOmitRowDet) k| =
      |c| * ∑ k : Fin (r + 1), |V.omitRowDet k| := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, signedOmitRowDet_apply, abs_mul, abs_pow, abs_neg,
      abs_one, one_pow, one_mul]
  rw [hnum, hden, mul_div_mul_left _ _ hcabs]

/-! ### Non-vacuity witness -/

/-- Concrete `2 × 1` Chebyshev verification of Dzyadyk's solution and error formula. -/
theorem exists_dzyadykSol_witness :
    ∃ (V : Matrix (Fin 2) (Fin 1) ℝ) (a : Fin 2 → ℝ),
      V.IsChebyshev ∧ V.dzyadykSol a = ![0] ∧ V.uniformApproxError a = 1 := by
  let V : Matrix (Fin 2) (Fin 1) ℝ := !![1; 1]
  have hV : V.IsChebyshev := by
    rw [isChebyshev_fin_iff]
    refine ⟨by omega, fun s ↦ ?_⟩
    have hsub : V.submatrix s id = !![1] := by
      have hV1 : ∀ x : Fin 2, V x 0 = 1 := fun x ↦ by fin_cases x <;> rfl
      ext i j
      fin_cases i; fin_cases j
      simpa using hV1 (s 0)
    rw [hsub, Matrix.det_fin_one_of]
    norm_num
  have hD : ∀ j : Fin 2, V.omitRowDet j = 1 := by
    intro j
    fin_cases j <;> simp [V, omitRowDet_def, omitRow_def]
  have hu0 : V.dzyadykSubSol ![1, -1] 0 = ![-1] := by
    have h := hV.omitRow_mulVec_dzyadykSubSol ![1, -1] 0
    ext i; fin_cases i
    have h0 := congr_fun h 0
    simpa [V, omitRow_def, mulVec, dotProduct] using h0
  have hu1 : V.dzyadykSubSol ![1, -1] 1 = ![1] := by
    have h := hV.omitRow_mulVec_dzyadykSubSol ![1, -1] 1
    ext i; fin_cases i
    have h0 := congr_fun h 0
    simpa [V, omitRow_def, mulVec, dotProduct] using h0
  refine ⟨V, ![1, -1], hV, ?_, ?_⟩
  · ext i; fin_cases i
    simp [dzyadykSol_def, Fin.sum_univ_two, hD, hu0, hu1]
  · rw [hV.uniformApproxError_eq_dzyadyk]
    simp [Fin.sum_univ_two, hD]
    norm_num

end Matrix
