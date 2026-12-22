module

public import PaperLib.Analysis.Matrix.CompactSVD

import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic

/-!
# The Kabsch–Umeyama Special Orthogonal Procrustes Theorem

This module develops the real Kabsch–Umeyama theorem for maximizing `R ↦ (R * Aᵀ).trace` over the
special orthogonal group `Matrix.specialOrthogonalGroup (Fin n) ℝ` and its weighted Euclidean
least-squares Procrustes formulation on `EuclideanSpace ℝ (Fin n)`.

Starting from a full real singular value decomposition `A = D.U * D.sigmaMatrix * D.Vᵀ`
(`Matrix.FullSVD.IsFullSVD`), the determinant-corrected orthogonal alignment
`Matrix.kabschRotation D.U D.V = D.U * Matrix.kabschDiag n (Matrix.kabschSign D.U D.V) * D.Vᵀ`
always lies in `SO(n)`. The optimality proof relies on two elementary ingredients:
1. Every negative-determinant orthogonal matrix `W ∈ O(n)` with `W.det = -1` admits `-1` as an
   eigenvalue, which forces the sharp trace obstruction `W.trace ≤ n - 2`.
2. Abel summation by parts converts this trace obstruction and the entrywise bound `W i i ≤ 1`
   into the sharp weighted diagonal trace inequality
   `∑ i, d i * W i i ≤ ∑ i, (if (i : ℕ) + 1 = n then -d i else d i)` for any nonnegative antitone
   sequence `d : Fin n → ℝ`.

## Main declarations

* **Kabsch–Umeyama definitions & API**:
  - `Matrix.kabschSign`, `Matrix.kabschSign_def`, `Matrix.kabschSign_sq`,
    `Matrix.kabschSign_eq_one_or_neg_one`, `Matrix.kabschSign_ne_zero`,
    `Matrix.kabschSign_eq_det_mul`, `Matrix.kabschSign_eq_det_mul_transpose`.
  - `Matrix.kabschDiag`, `Matrix.kabschDiag_def`, `Matrix.kabschDiag_apply`,
    `Matrix.kabschDiag_one`, `Matrix.kabschDiag_transpose`,
    `Matrix.kabschDiag_mem_orthogonalGroup`, `Matrix.det_kabschDiag`.
  - `Matrix.kabschRotation`, `Matrix.kabschRotation_def`,
    `Matrix.kabschRotation_mem_orthogonalGroup`, `Matrix.det_kabschRotation`,
    `Matrix.kabschRotation_mem_specialOrthogonalGroup`,
    `Matrix.trace_kabschRotation_mul_transpose_eq`,
    `Matrix.trace_kabschRotation_mul_transpose_fin_three`.
* **Negative-determinant trace obstruction & Abel summation**:
  - `Matrix.abs_apply_le_one_of_mem_orthogonalGroup`,
    `Matrix.neg_one_eigenvalue_of_mem_orthogonalGroup_det_neg_one`,
    `Matrix.trace_le_sub_two_of_mem_orthogonalGroup_det_neg_one`,
    `Matrix.sum_mul_diag_le_of_mem_orthogonalGroup`,
    `Matrix.sum_mul_diag_le_of_antitone_of_mem_orthogonalGroup_det_neg_one`,
    `Matrix.sum_mul_diag_le_of_antitone_of_mem_orthogonalGroup`.
* **Main Kabsch–Umeyama theorems**:
  - `Matrix.trace_mul_transpose_le_kabschRotation`,
    `Matrix.isGreatest_trace_mul_transpose_specialOrthogonalGroup`,
    `Matrix.exists_specialOrthogonal_maximizer_trace_mul_transpose`.
* **Weighted least-squares Procrustes bridge over `SO(n)`**:
  - `Matrix.weightedCrossCov`, `Matrix.weightedCrossCov_def`, `Matrix.weightedCrossCov_apply`,
    `Matrix.sum_weighted_norm_sub_toEuclideanLin_sq`,
    `Matrix.kabschRotation_minimizes_weighted_norm_sq`,
    `Matrix.exists_specialOrthogonal_minimizer_weighted_norm_sq`.
* **Non-vacuity & sharpness witnesses (`Fin 3`)**:
  - `Matrix.kabschRotation_pos_witness_fin_three`,
    `Matrix.kabschRotation_reflection_separation_fin_three`.

## References

* Javier Bernal, Jim Lawrence, *Partial Elastic Shape Registration of 3D Surfaces using Dynamic
  Programming*, arXiv:2409.16462 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace Matrix

/-! ### 1. Kabsch–Umeyama Definitions and Algebraic API -/

section KabschDefs

/-- Sign correction `1` if `0 < (U * V).det` and `-1` otherwise, used to ensure that the
Kabsch–Umeyama alignment matrix `U * kabschDiag n (kabschSign U V) * Vᵀ` has determinant `+1`. -/
def kabschSign {n : ℕ} (U V : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  if 0 < (U * V).det then 1 else -1

/-- Definitional expansion of `Matrix.kabschSign`. -/
theorem kabschSign_def {n : ℕ} (U V : Matrix (Fin n) (Fin n) ℝ) :
    kabschSign U V = if 0 < (U * V).det then 1 else -1 := rfl

/-- `Matrix.kabschSign` always takes values in `{1, -1}`. -/
theorem kabschSign_eq_one_or_neg_one {n : ℕ} (U V : Matrix (Fin n) (Fin n) ℝ) :
    kabschSign U V = 1 ∨ kabschSign U V = -1 := by
  rw [kabschSign_def]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The square of `Matrix.kabschSign U V` is always `1`. -/
@[simp, grind =]
theorem kabschSign_sq {n : ℕ} (U V : Matrix (Fin n) (Fin n) ℝ) :
    kabschSign U V ^ 2 = 1 := by
  rcases kabschSign_eq_one_or_neg_one U V with h | h <;> rw [h] <;> norm_num

/-- `Matrix.kabschSign U V` is never zero. -/
theorem kabschSign_ne_zero {n : ℕ} (U V : Matrix (Fin n) (Fin n) ℝ) :
    kabschSign U V ≠ 0 := by
  rcases kabschSign_eq_one_or_neg_one U V with h | h <;> rw [h] <;> norm_num

/-- For orthogonal matrices `U` and `V`, `kabschSign U V` coincides with `(U * V).det`. -/
theorem kabschSign_eq_det_mul {n : ℕ} {U V : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ orthogonalGroup (Fin n) ℝ) (hV : V ∈ orthogonalGroup (Fin n) ℝ) :
    kabschSign U V = (U * V).det := by
  have hUV : U * V ∈ orthogonalGroup (Fin n) ℝ := Submonoid.mul_mem _ hU hV
  rcases TauCeti.det_eq_one_or_neg_one_of_mem_orthogonalGroup hUV with hdet | hdet
  · rw [kabschSign_def, hdet]; norm_num
  · rw [kabschSign_def, hdet]; norm_num

/-- For orthogonal matrices `U` and `V`, `kabschSign U V` also coincides with `(U * Vᵀ).det`. -/
theorem kabschSign_eq_det_mul_transpose {n : ℕ} {U V : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ orthogonalGroup (Fin n) ℝ) (hV : V ∈ orthogonalGroup (Fin n) ℝ) :
    kabschSign U V = (U * Vᵀ).det := by
  rw [kabschSign_eq_det_mul hU hV, det_mul, det_mul, det_transpose]

/-- The `n × n` diagonal matrix with `1` on the first `n - 1` diagonal entries and `s` on the
last diagonal entry (when `1 ≤ n`). -/
def kabschDiag (n : ℕ) (s : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i : Fin n ↦ if (i : ℕ) + 1 = n then s else 1

/-- Definitional expansion of `Matrix.kabschDiag`. -/
theorem kabschDiag_def (n : ℕ) (s : ℝ) :
    kabschDiag n s = Matrix.diagonal fun i : Fin n ↦ if (i : ℕ) + 1 = n then s else 1 := rfl

@[simp, grind =]
theorem kabschDiag_apply (n : ℕ) (s : ℝ) (i j : Fin n) :
    kabschDiag n s i j = if i = j then (if (i : ℕ) + 1 = n then s else 1) else 0 := by
  rw [kabschDiag_def, Matrix.diagonal_apply]

@[simp, grind =]
theorem kabschDiag_one (n : ℕ) : kabschDiag n 1 = 1 := by
  ext i j
  simp [Matrix.one_apply]

@[simp, grind =]
theorem kabschDiag_transpose (n : ℕ) (s : ℝ) : (kabschDiag n s)ᵀ = kabschDiag n s := by
  rw [kabschDiag_def, Matrix.diagonal_transpose]

/-- Whenever `s ^ 2 = 1` (in particular when `s ∈ {1, -1}`), `kabschDiag n s` is orthogonal. -/
theorem kabschDiag_mem_orthogonalGroup {n : ℕ} {s : ℝ} (hs : s ^ 2 = 1) :
    kabschDiag n s ∈ orthogonalGroup (Fin n) ℝ := by
  rw [mem_orthogonalGroup_iff, kabschDiag_transpose, kabschDiag_def, Matrix.diagonal_mul_diagonal,
    ← Matrix.diagonal_one]
  congr 1
  funext i
  split_ifs
  · simpa only [sq] using hs
  · simp

/-- For `1 ≤ n`, the determinant of `kabschDiag n s` is `s`. -/
theorem det_kabschDiag {n : ℕ} (hn : 1 ≤ n) (s : ℝ) : (kabschDiag n s).det = s := by
  rw [kabschDiag_def, det_diagonal]
  rw [Finset.prod_eq_single (⟨n - 1, by omega⟩ : Fin n)]
  · simp [Nat.sub_add_cancel hn]
  · intro i _ hi
    have hne : (i : ℕ) + 1 ≠ n := by
      intro h
      exact hi (Fin.ext (show (i : ℕ) = n - 1 by omega))
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The Kabsch–Umeyama rotation candidate `U * kabschDiag n (kabschSign U V) * Vᵀ`. -/
def kabschRotation {n : ℕ} (U V : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  U * kabschDiag n (kabschSign U V) * Vᵀ

/-- Definitional expansion of `Matrix.kabschRotation`. -/
theorem kabschRotation_def {n : ℕ} (U V : Matrix (Fin n) (Fin n) ℝ) :
    kabschRotation U V = U * kabschDiag n (kabschSign U V) * Vᵀ := rfl

private lemma transpose_mem_orthogonalGroup {n : ℕ} {V : Matrix (Fin n) (Fin n) ℝ}
    (hV : V ∈ orthogonalGroup (Fin n) ℝ) : Vᵀ ∈ orthogonalGroup (Fin n) ℝ := by
  rw [mem_orthogonalGroup_iff, transpose_transpose]
  exact (mem_orthogonalGroup_iff' (Fin n) ℝ).mp hV

/-- For orthogonal matrices `U` and `V`, `kabschRotation U V` is orthogonal. -/
theorem kabschRotation_mem_orthogonalGroup {n : ℕ} {U V : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ orthogonalGroup (Fin n) ℝ) (hV : V ∈ orthogonalGroup (Fin n) ℝ) :
    kabschRotation U V ∈ orthogonalGroup (Fin n) ℝ :=
  Submonoid.mul_mem _
    (Submonoid.mul_mem _ hU (kabschDiag_mem_orthogonalGroup (kabschSign_sq U V)))
    (transpose_mem_orthogonalGroup hV)

/-- For orthogonal matrices `U` and `V`, `kabschRotation U V` has determinant `1`. -/
theorem det_kabschRotation {n : ℕ} {U V : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ orthogonalGroup (Fin n) ℝ) (hV : V ∈ orthogonalGroup (Fin n) ℝ) :
    (kabschRotation U V).det = 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Matrix.det_isEmpty
  · rw [kabschRotation_def, det_mul, det_mul, det_kabschDiag hn, det_transpose]
    calc
      U.det * kabschSign U V * V.det = (U * V).det * kabschSign U V := by
        rw [det_mul]; ring
      _ = kabschSign U V ^ 2 := by
        rw [← kabschSign_eq_det_mul hU hV, sq]
      _ = 1 := kabschSign_sq U V

/-- For orthogonal matrices `U` and `V`, `kabschRotation U V` lies in `SO(n)`. -/
theorem kabschRotation_mem_specialOrthogonalGroup {n : ℕ} {U V : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ orthogonalGroup (Fin n) ℝ) (hV : V ∈ orthogonalGroup (Fin n) ℝ) :
    kabschRotation U V ∈ specialOrthogonalGroup (Fin n) ℝ :=
  mem_specialOrthogonalGroup_iff.mpr
    ⟨kabschRotation_mem_orthogonalGroup hU hV, det_kabschRotation hU hV⟩

private lemma fullSVD_sigmaMatrix_eq_diagonal {n : ℕ} (D : FullSVD n n) :
    D.sigmaMatrix = Matrix.diagonal fun i : Fin n ↦ D.s (Fin.cast (min_self n).symm i) := by
  ext i j
  rw [FullSVD.sigmaMatrix_apply, Matrix.diagonal_apply]
  by_cases h : i = j
  · subst h
    simp only [↓reduceDIte, ↓reduceIte]
    rfl
  · have hval : i.val ≠ j.val := fun hv ↦ h (Fin.ext hv)
    simp [h, hval]

/-- Exact trace achieved by the Kabsch–Umeyama rotation against `Aᵀ` in terms of the ordered
singular values of a full SVD `D` of `A`. -/
theorem trace_kabschRotation_mul_transpose_eq {n : ℕ} {D : FullSVD n n}
    {A : Matrix (Fin n) (Fin n) ℝ} (hD : D.IsFullSVD A) :
    (kabschRotation D.U D.V * Aᵀ).trace =
      ∑ i : Fin n,
        (if (i : ℕ) + 1 = n then kabschSign D.U D.V else 1) *
          D.s (Fin.cast (min_self n).symm i) := by
  rcases hD with ⟨hU, hV, _, _, hA⟩
  have hUtU : D.Uᵀ * D.U = 1 := (mem_orthogonalGroup_iff' (Fin n) ℝ).mp hU
  have hVtV : D.Vᵀ * D.V = 1 := (mem_orthogonalGroup_iff' (Fin n) ℝ).mp hV
  have hsig : D.sigmaMatrix = Matrix.diagonal fun i : Fin n ↦ D.s (Fin.cast (min_self n).symm i) :=
    fullSVD_sigmaMatrix_eq_diagonal D
  rw [kabschRotation_def, hA, FullSVD.eval_def, transpose_mul, transpose_mul, transpose_transpose,
    hsig, diagonal_transpose]
  calc
    (D.U * kabschDiag n (kabschSign D.U D.V) * D.Vᵀ *
        (D.V * (Matrix.diagonal (fun i : Fin n ↦ D.s (Fin.cast (min_self n).symm i)) *
          D.Uᵀ))).trace
        = (D.U * (kabschDiag n (kabschSign D.U D.V) * (D.Vᵀ * D.V) *
            Matrix.diagonal (fun i : Fin n ↦ D.s (Fin.cast (min_self n).symm i))) * D.Uᵀ).trace :=
          by simp only [Matrix.mul_assoc]
    _ = (D.Uᵀ * D.U * (kabschDiag n (kabschSign D.U D.V) *
            Matrix.diagonal (fun i : Fin n ↦ D.s (Fin.cast (min_self n).symm i)))).trace := by
          rw [hVtV, Matrix.mul_one, Matrix.trace_mul_cycle]
    _ = (kabschDiag n (kabschSign D.U D.V) *
            Matrix.diagonal (fun i : Fin n ↦ D.s (Fin.cast (min_self n).symm i))).trace := by
          rw [hUtU, Matrix.one_mul]
    _ = ∑ i : Fin n,
          (if (i : ℕ) + 1 = n then kabschSign D.U D.V else 1) *
            D.s (Fin.cast (min_self n).symm i) := by
          rw [kabschDiag_def, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]

/-- Explicit `Fin 3` specialization of `Matrix.trace_kabschRotation_mul_transpose_eq`:
`(kabschRotation D.U D.V * Aᵀ).trace = D.s 0 + D.s 1 + kabschSign D.U D.V * D.s 2`. -/
theorem trace_kabschRotation_mul_transpose_fin_three {D : FullSVD 3 3}
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hD : D.IsFullSVD A) :
    (kabschRotation D.U D.V * Aᵀ).trace =
      D.s (0 : Fin 3) + D.s (1 : Fin 3) + kabschSign D.U D.V * D.s (2 : Fin 3) := by
  rw [trace_kabschRotation_mul_transpose_eq hD, Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.cast_refl]
  norm_num

end KabschDefs

/-! ### 2. Negative-Determinant Trace Obstruction and Abel Summation -/

section TraceObstruction

/-- Every entry of a real orthogonal matrix has absolute value at most `1`. -/
theorem abs_apply_le_one_of_mem_orthogonalGroup {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W ∈ orthogonalGroup (Fin n) ℝ) (i j : Fin n) :
    |W i j| ≤ 1 := by
  have hcol : ∑ k : Fin n, W k j ^ 2 = 1 := by
    have h := congrFun (congrFun ((mem_orthogonalGroup_iff' (Fin n) ℝ).mp hW) j) j
    simpa only [Matrix.mul_apply, transpose_apply, one_apply_eq, sq] using h
  have hsq : W i j ^ 2 ≤ 1 := by
    rw [← hcol]
    exact Finset.single_le_sum (fun k _ ↦ sq_nonneg (W k j)) (Finset.mem_univ i)
  nlinarith [sq_abs (W i j), abs_nonneg (W i j)]

/-- Every orthogonal matrix `W ∈ O(n)` with determinant `-1` has `-1` as a real eigenvalue. -/
theorem neg_one_eigenvalue_of_mem_orthogonalGroup_det_neg_one {n : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W ∈ orthogonalGroup (Fin n) ℝ) (hdet : W.det = -1) :
    ∃ v : Fin n → ℝ, v ≠ 0 ∧ W *ᵥ v = -v := by
  have hWmul : W * (1 + Wᵀ) = W + 1 := by
    rw [Matrix.mul_add, Matrix.mul_one, (mem_orthogonalGroup_iff (Fin n) ℝ).mp hW]
  have hdet_add : (W + 1).det = 0 := by
    have h1 : (W + 1).det = -(W + 1).det := by
      calc
        (W + 1).det = (W * (1 + Wᵀ)).det := by rw [hWmul]
        _ = W.det * (1 + Wᵀ).det := det_mul W (1 + Wᵀ)
        _ = (-1) * (1 + Wᵀ)ᵀ.det := by rw [hdet, det_transpose]
        _ = -(W + 1).det := by
          rw [transpose_add, transpose_one, transpose_transpose, add_comm, neg_one_mul]
    linarith
  obtain ⟨v, hv_ne, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet_add
  refine ⟨v, hv_ne, ?_⟩
  have hv' : W *ᵥ v + v = 0 := by
    simpa only [Matrix.add_mulVec, Matrix.one_mulVec] using hv
  exact eq_neg_of_add_eq_zero_left hv'

private lemma norm_toEuclideanLin_of_mem_orthogonalGroup {n : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W ∈ orthogonalGroup (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖W.toEuclideanLin x‖ = ‖x‖ := by
  have hsq : ‖W.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
    have hdot := (Matrix.mem_orthogonalGroup_iff_dotProduct_mulVec.mp hW) x.ofLp x.ofLp
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simpa only [Real.norm_eq_abs, sq_abs, toEuclideanLin, toLpLin_apply, WithLp.ofLp_toLp,
      dotProduct, ← sq] using hdot
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- **Negative-determinant trace obstruction**: every `W ∈ O(n)` with `W.det = -1` satisfies
`W.trace ≤ n - 2`. -/
theorem trace_le_sub_two_of_mem_orthogonalGroup_det_neg_one {n : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W ∈ orthogonalGroup (Fin n) ℝ) (hdet : W.det = -1) :
    W.trace ≤ (n : ℝ) - 2 := by
  obtain ⟨v, hv_ne, hv⟩ := neg_one_eigenvalue_of_mem_orthogonalGroup_det_neg_one hW hdet
  have hn : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_not_lt h0)
    subst hn0
    exact hv_ne (Subsingleton.elim _ _)
  let i₀ : Fin n := ⟨0, hn⟩
  let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
  have hx_ne : x ≠ 0 := by
    intro hx0
    apply hv_ne
    ext i
    have hi := congrFun (congrArg WithLp.ofLp hx0) i
    simpa only [x, WithLp.ofLp_toLp, WithLp.ofLp_zero, Pi.zero_apply] using hi
  have hx_norm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx_ne
  let u : EuclideanSpace ℝ (Fin n) := ‖x‖⁻¹ • x
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx_norm]
  have hu_eig : W.toEuclideanLin u = -u := by
    have hx_eig : W.toEuclideanLin x = -x := by
      ext i
      have hi := congrFun hv i
      simpa only [x, toEuclideanLin, toLpLin_apply, WithLp.ofLp_toLp, Pi.neg_apply,
        WithLp.ofLp_neg] using hi
    rw [show u = ‖x‖⁻¹ • x from rfl, map_smul, hx_eig, smul_neg]
  have hortho : Orthonormal ℝ (({i₀} : Set (Fin n)).domRestrict fun _ ↦ u) := by
    rw [orthonormal_iff_ite]
    intro a b
    have hab : a = b := Subtype.ext ((Set.mem_singleton_iff.mp a.property).trans
      (Set.mem_singleton_iff.mp b.property).symm)
    subst hab
    simp only [↓reduceIte, Set.domRestrict_apply, real_inner_self_eq_norm_sq, hu_norm, one_pow]
  obtain ⟨b, hb⟩ := hortho.exists_orthonormalBasis_extension_of_card_eq
    (by rw [finrank_euclideanSpace])
  have hbi₀ : b i₀ = u := hb i₀ (Set.mem_singleton i₀)
  have htr : W.trace = ∑ i : Fin n, ⟪b i, W.toEuclideanLin (b i)⟫_ℝ := by
    rw [← Matrix.trace_toLin_eq W (EuclideanSpace.basisFun (Fin n) ℝ).toBasis,
      ← Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.trace_eq_sum_inner _ b]
  have hterm_le : ∀ i : Fin n, ⟪b i, W.toEuclideanLin (b i)⟫_ℝ ≤ 1 := by
    intro i
    calc
      ⟪b i, W.toEuclideanLin (b i)⟫_ℝ ≤ ‖b i‖ * ‖W.toEuclideanLin (b i)‖ :=
        real_inner_le_norm _ _
      _ = ‖b i‖ * ‖b i‖ := by rw [norm_toEuclideanLin_of_mem_orthogonalGroup hW]
      _ = 1 := by rw [b.orthonormal.1 i, mul_one]
  have hterm_i₀ : ⟪b i₀, W.toEuclideanLin (b i₀)⟫_ℝ = -1 := by
    rw [hbi₀, hu_eig, inner_neg_right, real_inner_self_eq_norm_sq, hu_norm, one_pow]
  rw [htr, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hterm_i₀]
  have hsum_erase :
      ∑ i ∈ Finset.univ.erase i₀, ⟪b i, W.toEuclideanLin (b i)⟫_ℝ ≤ (n : ℝ) - 1 := by
    calc
      ∑ i ∈ Finset.univ.erase i₀, ⟪b i, W.toEuclideanLin (b i)⟫_ℝ
          ≤ ∑ _i ∈ Finset.univ.erase i₀, (1 : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ hterm_le i
      _ = ((Finset.univ.erase i₀).card : ℝ) := by simp
      _ = ((n - 1 : ℕ) : ℝ) := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
      _ = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
  linarith

private lemma fin_succ_eq_last_add_sum_diffs {m : ℕ} (d : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    d i = d (Fin.last m) +
      ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ i ≤ k.castSucc),
        (d k.castSucc - d k.succ) := by
  refine Fin.reverseInduction (motive := fun i ↦
    d i = d (Fin.last m) +
      ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ i ≤ k.castSucc),
        (d k.castSucc - d k.succ)) ?_ ?_ i
  · have hemp : Finset.univ.filter (fun k : Fin m ↦ Fin.last m ≤ k.castSucc) = ∅ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_le]
      exact Fin.castSucc_lt_last k
    rw [hemp, Finset.sum_empty, add_zero]
  · intro j ih
    have hfilt :
        Finset.univ.filter (fun k : Fin m ↦ j.castSucc ≤ k.castSucc) =
          insert j (Finset.univ.filter (fun k : Fin m ↦ j.succ ≤ k.castSucc)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.castSucc_le_castSucc_iff, Fin.succ_le_castSucc_iff]
      constructor
      · intro hjk
        rcases eq_or_lt_of_le hjk with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr hlt
      · rintro (rfl | hlt)
        · exact le_rfl
        · exact le_of_lt hlt
    have hjnot : j ∉ Finset.univ.filter (fun k : Fin m ↦ j.succ ≤ k.castSucc) := by
      simp [Fin.succ_le_castSucc_iff]
    rw [hfilt, Finset.sum_insert hjnot]
    linarith

private lemma abel_sum_fin_succ {m : ℕ} (d w : Fin (m + 1) → ℝ) :
    ∑ i : Fin (m + 1), d i * w i =
      d (Fin.last m) * (∑ i : Fin (m + 1), w i) +
        ∑ k : Fin m,
          (d k.castSucc - d k.succ) *
            ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ i ≤ k.castSucc), w i := by
  calc
    ∑ i : Fin (m + 1), d i * w i
        = ∑ i : Fin (m + 1),
            (d (Fin.last m) * w i +
              ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ i ≤ k.castSucc),
                (d k.castSucc - d k.succ) * w i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [fin_succ_eq_last_add_sum_diffs d i, add_mul, Finset.sum_mul]
    _ = d (Fin.last m) * (∑ i : Fin (m + 1), w i) +
          ∑ i : Fin (m + 1), ∑ k : Fin m,
            if i ≤ k.castSucc then (d k.castSucc - d k.succ) * w i else 0 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_filter]
    _ = d (Fin.last m) * (∑ i : Fin (m + 1), w i) +
          ∑ k : Fin m,
            (d k.castSucc - d k.succ) *
              ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ i ≤ k.castSucc), w i := by
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_filter, Finset.mul_sum]
          simp only [mul_ite, mul_zero]

/-- For any nonnegative weights `d` and orthogonal matrix `W ∈ O(n)`,
`∑ i, d i * W i i ≤ ∑ i, d i`. -/
theorem sum_mul_diag_le_of_mem_orthogonalGroup {n : ℕ} {d : Fin n → ℝ}
    (hd : ∀ i, 0 ≤ d i) {W : Matrix (Fin n) (Fin n) ℝ} (hW : W ∈ orthogonalGroup (Fin n) ℝ) :
    ∑ i : Fin n, d i * W i i ≤ ∑ i : Fin n, d i := by
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hle : W i i ≤ 1 :=
    (le_abs_self _).trans (abs_apply_le_one_of_mem_orthogonalGroup hW i i)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hle (hd i)

/-- **Abel summation bound for negative-determinant orthogonal matrices**: if `d : Fin n → ℝ` is
nonnegative and antitone and `W ∈ O(n)` has `W.det = -1`, then
`∑ i, d i * W i i ≤ ∑ i, if (i : ℕ) + 1 = n then -d i else d i`. -/
theorem sum_mul_diag_le_of_antitone_of_mem_orthogonalGroup_det_neg_one {n : ℕ} {d : Fin n → ℝ}
    (hd : ∀ i, 0 ≤ d i) (hanti : Antitone d) {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W ∈ orthogonalGroup (Fin n) ℝ) (hdet : W.det = -1) :
    ∑ i : Fin n, d i * W i i ≤ ∑ i : Fin n, if (i : ℕ) + 1 = n then -d i else d i := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h1 : W.det = 1 := Matrix.det_isEmpty
    linarith
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
    let w₀ : Fin (m + 1) → ℝ := fun i ↦ if i = Fin.last m then -1 else 1
    have hw₀_sum : ∑ i : Fin (m + 1), w₀ i = ((m + 1 : ℕ) : ℝ) - 2 := by
      rw [Fin.sum_univ_castSucc]
      have hcast : ∀ i : Fin m, w₀ i.castSucc = 1 := fun i ↦ by
        simp [w₀, Fin.castSucc_ne_last]
      simp only [hcast, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one, w₀, ↓reduceIte, Nat.cast_add, Nat.cast_one]
      ring
    have hrhs :
        ∑ i : Fin (m + 1), d i * w₀ i =
          ∑ i : Fin (m + 1), if (i : ℕ) + 1 = m + 1 then -d i else d i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hiff : i = Fin.last m ↔ (i : ℕ) + 1 = m + 1 := by
        constructor
        · rintro rfl; simp
        · intro h; exact Fin.ext (by simp only [Fin.val_last]; omega)
      by_cases hi : i = Fin.last m
      · rw [ite_eq_left (hiff.mp hi)]; simp [w₀, hi]
      · rw [ite_eq_right (mt hiff.mpr hi)]; simp [w₀, hi]
    rw [← hrhs, abel_sum_fin_succ d (fun i ↦ W i i), abel_sum_fin_succ d w₀]
    refine add_le_add ?_ ?_
    · refine mul_le_mul_of_nonneg_left ?_ (hd (Fin.last m))
      rw [hw₀_sum]
      exact trace_le_sub_two_of_mem_orthogonalGroup_det_neg_one hW hdet
    · refine Finset.sum_le_sum fun k _ ↦ ?_
      have hdiff : 0 ≤ d k.castSucc - d k.succ :=
        sub_nonneg.mpr (hanti (Fin.castSucc_le_succ k))
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ ?_) hdiff
      have hle_k : i ≤ k.castSucc := (Finset.mem_filter.mp hi).2
      have hne_last : i ≠ Fin.last m := ne_of_lt (lt_of_le_of_lt hle_k (Fin.castSucc_lt_last k))
      have hWii : W i i ≤ 1 :=
        (le_abs_self _).trans (abs_apply_le_one_of_mem_orthogonalGroup hW i i)
      simpa only [w₀, hne_last, ↓reduceIte] using hWii

/-- Unified determinant-aware diagonal trace bound for orthogonal matrices: for nonnegative
antitone `d : Fin n → ℝ` and `W ∈ O(n)`,
`∑ i, d i * W i i ≤ ∑ i, (if (i : ℕ) + 1 = n then W.det else 1) * d i`. -/
theorem sum_mul_diag_le_of_antitone_of_mem_orthogonalGroup {n : ℕ} {d : Fin n → ℝ}
    (hd : ∀ i, 0 ≤ d i) (hanti : Antitone d) {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W ∈ orthogonalGroup (Fin n) ℝ) :
    ∑ i : Fin n, d i * W i i ≤
      ∑ i : Fin n, (if (i : ℕ) + 1 = n then W.det else 1) * d i := by
  rcases TauCeti.det_eq_one_or_neg_one_of_mem_orthogonalGroup hW with hdet | hdet
  · simpa only [hdet, ite_self, one_mul] using sum_mul_diag_le_of_mem_orthogonalGroup hd hW
  · have hle := sum_mul_diag_le_of_antitone_of_mem_orthogonalGroup_det_neg_one hd hanti hW hdet
    refine hle.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    split_ifs <;> simp [hdet]

end TraceObstruction

/-! ### 3. Main Kabsch–Umeyama Special Orthogonal Procrustes Theorems -/

section MainTheorems

/-- **Kabsch–Umeyama trace optimality theorem**: for any full real SVD `D` of `A` and any rotation
`R ∈ SO(n)`, `(R * Aᵀ).trace ≤ (kabschRotation D.U D.V * Aᵀ).trace`. -/
theorem trace_mul_transpose_le_kabschRotation {n : ℕ} {D : FullSVD n n}
    {A R : Matrix (Fin n) (Fin n) ℝ} (hD : D.IsFullSVD A)
    (hR : R ∈ specialOrthogonalGroup (Fin n) ℝ) :
    (R * Aᵀ).trace ≤ (kabschRotation D.U D.V * Aᵀ).trace := by
  have hD' := hD
  rcases hD with ⟨hU, hV, hs, hanti, hA⟩
  rcases mem_specialOrthogonalGroup_iff.mp hR with ⟨hR_orth, hR_det⟩
  let W : Matrix (Fin n) (Fin n) ℝ := D.Uᵀ * R * D.V
  let d : Fin n → ℝ := fun i ↦ D.s (Fin.cast (min_self n).symm i)
  have hW_orth : W ∈ orthogonalGroup (Fin n) ℝ :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _ (transpose_mem_orthogonalGroup hU) hR_orth) hV
  have hW_det : W.det = kabschSign D.U D.V := by
    rw [kabschSign_eq_det_mul hU hV]
    simp only [W, det_mul, det_transpose, hR_det, mul_one]
  have hd_nonneg : ∀ i : Fin n, 0 ≤ d i := fun i ↦ hs _
  have hd_anti : Antitone d := fun i j hij ↦ hanti (show Fin.cast (min_self n).symm i ≤
    Fin.cast (min_self n).symm j from hij)
  have htr : (R * Aᵀ).trace = ∑ i : Fin n, d i * W i i := by
    rw [hA, FullSVD.eval_def, transpose_mul, transpose_mul, transpose_transpose,
      fullSVD_sigmaMatrix_eq_diagonal D, diagonal_transpose]
    calc
      (R * (D.V * (Matrix.diagonal d * D.Uᵀ))).trace
          = ((R * D.V * Matrix.diagonal d) * D.Uᵀ).trace := by simp only [Matrix.mul_assoc]
      _ = (D.Uᵀ * (R * D.V * Matrix.diagonal d)).trace := Matrix.trace_mul_comm _ _
      _ = (W * Matrix.diagonal d).trace := by simp only [W, Matrix.mul_assoc]
      _ = ∑ i : Fin n, d i * W i i := by
            simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal]
            refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [htr, trace_kabschRotation_mul_transpose_eq hD', ← hW_det]
  exact sum_mul_diag_le_of_antitone_of_mem_orthogonalGroup hd_nonneg hd_anti hW_orth

/-- Variational `IsGreatest` formulation of the Kabsch–Umeyama theorem over `SO(n)`. -/
theorem isGreatest_trace_mul_transpose_specialOrthogonalGroup {n : ℕ} {D : FullSVD n n}
    {A : Matrix (Fin n) (Fin n) ℝ} (hD : D.IsFullSVD A) :
    IsGreatest
      ((fun R : specialOrthogonalGroup (Fin n) ℝ ↦
        ((R : Matrix (Fin n) (Fin n) ℝ) * Aᵀ).trace) '' Set.univ)
      (kabschRotation D.U D.V * Aᵀ).trace := by
  refine ⟨⟨⟨kabschRotation D.U D.V,
    kabschRotation_mem_specialOrthogonalGroup hD.1 hD.2.1⟩, Set.mem_univ _, rfl⟩, ?_⟩
  rintro _ ⟨R, -, rfl⟩
  exact trace_mul_transpose_le_kabschRotation hD R.property

/-- Unconditional existence of a global maximizer of `R ↦ (R * Aᵀ).trace` in `SO(n)`. -/
theorem exists_specialOrthogonal_maximizer_trace_mul_transpose {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) :
    ∃ R : specialOrthogonalGroup (Fin n) ℝ,
      ∀ Q : specialOrthogonalGroup (Fin n) ℝ,
        ((Q : Matrix (Fin n) (Fin n) ℝ) * Aᵀ).trace ≤
          ((R : Matrix (Fin n) (Fin n) ℝ) * Aᵀ).trace := by
  obtain ⟨D, hD⟩ := exists_fullSVD A
  exact ⟨⟨kabschRotation D.U D.V, kabschRotation_mem_specialOrthogonalGroup hD.1 hD.2.1⟩,
    fun Q ↦ trace_mul_transpose_le_kabschRotation hD Q.property⟩

end MainTheorems

/-! ### 4. Weighted Least-Squares Procrustes Bridge over `SO(n)` -/

section WeightedProcrustes

/-- Weighted cross-covariance matrix `∑ i, w i • (x i ⊗ y i)` of two finite families of vectors
`x, y : ι → EuclideanSpace ℝ (Fin n)`. -/
def weightedCrossCov {ι : Type*} [Fintype ι] {n : ℕ} (w : ι → ℝ)
    (x y : ι → EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun k l ↦ ∑ i : ι, w i * x i k * y i l

/-- Definitional expansion of `Matrix.weightedCrossCov`. -/
theorem weightedCrossCov_def {ι : Type*} [Fintype ι] {n : ℕ} (w : ι → ℝ)
    (x y : ι → EuclideanSpace ℝ (Fin n)) :
    weightedCrossCov w x y = Matrix.of fun k l ↦ ∑ i : ι, w i * x i k * y i l := rfl

@[simp, grind =]
theorem weightedCrossCov_apply {ι : Type*} [Fintype ι] {n : ℕ} (w : ι → ℝ)
    (x y : ι → EuclideanSpace ℝ (Fin n)) (k l : Fin n) :
    weightedCrossCov w x y k l = ∑ i : ι, w i * x i k * y i l := rfl

/-- Weighted Procrustes quadratic expansion for any orthogonal matrix `R ∈ O(n)`:
`∑ i, w i * ‖x i - R (y i)‖ ^ 2 = ∑ i, w i * (‖x i‖ ^ 2 + ‖y i‖ ^ 2) - 2 * tr(R * Hᵀ)`,
where `H = weightedCrossCov w x y`. -/
theorem sum_weighted_norm_sub_toEuclideanLin_sq {ι : Type*} [Fintype ι] {n : ℕ}
    (w : ι → ℝ) (x y : ι → EuclideanSpace ℝ (Fin n)) {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R ∈ orthogonalGroup (Fin n) ℝ) :
    ∑ i : ι, w i * ‖x i - R.toEuclideanLin (y i)‖ ^ 2 =
      (∑ i : ι, w i * (‖x i‖ ^ 2 + ‖y i‖ ^ 2)) - 2 * (R * (weightedCrossCov w x y)ᵀ).trace := by
  have hpoint : ∀ i : ι,
      w i * ‖x i - R.toEuclideanLin (y i)‖ ^ 2 =
        w i * (‖x i‖ ^ 2 + ‖y i‖ ^ 2) - 2 * (w i * ⟪x i, R.toEuclideanLin (y i)⟫_ℝ) := by
    intro i
    rw [norm_sub_sq_real, norm_toEuclideanLin_of_mem_orthogonalGroup hR (y i)]
    ring
  have hcross :
      ∑ i : ι, w i * ⟪x i, R.toEuclideanLin (y i)⟫_ℝ =
        (R * (weightedCrossCov w x y)ᵀ).trace := by
    calc
      ∑ i : ι, w i * ⟪x i, R.toEuclideanLin (y i)⟫_ℝ
          = ∑ i : ι, ∑ k : Fin n, ∑ l : Fin n, R k l * (w i * x i k * y i l) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toEuclideanLin,
              toLpLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
            ring
      _ = ∑ k : Fin n, ∑ i : ι, ∑ l : Fin n, R k l * (w i * x i k * y i l) := Finset.sum_comm
      _ = ∑ k : Fin n, ∑ l : Fin n, ∑ i : ι, R k l * (w i * x i k * y i l) :=
            Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
      _ = (R * (weightedCrossCov w x y)ᵀ).trace := by
            simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, transpose_apply,
              weightedCrossCov_apply, Finset.mul_sum]
  calc
    ∑ i : ι, w i * ‖x i - R.toEuclideanLin (y i)‖ ^ 2
        = ∑ i : ι, (w i * (‖x i‖ ^ 2 + ‖y i‖ ^ 2) - 2 * (w i * ⟪x i, R.toEuclideanLin (y i)⟫_ℝ)) :=
          Finset.sum_congr rfl fun i _ ↦ hpoint i
    _ = (∑ i : ι, w i * (‖x i‖ ^ 2 + ‖y i‖ ^ 2)) -
          2 * ∑ i : ι, w i * ⟪x i, R.toEuclideanLin (y i)⟫_ℝ := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ = (∑ i : ι, w i * (‖x i‖ ^ 2 + ‖y i‖ ^ 2)) - 2 * (R * (weightedCrossCov w x y)ᵀ).trace := by
          rw [hcross]

/-- **Kabsch–Umeyama weighted least-squares optimality**: if `D` is a full SVD of
`weightedCrossCov w x y`, then `kabschRotation D.U D.V ∈ SO(n)` globally minimizes
`Q ↦ ∑ i, w i * ‖x i - Q (y i)‖ ^ 2` over `SO(n)`. -/
theorem kabschRotation_minimizes_weighted_norm_sq {ι : Type*} [Fintype ι] {n : ℕ}
    (w : ι → ℝ) (x y : ι → EuclideanSpace ℝ (Fin n)) {D : FullSVD n n}
    (hD : D.IsFullSVD (weightedCrossCov w x y)) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ specialOrthogonalGroup (Fin n) ℝ) :
    ∑ i : ι, w i * ‖x i - (kabschRotation D.U D.V).toEuclideanLin (y i)‖ ^ 2 ≤
      ∑ i : ι, w i * ‖x i - Q.toEuclideanLin (y i)‖ ^ 2 := by
  have hK : kabschRotation D.U D.V ∈ orthogonalGroup (Fin n) ℝ :=
    kabschRotation_mem_orthogonalGroup hD.1 hD.2.1
  have hQ_orth : Q ∈ orthogonalGroup (Fin n) ℝ := (mem_specialOrthogonalGroup_iff.mp hQ).1
  rw [sum_weighted_norm_sub_toEuclideanLin_sq w x y hK,
    sum_weighted_norm_sub_toEuclideanLin_sq w x y hQ_orth]
  linarith [trace_mul_transpose_le_kabschRotation hD hQ]

/-- Unconditional existence of a global minimizer in `SO(n)` for the weighted Euclidean Procrustes
objective `Q ↦ ∑ i, w i * ‖x i - Q (y i)‖ ^ 2`. -/
theorem exists_specialOrthogonal_minimizer_weighted_norm_sq {ι : Type*} [Fintype ι] {n : ℕ}
    (w : ι → ℝ) (x y : ι → EuclideanSpace ℝ (Fin n)) :
    ∃ R : specialOrthogonalGroup (Fin n) ℝ,
      ∀ Q : specialOrthogonalGroup (Fin n) ℝ,
        ∑ i : ι, w i * ‖x i - (R : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin (y i)‖ ^ 2 ≤
          ∑ i : ι, w i * ‖x i - (Q : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin (y i)‖ ^ 2 := by
  obtain ⟨D, hD⟩ := exists_fullSVD (weightedCrossCov w x y)
  exact ⟨⟨kabschRotation D.U D.V, kabschRotation_mem_specialOrthogonalGroup hD.1 hD.2.1⟩,
    fun Q ↦ kabschRotation_minimizes_weighted_norm_sq w x y hD Q.property⟩

end WeightedProcrustes

/-! ### 5. Non-Vacuity and Reflection-Separation Witnesses (`Fin 3`) -/

section Witnesses

private lemma antitone_fin_three_321 : Antitone (![3, 2, 1] : Fin 3 → ℝ) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ ; norm_num

private lemma nonneg_fin_three_321 : ∀ i : Fin 3, (0 : ℝ) ≤ (![3, 2, 1] : Fin 3 → ℝ) i := by
  intro i
  fin_cases i <;> norm_num

/-- Positive-determinant `Fin 3` witness: for `A = diagonal ![3, 2, 1]`, the identity SVD yields
`kabschRotation = 1 ∈ SO(3)` with maximum trace `6` over `SO(3)`. -/
theorem kabschRotation_pos_witness_fin_three :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![3, 2, 1]
    ∃ D : FullSVD 3 3,
      D.IsFullSVD A ∧
      kabschRotation D.U D.V = 1 ∧
      kabschRotation D.U D.V ∈ specialOrthogonalGroup (Fin 3) ℝ ∧
      (kabschRotation D.U D.V * Aᵀ).trace = 6 ∧
      ∀ R ∈ specialOrthogonalGroup (Fin 3) ℝ, (R * Aᵀ).trace ≤ 6 := by
  intro A
  let D : FullSVD 3 3 := ⟨1, ![3, 2, 1], 1⟩
  have hD : D.IsFullSVD A := by
    refine ⟨OneMemClass.one_mem _, OneMemClass.one_mem _, nonneg_fin_three_321,
      antitone_fin_three_321, ?_⟩
    rw [FullSVD.eval_def, Matrix.one_mul, transpose_one, Matrix.mul_one,
      fullSVD_sigmaMatrix_eq_diagonal D]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, D]
  have hsign : kabschSign D.U D.V = 1 := by
    rw [kabschSign_def]
    simp [D]
  have hrot : kabschRotation D.U D.V = 1 := by
    rw [kabschRotation_def, hsign, kabschDiag_one]
    simp [D]
  have htr : (kabschRotation D.U D.V * Aᵀ).trace = 6 := by
    rw [trace_kabschRotation_mul_transpose_fin_three hD, hsign]
    norm_num [D]
  refine ⟨D, hD, hrot, kabschRotation_mem_specialOrthogonalGroup hD.1 hD.2.1, htr, fun R hR ↦ ?_⟩
  rw [← htr]
  exact trace_mul_transpose_le_kabschRotation hD hR

/-- Reflection-separation `Fin 3` witness: for `A = diagonal ![3, 2, -1]`, the reflection
`Q = diagonal ![1, 1, -1] ∈ O(3) \ SO(3)` attains trace `6`, whereas over `SO(3)` the Kabsch
rotation is `1 ∈ SO(3)` with sharp maximum trace `4 < 6`. -/
theorem kabschRotation_reflection_separation_fin_three :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![3, 2, -1]
    let Q : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 1, -1]
    Q ∈ orthogonalGroup (Fin 3) ℝ ∧
    Q ∉ specialOrthogonalGroup (Fin 3) ℝ ∧
    (Q * Aᵀ).trace = 6 ∧
    ∃ D : FullSVD 3 3,
      D.IsFullSVD A ∧
      kabschRotation D.U D.V = 1 ∧
      kabschRotation D.U D.V ∈ specialOrthogonalGroup (Fin 3) ℝ ∧
      (kabschRotation D.U D.V * Aᵀ).trace = 4 ∧
      ∀ R ∈ specialOrthogonalGroup (Fin 3) ℝ, (R * Aᵀ).trace ≤ 4 := by
  intro A Q
  have hQ_eq : Q = kabschDiag 3 (-1) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q]
  have hQ_orth : Q ∈ orthogonalGroup (Fin 3) ℝ := by
    rw [hQ_eq]
    exact kabschDiag_mem_orthogonalGroup (by norm_num)
  have hQ_det : Q.det = -1 := by
    rw [hQ_eq]
    exact det_kabschDiag (by omega) (-1)
  have hQ_not_so : Q ∉ specialOrthogonalGroup (Fin 3) ℝ := by
    intro h
    have h1 := (mem_specialOrthogonalGroup_iff.mp h).2
    linarith
  have hQ_tr : (Q * Aᵀ).trace = 6 := by
    simp only [Q, A, diagonal_transpose, diagonal_mul_diagonal, trace_diagonal, Fin.sum_univ_three]
    norm_num
  let D : FullSVD 3 3 := ⟨1, ![3, 2, 1], Q⟩
  have hD : D.IsFullSVD A := by
    refine ⟨OneMemClass.one_mem _, hQ_orth, nonneg_fin_three_321, antitone_fin_three_321, ?_⟩
    rw [FullSVD.eval_def, Matrix.one_mul, fullSVD_sigmaMatrix_eq_diagonal D]
    simp only [D, Q, diagonal_transpose, diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have hsign : kabschSign D.U D.V = -1 := by
    rw [kabschSign_eq_det_mul hD.1 hD.2.1]
    simpa only [D, Matrix.one_mul] using hQ_det
  have hrot : kabschRotation D.U D.V = 1 := by
    rw [kabschRotation_def, hsign]
    have hQt : Qᵀ = Q := by simp [Q]
    rw [show D.U = 1 from rfl, show D.V = Q from rfl, Matrix.one_mul, hQt, ← hQ_eq]
    have hQQ : Q * Qᵀ = 1 := (mem_orthogonalGroup_iff (Fin 3) ℝ).mp hQ_orth
    rwa [hQt] at hQQ
  have htr : (kabschRotation D.U D.V * Aᵀ).trace = 4 := by
    rw [trace_kabschRotation_mul_transpose_fin_three hD, hsign]
    norm_num [D]
  refine ⟨hQ_orth, hQ_not_so, hQ_tr, D, hD, hrot,
    kabschRotation_mem_specialOrthogonalGroup hD.1 hD.2.1, htr, fun R hR ↦ ?_⟩
  rw [← htr]
  exact trace_mul_transpose_le_kabschRotation hD hR

end Witnesses

end Matrix
