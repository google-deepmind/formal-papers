module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Polynomial Nonvanishing and Matrix Rank Lower Semicontinuity

Provides polynomial nonvanishing over infinite fields and matrix rank lower semicontinuity
via maximal nonsingular square submatrices, used in Horace degenerations for rational combs of
maximal quadric rank.

## Main declarations

* `AlgebraicGeometry.exists_eval_ne_zero_of_poly_ne_zero`: a nonzero univariate polynomial over
  an infinite field admits a nonvanishing point.
* `AlgebraicGeometry.exists_eval_ne_zero_of_mvPoly_ne_zero`: a nonzero multivariate polynomial
  over an infinite field admits a nonvanishing point.
* `AlgebraicGeometry.exists_submatrix_det_ne_zero`: extracts a maximal nonsingular square
  submatrix of size `card κ - finrank (ker A.mulVecLin)`.
* `AlgebraicGeometry.finrank_ker_le_of_submatrix_det_ne_zero`: bounds kernel dimension from a
  nonsingular square submatrix.
* `AlgebraicGeometry.exists_param_finrank_ker_le`: lower semicontinuity of polynomial matrix
  rank at `0` avoiding roots of a nonzero polynomial.
-/

@[expose] public section

open scoped BigOperators Polynomial

namespace AlgebraicGeometry

section MatrixRank

variable {k : Type*} [Field k]

/-- A nonzero univariate polynomial over an infinite field has a nonvanishing point. -/
theorem exists_eval_ne_zero_of_poly_ne_zero [Infinite k] {p : k[X]} (hp : p ≠ 0) :
    ∃ x : k, p.eval x ≠ 0 := by
  classical
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset p.roots.toFinset
  refine ⟨x, fun h ↦ hx ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
  exact h

/-- A nonzero multivariate polynomial over an infinite field has a nonvanishing point. -/
theorem exists_eval_ne_zero_of_mvPoly_ne_zero [Infinite k] {σ : Type*}
    {p : MvPolynomial σ k} (hp : p ≠ 0) :
    ∃ x : σ → k, MvPolynomial.eval x p ≠ 0 := by
  by_contra h
  push Not at h
  exact hp (MvPolynomial.funext fun x ↦ by simpa using h x)

/-- Helper: given a finite family `f : ι → V` spanning a subspace `W`, there exist
`c = finrank W` indices `idx : Fin c → ι` whose images are linearly independent. -/
private theorem exists_fin_linearIndependent_of_span {V ι : Type*} [AddCommGroup V]
    [Module k V] [Finite ι]
    (f : ι → V) :
    ∃ (idx : Fin (Module.finrank k (Submodule.span k (Set.range f))) → ι),
      LinearIndependent k (f ∘ idx) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let W := Submodule.span k (Set.range f)
  obtain ⟨I, hI_sub, hI_span, hI_ind⟩ := exists_linearIndependent k (Set.range f)
  have hI_fin : I.Finite := (Set.finite_range f).subset hI_sub
  let _ : Fintype I := hI_fin.fintype
  have hcard : Fintype.card I = Module.finrank k W := by
    have h1 := finrank_span_eq_card (R := k) hI_ind
    have h2 : Submodule.span k (Set.range ((↑) : I → V)) = W := by
      simpa [Subtype.range_coe] using hI_span
    rw [h2] at h1
    exact h1.symm
  let e : Fin (Module.finrank k W) ≃ I := (Fintype.equivFinOfCardEq hcard).symm
  have hmem : ∀ a : Fin (Module.finrank k W), ∃ i : ι, f i = (e a).val :=
    fun a ↦ hI_sub (e a).property
  choose idx hidx using hmem
  refine ⟨idx, ?_⟩
  have hcomp : f ∘ idx = ((↑) : I → V) ∘ e := funext hidx
  rw [hcomp]
  exact hI_ind.comp e e.injective

/-- Extract a maximal nonsingular square submatrix of size `card κ - finrank (ker A.mulVecLin)`. -/
theorem exists_submatrix_det_ne_zero {ι κ : Type*} [Finite ι] [Fintype κ]
    (A : Matrix ι κ k) :
    ∃ (c : ℕ) (rowIdx : Fin c → ι) (colIdx : Fin c → κ),
      c = Fintype.card κ - Module.finrank k (LinearMap.ker A.mulVecLin) ∧
      (A.submatrix rowIdx colIdx).det ≠ 0 := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hspan_col : Submodule.span k (Set.range (fun j : κ ↦ A.col j)) =
      LinearMap.range A.mulVecLin := by
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      refine ⟨Pi.single j 1, ?_⟩
      ext i
      simp [Matrix.mulVec, dotProduct, Matrix.col, Pi.single_apply]
    · rintro _ ⟨v, rfl⟩
      have hv : A.mulVec v = ∑ j : κ, v j • A.col j := by
        ext i
        simp [Matrix.mulVec, dotProduct, Matrix.col, mul_comm]
      rw [Matrix.mulVecLin_apply, hv]
      exact Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  let c := Module.finrank k (Submodule.span k (Set.range (fun j : κ ↦ A.col j)))
  have hc_eq : c = Fintype.card κ - Module.finrank k (LinearMap.ker A.mulVecLin) := by
    have h := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    rw [Module.finrank_pi, ← hspan_col] at h
    omega
  obtain ⟨colIdx, hcol_ind⟩ := exists_fin_linearIndependent_of_span (k := k) (fun j : κ ↦ A.col j)
  let B : Matrix ι (Fin c) k := A.submatrix id colIdx
  have hB_ind : LinearIndependent k (fun a : Fin c ↦ B.col a) := hcol_ind
  have hB_ker : LinearMap.ker B.mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    have hsum : ∑ a : Fin c, v a • B.col a = 0 := by
      ext i
      have hvi := congrFun hv i
      simpa [Matrix.mulVec, dotProduct, Matrix.col, mul_comm] using hvi
    exact funext fun a ↦ (Fintype.linearIndependent_iff.mp hB_ind v hsum) a
  have hB_range : Module.finrank k (LinearMap.range B.mulVecLin) = c := by
    have h := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    rw [hB_ker, finrank_bot, add_zero, Module.finrank_fin_fun] at h
    exact h
  have hBt_span : Submodule.span k (Set.range (fun i : ι ↦ B.row i)) =
      LinearMap.range B.transpose.mulVecLin := by
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      refine ⟨Pi.single i 1, ?_⟩
      ext a
      simp [Matrix.row]
    · rintro _ ⟨v, rfl⟩
      have hv : B.transpose.mulVec v = ∑ i : ι, v i • B.row i := by
        ext a
        simp [Matrix.mulVec, dotProduct, Matrix.row, mul_comm]
      rw [Matrix.mulVecLin_apply, hv]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hBt_fr : Module.finrank k (Submodule.span k (Set.range (fun i : ι ↦ B.row i))) = c := by
    rw [hBt_span]
    have hr : Module.finrank k (LinearMap.range B.transpose.mulVecLin) =
        Module.finrank k (LinearMap.range B.mulVecLin) := by
      rw [Matrix.finrank_range_mulVecLin, Matrix.finrank_range_mulVecLin, Matrix.rank_transpose]
    rw [hr, hB_range]
  obtain ⟨rowIdx0, hrow_ind0⟩ :=
    exists_fin_linearIndependent_of_span (k := k) (fun i : ι ↦ B.row i)
  let rowIdx : Fin c → ι := fun a ↦ rowIdx0 (a.cast hBt_fr.symm)
  refine ⟨c, rowIdx, colIdx, hc_eq, ?_⟩
  have hrow_ind : LinearIndependent k (fun a : Fin c ↦ (A.submatrix rowIdx colIdx).row a) := by
    have hcomp : (fun a : Fin c ↦ (A.submatrix rowIdx colIdx).row a) =
        ((fun i : ι ↦ B.row i) ∘ rowIdx0) ∘ (Fin.cast hBt_fr.symm) := by
      ext a b; rfl
    rw [hcomp]
    exact hrow_ind0.comp _ (Fin.cast_injective _)
  intro hdet
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
  have hsum : ∑ a : Fin c, v a • (A.submatrix rowIdx colIdx).row a = 0 := by
    ext b
    have hvb := congrFun hv b
    simp only [Matrix.vecMul, dotProduct, Matrix.submatrix_apply] at hvb
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    exact hvb
  exact hv0 (funext fun a ↦ (Fintype.linearIndependent_iff.mp hrow_ind v hsum) a)

/-- A nonsingular `c × c` submatrix bounds the kernel dimension by `card κ - c`. -/
theorem finrank_ker_le_of_submatrix_det_ne_zero {ι κ : Type*} [Fintype κ]
    (A : Matrix ι κ k) {c : ℕ} (rowIdx : Fin c → ι) (colIdx : Fin c → κ)
    (hdet : (A.submatrix rowIdx colIdx).det ≠ 0) :
    Module.finrank k (LinearMap.ker A.mulVecLin) ≤ Fintype.card κ - c := by
  classical
  let injCol : (Fin c → k) →ₗ[k] (κ → k) :=
    { toFun := fun v j ↦ ∑ a : Fin c, if colIdx a = j then v a else 0
      map_add' := fun u v ↦ by
        ext j; simp [← Finset.sum_add_distrib, ite_add_zero]
      map_smul' := fun r v ↦ by
        ext j; simp [Finset.mul_sum, apply_ite (r * ·)] }
  let projRow : (ι → k) →ₗ[k] (Fin c → k) :=
    { toFun := fun w a ↦ w (rowIdx a)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hcomp : projRow.comp (A.mulVecLin.comp injCol) =
      (A.submatrix rowIdx colIdx).mulVecLin := by
    apply LinearMap.ext
    intro v
    ext a
    simp only [LinearMap.comp_apply, projRow, injCol, Matrix.mulVecLin_apply,
      LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
    trans ∑ j : κ, ∑ b : Fin c, if colIdx b = j then A (rowIdx a) j * v b else 0
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      split_ifs <;> ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp
  have hinj_sub : Function.Injective (A.submatrix rowIdx colIdx).mulVecLin := by
    intro u v huv
    have h0 : (A.submatrix rowIdx colIdx).mulVec (u - v) = 0 := by
      simpa [Matrix.mulVec_sub] using sub_eq_zero.mpr huv
    exact sub_eq_zero.mp (Matrix.eq_zero_of_mulVec_eq_zero hdet h0)
  have hinj_mid : Function.Injective (A.mulVecLin.comp injCol) := by
    intro u v huv
    apply hinj_sub
    rw [← hcomp]
    exact congrArg projRow huv
  have hle_range : c ≤ Module.finrank k (LinearMap.range A.mulVecLin) := by
    have h1 : LinearMap.range (A.mulVecLin.comp injCol) ≤ LinearMap.range A.mulVecLin := by
      rintro _ ⟨v, rfl⟩
      exact ⟨injCol v, rfl⟩
    have h2 : Module.finrank k (LinearMap.range (A.mulVecLin.comp injCol)) = c := by
      rw [LinearMap.finrank_range_of_inj hinj_mid, Module.finrank_fin_fun]
    rw [← h2]
    exact Submodule.finrank_mono h1
  have hrank := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Module.finrank_pi] at hrank
  omega

/-- Polynomial matrix rank lower semicontinuity at `0`: avoiding finitely many roots of a nonzero
polynomial `q`, there exists `ε : k` with `q.eval ε ≠ 0` and kernel dimension at `ε` at most that
at `0`. -/
theorem exists_param_finrank_ker_le [Infinite k] {ι κ : Type*} [Finite ι] [Fintype κ]
    (M : Matrix ι κ k[X]) {q : k[X]} (hq : q ≠ 0) :
    ∃ ε : k, q.eval ε ≠ 0 ∧
      Module.finrank k (LinearMap.ker (M.map (Polynomial.eval ε)).mulVecLin) ≤
        Module.finrank k (LinearMap.ker (M.map (Polynomial.eval 0)).mulVecLin) := by
  obtain ⟨c, rowIdx, colIdx, hc, hdet0⟩ :=
    exists_submatrix_det_ne_zero (M.map (Polynomial.eval 0))
  let p : k[X] := (M.submatrix rowIdx colIdx).det
  have hp_map : ∀ t : k,
      p.eval t = ((M.map (Polynomial.eval t)).submatrix rowIdx colIdx).det := by
    intro t
    have h := RingHom.map_det (Polynomial.evalRingHom t) (M.submatrix rowIdx colIdx)
    simpa [p, Matrix.submatrix_map] using h
  have hp0 : p.eval 0 ≠ 0 := by rwa [hp_map 0]
  have hp_ne : p ≠ 0 := fun h ↦ hp0 (by simp [h])
  obtain ⟨ε, hε⟩ := exists_eval_ne_zero_of_poly_ne_zero (mul_ne_zero hq hp_ne)
  rw [Polynomial.eval_mul, mul_ne_zero_iff] at hε
  refine ⟨ε, hε.1, ?_⟩
  have hdetε : ((M.map (Polynomial.eval ε)).submatrix rowIdx colIdx).det ≠ 0 := by
    rw [← hp_map ε]
    exact hε.2
  have hle := finrank_ker_le_of_submatrix_det_ne_zero (M.map (Polynomial.eval ε))
    rowIdx colIdx hdetε
  have hbound : Module.finrank k (LinearMap.ker (M.map (Polynomial.eval 0)).mulVecLin) ≤
      Fintype.card κ := by
    simpa [Module.finrank_pi] using
      Submodule.finrank_le (LinearMap.ker (M.map (Polynomial.eval 0)).mulVecLin)
  omega

end MatrixRank

end AlgebraicGeometry
