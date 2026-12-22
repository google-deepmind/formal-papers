/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.KHessianMeasure.Classical
public import PaperLib.Analysis.NonlinearPotentialPDE.KHessianMeasure.Measure
public import PaperLib.Analysis.NonlinearPotentialPDE.KHessianMeasure.Subharmonic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Adjugate

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.Polynomial.Vieta
import TauCeti.Analysis.Calculus.FDeriv.Adjugate
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic

/-!
# Basic $k$-Hessian Matrix Algebra, Newton Transformations, and Piola Identity

Under standard Lean axioms, algebraic and differential foundations for the $k$-Hessian invariants
$S_k(A)$ on
$N \times N$ real and complex matrices:

* Eigenvalue formula, scaling, transpose and orthogonal conjugation invariance, and the generating
  polynomial $\det(t I + A) = \sum_{j=0}^N S_j(A) t^{N-j}$ over $\mathbb{R}$ and $\mathbb{C}$.
* Symmetry, additivity, and homogeneity of `euclidHessian` for $C^2$ functions on open sets.
* Newton transformations $T_m(A) = \sum_{r=0}^m (-1)^r S_{m-r}(A) A^r$, Cayley–Hamilton identity
  $T_N(A) = 0$, adjugate expansion
  $\mathrm{adj}(t I + A) = \sum_{m=0}^{N-1} t^{N-1-m} T_m(A)$,
  exact directional derivative $\partial_B S_k(A) = \mathrm{tr}(T_{k-1}(A) B)$,
  Euler and trace identities, and the divergence-free Piola identity
  $\sum_i \partial_i (T_m(D^2 u)_{ij}) = 0$.
* Open Gårding cone `IsStrictKAdmPV` and the lower-half-plane Gauss–Lucas lemma
  (`gaussLucas_im_neg`), used in `HessianConeDuality` to prove Gårding hyperbolicity,
  Newton–Maclaurin inequalities, concavity of $S_k^{1/k}$, positivity of $T_{k-1}$, Trudinger's
  diagonal bound, and conic duality of $\overline{\Gamma}_k$.
-/

public section

noncomputable section

open Complex Filter Finset Matrix Metric Polynomial Set Topology
open scoped Matrix RealInnerProductSpace

namespace TauCeti.PDE

/-! ### 1. Basic Matrix, Generating Polynomial, and Hessian Identities -/

section MatrixBasics

variable {N : ℕ}

/-- Helper: a real matrix is Hermitian iff it equals its transpose. -/
private lemma isHermitian_iff_transpose_eq {A : Matrix (Fin N) (Fin N) ℝ} :
    A.IsHermitian ↔ Aᵀ = A := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]

/-- Eigenvalue elementary symmetric sum formula for `elemSymmMatrix`. -/
theorem elemSymmMatrix_eq_esymm_eigenvalues_pub {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) (k : ℕ) :
    elemSymmMatrix k A = (Finset.univ.powersetCard k).sum fun t ↦ t.prod hA.eigenvalues := by
  set s : Multiset ℝ := Finset.univ.val.map hA.eigenvalues
  have hcard : Multiset.card s = N := by simp [s]
  rw [← Finset.esymm_map_val]
  by_cases hkN : k ≤ N
  · rw [elemSymmMatrix_of_le hkN]
    have hpoly : A.charpoly = (s.map fun t : ℝ ↦ X - C t).prod := by
      rw [hA.charpoly_eq]; simp [s, Finset.prod_eq_multiset_prod, Function.comp_def]
    rw [hpoly, Multiset.prod_X_sub_C_coeff s (by omega), hcard, Nat.sub_sub_self hkN, ← mul_assoc,
      ← mul_pow]
    simp [s]
  · rw [elemSymmMatrix_of_gt (Nat.lt_of_not_ge hkN),
      Multiset.esymm_of_card_lt (by omega : Multiset.card s < k)]

/-- Complexified $k$-th elementary symmetric invariant of an $N \times N$ complex matrix. -/
def pvElemSymmC (k : ℕ) (A : Matrix (Fin N) (Fin N) ℂ) : ℂ :=
  if k ≤ N then (-1 : ℂ) ^ k * A.charpoly.coeff (N - k) else 0

theorem elemSymmMatrixC_of_le {k : ℕ} (hk : k ≤ N) (A : Matrix (Fin N) (Fin N) ℂ) :
    pvElemSymmC k A = (-1 : ℂ) ^ k * A.charpoly.coeff (N - k) := by
  simp [pvElemSymmC, hk]

theorem elemSymmMatrixC_of_gt {k : ℕ} (hk : N < k) (A : Matrix (Fin N) (Fin N) ℂ) :
    pvElemSymmC k A = 0 := by
  simp [pvElemSymmC, Nat.not_le.mpr hk]

@[simp]
theorem elemSymmMatrixC_zero (A : Matrix (Fin N) (Fin N) ℂ) :
    pvElemSymmC 0 A = 1 := by
  rw [elemSymmMatrixC_of_le (Nat.zero_le N)]
  have hdeg : A.charpoly.natDegree = N := by simp [Matrix.charpoly_natDegree_eq_dim]
  have hlead : A.charpoly.coeff N = 1 :=
    (congrArg A.charpoly.coeff hdeg.symm).trans A.charpoly_monic.leadingCoeff
  simp [hlead]

/-- `pvElemSymmC` agrees with `elemSymmMatrix` on real matrices cast to `ℂ`. -/
theorem elemSymmMatrixC_map_ofReal (k : ℕ) (A : Matrix (Fin N) (Fin N) ℝ) :
    pvElemSymmC k (A.map Complex.ofReal) = (elemSymmMatrix k A : ℂ) := by
  by_cases hk : k ≤ N
  · rw [elemSymmMatrixC_of_le hk, elemSymmMatrix_of_le hk]
    have hcp : (A.map Complex.ofReal).charpoly = A.charpoly.map (algebraMap ℝ ℂ) := by
      simpa using Matrix.charpoly_map (f := algebraMap ℝ ℂ) A
    rw [hcp, Polynomial.coeff_map]
    simp
  · rw [elemSymmMatrixC_of_gt (Nat.lt_of_not_ge hk), elemSymmMatrix_of_gt (Nat.lt_of_not_ge hk)]
    simp

/-- Generating polynomial identity over `ℝ`:
$\det(t I + A) = \sum_{j=0}^N S_j(A) t^{N - j}$. -/
theorem det_smul_one_add_eq_sum (A : Matrix (Fin N) (Fin N) ℝ) (t : ℝ) :
    (t • (1 : Matrix (Fin N) (Fin N) ℝ) + A).det =
      ∑ j ∈ Finset.range (N + 1), elemSymmMatrix j A * t ^ (N - j) := by
  have h1 : (t • (1 : Matrix (Fin N) (Fin N) ℝ) + A).det =
      (-1 : ℝ) ^ N * A.charpoly.eval (-t) := by
    rw [Matrix.eval_charpoly]
    have hneg : t • (1 : Matrix (Fin N) (Fin N) ℝ) + A =
        -(Matrix.scalar (Fin N) (-t) - A) := by
      ext i j
      by_cases hij : i = j <;> simp [hij, Matrix.scalar_apply, add_comm]
    rw [hneg, Matrix.det_neg, Fintype.card_fin]
  rw [h1, Polynomial.eval_eq_sum_range' (n := N + 1)
    (by simp [Matrix.charpoly_natDegree_eq_dim]), Finset.mul_sum]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [elemSymmMatrix_of_le hjN]
  have hidx : N + 1 - 1 - j = N - j := by omega
  rw [hidx]
  have hneg_pow : (-t) ^ (N - j) = (-1 : ℝ) ^ (N - j) * t ^ (N - j) := by
    rw [← mul_pow, neg_one_mul]
  rw [hneg_pow]
  have hpow : (-1 : ℝ) ^ N * (-1 : ℝ) ^ (N - j) = (-1 : ℝ) ^ j := by
    rw [← pow_add]
    have heven : N + (N - j) = 2 * (N - j) + j := by omega
    rw [heven, pow_add, pow_mul]
    norm_num
  calc (-1 : ℝ) ^ N * (A.charpoly.coeff (N - j) * ((-1 : ℝ) ^ (N - j) * t ^ (N - j)))
      = ((-1 : ℝ) ^ N * (-1 : ℝ) ^ (N - j)) * A.charpoly.coeff (N - j) * t ^ (N - j) := by ring
    _ = (-1 : ℝ) ^ j * A.charpoly.coeff (N - j) * t ^ (N - j) := by rw [hpow]

/-- Generating polynomial identity over `ℂ`:
$\det(z I + A) = \sum_{j=0}^N S_j(A) z^{N - j}$. -/
theorem det_smul_one_add_eq_sumC (A : Matrix (Fin N) (Fin N) ℂ) (z : ℂ) :
    (z • (1 : Matrix (Fin N) (Fin N) ℂ) + A).det =
      ∑ j ∈ Finset.range (N + 1), pvElemSymmC j A * z ^ (N - j) := by
  have h1 : (z • (1 : Matrix (Fin N) (Fin N) ℂ) + A).det =
      (-1 : ℂ) ^ N * A.charpoly.eval (-z) := by
    rw [Matrix.eval_charpoly]
    have hneg : z • (1 : Matrix (Fin N) (Fin N) ℂ) + A =
        -(Matrix.scalar (Fin N) (-z) - A) := by
      ext i j
      by_cases hij : i = j <;> simp [hij, Matrix.scalar_apply, add_comm]
    rw [hneg, Matrix.det_neg, Fintype.card_fin]
  rw [h1, Polynomial.eval_eq_sum_range' (n := N + 1)
    (by simp [Matrix.charpoly_natDegree_eq_dim]), Finset.mul_sum]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [elemSymmMatrixC_of_le hjN]
  have hidx : N + 1 - 1 - j = N - j := by omega
  rw [hidx]
  have hneg_pow : (-z) ^ (N - j) = (-1 : ℂ) ^ (N - j) * z ^ (N - j) := by
    rw [← mul_pow, neg_one_mul]
  rw [hneg_pow]
  have hpow : (-1 : ℂ) ^ N * (-1 : ℂ) ^ (N - j) = (-1 : ℂ) ^ j := by
    rw [← pow_add]
    have heven : N + (N - j) = 2 * (N - j) + j := by omega
    rw [heven, pow_add, pow_mul]
    norm_num
  calc (-1 : ℂ) ^ N * (A.charpoly.coeff (N - j) * ((-1 : ℂ) ^ (N - j) * z ^ (N - j)))
      = ((-1 : ℂ) ^ N * (-1 : ℂ) ^ (N - j)) * A.charpoly.coeff (N - j) * z ^ (N - j) := by ring
    _ = (-1 : ℂ) ^ j * A.charpoly.coeff (N - j) * z ^ (N - j) := by rw [hpow]

private lemma eval_finset_sum_poly {R ι : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → R[X]) (x : R) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

private lemma coeff_finset_sum_poly {R ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → R[X]) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n :=
  map_sum (Polynomial.lcoeff R n) f s

private lemma continuous_sum_aux {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [AddCommMonoid Y] [ContinuousAdd Y] (s : Finset ι) {f : ι → X → Y}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    exact h1.add h2

private lemma continuous_coeff_prod_aux {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) {f : ι → X → ℂ[X]}
    (hf : ∀ i ∈ s, ∀ m : ℕ, Continuous fun x ↦ (f i x).coeff m) :
    ∀ m : ℕ, Continuous fun x ↦ (∏ i ∈ s, f i x).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => intro m; simp only [Finset.prod_empty]; exact continuous_const
  | insert a s ha ih =>
    intro m
    simp_rw [Finset.prod_insert ha, Polynomial.coeff_mul]
    refine continuous_sum_aux _ fun p _ ↦
      (hf a (Finset.mem_insert_self a s) p.1).mul
        (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) p.2)

private lemma differentiableAt_coeff_prod_aux {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (s : Finset ι) {f : ι → E → ℝ[X]} {x : E}
    (hf : ∀ i ∈ s, ∀ m : ℕ, DifferentiableAt ℝ (fun y ↦ (f i y).coeff m) x) :
    ∀ m : ℕ, DifferentiableAt ℝ (fun y ↦ (∏ i ∈ s, f i y).coeff m) x := by
  classical
  induction s using Finset.induction_on with
  | empty => intro m; simp only [Finset.prod_empty]; exact differentiableAt_const _
  | insert a s ha ih =>
    intro m
    simp_rw [Finset.prod_insert ha, Polynomial.coeff_mul]
    refine DifferentiableAt.fun_sum fun p _ ↦
      (hf a (Finset.mem_insert_self a s) p.1).mul
        (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) p.2)

private lemma tendsto_sum_aux {α Y ι : Type*} {l : Filter α} [TopologicalSpace Y]
    [AddCommMonoid Y] [ContinuousAdd Y] (s : Finset ι) {f : ι → α → Y} {c : ι → Y}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (c i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, c i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    exact h1.add h2

private lemma continuous_matrix_entry {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    (i j : Fin N) : Continuous fun Z : Matrix (Fin N) (Fin N) 𝕜 ↦ Z i j := by
  let L : Matrix (Fin N) (Fin N) 𝕜 →ₗ[𝕜] 𝕜 :=
    { toFun := fun Z ↦ Z i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact L.continuous_of_finiteDimensional

/-- Scaling homogeneity of `pvElemSymmC`: $S_k(c A) = c^k S_k(A)$. -/
theorem elemSymmMatrixC_smul (k : ℕ) (c : ℂ) (A : Matrix (Fin N) (Fin N) ℂ) :
    pvElemSymmC k (c • A) = c ^ k * pvElemSymmC k A := by
  by_cases hk : k ≤ N
  · rcases eq_or_ne c 0 with rfl | hc
    · by_cases hk0 : k = 0
      · subst hk0; simp
      · rw [zero_smul, zero_pow hk0, zero_mul, elemSymmMatrixC_of_le hk, Matrix.charpoly_zero,
          Fintype.card_fin, Polynomial.coeff_X_pow]
        have hne : N - k ≠ N := by omega
        simp [hne]
    · have hpoly : (∑ j ∈ Finset.range (N + 1), C (pvElemSymmC j (c • A)) * X ^ (N - j)) =
          (∑ j ∈ Finset.range (N + 1), C (c ^ j * pvElemSymmC j A) * X ^ (N - j)) := by
        apply Polynomial.funext
        intro z
        rw [eval_finset_sum_poly, eval_finset_sum_poly]
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        rw [← det_smul_one_add_eq_sumC]
        have hfact : z • (1 : Matrix (Fin N) (Fin N) ℂ) + c • A =
            c • ((z / c) • (1 : Matrix (Fin N) (Fin N) ℂ) + A) := by
          ext i j; simp; field_simp
        rw [hfact, Matrix.det_smul, Fintype.card_fin, det_smul_one_add_eq_sumC, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [div_pow]
        have hpow : c ^ N = c ^ j * c ^ (N - j) := by rw [← pow_add, Nat.add_sub_of_le hjN]
        rw [hpow]
        field_simp
      have hcoeff := congrArg (fun p : ℂ[X] ↦ p.coeff (N - k)) hpoly
      rw [coeff_finset_sum_poly, coeff_finset_sum_poly] at hcoeff
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hcoeff
      have hmem : k ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
      have hL : (∑ j ∈ Finset.range (N + 1),
          pvElemSymmC j (c • A) * if N - k = N - j then (1 : ℂ) else 0) =
          pvElemSymmC k (c • A) := by
        rw [Finset.sum_eq_single k]
        · simp
        · intro j hj hne
          have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hsub : N - k ≠ N - j := by omega
          simp [hsub]
        · intro h; exact absurd hmem h
      have hR : (∑ j ∈ Finset.range (N + 1),
          c ^ j * pvElemSymmC j A * if N - k = N - j then (1 : ℂ) else 0) =
          c ^ k * pvElemSymmC k A := by
        rw [Finset.sum_eq_single k]
        · simp
        · intro j hj hne
          have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hsub : N - k ≠ N - j := by omega
          simp [hsub]
        · intro h; exact absurd hmem h
      rw [hL, hR] at hcoeff
      exact hcoeff
  · rw [elemSymmMatrixC_of_gt (Nat.lt_of_not_ge hk), elemSymmMatrixC_of_gt (Nat.lt_of_not_ge hk),
      mul_zero]

/-- Scaling homogeneity of `elemSymmMatrix`: $S_k(c A) = c^k S_k(A)$. -/
theorem pvElemSymm_smul (k : ℕ) (c : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) :
    elemSymmMatrix k (c • A) = c ^ k * elemSymmMatrix k A := by
  have h := elemSymmMatrixC_smul k (c : ℂ) (A.map Complex.ofReal)
  have hmap : (c : ℂ) • A.map Complex.ofReal = (c • A).map Complex.ofReal := by
    ext i j; simp
  rw [hmap, elemSymmMatrixC_map_ofReal, elemSymmMatrixC_map_ofReal] at h
  exact_mod_cast h

/-- Orthogonal conjugation invariance of `elemSymmMatrix`: $S_k(O^\top A O) = S_k(A)$. -/
theorem elemSymmMatrix_conj_orth (k : ℕ) {A O : Matrix (Fin N) (Fin N) ℝ}
    (hO : Oᵀ * O = 1) :
    elemSymmMatrix k (Oᵀ * A * O) = elemSymmMatrix k A := by
  have hO' : O * Oᵀ = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hO
  have hcp : (Oᵀ * A * O).charpoly = A.charpoly := by
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hO', Matrix.one_mul]
  rw [elemSymmMatrix_def, elemSymmMatrix_def, hcp]

/-- `elemSymmMatrix` is invariant under transpose. -/
theorem pvElemSymm_transpose (k : ℕ) (A : Matrix (Fin N) (Fin N) ℝ) :
    elemSymmMatrix k Aᵀ = elemSymmMatrix k A := by
  rw [elemSymmMatrix_def, elemSymmMatrix_def, Matrix.charpoly_transpose]

/-- Every $C^2$ function has a symmetric (`IsHermitian`) `euclidHessian` on an open set. -/
theorem pv_hessian_isHerm {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {D : Set (EuclideanSpace ℝ (Fin N))} (hDo : IsOpen D) (hu : ContDiffOn ℝ 2 u D)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ D) :
    (euclidHessian u x).IsHermitian := by
  rw [isHermitian_iff_transpose_eq]
  ext i j
  simp only [Matrix.transpose_apply, euclidHessian_apply]
  have hu_at : ContDiffAt ℝ 2 u x := hu.contDiffAt (hDo.mem_nhds hx)
  have hsymm := hu_at.isSymmSndFDerivAt (by simp)
  have hdiff : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu_at.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hclm : ∀ v : EuclideanSpace ℝ (Fin N),
      fderiv ℝ (fun y ↦ fderiv ℝ u y v) x =
        (ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ u) x) := fun v ↦
    ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x hdiff.hasFDerivAt).fderiv
  rw [hclm, hclm]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  exact hsymm.eq (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)

/-- `euclidHessian` is additive for $C^2$ functions on an open set. -/
theorem pv_hessian_add {u v : EuclideanSpace ℝ (Fin N) → ℝ}
    {D : Set (EuclideanSpace ℝ (Fin N))} (hDo : IsOpen D)
    (hu : ContDiffOn ℝ 2 u D) (hv : ContDiffOn ℝ 2 v D)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ D) :
    euclidHessian (fun y ↦ u y + v y) x = euclidHessian u x + euclidHessian v x := by
  ext i j
  simp only [Matrix.add_apply, euclidHessian_apply]
  have hnhds : D ∈ 𝓝 x := hDo.mem_nhds hx
  have hu_at : ContDiffAt ℝ 2 u x := hu.contDiffAt hnhds
  have hv_at : ContDiffAt ℝ 2 v x := hv.contDiffAt hnhds
  have hev : (fun y ↦ fderiv ℝ (fun z ↦ u z + v z) y (EuclideanSpace.single j 1)) =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ u y (EuclideanSpace.single j 1) +
        fderiv ℝ v y (EuclideanSpace.single j 1) := by
    filter_upwards [hnhds] with y hy
    have hdu := (hu.contDiffAt (hDo.mem_nhds hy)).differentiableAt (by norm_num)
    have hdv := (hv.contDiffAt (hDo.mem_nhds hy)).differentiableAt (by norm_num)
    rw [fderiv_fun_add hdu hdv, add_apply]
  rw [hev.fderiv_eq]
  have hdu' : DifferentiableAt ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single j 1)) x :=
    ((hu_at.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
      (differentiableAt_const _)
  have hdv' : DifferentiableAt ℝ (fun y ↦ fderiv ℝ v y (EuclideanSpace.single j 1)) x :=
    ((hv_at.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
      (differentiableAt_const _)
  rw [fderiv_fun_add hdu' hdv', add_apply]

/-- `euclidHessian` scales linearly for $C^2$ functions on an open set. -/
theorem pv_hessian_const_mul {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {D : Set (EuclideanSpace ℝ (Fin N))} (hDo : IsOpen D)
    (hu : ContDiffOn ℝ 2 u D) (c : ℝ) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ D) :
    euclidHessian (fun y ↦ c * u y) x = c • euclidHessian u x := by
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, euclidHessian_apply]
  have hnhds : D ∈ 𝓝 x := hDo.mem_nhds hx
  have hu_at : ContDiffAt ℝ 2 u x := hu.contDiffAt hnhds
  have hev : (fun y ↦ fderiv ℝ (fun z ↦ c * u z) y (EuclideanSpace.single j 1)) =ᶠ[𝓝 x]
      fun y ↦ c * fderiv ℝ u y (EuclideanSpace.single j 1) := by
    filter_upwards [hnhds] with y hy
    have hdu := (hu.contDiffAt (hDo.mem_nhds hy)).differentiableAt (by norm_num)
    rw [fderiv_const_mul hdu, smul_apply, smul_eq_mul]
  rw [hev.fderiv_eq]
  have hdu' : DifferentiableAt ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single j 1)) x :=
    ((hu_at.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
      (differentiableAt_const _)
  rw [fderiv_const_mul hdu', smul_apply, smul_eq_mul]

/-- Continuity of `pvElemSymmC k` on complex matrices. -/
theorem continuous_elemSymmMatrixC (k : ℕ) :
    Continuous (pvElemSymmC k : Matrix (Fin N) (Fin N) ℂ → ℂ) := by
  by_cases hk : k ≤ N
  · have heq : (pvElemSymmC k : Matrix (Fin N) (Fin N) ℂ → ℂ) =
        fun Z ↦ (-1 : ℂ) ^ k * Z.charpoly.coeff (N - k) :=
      funext fun Z ↦ elemSymmMatrixC_of_le hk Z
    rw [heq]
    refine continuous_const.mul ?_
    have hcp : ∀ Z : Matrix (Fin N) (Fin N) ℂ,
        Z.charpoly.coeff (N - k) =
          ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            (∏ i : Fin N, Z.charmatrix (σ i) i).coeff (N - k) := fun Z ↦ by
      rw [Matrix.charpoly, Matrix.det_apply', coeff_finset_sum_poly]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [← Polynomial.C_eq_intCast, Polynomial.coeff_C_mul]
    simp_rw [hcp]
    refine continuous_sum_aux Finset.univ fun σ _ ↦ continuous_const.mul ?_
    refine continuous_coeff_prod_aux Finset.univ (fun i _ m ↦ ?_) (N - k)
    simp only [Matrix.charmatrix_apply, Polynomial.coeff_sub, Polynomial.coeff_C]
    refine continuous_const.sub ?_
    split_ifs
    · exact continuous_matrix_entry (σ i) i
    · exact continuous_const
  · have heq : (pvElemSymmC k : Matrix (Fin N) (Fin N) ℂ → ℂ) = fun _ ↦ 0 :=
      funext fun Z ↦ elemSymmMatrixC_of_gt (Nat.lt_of_not_ge hk) Z
    rw [heq]; exact continuous_const

/-- Continuity of `elemSymmMatrix k` on real matrices. -/
theorem cont_pvElemSymm (k : ℕ) :
    Continuous (elemSymmMatrix k : Matrix (Fin N) (Fin N) ℝ → ℝ) := by
  have heq : (elemSymmMatrix k : Matrix (Fin N) (Fin N) ℝ → ℝ) =
      fun A ↦ (pvElemSymmC k (A.map Complex.ofReal)).re := by
    funext A; rw [elemSymmMatrixC_map_ofReal, Complex.ofReal_re]
  rw [heq]
  let L : Matrix (Fin N) (Fin N) ℝ →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ :=
    { toFun := fun A ↦ A.map Complex.ofReal
      map_add' := fun A B ↦ by ext i j; simp
      map_smul' := fun r A ↦ by ext i j; simp }
  exact Complex.continuous_re.comp ((continuous_elemSymmMatrixC k).comp
    L.continuous_of_finiteDimensional)

/-- The complex polynomial $z \mapsto S_k(A + z B)$ has degree $\le k$ and coefficient of $z^k$
equal to $S_k(B)$. -/
theorem exists_poly_elemSymmMatrixC_add_smul (k : ℕ) (A B : Matrix (Fin N) (Fin N) ℂ) :
    ∃ p : ℂ[X], p.natDegree ≤ k ∧ p.coeff k = pvElemSymmC k B ∧
      ∀ z : ℂ, p.eval z = pvElemSymmC k (A + z • B) := by
  by_cases hk : k ≤ N
  · let M : Matrix (Fin N) (Fin N) ℂ[X] := A.map Polynomial.C + (X : ℂ[X]) • B.map Polynomial.C
    let p : ℂ[X] := (-1 : ℂ) ^ k • M.charpoly.coeff (N - k)
    have heval : ∀ z : ℂ, p.eval z = pvElemSymmC k (A + z • B) := fun z ↦ by
      rw [elemSymmMatrixC_of_le hk]
      simp only [p, Polynomial.eval_smul, smul_eq_mul]
      congr 1
      have hmap : M.map (Polynomial.evalRingHom z) = A + z • B := by
        ext i j; simp [M]; ring
      have hcp := Matrix.charpoly_map (f := Polynomial.evalRingHom z) M
      rw [hmap] at hcp
      simpa using (congrArg (fun q : ℂ[X] ↦ q.coeff (N - k)) hcp).symm
    have hinv_lim : Tendsto (fun t : ℝ ↦ ((t : ℂ)⁻¹)) atTop (𝓝 0) :=
      ((Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero).congr fun t ↦ by simp
    have hdeg_le : p.natDegree ≤ k := by
      by_contra hgt
      push Not at hgt
      set d := p.natDegree
      have hd_pos : 0 < d := by omega
      have hlead : p.coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (by
        intro hp0
        have h0 : d = 0 := by dsimp only [d]; rw [hp0, Polynomial.natDegree_zero]
        omega)
      have h1 : Tendsto (fun t : ℝ ↦ p.eval (t : ℂ) / (t : ℂ) ^ d) atTop (𝓝 (p.coeff d)) := by
        have hsum : ∀ᶠ t : ℝ in atTop,
            ∑ i ∈ Finset.range (d + 1), p.coeff i * ((t : ℂ)⁻¹) ^ (d - i) =
              p.eval (t : ℂ) / (t : ℂ) ^ d := by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
          have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
          rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_self d), Finset.sum_div]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hd_split : (t : ℂ) ^ d = (t : ℂ) ^ i * (t : ℂ) ^ (d - i) := by
            rw [← pow_add, Nat.add_sub_of_le hid]
          rw [inv_pow, hd_split]
          field_simp
        refine Tendsto.congr' hsum ?_
        have hterm : ∀ i ∈ Finset.range (d + 1),
            Tendsto (fun t : ℝ ↦ p.coeff i * ((t : ℂ)⁻¹) ^ (d - i)) atTop
              (𝓝 (if i = d then p.coeff d else 0)) := fun i hi ↦ by
          have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          by_cases h : i = d
          · subst h; simp
          · have hsub : d - i ≠ 0 := by omega
            simp only [h, ite_false]
            simpa [zero_pow hsub] using (hinv_lim.pow (d - i)).const_mul (p.coeff i)
        simpa [Finset.mem_range.mpr (Nat.lt_succ_self d)] using
          tendsto_sum_aux (Finset.range (d + 1)) hterm
      have h2 : Tendsto (fun t : ℝ ↦ p.eval (t : ℂ) / (t : ℂ) ^ d) atTop (𝓝 0) := by
        have hmat : Tendsto (fun t : ℝ ↦ (t : ℂ)⁻¹ • A + B) atTop (𝓝 B) := by
          simpa using (hinv_lim.smul_const A).add tendsto_const_nhds
        have hlimB : Tendsto (fun t : ℝ ↦ pvElemSymmC k ((t : ℂ)⁻¹ • A + B)) atTop
            (𝓝 (pvElemSymmC k B)) :=
          ((continuous_elemSymmMatrixC k).tendsto B).comp hmat
        have hinv_pow : Tendsto (fun t : ℝ ↦ ((t : ℂ)⁻¹) ^ (d - k)) atTop (𝓝 0) := by
          simpa [zero_pow (by omega : d - k ≠ 0)] using hinv_lim.pow (d - k)
        have hprod := hlimB.mul hinv_pow
        rw [mul_zero] at hprod
        refine hprod.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
        rw [heval (t : ℂ)]
        have hsc : A + (t : ℂ) • B = (t : ℂ) • ((t : ℂ)⁻¹ • A + B) := by
          rw [smul_add, smul_smul, mul_inv_cancel₀ htC, one_smul]
        rw [hsc, elemSymmMatrixC_smul]
        have hd_split : (t : ℂ) ^ d = (t : ℂ) ^ k * (t : ℂ) ^ (d - k) := by
          rw [← pow_add, Nat.add_sub_of_le (le_of_lt hgt)]
        rw [hd_split, inv_pow]
        field_simp
      exact hlead (tendsto_nhds_unique h1 h2)
    have hcoeff_k : p.coeff k = pvElemSymmC k B := by
      have h1 : Tendsto (fun t : ℝ ↦ p.eval (t : ℂ) / (t : ℂ) ^ k) atTop (𝓝 (p.coeff k)) := by
        have hsum : ∀ᶠ t : ℝ in atTop,
            ∑ i ∈ Finset.range (k + 1), p.coeff i * ((t : ℂ)⁻¹) ^ (k - i) =
              p.eval (t : ℂ) / (t : ℂ) ^ k := by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
          have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
          rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg_le), Finset.sum_div]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hk_split : (t : ℂ) ^ k = (t : ℂ) ^ i * (t : ℂ) ^ (k - i) := by
            rw [← pow_add, Nat.add_sub_of_le hik]
          rw [inv_pow, hk_split]
          field_simp
        refine Tendsto.congr' hsum ?_
        have hterm : ∀ i ∈ Finset.range (k + 1),
            Tendsto (fun t : ℝ ↦ p.coeff i * ((t : ℂ)⁻¹) ^ (k - i)) atTop
              (𝓝 (if i = k then p.coeff k else 0)) := fun i hi ↦ by
          have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          by_cases h : i = k
          · subst h; simp
          · have hsub : k - i ≠ 0 := by omega
            simp only [h, ite_false]
            simpa [zero_pow hsub] using (hinv_lim.pow (k - i)).const_mul (p.coeff i)
        simpa [Finset.mem_range.mpr (Nat.lt_succ_self k)] using
          tendsto_sum_aux (Finset.range (k + 1)) hterm
      have h2 : Tendsto (fun t : ℝ ↦ p.eval (t : ℂ) / (t : ℂ) ^ k) atTop
          (𝓝 (pvElemSymmC k B)) := by
        have hmat : Tendsto (fun t : ℝ ↦ (t : ℂ)⁻¹ • A + B) atTop (𝓝 B) := by
          simpa using (hinv_lim.smul_const A).add tendsto_const_nhds
        refine (((continuous_elemSymmMatrixC k).tendsto B).comp hmat).congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
        dsimp only [Function.comp_def]
        rw [heval (t : ℂ)]
        have hsc : A + (t : ℂ) • B = (t : ℂ) • ((t : ℂ)⁻¹ • A + B) := by
          rw [smul_add, smul_smul, mul_inv_cancel₀ htC, one_smul]
        rw [hsc, elemSymmMatrixC_smul, mul_div_cancel_left₀ _ (pow_ne_zero k htC)]
      exact tendsto_nhds_unique h1 h2
    exact ⟨p, hdeg_le, hcoeff_k, heval⟩
  · refine ⟨0, by simp, ?_, fun z ↦ ?_⟩
    · simp [elemSymmMatrixC_of_gt (Nat.lt_of_not_ge hk)]
    · simp [elemSymmMatrixC_of_gt (Nat.lt_of_not_ge hk)]

end MatrixBasics

/-! ### 2. Newton Transformations, Exact Derivative, and Piola Identity -/

section NewtonTransformations

variable {N : ℕ}

/-- The $m$-th Newton transformation $T_m(A)$ defined recursively by
$T_0(A) = I$ and $T_{m+1}(A) = S_{m+1}(A) I - T_m(A) A$. -/
def newtonTensor : ℕ → Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ
  | 0, _ => 1
  | m + 1, A => elemSymmMatrix (m + 1) A • (1 : Matrix (Fin N) (Fin N) ℝ) - newtonTensor m A * A

@[simp]
theorem newtonTensor_zero (A : Matrix (Fin N) (Fin N) ℝ) : newtonTensor 0 A = 1 := by
  rfl

theorem newtonTensor_succ (m : ℕ) (A : Matrix (Fin N) (Fin N) ℝ) :
    newtonTensor (m + 1) A =
      elemSymmMatrix (m + 1) A • (1 : Matrix (Fin N) (Fin N) ℝ) - newtonTensor m A * A := by
  rfl

/-- `newtonTensor m A` commutes with `A`. -/
theorem newtonTensor_mul_comm (m : ℕ) (A : Matrix (Fin N) (Fin N) ℝ) :
    newtonTensor m A * A = A * newtonTensor m A := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [newtonTensor_succ, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      Matrix.mul_assoc, ih]

/-- Explicit polynomial expansion $T_m(A) = \sum_{r=0}^m (-1)^r S_{m-r}(A) A^r$. -/
theorem newtonTensor_eq_sum (m : ℕ) (A : Matrix (Fin N) (Fin N) ℝ) :
    newtonTensor m A =
      ∑ r ∈ Finset.range (m + 1), (-1 : ℝ) ^ r • (elemSymmMatrix (m - r) A • A ^ r) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [newtonTensor_succ, ih, Finset.sum_mul, Finset.sum_range_succ'
      (fun r ↦ (-1 : ℝ) ^ r • (elemSymmMatrix (m + 1 - r) A • A ^ r))]
    simp only [pow_zero, one_smul, Nat.sub_zero, Nat.succ_sub_succ]
    rw [sub_eq_add_neg, add_comm, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [pow_succ', neg_one_mul, neg_smul, smul_mul_assoc, smul_mul_assoc, pow_succ]

/-- Cayley–Hamilton vanishing: $T_N(A) = 0$. -/
theorem newtonTensor_self (A : Matrix (Fin N) (Fin N) ℝ) :
    newtonTensor N A = 0 := by
  rw [newtonTensor_eq_sum]
  have hch : Polynomial.aeval A A.charpoly = 0 := Matrix.aeval_self_charpoly A
  have hexp : Polynomial.aeval A A.charpoly =
      ∑ r ∈ Finset.range (N + 1), A.charpoly.coeff r • A ^ r := by
    rw [Polynomial.aeval_eq_sum_range' (n := N + 1)
      (by simp [Matrix.charpoly_natDegree_eq_dim])]
  have hrel : ∑ r ∈ Finset.range (N + 1), (-1 : ℝ) ^ r • (elemSymmMatrix (N - r) A • A ^ r) =
      (-1 : ℝ) ^ N • Polynomial.aeval A A.charpoly := by
    rw [hexp, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrN : r ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [elemSymmMatrix_of_le (Nat.sub_le N r), Nat.sub_sub_self hrN, smul_smul, smul_smul,
      ← mul_assoc, ← pow_add, Nat.add_sub_of_le hrN]
  rw [hrel, hch, smul_zero]

/-- For $m \ge N$, $T_m(A) = 0$. -/
theorem newtonTensor_of_ge {m : ℕ} (hm : N ≤ m) (A : Matrix (Fin N) (Fin N) ℝ) :
    newtonTensor m A = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction d with
  | zero => simpa using newtonTensor_self A
  | succ d ihd =>
    rw [← Nat.add_assoc, newtonTensor_succ, elemSymmMatrix_of_gt (by omega), zero_smul,
      ihd (by omega), Matrix.zero_mul, sub_zero]

/-- If $A$ is symmetric, then $T_m(A)$ is symmetric. -/
theorem newtonTensor_isHermitian (m : ℕ) {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian) :
    (newtonTensor m A).IsHermitian := by
  rw [isHermitian_iff_transpose_eq] at hA ⊢
  induction m with
  | zero => simp
  | succ m ih =>
    rw [newtonTensor_succ, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_one, Matrix.transpose_mul, hA, ih, newtonTensor_mul_comm]

/-- Adjugate polynomial identity:
$\mathrm{adj}(t I + A) = \sum_{m=0}^{N-1} t^{N - 1 - m} T_m(A)$ for all $t \in \mathbb{R}$. -/
theorem adjugate_smul_one_add_eq_sum (A : Matrix (Fin N) (Fin N) ℝ) (t : ℝ) :
    (t • (1 : Matrix (Fin N) (Fin N) ℝ) + A).adjugate =
      ∑ m ∈ Finset.range N, t ^ (N - 1 - m) • newtonTensor m A := by
  have hmul : ∀ s : ℝ, (s • (1 : Matrix (Fin N) (Fin N) ℝ) + A) *
      (∑ m ∈ Finset.range N, s ^ (N - 1 - m) • newtonTensor m A) =
      (s • (1 : Matrix (Fin N) (Fin N) ℝ) + A).det • (1 : Matrix (Fin N) (Fin N) ℝ) := fun s ↦ by
    cases N with
    | zero => ext i; exact i.elim0
    | succ n =>
      rw [add_mul, Finset.mul_sum, Finset.mul_sum, det_smul_one_add_eq_sum]
      have h1 : ∑ m ∈ Finset.range (n + 1),
          (s • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) * (s ^ (n - m) • newtonTensor m A) =
          ∑ m ∈ Finset.range (n + 1), s ^ (n + 1 - m) • newtonTensor m A := by
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
        have he : n + 1 - m = (n - m) + 1 := by omega
        rw [he, pow_succ']
      have h2 : ∑ m ∈ Finset.range (n + 1),
          A * (s ^ (n - m) • newtonTensor m A) =
          ∑ m ∈ Finset.range (n + 1),
            s ^ (n - m) • (elemSymmMatrix (m + 1) A • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) -
              newtonTensor (m + 1) A) := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Matrix.mul_smul, ← newtonTensor_mul_comm]
        congr 1
        rw [newtonTensor_succ]; abel
      simp only [Nat.add_sub_cancel] at h1 h2 ⊢
      rw [h1, h2]
      have htele : (∑ m ∈ Finset.range (n + 1), s ^ (n + 1 - m) • newtonTensor m A) +
          (∑ m ∈ Finset.range (n + 1),
            s ^ (n - m) • (elemSymmMatrix (m + 1) A • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) -
              newtonTensor (m + 1) A)) =
          (∑ j ∈ Finset.range (n + 2),
            (elemSymmMatrix j A * s ^ (n + 1 - j)) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) -
            newtonTensor (n + 1) A := by
        rw [Finset.sum_range_succ' (fun j ↦
          (elemSymmMatrix j A * s ^ (n + 1 - j)) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ))]
        simp only [elemSymmMatrix_zero, one_mul, Nat.sub_zero, Nat.succ_sub_succ]
        rw [Finset.sum_range_succ' (fun m ↦ s ^ (n + 1 - m) • newtonTensor m A)]
        simp only [Nat.sub_zero, newtonTensor_zero, Nat.succ_sub_succ]
        have hshift : ∑ m ∈ Finset.range (n + 1),
            s ^ (n - m) • (elemSymmMatrix (m + 1) A • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) -
              newtonTensor (m + 1) A) =
            (∑ m ∈ Finset.range (n + 1),
              (elemSymmMatrix (m + 1) A * s ^ (n - m)) •
                (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) -
              ∑ m ∈ Finset.range (n + 1), s ^ (n - m) • newtonTensor (m + 1) A := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [smul_sub, smul_smul, mul_comm]
        rw [hshift, Finset.sum_range_succ (fun m ↦ s ^ (n - m) • newtonTensor (m + 1) A) n]
        simp only [Nat.sub_self, pow_zero, one_smul]
        abel
      rw [htele, newtonTensor_self, sub_zero, Finset.sum_smul]
  have hdet_ne : ∃ R : ℝ, ∀ s : ℝ, R < s → (s • (1 : Matrix (Fin N) (Fin N) ℝ) + A).det ≠ 0 := by
    have hdet_lim : Tendsto (fun u : ℝ ↦ ((1 : Matrix (Fin N) (Fin N) ℝ) + u⁻¹ • A).det)
        atTop (𝓝 1) := by
      let P : ℝ[X] := ((1 : Matrix (Fin N) (Fin N) ℝ[X]) + (X : ℝ[X]) • A.map C).det
      have hPeval : ∀ t : ℝ, P.eval t = ((1 : Matrix (Fin N) (Fin N) ℝ) + t • A).det := fun t ↦ by
        have hmap : (Polynomial.evalRingHom t).mapMatrix
            ((1 : Matrix (Fin N) (Fin N) ℝ[X]) + (X : ℝ[X]) • A.map C) =
            (1 : Matrix (Fin N) (Fin N) ℝ) + t • A := by
          ext r c; by_cases h : r = c <;> simp [h] <;> ring
        have hdet := RingHom.map_det (Polynomial.evalRingHom t)
          ((1 : Matrix (Fin N) (Fin N) ℝ[X]) + (X : ℝ[X]) • A.map C)
        rw [hmap] at hdet
        exact hdet
      have h0 : P.eval 0 = 1 := by simp [hPeval]
      have hcont := (P.continuous.tendsto 0).comp tendsto_inv_atTop_zero
      simpa only [Function.comp_def, h0, hPeval] using hcont
    have hev : ∀ᶠ u : ℝ in atTop, 0 < u ∧ 0 < ((1 : Matrix (Fin N) (Fin N) ℝ) + u⁻¹ • A).det :=
      (eventually_gt_atTop (0 : ℝ)).and (hdet_lim.eventually (Ioi_mem_nhds zero_lt_one))
    rcases eventually_atTop.mp hev with ⟨R, hR⟩
    refine ⟨R, fun s hs ↦ ?_⟩
    obtain ⟨hs0, hpos⟩ := hR s hs.le
    have hsc : s • (1 : Matrix (Fin N) (Fin N) ℝ) + A =
        s • ((1 : Matrix (Fin N) (Fin N) ℝ) + s⁻¹ • A) := by
      rw [smul_add, smul_smul, mul_inv_cancel₀ hs0.ne', one_smul]
    rw [hsc, Matrix.det_smul, Fintype.card_fin]
    exact mul_ne_zero (pow_ne_zero N hs0.ne') hpos.ne'
  obtain ⟨R, hR⟩ := hdet_ne
  have hagree_large : ∀ s : ℝ, R < s →
      (s • (1 : Matrix (Fin N) (Fin N) ℝ) + A).adjugate =
        ∑ m ∈ Finset.range N, s ^ (N - 1 - m) • newtonTensor m A := fun s hs ↦ by
    have hinv : IsUnit (s • (1 : Matrix (Fin N) (Fin N) ℝ) + A) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (hR s hs))
    refine hinv.mul_left_cancel ?_
    rw [Matrix.mul_adjugate, hmul s]
  ext i j
  let M : Matrix (Fin N) (Fin N) ℝ[X] := (X : ℝ[X]) • (1 : Matrix (Fin N) (Fin N) ℝ[X]) + A.map C
  let pL : ℝ[X] := M.adjugate i j
  let pR : ℝ[X] := ∑ m ∈ Finset.range N, C (newtonTensor m A i j) * X ^ (N - 1 - m)
  have hpL : ∀ s : ℝ,
      pL.eval s = (s • (1 : Matrix (Fin N) (Fin N) ℝ) + A).adjugate i j := fun s ↦ by
    have hmap :
        (Polynomial.evalRingHom s).mapMatrix M = s • (1 : Matrix (Fin N) (Fin N) ℝ) + A := by
      ext r c; by_cases h : r = c <;> simp [M, h]
    have hadj := RingHom.map_adjugate (Polynomial.evalRingHom s) M
    rw [hmap] at hadj
    exact congrFun (congrFun hadj i) j
  have hpR : ∀ s : ℝ, pR.eval s =
      (∑ m ∈ Finset.range N, s ^ (N - 1 - m) • newtonTensor m A) i j := fun s ↦ by
    simp only [pR, eval_finset_sum_poly, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
  have hpeq : pL = pR := by
    by_contra hne
    have hsub_ne : pL - pR ≠ 0 := sub_ne_zero.mpr hne
    have hfin : {s : ℝ | (pL - pR).eval s = 0}.Finite :=
      (pL - pR).roots.toFinset.finite_toSet.subset fun s hs ↦ by
        simp only [Set.mem_ofPred_eq] at hs
        simp [Polynomial.mem_roots hsub_ne, hs]
    have hinf : (Set.Ioi R).Infinite := Set.Ioi_infinite R
    obtain ⟨s, hsI, hs_ne⟩ := (hinf.sdiff hfin).nonempty
    apply hs_ne
    simp only [Set.mem_ofPred_eq, Polynomial.eval_sub, hpL, hpR, sub_eq_zero]
    exact congrFun (congrFun (hagree_large s hsI) i) j
  rw [← hpL t, ← hpR t, hpeq]

private lemma hasDerivAt_finset_prod_aux {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ → ℝ) (f' : ι → ℝ) {x : ℝ} (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) x) :
    HasDerivAt (fun t ↦ ∏ i ∈ s, f i t)
      (∑ i ∈ s, f' i * ∏ j ∈ s.erase i, f j x) x := by
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const x (1 : ℝ)
  | @insert a s ha ih =>
    have hfa : HasDerivAt (f a) (f' a) x := hf a (Finset.mem_insert_self a s)
    have hfs := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hmul := hfa.mul hfs
    have hfun : (fun t ↦ ∏ i ∈ insert a s, f i t) =
        fun t ↦ f a t * ∏ i ∈ s, f i t := by
      funext t; exact Finset.prod_insert ha
    rw [hfun]
    refine hmul.congr_deriv ?_
    rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne : a ≠ i := fun h ↦ ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hne,
      Finset.prod_insert (fun h ↦ ha (Finset.mem_of_mem_erase h))]
    ring

/-- Exact directional derivative of `elemSymmMatrix k`:
$\left.\frac{d}{dt}\right|_{t=0} S_k(A + t B) = \mathrm{tr}(T_{k-1}(A) B)$
for $1 \le k \le N$. -/
theorem hasDerivAt_elemSymmMatrix {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    (A B : Matrix (Fin N) (Fin N) ℝ) :
    HasDerivAt (fun t : ℝ ↦ elemSymmMatrix k (A + t • B))
      (newtonTensor (k - 1) A * B).trace 0 := by
  have hdet_deriv : ∀ s : ℝ,
      HasDerivAt (fun t : ℝ ↦ (s • (1 : Matrix (Fin N) (Fin N) ℝ) + A + t • B).det)
        (∑ m ∈ Finset.range N, s ^ (N - 1 - m) * (newtonTensor m A * B).trace) 0 := fun s ↦ by
    set A0 : Matrix (Fin N) (Fin N) ℝ := s • 1 + A
    have hentry : ∀ i j : Fin N,
        HasDerivAt (fun t : ℝ ↦ (A0 + t • B) i j) (B i j) 0 := fun i j ↦ by
      simpa [Matrix.add_apply, Matrix.smul_apply] using
        ((hasDerivAt_id (0 : ℝ)).mul_const (B i j)).const_add (A0 i j)
    have hsum : HasDerivAt
        (fun t : ℝ ↦ ∑ σ : Equiv.Perm (Fin N),
          (Equiv.Perm.sign σ : ℝ) * ∏ j : Fin N, (A0 + t • B) (σ j) j)
        (∑ σ : Equiv.Perm (Fin N),
          (Equiv.Perm.sign σ : ℝ) *
            ∑ c : Fin N, B (σ c) c * ∏ j ∈ Finset.univ.erase c, A0 (σ j) j) 0 := by
      refine HasDerivAt.fun_sum fun σ _ ↦ ?_
      have hprod := hasDerivAt_finset_prod_aux Finset.univ
        (fun j t ↦ (A0 + t • B) (σ j) j) (fun j ↦ B (σ j) j) fun j _ ↦ hentry (σ j) j
      simpa [zero_smul, add_zero] using hprod.const_mul (Equiv.Perm.sign σ : ℝ)
    have hfun : (fun t : ℝ ↦ (A0 + t • B).det) =
        fun t : ℝ ↦ ∑ σ : Equiv.Perm (Fin N),
          (Equiv.Perm.sign σ : ℝ) * ∏ j : Fin N, (A0 + t • B) (σ j) j := by
      funext t
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Units.smul_def, zsmul_eq_mul]
    rw [hfun]
    refine hsum.congr_deriv ?_
    have hswap : (∑ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ : ℝ) *
        ∑ c : Fin N, B (σ c) c * ∏ j ∈ Finset.univ.erase c, A0 (σ j) j) =
        ∑ c : Fin N, (A0.updateCol c fun i ↦ B i c).det := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Units.smul_def, zsmul_eq_mul]
      congr 1
      rw [← Finset.mul_prod_erase Finset.univ
        (fun j ↦ (A0.updateCol c fun i ↦ B i c) (σ j) j) (Finset.mem_univ c)]
      simp only [Matrix.updateCol_self]
      congr 1
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [Matrix.updateCol_ne (Finset.ne_of_mem_erase hj)]
    rw [hswap, Matrix.sum_det_updateCol_eq_trace_adjugate_mul, adjugate_smul_one_add_eq_sum,
      Finset.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  have hpoly_real : ∀ j : ℕ, ∃ q : ℝ[X], ∀ t : ℝ, q.eval t = elemSymmMatrix j (A + t • B) := by
    intro j
    by_cases hj : j ≤ N
    · let M : Matrix (Fin N) (Fin N) ℝ[X] := A.map Polynomial.C + (X : ℝ[X]) • B.map Polynomial.C
      refine ⟨(-1 : ℝ) ^ j • M.charpoly.coeff (N - j), fun t ↦ ?_⟩
      rw [elemSymmMatrix_of_le hj]
      simp only [Polynomial.eval_smul, smul_eq_mul]
      congr 1
      have hmap : M.map (Polynomial.evalRingHom t) = A + t • B := by ext r c; simp [M]; ring
      have hcp := Matrix.charpoly_map (f := Polynomial.evalRingHom t) M
      rw [hmap] at hcp
      simpa using (congrArg (fun q : ℝ[X] ↦ q.coeff (N - j)) hcp).symm
    · exact ⟨0, fun t ↦ by simp [elemSymmMatrix_of_gt (Nat.lt_of_not_ge hj)]⟩
  choose q hq using hpoly_real
  have hd_each : ∀ j : ℕ, HasDerivAt (fun t : ℝ ↦ elemSymmMatrix j (A + t • B))
      ((q j).derivative.eval 0) 0 := fun j ↦ by
    simpa only [hq j] using (q j).hasDerivAt 0
  have hd_sum : ∀ s : ℝ,
      HasDerivAt (fun t : ℝ ↦ (s • (1 : Matrix (Fin N) (Fin N) ℝ) + A + t • B).det)
        (∑ j ∈ Finset.range (N + 1), (q j).derivative.eval 0 * s ^ (N - j)) 0 := fun s ↦ by
    have hfun : (fun t : ℝ ↦ (s • (1 : Matrix (Fin N) (Fin N) ℝ) + A + t • B).det) =
        fun t : ℝ ↦ ∑ j ∈ Finset.range (N + 1), elemSymmMatrix j (A + t • B) * s ^ (N - j) := by
      funext t
      rw [add_assoc, det_smul_one_add_eq_sum]
    rw [hfun]
    exact HasDerivAt.fun_sum fun j _ ↦ (hd_each j).mul_const (s ^ (N - j))
  have hpoly_eq : ∀ s : ℝ,
      ∑ j ∈ Finset.range (N + 1), (q j).derivative.eval 0 * s ^ (N - j) =
        ∑ m ∈ Finset.range N, (newtonTensor m A * B).trace * s ^ (N - 1 - m) := fun s ↦ by
    have hu := (hd_sum s).unique (hdet_deriv s)
    simpa [mul_comm] using hu
  have hq0 : (q 0).derivative.eval 0 = 0 := by
    have h0 := hd_each 0
    simp only [elemSymmMatrix_zero] at h0
    exact h0.unique (hasDerivAt_const 0 (1 : ℝ))
  have hP : (∑ m ∈ Finset.range N, C ((q (m + 1)).derivative.eval 0) * X ^ (N - 1 - m)) =
      (∑ m ∈ Finset.range N, C ((newtonTensor m A * B).trace) * X ^ (N - 1 - m)) := by
    apply Polynomial.funext
    intro s
    rw [eval_finset_sum_poly, eval_finset_sum_poly]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have hs := hpoly_eq s
    rw [Finset.sum_range_succ'] at hs
    simp only [hq0, zero_mul, add_zero] at hs
    rw [← hs]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hsub : N - 1 - m = N - (m + 1) := by omega
    rw [hsub]
  have hcoeff := congrArg (fun p : ℝ[X] ↦ p.coeff (N - k)) hP
  rw [coeff_finset_sum_poly, coeff_finset_sum_poly] at hcoeff
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hcoeff
  have hk_mem : k - 1 ∈ Finset.range N := Finset.mem_range.mpr (by omega)
  have hL : (∑ m ∈ Finset.range N,
      (q (m + 1)).derivative.eval 0 * if N - k = N - 1 - m then (1 : ℝ) else 0) =
      (q k).derivative.eval 0 := by
    rw [Finset.sum_eq_single (k - 1)]
    · have h1 : N - 1 - (k - 1) = N - k := by omega
      have h2 : k - 1 + 1 = k := by omega
      rw [h1, h2]; simp
    · intro m hm hne
      have hmN : m < N := Finset.mem_range.mp hm
      have hsub : N - k ≠ N - 1 - m := by omega
      simp [hsub]
    · intro h; exact absurd hk_mem h
  have hR : (∑ m ∈ Finset.range N,
      (newtonTensor m A * B).trace * if N - k = N - 1 - m then (1 : ℝ) else 0) =
      (newtonTensor (k - 1) A * B).trace := by
    rw [Finset.sum_eq_single (k - 1)]
    · have h1 : N - 1 - (k - 1) = N - k := by omega
      rw [h1]; simp
    · intro m hm hne
      have hmN : m < N := Finset.mem_range.mp hm
      have hsub : N - k ≠ N - 1 - m := by omega
      simp [hsub]
    · intro h; exact absurd hk_mem h
  rw [hL, hR] at hcoeff
  rw [← hcoeff]
  exact hd_each k

/-- Euler's identity: $\mathrm{tr}(T_{k-1}(A) A) = k S_k(A)$ for $1 \le k \le N$. -/
theorem trace_newtonTensor_mul_self {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    (A : Matrix (Fin N) (Fin N) ℝ) :
    (newtonTensor (k - 1) A * A).trace = k * elemSymmMatrix k A := by
  have h1 := hasDerivAt_elemSymmMatrix hk1 hkN A A
  have h2 : HasDerivAt (fun t : ℝ ↦ elemSymmMatrix k (A + t • A)) (k * elemSymmMatrix k A) 0 := by
    have hfun : (fun t : ℝ ↦ elemSymmMatrix k (A + t • A)) =
        fun t : ℝ ↦ (1 + t) ^ k * elemSymmMatrix k A := by
      funext t
      have hsc : A + t • A = (1 + t) • A := by rw [add_smul, one_smul]
      rw [hsc, pvElemSymm_smul]
    rw [hfun]
    have hd := (((hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)).pow k).mul_const (elemSymmMatrix k A)
    simpa using hd
  exact h1.unique h2

/-- Trace identity: $\mathrm{tr}(T_{k-1}(A)) = (N - k + 1) S_{k-1}(A)$ for $1 \le k \le N$. -/
theorem trace_newtonTensor {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    (A : Matrix (Fin N) (Fin N) ℝ) :
    (newtonTensor (k - 1) A).trace = (N - k + 1 : ℕ) * elemSymmMatrix (k - 1) A := by
  have h1 : HasDerivAt (fun t : ℝ ↦ elemSymmMatrix k (A + t • (1 : Matrix (Fin N) (Fin N) ℝ)))
      (newtonTensor (k - 1) A).trace 0 := by
    simpa using hasDerivAt_elemSymmMatrix hk1 hkN A 1
  have hdet_shift : ∀ s t : ℝ,
      ∑ j ∈ Finset.range (N + 1), elemSymmMatrix j (A + t • 1) * s ^ (N - j) =
        ∑ r ∈ Finset.range (N + 1), elemSymmMatrix r A * (s + t) ^ (N - r) := fun s t ↦ by
    rw [← det_smul_one_add_eq_sum, ← det_smul_one_add_eq_sum]
    congr 1; rw [add_smul]; abel
  have hSk_shift : ∀ t : ℝ,
      elemSymmMatrix k (A + t • 1) =
        ∑ r ∈ Finset.range (k + 1),
          elemSymmMatrix r A * ((N - r).choose (N - k) : ℝ) * t ^ (k - r) := fun t ↦ by
    have hP : (∑ j ∈ Finset.range (N + 1), C (elemSymmMatrix j (A + t • 1)) * X ^ (N - j)) =
        (∑ r ∈ Finset.range (N + 1), C (elemSymmMatrix r A) * (X + C t) ^ (N - r)) := by
      apply Polynomial.funext
      intro s
      rw [eval_finset_sum_poly, eval_finset_sum_poly]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_add]
      exact hdet_shift s t
    have hcoeff := congrArg (fun p : ℝ[X] ↦ p.coeff (N - k)) hP
    rw [coeff_finset_sum_poly, coeff_finset_sum_poly] at hcoeff
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hcoeff
    have hidx : ∀ j ∈ Finset.range (N + 1), N - k = N - j ↔ j = k := fun j hj ↦ by
      have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      omega
    rw [Finset.sum_eq_single k (fun j hj hne ↦ by simp [(hidx j hj).not.mpr hne])
      (fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hkN)) h)] at hcoeff
    simp only [ite_true, mul_one] at hcoeff
    rw [hcoeff]
    have hbin : ∀ r ∈ Finset.range (N + 1),
        ((X + C t) ^ (N - r)).coeff (N - k) =
          if r ≤ k then ((N - r).choose (N - k) : ℝ) * t ^ (k - r) else 0 := fun r hr ↦ by
      have hrN : r ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [add_pow, coeff_finset_sum_poly]
      by_cases hrk : r ≤ k
      · simp only [hrk, ite_true]
        have hmem : N - k ∈ Finset.range (N - r + 1) := Finset.mem_range.mpr (by omega)
        rw [Finset.sum_eq_single (N - k)]
        · rw [Polynomial.coeff_mul_natCast, ← Polynomial.C_pow, Polynomial.coeff_mul_C,
            Polynomial.coeff_X_pow_self, one_mul, mul_comm]
          have hsub : N - r - (N - k) = k - r := by omega
          rw [hsub]
        · intro m _ hne
          rw [Polynomial.coeff_mul_natCast, ← Polynomial.C_pow, Polynomial.coeff_mul_C,
            Polynomial.coeff_X_pow, ite_eq_right hne.symm, zero_mul, zero_mul]
        · intro h; exact absurd hmem h
      · simp only [hrk, ite_false]
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        have hmr : m ≤ N - r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        have hne : N - k ≠ m := by omega
        rw [Polynomial.coeff_mul_natCast, ← Polynomial.C_pow, Polynomial.coeff_mul_C,
          Polynomial.coeff_X_pow, ite_eq_right hne, zero_mul, zero_mul]
    rw [Finset.sum_congr rfl fun r hr ↦ by rw [hbin r hr]]
    simp only [mul_ite, mul_zero]
    rw [← Finset.sum_filter]
    have hfilt : (Finset.range (N + 1)).filter (fun r ↦ r ≤ k) = Finset.range (k + 1) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hfilt]
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  have h2 : HasDerivAt (fun t : ℝ ↦ elemSymmMatrix k (A + t • 1))
      ((N - k + 1 : ℕ) * elemSymmMatrix (k - 1) A) 0 := by
    simp_rw [hSk_shift]
    have hsum_d := HasDerivAt.fun_sum fun r (_ : r ∈ Finset.range (k + 1)) ↦
      ((hasDerivAt_pow (k - r) (0 : ℝ)).const_mul
        (elemSymmMatrix r A * ((N - r).choose (N - k) : ℝ)))
    convert hsum_d using 1
    rw [Finset.sum_eq_single (k - 1)]
    · have hkr : k - (k - 1) = 1 := by omega
      have hch : (N - (k - 1)).choose (N - k) = N - k + 1 := by
        have h1' : N - (k - 1) = (N - k) + 1 := by omega
        rw [h1', Nat.choose_succ_self_right]
      rw [hkr, hch]
      simp [mul_comm]
    · intro r hr hne
      have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      by_cases hr_eq : r = k
      · subst hr_eq; simp
      · have hgt : 2 ≤ k - r := by omega
        rw [zero_pow (by omega), mul_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  exact h1.unique h2

/-- Divergence-free Piola identity for Newton transformations: for $u \in C^3(D)$ on open $D$,
$\sum_{i} \partial_i \big(T_m(D^2 u(x))_{i, j}\big) = 0$ for all $x \in D$, $m \in \mathbb{N}$,
and $j \in \mathrm{Fin} N$. -/
theorem piola_newtonTensor_hessianMatrix {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {D : Set (EuclideanSpace ℝ (Fin N))} (hDo : IsOpen D) (hu : ContDiffOn ℝ 3 u D)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ D) (m : ℕ) (j : Fin N) :
    ∑ i : Fin N, fderiv ℝ (fun y ↦ newtonTensor m (euclidHessian u y) i j) x
      (EuclideanSpace.single i 1) = 0 := by
  by_cases hmN : m < N
  · have hu_at : ContDiffAt ℝ 3 u x := hu.contDiffAt (hDo.mem_nhds hx)
    have hH_diff : ∀ a b : Fin N, DifferentiableAt ℝ (fun y ↦ euclidHessian u y a b) x := by
      intro a b
      have h1 : ContDiffAt ℝ 2 (fderiv ℝ u) x := hu_at.fderiv_right (m := 2) (by norm_num)
      have h2 : ContDiffAt ℝ 2 (fun y ↦ fderiv ℝ u y (EuclideanSpace.single b 1)) x :=
        h1.clm_apply contDiffAt_const
      have h3 : ContDiffAt ℝ 1 (fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single b 1))) x :=
        h2.fderiv_right (m := 1) (by norm_num)
      have heq : (fun y ↦ euclidHessian u y a b) =
          fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ u z (EuclideanSpace.single b 1)) y
            (EuclideanSpace.single a 1) := funext fun y ↦ euclidHessian_apply u y a b
      rw [heq]
      exact (h3.clm_apply contDiffAt_const).differentiableAt (by norm_num)
    have h3_comm : ∀ a b c : Fin N,
        fderiv ℝ (fun y ↦ euclidHessian u y b c) x (EuclideanSpace.single a 1) =
          fderiv ℝ (fun y ↦ euclidHessian u y a c) x (EuclideanSpace.single b 1) := fun a b c ↦ by
      have hf1 : ContDiffAt ℝ 2 (fun y ↦ fderiv ℝ u y (EuclideanSpace.single c 1)) x :=
        (hu_at.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
      have hsym := hf1.isSymmSndFDerivAt (by simp)
      have hdiff : DifferentiableAt ℝ
          (fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single c 1))) x :=
        (hf1.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
      have hclm : ∀ v : EuclideanSpace ℝ (Fin N),
          fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ u z (EuclideanSpace.single c 1)) y v) x =
            (ContinuousLinearMap.apply ℝ ℝ v).comp
              (fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ u z (EuclideanSpace.single c 1))) x) := fun v ↦
        ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x hdiff.hasFDerivAt).fderiv
      have hdef : ∀ r : Fin N, (fun y ↦ euclidHessian u y r c) =
          fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ u z (EuclideanSpace.single c 1)) y
            (EuclideanSpace.single r 1) := fun r ↦ funext fun y ↦ euclidHessian_apply u y r c
      rw [hdef b, hdef a, hclm, hclm]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
      exact hsym.eq (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)
    have hT_diff : ∀ r (a b : Fin N),
        DifferentiableAt ℝ (fun y ↦ newtonTensor r (euclidHessian u y) a b) x := by
      intro r
      induction r with
      | zero => intro a b; simp [newtonTensor_zero]
      | succ r ih =>
        intro a b
        have hS_diff : DifferentiableAt ℝ
            (fun y ↦ elemSymmMatrix (r + 1) (euclidHessian u y)) x := by
          by_cases hrN : r + 1 ≤ N
          · have heq : (fun y ↦ elemSymmMatrix (r + 1) (euclidHessian u y)) =
                fun y ↦ (-1 : ℝ) ^ (r + 1) *
                  ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
                    (∏ l : Fin N, (euclidHessian u y).charmatrix (σ l) l).coeff (N - (r + 1)) := by
              funext y
              rw [elemSymmMatrix_of_le hrN, Matrix.charpoly, Matrix.det_apply',
                coeff_finset_sum_poly]
              congr 1
              refine Finset.sum_congr rfl fun σ _ ↦ ?_
              rw [← Polynomial.C_eq_intCast, Polynomial.coeff_C_mul]
            rw [heq]
            refine DifferentiableAt.const_mul ?_ _
            refine DifferentiableAt.fun_sum fun σ _ ↦ DifferentiableAt.const_mul ?_ _
            refine differentiableAt_coeff_prod_aux Finset.univ (fun l _ n ↦ ?_) (N - (r + 1))
            simp only [Matrix.charmatrix_apply, Polynomial.coeff_sub, Polynomial.coeff_C]
            refine (differentiableAt_const _).sub ?_
            split_ifs
            · exact hH_diff (σ l) l
            · exact differentiableAt_const _
          · have heq : (fun y ↦ elemSymmMatrix (r + 1) (euclidHessian u y)) = fun _ ↦ 0 :=
              funext fun y ↦ elemSymmMatrix_of_gt (Nat.lt_of_not_ge hrN) _
            rw [heq]; exact differentiableAt_const 0
        have hfun : (fun y ↦ newtonTensor (r + 1) (euclidHessian u y) a b) =
            fun y ↦
              elemSymmMatrix (r + 1) (euclidHessian u y) * (1 : Matrix (Fin N) (Fin N) ℝ) a b -
                ∑ c : Fin N, newtonTensor r (euclidHessian u y) a c * euclidHessian u y c b := by
          funext y; simp [newtonTensor_succ, Matrix.mul_apply]
        rw [hfun]
        exact (hS_diff.mul_const _).sub
          (DifferentiableAt.fun_sum fun c _ ↦ (ih a c).mul (hH_diff c b))
    have hpoly_zero : ∀ t : ℝ,
        ∑ r ∈ Finset.range N, t ^ (N - 1 - r) *
          (∑ i : Fin N, fderiv ℝ (fun y ↦ newtonTensor r (euclidHessian u y) j i) x
            (EuclideanSpace.single i 1)) = 0 := fun t ↦ by
      have hadj := Matrix.sum_fderiv_adjugate_eq_zero_of_comm
        (fun y ↦ t • (1 : Matrix (Fin N) (Fin N) ℝ) + euclidHessian u y)
        (fun i ↦ EuclideanSpace.single i (1 : ℝ)) x
        (fun k l ↦ (differentiableAt_const _).add (hH_diff k l))
        (fun a b c ↦ by
          have heq : ∀ r : Fin N,
              (fun y ↦ (t • (1 : Matrix (Fin N) (Fin N) ℝ) + euclidHessian u y) r c) =
                fun y ↦ (t • (1 : Matrix (Fin N) (Fin N) ℝ)) r c + euclidHessian u y r c :=
            fun _ ↦ rfl
          rw [heq b, heq a, fderiv_const_add, fderiv_const_add]
          exact h3_comm a b c)
        j
      have hrewrite : ∀ i : Fin N,
          fderiv ℝ
              (fun y ↦ (t • (1 : Matrix (Fin N) (Fin N) ℝ) + euclidHessian u y).adjugate j i) x
              (EuclideanSpace.single i 1) =
          ∑ r ∈ Finset.range N, t ^ (N - 1 - r) *
            fderiv ℝ (fun y ↦ newtonTensor r (euclidHessian u y) j i) x
              (EuclideanSpace.single i 1) := fun i ↦ by
        have hfun :
            (fun y ↦ (t • (1 : Matrix (Fin N) (Fin N) ℝ) + euclidHessian u y).adjugate j i) =
            fun y ↦ ∑ r ∈ Finset.range N,
              t ^ (N - 1 - r) * newtonTensor r (euclidHessian u y) j i := by
          funext y
          rw [adjugate_smul_one_add_eq_sum]
          simp [Matrix.sum_apply, smul_eq_mul]
        rw [hfun, fderiv_fun_sum fun r _ ↦ (hT_diff r j i).const_mul _, sum_apply]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [fderiv_const_mul (hT_diff r j i), smul_apply, smul_eq_mul]
      simp_rw [hrewrite] at hadj
      rw [Finset.sum_comm] at hadj
      simpa only [← Finset.mul_sum] using hadj
    have hP : (∑ r ∈ Finset.range N,
        C (∑ i : Fin N, fderiv ℝ (fun y ↦ newtonTensor r (euclidHessian u y) j i) x
          (EuclideanSpace.single i 1)) * X ^ (N - 1 - r)) = 0 := by
      apply Polynomial.funext
      intro t
      rw [eval_finset_sum_poly, Polynomial.eval_zero]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      simpa [mul_comm] using hpoly_zero t
    have hcoeff := congrArg (fun p : ℝ[X] ↦ p.coeff (N - 1 - m)) hP
    rw [coeff_finset_sum_poly, Polynomial.coeff_zero] at hcoeff
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hcoeff
    have hL : (∑ r ∈ Finset.range N,
        (∑ i : Fin N, fderiv ℝ (fun y ↦ newtonTensor r (euclidHessian u y) j i) x
          (EuclideanSpace.single i 1)) * if N - 1 - m = N - 1 - r then (1 : ℝ) else 0) =
        ∑ i : Fin N, fderiv ℝ (fun y ↦ newtonTensor m (euclidHessian u y) j i) x
          (EuclideanSpace.single i 1) := by
      rw [Finset.sum_eq_single m]
      · simp
      · intro r hr hne
        have hrN : r < N := Finset.mem_range.mp hr
        have hsub : N - 1 - m ≠ N - 1 - r := by omega
        simp [hsub]
      · intro h; exact absurd (Finset.mem_range.mpr hmN) h
    have hrow : ∑ i : Fin N, fderiv ℝ (fun y ↦ newtonTensor m (euclidHessian u y) j i) x
        (EuclideanSpace.single i 1) = 0 := by
      rw [← hL]; exact hcoeff
    have hswap : ∀ i : Fin N,
        (fun y ↦ newtonTensor m (euclidHessian u y) i j) =ᶠ[𝓝 x]
          fun y ↦ newtonTensor m (euclidHessian u y) j i := fun i ↦ by
      filter_upwards [hDo.mem_nhds hx] with y hy
      have hsym := isHermitian_iff_transpose_eq.mp (newtonTensor_isHermitian m
        (pv_hessian_isHerm hDo (hu.of_le (by norm_num)) hy))
      simpa [Matrix.transpose_apply] using congrFun (congrFun hsym j) i
    calc ∑ i : Fin N, fderiv ℝ (fun y ↦ newtonTensor m (euclidHessian u y) i j) x
            (EuclideanSpace.single i 1)
        = ∑ i : Fin N, fderiv ℝ (fun y ↦ newtonTensor m (euclidHessian u y) j i) x
            (EuclideanSpace.single i 1) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [(hswap i).fderiv_eq]
      _ = 0 := hrow
  · simp_rw [newtonTensor_of_ge (Nat.le_of_not_lt hmN)]
    simp

end NewtonTransformations

/-! ### 3. Open Gårding Cone and Gauss–Lucas Lemma -/

section GardingConeBase

variable {N : ℕ}

/-- Open Gårding $k$-admissibility cone $\Gamma_k$: symmetric matrices $A$ with
$S_j(A) > 0$ for all $1 \le j \le k$. -/
@[expose] def IsStrictKAdmPV (k : ℕ) (A : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  A.IsHermitian ∧ ∀ j : ℕ, 1 ≤ j → j ≤ k → 0 < elemSymmMatrix j A

theorem pv_isStrictKAdm_iff (k : ℕ) (A : Matrix (Fin N) (Fin N) ℝ) :
    IsStrictKAdmPV k A ↔
      A.IsHermitian ∧ ∀ j : ℕ, 1 ≤ j → j ≤ k → 0 < elemSymmMatrix j A := Iff.rfl

theorem IsStrictKAdmPV.isKAdmissible {k : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (h : IsStrictKAdmPV k A) : IsKAdmissibleMatrix k A :=
  isKAdmissibleMatrix_iff _ _ |>.mpr ⟨h.1, fun j hj1 hjk ↦ (h.2 j hj1 hjk).le⟩

theorem pv_isStrictKAdm_one {k : ℕ} (hkN : k ≤ N) :
    IsStrictKAdmPV k (1 : Matrix (Fin N) (Fin N) ℝ) :=
  ⟨Matrix.isHermitian_one, fun j _ hjk ↦ by
    rw [elemSymmMatrix_one_matrix]
    exact Nat.cast_pos.mpr (Nat.choose_pos (hjk.trans hkN))⟩

theorem IsStrictKAdmPV.smul {k : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (h : IsStrictKAdmPV k A) {c : ℝ} (hc : 0 < c) :
    IsStrictKAdmPV k (c • A) :=
  ⟨isHermitian_iff_transpose_eq.mpr (by
      rw [Matrix.transpose_smul, isHermitian_iff_transpose_eq.mp h.1]),
    fun j hj1 hjk ↦ by
      rw [pvElemSymm_smul]
      exact mul_pos (pow_pos hc j) (h.2 j hj1 hjk)⟩

/-- **Gauss–Lucas theorem (lower half-plane form)**: if all complex roots of a nonconstant
polynomial $p \in \mathbb{C}[X]$ lie in $\{z : \mathrm{Im}(z) < 0\}$, then all complex roots
of $p'$ also lie in $\{z : \mathrm{Im}(z) < 0\}$. -/
theorem gaussLucas_im_neg {p : ℂ[X]} (hdeg : 1 ≤ p.natDegree)
    (hroots : ∀ z : ℂ, p.eval z = 0 → z.im < 0) :
    ∀ w : ℂ, p.derivative.eval w = 0 → w.im < 0 := by
  have hp : p ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hdeg; omega
  intro w hw
  by_contra hge
  push Not at hge
  have hpw : p.eval w ≠ 0 := fun h0 ↦ not_lt.mpr hge (hroots w h0)
  have hsplit : p = C p.leadingCoeff * (p.roots.map fun r ↦ X - C r).prod :=
    (IsAlgClosed.splits p).eq_prod_roots
  have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  have hlog : p.derivative.eval w / p.eval w = (p.roots.map fun r ↦ (w - r)⁻¹).sum := by
    have hderiv_prod : ∀ s : Multiset ℂ, (∀ r ∈ s, w - r ≠ 0) →
        ((s.map fun r ↦ X - C r).prod.derivative.eval w) /
          ((s.map fun r ↦ X - C r).prod.eval w) = (s.map fun r ↦ (w - r)⁻¹).sum := by
      intro s
      induction s using Multiset.induction_on with
      | empty => intro _; simp
      | cons a s ih =>
        intro hne
        have ha : w - a ≠ 0 := hne a (Multiset.mem_cons_self a s)
        have hs : ∀ r ∈ s, w - r ≠ 0 := fun r hr ↦ hne r (Multiset.mem_cons_of_mem hr)
        have hPne : (s.map fun r ↦ X - C r).prod.eval w ≠ 0 := by
          rw [Polynomial.eval_multiset_prod]
          refine Multiset.prod_ne_zero fun h0 ↦ ?_
          rcases Multiset.mem_map.mp h0 with ⟨q, hq, hq0⟩
          rcases Multiset.mem_map.mp hq with ⟨r, hr, rfl⟩
          exact hs r hr (by simpa using hq0)
        simp only [Multiset.map_cons, Multiset.prod_cons, Polynomial.derivative_mul,
          Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero,
          one_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C, Multiset.sum_cons]
        rw [← ih hs]
        field_simp
    have hne : ∀ r ∈ p.roots, w - r ≠ 0 := fun r hr h0 ↦ by
      have hwr : w = r := sub_eq_zero.mp h0
      rw [hwr] at hpw
      exact hpw ((Polynomial.mem_roots hp).mp hr)
    conv_lhs => rw [hsplit]
    simp only [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      Polynomial.eval_mul, Polynomial.eval_C]
    rw [mul_div_mul_left _ _ hlc]
    exact hderiv_prod p.roots hne
  rw [hw, zero_div] at hlog
  have him : ((p.roots.map fun r ↦ (w - r)⁻¹).sum).im = 0 := by rw [← hlog]; simp
  have him_sum : ((p.roots.map fun r ↦ (w - r)⁻¹).sum).im =
      (p.roots.map fun r ↦ ((w - r)⁻¹).im).sum := by
    induction p.roots using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp [ih]
  rw [him_sum] at him
  have hpos : ∀ r ∈ p.roots, ((w - r)⁻¹).im < 0 := fun r hr ↦ by
    have hrim : r.im < 0 := hroots r ((Polynomial.mem_roots hp).mp hr)
    have hwr_im : 0 < (w - r).im := by simp; linarith
    have hne : w - r ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_im] at hwr_im; exact lt_irrefl 0 hwr_im
    rw [Complex.inv_im]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hwr_im) (Complex.normSq_pos.mpr hne)
  have hcard : p.roots.card = p.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hempty : p.roots ≠ 0 := fun h0 ↦ by
    rw [h0, Multiset.card_zero] at hcard; omega
  obtain ⟨r₀, hr₀⟩ := Multiset.exists_mem_of_ne_zero hempty
  have hlt : (p.roots.map fun r ↦ ((w - r)⁻¹).im).sum < 0 := by
    have hcons := Multiset.cons_erase hr₀
    rw [← hcons, Multiset.map_cons, Multiset.sum_cons]
    have h1 : ((w - r₀)⁻¹).im < 0 := hpos r₀ hr₀
    have hsum_nonpos : ∀ t : Multiset ℝ, (∀ y ∈ t, y ≤ 0) → t.sum ≤ 0 := by
      intro t
      induction t using Multiset.induction_on with
      | empty => intro _; simp
      | cons b t iht =>
        intro hb
        rw [Multiset.sum_cons]
        linarith [hb b (Multiset.mem_cons_self b t),
          iht fun y hy ↦ hb y (Multiset.mem_cons_of_mem hy)]
    have h2 : ((p.roots.erase r₀).map fun r ↦ ((w - r)⁻¹).im).sum ≤ 0 :=
      hsum_nonpos _ fun x hx ↦ by
        rcases Multiset.mem_map.mp hx with ⟨r, hr, rfl⟩
        exact (hpos r (Multiset.mem_of_mem_erase hr)).le
    linarith
  linarith

end GardingConeBase

end TauCeti.PDE
