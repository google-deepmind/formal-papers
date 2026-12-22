module

public import PaperLib.Analysis.Normed.NNormedSpace.Defs
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Misiak–Gunawan Gram `n`-Norms on Real Inner Product Spaces

This module constructs the canonical Misiak–Gunawan Gram `n`-norm (`2 ≤ n`) on an arbitrary real
inner product space `V` (without assuming finite-dimensionality or completeness of `V`), proves its
orthogonal-projection height factorization, Hadamard inequality and pairwise-orthogonal equality,
orthonormal-subtuple Bessel identity and norm bounds, and equivalence between the auxiliary `n`-norm
seminorm topology and the inner-product norm topology whenever `V` contains `n` linearly independent
vectors. Concrete `NNormedSpace` realizations are provided on `EuclideanSpace ℝ (Fin d)`
(`2 ≤ n ≤ d`) and on the infinite-dimensional sequence space `lp (fun _ : ℕ ↦ ℝ) 2` (`2 ≤ n`).

## Main definitions

- `PaperLib.Submodule.HasOrthogonalProjection.ofSpanRangeFinite`: scoped orthogonal projection
  instance on the finite real span `Submodule.span ℝ (Set.range μ)` without assuming completeness
  of `V`.
- `PaperLib.InnerProductSpace.gramLinearMap`, `PaperLib.InnerProductSpace.gramVol`,
  `PaperLib.InnerProductSpace.gramNNorm`: linear map, parallelotope volume
  `(gramLinearMap v).normDet = √(Matrix.gram ℝ v).det`, and bundled Misiak–Gunawan Gram `n`-norm
  on `V`.
- `PaperLib.InnerProductSpace.omitTuple`: `(n - 1)`-subtuple omitting a chosen coordinate.
- `PaperLib.NNormedSpace.ofInnerProductSpace`, `PaperLib.EuclideanSpace.nnormedSpace`,
  `PaperLib.EuclideanSpace.instNNormedSpace`, `PaperLib.lp.nnormedSpaceTwo`,
  `PaperLib.lp.instNNormedSpaceTwo`: canonical `NNormedSpace` constructors and instances on real
  inner product spaces, `EuclideanSpace ℝ (Fin d)`, and `ℓ²(ℕ, ℝ)`.

## Main results

- `PaperLib.InnerProductSpace.gramVol_sq_eq_det_gram`,
  `PaperLib.InnerProductSpace.det_gram_nonneg`,
  `PaperLib.InnerProductSpace.gramVol_eq_sqrt_det_gram`,
  `PaperLib.InnerProductSpace.gramVol_eq_zero_iff`,
  `PaperLib.InnerProductSpace.gramVol_comp_perm`,
  `PaperLib.InnerProductSpace.gramVol_update_smul`: Gram determinant identities and multilinear
  axioms.
- `PaperLib.InnerProductSpace.gramVol_nnormCons`,
  `PaperLib.InnerProductSpace.gramVol_nnormCons_add_le`: orthogonal-projection height factorization
  and resulting first-slot subadditivity.
- `PaperLib.InnerProductSpace.gramNNorm_apply`,
  `PaperLib.InnerProductSpace.gramNNorm_eq_sqrt_det_gram`,
  `PaperLib.InnerProductSpace.gramVol_le_prod_norm`,
  `PaperLib.InnerProductSpace.gramNNorm_le_prod_norm`,
  `PaperLib.InnerProductSpace.seminorm_gramNNorm_le`,
  `PaperLib.InnerProductSpace.gramVol_of_pairwise_orthogonal`,
  `PaperLib.InnerProductSpace.gramNNorm_of_pairwise_orthogonal`,
  `PaperLib.InnerProductSpace.gramVol_of_orthonormal`,
  `PaperLib.InnerProductSpace.gramNNorm_of_orthonormal`: Hadamard inequalities, equality on
  pairwise orthogonal tuples, and unit volume on orthonormal tuples.
- `PaperLib.InnerProductSpace.orthonormal_omitTuple`,
  `PaperLib.InnerProductSpace.gramVol_omitTuple`,
  `PaperLib.InnerProductSpace.seminorm_gramNNorm_omitTuple_sq`,
  `PaperLib.InnerProductSpace.sum_seminorm_gramNNorm_omitTuple_sq`,
  `PaperLib.InnerProductSpace.norm_sq_le_sum_seminorm_gramNNorm_omitTuple_sq`,
  `PaperLib.InnerProductSpace.sum_seminorm_gramNNorm_omitTuple_sq_le`,
  `PaperLib.InnerProductSpace.norm_le_sum_seminorm_gramNNorm_omitTuple`,
  `PaperLib.InnerProductSpace.withSeminorms_gramNNorm`: Bessel identity, norm lower and upper
  bounds, and norm-topology equivalence.
- `PaperLib.InnerProductSpace.gramNNorm_euclidean_two`,
  `PaperLib.InnerProductSpace.gramNNorm_nnormCons_euclidean_two`,
  `PaperLib.InnerProductSpace.gramNNorm_euclidean_eq_abs_det`,
  `PaperLib.InnerProductSpace.exists_linearIndependent_euclideanSpace`,
  `PaperLib.InnerProductSpace.exists_linearIndependent_lp_two`,
  `PaperLib.NNormedSpace.toNNorm_ofInnerProductSpace`,
  `PaperLib.EuclideanSpace.nnorm_eq_gramNNorm`,
  `PaperLib.lp.nnorm_two_eq_gramNNorm`: Euclidean determinant formulas and linear-independence
  witnesses.

## References

- A. Misiak, *$n$-Inner Product Spaces*, Math. Nachr. **140** (1989), 299–319.
- A. Misiak, *Orthogonality and Orthonormality in $n$-Inner Product Spaces*, Math. Nachr. **143**
  (1989), 249–261.
- A. Misiak and A. Ryż, *$n$-inner product spaces and projections*, Math. Bohem. **125** (2000),
  no. 1, 87–97.
- H. Gunawan and M. Mashadi, *On $n$-normed spaces*, Int. J. Math. Math. Sci. **27** (2001),
  no. 10, 631–639.
- F. Deutsch, *Best Approximation in Inner Product Spaces*, CMS Books in Mathematics, Springer,
  2001.
* Sibel Ersan, *A variation of continuity in $n$-normed spaces*, arXiv:2211.16026 (2022) (source
  licensed under CC BY 4.0).
-/

public section

namespace PaperLib

open scoped BigOperators Matrix RealInnerProductSpace Topology NNReal ENNReal

/-- The real span of the range of any finite family `μ : ι → V` in a real inner product space `V`
is finite-dimensional and complete over `ℝ`, hence admits an orthogonal projection without assuming
completeness of `V`. -/
theorem Submodule.HasOrthogonalProjection.ofSpanRangeFinite {V ι : Type*}
    [NormedAddCommGroup V] [_root_.InnerProductSpace ℝ V] [Finite ι] (μ : ι → V) :
    (_root_.Submodule.span ℝ (Set.range μ)).HasOrthogonalProjection :=
  have : FiniteDimensional ℝ (_root_.Submodule.span ℝ (Set.range μ)) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range μ)
  have : CompleteSpace (_root_.Submodule.span ℝ (Set.range μ)) :=
    FiniteDimensional.completeSpace ℝ _
  inferInstance

scoped[PaperLib] attribute [instance] Submodule.HasOrthogonalProjection.ofSpanRangeFinite

open scoped PaperLib

namespace InnerProductSpace

section GramVol

variable {V : Type*} [NormedAddCommGroup V] [_root_.InnerProductSpace ℝ V]

/-! ### Parallelotope volume `gramVol` via `LinearMap.normDet` -/

/-- Linear map `EuclideanSpace ℝ (Fin m) →ₗ[ℝ] V` sending the `i`-th standard orthonormal basis
vector of `EuclideanSpace ℝ (Fin m)` to `v i`. -/
@[expose]
noncomputable def gramLinearMap {m : ℕ} (v : Fin m → V) : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] V :=
  (EuclideanSpace.basisFun (Fin m) ℝ).toBasis.constr ℝ v

/-- Definitional unfolding of `gramLinearMap`. -/
theorem gramLinearMap_def {m : ℕ} (v : Fin m → V) :
    gramLinearMap v = (EuclideanSpace.basisFun (Fin m) ℝ).toBasis.constr ℝ v := rfl

/-- Evaluating `gramLinearMap v` at the `i`-th standard basis vector returns `v i`. -/
theorem gramLinearMap_basisFun {m : ℕ} (v : Fin m → V) (i : Fin m) :
    gramLinearMap v (EuclideanSpace.basisFun (Fin m) ℝ i) = v i := by
  simp [gramLinearMap]

@[simp, grind =]
theorem gramLinearMap_single {m : ℕ} (v : Fin m → V) (i : Fin m) :
    gramLinearMap v (EuclideanSpace.single i (1 : ℝ)) = v i := by
  rw [← EuclideanSpace.basisFun_apply]
  exact gramLinearMap_basisFun v i

/-- Parallelotope `m`-volume `(gramLinearMap v).normDet` of an `m`-tuple `v : Fin m → V` in a real
inner product space `V`. -/
@[expose]
noncomputable def gramVol {m : ℕ} (v : Fin m → V) : ℝ :=
  (gramLinearMap v).normDet

/-- Definitional unfolding of `gramVol`. -/
theorem gramVol_def {m : ℕ} (v : Fin m → V) : gramVol v = (gramLinearMap v).normDet := rfl

/-- Nonnegativity of the parallelotope volume `gramVol v`. -/
theorem gramVol_nonneg {m : ℕ} (v : Fin m → V) : 0 ≤ gramVol v :=
  (gramLinearMap v).normDet_nonneg

/-- The squared parallelotope volume `gramVol v ^ 2` equals the Gram determinant
`(Matrix.gram ℝ v).det`. -/
theorem gramVol_sq_eq_det_gram {m : ℕ} (v : Fin m → V) :
    gramVol v ^ 2 = (Matrix.gram ℝ v).det := by
  have h := (gramLinearMap v).normDet_sq_eq_det_gram (EuclideanSpace.basisFun (Fin m) ℝ)
  have hfun : (fun i ↦ gramLinearMap v (EuclideanSpace.basisFun (Fin m) ℝ i)) = v :=
    funext (gramLinearMap_basisFun v)
  rw [hfun] at h
  exact h

/-- Nonnegativity of the Gram determinant `(Matrix.gram ℝ v).det` of any finite tuple `v`. -/
theorem det_gram_nonneg {m : ℕ} (v : Fin m → V) : 0 ≤ (Matrix.gram ℝ v).det := by
  rw [← gramVol_sq_eq_det_gram]
  exact sq_nonneg (gramVol v)

/-- Expression of `gramVol v` as the principal square root `√(Matrix.gram ℝ v).det`. -/
theorem gramVol_eq_sqrt_det_gram {m : ℕ} (v : Fin m → V) :
    gramVol v = √(Matrix.gram ℝ v).det := by
  rw [← gramVol_sq_eq_det_gram, Real.sqrt_sq (gramVol_nonneg v)]

/-- `gramVol v` vanishes if and only if `v` is linearly dependent over `ℝ`. -/
theorem gramVol_eq_zero_iff {m : ℕ} (v : Fin m → V) :
    gramVol v = 0 ↔ ¬ LinearIndependent ℝ v := by
  rw [← sq_eq_zero_iff, gramVol_sq_eq_det_gram,
    ← not_ne_iff (a := (Matrix.gram ℝ v).det) (b := 0),
    Matrix.det_gram_ne_zero_iff_linearIndependent]

/-- Permutation invariance of `gramVol`. -/
theorem gramVol_comp_perm {m : ℕ} (v : Fin m → V) (σ : Equiv.Perm (Fin m)) :
    gramVol (v ∘ σ) = gramVol v := by
  rw [gramVol_eq_sqrt_det_gram, gramVol_eq_sqrt_det_gram]
  congr 1
  exact Matrix.det_submatrix_equiv_self σ (Matrix.gram ℝ v)

/-- Real-scalar homogeneity of `gramVol` in coordinate `i`. -/
theorem gramVol_update_smul {m : ℕ} (v : Fin m → V) (i : Fin m) (c : ℝ) :
    gramVol (Function.update v i (c • v i)) = |c| * gramVol v := by
  let d : Fin m → ℝ := Function.update (1 : Fin m → ℝ) i c
  let D : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal d
  have hgram : Matrix.gram ℝ (Function.update v i (c • v i)) = D * Matrix.gram ℝ v * D := by
    ext r s
    have hv : ∀ k : Fin m, Function.update v i (c • v i) k = d k • v k := fun k ↦ by
      by_cases hk : k = i
      · subst hk; simp [d]
      · simp [d, hk]
    simp only [Matrix.gram_apply, hv, real_inner_smul_left, real_inner_smul_right, D,
      Matrix.diagonal_mul, Matrix.mul_diagonal]
    ring
  have hdetD : D.det = c := by
    rw [Matrix.det_diagonal, Fintype.prod_eq_single i fun j hj ↦ by simp [d, hj]]
    simp [d]
  refine (sq_eq_sq₀ (gramVol_nonneg _) (mul_nonneg (abs_nonneg c) (gramVol_nonneg v))).mp ?_
  rw [gramVol_sq_eq_det_gram, hgram, Matrix.det_mul, Matrix.det_mul, hdetD, mul_pow, sq_abs,
    gramVol_sq_eq_det_gram]
  ring

/-! ### Orthogonal-projection factorization -/

private lemma norm_sub_starProjection_sq_add (W : _root_.Submodule ℝ V)
    [W.HasOrthogonalProjection] (z : V) :
    ‖z - W.starProjection z‖ ^ 2 + ‖W.starProjection z‖ ^ 2 = ‖z‖ ^ 2 := by
  have horth : ⟪z - W.starProjection z, W.starProjection z⟫ = 0 :=
    W.starProjection_inner_eq_zero z (W.starProjection z) (W.starProjection_apply_mem z)
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_real horth
  rw [sub_add_cancel] at hpyth
  nlinarith

private lemma norm_sub_starProjection_le (W : _root_.Submodule ℝ V)
    [W.HasOrthogonalProjection] (z : V) :
    ‖z - W.starProjection z‖ ≤ ‖z‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  linarith [norm_sub_starProjection_sq_add W z, sq_nonneg ‖W.starProjection z‖]

/-- Orthogonal-projection height factorization of `gramVol`: prepending `z` to an `(n - 1)`-tuple
`μ` multiplies `gramVol μ` by the distance `‖z - W.starProjection z‖` from `z` to
`W = Submodule.span ℝ (Set.range μ)`. -/
theorem gramVol_nnormCons {n : ℕ} (hn : 1 ≤ n) (z : V) (μ : Fin (n - 1) → V) :
    gramVol (nnormCons (n := n) z μ) =
      ‖z - (_root_.Submodule.span ℝ (Set.range μ)).starProjection z‖ * gramVol μ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  change Fin m → V at μ
  rw [nnormCons_succ]
  let W : _root_.Submodule ℝ V := _root_.Submodule.span ℝ (Set.range μ)
  let zp : V := z - W.starProjection z
  obtain ⟨c, hc⟩ :=
    _root_.Submodule.mem_span_range_iff_exists_fun ℝ |>.mp (W.starProjection_apply_mem z)
  let L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    Matrix.of <| Fin.cons (α := fun _ ↦ Fin (m + 1) → ℝ)
      (Fin.cons (α := fun _ ↦ ℝ) 1 (-c))
      (fun r ↦ Fin.cons (α := fun _ ↦ ℝ) 0 (Pi.single r 1))
  have hL_act : ∀ r : Fin (m + 1),
      ∑ k : Fin (m + 1), L r k • (Fin.cons (α := fun _ ↦ V) z μ k) =
        Fin.cons (α := fun _ ↦ V) zp μ r := by
    refine Fin.cases ?_ (fun r ↦ ?_)
    · rw [Fin.sum_univ_succ]
      simp only [L, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, one_smul, Pi.neg_apply,
        neg_smul, Finset.sum_neg_distrib, zp, ← hc, sub_eq_add_neg]
    · rw [Fin.sum_univ_succ]
      simp [L, Pi.single_apply, ite_smul]
  have hgram : Matrix.gram ℝ (Fin.cons (α := fun _ ↦ V) zp μ) =
      L * Matrix.gram ℝ (Fin.cons (α := fun _ ↦ V) z μ) * Lᵀ := by
    ext r s
    simp only [Matrix.gram_apply, ← hL_act r, ← hL_act s, sum_inner, inner_sum,
      real_inner_smul_left, real_inner_smul_right, Matrix.mul_apply, Matrix.transpose_apply,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  have htri : L.BlockTriangular id := by
    refine Fin.cases ?_ (fun r' s hrs ↦ ?_)
    · intro s hrs
      exact (Nat.not_lt_zero s.val hrs).elim
    · refine Fin.cases ?_ (fun s' hrs' ↦ ?_) s hrs
      · intro; simp [L]
      · have hne : s' ≠ r' := fun h ↦ by subst h; exact lt_irrefl _ hrs'
        simp [L, Pi.single_eq_of_ne hne]
  have hdetL : L.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular htri]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    refine Fin.cases ?_ (fun r ↦ ?_) i <;> simp [L]
  have hdet_perp : (Matrix.gram ℝ (Fin.cons (α := fun _ ↦ V) zp μ)).det =
      ‖zp‖ ^ 2 * (Matrix.gram ℝ μ).det := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    have hzero : ∑ j : Fin m, (-1 : ℝ) ^ (j.succ : ℕ) *
        (Matrix.gram ℝ (Fin.cons (α := fun _ ↦ V) zp μ)) 0 j.succ *
        ((Matrix.gram ℝ (Fin.cons (α := fun _ ↦ V) zp μ)).submatrix
          Fin.succ j.succ.succAbove).det = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have horth : ⟪zp, μ j⟫ = 0 :=
        W.starProjection_inner_eq_zero z (μ j) (_root_.Submodule.subset_span ⟨j, rfl⟩)
      simp [Matrix.gram_apply, horth]
    have hsub : (Matrix.gram ℝ (Fin.cons (α := fun _ ↦ V) zp μ)).submatrix Fin.succ Fin.succ =
        Matrix.gram ℝ μ := by
      ext i j
      simp [Matrix.gram_apply]
    rw [hzero, add_zero]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, hsub, Matrix.gram_apply,
      Fin.cons_zero, real_inner_self_eq_norm_sq]
  refine (sq_eq_sq₀ (gramVol_nonneg _) (mul_nonneg (norm_nonneg zp) (gramVol_nonneg μ))).mp ?_
  rw [gramVol_sq_eq_det_gram, mul_pow, gramVol_sq_eq_det_gram, ← hdet_perp, hgram,
    Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdetL]
  ring

/-- Subadditivity of `gramVol` in the primary coordinate of `nnormCons`. -/
theorem gramVol_nnormCons_add_le {n : ℕ} (hn : 1 ≤ n) (x y : V) (μ : Fin (n - 1) → V) :
    gramVol (nnormCons (n := n) (x + y) μ) ≤
      gramVol (nnormCons (n := n) x μ) + gramVol (nnormCons (n := n) y μ) := by
  let W : _root_.Submodule ℝ V := _root_.Submodule.span ℝ (Set.range μ)
  rw [gramVol_nnormCons hn (x + y) μ, gramVol_nnormCons hn x μ, gramVol_nnormCons hn y μ,
    ← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (gramVol_nonneg μ)
  have hlin : x + y - W.starProjection (x + y) =
      (x - W.starProjection x) + (y - W.starProjection y) := by
    rw [map_add]
    abel
  rw [hlin]
  exact norm_add_le _ _

end GramVol

/-! ### Bundled `gramNNorm`, Hadamard's inequality, and orthonormal evaluation -/

/-- The Misiak–Gunawan Gram `n`-norm (`2 ≤ n`) on a real inner product space `V`. -/
@[expose]
noncomputable def gramNNorm {n : ℕ} (hn : 2 ≤ n) (V : Type*) [NormedAddCommGroup V]
    [_root_.InnerProductSpace ℝ V] : NNorm n V :=
  NNorm.ofHeadLast hn gramVol gramVol_eq_zero_iff gramVol_comp_perm
    (fun v c ↦ gramVol_update_smul v ⟨n - 1, by omega⟩ c)
    (fun x y μ ↦ gramVol_nnormCons_add_le (by omega) x y μ)

section HadamardAndBessel

variable {V : Type*} [NormedAddCommGroup V] [_root_.InnerProductSpace ℝ V]

/-- Definitional unfolding of `gramNNorm`. -/
theorem gramNNorm_def {n : ℕ} (hn : 2 ≤ n) :
    gramNNorm hn V = NNorm.ofHeadLast hn gramVol gramVol_eq_zero_iff gramVol_comp_perm
      (fun v c ↦ gramVol_update_smul v ⟨n - 1, by omega⟩ c)
      (fun x y μ ↦ gramVol_nnormCons_add_le (by omega) x y μ) := rfl

@[simp, grind =]
theorem gramNNorm_apply {n : ℕ} (hn : 2 ≤ n) (v : Fin n → V) :
    gramNNorm hn V v = gramVol v := rfl

/-- Evaluates `gramNNorm hn V v` as `√(Matrix.gram ℝ v).det`. -/
theorem gramNNorm_eq_sqrt_det_gram {n : ℕ} (hn : 2 ≤ n) (v : Fin n → V) :
    gramNNorm hn V v = √(Matrix.gram ℝ v).det :=
  gramVol_eq_sqrt_det_gram v

/-- Hadamard's inequality for `gramVol`: the parallelotope volume of `v : Fin m → V` is at most
`∏ i, ‖v i‖`. -/
theorem gramVol_le_prod_norm {m : ℕ} (v : Fin m → V) :
    gramVol v ≤ ∏ i : Fin m, ‖v i‖ := by
  induction m with
  | zero => simp [gramVol_eq_sqrt_det_gram]
  | succ m ih =>
    have hv : v = nnormCons (n := m + 1) (v 0) (Fin.tail v) := by
      rw [nnormCons_succ, Fin.cons_self_tail]
    rw [hv, gramVol_nnormCons (Nat.succ_pos m) (v 0) (Fin.tail v), Fin.prod_univ_succ]
    exact mul_le_mul
      (norm_sub_starProjection_le (_root_.Submodule.span ℝ (Set.range (Fin.tail v))) (v 0))
      (ih (Fin.tail v)) (gramVol_nonneg _) (norm_nonneg _)

/-- Hadamard's inequality for the Gram `n`-norm: `gramNNorm hn V v ≤ ∏ i, ‖v i‖`. -/
theorem gramNNorm_le_prod_norm {n : ℕ} (hn : 2 ≤ n) (v : Fin n → V) :
    gramNNorm hn V v ≤ ∏ i : Fin n, ‖v i‖ :=
  gramVol_le_prod_norm v

/-- Upper bound `(gramNNorm hn V).seminorm μ z ≤ (∏ i, ‖μ i‖) * ‖z‖` on each auxiliary Gram
seminorm. -/
theorem seminorm_gramNNorm_le {n : ℕ} (hn : 2 ≤ n) (μ : Fin (n - 1) → V) (z : V) :
    (gramNNorm hn V).seminorm μ z ≤ (∏ i : Fin (n - 1), ‖μ i‖) * ‖z‖ := by
  rw [NNorm.seminorm_apply, gramNNorm_apply, gramVol_nnormCons (by omega) z μ, mul_comm]
  exact mul_le_mul (gramVol_le_prod_norm μ)
    (norm_sub_starProjection_le (_root_.Submodule.span ℝ (Set.range μ)) z)
    (norm_nonneg _) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)

/-- Every pairwise orthogonal `m`-tuple `v : Fin m → V` attains equality in Hadamard's
inequality: `gramVol v = ∏ i, ‖v i‖`. -/
theorem gramVol_of_pairwise_orthogonal {m : ℕ} {v : Fin m → V}
    (hv : Pairwise fun i j ↦ ⟪v i, v j⟫ = 0) :
    gramVol v = ∏ i : Fin m, ‖v i‖ := by
  have hgram : Matrix.gram ℝ v = Matrix.diagonal fun i ↦ ‖v i‖ ^ 2 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Matrix.gram_apply]
    · simp [Matrix.gram_apply, Matrix.diagonal_apply_ne _ hij, hv hij]
  rw [gramVol_eq_sqrt_det_gram, hgram, Matrix.det_diagonal, Finset.prod_pow,
    Real.sqrt_sq (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)]

/-- Every pairwise orthogonal `n`-tuple `v : Fin n → V` attains equality in Hadamard's
inequality: `gramNNorm hn V v = ∏ i, ‖v i‖`. -/
theorem gramNNorm_of_pairwise_orthogonal {n : ℕ} (hn : 2 ≤ n) {v : Fin n → V}
    (hv : Pairwise fun i j ↦ ⟪v i, v j⟫ = 0) :
    gramNNorm hn V v = ∏ i : Fin n, ‖v i‖ :=
  gramVol_of_pairwise_orthogonal hv

/-- Every orthonormal `m`-tuple `e : Fin m → V` has unit parallelotope volume `gramVol e = 1`. -/
theorem gramVol_of_orthonormal {m : ℕ} {e : Fin m → V} (he : Orthonormal ℝ e) :
    gramVol e = 1 := by
  rw [gramVol_of_pairwise_orthogonal (fun _ _ hij ↦ he.inner_eq_zero hij)]
  exact Finset.prod_eq_one fun i _ ↦ he.norm_eq_one i

/-- Every orthonormal `n`-tuple `e : Fin n → V` has unit Gram `n`-norm `gramNNorm hn V e = 1`. -/
theorem gramNNorm_of_orthonormal {n : ℕ} (hn : 2 ≤ n) {e : Fin n → V} (he : Orthonormal ℝ e) :
    gramNNorm hn V e = 1 :=
  gramVol_of_orthonormal he

end HadamardAndBessel

/-! ### Orthonormal `(n - 1)`-subtuples, Bessel identity, and norm equivalence -/

private def omitIndex {n : ℕ} (j : Fin n) (k : Fin (n - 1)) : Fin n :=
  if k.val < j.val then ⟨k.val, by omega⟩ else ⟨k.val + 1, by omega⟩

private lemma omitIndex_injective {n : ℕ} (j : Fin n) : Function.Injective (omitIndex j) := by
  intro k₁ k₂ h
  have hval := congrArg Fin.val h
  by_cases h1 : k₁.val < j.val <;> by_cases h2 : k₂.val < j.val <;>
    simp [omitIndex, h1, h2] at hval <;> ext <;> omega

private lemma omitIndex_ne {n : ℕ} (j : Fin n) (k : Fin (n - 1)) : omitIndex j k ≠ j := by
  intro h
  have hval := congrArg Fin.val h
  by_cases hk : k.val < j.val <;> simp [omitIndex, hk] at hval <;> omega

private lemma exists_omitIndex_eq {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    ∃ k : Fin (n - 1), omitIndex j k = i := by
  have hval : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
  by_cases hlt : i.val < j.val
  · refine ⟨⟨i.val, by omega⟩, ?_⟩
    ext; simp [omitIndex, hlt]
  · refine ⟨⟨i.val - 1, by omega⟩, ?_⟩
    have hnlt : ¬ (i.val - 1 < j.val) := by omega
    ext; simp [omitIndex, hnlt]; omega

/-- Forms the `(n - 1)`-subtuple of `e : Fin n → X` obtained by omitting coordinate `j`. -/
@[expose]
def omitTuple {n : ℕ} {X : Type*} (e : Fin n → X) (j : Fin n) (k : Fin (n - 1)) : X :=
  e (if k.val < j.val then ⟨k.val, by omega⟩ else ⟨k.val + 1, by omega⟩)

/-- Definitional unfolding of `omitTuple`. -/
theorem omitTuple_def {n : ℕ} {X : Type*} (e : Fin n → X) (j : Fin n) (k : Fin (n - 1)) :
    omitTuple e j k = e (if k.val < j.val then ⟨k.val, by omega⟩ else ⟨k.val + 1, by omega⟩) :=
  rfl

section OmitTupleCalculus

variable {V : Type*} [NormedAddCommGroup V] [_root_.InnerProductSpace ℝ V]

/-- Omitting any coordinate from an orthonormal `n`-tuple yields an orthonormal `(n - 1)`-tuple. -/
theorem orthonormal_omitTuple {n : ℕ} {e : Fin n → V} (he : Orthonormal ℝ e) (j : Fin n) :
    Orthonormal ℝ (omitTuple e j) :=
  he.comp (omitIndex j) (omitIndex_injective j)

/-- Every `(n - 1)`-subtuple `omitTuple e j` of an orthonormal `n`-tuple `e` satisfies
`gramVol (omitTuple e j) = 1`. -/
theorem gramVol_omitTuple {n : ℕ} {e : Fin n → V} (he : Orthonormal ℝ e) (j : Fin n) :
    gramVol (omitTuple e j) = 1 :=
  gramVol_of_orthonormal (orthonormal_omitTuple he j)

/-- Bessel–Pythagoras formula for the `j`-th omitted-coordinate Gram seminorm of an orthonormal
`n`-tuple `e`: `((gramNNorm hn V).seminorm (omitTuple e j) z) ^ 2` equals
`‖z‖ ^ 2 - ∑ i ∈ Finset.univ.erase j, ⟪z, e i⟫ ^ 2`. -/
theorem seminorm_gramNNorm_omitTuple_sq {n : ℕ} (hn : 2 ≤ n) {e : Fin n → V}
    (he : Orthonormal ℝ e) (j : Fin n) (z : V) :
    ((gramNNorm hn V).seminorm (omitTuple e j) z) ^ 2 =
      ‖z‖ ^ 2 - ∑ i ∈ Finset.univ.erase j, ⟪z, e i⟫ ^ 2 := by
  let W : _root_.Submodule ℝ V := _root_.Submodule.span ℝ (Set.range (omitTuple e j))
  let p : V := ∑ i ∈ Finset.univ.erase j, ⟪z, e i⟫ • e i
  have hrange : Set.range (omitTuple e j) = e '' {i : Fin n | i ≠ j} := by
    ext w
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨omitIndex j k, omitIndex_ne j k, rfl⟩
    · rintro ⟨i, hij, rfl⟩
      obtain ⟨k, rfl⟩ := exists_omitIndex_eq hij
      exact ⟨k, rfl⟩
  have hp_mem : p ∈ W := by
    refine _root_.Submodule.sum_mem W fun i hi ↦
      _root_.Submodule.smul_mem W _ (_root_.Submodule.subset_span ?_)
    rw [hrange]
    exact ⟨i, (Finset.mem_erase.mp hi).1, rfl⟩
  have hproj : W.starProjection z = p := by
    refine W.eq_starProjection_of_mem_of_inner_eq_zero hp_mem fun w hw ↦ ?_
    refine _root_.Submodule.span_induction ?_ (by simp)
      (fun u v _ _ hu hv ↦ by rw [inner_add_right, hu, hv, add_zero])
      (fun c u _ hu ↦ by rw [real_inner_smul_right, hu, mul_zero]) hw
    rw [hrange]
    rintro _ ⟨r, hr, rfl⟩
    have hrmem : r ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hr, Finset.mem_univ r⟩
    have hsum : ⟪p, e r⟫ = ⟪z, e r⟫ := by
      simpa [p] using he.inner_left_sum (fun i ↦ ⟪z, e i⟫) hrmem
    rw [inner_sub_left, hsum, sub_self]
  have hp_sq : ‖p‖ ^ 2 = ∑ i ∈ Finset.univ.erase j, ⟪z, e i⟫ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simpa [p, sq] using he.inner_sum (fun i ↦ ⟪z, e i⟫) (fun i ↦ ⟪z, e i⟫) (Finset.univ.erase j)
  have hpyth := norm_sub_starProjection_sq_add W z
  rw [NNorm.seminorm_apply, gramNNorm_apply, gramVol_nnormCons (by omega) z (omitTuple e j),
    gramVol_omitTuple he j, mul_one]
  change ‖z - W.starProjection z‖ ^ 2 = _
  rw [hproj] at hpyth ⊢
  linarith

/-- Exact Bessel sum identity over all `n` omitted-coordinate subtuples of an orthonormal `n`-tuple
`e : Fin n → V`. -/
theorem sum_seminorm_gramNNorm_omitTuple_sq {n : ℕ} (hn : 2 ≤ n) {e : Fin n → V}
    (he : Orthonormal ℝ e) (z : V) :
    ∑ j : Fin n, ((gramNNorm hn V).seminorm (omitTuple e j) z) ^ 2 =
      ‖z‖ ^ 2 + ((n : ℝ) - 1) * ‖z - ∑ i : Fin n, ⟪z, e i⟫ • e i‖ ^ 2 := by
  have hrem : ‖z - ∑ i : Fin n, ⟪z, e i⟫ • e i‖ ^ 2 = ‖z‖ ^ 2 - ∑ i : Fin n, ⟪z, e i⟫ ^ 2 := by
    rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq (∑ i : Fin n, ⟪z, e i⟫ • e i)]
    have hinner1 : ⟪z, ∑ i : Fin n, ⟪z, e i⟫ • e i⟫ = ∑ i : Fin n, ⟪z, e i⟫ ^ 2 := by
      simp [inner_sum, real_inner_smul_right, sq]
    have hinner2 : ⟪∑ i : Fin n, ⟪z, e i⟫ • e i, ∑ i : Fin n, ⟪z, e i⟫ • e i⟫ =
        ∑ i : Fin n, ⟪z, e i⟫ ^ 2 := by
      simpa [sq] using he.inner_sum (fun i ↦ ⟪z, e i⟫) (fun i ↦ ⟪z, e i⟫) Finset.univ
    rw [hinner1, hinner2]
    ring
  have hsum : ∑ j : Fin n, ((gramNNorm hn V).seminorm (omitTuple e j) z) ^ 2 =
      (n : ℝ) * ‖z‖ ^ 2 - ((n : ℝ) - 1) * ∑ i : Fin n, ⟪z, e i⟫ ^ 2 := by
    simp_rw [seminorm_gramNNorm_omitTuple_sq hn he _ z,
      Finset.sum_erase_eq_sub (f := fun i ↦ ⟪z, e i⟫ ^ 2) (Finset.mem_univ _), sub_sub_eq_add_sub,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hsum, hrem]
  ring

/-- Quadratic norm lower bound `‖z‖ ^ 2 ≤ ∑ j, ((gramNNorm hn V).seminorm (omitTuple e j) z) ^ 2`
for any orthonormal `n`-tuple `e` (`2 ≤ n`). -/
theorem norm_sq_le_sum_seminorm_gramNNorm_omitTuple_sq {n : ℕ} (hn : 2 ≤ n) {e : Fin n → V}
    (he : Orthonormal ℝ e) (z : V) :
    ‖z‖ ^ 2 ≤ ∑ j : Fin n, ((gramNNorm hn V).seminorm (omitTuple e j) z) ^ 2 := by
  rw [sum_seminorm_gramNNorm_omitTuple_sq hn he z]
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    linarith
  nlinarith [sq_nonneg ‖z - ∑ i : Fin n, ⟪z, e i⟫ • e i‖]

/-- Quadratic Bessel upper bound
`∑ j, ((gramNNorm hn V).seminorm (omitTuple e j) z) ^ 2 ≤ (n : ℝ) * ‖z‖ ^ 2` for any
orthonormal `n`-tuple `e` (`2 ≤ n`). -/
theorem sum_seminorm_gramNNorm_omitTuple_sq_le {n : ℕ} (hn : 2 ≤ n) {e : Fin n → V}
    (he : Orthonormal ℝ e) (z : V) :
    ∑ j : Fin n, ((gramNNorm hn V).seminorm (omitTuple e j) z) ^ 2 ≤ (n : ℝ) * ‖z‖ ^ 2 := by
  have hterm : ∀ j : Fin n,
      ((gramNNorm hn V).seminorm (omitTuple e j) z) ^ 2 ≤ ‖z‖ ^ 2 := by
    intro j
    have hle : (gramNNorm hn V).seminorm (omitTuple e j) z ≤ ‖z‖ := by
      have h1 := seminorm_gramNNorm_le hn (omitTuple e j) z
      have hprod : ∏ i : Fin (n - 1), ‖omitTuple e j i‖ = 1 :=
        Finset.prod_eq_one fun i _ ↦ (orthonormal_omitTuple he j).norm_eq_one i
      simpa [hprod] using h1
    exact pow_le_pow_left₀ (apply_nonneg _ z) hle 2
  calc ∑ j : Fin n, ((gramNNorm hn V).seminorm (omitTuple e j) z) ^ 2
    _ ≤ ∑ _j : Fin n, ‖z‖ ^ 2 := Finset.sum_le_sum fun j _ ↦ hterm j
    _ = (n : ℝ) * ‖z‖ ^ 2 := by simp

/-- Linear norm lower bound `‖z‖ ≤ ∑ j, (gramNNorm hn V).seminorm (omitTuple e j) z` for any
orthonormal `n`-tuple `e` (`2 ≤ n`). -/
theorem norm_le_sum_seminorm_gramNNorm_omitTuple {n : ℕ} (hn : 2 ≤ n) {e : Fin n → V}
    (he : Orthonormal ℝ e) (z : V) :
    ‖z‖ ≤ ∑ j : Fin n, (gramNNorm hn V).seminorm (omitTuple e j) z := by
  let q : Fin n → ℝ := fun j ↦ (gramNNorm hn V).seminorm (omitTuple e j) z
  have hq : ∀ j : Fin n, 0 ≤ q j := fun j ↦ apply_nonneg _ z
  have hsq_sum : ∑ j : Fin n, q j ^ 2 ≤ (∑ j : Fin n, q j) ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun k _ ↦ hq k) (Finset.mem_univ j))
      (hq j)
  refine (sq_le_sq₀ (norm_nonneg z) (Finset.sum_nonneg fun j _ ↦ hq j)).mp ?_
  exact (norm_sq_le_sum_seminorm_gramNNorm_omitTuple_sq hn he z).trans hsq_sum

/-- On any real inner product space `V` containing `n` linearly independent vectors (`2 ≤ n`), the
family of auxiliary Gram seminorms `(gramNNorm hn V).seminorm` induces the norm topology of `V`. -/
theorem withSeminorms_gramNNorm {n : ℕ} (hn : 2 ≤ n)
    (hli : ∃ v : Fin n → V, LinearIndependent ℝ v) :
    WithSeminorms (gramNNorm hn V).seminorm := by
  classical
  let p := (gramNNorm hn V).seminorm
  obtain ⟨v, hv⟩ := hli
  let S : _root_.Submodule ℝ V := _root_.Submodule.span ℝ (Set.range v)
  let bS : Module.Basis (Fin n) ℝ S := Module.Basis.span hv
  have : FiniteDimensional ℝ S := bS.finiteDimensional_of_finite
  have hrank : Module.finrank ℝ S = n := by simpa using Module.finrank_eq_card_basis bS
  let bO : OrthonormalBasis (Fin n) ℝ S := (stdOrthonormalBasis ℝ S).reindex (finCongr hrank)
  let e : Fin n → V := fun i ↦ (bO i : V)
  have he : Orthonormal ℝ e := bO.orthonormal.comp_linearIsometry S.subtypeₗᵢ
  refine p.withSeminorms_of_hasBasis ⟨fun U ↦ ?_⟩
  rw [Metric.mem_nhds_iff]
  constructor
  · rintro ⟨ε, hε, hball⟩
    let s : Finset (Fin (n - 1) → V) := Finset.univ.image (omitTuple e)
    have hn_pos : (0 : ℝ) < n := by positivity
    have hr : 0 < ε / n := div_pos hε hn_pos
    refine ⟨(s.sup p).ball 0 (ε / n), p.basisSets_mem s hr, fun z hz ↦ hball ?_⟩
    rw [id_eq, Seminorm.mem_ball_zero] at hz
    have hlt_each : ∀ j : Fin n, p (omitTuple e j) z < ε / n := fun j ↦
      (Seminorm.le_finset_sup_apply (Finset.mem_image_of_mem _ (Finset.mem_univ j))).trans_lt hz
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hsum_lt : ∑ j : Fin n, p (omitTuple e j) z < ∑ _j : Fin n, (ε / n) :=
      Finset.sum_lt_sum_of_nonempty hne fun j _ ↦ hlt_each j
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ hn_pos.ne'] at hsum_lt
    rw [Metric.mem_ball, dist_zero_right]
    exact (norm_le_sum_seminorm_gramNNorm_omitTuple hn he z).trans_lt hsum_lt
  · rintro ⟨B, hB, hBU⟩
    obtain ⟨s, r, hr, rfl⟩ := p.basisSets_iff.mp hB
    let f : (Fin (n - 1) → V) → ℝ := fun ν ↦ ∏ i : Fin (n - 1), ‖ν i‖
    let M : ℝ := 1 + ∑ μ ∈ s, f μ
    have hf_nonneg : ∀ ν, 0 ≤ f ν := fun _ ↦ Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
    have hM_ge : 1 ≤ M := le_add_of_nonneg_right (Finset.sum_nonneg fun μ _ ↦ hf_nonneg μ)
    have hM_pos : 0 < M := zero_lt_one.trans_le hM_ge
    refine ⟨r / M, div_pos hr hM_pos, fun z hz ↦ hBU ?_⟩
    rw [Metric.mem_ball, dist_zero_right] at hz
    rw [id_eq, Seminorm.mem_ball_zero]
    refine Seminorm.finset_sup_apply_lt hr fun μ hμ ↦ ?_
    have hμ_le : f μ ≤ M := by
      have hsub : f μ ≤ ∑ ν ∈ s, f ν := Finset.single_le_sum (fun ν _ ↦ hf_nonneg ν) hμ
      linarith
    calc p μ z
      _ ≤ f μ * ‖z‖ := seminorm_gramNNorm_le hn μ z
      _ ≤ M * ‖z‖ := mul_le_mul_of_nonneg_right hμ_le (norm_nonneg z)
      _ < M * (r / M) := mul_lt_mul_of_pos_left hz hM_pos
      _ = r := mul_div_cancel₀ r hM_pos.ne'

end OmitTupleCalculus

/-! ### Planar and Euclidean determinant formulas and linear-independence witnesses -/

/-- Planar Gram `2`-norm determinant formula on `EuclideanSpace ℝ (Fin 2)`:
`gramNNorm ![x, y] = |x 0 * y 1 - x 1 * y 0|`. -/
theorem gramNNorm_euclidean_two (x y : EuclideanSpace ℝ (Fin 2)) :
    gramNNorm (le_refl 2) (EuclideanSpace ℝ (Fin 2)) ![x, y] = |x 0 * y 1 - x 1 * y 0| := by
  rw [gramNNorm_eq_sqrt_det_gram, Matrix.det_fin_two]
  have hdet : (Matrix.gram ℝ ![x, y]) 0 0 * (Matrix.gram ℝ ![x, y]) 1 1 -
      (Matrix.gram ℝ ![x, y]) 0 1 * (Matrix.gram ℝ ![x, y]) 1 0 =
      (x 0 * y 1 - x 1 * y 0) ^ 2 := by
    simp only [Matrix.gram_apply, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.inner_apply,
      Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
    ring
  rw [hdet, Real.sqrt_sq_eq_abs]

/-- Planar `nnormCons` determinant formula on `EuclideanSpace ℝ (Fin 2)`. -/
theorem gramNNorm_nnormCons_euclidean_two (x : EuclideanSpace ℝ (Fin 2))
    (μ : Fin 1 → EuclideanSpace ℝ (Fin 2)) :
    gramNNorm (le_refl 2) (EuclideanSpace ℝ (Fin 2)) (nnormCons (n := 2) x μ) =
      |x 0 * μ 0 1 - x 1 * μ 0 0| := by
  have hcons : nnormCons (n := 2) x μ = ![x, μ 0] := by
    ext i j
    fin_cases i <;> rfl
  rw [hcons, gramNNorm_euclidean_two]

/-- On `EuclideanSpace ℝ (Fin n)` (`2 ≤ n`), the Gram `n`-norm of
`v : Fin n → EuclideanSpace ℝ (Fin n)` equals the absolute value of the determinant of the
coordinate matrix `fun i j ↦ v i j`. -/
theorem gramNNorm_euclidean_eq_abs_det {n : ℕ} (hn : 2 ≤ n)
    (v : Fin n → EuclideanSpace ℝ (Fin n)) :
    gramNNorm hn (EuclideanSpace ℝ (Fin n)) v = |(Matrix.of fun i j ↦ v i j).det| := by
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ v i j
  have hgram : Matrix.gram ℝ v = M * Mᵀ := by
    ext i j
    simp [Matrix.gram_apply, PiLp.inner_apply, M, Matrix.mul_apply, mul_comm]
  rw [gramNNorm_eq_sqrt_det_gram, hgram, Matrix.det_mul, Matrix.det_transpose, ← sq,
    Real.sqrt_sq_eq_abs]

/-- Existence of `n` linearly independent vectors in `EuclideanSpace ℝ (Fin d)` whenever `n ≤ d`. -/
theorem exists_linearIndependent_euclideanSpace {n d : ℕ} (hnd : n ≤ d) :
    ∃ v : Fin n → EuclideanSpace ℝ (Fin d), LinearIndependent ℝ v :=
  ⟨fun i ↦ EuclideanSpace.basisFun (Fin d) ℝ (Fin.castLE hnd i),
    ((EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.comp (Fin.castLE hnd)
      (Fin.castLE_injective hnd)).linearIndependent⟩

/-- Existence of `n` linearly independent vectors in the infinite-dimensional real Hilbert sequence
space `lp (fun _ : ℕ ↦ ℝ) 2` for every `n : ℕ`. -/
theorem exists_linearIndependent_lp_two (n : ℕ) :
    ∃ v : Fin n → lp (fun _ : ℕ ↦ ℝ) 2, LinearIndependent ℝ v := by
  let v : Fin n → lp (fun _ : ℕ ↦ ℝ) 2 := fun i ↦ lp.single 2 i.val (1 : ℝ)
  have horth : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [lp.inner_single_left]
    by_cases hij : i = j
    · subst hij
      simp [v]
    · have hval : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
      simp [v, hij, lp.single_apply, hval]
  exact ⟨v, horth.linearIndependent⟩

end InnerProductSpace

/-! ### `NNormedSpace` constructors and instances on inner product, Euclidean, and `ℓ²` spaces -/

/-- Equips any real inner product space `V` containing `n` linearly independent vectors (`2 ≤ n`)
with its canonical `NNormedSpace n V` structure induced by `InnerProductSpace.gramNNorm`. -/
@[expose, instance_reducible]
noncomputable def NNormedSpace.ofInnerProductSpace {n : ℕ} {V : Type*} [NormedAddCommGroup V]
    [_root_.InnerProductSpace ℝ V] (hn : 2 ≤ n) (hli : ∃ v : Fin n → V, LinearIndependent ℝ v) :
    NNormedSpace n V where
  toNNorm := InnerProductSpace.gramNNorm hn V
  exists_linearIndependent := hli
  withSeminorms := InnerProductSpace.withSeminorms_gramNNorm hn hli

@[simp, grind =]
theorem NNormedSpace.toNNorm_ofInnerProductSpace {n : ℕ} {V : Type*} [NormedAddCommGroup V]
    [_root_.InnerProductSpace ℝ V] (hn : 2 ≤ n) (hli : ∃ v : Fin n → V, LinearIndependent ℝ v) :
    (NNormedSpace.ofInnerProductSpace hn hli).toNNorm = InnerProductSpace.gramNNorm hn V := rfl

/-- Canonical `NNormedSpace n (EuclideanSpace ℝ (Fin d))` structure for `2 ≤ n` and `n ≤ d`. -/
@[expose, instance_reducible]
noncomputable def EuclideanSpace.nnormedSpace {n d : ℕ} (hn : 2 ≤ n) (hnd : n ≤ d) :
    NNormedSpace n (_root_.EuclideanSpace ℝ (Fin d)) :=
  NNormedSpace.ofInnerProductSpace hn
    (InnerProductSpace.exists_linearIndependent_euclideanSpace hnd)

/-- Typeclass instance equipping `EuclideanSpace ℝ (Fin d)` with its Gram `n`-norm whenever
`[Fact (2 ≤ n)]` and `[Fact (n ≤ d)]`. -/
noncomputable instance EuclideanSpace.instNNormedSpace {n d : ℕ} [Fact (2 ≤ n)] [Fact (n ≤ d)] :
    NNormedSpace n (_root_.EuclideanSpace ℝ (Fin d)) :=
  EuclideanSpace.nnormedSpace Fact.out Fact.out

@[simp, grind =]
theorem EuclideanSpace.nnorm_eq_gramNNorm {n d : ℕ} [Fact (2 ≤ n)] [Fact (n ≤ d)]
    (v : Fin n → _root_.EuclideanSpace ℝ (Fin d)) :
    nnorm v = InnerProductSpace.gramNNorm Fact.out (_root_.EuclideanSpace ℝ (Fin d)) v := rfl

/-- Canonical `NNormedSpace n (lp (fun _ : ℕ ↦ ℝ) 2)` structure on `ℓ²(ℕ, ℝ)` for `2 ≤ n`. -/
@[expose, instance_reducible]
noncomputable def lp.nnormedSpaceTwo {n : ℕ} (hn : 2 ≤ n) :
    NNormedSpace n (_root_.lp (fun _ : ℕ ↦ ℝ) 2) :=
  NNormedSpace.ofInnerProductSpace hn (InnerProductSpace.exists_linearIndependent_lp_two n)

/-- Typeclass instance equipping `lp (fun _ : ℕ ↦ ℝ) 2` with its Gram `n`-norm whenever
`[Fact (2 ≤ n)]`. -/
noncomputable instance lp.instNNormedSpaceTwo {n : ℕ} [Fact (2 ≤ n)] :
    NNormedSpace n (_root_.lp (fun _ : ℕ ↦ ℝ) 2) :=
  lp.nnormedSpaceTwo Fact.out

@[simp, grind =]
theorem lp.nnorm_two_eq_gramNNorm {n : ℕ} [Fact (2 ≤ n)]
    (v : Fin n → _root_.lp (fun _ : ℕ ↦ ℝ) 2) :
    nnorm v = InnerProductSpace.gramNNorm Fact.out (_root_.lp (fun _ : ℕ ↦ ℝ) 2) v := rfl

end PaperLib
