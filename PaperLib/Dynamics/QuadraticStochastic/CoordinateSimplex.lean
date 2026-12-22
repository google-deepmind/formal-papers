module

public import PaperLib.Dynamics.QuadraticStochastic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Coordinate Probability Simplices and Quadratic Stochastic Operators on `ι → ℝ`

This module develops the coordinate-space theory of finite-dimensional standard probability
simplices in `ι → ℝ` and quadratic stochastic operators (QSOs) acting as self-maps of `ι → ℝ`,
bridging directly to `PaperLib.Dynamics.QuadraticStochastic.Basic`:

1. **Coordinate standard probability simplex**: `Dynamics.simplex ι` as the set of nonnegative
   vectors in `ι → ℝ` summing to `1`, coordinate bounds in `[0, 1]`, identification with the
   weight-function image of `Convexity.StdSimplex ℝ ι`
   (`Dynamics.simplex_eq_range_stdSimplex_weights`), standard basis vertices and edge midpoints,
   convexity, closedness, and compactness.
2. **Symmetric quadratic stochastic operators on `ι → ℝ`**:
   `Dynamics.QuadraticStochasticOperator ι` parameterized by a symmetric cubic stochastic tensor
   `coeff : ι → ι → ι → ℝ` (`Dynamics.IsCubicStochastic`, `Dynamics.IsSymmetricCubic`), equipped
   with function coercion `(V x) k = Dynamics.quadraticMap V.coeff x k`, bridge to the induced
   map `Dynamics.IsCubicStochastic.quadraticSimplexOp` on `Convexity.StdSimplex ℝ ι`, quadratic
   mass-squaring $\sum_k (Vx)_k = (\sum_i x_i)^2$, forward invariance of `Dynamics.simplex ι`
   under evaluation and iteration, continuity, and the explicit Fréchet derivative formula
   $DV(x) = \bigl(2 \sum_i P_{il, k} x_i\bigr)_{k, l}$.
3. **Simplex-level QSOs and symmetric quadratic uniqueness**:
   `Dynamics.IsQuadraticStochasticOnSimplex`, uniqueness of symmetric homogeneous quadratic forms
   determined by their restriction to `Dynamics.simplex ι`
   (`Dynamics.eq_of_symm_quad_eqOn_simplex`), and the exact characterization
   `Dynamics.isQuadraticStochasticOnSimplex_iff_nonneg` showing that a homogeneous quadratic map
   with symmetric unit-sum tensor is a QSO on the simplex if and only if all symmetric tensor
   entries are nonnegative.
4. **Domain-authentic witnesses**: the constant simplex QSO `Dynamics.constSimplexQSO` and the
   two-state copositive quadratic map `Dynamics.copositiveNonQSO` mapping `simplex (Fin 2)` into
   itself while failing `Dynamics.IsQuadraticStochasticOnSimplex` due to a negative off-diagonal
   symmetric tensor entry.

## Main declarations

- `Dynamics.simplex`, `Dynamics.simplex_eq_range_stdSimplex_weights`, `Dynamics.convex_simplex`,
  `Dynamics.isClosed_simplex`, `Dynamics.isCompact_simplex`
- `Dynamics.QuadraticStochasticOperator`,
  `Dynamics.QuadraticStochasticOperator.isCubicStochastic`,
  `Dynamics.QuadraticStochasticOperator.isSymmetricCubic`,
  `Dynamics.QuadraticStochasticOperator.coe_eq_quadraticMap`,
  `Dynamics.QuadraticStochasticOperator.toStdSimplexOp`,
  `Dynamics.QuadraticStochasticOperator.isQuadraticStochasticOp_toStdSimplexOp`,
  `Dynamics.QuadraticStochasticOperator.sum_apply`,
  `Dynamics.QuadraticStochasticOperator.mapsTo_simplex`,
  `Dynamics.QuadraticStochasticOperator.iterate_mem_simplex`,
  `Dynamics.QuadraticStochasticOperator.continuous`,
  `Dynamics.QuadraticStochasticOperator.hasFDerivAt`
- `Dynamics.IsQuadraticStochasticOnSimplex`, `Dynamics.eq_of_symm_quad_eqOn_simplex`,
  `Dynamics.isQuadraticStochasticOnSimplex_iff_nonneg`
- `Dynamics.constSimplexQSO`, `Dynamics.copositiveNonQSO`,
  `Dynamics.mapsTo_copositiveNonQSO_simplex`,
  `Dynamics.not_isQuadraticStochasticOnSimplex_copositiveNonQSO`

## References

* S. K. Shoyimardonov, *A discrete-time epidemic SISI model*, arXiv:2111.13430 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace Dynamics

/-! ### Standard Probability Simplex in `ι → ℝ` -/

section Simplex

/-- The standard probability simplex in `ι → ℝ`, consisting of all vectors with nonnegative
coordinates summing to `1`. -/
def simplex (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  { x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 }

/-- Definitional unfolding of `Dynamics.simplex`. -/
theorem simplex_def (ι : Type*) [Fintype ι] :
    simplex ι = { x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 } :=
  rfl

variable {ι : Type*} [Fintype ι]

/-- A vector `x : ι → ℝ` belongs to `simplex ι` if and only if all of its coordinates are
nonnegative and their sum equals `1`. -/
@[simp, grind =]
theorem mem_simplex_iff {x : ι → ℝ} :
    x ∈ simplex ι ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 :=
  Iff.rfl

/-- Every coordinate of a point in `simplex ι` is nonnegative. -/
theorem nonneg_of_mem_simplex {x : ι → ℝ} (hx : x ∈ simplex ι) (i : ι) : 0 ≤ x i :=
  hx.1 i

/-- The coordinates of any point in `simplex ι` sum to `1`. -/
theorem sum_eq_one_of_mem_simplex {x : ι → ℝ} (hx : x ∈ simplex ι) : ∑ i, x i = 1 :=
  hx.2

/-- Every coordinate of a point in `simplex ι` is bounded above by `1`. -/
theorem le_one_of_mem_simplex {x : ι → ℝ} (hx : x ∈ simplex ι) (i : ι) : x i ≤ 1 :=
  hx.2 ▸ Finset.single_le_sum (fun j _ ↦ hx.1 j) (Finset.mem_univ i)

/-- Every coordinate of a point in `simplex ι` lies in `[0, 1]`. -/
theorem mem_Icc_of_mem_simplex {x : ι → ℝ} (hx : x ∈ simplex ι) (i : ι) :
    x i ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨nonneg_of_mem_simplex hx i, le_one_of_mem_simplex hx i⟩

/-- On a finite index type `ι`, `Dynamics.simplex ι` coincides with the range of the weight
coercion `(t : Convexity.StdSimplex ℝ ι) ↦ (⇑t.weights : ι → ℝ)`. -/
theorem simplex_eq_range_stdSimplex_weights :
    simplex ι = Set.range (fun t : Convexity.StdSimplex ℝ ι ↦ (⇑t.weights : ι → ℝ)) := by
  rw [Convexity.StdSimplex.range_toFun_comp_weights]
  ext x
  simp [mem_simplex_iff]

/-- The standard probability simplex `simplex ι` is convex over `ℝ`. -/
theorem convex_simplex : Convex ℝ (simplex ι) := by
  rw [convex_iff_add_mem]
  intro x hx y hy a b ha hb hab
  rw [mem_simplex_iff] at hx hy ⊢
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
  simp_rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hx.2, hy.2, mul_one, hab]

variable [DecidableEq ι] in
/-- Each standard basis vector `Pi.single i 1` belongs to `simplex ι`. -/
theorem single_mem_simplex (i : ι) : Pi.single i (1 : ℝ) ∈ simplex ι := by
  rw [mem_simplex_iff]
  refine ⟨fun k ↦ ?_, by simp⟩
  rcases eq_or_ne k i with rfl | hki <;> simp [*]

variable [DecidableEq ι] in
/-- For any `i, j : ι`, the midpoint `(1 / 2) • e_i + (1 / 2) • e_j` of two standard basis vectors
belongs to `simplex ι`. -/
theorem ave_two_single_mem_simplex (i j : ι) :
    (1 / 2 : ℝ) • Pi.single i 1 + (1 / 2 : ℝ) • Pi.single j 1 ∈ simplex ι :=
  convex_simplex (single_mem_simplex i) (single_mem_simplex j)
    (by norm_num) (by norm_num) (by norm_num)

/-- The standard probability simplex `simplex ι` is closed in `ι → ℝ`. -/
theorem isClosed_simplex : IsClosed (simplex ι) := by
  have hset : simplex ι = (⋂ i : ι, { x : ι → ℝ | 0 ≤ x i }) ∩ { x : ι → ℝ | ∑ i, x i = 1 } := by
    ext x
    simp [mem_simplex_iff]
  rw [hset]
  exact (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_eq (by fun_prop : Continuous fun x : ι → ℝ ↦ ∑ i, x i) continuous_const)

/-- The standard probability simplex `simplex ι` is compact in `ι → ℝ`. -/
theorem isCompact_simplex : IsCompact (simplex ι) :=
  IsCompact.of_isClosed_subset (isCompact_Icc : IsCompact (Set.Icc (0 : ι → ℝ) 1)) isClosed_simplex
    fun _ hx ↦ ⟨nonneg_of_mem_simplex hx, le_one_of_mem_simplex hx⟩

end Simplex

/-! ### Symmetric Quadratic Stochastic Operators on `ι → ℝ` -/

/-- A *quadratic stochastic operator* (QSO) on a finite state type `ι`, specified by its symmetric
cubic transition tensor `coeff i j k = P_{ij, k}` with nonnegative entries summing to `1` over `k`
for every parent pair `(i, j)`. -/
@[ext]
structure QuadraticStochasticOperator (ι : Type*) [Fintype ι] where
  /-- The cubic transition tensor `P_{ij, k}` of the quadratic stochastic operator. -/
  coeff : ι → ι → ι → ℝ
  /-- Every transition entry `coeff i j k` is nonnegative. -/
  coeff_nonneg : ∀ i j k, 0 ≤ coeff i j k
  /-- Transition probabilities are symmetric in the two parent indices `i` and `j`. -/
  coeff_symm : ∀ i j k, coeff i j k = coeff j i k
  /-- For each pair `(i, j)`, the transition entries over `k` sum to `1`. -/
  sum_coeff : ∀ i j, ∑ k, coeff i j k = 1

namespace QuadraticStochasticOperator

variable {ι : Type*} [Fintype ι]

attribute [simp] coeff_nonneg sum_coeff

/-- The coefficient array of any `QuadraticStochasticOperator` is cubic stochastic. -/
theorem isCubicStochastic (V : QuadraticStochasticOperator ι) :
    IsCubicStochastic V.coeff :=
  ⟨V.coeff_nonneg, V.sum_coeff⟩

/-- The coefficient array of any `QuadraticStochasticOperator` is symmetric in parent indices. -/
theorem isSymmetricCubic (V : QuadraticStochasticOperator ι) :
    IsSymmetricCubic V.coeff :=
  V.coeff_symm

/-- Underlying homogeneous quadratic map of a `QuadraticStochasticOperator ι`, given by
`quadraticMap V.coeff`. -/
@[coe]
def toFun (V : QuadraticStochasticOperator ι) (x : ι → ℝ) (k : ι) : ℝ :=
  quadraticMap V.coeff x k

/-- Coercion of a `QuadraticStochasticOperator ι` to its homogeneous quadratic map on `ι → ℝ`,
given in coordinates by `(V x) k = ∑ i, ∑ j, V.coeff i j k * x i * x j`. -/
instance instCoeFun :
    CoeFun (QuadraticStochasticOperator ι) (fun _ ↦ (ι → ℝ) → (ι → ℝ)) where
  coe := toFun

/-- Function-level unfolding of the coercion of a `QuadraticStochasticOperator`. -/
theorem coe_def (V : QuadraticStochasticOperator ι) :
    (⇑V : (ι → ℝ) → (ι → ℝ)) = fun x k ↦ ∑ i, ∑ j, V.coeff i j k * x i * x j :=
  rfl

/-- Coercion of a `QuadraticStochasticOperator` equals `Dynamics.quadraticMap V.coeff`. -/
theorem coe_eq_quadraticMap (V : QuadraticStochasticOperator ι) :
    (⇑V : (ι → ℝ) → (ι → ℝ)) = quadraticMap V.coeff :=
  rfl

/-- Coordinatewise evaluation formula for a `QuadraticStochasticOperator`. -/
@[simp, grind =]
theorem apply_eq (V : QuadraticStochasticOperator ι) (x : ι → ℝ) (k : ι) :
    V x k = ∑ i, ∑ j, V.coeff i j k * x i * x j :=
  rfl

/-- The induced self-map on `Convexity.StdSimplex ℝ ι`. -/
noncomputable def toStdSimplexOp (V : QuadraticStochasticOperator ι) :
    Convexity.StdSimplex ℝ ι → Convexity.StdSimplex ℝ ι :=
  V.isCubicStochastic.quadraticSimplexOp

/-- The induced map `V.toStdSimplexOp` on `Convexity.StdSimplex ℝ ι` satisfies
`Dynamics.IsQuadraticStochasticOp`. -/
theorem isQuadraticStochasticOp_toStdSimplexOp (V : QuadraticStochasticOperator ι) :
    IsQuadraticStochasticOp V.toStdSimplexOp :=
  V.isCubicStochastic.isQuadraticStochasticOp

/-- A quadratic stochastic operator preserves coordinatewise nonnegativity on `ι → ℝ`. -/
theorem apply_nonneg (V : QuadraticStochasticOperator ι) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (k : ι) :
    0 ≤ V x k :=
  V.isCubicStochastic.quadraticMap_nonneg hx k

/-- For every `x : ι → ℝ`, the coordinates of `V x` sum to `(∑ i, x i) ^ 2`. -/
theorem sum_apply (V : QuadraticStochasticOperator ι) (x : ι → ℝ) :
    ∑ k, V x k = (∑ i, x i) ^ 2 := by
  rw [coe_eq_quadraticMap, V.isCubicStochastic.sum_quadraticMap, sq]

/-- On `simplex ι`, the coordinates of `V x` sum to `1`. -/
theorem sum_apply_of_mem_simplex (V : QuadraticStochasticOperator ι) {x : ι → ℝ}
    (hx : x ∈ simplex ι) : ∑ k, V x k = 1 := by
  rw [V.sum_apply, sum_eq_one_of_mem_simplex hx, one_pow]

/-- Every `QuadraticStochasticOperator` maps points of `simplex ι` into `simplex ι`. -/
theorem apply_mem_simplex (V : QuadraticStochasticOperator ι) {x : ι → ℝ}
    (hx : x ∈ simplex ι) : V x ∈ simplex ι :=
  ⟨V.apply_nonneg (nonneg_of_mem_simplex hx), V.sum_apply_of_mem_simplex hx⟩

/-- Every `QuadraticStochasticOperator` maps `simplex ι` into itself. -/
theorem mapsTo_simplex (V : QuadraticStochasticOperator ι) :
    Set.MapsTo V (simplex ι) (simplex ι) :=
  fun _ hx ↦ V.apply_mem_simplex hx

/-- Every iterate `V^[n]` of a `QuadraticStochasticOperator` preserves `simplex ι`. -/
theorem iterate_mem_simplex (V : QuadraticStochasticOperator ι) (n : ℕ) {x : ι → ℝ}
    (hx : x ∈ simplex ι) : V^[n] x ∈ simplex ι :=
  V.mapsTo_simplex.iterate n hx

/-- Every `QuadraticStochasticOperator` is continuous on `ι → ℝ`. -/
theorem continuous (V : QuadraticStochasticOperator ι) : Continuous V := by
  refine continuous_pi fun k ↦ ?_
  simp_rw [apply_eq]
  fun_prop

/-- Every `QuadraticStochasticOperator` is Fréchet differentiable at every `x : ι → ℝ`, with
Jacobian matrix `J_{k, l}(x) = 2 * ∑ i, V.coeff i l k * x i`. -/
theorem hasFDerivAt (V : QuadraticStochasticOperator ι) (x : ι → ℝ) :
    HasFDerivAt V
      (Matrix.mulVecLin (Matrix.of fun k l ↦ 2 * ∑ i, V.coeff i l k * x i)).toContinuousLinearMap
      x := by
  rw [hasFDerivAt_pi']
  intro k
  have hcoord :
      HasFDerivAt (fun y : ι → ℝ ↦ V y k)
        (∑ i : ι, ∑ j : ι,
          V.coeff i j k •
            (x i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j +
              x j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i))
        x := by
    simp_rw [apply_eq]
    have hterm : ∀ i j : ι,
        HasFDerivAt (fun y : ι → ℝ ↦ V.coeff i j k * y i * y j)
          (V.coeff i j k •
            (x i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j +
              x j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i))
          x := fun i j ↦ by
      simpa only [Pi.smul_def, smul_eq_mul, mul_assoc] using!
        ((hasFDerivAt_apply i x).fun_mul (hasFDerivAt_apply j x)).const_smul (V.coeff i j k)
    exact HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦ hterm i j
  refine hcoord.congr_fderiv ?_
  ext v
  simp only [_root_.sum_apply, smul_apply, add_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply,
    Matrix.mulVec, dotProduct, Matrix.of_apply, smul_eq_mul]
  simp_rw [mul_add, Finset.sum_add_distrib]
  have hswap :
      (∑ x_1 : ι, ∑ x_2 : ι, V.coeff x_1 x_2 k * (x x_2 * v x_1)) =
        ∑ i : ι, ∑ l : ι, V.coeff i l k * (x i * v l) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [V.coeff_symm l i k]
  rw [hswap, ← two_mul, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [mul_assoc, Finset.sum_mul]
  simp_rw [mul_assoc]

end QuadraticStochasticOperator

/-! ### Simplex-Level QSO Predicate and Symmetric Quadratic Uniqueness -/

section CubicTensorAndQSO

variable {ι : Type*} [Fintype ι]

/-- A map `F : (ι → ℝ) → (ι → ℝ)` is *quadratic stochastic on the simplex* if it agrees on
`simplex ι` with some bundled `QuadraticStochasticOperator ι`. -/
def IsQuadraticStochasticOnSimplex (F : (ι → ℝ) → (ι → ℝ)) : Prop :=
  ∃ V : QuadraticStochasticOperator ι, Set.EqOn F V (simplex ι)

/-- Definitional unfolding of `Dynamics.IsQuadraticStochasticOnSimplex`. -/
theorem isQuadraticStochasticOnSimplex_def (F : (ι → ℝ) → (ι → ℝ)) :
    IsQuadraticStochasticOnSimplex F =
      ∃ V : QuadraticStochasticOperator ι, Set.EqOn F V (simplex ι) :=
  rfl

/-- Characterization of `Dynamics.IsQuadraticStochasticOnSimplex`. -/
@[simp, grind =]
theorem isQuadraticStochasticOnSimplex_iff {F : (ι → ℝ) → (ι → ℝ)} :
    IsQuadraticStochasticOnSimplex F ↔
      ∃ V : QuadraticStochasticOperator ι, Set.EqOn F V (simplex ι) :=
  Iff.rfl

/-- Any map satisfying `IsQuadraticStochasticOnSimplex` maps `simplex ι` into itself. -/
theorem IsQuadraticStochasticOnSimplex.mapsTo_simplex {F : (ι → ℝ) → (ι → ℝ)}
    (hF : IsQuadraticStochasticOnSimplex F) : Set.MapsTo F (simplex ι) (simplex ι) := by
  obtain ⟨V, hFV⟩ := hF
  exact V.mapsTo_simplex.congr hFV.symm

/-- Any map satisfying `IsQuadraticStochasticOnSimplex` sends points of `simplex ι` into
`simplex ι`. -/
theorem IsQuadraticStochasticOnSimplex.apply_mem_simplex {F : (ι → ℝ) → (ι → ℝ)}
    (hF : IsQuadraticStochasticOnSimplex F) {x : ι → ℝ} (hx : x ∈ simplex ι) :
    F x ∈ simplex ι :=
  hF.mapsTo_simplex hx

/-- Every iterate `F^[n]` of a map satisfying `IsQuadraticStochasticOnSimplex` preserves
`simplex ι`. -/
theorem IsQuadraticStochasticOnSimplex.iterate_mem_simplex {F : (ι → ℝ) → (ι → ℝ)}
    (hF : IsQuadraticStochasticOnSimplex F) (n : ℕ) {x : ι → ℝ} (hx : x ∈ simplex ι) :
    F^[n] x ∈ simplex ι :=
  hF.mapsTo_simplex.iterate n hx

private lemma sum_quad_single [DecidableEq ι] (C : ι → ι → ℝ) (p q : ι) :
    (∑ a, ∑ b, C a b * (Pi.single p 1 : ι → ℝ) a * (Pi.single q 1 : ι → ℝ) b) = C p q := by
  rw [Finset.sum_eq_single p]
  · rw [Finset.sum_eq_single q]
    · simp
    · intro b _ hbq
      simp [Pi.single_eq_of_ne hbq]
    · intro hq
      exact absurd (Finset.mem_univ q) hq
  · intro a _ hap
    simp [Pi.single_eq_of_ne hap]
  · intro hp
    exact absurd (Finset.mem_univ p) hp

private lemma sum_quad_ave_two_single [DecidableEq ι] {C : ι → ι → ℝ}
    (hC : ∀ i j, C i j = C j i) (i j : ι) :
    (∑ a, ∑ b,
        C a b * (((1 / 2 : ℝ) • Pi.single i 1 + (1 / 2 : ℝ) • Pi.single j 1 : ι → ℝ) a) *
          (((1 / 2 : ℝ) • Pi.single i 1 + (1 / 2 : ℝ) • Pi.single j 1 : ι → ℝ) b)) =
      (1 / 4 : ℝ) * (C i i + 2 * C i j + C j j) := by
  have hexp : ∀ a b : ι,
      C a b * (((1 / 2 : ℝ) • Pi.single i 1 + (1 / 2 : ℝ) • Pi.single j 1 : ι → ℝ) a) *
          (((1 / 2 : ℝ) • Pi.single i 1 + (1 / 2 : ℝ) • Pi.single j 1 : ι → ℝ) b) =
        (1 / 4 : ℝ) *
          (C a b * (Pi.single i 1 : ι → ℝ) a * (Pi.single i 1 : ι → ℝ) b +
            C a b * (Pi.single i 1 : ι → ℝ) a * (Pi.single j 1 : ι → ℝ) b +
            C a b * (Pi.single j 1 : ι → ℝ) a * (Pi.single i 1 : ι → ℝ) b +
            C a b * (Pi.single j 1 : ι → ℝ) a * (Pi.single j 1 : ι → ℝ) b) := fun a b ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  simp_rw [hexp, ← Finset.mul_sum, Finset.sum_add_distrib, sum_quad_single, hC j i]
  ring

/-- Two symmetric matrices `A, B : ι → ι → ℝ` whose homogeneous quadratic forms agree on every
point of `simplex ι` are equal everywhere. -/
theorem eq_of_symm_quad_eqOn_simplex {A B : ι → ι → ℝ}
    (hA : ∀ i j, A i j = A j i) (hB : ∀ i j, B i j = B j i)
    (heq : ∀ x ∈ simplex ι, (∑ i, ∑ j, A i j * x i * x j) = ∑ i, ∑ j, B i j * x i * x j) :
    A = B := by
  classical
  have hdiag : ∀ i, A i i = B i i := fun i ↦ by
    have hi := heq (Pi.single i 1) (single_mem_simplex i)
    rwa [sum_quad_single, sum_quad_single] at hi
  ext i j
  have hij := heq ((1 / 2 : ℝ) • Pi.single i 1 + (1 / 2 : ℝ) • Pi.single j 1)
    (ave_two_single_mem_simplex i j)
  rw [sum_quad_ave_two_single hA, sum_quad_ave_two_single hB, hdiag i, hdiag j] at hij
  linarith

/-- If `F` is represented on `simplex ι` by a symmetric cubic tensor `P` satisfying
`∑ k, P i j k = 1`, then `F` is a quadratic stochastic operator on `simplex ι` if and only if
every tensor entry `P i j k` is nonnegative. -/
theorem isQuadraticStochasticOnSimplex_iff_nonneg {F : (ι → ℝ) → (ι → ℝ)}
    {P : ι → ι → ι → ℝ} (hsym : IsSymmetricCubic P)
    (hsum : ∀ i j, ∑ k, P i j k = 1)
    (hF : ∀ x ∈ simplex ι, ∀ k, F x k = ∑ i, ∑ j, P i j k * x i * x j) :
    IsQuadraticStochasticOnSimplex F ↔ ∀ i j k, 0 ≤ P i j k := by
  refine ⟨fun ⟨V, hFV⟩ i j k ↦ ?_, fun hnonneg ↦ ?_⟩
  · have hPk : (fun a b ↦ P a b k) = fun a b ↦ V.coeff a b k :=
      eq_of_symm_quad_eqOn_simplex (fun a b ↦ hsym a b k) (fun a b ↦ V.coeff_symm a b k)
        fun x hx ↦ by
          rw [← hF x hx k, hFV hx, V.apply_eq]
    have hval : P i j k = V.coeff i j k := congr_fun₂ hPk i j
    exact hval ▸ V.coeff_nonneg i j k
  · refine ⟨⟨P, hnonneg, hsym, hsum⟩, fun x hx ↦ ?_⟩
    ext k
    exact hF x hx k

/-! ### Concrete Positive and Negative Witnesses -/

/-- The constant quadratic stochastic operator associated to a probability vector `w ∈ simplex ι`,
sending every point of `simplex ι` to `w`. -/
def constSimplexQSO {w : ι → ℝ} (hw : w ∈ simplex ι) : QuadraticStochasticOperator ι where
  coeff _ _ k := w k
  coeff_nonneg _ _ k := nonneg_of_mem_simplex hw k
  coeff_symm _ _ _ := rfl
  sum_coeff _ _ := sum_eq_one_of_mem_simplex hw

/-- Coefficient evaluation for `Dynamics.constSimplexQSO`. -/
@[simp, grind =]
theorem coeff_constSimplexQSO {w : ι → ℝ} (hw : w ∈ simplex ι) (i j k : ι) :
    (constSimplexQSO hw).coeff i j k = w k :=
  rfl

/-- Evaluation of `Dynamics.constSimplexQSO` at an arbitrary vector `x : ι → ℝ`. -/
theorem constSimplexQSO_apply {w : ι → ℝ} (hw : w ∈ simplex ι) (x : ι → ℝ) (k : ι) :
    constSimplexQSO hw x k = w k * (∑ i, x i) ^ 2 := by
  simp_rw [QuadraticStochasticOperator.apply_eq, coeff_constSimplexQSO, mul_assoc,
    ← Finset.mul_sum, ← Finset.sum_mul, ← sq]

/-- On `simplex ι`, `Dynamics.constSimplexQSO hw` evaluates identically to `w`. -/
theorem constSimplexQSO_apply_of_mem_simplex {w : ι → ℝ} (hw : w ∈ simplex ι) {x : ι → ℝ}
    (hx : x ∈ simplex ι) : constSimplexQSO hw x = w := by
  ext k
  rw [constSimplexQSO_apply, sum_eq_one_of_mem_simplex hx, one_pow, mul_one]

end CubicTensorAndQSO

section CopositiveWitness

/-- A homogeneous quadratic map on `Fin 2 → ℝ` whose symmetric cubic tensor has unit sums and
maps `simplex (Fin 2)` into itself via copositivity, yet fails to be a quadratic stochastic
operator on `simplex (Fin 2)` because its `(0, 1, 0)` symmetric coefficient equals `-1 / 4 < 0`. -/
noncomputable def copositiveNonQSO (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![x 0 ^ 2 - (1 / 2) * x 0 * x 1 + (1 / 2) * x 1 ^ 2,
    (5 / 2) * x 0 * x 1 + (1 / 2) * x 1 ^ 2]

/-- Definitional unfolding of `Dynamics.copositiveNonQSO`. -/
theorem copositiveNonQSO_def (x : Fin 2 → ℝ) :
    copositiveNonQSO x =
      ![x 0 ^ 2 - (1 / 2) * x 0 * x 1 + (1 / 2) * x 1 ^ 2,
        (5 / 2) * x 0 * x 1 + (1 / 2) * x 1 ^ 2] :=
  rfl

/-- Zeroth coordinate of `Dynamics.copositiveNonQSO`. -/
@[simp, grind =]
theorem copositiveNonQSO_zero (x : Fin 2 → ℝ) :
    copositiveNonQSO x 0 = x 0 ^ 2 - (1 / 2) * x 0 * x 1 + (1 / 2) * x 1 ^ 2 :=
  rfl

/-- First coordinate of `Dynamics.copositiveNonQSO`. -/
@[simp, grind =]
theorem copositiveNonQSO_one (x : Fin 2 → ℝ) :
    copositiveNonQSO x 1 = (5 / 2) * x 0 * x 1 + (1 / 2) * x 1 ^ 2 :=
  rfl

/-- Despite having a negative symmetric off-diagonal tensor entry, `Dynamics.copositiveNonQSO`
maps `simplex (Fin 2)` into `simplex (Fin 2)`. -/
theorem mapsTo_copositiveNonQSO_simplex :
    Set.MapsTo copositiveNonQSO (simplex (Fin 2)) (simplex (Fin 2)) := by
  intro x hx
  rw [mem_simplex_iff] at hx ⊢
  obtain ⟨hx_nonneg, hx_sum⟩ := hx
  rw [Fin.sum_univ_two] at hx_sum ⊢
  have hx0 : 0 ≤ x 0 := hx_nonneg 0
  have hx1 : 0 ≤ x 1 := hx_nonneg 1
  refine ⟨fun k ↦ ?_, ?_⟩
  · fin_cases k
    · simp only [Fin.zero_eta, copositiveNonQSO_zero]
      nlinarith [sq_nonneg (x 0 - (1 / 4) * x 1), sq_nonneg (x 1)]
    · simp only [Fin.mk_one, copositiveNonQSO_one]
      nlinarith [mul_nonneg hx0 hx1, sq_nonneg (x 1)]
  · simp only [copositiveNonQSO_zero, copositiveNonQSO_one]
    nlinarith [hx_sum]

private noncomputable def copositiveNonQSOTensor : Fin 2 → Fin 2 → Fin 2 → ℝ
  | 0, 0, 0 => 1
  | 0, 0, 1 => 0
  | 0, 1, 0 => -1 / 4
  | 0, 1, 1 => 5 / 4
  | 1, 0, 0 => -1 / 4
  | 1, 0, 1 => 5 / 4
  | 1, 1, 0 => 1 / 2
  | 1, 1, 1 => 1 / 2

/-- `Dynamics.copositiveNonQSO` is not a quadratic stochastic operator on `simplex (Fin 2)`,
showing that simplex invariance alone does not imply `IsQuadraticStochasticOnSimplex`. -/
theorem not_isQuadraticStochasticOnSimplex_copositiveNonQSO :
    ¬ IsQuadraticStochasticOnSimplex copositiveNonQSO := by
  have hsym : IsSymmetricCubic copositiveNonQSOTensor := by
    intro i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl
  have hsum : ∀ i j : Fin 2, ∑ k : Fin 2, copositiveNonQSOTensor i j k = 1 := by
    intro i j
    rw [Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> norm_num [copositiveNonQSOTensor]
  have hrep : ∀ x ∈ simplex (Fin 2), ∀ k : Fin 2,
      copositiveNonQSO x k =
        ∑ i : Fin 2, ∑ j : Fin 2, copositiveNonQSOTensor i j k * x i * x j := by
    intro x _ k
    simp_rw [Fin.sum_univ_two]
    fin_cases k <;>
      simp only [Fin.zero_eta, Fin.mk_one, copositiveNonQSO_zero, copositiveNonQSO_one,
        copositiveNonQSOTensor] <;>
      ring
  rw [isQuadraticStochasticOnSimplex_iff_nonneg hsym hsum hrep]
  intro hnonneg
  have hneg := hnonneg 0 1 0
  norm_num [copositiveNonQSOTensor] at hneg

end CopositiveWitness

end Dynamics
