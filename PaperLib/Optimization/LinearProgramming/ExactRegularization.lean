module

public import PaperLib.Optimization.LinearProgramming.StrongDuality
public import PaperLib.Statistics.HighDimensional.SparseRegression

import PaperLib.Optimization.IntegerProgramming.Basic
import Mathlib.Analysis.Convex.Deriv

/-!
# Exact Convex and Quadratic Regularization of Polyhedral Programs and Basis Pursuit

Mangasarian–Meyer and Friedlander–Tseng exact convex and quadratic regularization for polyhedral
linear and conic programs, together with exact Tikhonov regularization of Basis Pursuit via
epigraph conic reduction:

1. **Polyhedral feasible sets, cones, and regularized optimality**:
   `LinearProgramming.polyhedronSet`, `LinearProgramming.polyhedralCone`,
   `LinearProgramming.polyhedronOptSet`, `LinearProgramming.IsRegPolyhedronMin`, convexity and
   closedness, and unconditional LP attainment
   `LinearProgramming.exists_mem_polyhedronOptSet_of_bddBelow` from strong duality.
2. **Exact convex regularization of polyhedral linear and conic programs**:
   - Subgradient form (`LinearProgramming.exists_exactRegularization_polyhedron`): given an LP
     solution `xStar` and a supporting subgradient `g` satisfying first-order optimality on
     `polyhedronOptSet`, affine Farkas duality produces a finite threshold `δBar > 0` below which
     `xStar` minimizes `c ⬝ᵥ x + (δ / 2) * φ x`, every regularized minimizer belongs to
     `polyhedronOptSet`, and for `0 < δ ≤ δBar` every regularized minimizer minimizes `φ` over
     `polyhedronOptSet`.
   - Differentiable convex and bounded-sublevel corollaries
     (`LinearProgramming.exists_exactRegularization_polyhedron_of_convexOn_hasFDerivAt`,
     `LinearProgramming.exists_exactRegularization_polyhedron_of_convexOn_differentiableAt`,
     `LinearProgramming.exists_exactRegularization_polyhedron_of_bdd_sublevel`).
   - Polyhedral conic specialization `LinearProgramming.exists_exactRegularization_polyhedralCone`
     (`d = 0`) and quadratic specialization
     `LinearProgramming.exists_exactRegularization_polyhedralCone_vecL2NormSq`.
3. **Exact Tikhonov regularization of Basis Pursuit**:
   - `LinearProgramming.IsBasisPursuitMin` and `LinearProgramming.IsRegBasisPursuitMin` (built on
     `Matrix.vecL1Norm` and `Matrix.vecL2NormSq`).
   - Epigraph inequality `LinearProgramming.vecL1Norm_add_vecL2NormSq_le_epigraph`, equality at
     `|x|`, epigraph conic program equivalence
     `LinearProgramming.isRegPolyhedronMin_epigraph_iff` (evaluating the conic regularizer
     `(1 / 4) * (‖x‖₂² + ‖t‖₂²)` at weight `2 * δ` so that `(δ / 4) * (‖x‖₂² + ‖t‖₂²) =
     (δ / 2) * ‖x‖₂²` at `t = |x|`), existence of Basis Pursuit minimizers
     `LinearProgramming.exists_isBasisPursuitMin_of_feasible`, uniqueness of regularized Basis
     Pursuit minimizers for `δ > 0` (`LinearProgramming.IsRegBasisPursuitMin.eq_of_pos`), and exact
     Tikhonov regularization `LinearProgramming.exists_exactRegularization_basisPursuit`.
4. **Concrete non-vacuity and sharpness witnesses**:
   - Positive and negative `Fin 2` witnesses for all polyhedral predicates.
   - Symmetric `Fin 2` Basis Pursuit witness (`A = [[1, 1]]`, `b = [1]`) with optimal segment
     `{(t, 1 - t) | t ∈ [0, 1]}` and unique regularized selection `(1/2, 1/2)` for all `δ > 0`.
   - Threshold-sharpness witness (`A = [[1, 2]]`, `b = [2]`, `δ = 4`) where `(0, 1)` is the unique
     unregularized Basis Pursuit minimizer yet fails regularized optimality at `δ = 4`, showing
     that a finite upper threshold `δBar` is strictly necessary.

## Main declarations

- `LinearProgramming.polyhedronSet`, `LinearProgramming.polyhedralCone`,
  `LinearProgramming.polyhedronOptSet`, `LinearProgramming.IsRegPolyhedronMin`.
- `LinearProgramming.exists_mem_polyhedronOptSet_of_bddBelow`,
  `LinearProgramming.exists_exactRegularization_polyhedron`,
  `LinearProgramming.exists_exactRegularization_polyhedron_of_convexOn_hasFDerivAt`,
  `LinearProgramming.exists_exactRegularization_polyhedron_of_convexOn_differentiableAt`,
  `LinearProgramming.exists_exactRegularization_polyhedron_of_bdd_sublevel`,
  `LinearProgramming.exists_exactRegularization_polyhedralCone`,
  `LinearProgramming.exists_exactRegularization_polyhedralCone_vecL2NormSq`.
- `LinearProgramming.IsBasisPursuitMin`, `LinearProgramming.IsRegBasisPursuitMin`,
  `LinearProgramming.bpEpigraphMatrix`, `LinearProgramming.bpEpigraphConeMatrix`,
  `LinearProgramming.bpEpigraphCost`, `LinearProgramming.vecL1Norm_add_vecL2NormSq_le_epigraph`,
  `LinearProgramming.isRegPolyhedronMin_epigraph_iff`,
  `LinearProgramming.exists_isBasisPursuitMin_of_feasible`,
  `LinearProgramming.IsRegBasisPursuitMin.eq_of_pos`,
  `LinearProgramming.exists_exactRegularization_basisPursuit`.
- `LinearProgramming.basisPursuit_segment_witness_fin2`,
  `LinearProgramming.exists_regBasisPursuit_threshold_sharpness_fin2`.

## References

* João F. C. Mota, *Communication-Efficient Algorithms For Distributed Optimization*,
  arXiv:1312.0263 (2013) (source licensed under CC-PDDC).
-/

@[expose] public section

open scoped Matrix

namespace LinearProgramming

open PaperLib.Matrix (vecL1Norm vecL1Norm_def vecL1Norm_smul vecL1Norm_add_le
  vecL2NormSq vecL2NormSq_def vecL2NormSq_nonneg vecL2NormSq_eq_zero_iff)

/-! ### Polyhedral feasible sets, cones, optimal sets, and regularized minimizers -/

section PolyhedronDefs

variable {m n q : Type*} [Fintype n]

/-- Polyhedral feasible set `{x : n → ℝ | A *ᵥ x = b ∧ V *ᵥ x ≤ d}`. -/
def polyhedronSet (A : Matrix m n ℝ) (b : m → ℝ) (V : Matrix q n ℝ) (d : q → ℝ) :
    Set (n → ℝ) :=
  {x | A *ᵥ x = b ∧ V *ᵥ x ≤ d}

/-- Definitional equality for `LinearProgramming.polyhedronSet`. -/
lemma polyhedronSet_def (A : Matrix m n ℝ) (b : m → ℝ) (V : Matrix q n ℝ) (d : q → ℝ) :
    polyhedronSet A b V d = {x | A *ᵥ x = b ∧ V *ᵥ x ≤ d} := rfl

/-- Membership characterization for `LinearProgramming.polyhedronSet`. -/
@[simp, grind =] lemma mem_polyhedronSet_iff {A : Matrix m n ℝ} {b : m → ℝ}
    {V : Matrix q n ℝ} {d : q → ℝ} {x : n → ℝ} :
    x ∈ polyhedronSet A b V d ↔ A *ᵥ x = b ∧ V *ᵥ x ≤ d := Iff.rfl

/-- Every `LinearProgramming.polyhedronSet` is convex. -/
theorem convex_polyhedronSet (A : Matrix m n ℝ) (b : m → ℝ) (V : Matrix q n ℝ) (d : q → ℝ) :
    Convex ℝ (polyhedronSet A b V d) := by
  rintro x ⟨hAx, hVx⟩ y ⟨hAy, hVy⟩ a b' ha hb' hab
  refine ⟨?_, fun k ↦ ?_⟩
  · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hAx, hAy,
      ← add_smul, hab, one_smul]
  · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    change a * (V *ᵥ x) k + b' * (V *ᵥ y) k ≤ d k
    have h1 := mul_le_mul_of_nonneg_left (hVx k) ha
    have h2 := mul_le_mul_of_nonneg_left (hVy k) hb'
    have hsum : a * d k + b' * d k = d k := by rw [← add_mul, hab, one_mul]
    linarith

/-- Every `LinearProgramming.polyhedronSet` is closed in the product topology on `n → ℝ`. -/
theorem isClosed_polyhedronSet (A : Matrix m n ℝ) (b : m → ℝ) (V : Matrix q n ℝ) (d : q → ℝ) :
    IsClosed (polyhedronSet A b V d) := by
  have heq : polyhedronSet A b V d =
      (⋂ i : m, {x : n → ℝ | (A *ᵥ x) i = b i}) ∩
        (⋂ k : q, {x : n → ℝ | (V *ᵥ x) k ≤ d k}) := by
    ext x
    simp only [mem_polyhedronSet_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
      funext_iff, Pi.le_def]
  rw [heq]
  refine IsClosed.inter (isClosed_iInter fun i ↦ ?_) (isClosed_iInter fun k ↦ ?_)
  · exact isClosed_eq (by change Continuous fun x : n → ℝ ↦ ∑ j : n, A i j * x j; fun_prop)
      continuous_const
  · exact isClosed_le (by change Continuous fun x : n → ℝ ↦ ∑ j : n, V k j * x j; fun_prop)
      continuous_const

/-- Polyhedral convex cone `{x : n → ℝ | V *ᵥ x ≤ 0}`. -/
def polyhedralCone (V : Matrix q n ℝ) : Set (n → ℝ) :=
  {x | V *ᵥ x ≤ 0}

/-- Definitional equality for `LinearProgramming.polyhedralCone`. -/
lemma polyhedralCone_def (V : Matrix q n ℝ) :
    polyhedralCone V = {x | V *ᵥ x ≤ 0} := rfl

/-- Membership characterization for `LinearProgramming.polyhedralCone`. -/
@[simp, grind =] lemma mem_polyhedralCone_iff {V : Matrix q n ℝ} {x : n → ℝ} :
    x ∈ polyhedralCone V ↔ V *ᵥ x ≤ 0 := Iff.rfl

/-- The origin belongs to every `LinearProgramming.polyhedralCone`. -/
lemma zero_mem_polyhedralCone (V : Matrix q n ℝ) : (0 : n → ℝ) ∈ polyhedralCone V := by
  simp [polyhedralCone_def]

/-- Nonnegative scalar closure of `LinearProgramming.polyhedralCone`. -/
lemma smul_mem_polyhedralCone {V : Matrix q n ℝ} {x : n → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hx : x ∈ polyhedralCone V) : r • x ∈ polyhedralCone V := fun k ↦ by
  rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos hr (hx k)

/-- With `d = 0`, `polyhedronSet A b V 0` is the intersection of `{x | A *ᵥ x = b}` and
`polyhedralCone V`. -/
theorem polyhedronSet_zero_eq_inter_polyhedralCone (A : Matrix m n ℝ) (b : m → ℝ)
    (V : Matrix q n ℝ) :
    polyhedronSet A b V 0 = {x | A *ᵥ x = b} ∩ polyhedralCone V := rfl

/-- Set of optimal solutions to minimizing `c ⬝ᵥ x` over `polyhedronSet A b V d`. -/
def polyhedronOptSet (A : Matrix m n ℝ) (b : m → ℝ) (V : Matrix q n ℝ) (d : q → ℝ)
    (c : n → ℝ) : Set (n → ℝ) :=
  {x ∈ polyhedronSet A b V d | ∀ y ∈ polyhedronSet A b V d, c ⬝ᵥ x ≤ c ⬝ᵥ y}

/-- Definitional equality for `LinearProgramming.polyhedronOptSet`. -/
lemma polyhedronOptSet_def (A : Matrix m n ℝ) (b : m → ℝ) (V : Matrix q n ℝ) (d : q → ℝ)
    (c : n → ℝ) :
    polyhedronOptSet A b V d c =
      {x ∈ polyhedronSet A b V d | ∀ y ∈ polyhedronSet A b V d, c ⬝ᵥ x ≤ c ⬝ᵥ y} := rfl

/-- Membership characterization for `LinearProgramming.polyhedronOptSet`. -/
@[simp, grind =] lemma mem_polyhedronOptSet_iff {A : Matrix m n ℝ} {b : m → ℝ}
    {V : Matrix q n ℝ} {d : q → ℝ} {c x : n → ℝ} :
    x ∈ polyhedronOptSet A b V d c ↔
      x ∈ polyhedronSet A b V d ∧ ∀ y ∈ polyhedronSet A b V d, c ⬝ᵥ x ≤ c ⬝ᵥ y := Iff.rfl

/-- Every point of `polyhedronOptSet` lies in `polyhedronSet`. -/
lemma polyhedronOptSet_subset_polyhedronSet (A : Matrix m n ℝ) (b : m → ℝ)
    (V : Matrix q n ℝ) (d : q → ℝ) (c : n → ℝ) :
    polyhedronOptSet A b V d c ⊆ polyhedronSet A b V d := fun _ hx ↦ hx.1

/-- Every `LinearProgramming.polyhedronOptSet` is convex. -/
theorem convex_polyhedronOptSet (A : Matrix m n ℝ) (b : m → ℝ) (V : Matrix q n ℝ)
    (d : q → ℝ) (c : n → ℝ) :
    Convex ℝ (polyhedronOptSet A b V d c) := by
  rintro x ⟨hxP, hxopt⟩ y ⟨hyP, hyopt⟩ a b' ha hb' hab
  refine ⟨convex_polyhedronSet A b V d hxP hyP ha hb' hab, fun z hz ↦ ?_⟩
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have h1 := mul_le_mul_of_nonneg_left (hxopt z hz) ha
  have h2 := mul_le_mul_of_nonneg_left (hyopt z hz) hb'
  have hsum : a * (c ⬝ᵥ z) + b' * (c ⬝ᵥ z) = c ⬝ᵥ z := by rw [← add_mul, hab, one_mul]
  linarith

/-- Every `LinearProgramming.polyhedronOptSet` is closed in the product topology on `n → ℝ`. -/
theorem isClosed_polyhedronOptSet (A : Matrix m n ℝ) (b : m → ℝ) (V : Matrix q n ℝ)
    (d : q → ℝ) (c : n → ℝ) :
    IsClosed (polyhedronOptSet A b V d c) := by
  have heq : polyhedronOptSet A b V d c =
      polyhedronSet A b V d ∩ ⋂ y ∈ polyhedronSet A b V d, {x : n → ℝ | c ⬝ᵥ x ≤ c ⬝ᵥ y} := by
    ext x
    simp [mem_polyhedronOptSet_iff]
  rw [heq]
  refine (isClosed_polyhedronSet A b V d).inter
    (isClosed_iInter fun y ↦ isClosed_iInter fun _ ↦ ?_)
  exact isClosed_le (by change Continuous fun x : n → ℝ ↦ ∑ j : n, c j * x j; fun_prop)
    continuous_const

/-- Optimality predicate for the `δ`-regularized polyhedral program: `x` belongs to
`polyhedronSet A b V d` and minimizes `y ↦ c ⬝ᵥ y + (δ / 2) * φ y` over `polyhedronSet A b V d`.
-/
def IsRegPolyhedronMin (A : Matrix m n ℝ) (b : m → ℝ) (V : Matrix q n ℝ) (d : q → ℝ)
    (c : n → ℝ) (φ : (n → ℝ) → ℝ) (δ : ℝ) (x : n → ℝ) : Prop :=
  x ∈ polyhedronSet A b V d ∧
    ∀ y ∈ polyhedronSet A b V d, c ⬝ᵥ x + (δ / 2) * φ x ≤ c ⬝ᵥ y + (δ / 2) * φ y

/-- Definitional equality for `LinearProgramming.IsRegPolyhedronMin`. -/
lemma isRegPolyhedronMin_def (A : Matrix m n ℝ) (b : m → ℝ) (V : Matrix q n ℝ) (d : q → ℝ)
    (c : n → ℝ) (φ : (n → ℝ) → ℝ) (δ : ℝ) (x : n → ℝ) :
    IsRegPolyhedronMin A b V d c φ δ x =
      (x ∈ polyhedronSet A b V d ∧
        ∀ y ∈ polyhedronSet A b V d, c ⬝ᵥ x + (δ / 2) * φ x ≤ c ⬝ᵥ y + (δ / 2) * φ y) := rfl

/-- Characterization of `LinearProgramming.IsRegPolyhedronMin`. -/
@[simp, grind =] lemma isRegPolyhedronMin_iff {A : Matrix m n ℝ} {b : m → ℝ}
    {V : Matrix q n ℝ} {d : q → ℝ} {c : n → ℝ} {φ : (n → ℝ) → ℝ} {δ : ℝ} {x : n → ℝ} :
    IsRegPolyhedronMin A b V d c φ δ x ↔
      x ∈ polyhedronSet A b V d ∧
        ∀ y ∈ polyhedronSet A b V d, c ⬝ᵥ x + (δ / 2) * φ x ≤ c ⬝ᵥ y + (δ / 2) * φ y := Iff.rfl

/-- A regularized polyhedral minimizer is feasible in `polyhedronSet`. -/
lemma IsRegPolyhedronMin.mem_polyhedronSet {A : Matrix m n ℝ} {b : m → ℝ}
    {V : Matrix q n ℝ} {d : q → ℝ} {c : n → ℝ} {φ : (n → ℝ) → ℝ} {δ : ℝ} {x : n → ℝ}
    (hx : IsRegPolyhedronMin A b V d c φ δ x) : x ∈ polyhedronSet A b V d := hx.1

/-- Objective inequality satisfied by a regularized polyhedral minimizer. -/
lemma IsRegPolyhedronMin.le_obj {A : Matrix m n ℝ} {b : m → ℝ} {V : Matrix q n ℝ}
    {d : q → ℝ} {c : n → ℝ} {φ : (n → ℝ) → ℝ} {δ : ℝ} {x : n → ℝ}
    (hx : IsRegPolyhedronMin A b V d c φ δ x) {y : n → ℝ}
    (hy : y ∈ polyhedronSet A b V d) :
    c ⬝ᵥ x + (δ / 2) * φ x ≤ c ⬝ᵥ y + (δ / 2) * φ y := hx.2 y hy

/-- At regularization weight `δ = 0`, `IsRegPolyhedronMin` coincides with membership in
`polyhedronOptSet`. -/
lemma isRegPolyhedronMin_zero_iff {A : Matrix m n ℝ} {b : m → ℝ}
    {V : Matrix q n ℝ} {d : q → ℝ} {c : n → ℝ} {φ : (n → ℝ) → ℝ} {x : n → ℝ} :
    IsRegPolyhedronMin A b V d c φ 0 x ↔ x ∈ polyhedronOptSet A b V d c := by
  simp [isRegPolyhedronMin_iff, mem_polyhedronOptSet_iff]

end PolyhedronDefs

/-! ### Unconditional attainment on nonempty bounded-below polyhedra -/

section PolyhedronAttainment

/-- Every nonempty polyhedral feasible set on which the linear objective `c ⬝ᵥ ·` is bounded below
admits an optimal solution in `polyhedronOptSet`. -/
theorem exists_mem_polyhedronOptSet_of_bddBelow {m n q : Type*}
    [Finite m] [Fintype n] [Finite q]
    {A : Matrix m n ℝ} {b : m → ℝ} {V : Matrix q n ℝ} {d : q → ℝ} {c : n → ℝ}
    (hfeas : (polyhedronSet A b V d).Nonempty)
    (hbdd : BddBelow ((c ⬝ᵥ ·) '' polyhedronSet A b V d)) :
    (polyhedronOptSet A b V d c).Nonempty := by
  classical
  let _ := Fintype.ofFinite m
  let _ := Fintype.ofFinite q
  let M : Matrix (m ⊕ q) ((n ⊕ n) ⊕ q) ℝ := Matrix.of fun r k ↦
    match r, k with
    | .inl i, .inl (.inl j) => A i j
    | .inl i, .inl (.inr j) => -A i j
    | .inl _, .inr _ => 0
    | .inr l, .inl (.inl j) => V l j
    | .inr l, .inl (.inr j) => -V l j
    | .inr l, .inr l' => if l = l' then 1 else 0
  let rhs : m ⊕ q → ℝ := Sum.elim b d
  let cM : (n ⊕ n) ⊕ q → ℝ := Sum.elim (Sum.elim c (-c)) 0
  let proj : ((n ⊕ n) ⊕ q → ℝ) → n → ℝ := fun z j ↦ z (.inl (.inl j)) - z (.inl (.inr j))
  have hM_inl : ∀ z i, (M *ᵥ z) (.inl i) = (A *ᵥ proj z) i := fun z i ↦ by
    simp only [M, proj, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.of_apply,
      neg_mul, zero_mul, Finset.sum_const_zero, add_zero, Finset.sum_neg_distrib]
    simp_rw [mul_sub, Finset.sum_sub_distrib, sub_eq_add_neg]
  have hM_inr : ∀ z l, (M *ᵥ z) (.inr l) = (V *ᵥ proj z) l + z (.inr l) := fun z l ↦ by
    simp only [M, proj, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.of_apply,
      neg_mul, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Finset.sum_neg_distrib]
    simp_rw [mul_sub, Finset.sum_sub_distrib, sub_eq_add_neg]
  have hcM : ∀ z, cM ⬝ᵥ z = c ⬝ᵥ proj z := fun z ↦ by
    simp only [cM, proj, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Pi.neg_apply, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, neg_mul,
      Finset.sum_neg_distrib]
    simp_rw [mul_sub, Finset.sum_sub_distrib, sub_eq_add_neg]
  have hproj_mem : ∀ z, IsPrimalFeasible M rhs z → proj z ∈ polyhedronSet A b V d := by
    intro z hz
    rw [mem_polyhedronSet_iff]
    refine ⟨funext fun i ↦ ?_, fun l ↦ ?_⟩
    · rw [← hM_inl z i]; exact congrFun hz.mulVec_eq (.inl i)
    · have hl := congrFun hz.mulVec_eq (.inr l)
      rw [hM_inr] at hl
      change (V *ᵥ proj z) l + z (.inr l) = d l at hl
      linarith [hz.nonneg (.inr l)]
  let lift : (n → ℝ) → (n ⊕ n) ⊕ q → ℝ := fun x ↦
    Sum.elim (Sum.elim (fun j ↦ max (x j) 0) (fun j ↦ max (-x j) 0)) (d - V *ᵥ x)
  have hlift_proj : ∀ x, proj (lift x) = x := fun x ↦ funext fun j ↦ by
    simp only [proj, lift, Sum.elim_inl, Sum.elim_inr]
    rcases le_total 0 (x j) with hj | hj
    · rw [max_eq_left hj, max_eq_right (neg_nonpos.mpr hj), sub_zero]
    · rw [max_eq_right hj, max_eq_left (neg_nonneg.mpr hj), zero_sub, neg_neg]
  have hlift_feas : ∀ x ∈ polyhedronSet A b V d, IsPrimalFeasible M rhs (lift x) := by
    intro x hx; rw [isPrimalFeasible_iff]; refine ⟨funext fun r ↦ ?_, ?_⟩
    · cases r with
      | inl i => rw [hM_inl, hlift_proj]; exact congrFun (mem_polyhedronSet_iff.mp hx).1 i
      | inr l => rw [hM_inr, hlift_proj]; simp [lift, rhs]
    · rintro ((j | j) | l)
      · exact le_max_right (x j) 0
      · exact le_max_right (-x j) 0
      · exact sub_nonneg.mpr ((mem_polyhedronSet_iff.mp hx).2 l)
  obtain ⟨x₀, hx₀⟩ := hfeas; obtain ⟨β, hβ⟩ := hbdd
  have hbddM : BddBelow ((cM ⬝ᵥ ·) '' {z | IsPrimalFeasible M rhs z}) :=
    ⟨β, by rintro _ ⟨z, hz, rfl⟩; change β ≤ cM ⬝ᵥ z; rw [hcM z]; exact hβ ⟨_, hproj_mem z hz, rfl⟩⟩
  obtain ⟨zStar, -, hzStar, -, -⟩ :=
    exists_isPrimalOptimal_and_isDualOptimal_eq_of_bddBelow ⟨lift x₀, hlift_feas x₀ hx₀⟩ hbddM
  refine ⟨proj zStar, hproj_mem zStar hzStar.isPrimalFeasible, fun y hy ↦ ?_⟩
  have hle := hzStar.le_dotProduct (hlift_feas y hy)
  rwa [hcM, hcM, hlift_proj] at hle

end PolyhedronAttainment

/-! ### Exact convex regularization of polyhedral linear and conic programs -/

section PolyhedronExactRegularization

/-- **Core exactness theorem for polyhedral convex regularization**: given an LP optimal point
`xStar ∈ polyhedronOptSet A b V d c` and a vector `g : n → ℝ` satisfying the subgradient
inequality `φ xStar + g ⬝ᵥ (y - xStar) ≤ φ y` everywhere and first-order optimality
`0 ≤ g ⬝ᵥ (y - xStar)` on `polyhedronOptSet A b V d c`, there exists `δBar > 0` such that for all
`0 ≤ δ ≤ δBar`:
1. `xStar` is a `δ`-regularized minimizer (`IsRegPolyhedronMin A b V d c φ δ xStar`);
2. every `δ`-regularized minimizer lies in the unregularized optimal set
   `polyhedronOptSet A b V d c`;
3. when `0 < δ ≤ δBar`, every `δ`-regularized minimizer satisfies `φ x = φ xStar` and minimizes
   `φ` over `polyhedronOptSet A b V d c`. -/
theorem exists_exactRegularization_polyhedron {m n q : Type*} [Finite m] [Fintype n] [Finite q]
    {A : Matrix m n ℝ} {b : m → ℝ} {V : Matrix q n ℝ} {d : q → ℝ} {c : n → ℝ}
    {φ : (n → ℝ) → ℝ} {xStar g : n → ℝ}
    (hxStar : xStar ∈ polyhedronOptSet A b V d c)
    (hsub : ∀ y : n → ℝ, φ xStar + g ⬝ᵥ (y - xStar) ≤ φ y)
    (hgrad : ∀ y ∈ polyhedronOptSet A b V d c, 0 ≤ g ⬝ᵥ (y - xStar)) :
    ∃ δBar > 0, ∀ δ : ℝ, 0 ≤ δ → δ ≤ δBar →
      IsRegPolyhedronMin A b V d c φ δ xStar ∧
      (∀ x : n → ℝ, IsRegPolyhedronMin A b V d c φ δ x → x ∈ polyhedronOptSet A b V d c) ∧
      (0 < δ → ∀ x : n → ℝ, IsRegPolyhedronMin A b V d c φ δ x →
        φ x = φ xStar ∧ ∀ y ∈ polyhedronOptSet A b V d c, φ x ≤ φ y) := by
  classical
  let _ := Fintype.ofFinite m
  let _ := Fintype.ofFinite q
  let M : Matrix ((m ⊕ m) ⊕ q ⊕ Unit) n ℝ := Matrix.of fun r j ↦
    match r with
    | .inl (.inl i) => A i j
    | .inl (.inr i) => -A i j
    | .inr (.inl k) => V k j
    | .inr (.inr ()) => c j
  let rhs : (m ⊕ m) ⊕ q ⊕ Unit → ℝ :=
    Sum.elim (Sum.elim b (-b)) (Sum.elim d (fun _ ↦ c ⬝ᵥ xStar))
  have hM_iff : ∀ y : n → ℝ, M *ᵥ y ≤ rhs ↔ y ∈ polyhedronOptSet A b V d c := fun y ↦ by
    rw [mem_polyhedronOptSet_iff, mem_polyhedronSet_iff]
    constructor
    · intro hMy
      have hAx : A *ᵥ y = b := funext fun i ↦ le_antisymm
        (by simpa [M, rhs, Matrix.mulVec, dotProduct] using hMy (.inl (.inl i)))
        (by
          have h := hMy (.inl (.inr i))
          simp only [M, rhs, Matrix.mulVec, dotProduct, Matrix.of_apply, Sum.elim_inl,
            neg_mul, Finset.sum_neg_distrib] at h
          exact neg_le_neg_iff.mp h)
      have hVx : V *ᵥ y ≤ d := fun k ↦ by
        simpa [M, rhs, Matrix.mulVec, dotProduct] using hMy (.inr (.inl k))
      have hcy : c ⬝ᵥ y ≤ c ⬝ᵥ xStar := by
        simpa [M, rhs, Matrix.mulVec, dotProduct] using hMy (.inr (.inr ()))
      exact ⟨⟨hAx, hVx⟩, fun z hz ↦ hcy.trans (hxStar.2 z hz)⟩
    · rintro ⟨⟨hAx, hVx⟩, hyopt⟩ ((i | i) | (k | _))
      · simpa [M, rhs, Matrix.mulVec, dotProduct] using (congrFun hAx i).le
      · simp only [M, rhs, Matrix.mulVec, dotProduct, Matrix.of_apply, Sum.elim_inl,
          neg_mul, Finset.sum_neg_distrib]
        exact neg_le_neg_iff.mpr (congrFun hAx i).ge
      · simpa [M, rhs, Matrix.mulVec, dotProduct] using hVx k
      · simpa [M, rhs, Matrix.mulVec, dotProduct] using hyopt xStar hxStar.1
  have hne : ∃ y : n → ℝ, M *ᵥ y ≤ rhs := ⟨xStar, (hM_iff xStar).mpr hxStar⟩
  have hvalid : ∀ y : n → ℝ, M *ᵥ y ≤ rhs → (-g) ⬝ᵥ y ≤ (-g) ⬝ᵥ xStar := fun y hy ↦ by
    have h0 := hgrad y ((hM_iff y).mp hy)
    rw [dotProduct_sub] at h0; rw [neg_dotProduct, neg_dotProduct]; linarith
  obtain ⟨u, hu0, hMu, hurhs⟩ := (M.farkas_affine hne (-g) ((-g) ⬝ᵥ xStar)).mp hvalid
  let α : ℝ := u (.inr (.inr ()))
  have hα : 0 ≤ α := hu0 (.inr (.inr ()))
  have hkey : ∀ y ∈ polyhedronSet A b V d,
      0 ≤ α * (c ⬝ᵥ y - c ⬝ᵥ xStar) + (φ y - φ xStar) := fun y hy ↦ by
    have hM_diff : u ⬝ᵥ (M *ᵥ y) - α * (c ⬝ᵥ y) ≤ u ⬝ᵥ rhs - α * (c ⬝ᵥ xStar) := by
      have hsub_sum : u ⬝ᵥ (M *ᵥ y) - α * (c ⬝ᵥ y) =
          (∑ i : m, u (.inl (.inl i)) * (A *ᵥ y) i) +
            (∑ i : m, u (.inl (.inr i)) * (-(A *ᵥ y) i)) +
            (∑ k : q, u (.inr (.inl k)) * (V *ᵥ y) k) := by
        simp only [M, α, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fintype.sum_unique,
          Matrix.of_apply, neg_mul, Finset.sum_neg_distrib]; ring
      have hrhs_sum : u ⬝ᵥ rhs - α * (c ⬝ᵥ xStar) =
          (∑ i : m, u (.inl (.inl i)) * b i) +
            (∑ i : m, u (.inl (.inr i)) * (-b i)) +
            (∑ k : q, u (.inr (.inl k)) * d k) := by
        simp only [rhs, α, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, Sum.elim_inl,
          Sum.elim_inr, Pi.neg_apply]; ring
      rw [hsub_sum, hrhs_sum]
      have h1 : ∑ i : m, u (.inl (.inl i)) * (A *ᵥ y) i = ∑ i : m, u (.inl (.inl i)) * b i :=
        Finset.sum_congr rfl fun i _ ↦ by rw [congrFun hy.1 i]
      have h2 : ∑ i : m, u (.inl (.inr i)) * (-(A *ᵥ y) i) =
          ∑ i : m, u (.inl (.inr i)) * (-b i) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [congrFun hy.1 i]
      have h3 : ∑ k : q, u (.inr (.inl k)) * (V *ᵥ y) k ≤ ∑ k : q, u (.inr (.inl k)) * d k :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hy.2 k) (hu0 (.inr (.inl k)))
      linarith
    have hMu_dot : u ⬝ᵥ (M *ᵥ y) = -(g ⬝ᵥ y) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hMu, neg_dotProduct]
    have hurhs' : u ⬝ᵥ rhs ≤ -(g ⬝ᵥ xStar) := by rwa [neg_dotProduct] at hurhs
    have hphi := hsub y
    rw [dotProduct_sub] at hphi; linarith
  refine ⟨1 / (α + 1), by positivity, fun δ hδ0 hδle ↦ ?_⟩
  have hcoef_pos : 0 < 1 - (δ / 2) * α := by
    have h1 : (δ / 2) * α ≤ (1 / (α + 1) / 2) * α :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hδle zero_le_two) hα
    have h2 : (1 / (α + 1) / 2) * α < 1 := by
      have hcalc : (1 / (α + 1) / 2) * α = α / (2 * (α + 1)) := by field_simp
      rw [hcalc, div_lt_one (by positivity)]
      linarith
    linarith
  have hmaster : ∀ y ∈ polyhedronSet A b V d,
      (1 - (δ / 2) * α) * (c ⬝ᵥ y - c ⬝ᵥ xStar) ≤
        (c ⬝ᵥ y + (δ / 2) * φ y) - (c ⬝ᵥ xStar + (δ / 2) * φ xStar) := fun y hy ↦ by
    have h1 := mul_le_mul_of_nonneg_left (hkey y hy) (div_nonneg hδ0 zero_le_two)
    linarith
  have hreg_star : IsRegPolyhedronMin A b V d c φ δ xStar := by
    refine ⟨hxStar.1, fun y hy ↦ ?_⟩
    have h0 : 0 ≤ (1 - (δ / 2) * α) * (c ⬝ᵥ y - c ⬝ᵥ xStar) :=
      mul_nonneg hcoef_pos.le (sub_nonneg.mpr (hxStar.2 y hy))
    linarith [hmaster y hy]
  have hsubset : ∀ x : n → ℝ, IsRegPolyhedronMin A b V d c φ δ x →
      x ∈ polyhedronOptSet A b V d c := fun x hx ↦ by
    have hmin_x := hx.le_obj hxStar.1
    have hle0 : (1 - (δ / 2) * α) * (c ⬝ᵥ x - c ⬝ᵥ xStar) ≤ 0 := by
      linarith [hmaster x hx.mem_polyhedronSet]
    have hcx : c ⬝ᵥ x ≤ c ⬝ᵥ xStar := by nlinarith
    exact ⟨hx.mem_polyhedronSet, fun y hy ↦ hcx.trans (hxStar.2 y hy)⟩
  refine ⟨hreg_star, hsubset, fun hδpos x hx ↦ ?_⟩
  have hceq : c ⬝ᵥ x = c ⬝ᵥ xStar :=
    le_antisymm ((hsubset x hx).2 xStar hxStar.1) (hxStar.2 x hx.mem_polyhedronSet)
  have hobjeq : c ⬝ᵥ x + (δ / 2) * φ x = c ⬝ᵥ xStar + (δ / 2) * φ xStar :=
    le_antisymm (hx.le_obj hxStar.1) (hreg_star.le_obj hx.mem_polyhedronSet)
  have hphieq : φ x = φ xStar :=
    mul_left_cancel₀ (div_ne_zero hδpos.ne' two_ne_zero) (by linarith)
  refine ⟨hphieq, fun y hy ↦ ?_⟩
  have hsub_y := hsub y
  have hgrad_y := hgrad y hy
  linarith

private lemma line_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} {xStar : E} {f' : E →L[ℝ] ℝ} (hderiv : HasFDerivAt φ f' xStar) (y : E) :
    HasDerivAt (fun t : ℝ ↦ φ (xStar + t • (y - xStar))) (f' (y - xStar)) 0 :=
  (by simpa using hderiv : HasFDerivAt φ f' (xStar + (0 : ℝ) • (y - xStar))).comp_hasDerivAt
    (0 : ℝ) (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - xStar)).const_add xStar)

private lemma subgrad_of_convexOn_hasFDerivAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : E → ℝ} {xStar : E} {f' : E →L[ℝ] ℝ}
    (hconv : ConvexOn ℝ Set.univ φ) (hderiv : HasFDerivAt φ f' xStar) :
    ∀ y : E, φ xStar + f' (y - xStar) ≤ φ y := by
  intro y
  have hconv_line : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun t : ℝ ↦ φ (xStar + t • (y - xStar))) := by
    refine ⟨convex_Icc 0 1, fun s _ t _ a b ha hb hab ↦ ?_⟩
    have hpt : xStar + (a • s + b • t) • (y - xStar) =
        a • (xStar + s • (y - xStar)) + b • (xStar + t • (y - xStar)) := by
      calc xStar + (a • s + b • t) • (y - xStar)
          = (a + b) • xStar + (a * s + b * t) • (y - xStar) := by rw [hab, one_smul]; rfl
        _ = a • (xStar + s • (y - xStar)) + b • (xStar + t • (y - xStar)) := by module
    dsimp only; rw [hpt]
    exact hconv.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  have hslope := hconv_line.le_slope_of_hasDerivAt (Set.left_mem_Icc.mpr zero_le_one)
    (Set.right_mem_Icc.mpr zero_le_one) zero_lt_one (line_hasDerivAt hderiv y)
  rw [slope_def_field] at hslope
  simp only [one_smul, add_sub_cancel, zero_smul, add_zero, sub_zero, div_one] at hslope
  linarith

private lemma fderiv_nonneg_of_isMinOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : Convex ℝ S) {φ : E → ℝ} {xStar : E} {f' : E →L[ℝ] ℝ}
    (hxStar : xStar ∈ S) (hmin : ∀ y ∈ S, φ xStar ≤ φ y) (hderiv : HasFDerivAt φ f' xStar) :
    ∀ y ∈ S, 0 ≤ f' (y - xStar) := by
  intro y hy
  have hslope : Filter.Tendsto
      (slope (fun t : ℝ ↦ φ (xStar + t • (y - xStar))) 0)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (f' (y - xStar))) :=
    (hasDerivAt_iff_tendsto_slope.mp (line_hasDerivAt hderiv y)).mono_left
      (nhdsWithin_mono (0 : ℝ) fun _ ht ↦ ne_of_gt ht)
  have hnonneg : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
      0 ≤ slope (fun t : ℝ ↦ φ (xStar + t • (y - xStar))) 0 t := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hmem : xStar + t • (y - xStar) ∈ S := by
      have hcomb : (1 - t) • xStar + t • y = xStar + t • (y - xStar) := by module
      rw [← hcomb]; exact hS hxStar hy (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    rw [slope_def_field, sub_zero, zero_smul, add_zero]
    exact div_nonneg (sub_nonneg.mpr (hmin _ hmem)) ht.1.le
  exact ge_of_tendsto hslope hnonneg

/-- **Differentiable convex exact regularization (`HasFDerivAt` form)**: if `φ` is convex on
`Set.univ` with derivative `dotProductBilin ℝ ℝ g` at `xStar ∈ polyhedronOptSet A b V d c`, and
`xStar` minimizes `φ` on `polyhedronOptSet A b V d c`, then exact regularization holds below some
threshold `δBar > 0`. -/
theorem exists_exactRegularization_polyhedron_of_convexOn_hasFDerivAt
    {m n q : Type*} [Finite m] [Fintype n] [Finite q]
    {A : Matrix m n ℝ} {b : m → ℝ} {V : Matrix q n ℝ} {d : q → ℝ} {c : n → ℝ}
    {φ : (n → ℝ) → ℝ} {xStar g : n → ℝ}
    (hxStar : xStar ∈ polyhedronOptSet A b V d c)
    (hmin : ∀ y ∈ polyhedronOptSet A b V d c, φ xStar ≤ φ y)
    (hconv : ConvexOn ℝ Set.univ φ)
    (hderiv : HasFDerivAt φ
      (LinearMap.toContinuousLinearMap (dotProductBilin ℝ ℝ g)) xStar) :
    ∃ δBar > 0, ∀ δ : ℝ, 0 ≤ δ → δ ≤ δBar →
      IsRegPolyhedronMin A b V d c φ δ xStar ∧
      (∀ x : n → ℝ, IsRegPolyhedronMin A b V d c φ δ x → x ∈ polyhedronOptSet A b V d c) ∧
      (0 < δ → ∀ x : n → ℝ, IsRegPolyhedronMin A b V d c φ δ x →
        φ x = φ xStar ∧ ∀ y ∈ polyhedronOptSet A b V d c, φ x ≤ φ y) := by
  have hsub := subgrad_of_convexOn_hasFDerivAt hconv hderiv
  have hgrad := fderiv_nonneg_of_isMinOn (convex_polyhedronOptSet A b V d c) hxStar hmin hderiv
  simp only [LinearMap.coe_toContinuousLinearMap', dotProductBilin_apply_apply] at hsub hgrad
  exact exists_exactRegularization_polyhedron hxStar hsub hgrad

/-- **Differentiable convex exact regularization (`DifferentiableAt` form)**: if `φ` is convex on
`Set.univ`, differentiable at `xStar ∈ polyhedronOptSet A b V d c`, and `xStar` minimizes `φ` on
`polyhedronOptSet A b V d c`, then exact regularization holds below some threshold `δBar > 0`. -/
theorem exists_exactRegularization_polyhedron_of_convexOn_differentiableAt
    {m n q : Type*} [Finite m] [Fintype n] [Finite q]
    {A : Matrix m n ℝ} {b : m → ℝ} {V : Matrix q n ℝ} {d : q → ℝ} {c : n → ℝ}
    {φ : (n → ℝ) → ℝ} {xStar : n → ℝ}
    (hxStar : xStar ∈ polyhedronOptSet A b V d c)
    (hmin : ∀ y ∈ polyhedronOptSet A b V d c, φ xStar ≤ φ y)
    (hconv : ConvexOn ℝ Set.univ φ) (hdiff : DifferentiableAt ℝ φ xStar) :
    ∃ δBar > 0, ∀ δ : ℝ, 0 ≤ δ → δ ≤ δBar →
      IsRegPolyhedronMin A b V d c φ δ xStar ∧
      (∀ x : n → ℝ, IsRegPolyhedronMin A b V d c φ δ x → x ∈ polyhedronOptSet A b V d c) ∧
      (0 < δ → ∀ x : n → ℝ, IsRegPolyhedronMin A b V d c φ δ x →
        φ x = φ xStar ∧ ∀ y ∈ polyhedronOptSet A b V d c, φ x ≤ φ y) := by
  classical
  let f' := fderiv ℝ φ xStar
  let g : n → ℝ := fun j ↦ f' (Pi.single j (1 : ℝ))
  have hf' : f' = LinearMap.toContinuousLinearMap (dotProductBilin ℝ ℝ g) := by
    ext v
    have hv : v = ∑ j : n, v j • Pi.single j (1 : ℝ) := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv]
    simp only [map_sum, map_smul, smul_eq_mul, LinearMap.coe_toContinuousLinearMap',
      dotProductBilin_apply_apply, dotProduct, g]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hderiv : HasFDerivAt φ (LinearMap.toContinuousLinearMap (dotProductBilin ℝ ℝ g)) xStar :=
    hf' ▸ hdiff.hasFDerivAt
  exact exists_exactRegularization_polyhedron_of_convexOn_hasFDerivAt hxStar hmin hconv hderiv

/-- **Polyhedral exact regularization with bounded sublevel sets**: whenever
`polyhedronOptSet A b V d c` is nonempty and `φ` is globally convex, differentiable, and has
bounded sublevel sets on `polyhedronOptSet A b V d c`, there exist a `φ`-minimizer
`xStar ∈ polyhedronOptSet A b V d c` and a threshold `δBar > 0` witnessing exact regularization
for all `0 ≤ δ ≤ δBar`. -/
theorem exists_exactRegularization_polyhedron_of_bdd_sublevel
    {m n q : Type*} [Finite m] [Fintype n] [Finite q]
    {A : Matrix m n ℝ} {b : m → ℝ} {V : Matrix q n ℝ} {d : q → ℝ} {c : n → ℝ}
    {φ : (n → ℝ) → ℝ}
    (hne : (polyhedronOptSet A b V d c).Nonempty)
    (hconv : ConvexOn ℝ Set.univ φ) (hdiff : Differentiable ℝ φ)
    (hbdd : ∀ α : ℝ, Bornology.IsBounded {x ∈ polyhedronOptSet A b V d c | φ x ≤ α}) :
    ∃ xStar ∈ polyhedronOptSet A b V d c,
      (∀ y ∈ polyhedronOptSet A b V d c, φ xStar ≤ φ y) ∧
      ∃ δBar > 0, ∀ δ : ℝ, 0 ≤ δ → δ ≤ δBar →
        IsRegPolyhedronMin A b V d c φ δ xStar ∧
        (∀ x : n → ℝ, IsRegPolyhedronMin A b V d c φ δ x → x ∈ polyhedronOptSet A b V d c) ∧
        (0 < δ → ∀ x : n → ℝ, IsRegPolyhedronMin A b V d c φ δ x →
          φ x = φ xStar ∧ ∀ y ∈ polyhedronOptSet A b V d c, φ x ≤ φ y) := by
  obtain ⟨x₀, hx₀⟩ := hne
  let K : Set (n → ℝ) := {x ∈ polyhedronOptSet A b V d c | φ x ≤ φ x₀}
  have hK_closed : IsClosed K :=
    (isClosed_polyhedronOptSet A b V d c).inter (isClosed_le hdiff.continuous continuous_const)
  have hK_compact : IsCompact K := Metric.isCompact_of_isClosed_isBounded hK_closed (hbdd (φ x₀))
  obtain ⟨xStar, hxStar_mem, hxStar_min⟩ :=
    hK_compact.exists_isMinOn ⟨x₀, hx₀, le_rfl⟩ hdiff.continuous.continuousOn
  have hxStar_opt : xStar ∈ polyhedronOptSet A b V d c := hxStar_mem.1
  have hmin : ∀ y ∈ polyhedronOptSet A b V d c, φ xStar ≤ φ y := fun y hy ↦ by
    by_cases hy0 : φ y ≤ φ x₀
    · exact hxStar_min ⟨hy, hy0⟩
    · exact hxStar_mem.2.trans (le_of_not_ge hy0)
  exact ⟨xStar, hxStar_opt, hmin,
    exists_exactRegularization_polyhedron_of_convexOn_differentiableAt hxStar_opt hmin hconv
      (hdiff xStar)⟩

/-- **Polyhedral conic exact regularization**: specialization of
`exists_exactRegularization_polyhedron_of_bdd_sublevel` to conic constraints `V *ᵥ x ≤ 0` (`d = 0`),
i.e. `x ∈ polyhedralCone V`. -/
theorem exists_exactRegularization_polyhedralCone
    {m n q : Type*} [Finite m] [Fintype n] [Finite q]
    {A : Matrix m n ℝ} {b : m → ℝ} {V : Matrix q n ℝ} {c : n → ℝ}
    {φ : (n → ℝ) → ℝ}
    (hne : (polyhedronOptSet A b V 0 c).Nonempty)
    (hconv : ConvexOn ℝ Set.univ φ) (hdiff : Differentiable ℝ φ)
    (hbdd : ∀ α : ℝ, Bornology.IsBounded {x ∈ polyhedronOptSet A b V 0 c | φ x ≤ α}) :
    ∃ xStar ∈ polyhedronOptSet A b V 0 c,
      (∀ y ∈ polyhedronOptSet A b V 0 c, φ xStar ≤ φ y) ∧
      ∃ δBar > 0, ∀ δ : ℝ, 0 ≤ δ → δ ≤ δBar →
        IsRegPolyhedronMin A b V 0 c φ δ xStar ∧
        (∀ x : n → ℝ, IsRegPolyhedronMin A b V 0 c φ δ x → x ∈ polyhedronOptSet A b V 0 c) ∧
        (0 < δ → ∀ x : n → ℝ, IsRegPolyhedronMin A b V 0 c φ δ x →
          φ x = φ xStar ∧ ∀ y ∈ polyhedronOptSet A b V 0 c, φ x ≤ φ y) :=
  exists_exactRegularization_polyhedron_of_bdd_sublevel hne hconv hdiff hbdd

private lemma convexOn_vecL2NormSq {n : Type*} [Fintype n] :
    ConvexOn ℝ Set.univ (vecL2NormSq : (n → ℝ) → ℝ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  rw [vecL2NormSq_def, vecL2NormSq_def, vecL2NormSq_def]
  change ∑ j : n, (a * x j + b * y j) ^ 2 ≤ a * ∑ j : n, x j ^ 2 + b * ∑ j : n, y j ^ 2
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hdiff : a * x j ^ 2 + b * y j ^ 2 - (a * x j + b * y j) ^ 2 =
      a * b * (x j - y j) ^ 2 := by
    calc
      a * x j ^ 2 + b * y j ^ 2 - (a * x j + b * y j) ^ 2
        = (a + b) * (a * x j ^ 2 + b * y j ^ 2) - (a * x j + b * y j) ^ 2 := by
            rw [hab, one_mul]
      _ = a * b * (x j - y j) ^ 2 := by ring
  nlinarith [mul_nonneg ha hb, sq_nonneg (x j - y j)]

private lemma differentiable_vecL2NormSq {n : Type*} [Fintype n] :
    Differentiable ℝ (vecL2NormSq : (n → ℝ) → ℝ) := fun x ↦ by
  have hfun : (vecL2NormSq : (n → ℝ) → ℝ) = fun y : n → ℝ ↦ ∑ j : n, (y j) ^ 2 :=
    funext vecL2NormSq_def
  rw [hfun]
  exact DifferentiableAt.fun_sum fun j _ ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) j).differentiableAt).pow 2

private lemma isBounded_sublevel_mul_vecL2NormSq {n : Type*} [Fintype n]
    {S : Set (n → ℝ)} {r : ℝ} (hr : 0 < r) (α : ℝ) :
    Bornology.IsBounded {x ∈ S | r * vecL2NormSq x ≤ α} := by
  let R : ℝ := Real.sqrt (max α 0 / r)
  refine (Metric.isBounded_closedBall (x := (0 : n → ℝ)) (r := R)).subset fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro j
  have hsq : (x j) ^ 2 ≤ vecL2NormSq x := by
    rw [vecL2NormSq_def]
    exact Finset.single_le_sum (fun k _ ↦ sq_nonneg (x k)) (Finset.mem_univ j)
  have hle : (x j) ^ 2 ≤ max α 0 / r := by
    have h1 : vecL2NormSq x ≤ α / r := (le_div_iff₀' hr).mpr hx.2
    exact hsq.trans (h1.trans (div_le_div_of_nonneg_right (le_max_left α 0) hr.le))
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hle

private lemma vecL2NormSq_midpoint {n : Type*} [Fintype n] (x y : n → ℝ) :
    vecL2NormSq ((1 / 2 : ℝ) • (x + y)) =
      (1 / 2 : ℝ) * vecL2NormSq x + (1 / 2 : ℝ) * vecL2NormSq y -
        (1 / 4 : ℝ) * vecL2NormSq (x - y) := by
  simp only [vecL2NormSq_def, Pi.smul_apply, Pi.add_apply, Pi.sub_apply,
    smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- **Quadratic polyhedral conic exact regularization**: specialization of
`exists_exactRegularization_polyhedralCone` to `φ(x) = r * vecL2NormSq x` (`r > 0`),
additionally guaranteeing uniqueness of the regularized minimizer for every `0 < δ ≤ δBar`. -/
theorem exists_exactRegularization_polyhedralCone_vecL2NormSq
    {m n q : Type*} [Finite m] [Fintype n] [Finite q]
    {A : Matrix m n ℝ} {b : m → ℝ} {V : Matrix q n ℝ} {c : n → ℝ}
    {r : ℝ} (hr : 0 < r) (hne : (polyhedronOptSet A b V 0 c).Nonempty) :
    let φ : (n → ℝ) → ℝ := fun x ↦ r * vecL2NormSq x
    ∃ xStar ∈ polyhedronOptSet A b V 0 c,
      (∀ y ∈ polyhedronOptSet A b V 0 c, φ xStar ≤ φ y) ∧
      ∃ δBar > 0, ∀ δ : ℝ, 0 ≤ δ → δ ≤ δBar →
        IsRegPolyhedronMin A b V 0 c φ δ xStar ∧
        (∀ x : n → ℝ, IsRegPolyhedronMin A b V 0 c φ δ x → x ∈ polyhedronOptSet A b V 0 c) ∧
        (0 < δ → (∃! x : n → ℝ, IsRegPolyhedronMin A b V 0 c φ δ x) ∧
          ∀ x : n → ℝ, IsRegPolyhedronMin A b V 0 c φ δ x →
            φ x = φ xStar ∧ ∀ y ∈ polyhedronOptSet A b V 0 c, φ x ≤ φ y) := by
  intro φ
  have hconv : ConvexOn ℝ Set.univ φ := convexOn_vecL2NormSq.smul hr.le
  have hdiff : Differentiable ℝ φ := differentiable_vecL2NormSq.const_mul r
  have hbdd : ∀ α : ℝ, Bornology.IsBounded {x ∈ polyhedronOptSet A b V 0 c | φ x ≤ α} :=
    fun α ↦ isBounded_sublevel_mul_vecL2NormSq hr α
  obtain ⟨xStar, hxStar, hmin, δBar, hδBar, hmain⟩ :=
    exists_exactRegularization_polyhedralCone hne hconv hdiff hbdd
  refine ⟨xStar, hxStar, hmin, δBar, hδBar, fun δ hδ0 hδle ↦ ?_⟩
  obtain ⟨hreg, hsub, hpos⟩ := hmain δ hδ0 hδle
  refine ⟨hreg, hsub, fun hδpos ↦ ⟨⟨xStar, hreg, fun x hx ↦ ?_⟩, hpos hδpos⟩⟩
  have hconvP : Convex ℝ (polyhedronSet A b V 0) := convex_polyhedronSet A b V 0
  let mid : n → ℝ := (1 / 2 : ℝ) • (x + xStar)
  have hmidP : mid ∈ polyhedronSet A b V 0 := by
    have hcomb : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • xStar = mid := by simp [mid, smul_add]
    rw [← hcomb]
    exact hconvP hx.mem_polyhedronSet hxStar.1 (by positivity) (by positivity) (by norm_num)
  have h1 := hx.le_obj hmidP
  have h2 := hreg.le_obj hmidP
  have hpara : vecL2NormSq mid =
      (1 / 2 : ℝ) * vecL2NormSq x + (1 / 2 : ℝ) * vecL2NormSq xStar -
        (1 / 4 : ℝ) * vecL2NormSq (x - xStar) :=
    vecL2NormSq_midpoint x xStar
  have hdot : c ⬝ᵥ mid = (1 / 2 : ℝ) * (c ⬝ᵥ x) + (1 / 2 : ℝ) * (c ⬝ᵥ xStar) := by
    simp only [mid, dotProduct_smul, dotProduct_add, smul_eq_mul]; ring
  have hobj_mid : c ⬝ᵥ mid + (δ / 2) * φ mid =
      (1 / 2 : ℝ) * (c ⬝ᵥ x + (δ / 2) * φ x) + (1 / 2 : ℝ) * (c ⬝ᵥ xStar + (δ / 2) * φ xStar) -
        ((δ / 2) * (r / 4)) * vecL2NormSq (x - xStar) := by
    dsimp only [φ]
    rw [hdot, hpara]
    ring
  have hzero : vecL2NormSq (x - xStar) = 0 := by
    have hcoef : 0 < (δ / 2) * (r / 4) := by positivity
    have hnonneg := vecL2NormSq_nonneg (x - xStar)
    nlinarith
  exact sub_eq_zero.mp (vecL2NormSq_eq_zero_iff.mp hzero)

end PolyhedronExactRegularization

/-! ### Exact Tikhonov regularization of Basis Pursuit -/

section BasisPursuit

section BasisPursuitDefs

variable {m n : Type*} [Fintype n]

/-- Optimality predicate for Basis Pursuit: `x` satisfies `A *ᵥ x = b` and minimizes
`vecL1Norm` over `{y | A *ᵥ y = b}`. -/
def IsBasisPursuitMin (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) : Prop :=
  A *ᵥ x = b ∧ ∀ y : n → ℝ, A *ᵥ y = b → vecL1Norm x ≤ vecL1Norm y

/-- Definitional equality for `LinearProgramming.IsBasisPursuitMin`. -/
lemma isBasisPursuitMin_def (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) :
    IsBasisPursuitMin A b x =
      (A *ᵥ x = b ∧ ∀ y : n → ℝ, A *ᵥ y = b → vecL1Norm x ≤ vecL1Norm y) := rfl

/-- Characterization of `LinearProgramming.IsBasisPursuitMin`. -/
@[simp, grind =] lemma isBasisPursuitMin_iff {A : Matrix m n ℝ} {b : m → ℝ} {x : n → ℝ} :
    IsBasisPursuitMin A b x ↔
      A *ᵥ x = b ∧ ∀ y : n → ℝ, A *ᵥ y = b → vecL1Norm x ≤ vecL1Norm y := Iff.rfl

/-- A Basis Pursuit minimizer satisfies `A *ᵥ x = b`. -/
lemma IsBasisPursuitMin.mulVec_eq {A : Matrix m n ℝ} {b : m → ℝ} {x : n → ℝ}
    (hx : IsBasisPursuitMin A b x) : A *ᵥ x = b := hx.1

/-- A Basis Pursuit minimizer minimizes `vecL1Norm` over `{y | A *ᵥ y = b}`. -/
lemma IsBasisPursuitMin.vecL1Norm_le {A : Matrix m n ℝ} {b : m → ℝ} {x : n → ℝ}
    (hx : IsBasisPursuitMin A b x) {y : n → ℝ} (hy : A *ᵥ y = b) :
    vecL1Norm x ≤ vecL1Norm y := hx.2 y hy

/-- Optimality predicate for `δ`-Tikhonov-regularized Basis Pursuit: `x` satisfies `A *ᵥ x = b`
and minimizes `y ↦ vecL1Norm y + (δ / 2) * vecL2NormSq y` over `{y | A *ᵥ y = b}`.
-/
def IsRegBasisPursuitMin (A : Matrix m n ℝ) (b : m → ℝ) (δ : ℝ) (x : n → ℝ) : Prop :=
  A *ᵥ x = b ∧
    ∀ y : n → ℝ, A *ᵥ y = b →
      vecL1Norm x + (δ / 2) * vecL2NormSq x ≤
        vecL1Norm y + (δ / 2) * vecL2NormSq y

/-- Definitional equality for `LinearProgramming.IsRegBasisPursuitMin`. -/
lemma isRegBasisPursuitMin_def (A : Matrix m n ℝ) (b : m → ℝ) (δ : ℝ) (x : n → ℝ) :
    IsRegBasisPursuitMin A b δ x =
      (A *ᵥ x = b ∧
        ∀ y : n → ℝ, A *ᵥ y = b →
          vecL1Norm x + (δ / 2) * vecL2NormSq x ≤
            vecL1Norm y + (δ / 2) * vecL2NormSq y) := rfl

/-- Characterization of `LinearProgramming.IsRegBasisPursuitMin`. -/
@[simp, grind =] lemma isRegBasisPursuitMin_iff {A : Matrix m n ℝ} {b : m → ℝ} {δ : ℝ}
    {x : n → ℝ} :
    IsRegBasisPursuitMin A b δ x ↔
      A *ᵥ x = b ∧
        ∀ y : n → ℝ, A *ᵥ y = b →
          vecL1Norm x + (δ / 2) * vecL2NormSq x ≤
            vecL1Norm y + (δ / 2) * vecL2NormSq y := Iff.rfl

/-- A regularized Basis Pursuit minimizer satisfies `A *ᵥ x = b`. -/
lemma IsRegBasisPursuitMin.mulVec_eq {A : Matrix m n ℝ} {b : m → ℝ} {δ : ℝ} {x : n → ℝ}
    (hx : IsRegBasisPursuitMin A b δ x) : A *ᵥ x = b := hx.1

/-- Objective inequality satisfied by a regularized Basis Pursuit minimizer. -/
lemma IsRegBasisPursuitMin.le_obj {A : Matrix m n ℝ} {b : m → ℝ} {δ : ℝ} {x : n → ℝ}
    (hx : IsRegBasisPursuitMin A b δ x) {y : n → ℝ} (hy : A *ᵥ y = b) :
    vecL1Norm x + (δ / 2) * vecL2NormSq x ≤
      vecL1Norm y + (δ / 2) * vecL2NormSq y := hx.2 y hy

/-- At `δ = 0`, `IsRegBasisPursuitMin` coincides with `IsBasisPursuitMin`. -/
lemma isRegBasisPursuitMin_zero_iff {A : Matrix m n ℝ} {b : m → ℝ} {x : n → ℝ} :
    IsRegBasisPursuitMin A b 0 x ↔ IsBasisPursuitMin A b x := by
  simp [isRegBasisPursuitMin_iff, isBasisPursuitMin_iff]

/-- Every regularized Basis Pursuit minimizer for `δ > 0` is unique. -/
theorem IsRegBasisPursuitMin.eq_of_pos {A : Matrix m n ℝ} {b : m → ℝ} {δ : ℝ} (hδ : 0 < δ)
    {x₁ x₂ : n → ℝ} (h₁ : IsRegBasisPursuitMin A b δ x₁) (h₂ : IsRegBasisPursuitMin A b δ x₂) :
    x₁ = x₂ := by
  let mid : n → ℝ := (1 / 2 : ℝ) • (x₁ + x₂)
  have hmid : A *ᵥ mid = b := by
    rw [Matrix.mulVec_smul, Matrix.mulVec_add, h₁.mulVec_eq, h₂.mulVec_eq, ← two_smul ℝ b,
      smul_smul]
    norm_num
  have h1 := h₁.le_obj hmid
  have h2 := h₂.le_obj hmid
  have hl1 : vecL1Norm mid ≤
      (1 / 2 : ℝ) * vecL1Norm x₁ + (1 / 2 : ℝ) * vecL1Norm x₂ := by
    calc
      vecL1Norm mid
        = |(1 / 2 : ℝ)| * vecL1Norm (x₁ + x₂) := vecL1Norm_smul (1 / 2) (x₁ + x₂)
      _ = (1 / 2 : ℝ) * vecL1Norm (x₁ + x₂) := by norm_num
      _ ≤ (1 / 2 : ℝ) * (vecL1Norm x₁ + vecL1Norm x₂) :=
          mul_le_mul_of_nonneg_left (vecL1Norm_add_le x₁ x₂) (by norm_num)
      _ = (1 / 2 : ℝ) * vecL1Norm x₁ + (1 / 2 : ℝ) * vecL1Norm x₂ := by ring
  have hl2 := vecL2NormSq_midpoint x₁ x₂
  have hzero : vecL2NormSq (x₁ - x₂) = 0 := by
    have hnonneg := vecL2NormSq_nonneg (x₁ - x₂)
    nlinarith
  exact sub_eq_zero.mp (vecL2NormSq_eq_zero_iff.mp hzero)

end BasisPursuitDefs

section EpigraphFormulation

/-- Epigraph equality constraint matrix `[A 0]` on `(x, t) : n ⊕ n → ℝ`. -/
def bpEpigraphMatrix {m n : Type*} (A : Matrix m n ℝ) : Matrix m (n ⊕ n) ℝ :=
  Matrix.of fun i k ↦ Sum.elim (A i) 0 k

/-- Definitional equality for `LinearProgramming.bpEpigraphMatrix`. -/
lemma bpEpigraphMatrix_def {m n : Type*} (A : Matrix m n ℝ) :
    bpEpigraphMatrix A = Matrix.of fun i k ↦ Sum.elim (A i) 0 k := rfl

/-- Evaluation of `bpEpigraphMatrix A *ᵥ z`. -/
@[simp, grind =] lemma bpEpigraphMatrix_mulVec {m n : Type*} [Fintype n] (A : Matrix m n ℝ)
    (z : n ⊕ n → ℝ) :
    bpEpigraphMatrix A *ᵥ z = A *ᵥ (z ∘ Sum.inl) := by
  ext i
  simp [bpEpigraphMatrix_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

/-- Epigraph polyhedral cone matrix cutting out `-t ≤ x ≤ t` on `(x, t) : n ⊕ n → ℝ`. -/
noncomputable def bpEpigraphConeMatrix (n : Type*) : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  let _ := Classical.decEq n
  Matrix.of fun r k ↦
    match r, k with
    | .inl j, .inl j' => if j = j' then -1 else 0
    | .inl j, .inr j' => if j = j' then -1 else 0
    | .inr j, .inl j' => if j = j' then 1 else 0
    | .inr j, .inr j' => if j = j' then -1 else 0

/-- Definitional equality for `LinearProgramming.bpEpigraphConeMatrix`. -/
lemma bpEpigraphConeMatrix_def (n : Type*) :
    bpEpigraphConeMatrix n =
      let _ := Classical.decEq n
      Matrix.of fun r k ↦
        match r, k with
        | .inl j, .inl j' => if j = j' then -1 else 0
        | .inl j, .inr j' => if j = j' then -1 else 0
        | .inr j, .inl j' => if j = j' then 1 else 0
        | .inr j, .inr j' => if j = j' then -1 else 0 := rfl

/-- Characterization of `polyhedralCone (bpEpigraphConeMatrix n)` as `-t ≤ x ∧ x ≤ t`. -/
@[grind =] lemma mem_polyhedralCone_bpEpigraphConeMatrix_iff {n : Type*} [Fintype n]
    {z : n ⊕ n → ℝ} :
    z ∈ polyhedralCone (bpEpigraphConeMatrix n) ↔
      ∀ j : n, -z (.inr j) ≤ z (.inl j) ∧ z (.inl j) ≤ z (.inr j) := by
  classical
  rw [mem_polyhedralCone_iff, Pi.le_def, Sum.forall]
  simp only [Pi.zero_apply]
  have h1 : (∀ j : n, (bpEpigraphConeMatrix n *ᵥ z) (.inl j) ≤ 0) ↔
      ∀ j : n, -z (.inr j) ≤ z (.inl j) := forall_congr' fun j ↦ by
    simp only [bpEpigraphConeMatrix_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.of_apply, ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    constructor <;> intro h <;> linarith
  have h2 : (∀ j : n, (bpEpigraphConeMatrix n *ᵥ z) (.inr j) ≤ 0) ↔
      ∀ j : n, z (.inl j) ≤ z (.inr j) := forall_congr' fun j ↦ by
    simp only [bpEpigraphConeMatrix_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.of_apply, ite_mul, one_mul, zero_mul, neg_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    constructor <;> intro h <;> linarith
  rw [h1, h2, forall_and]

/-- Epigraph linear cost vector `(0, 1)` on `(x, t) : n ⊕ n → ℝ`. -/
def bpEpigraphCost (n : Type*) : n ⊕ n → ℝ :=
  Sum.elim (0 : n → ℝ) (fun _ ↦ 1)

/-- Definitional equality for `LinearProgramming.bpEpigraphCost`. -/
lemma bpEpigraphCost_def (n : Type*) :
    bpEpigraphCost n = Sum.elim (0 : n → ℝ) (fun _ ↦ 1) := rfl

/-- Evaluation of `bpEpigraphCost n ⬝ᵥ z`. -/
@[simp, grind =] lemma bpEpigraphCost_dotProduct {n : Type*} [Fintype n] (z : n ⊕ n → ℝ) :
    bpEpigraphCost n ⬝ᵥ z = ∑ j : n, z (.inr j) := by
  simp [bpEpigraphCost_def, dotProduct, Fintype.sum_sum_type]

private lemma vecL2NormSq_le_of_abs_le {n : Type*} [Fintype n] {x t : n → ℝ}
    (ht : ∀ i : n, |x i| ≤ t i) : vecL2NormSq x ≤ vecL2NormSq t := by
  rw [vecL2NormSq_def, vecL2NormSq_def]
  exact Finset.sum_le_sum fun i _ ↦
    (sq_abs (x i)).symm.le.trans (pow_le_pow_left₀ (abs_nonneg (x i)) (ht i) 2)

/-- **Epigraph inequality for regularized Basis Pursuit**: for `δ ≥ 0` and any `x t : n → ℝ`
satisfying `-t i ≤ x i ≤ t i`,
`vecL1Norm x + (δ / 4) * vecL2NormSq x ≤ (∑ i, t i) + (δ / 4) * vecL2NormSq t`,
with equality at `t = fun i ↦ |x i|`. -/
theorem vecL1Norm_add_vecL2NormSq_le_epigraph {n : Type*} [Fintype n] {δ : ℝ} (hδ : 0 ≤ δ)
    {x t : n → ℝ} (ht : ∀ i : n, -t i ≤ x i ∧ x i ≤ t i) :
    vecL1Norm x + (δ / 4) * vecL2NormSq x ≤
      (∑ i : n, t i) + (δ / 4) * vecL2NormSq t := by
  have habs : ∀ i : n, |x i| ≤ t i := fun i ↦ abs_le.mpr (ht i)
  have hl1 : vecL1Norm x ≤ ∑ i : n, t i := by
    rw [vecL1Norm_def]; exact Finset.sum_le_sum fun i _ ↦ habs i
  have hl2 := vecL2NormSq_le_of_abs_le habs
  have hδ4 : 0 ≤ δ / 4 := by linarith
  nlinarith

/-- Exact equality in the epigraph objective at `t = fun i ↦ |x i|`. -/
theorem vecL1Norm_add_vecL2NormSq_epigraph_abs {n : Type*} [Fintype n] (δ : ℝ) (x : n → ℝ) :
    (∑ i : n, |x i|) + (δ / 4) * vecL2NormSq (fun i ↦ |x i|) =
      vecL1Norm x + (δ / 4) * vecL2NormSq x := by
  rw [vecL1Norm_def, vecL2NormSq_def, vecL2NormSq_def]
  simp_rw [sq_abs]

private lemma epigraph_abs_eq_of_le {n : Type*} [Fintype n] {δ : ℝ} (hδ : 0 ≤ δ)
    {x t : n → ℝ} (ht : ∀ i : n, -t i ≤ x i ∧ x i ≤ t i)
    (hle : (∑ i : n, t i) + (δ / 4) * vecL2NormSq t ≤
      vecL1Norm x + (δ / 4) * vecL2NormSq x) :
    t = fun i ↦ |x i| := by
  have habs : ∀ i : n, |x i| ≤ t i := fun i ↦ abs_le.mpr (ht i)
  have hl2 := vecL2NormSq_le_of_abs_le habs
  have hsum_le : ∑ i : n, t i ≤ ∑ i : n, |x i| := by
    rw [← vecL1Norm_def]
    linarith [mul_le_mul_of_nonneg_left hl2 (show 0 ≤ δ / 4 by linarith)]
  have hdiff0 : ∑ i : n, (t i - |x i|) = 0 := by
    rw [Finset.sum_sub_distrib]
    exact le_antisymm (sub_nonpos.mpr hsum_le)
      (sub_nonneg.mpr (Finset.sum_le_sum fun i _ ↦ habs i))
  have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sub_nonneg.mpr (habs i)).mp hdiff0
  ext i; exact sub_eq_zero.mp (hterm0 i (Finset.mem_univ i))

private lemma bpEpigraph_obj_eq {n : Type*} [Fintype n] (δ : ℝ) (z : n ⊕ n → ℝ) :
    bpEpigraphCost n ⬝ᵥ z + (2 * δ / 2) * ((1 / 4 : ℝ) * vecL2NormSq z) =
      (∑ j : n, z (.inr j)) + (δ / 4) * vecL2NormSq (z ∘ Sum.inl) +
        (δ / 4) * vecL2NormSq (z ∘ Sum.inr) := by
  have hz : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := by ext (j | j) <;> rfl
  have hsq : vecL2NormSq z =
      vecL2NormSq (z ∘ Sum.inl) + vecL2NormSq (z ∘ Sum.inr) := by
    conv_lhs => rw [hz]
    simp only [vecL2NormSq_def, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Function.comp_apply]
  rw [bpEpigraphCost_dotProduct, hsq]; ring

private lemma bpEpigraph_obj_abs {n : Type*} [Fintype n] (δ : ℝ) (y : n → ℝ) :
    bpEpigraphCost n ⬝ᵥ Sum.elim y (fun j ↦ |y j|) +
        (2 * δ / 2) * ((1 / 4 : ℝ) * vecL2NormSq (Sum.elim y (fun j ↦ |y j|))) =
      vecL1Norm y + (δ / 2) * vecL2NormSq y := by
  rw [bpEpigraph_obj_eq]
  have h1 : (Sum.elim y (fun j ↦ |y j|)) ∘ Sum.inl = y := rfl
  have h2 : vecL2NormSq ((Sum.elim y (fun j ↦ |y j|)) ∘ Sum.inr) =
      vecL2NormSq y := by simp [vecL2NormSq_def, sq_abs]
  have hsum : ∑ j : n, Sum.elim y (fun j ↦ |y j|) (Sum.inr j) = vecL1Norm y := by
    simp [vecL1Norm_def]
  rw [h1, h2, hsum]; ring

private lemma bpEpigraph_mem_abs {m n : Type*} [Fintype n] {A : Matrix m n ℝ} {b : m → ℝ}
    {y : n → ℝ} (hy : A *ᵥ y = b) :
    Sum.elim y (fun j ↦ |y j|) ∈
      polyhedronSet (bpEpigraphMatrix A) b (bpEpigraphConeMatrix n) 0 := by
  rw [mem_polyhedronSet_iff]; refine ⟨by simpa using hy, ?_⟩
  change Sum.elim y (fun j ↦ |y j|) ∈ polyhedralCone (bpEpigraphConeMatrix n)
  rw [mem_polyhedralCone_bpEpigraphConeMatrix_iff]
  exact fun j ↦ ⟨neg_abs_le (y j), le_abs_self (y j)⟩

/-- **Equivalence between the epigraph conic program and regularized Basis Pursuit**: for `δ ≥ 0`,
`z : n ⊕ n → ℝ` minimizes `bpEpigraphCost n ⬝ᵥ z + ((2 * δ) / 2) * ((1 / 4) * vecL2NormSq z)` over
`polyhedronSet (bpEpigraphMatrix A) b (bpEpigraphConeMatrix n) 0` if and only if `z ∘ Sum.inl`
solves `IsRegBasisPursuitMin A b δ` and `z ∘ Sum.inr = fun j ↦ |z (.inl j)|`. -/
theorem isRegPolyhedronMin_epigraph_iff {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (z : n ⊕ n → ℝ) :
    IsRegPolyhedronMin (bpEpigraphMatrix A) b (bpEpigraphConeMatrix n) 0
        (bpEpigraphCost n) (fun w ↦ (1 / 4 : ℝ) * vecL2NormSq w) (2 * δ) z ↔
      IsRegBasisPursuitMin A b δ (z ∘ Sum.inl) ∧ (z ∘ Sum.inr) = fun j ↦ |z (.inl j)| := by
  let x : n → ℝ := z ∘ Sum.inl
  let t : n → ℝ := z ∘ Sum.inr
  constructor
  · intro hz
    have hfeas := mem_polyhedronSet_iff.mp hz.mem_polyhedronSet
    have hAx : A *ᵥ x = b := by simpa [x] using hfeas.1
    have ht : ∀ j : n, -t j ≤ x j ∧ x j ≤ t j :=
      mem_polyhedralCone_bpEpigraphConeMatrix_iff.mp hfeas.2
    have hcomp_abs := hz.le_obj (bpEpigraph_mem_abs hAx)
    rw [bpEpigraph_obj_eq, bpEpigraph_obj_abs] at hcomp_abs
    change (∑ j : n, t j) + (δ / 4) * vecL2NormSq x +
        (δ / 4) * vecL2NormSq t ≤
      vecL1Norm x + (δ / 2) * vecL2NormSq x at hcomp_abs
    have hle_t : (∑ j : n, t j) + (δ / 4) * vecL2NormSq t ≤
        vecL1Norm x + (δ / 4) * vecL2NormSq x := by
      linarith [vecL1Norm_add_vecL2NormSq_le_epigraph hδ ht]
    have ht_abs : t = fun j ↦ |x j| := epigraph_abs_eq_of_le hδ ht hle_t
    have hz_eq : z = Sum.elim x (fun j ↦ |x j|) := by
      ext (j | j); · rfl
      · exact congrFun ht_abs j
    have hobj_x :
        bpEpigraphCost n ⬝ᵥ z + (2 * δ / 2) * ((1 / 4 : ℝ) * vecL2NormSq z) =
          vecL1Norm x + (δ / 2) * vecL2NormSq x := by
      rw [hz_eq, bpEpigraph_obj_abs]
    refine ⟨⟨hAx, fun y hy ↦ ?_⟩, ht_abs⟩
    have hcomp_y := hz.le_obj (bpEpigraph_mem_abs hy)
    rwa [hobj_x, bpEpigraph_obj_abs] at hcomp_y
  · rintro ⟨hx, ht_abs⟩
    rw [isRegPolyhedronMin_iff, mem_polyhedronSet_iff]
    have hz_eq : z = Sum.elim x (fun j ↦ |x j|) := by
      ext (j | j); · rfl
      · exact congrFun ht_abs j
    refine ⟨⟨by simpa [x] using hx.mulVec_eq, ?_⟩, fun w hw ↦ ?_⟩
    · change z ∈ polyhedralCone (bpEpigraphConeMatrix n)
      rw [mem_polyhedralCone_bpEpigraphConeMatrix_iff]
      intro j
      have hj : z (.inr j) = |x j| := congrFun ht_abs j
      rw [hj]
      exact ⟨neg_abs_le (x j), le_abs_self (x j)⟩
    · have hw_feas := mem_polyhedronSet_iff.mp hw
      have hAw : A *ᵥ (w ∘ Sum.inl) = b := by simpa using hw_feas.1
      have htw : ∀ j : n, -(w (.inr j)) ≤ w (.inl j) ∧ w (.inl j) ≤ w (.inr j) :=
        mem_polyhedralCone_bpEpigraphConeMatrix_iff.mp hw_feas.2
      have hobj_z_eq :
          bpEpigraphCost n ⬝ᵥ z + (2 * δ / 2) * ((1 / 4 : ℝ) * vecL2NormSq z) =
            vecL1Norm x + (δ / 2) * vecL2NormSq x := by
        rw [hz_eq, bpEpigraph_obj_abs]
      have hepi : vecL1Norm (w ∘ Sum.inl) + (δ / 4) * vecL2NormSq (w ∘ Sum.inl) ≤
          (∑ j : n, w (.inr j)) + (δ / 4) * vecL2NormSq (w ∘ Sum.inr) :=
        vecL1Norm_add_vecL2NormSq_le_epigraph hδ htw
      have hbp := hx.le_obj hAw
      rw [hobj_z_eq, bpEpigraph_obj_eq]
      linarith

end EpigraphFormulation

section BasisPursuitExactRegularization

private lemma bpEpigraph_polyhedronOptSet_nonempty {m n : Type*} [Finite m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} (hfeas : ∃ x : n → ℝ, A *ᵥ x = b) :
    (polyhedronOptSet (bpEpigraphMatrix A) b (bpEpigraphConeMatrix n) 0
      (bpEpigraphCost n)).Nonempty := by
  obtain ⟨x₀, hx₀⟩ := hfeas
  have hbdd : BddBelow ((bpEpigraphCost n ⬝ᵥ ·) ''
      polyhedronSet (bpEpigraphMatrix A) b (bpEpigraphConeMatrix n) 0) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    change 0 ≤ bpEpigraphCost n ⬝ᵥ z
    rw [bpEpigraphCost_dotProduct]
    have hcone := mem_polyhedralCone_bpEpigraphConeMatrix_iff.mp (mem_polyhedronSet_iff.mp hz).2
    exact Finset.sum_nonneg fun j _ ↦ (abs_nonneg (z (.inl j))).trans (abs_le.mpr (hcone j))
  exact exists_mem_polyhedronOptSet_of_bddBelow ⟨_, bpEpigraph_mem_abs hx₀⟩ hbdd

/-- **Existence of a Basis Pursuit minimizer**: whenever `A *ᵥ x = b` is feasible, there exists a
vector attaining the minimum `vecL1Norm`. -/
theorem exists_isBasisPursuitMin_of_feasible {m n : Type*} [Finite m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (hfeas : ∃ x : n → ℝ, A *ᵥ x = b) :
    ∃ x : n → ℝ, IsBasisPursuitMin A b x := by
  obtain ⟨zStar, hzStar⟩ := bpEpigraph_polyhedronOptSet_nonempty hfeas
  have hreg : IsRegPolyhedronMin (bpEpigraphMatrix A) b (bpEpigraphConeMatrix n) 0
      (bpEpigraphCost n) (fun w ↦ (1 / 4 : ℝ) * vecL2NormSq w) (2 * 0) zStar := by
    rw [mul_zero, isRegPolyhedronMin_zero_iff]
    exact hzStar
  exact ⟨zStar ∘ Sum.inl,
    isRegBasisPursuitMin_zero_iff.mp ((isRegPolyhedronMin_epigraph_iff le_rfl zStar).mp hreg).1⟩

/-- **Exact Tikhonov regularization of Basis Pursuit**: whenever `A *ᵥ x = b` is feasible, there
exists `δBar > 0` such that for all `0 ≤ δ ≤ δBar`:
1. every minimizer of regularized Basis Pursuit `‖x‖₁ + (δ / 2) ‖x‖₂²` subject to `A *ᵥ x = b`
   is a minimizer of unregularized Basis Pursuit;
2. for every `0 < δ ≤ δBar`, there exists a unique regularized Basis Pursuit minimizer, and it
   minimizes `vecL2NormSq` over all unregularized Basis Pursuit solutions. -/
theorem exists_exactRegularization_basisPursuit {m n : Type*} [Finite m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (hfeas : ∃ x : n → ℝ, A *ᵥ x = b) :
    ∃ δBar > 0, ∀ δ : ℝ, 0 ≤ δ → δ ≤ δBar →
      (∀ x : n → ℝ, IsRegBasisPursuitMin A b δ x → IsBasisPursuitMin A b x) ∧
      (0 < δ → (∃! x : n → ℝ, IsRegBasisPursuitMin A b δ x) ∧
        ∀ x : n → ℝ, IsRegBasisPursuitMin A b δ x →
          ∀ y : n → ℝ, IsBasisPursuitMin A b y →
            vecL2NormSq x ≤ vecL2NormSq y) := by
  obtain ⟨zStar, -, -, δEpi, hδEpi, hmain⟩ :=
    exists_exactRegularization_polyhedralCone_vecL2NormSq (r := (1 / 4 : ℝ)) (by norm_num)
      (bpEpigraph_polyhedronOptSet_nonempty hfeas)
  refine ⟨δEpi / 2, by positivity, fun δ hδ0 hδle ↦ ?_⟩
  obtain ⟨hregStar, hsubOpt, -⟩ := hmain (2 * δ) (by linarith) (by linarith)
  have hpart1 : ∀ x : n → ℝ, IsRegBasisPursuitMin A b δ x → IsBasisPursuitMin A b x := by
    intro x hx
    let zx : n ⊕ n → ℝ := Sum.elim x (fun j ↦ |x j|)
    have hzx_reg : IsRegPolyhedronMin (bpEpigraphMatrix A) b (bpEpigraphConeMatrix n) 0
        (bpEpigraphCost n) (fun w ↦ (1 / 4 : ℝ) * vecL2NormSq w) (2 * δ) zx :=
      (isRegPolyhedronMin_epigraph_iff hδ0 zx).mpr ⟨hx, rfl⟩
    have hzx_zero : IsRegPolyhedronMin (bpEpigraphMatrix A) b (bpEpigraphConeMatrix n) 0
        (bpEpigraphCost n) (fun w ↦ (1 / 4 : ℝ) * vecL2NormSq w) (2 * 0) zx := by
      rw [mul_zero, isRegPolyhedronMin_zero_iff]
      exact hsubOpt zx hzx_reg
    exact isRegBasisPursuitMin_zero_iff.mp
      ((isRegPolyhedronMin_epigraph_iff le_rfl zx).mp hzx_zero).1
  refine ⟨hpart1, fun hδpos ↦ ?_⟩
  have hxStar_reg : IsRegBasisPursuitMin A b δ (zStar ∘ Sum.inl) :=
    ((isRegPolyhedronMin_epigraph_iff hδ0 zStar).mp hregStar).1
  refine ⟨⟨zStar ∘ Sum.inl, hxStar_reg, fun x hx ↦ hx.eq_of_pos hδpos hxStar_reg⟩,
    fun x hx y hy ↦ ?_⟩
  have hx_bp : IsBasisPursuitMin A b x := hpart1 x hx
  have hl1_eq : vecL1Norm x = vecL1Norm y :=
    le_antisymm (hx_bp.vecL1Norm_le hy.mulVec_eq) (hy.vecL1Norm_le hx_bp.mulVec_eq)
  have hobj := hx.le_obj hy.mulVec_eq
  rw [hl1_eq] at hobj
  have hhalf_pos : 0 < δ / 2 := by linarith
  nlinarith

end BasisPursuitExactRegularization

end BasisPursuit

/-! ### Concrete non-vacuity and sharpness witnesses -/

section Witnesses

private lemma mem_simplex_polyhedron_fin2 {x : Fin 2 → ℝ} (hsum : x 0 + x 1 = 1)
    (hx0 : 0 ≤ x 0) (hx1 : 0 ≤ x 1) :
    x ∈ polyhedronSet (Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ (1 : ℝ)) (fun _ ↦ 1)
      (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 := by
  rw [mem_polyhedronSet_iff]
  refine ⟨funext fun i ↦ ?_, fun k ↦ ?_⟩
  · fin_cases i; simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hsum
  · fin_cases k <;>
      simp [Matrix.mulVec, dotProduct, Matrix.one_apply, hx0, hx1]

/-- Positive `Fin 2` witness for `polyhedronSet`. -/
theorem exists_mem_polyhedronSet_fin2 :
    ∃ x : Fin 2 → ℝ,
      x ∈ polyhedronSet (Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ (1 : ℝ)) (fun _ ↦ 1)
        (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 :=
  ⟨![1 / 2, 1 / 2], mem_simplex_polyhedron_fin2 (by norm_num) (by norm_num) (by norm_num)⟩

/-- Negative `Fin 2` witness for `polyhedronSet`. -/
theorem exists_notMem_polyhedronSet_fin2 :
    ∃ x : Fin 2 → ℝ,
      x ∉ polyhedronSet (Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ (1 : ℝ)) (fun _ ↦ 1)
        (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 := by
  refine ⟨![2, -1], fun h ↦ ?_⟩
  have hk := (mem_polyhedronSet_iff.mp h).2 1
  norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hk

/-- Positive `Fin 2` witness for `polyhedralCone`. -/
theorem exists_mem_polyhedralCone_fin2 :
    ∃ x : Fin 2 → ℝ, x ∈ polyhedralCone (-1 : Matrix (Fin 2) (Fin 2) ℝ) :=
  ⟨fun _ ↦ 1, fun k ↦ by fin_cases k <;> simp [Matrix.mulVec, dotProduct]⟩

/-- Negative `Fin 2` witness for `polyhedralCone`. -/
theorem exists_notMem_polyhedralCone_fin2 :
    ∃ x : Fin 2 → ℝ, x ∉ polyhedralCone (-1 : Matrix (Fin 2) (Fin 2) ℝ) :=
  ⟨![-1, 1], fun h ↦ by
    have h0 := h 0
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
    norm_num at h0⟩

/-- Positive `Fin 2` witness for `polyhedronOptSet`. -/
theorem exists_mem_polyhedronOptSet_fin2 :
    ∃ x : Fin 2 → ℝ,
      x ∈ polyhedronOptSet (Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ (1 : ℝ)) (fun _ ↦ 1)
        (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 (fun j ↦ if j = 0 then 1 else 2) := by
  refine ⟨![1, 0], mem_simplex_polyhedron_fin2 (by norm_num) (by norm_num) (by norm_num),
    fun y hy ↦ ?_⟩
  have hyA := congrFun (mem_polyhedronSet_iff.mp hy).1 0
  have hy1 := (mem_polyhedronSet_iff.mp hy).2 1
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_two, one_mul] at hyA
  simp only [Matrix.mulVec, dotProduct, Matrix.neg_apply, Matrix.one_apply, Fin.sum_univ_two,
    Pi.zero_apply] at hy1
  norm_num at hy1
  simp only [dotProduct, Fin.sum_univ_two, Fin.isValue]; norm_num; linarith

/-- Negative `Fin 2` witness for `polyhedronOptSet`. -/
theorem exists_notMem_polyhedronOptSet_fin2 :
    ∃ x : Fin 2 → ℝ,
      x ∉ polyhedronOptSet (Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ (1 : ℝ)) (fun _ ↦ 1)
        (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 (fun j ↦ if j = 0 then 1 else 2) := by
  refine ⟨![0, 1], fun h ↦ ?_⟩
  have hle := (mem_polyhedronOptSet_iff.mp h).2 ![1, 0]
    (mem_simplex_polyhedron_fin2 (by norm_num) (by norm_num) (by norm_num))
  norm_num [dotProduct, Fin.sum_univ_two] at hle

/-- Positive `Fin 2` witness for `IsRegPolyhedronMin`. -/
theorem exists_isRegPolyhedronMin_fin2 :
    ∃ x : Fin 2 → ℝ,
      IsRegPolyhedronMin (Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ (1 : ℝ)) (fun _ ↦ 1)
        (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 (fun _ ↦ 1) vecL2NormSq 2 x := by
  refine ⟨![1 / 2, 1 / 2], mem_simplex_polyhedron_fin2 (by norm_num) (by norm_num) (by norm_num),
    fun y hy ↦ ?_⟩
  have hyA := congrFun (mem_polyhedronSet_iff.mp hy).1 0
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_two, one_mul] at hyA
  simp only [dotProduct, vecL2NormSq_def, Fin.sum_univ_two, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  norm_num; nlinarith [sq_nonneg (y 0 - 1 / 2)]

/-- Negative `Fin 2` witness for `IsRegPolyhedronMin`. -/
theorem exists_not_isRegPolyhedronMin_fin2 :
    ∃ x : Fin 2 → ℝ,
      ¬ IsRegPolyhedronMin (Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ (1 : ℝ)) (fun _ ↦ 1)
        (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 (fun _ ↦ 1) vecL2NormSq 2 x := by
  refine ⟨![1, 0], fun h ↦ ?_⟩
  have hle := h.le_obj (y := ![1 / 2, 1 / 2])
    (mem_simplex_polyhedron_fin2 (by norm_num) (by norm_num) (by norm_num))
  norm_num [dotProduct, vecL2NormSq_def, Fin.sum_univ_two] at hle

/-- **Concrete `Fin 2` Basis Pursuit witness**: for `A = [[1, 1]]` and `b = [1]`, the Basis Pursuit
solution set is the line segment `{(t, 1 - t) | t ∈ [0, 1]}`, whereas for every `δ > 0`,
regularized Basis Pursuit uniquely selects the minimum-`ℓ₂`-norm midpoint `(1 / 2, 1 / 2)`. -/
theorem basisPursuit_segment_witness_fin2 :
    let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
    let b : Fin 1 → ℝ := fun _ ↦ 1
    (∀ x : Fin 2 → ℝ,
        IsBasisPursuitMin A b x ↔ ∃ t ∈ Set.Icc (0 : ℝ) 1, x = ![t, 1 - t]) ∧
      ∀ δ : ℝ, 0 < δ →
        (∀ x : Fin 2 → ℝ, IsRegBasisPursuitMin A b δ x ↔ x = ![1 / 2, 1 / 2]) ∧
        ∃! x : Fin 2 → ℝ, IsRegBasisPursuitMin A b δ x := by
  intro A b
  have hA : ∀ x : Fin 2 → ℝ, A *ᵥ x = b ↔ x 0 + x 1 = 1 := fun x ↦
    ⟨fun hx ↦ by simpa [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hx 0,
     fun hx ↦ funext fun i ↦ by
       fin_cases i; simpa [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hx⟩
  have hl1_ge : ∀ x : Fin 2 → ℝ, A *ᵥ x = b → 1 ≤ vecL1Norm x := fun x hx ↦ by
    have hsum := (hA x).mp hx; rw [vecL1Norm_def, Fin.sum_univ_two]
    linarith [le_abs_self (x 0), le_abs_self (x 1)]
  have hpart1 : ∀ x : Fin 2 → ℝ,
      IsBasisPursuitMin A b x ↔ ∃ t ∈ Set.Icc (0 : ℝ) 1, x = ![t, 1 - t] := by
    intro x
    constructor
    · intro hx
      have hsum := (hA x).mp hx.mulVec_eq
      have hle := hx.vecL1Norm_le (y := ![0, 1]) ((hA _).mpr (by norm_num))
      have hl1_01 : vecL1Norm (![0, 1] : Fin 2 → ℝ) = 1 := by
        simp [vecL1Norm_def, Fin.sum_univ_two]
      rw [hl1_01, vecL1Norm_def, Fin.sum_univ_two] at hle
      refine ⟨x 0, ⟨by linarith [neg_abs_le (x 0), le_abs_self (x 1)],
          by linarith [le_abs_self (x 0), neg_abs_le (x 1)]⟩, funext fun i ↦ ?_⟩
      fin_cases i; · rfl
      · change x 1 = 1 - x 0; linarith
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      refine ⟨(hA _).mpr (by norm_num), fun y hy ↦ ?_⟩
      have hl1_t : vecL1Norm (![t, 1 - t] : Fin 2 → ℝ) = 1 := by
        simp only [vecL1Norm_def, Fin.sum_univ_two, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        rw [abs_of_nonneg ht0, abs_of_nonneg (sub_nonneg.mpr ht1)]; ring
      rw [hl1_t]; exact hl1_ge y hy
  refine ⟨hpart1, fun δ hδ ↦ ?_⟩
  have hmid_min : IsRegBasisPursuitMin A b δ ![1 / 2, 1 / 2] := by
    refine ⟨(hA _).mpr (by norm_num), fun y hy ↦ ?_⟩
    have hsum := (hA y).mp hy
    have hl1_mid : vecL1Norm (![1 / 2, 1 / 2] : Fin 2 → ℝ) = 1 := by
      simp [vecL1Norm_def, Fin.sum_univ_two]; norm_num
    have hl2_mid : vecL2NormSq (![1 / 2, 1 / 2] : Fin 2 → ℝ) = 1 / 2 := by
      simp [vecL2NormSq_def, Fin.sum_univ_two]; norm_num
    have hl2_y : 1 / 2 ≤ vecL2NormSq y := by
      rw [vecL2NormSq_def, Fin.sum_univ_two]; nlinarith [sq_nonneg (y 0 - 1 / 2)]
    have hl1_y := hl1_ge y hy; rw [hl1_mid, hl2_mid]; nlinarith
  have hiff : ∀ x : Fin 2 → ℝ, IsRegBasisPursuitMin A b δ x ↔ x = ![1 / 2, 1 / 2] := fun x ↦
    ⟨fun hx ↦ hx.eq_of_pos hδ hmid_min, fun hx ↦ hx ▸ hmid_min⟩
  exact ⟨hiff, ![1 / 2, 1 / 2], hmid_min, fun x hx ↦ (hiff x).mp hx⟩

/-- **Threshold sharpness witness for Basis Pursuit regularization**: for `A = [[1, 2]]` and
`b = [2]`:
1. `(0, 1)` is the unique unregularized Basis Pursuit minimizer;
2. at `δ = 4`, `(1 / 2, 3 / 4)` is feasible and achieves strictly lower regularized objective than
   `(0, 1)`, so `¬ IsRegBasisPursuitMin A b 4 ![0, 1]`;
3. at `δ = 4`, `(3 / 10, 17 / 20)` is a regularized Basis Pursuit minimizer that is not an
   unregularized Basis Pursuit minimizer, showing that the upper threshold `δBar` is strictly
   necessary. -/
theorem exists_regBasisPursuit_threshold_sharpness_fin2 :
    let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 2
    let b : Fin 1 → ℝ := fun _ ↦ 2
    (∀ x : Fin 2 → ℝ, IsBasisPursuitMin A b x ↔ x = ![0, 1]) ∧
      A *ᵥ ![1 / 2, 3 / 4] = b ∧
      vecL1Norm (![1 / 2, 3 / 4] : Fin 2 → ℝ) +
          (4 / 2 : ℝ) * vecL2NormSq (![1 / 2, 3 / 4] : Fin 2 → ℝ) <
        vecL1Norm (![0, 1] : Fin 2 → ℝ) +
          (4 / 2 : ℝ) * vecL2NormSq (![0, 1] : Fin 2 → ℝ) ∧
      ¬ IsRegBasisPursuitMin A b 4 ![0, 1] ∧
      IsRegBasisPursuitMin A b 4 ![3 / 10, 17 / 20] ∧
      ¬ IsBasisPursuitMin A b ![3 / 10, 17 / 20] := by
  intro A b
  have hA : ∀ x : Fin 2 → ℝ, A *ᵥ x = b ↔ x 0 + 2 * x 1 = 2 := fun x ↦
    ⟨fun hx ↦ by simpa [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hx 0,
     fun hx ↦ funext fun i ↦ by
       fin_cases i; simpa [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hx⟩
  have h01_feas : A *ᵥ ![0, 1] = b := (hA _).mpr (by norm_num)
  have h01_l1 : vecL1Norm (![0, 1] : Fin 2 → ℝ) = 1 := by
    simp [vecL1Norm_def, Fin.sum_univ_two]
  have h01_bp : IsBasisPursuitMin A b ![0, 1] := by
    refine ⟨h01_feas, fun y hy ↦ ?_⟩
    have hsum := (hA y).mp hy; rw [h01_l1, vecL1Norm_def, Fin.sum_univ_two]
    linarith [le_abs_self (y 0), le_abs_self (y 1), neg_abs_le (y 0), neg_abs_le (y 1)]
  have hbp_iff : ∀ x : Fin 2 → ℝ, IsBasisPursuitMin A b x ↔ x = ![0, 1] := fun x ↦ by
    refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ h01_bp⟩
    have hsum := (hA x).mp hx.mulVec_eq
    have hle := hx.vecL1Norm_le h01_feas
    rw [h01_l1, vecL1Norm_def, Fin.sum_univ_two] at hle
    have hx1_ge : 1 ≤ |x 1| := by linarith [le_abs_self (x 0), le_abs_self (x 1)]
    have hx0 : x 0 = 0 := abs_eq_zero.mp (le_antisymm (by linarith) (abs_nonneg (x 0)))
    have hx1 : x 1 = 1 := by linarith
    ext i; fin_cases i <;> [exact hx0; exact hx1]
  have hcand_feas : A *ᵥ ![1 / 2, 3 / 4] = b := (hA _).mpr (by norm_num)
  have hlt :
      vecL1Norm (![1 / 2, 3 / 4] : Fin 2 → ℝ) +
          (4 / 2 : ℝ) * vecL2NormSq (![1 / 2, 3 / 4] : Fin 2 → ℝ) <
        vecL1Norm (![0, 1] : Fin 2 → ℝ) +
          (4 / 2 : ℝ) * vecL2NormSq (![0, 1] : Fin 2 → ℝ) := by
    simp only [vecL1Norm_def, vecL2NormSq_def, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; norm_num
  have hnot_reg01 : ¬ IsRegBasisPursuitMin A b 4 ![0, 1] := fun h ↦
    not_lt_of_ge (h.le_obj hcand_feas) hlt
  have hopt4 : IsRegBasisPursuitMin A b 4 ![3 / 10, 17 / 20] := by
    refine ⟨(hA _).mpr (by norm_num), fun y hy ↦ ?_⟩
    have hsum := (hA y).mp hy
    simp only [vecL1Norm_def, vecL2NormSq_def, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num; nlinarith [le_abs_self (y 0), le_abs_self (y 1), sq_nonneg (y 0 - 3 / 10)]
  have hnot_bp4 : ¬ IsBasisPursuitMin A b ![3 / 10, 17 / 20] := fun h ↦ by
    have heq := congrFun ((hbp_iff _).mp h) 0; norm_num at heq
  exact ⟨hbp_iff, hcand_feas, hlt, hnot_reg01, hopt4, hnot_bp4⟩

end Witnesses

end LinearProgramming
