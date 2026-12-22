module

public import Mathlib.Analysis.Convex.Gauge
public import PaperLib.Optimization.GomoryCut.Disjunction
public import PaperLib.Optimization.GomoryCut.Inequality

/-!
# Simplex Tableaux, Corner Polyhedra, Minkowski-Gauge Intersection Cuts, and GMI Efficacy

Polyhedral, conic, and metric theory of simplex-tableau cutting planes for standard-form MILPs:

1. **Simplex bases and corner polyhedra**: `SimplexBasis A`, `basicSol`, `tableauCoeff`,
   `tableauRowVec`, `cornerRay`, conic ray decompositions, BFS extreme points, `cornerPolyhedron`.
2. **Minkowski-gauge intersection cuts**: `intersectionCutCoeff`, `intersectionCutVec`,
   `intersectionCutLhs`, `IsIntersectionCut`, conic/MILP validity, and `IsDisjunctiveCut` inclusion.
3. **Tableau GMI and weak-GMI cuts as split intersection cuts**:
   `gauge_preimage_add_splitClosedSlab`, `gmiSplitVec`, and GMI / weak-GMI slab identities.
4. **Closed-form Euclidean efficacy**: inverse-norm efficacy at `basicSol`, strict positivity, and
   strengthened GMI dominance over weak-GMI efficacy.

## Main declarations

- `Optimization.SimplexBasis`, `Optimization.SimplexBasis.basicSol`,
  `Optimization.SimplexBasis.tableauCoeff`, `Optimization.SimplexBasis.tableauRowVec`,
  `Optimization.SimplexBasis.cornerRay`, `Optimization.SimplexBasis.cornerPolyhedron`,
  `Optimization.SimplexBasis.cornerPolyhedron_eq_setOf_exists_nonneg_sum_cornerRay`,
  `Optimization.SimplexBasis.basicSol_mem_extremePoints_of_isPrimalFeasible`.
- `Optimization.SimplexBasis.intersectionCutVec`, `Optimization.IsIntersectionCut`,
  `Optimization.SimplexBasis.one_le_intersectionCutLhs_of_mem_cornerPolyhedron_diff`,
  `Optimization.SimplexBasis.isDisjunctiveCut_neg_intersectionCutVec_of_isConvexPolyhedron`.
- `Optimization.gauge_preimage_add_splitClosedSlab`, `Optimization.SimplexBasis.gmiSplitVec`,
  `Optimization.SimplexBasis.intersectionCutVec_splitClosedSlab_gmiSplitVec`,
  `Optimization.SimplexBasis.intersectionCutVec_splitClosedSlab_elemSplitVec`.
- `Optimization.SimplexBasis.cutEfficacy_neg_gmiCutVec_basicSol`,
  `Optimization.SimplexBasis.cutEfficacy_weakGmi_le_gmi_basicSol`,
  `Optimization.SimplexBasis.cutEfficacy_weakGmi_lt_gmi_basicSol_iff`.

## References

* Mark Turner, Timo Berthold, Mathieu Besançon, Thorsten Koch, *Branching via Cutting Plane
  Selection: Improving Hybrid Branching*, arXiv:2306.06050 (2023) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Set Topology
open scoped Matrix Pointwise

namespace Optimization

/-! ### 1. Simplex bases, tableau equations, BFS extreme points, and corner polyhedra -/

/-- A simplex basis of `A : Matrix m n ℝ`: a basic index set `carrier : Finset n` with a linear
equivalence `colEquiv : (carrier → ℝ) ≃ₗ[ℝ] (m → ℝ)` acting by the basic columns of `A`. -/
structure SimplexBasis {m n : Type*} (A : Matrix m n ℝ) where
  /-- Basic variable index set $\mathcal{B} \subseteq n$. -/
  carrier : Finset n
  /-- Invertible linear equivalence between basic coordinate vectors and right-hand sides. -/
  colEquiv : (carrier → ℝ) ≃ₗ[ℝ] (m → ℝ)
  /-- Matrix-column action of `colEquiv`. -/
  colEquiv_apply : ∀ v : carrier → ℝ, colEquiv v = fun r ↦ ∑ j : carrier, A r j * v j

namespace SimplexBasis

section BasicDefs
variable {m n : Type*} {A : Matrix m n ℝ}

/-- Two simplex bases of `A` are equal if and only if they have the same basic index set. -/
@[ext] theorem ext {B₁ B₂ : SimplexBasis A} (h : B₁.carrier = B₂.carrier) : B₁ = B₂ := by
  cases B₁ with | mk c₁ e₁ ha₁ => cases B₂ with | mk c₂ e₂ ha₂ =>
  subst h; congr; ext v r; rw [ha₁, ha₂]

/-- Every basis of `A : Matrix m n ℝ` (`[Fintype m]`) has cardinality `Fintype.card m`. -/
theorem card_carrier [Fintype m] (B : SimplexBasis A) : B.carrier.card = Fintype.card m := by
  simpa [Module.finrank_pi] using B.colEquiv.finrank_eq

/-- Construct a `SimplexBasis A` from an explicit linear two-sided inverse `inv`. -/
def mkOfLinearInv (carrier : Finset n) (inv : (m → ℝ) →ₗ[ℝ] (carrier → ℝ))
    (hleft : ∀ (v : carrier → ℝ) (j : carrier), inv (fun r ↦ ∑ k : carrier, A r k * v k) j = v j)
    (hright : ∀ (y : m → ℝ) (r : m), ∑ j : carrier, A r j * inv y j = y r) : SimplexBasis A :=
  ⟨carrier, LinearEquiv.ofLinearMap
    { toFun := fun v r ↦ ∑ j : carrier, A r j * v j
      map_add' := fun _ _ ↦ by ext r; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by ext r; simp [Finset.mul_sum, mul_left_comm] }
    inv (by ext y r; exact hright y r) (by ext v j; exact hleft v j), fun _ ↦ rfl⟩

/-- Basic solution $\bar{x} \in \mathbb{R}^n$ (`B.colEquiv.symm b` on `B.carrier`, `0` outside). -/
noncomputable def basicSol (B : SimplexBasis A) (b : m → ℝ) : n → ℝ := by
  classical exact fun i ↦ if hi : i ∈ B.carrier then B.colEquiv.symm b ⟨i, hi⟩ else 0

lemma basicSol_def [DecidableEq n] (B : SimplexBasis A) (b : m → ℝ) (i : n) :
    B.basicSol b i = if hi : i ∈ B.carrier then B.colEquiv.symm b ⟨i, hi⟩ else 0 := by
  unfold basicSol; split_ifs <;> rfl

@[simp, grind =] lemma basicSol_of_mem (B : SimplexBasis A) (b : m → ℝ) {i : n}
    (hi : i ∈ B.carrier) : B.basicSol b i = B.colEquiv.symm b ⟨i, hi⟩ := by
  classical rw [basicSol_def]; simp [hi]

@[simp, grind =] lemma basicSol_of_notMem (B : SimplexBasis A) (b : m → ℝ) {i : n}
    (hi : i ∉ B.carrier) : B.basicSol b i = 0 := by
  classical rw [basicSol_def]; simp [hi]

/-- Simplex tableau entry $\bar{a}_{ji}$ (`B.basicSol (fun r ↦ A r i) j`). -/
noncomputable def tableauCoeff (B : SimplexBasis A) (j i : n) : ℝ :=
  B.basicSol (fun r ↦ A r i) j

lemma tableauCoeff_def (B : SimplexBasis A) (j i : n) :
    B.tableauCoeff j i = B.basicSol (fun r ↦ A r i) j := rfl

@[simp, grind =] lemma tableauCoeff_of_mem (B : SimplexBasis A) {j : n} (hj : j ∈ B.carrier)
    (i : n) : B.tableauCoeff j i = B.colEquiv.symm (fun r ↦ A r i) ⟨j, hj⟩ :=
  B.basicSol_of_mem _ hj

@[simp, grind =] lemma tableauCoeff_of_notMem (B : SimplexBasis A) {j : n} (hj : j ∉ B.carrier)
    (i : n) : B.tableauCoeff j i = 0 := B.basicSol_of_notMem _ hj

/-- Basic columns of the simplex tableau form the identity matrix on `B.carrier`. -/
theorem tableauCoeff_of_mem_of_mem [DecidableEq n] (B : SimplexBasis A) {j k : n}
    (hj : j ∈ B.carrier) (hk : k ∈ B.carrier) :
    B.tableauCoeff j k = if j = k then 1 else 0 := by
  have hv : B.colEquiv (Pi.single ⟨k, hk⟩ 1) = fun r ↦ A r k := by
    rw [B.colEquiv_apply]; ext r; rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro x _ hxk; simp [Pi.single_eq_of_ne hxk]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  rw [B.tableauCoeff_of_mem hj k, ← hv, B.colEquiv.symm_apply_apply]
  by_cases hjk : j = k <;> [subst hjk; skip] <;> simp [*]

/-- Diagonal simplex tableau entry `B.tableauCoeff j j = 1` for `j ∈ B.carrier`. -/
lemma tableauCoeff_self (B : SimplexBasis A) {j : n} (hj : j ∈ B.carrier) :
    B.tableauCoeff j j = 1 := by classical rw [B.tableauCoeff_of_mem_of_mem hj hj]; simp

/-- Off-diagonal basic tableau entry `B.tableauCoeff j k = 0` for `k ∈ B.carrier` and `j ≠ k`. -/
lemma tableauCoeff_eq_zero_of_mem_of_ne (B : SimplexBasis A) {j k : n} (hk : k ∈ B.carrier)
    (hjk : j ≠ k) : B.tableauCoeff j k = 0 := by
  classical
  by_cases hj : j ∈ B.carrier
  · rw [B.tableauCoeff_of_mem_of_mem hj hk]; simp [hjk]
  · exact B.tableauCoeff_of_notMem hj k

/-- Aggregated equality row vector for basic variable `j ∈ B.carrier` (`0` if `j ∉ B.carrier`). -/
noncomputable def tableauRowVec (B : SimplexBasis A) (j : n) : n → ℝ := by
  classical exact if j ∈ B.carrier then
    fun i ↦ if i = j then 1 else if i ∈ B.carrier then 0 else B.tableauCoeff j i else 0

lemma tableauRowVec_def [DecidableEq n] (B : SimplexBasis A) (j i : n) :
    B.tableauRowVec j i = if j ∈ B.carrier then
      if i = j then 1 else if i ∈ B.carrier then 0 else B.tableauCoeff j i else 0 := by
  unfold tableauRowVec; by_cases hj : j ∈ B.carrier <;> simp [hj]

/-- For `j ∈ B.carrier`, `B.tableauRowVec j` agrees coordinatewise with `B.tableauCoeff j`. -/
theorem tableauRowVec_eq_tableauCoeff (B : SimplexBasis A) {j : n} (hj : j ∈ B.carrier) :
    B.tableauRowVec j = B.tableauCoeff j := by
  classical
  ext i; rw [B.tableauRowVec_def]; simp only [hj, ↓reduceIte]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]; exact (B.tableauCoeff_self hj).symm
  · by_cases hi : i ∈ B.carrier <;>
      [simp [hij, hi, B.tableauCoeff_eq_zero_of_mem_of_ne hi (Ne.symm hij)]; simp [hij, hi]]

@[simp] lemma tableauRowVec_self (B : SimplexBasis A) {j : n} (hj : j ∈ B.carrier) :
    B.tableauRowVec j j = 1 := by rw [B.tableauRowVec_eq_tableauCoeff hj, B.tableauCoeff_self hj]

/-- `B.tableauRowVec j` vanishes at every other basic index `i ∈ B.carrier` with `i ≠ j`. -/
lemma tableauRowVec_of_mem_of_ne (B : SimplexBasis A) {j i : n} (hj : j ∈ B.carrier)
    (hi : i ∈ B.carrier) (hij : i ≠ j) : B.tableauRowVec j i = 0 := by
  rw [B.tableauRowVec_eq_tableauCoeff hj]; exact B.tableauCoeff_eq_zero_of_mem_of_ne hi hij.symm

/-- On nonbasic indices `i ∉ B.carrier`, `B.tableauRowVec j i` equals `B.tableauCoeff j i`. -/
lemma tableauRowVec_of_notMem (B : SimplexBasis A) {j i : n} (hj : j ∈ B.carrier)
    (hi : i ∉ B.carrier) : B.tableauRowVec j i = B.tableauCoeff j i := by
  classical rw [B.tableauRowVec_def]; simp [hj, show i ≠ j from fun h ↦ hi (h ▸ hj), hi]

/-- Nonbasic corner ray $r^{(i)} \in \mathbb{R}^n$ of `B : SimplexBasis A` (`0` on `B.carrier`). -/
noncomputable def cornerRay (B : SimplexBasis A) (i : n) : n → ℝ := by
  classical exact if i ∈ B.carrier then 0
  else fun k ↦ if k ∈ B.carrier then -B.tableauCoeff k i else if k = i then 1 else 0

lemma cornerRay_def [DecidableEq n] (B : SimplexBasis A) (i k : n) :
    B.cornerRay i k = if i ∈ B.carrier then 0
      else if k ∈ B.carrier then -B.tableauCoeff k i else if k = i then 1 else 0 := by
  unfold cornerRay; by_cases hi : i ∈ B.carrier <;> [simp [hi]; (simp [hi]; split_ifs <;> rfl)]

@[simp, grind =] lemma cornerRay_of_mem_carrier (B : SimplexBasis A) {i : n}
    (hi : i ∈ B.carrier) : B.cornerRay i = 0 := by classical ext k; rw [B.cornerRay_def]; simp [hi]

@[simp, grind =] lemma cornerRay_apply_of_mem (B : SimplexBasis A) {i k : n}
    (hi : i ∉ B.carrier) (hk : k ∈ B.carrier) : B.cornerRay i k = -B.tableauCoeff k i := by
  classical rw [B.cornerRay_def]; simp [hi, hk]

@[simp, grind =] lemma cornerRay_self (B : SimplexBasis A) {i : n} (hi : i ∉ B.carrier) :
    B.cornerRay i i = 1 := by classical rw [B.cornerRay_def]; simp [hi]

/-- Nonbasic corner ray `B.cornerRay i` vanishes at every other nonbasic coordinate `k ≠ i`. -/
lemma cornerRay_apply_of_notMem_of_ne (B : SimplexBasis A) {i k : n} (hi : i ∉ B.carrier)
    (hk : k ∉ B.carrier) (hki : k ≠ i) : B.cornerRay i k = 0 := by
  classical rw [B.cornerRay_def]; simp [hi, hk, hki]

private lemma cornerRay_eq_single_sub [DecidableEq n] (B : SimplexBasis A) {i : n}
    (hi : i ∉ B.carrier) : B.cornerRay i = Pi.single i 1 - B.basicSol (fun r ↦ A r i) := by
  ext k; by_cases hk : k ∈ B.carrier
  · rw [B.cornerRay_apply_of_mem hi hk, Pi.sub_apply,
      Pi.single_eq_of_ne (fun h : k = i ↦ hi (h ▸ hk)), zero_sub, B.tableauCoeff_def]
  · by_cases hki : k = i
    · subst hki; simp [hi]
    · rw [B.cornerRay_apply_of_notMem_of_ne hi hk hki, Pi.sub_apply, Pi.single_eq_of_ne hki,
        B.basicSol_of_notMem _ hk, sub_zero]
end BasicDefs

section TableauTheorems
variable {m n : Type*} [Fintype n] {A : Matrix m n ℝ}

private lemma mulVec_eq_colEquiv_of_support (B : SimplexBasis A) {x : n → ℝ}
    (hsupp : ∀ i, i ∉ B.carrier → x i = 0) : A *ᵥ x = B.colEquiv fun j : B.carrier ↦ x j := by
  classical
  rw [B.colEquiv_apply]; ext r; simp only [Matrix.mulVec, dotProduct]
  rw [← Finset.sum_subset B.carrier.subset_univ (fun i _ hi ↦ by rw [hsupp i hi, mul_zero]),
    ← Finset.sum_coe_sort B.carrier]

/-- The basic solution `B.basicSol b` satisfies `A *ᵥ B.basicSol b = b`. -/
@[simp] theorem mulVec_basicSol (B : SimplexBasis A) (b : m → ℝ) : A *ᵥ B.basicSol b = b := by
  rw [B.mulVec_eq_colEquiv_of_support fun _ hi ↦ B.basicSol_of_notMem b hi]
  rw [show (fun j : B.carrier ↦ B.basicSol b j) = B.colEquiv.symm b from
    funext fun ⟨j, hj⟩ ↦ B.basicSol_of_mem b hj, B.colEquiv.apply_symm_apply]

/-- Any `x` with `A *ᵥ x = b` vanishing outside `B.carrier` equals `B.basicSol b`. -/
theorem eq_basicSol_of_mulVec_eq (B : SimplexBasis A) {b : m → ℝ} {x : n → ℝ}
    (hx : A *ᵥ x = b) (hsupp : ∀ i, i ∉ B.carrier → x i = 0) : x = B.basicSol b := by
  have hcol : (fun j : B.carrier ↦ x j) = B.colEquiv.symm b := B.colEquiv.injective
    (by rw [← B.mulVec_eq_colEquiv_of_support hsupp, hx, B.colEquiv.apply_symm_apply])
  ext i; by_cases hi : i ∈ B.carrier
  · rw [B.basicSol_of_mem b hi]; exact congrFun hcol ⟨i, hi⟩
  · rw [hsupp i hi, B.basicSol_of_notMem b hi]

/-- Every corner ray `B.cornerRay i` lies in the nullspace of `A`. -/
@[simp] theorem mulVec_cornerRay (B : SimplexBasis A) (i : n) : A *ᵥ B.cornerRay i = 0 := by
  classical
  by_cases hi : i ∈ B.carrier <;> [simp [hi]; (rw [B.cornerRay_eq_single_sub hi, Matrix.mulVec_sub,
    B.mulVec_basicSol, Matrix.mulVec_single_one]; exact sub_self _)]

/-- Conic ray decomposition: `A *ᵥ x = b ↔ x = B.basicSol b + ∑ i, x i • B.cornerRay i`. -/
theorem mulVec_eq_iff_eq_basicSol_add_sum_cornerRay (B : SimplexBasis A) (b : m → ℝ)
    (x : n → ℝ) : A *ᵥ x = b ↔ x = B.basicSol b + ∑ i : n, x i • B.cornerRay i := by
  refine ⟨fun hx ↦ ?_, fun h ↦ ?_⟩
  · have hmul : A *ᵥ (x - ∑ i : n, x i • B.cornerRay i) = b := by
      rw [Matrix.mulVec_sub, hx, Matrix.mulVec_sum]; simp [Matrix.mulVec_smul]
    have hsupp : ∀ k, k ∉ B.carrier → (x - ∑ i : n, x i • B.cornerRay i) k = 0 := fun k hk ↦ by
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single k]
      · rw [B.cornerRay_self hk, mul_one, sub_self]
      · intro i _ hik; by_cases hi : i ∈ B.carrier <;>
          [simp [hi]; rw [B.cornerRay_apply_of_notMem_of_ne hi hk hik.symm, mul_zero]]
      · intro hmem; exact (hmem (Finset.mem_univ k)).elim
    ext k; have hk := congrFun (B.eq_basicSol_of_mulVec_eq hmul hsupp) k
    simp only [Pi.sub_apply, Pi.add_apply] at hk ⊢; linarith
  · conv_lhs => rw [h]
    rw [Matrix.mulVec_add, B.mulVec_basicSol, Matrix.mulVec_sum]; simp [Matrix.mulVec_smul]

/-- Nonbasic-filtered form of the corner-ray sum. -/
theorem sum_filter_notMem_cornerRay [DecidableEq n] (B : SimplexBasis A) (x : n → ℝ) :
    (∑ i ∈ Finset.univ.filter (· ∉ B.carrier), x i • B.cornerRay i) =
      ∑ i : n, x i • B.cornerRay i :=
  Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ by
    simp [show i ∈ B.carrier by simpa using hi]

/-- Simplex tableau equation for basic variable `j ∈ B.carrier` whenever `A *ᵥ x = b`. -/
theorem eq_basicSol_sub_sum_tableauCoeff [DecidableEq n] (B : SimplexBasis A) {b : m → ℝ}
    {x : n → ℝ} (hx : A *ᵥ x = b) {j : n} (hj : j ∈ B.carrier) :
    x j = B.basicSol b j -
      ∑ i ∈ Finset.univ.filter (· ∉ B.carrier), B.tableauCoeff j i * x i := by
  have hray := congrFun ((B.mulVec_eq_iff_eq_basicSol_add_sum_cornerRay b x).mp hx) j
  rw [← B.sum_filter_notMem_cornerRay x] at hray
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hray
  have hsum : (∑ i ∈ Finset.univ.filter (· ∉ B.carrier), x i * B.cornerRay i j) =
      -∑ i ∈ Finset.univ.filter (· ∉ B.carrier), B.tableauCoeff j i * x i := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i hi ↦ by
      rw [B.cornerRay_apply_of_mem (Finset.mem_filter.mp hi).2 hj]; ring
  linarith

/-- Aggregated tableau row equality `B.tableauRowVec j ⬝ᵥ x = B.basicSol b j` (`j ∈ B.carrier`). -/
theorem tableauRowVec_dotProduct_eq_basicSol (B : SimplexBasis A) {b : m → ℝ} {x : n → ℝ}
    (hx : A *ᵥ x = b) {j : n} (hj : j ∈ B.carrier) :
    B.tableauRowVec j ⬝ᵥ x = B.basicSol b j := by
  classical
  have hxj := B.eq_basicSol_sub_sum_tableauCoeff hx hj
  have hdot : B.tableauRowVec j ⬝ᵥ x =
      x j + ∑ i ∈ Finset.univ.filter (· ∉ B.carrier), B.tableauCoeff j i * x i := by
    rw [dotProduct, ← Finset.sum_filter_add_sum_filter_not _ (· ∈ B.carrier)]; congr 1
    · rw [Finset.sum_eq_single j]
      · rw [B.tableauRowVec_self hj, one_mul]
      · intro i hi hij
        rw [B.tableauRowVec_of_mem_of_ne hj (Finset.mem_filter.mp hi).2 hij, zero_mul]
      · intro hj_not; exact (hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)).elim
    · exact Finset.sum_congr rfl fun i hi ↦ by
        rw [B.tableauRowVec_of_notMem hj (Finset.mem_filter.mp hi).2]
  linarith

/-- `B.basicSol b` is LP primal feasible iff it is nonnegative on `B.carrier`. -/
theorem isPrimalFeasible_basicSol_iff (B : SimplexBasis A) (b : m → ℝ) :
    LinearProgramming.IsPrimalFeasible A b (B.basicSol b) ↔
      ∀ j ∈ B.carrier, 0 ≤ B.basicSol b j := by
  rw [LinearProgramming.isPrimalFeasible_iff]
  refine ⟨fun h j _ ↦ h.2 j, fun h ↦ ⟨B.mulVec_basicSol b, fun i ↦ ?_⟩⟩
  by_cases hi : i ∈ B.carrier <;> [exact h i hi; rw [B.basicSol_of_notMem b hi]]

/-- Every primal-feasible basic solution is an extreme point of the LP feasible set. -/
theorem basicSol_mem_extremePoints_of_isPrimalFeasible (B : SimplexBasis A) {b : m → ℝ}
    (hfeas : LinearProgramming.IsPrimalFeasible A b (B.basicSol b)) :
    B.basicSol b ∈ ({x | LinearProgramming.IsPrimalFeasible A b x}).extremePoints ℝ := by
  rw [mem_extremePoints]; refine ⟨hfeas, fun y hy z hz ⟨u, v, hu, hv, _, huv⟩ ↦ ?_⟩
  have hsupp : ∀ i, i ∉ B.carrier → y i = 0 ∧ z i = 0 := fun i hi ↦ by
    have hi_eq := congrFun huv i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, B.basicSol_of_notMem b hi] at hi_eq
    exact ⟨by nlinarith [hy.nonneg i, hz.nonneg i], by nlinarith [hy.nonneg i, hz.nonneg i]⟩
  rw [B.eq_basicSol_of_mulVec_eq hy.mulVec_eq fun i hi ↦ (hsupp i hi).1,
    B.eq_basicSol_of_mulVec_eq hz.mulVec_eq fun i hi ↦ (hsupp i hi).2]; exact ⟨rfl, rfl⟩

/-- LP corner polyhedron `{x | A *ᵥ x = b ∧ ∀ i, i ∉ B.carrier → 0 ≤ x i}`. -/
def cornerPolyhedron (B : SimplexBasis A) (b : m → ℝ) : Set (n → ℝ) :=
  {x | A *ᵥ x = b ∧ ∀ i, i ∉ B.carrier → 0 ≤ x i}

/-- Set-builder definition of `B.cornerPolyhedron b`. -/
lemma cornerPolyhedron_def (B : SimplexBasis A) (b : m → ℝ) :
    B.cornerPolyhedron b = {x | A *ᵥ x = b ∧ ∀ i, i ∉ B.carrier → 0 ≤ x i} := rfl

@[simp, grind =] lemma mem_cornerPolyhedron_iff {B : SimplexBasis A} {b : m → ℝ} {x : n → ℝ} :
    x ∈ B.cornerPolyhedron b ↔ A *ᵥ x = b ∧ ∀ i, i ∉ B.carrier → 0 ≤ x i := .rfl

/-- The basic solution `B.basicSol b` is the apex of `B.cornerPolyhedron b`. -/
theorem basicSol_mem_cornerPolyhedron (B : SimplexBasis A) (b : m → ℝ) :
    B.basicSol b ∈ B.cornerPolyhedron b :=
  ⟨B.mulVec_basicSol b, fun _ hi ↦ (B.basicSol_of_notMem b hi).symm.le⟩

/-- The standard-form LP feasible region is a subset of `B.cornerPolyhedron b`. -/
theorem setOf_isPrimalFeasible_subset_cornerPolyhedron (B : SimplexBasis A) (b : m → ℝ) :
    {x | LinearProgramming.IsPrimalFeasible A b x} ⊆ B.cornerPolyhedron b :=
  fun _ hx ↦ ⟨hx.mulVec_eq, fun i _ ↦ hx.nonneg i⟩

/-- Conic parameterization of `B.cornerPolyhedron b` from `B.basicSol b` along `B.cornerRay i`. -/
theorem mem_cornerPolyhedron_iff_eq_basicSol_add_sum_cornerRay (B : SimplexBasis A) (b : m → ℝ)
    (x : n → ℝ) : x ∈ B.cornerPolyhedron b ↔
      (x = B.basicSol b + ∑ i : n, x i • B.cornerRay i) ∧ ∀ i, i ∉ B.carrier → 0 ≤ x i := by
  rw [mem_cornerPolyhedron_iff, B.mulVec_eq_iff_eq_basicSol_add_sum_cornerRay]

/-- For any ray-weight vector `c : n → ℝ`, `B.basicSol b + ∑ i, c i • B.cornerRay i` belongs to
`B.cornerPolyhedron b` if and only if `0 ≤ c i` for every nonbasic `i ∉ B.carrier`. -/
theorem basicSol_add_sum_cornerRay_mem_cornerPolyhedron_iff (B : SimplexBasis A) (b : m → ℝ)
    (c : n → ℝ) :
    B.basicSol b + ∑ i : n, c i • B.cornerRay i ∈ B.cornerPolyhedron b ↔
      ∀ i, i ∉ B.carrier → 0 ≤ c i := by
  have hmul : A *ᵥ (B.basicSol b + ∑ i : n, c i • B.cornerRay i) = b := by
    rw [Matrix.mulVec_add, B.mulVec_basicSol, Matrix.mulVec_sum]; simp [Matrix.mulVec_smul]
  have hcoord : ∀ k, k ∉ B.carrier →
      (B.basicSol b + ∑ i : n, c i • B.cornerRay i) k = c k := fun k hk ↦ by
    simp only [Pi.add_apply, B.basicSol_of_notMem b hk, zero_add, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single k (fun i _ hik ↦ by by_cases hi : i ∈ B.carrier <;>
      [simp [hi]; rw [B.cornerRay_apply_of_notMem_of_ne hi hk hik.symm, mul_zero]])
      (fun hmem ↦ (hmem (Finset.mem_univ k)).elim), B.cornerRay_self hk, mul_one]
  rw [mem_cornerPolyhedron_iff]
  exact ⟨fun ⟨_, hnn⟩ i hi ↦ hcoord i hi ▸ hnn i hi,
    fun hc ↦ ⟨hmul, fun k hk ↦ (hcoord k hk).symm ▸ hc k hk⟩⟩

/-- Exact conic-hull characterization of `B.cornerPolyhedron b` as nonnegative combinations of
the nonbasic corner rays `B.cornerRay i` translated by `B.basicSol b`. -/
theorem cornerPolyhedron_eq_setOf_exists_nonneg_sum_cornerRay (B : SimplexBasis A) (b : m → ℝ) :
    B.cornerPolyhedron b =
      {y | ∃ c : n → ℝ, (∀ i, i ∉ B.carrier → 0 ≤ c i) ∧
        y = B.basicSol b + ∑ i : n, c i • B.cornerRay i} := by
  ext y; refine ⟨fun hy ↦ ?_, fun ⟨c, hc, hy⟩ ↦
    hy ▸ (B.basicSol_add_sum_cornerRay_mem_cornerPolyhedron_iff b c).mpr hc⟩
  rcases (B.mem_cornerPolyhedron_iff_eq_basicSol_add_sum_cornerRay b y).mp hy with ⟨hy_eq, hnn⟩
  exact ⟨y, hnn, hy_eq⟩

end TableauTheorems
end SimplexBasis

/-- Concrete `Fin 1 × Fin 2` witness of primal-feasible and primal-infeasible bases on
`x₀ - x₁ = -1, x ≥ 0`. -/
theorem exists_feasible_and_infeasible_simplexBasis_fin_two :
    ∃ (A : Matrix (Fin 1) (Fin 2) ℝ) (b : Fin 1 → ℝ) (B_feas B_infeas : SimplexBasis A),
      LinearProgramming.IsPrimalFeasible A b (B_feas.basicSol b) ∧
        ¬ LinearProgramming.IsPrimalFeasible A b (B_infeas.basicSol b) := by
  let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ ↦ ![(1 : ℝ), -1]
  let b : Fin 1 → ℝ := fun _ ↦ -1
  let B_feas : SimplexBasis A := SimplexBasis.mkOfLinearInv (A := A) ({1} : Finset (Fin 2))
    { toFun := fun y _ ↦ -y 0, map_add' := fun _ _ ↦ by ext; dsimp; ring,
      map_smul' := fun _ _ ↦ by ext; dsimp; ring }
    (fun v ⟨j, hj⟩ ↦ by rcases Finset.mem_singleton.mp hj with rfl; simp [A]; congr)
    (fun y r ↦ by fin_cases r; simp [A])
  let B_infeas : SimplexBasis A := SimplexBasis.mkOfLinearInv (A := A) ({0} : Finset (Fin 2))
    { toFun := fun y _ ↦ y 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    (fun v ⟨j, hj⟩ ↦ by rcases Finset.mem_singleton.mp hj with rfl; simp [A]; congr)
    (fun y r ↦ by fin_cases r; simp [A])
  refine ⟨A, b, B_feas, B_infeas, B_feas.isPrimalFeasible_basicSol_iff b |>.mpr fun j hj ↦ ?_,
    fun hfeas ↦ ?_⟩
  · rcases Finset.mem_singleton.mp hj with rfl; rw [B_feas.basicSol_of_mem b hj]
    change (0 : ℝ) ≤ -b 0; norm_num [b]
  · have h0 := hfeas.nonneg 0; rw [B_infeas.basicSol_of_mem b (Finset.mem_singleton_self 0)] at h0
    change (0 : ℝ) ≤ b 0 at h0; norm_num [b] at h0

/-! ### 2. Minkowski-gauge intersection cuts -/

namespace SimplexBasis
section IntersectionDefs
variable {m n : Type*} {A : Matrix m n ℝ}

/-- Coordinate `i` of the Minkowski-gauge intersection cut for `(B, b, K)`. -/
noncomputable def intersectionCutCoeff (B : SimplexBasis A) (b : m → ℝ) (K : Set (n → ℝ))
    (i : n) : ℝ := by
  classical exact if i ∈ B.carrier then 0
  else gauge ((fun d ↦ B.basicSol b + d) ⁻¹' K) (B.cornerRay i)

lemma intersectionCutCoeff_def [DecidableEq n] (B : SimplexBasis A) (b : m → ℝ)
    (K : Set (n → ℝ)) (i : n) : B.intersectionCutCoeff b K i =
      if i ∈ B.carrier then 0 else gauge ((fun d ↦ B.basicSol b + d) ⁻¹' K) (B.cornerRay i) := by
  unfold intersectionCutCoeff; split_ifs <;> rfl

@[simp, grind =] lemma intersectionCutCoeff_of_mem (B : SimplexBasis A) (b : m → ℝ)
    (K : Set (n → ℝ)) {i : n} (hi : i ∈ B.carrier) : B.intersectionCutCoeff b K i = 0 := by
  classical rw [B.intersectionCutCoeff_def]; simp [hi]

@[simp, grind =] lemma intersectionCutCoeff_of_notMem (B : SimplexBasis A) (b : m → ℝ)
    (K : Set (n → ℝ)) {i : n} (hi : i ∉ B.carrier) : B.intersectionCutCoeff b K i =
      gauge ((fun d ↦ B.basicSol b + d) ⁻¹' K) (B.cornerRay i) := by
  classical rw [B.intersectionCutCoeff_def]; simp [hi]

/-- Normal vector `i ↦ B.intersectionCutCoeff b K i` of `1 ≤ B.intersectionCutLhs b K x`. -/
noncomputable def intersectionCutVec (B : SimplexBasis A) (b : m → ℝ) (K : Set (n → ℝ)) :
    n → ℝ := B.intersectionCutCoeff b K

lemma intersectionCutVec_def (B : SimplexBasis A) (b : m → ℝ) (K : Set (n → ℝ)) :
    B.intersectionCutVec b K = B.intersectionCutCoeff b K := rfl

@[simp, grind =] lemma intersectionCutVec_apply (B : SimplexBasis A) (b : m → ℝ)
    (K : Set (n → ℝ)) (i : n) : B.intersectionCutVec b K i = B.intersectionCutCoeff b K i := rfl

/-- Left-hand side `B.intersectionCutVec b K ⬝ᵥ x` of `1 ≤ B.intersectionCutLhs b K x`. -/
noncomputable def intersectionCutLhs [Fintype n] (B : SimplexBasis A) (b : m → ℝ)
    (K : Set (n → ℝ)) (x : n → ℝ) : ℝ := B.intersectionCutVec b K ⬝ᵥ x

lemma intersectionCutLhs_def [Fintype n] (B : SimplexBasis A) (b : m → ℝ) (K : Set (n → ℝ))
    (x : n → ℝ) : B.intersectionCutLhs b K x = B.intersectionCutVec b K ⬝ᵥ x := rfl

/-- Coordinatewise `Finset` sum expansion of `B.intersectionCutLhs b K x`. -/
theorem intersectionCutLhs_eq_sum [Fintype n] (B : SimplexBasis A) (b : m → ℝ)
    (K : Set (n → ℝ)) (x : n → ℝ) :
    B.intersectionCutLhs b K x = ∑ i, B.intersectionCutCoeff b K i * x i := rfl

/-- `B.intersectionCutLhs b K` vanishes at `B.basicSol b`. -/
@[simp] theorem intersectionCutLhs_basicSol [Fintype n] (B : SimplexBasis A) (b : m → ℝ)
    (K : Set (n → ℝ)) : B.intersectionCutLhs b K (B.basicSol b) = 0 := by
  rw [B.intersectionCutLhs_eq_sum]
  exact Finset.sum_eq_zero fun i _ ↦ by by_cases hi : i ∈ B.carrier <;> simp [hi]
end IntersectionDefs
end SimplexBasis

/-- Intersection cut `α ⬝ᵥ x ≤ β` for `(A, b, J)` normalized as `(-B.intersectionCutVec b K, -1)`
from a closed convex `mixedIntPoints J`-free set `K` with `B.basicSol b ∈ interior K` separating
an LP primal-feasible point. -/
def IsIntersectionCut {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (J : Set n)
    (α : n → ℝ) (β : ℝ) : Prop :=
  ∃ (B : SimplexBasis A) (K : Set (n → ℝ)), Convex ℝ K ∧ IsClosed K ∧ B.basicSol b ∈ interior K ∧
    Disjoint (interior K) (mixedIntPoints J) ∧
    (∃ x ∈ {x | LinearProgramming.IsPrimalFeasible A b x}, β < α ⬝ᵥ x) ∧
    α = -B.intersectionCutVec b K ∧ β = -1

lemma isIntersectionCut_def {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (J : Set n)
    (α : n → ℝ) (β : ℝ) : IsIntersectionCut A b J α β =
      ∃ (B : SimplexBasis A) (K : Set (n → ℝ)), Convex ℝ K ∧ IsClosed K ∧
        B.basicSol b ∈ interior K ∧ Disjoint (interior K) (mixedIntPoints J) ∧
        (∃ x ∈ {x | LinearProgramming.IsPrimalFeasible A b x}, β < α ⬝ᵥ x) ∧
        α = -B.intersectionCutVec b K ∧ β = -1 := rfl

@[simp, grind =] lemma isIntersectionCut_iff {m n : Type*} [Fintype n] {A : Matrix m n ℝ}
    {b : m → ℝ} {J : Set n} {α : n → ℝ} {β : ℝ} : IsIntersectionCut A b J α β ↔
      ∃ (B : SimplexBasis A) (K : Set (n → ℝ)), Convex ℝ K ∧ IsClosed K ∧
        B.basicSol b ∈ interior K ∧ Disjoint (interior K) (mixedIntPoints J) ∧
        (∃ x ∈ {x | LinearProgramming.IsPrimalFeasible A b x}, β < α ⬝ᵥ x) ∧
        α = -B.intersectionCutVec b K ∧ β = -1 := .rfl

private lemma isConvexPolyhedron_iInter {ι n : Type*} [Finite ι] {Q : ι → Set (n → ℝ)}
    (hQ : ∀ i, TauCeti.IsConvexPolyhedron (Q i)) : TauCeti.IsConvexPolyhedron (⋂ i, Q i) := by
  classical
  let _ := Fintype.ofFinite ι
  rw [show (⋂ i, Q i) = ⋂ i ∈ (Finset.univ : Finset ι), Q i by simp]
  exact Finset.induction_on (Finset.univ : Finset ι) (by simp [TauCeti.isConvexPolyhedron_univ])
    fun i s _ ih ↦ by rw [Finset.set_biInter_insert]; exact (hQ i).inter ih

section IntersectionValidity
variable {m n : Type*} [Fintype n] {A : Matrix m n ℝ}

private lemma gauge_finset_sum_le {E : Type*} [AddCommGroup E] [Module ℝ E] {K₀ : Set E}
    (hconv : Convex ℝ K₀) (habs : Absorbent ℝ K₀) {ι : Type*} (s : Finset ι) (f : ι → E) :
    gauge K₀ (∑ i ∈ s, f i) ≤ ∑ i ∈ s, gauge K₀ (f i) := by
  classical
  exact Finset.induction_on s (by simp) fun i s hi ih ↦ by
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (gauge_add_le hconv habs (f i) _).trans (add_le_add le_rfl ih)

/-- **Minkowski-gauge intersection cut validity on the corner polyhedron.** -/
theorem SimplexBasis.one_le_intersectionCutLhs_of_mem_cornerPolyhedron_diff
    (B : SimplexBasis A) {b : m → ℝ} {K : Set (n → ℝ)} (hconv : Convex ℝ K)
    (hxbar : B.basicSol b ∈ interior K) {x : n → ℝ}
    (hx : x ∈ B.cornerPolyhedron b \ interior K) : 1 ≤ B.intersectionCutLhs b K x := by
  rcases hx with ⟨hx_corner, hx_not_int⟩
  rcases (B.mem_cornerPolyhedron_iff_eq_basicSol_add_sum_cornerRay b x).mp hx_corner with
    ⟨hx_eq, hx_nn⟩
  let K₀ : Set (n → ℝ) := (fun d ↦ B.basicSol b + d) ⁻¹' K
  have hK₀_conv : Convex ℝ K₀ := fun u hu v hv a c ha hc hac ↦ by
    change B.basicSol b + (a • u + c • v) ∈ K
    have haff : B.basicSol b + (a • u + c • v) =
        a • (B.basicSol b + u) + c • (B.basicSol b + v) := by
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, show a = 1 - c by linarith]; ring
    rw [haff]; exact hconv hu hv ha hc hac
  have hK₀_int_eq : interior K₀ = (fun d ↦ B.basicSol b + d) ⁻¹' interior K :=
    ((Homeomorph.addLeft (B.basicSol b)).preimage_interior K).symm
  have hK₀_nhds : K₀ ∈ 𝓝 (0 : n → ℝ) :=
    mem_interior_iff_mem_nhds.mp (by rw [hK₀_int_eq]; simpa using hxbar)
  let d : n → ℝ := ∑ i : n, x i • B.cornerRay i
  have hd_not_int : d ∉ interior K₀ := by
    rw [hK₀_int_eq, mem_preimage, show B.basicSol b + d = x from hx_eq.symm]; exact hx_not_int
  refine (le_of_not_gt fun hlt ↦ hd_not_int
    ((gauge_lt_one_iff_mem_interior hK₀_conv hK₀_nhds).mp hlt)).trans
    ((gauge_finset_sum_le hK₀_conv (absorbent_nhds_zero hK₀_nhds) Finset.univ _).trans ?_)
  rw [B.intersectionCutLhs_eq_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hi : i ∈ B.carrier <;> [simp [hi];
    rw [B.intersectionCutCoeff_of_notMem b K hi, gauge_smul_of_nonneg (hx_nn i hi),
      smul_eq_mul, mul_comm]]

/-- MILP validity of `1 ≤ B.intersectionCutLhs b K x` under `Disjoint (interior K)
(mixedIntPoints J)`. -/
theorem SimplexBasis.one_le_intersectionCutLhs_of_mem_milpStdFeasibleSet
    (B : SimplexBasis A) {b : m → ℝ} {J : Set n} {K : Set (n → ℝ)} (hconv : Convex ℝ K)
    (hxbar : B.basicSol b ∈ interior K) (hdisj : Disjoint (interior K) (mixedIntPoints J))
    {x : n → ℝ} (hx : x ∈ milpStdFeasibleSet A b J) : 1 ≤ B.intersectionCutLhs b K x := by
  rcases mem_milpStdFeasibleSet_iff.mp hx with ⟨hfeas, hxJ⟩
  exact B.one_le_intersectionCutLhs_of_mem_cornerPolyhedron_diff hconv hxbar
    ⟨B.setOf_isPrimalFeasible_subset_cornerPolyhedron b hfeas, disjoint_right.mp hdisj hxJ⟩

/-- Every `IsIntersectionCut` is an `IsClassicalCut` on `{x | IsPrimalFeasible A b x}`. -/
theorem IsIntersectionCut.isClassicalCut {b : m → ℝ} {J : Set n} {α : n → ℝ} {β : ℝ}
    (h : IsIntersectionCut A b J α β) :
    IsClassicalCut {x | LinearProgramming.IsPrimalFeasible A b x} J α β := by
  obtain ⟨B, K, hconv, _, hxbar, hdisj, hsep, rfl, rfl⟩ := h
  refine isClassicalCut_iff.mpr ⟨fun x hx ↦ ?_, hsep⟩
  have h1 := B.one_le_intersectionCutLhs_of_mem_milpStdFeasibleSet hconv hxbar hdisj
    (mem_milpStdFeasibleSet_iff.mpr hx)
  rwa [neg_dotProduct, neg_le_neg_iff, ← B.intersectionCutLhs_def]

/-- Standard-form LP feasible regions with finite row index type `m` are convex polyhedra. -/
theorem isConvexPolyhedron_setOf_isPrimalFeasible [Finite m] (A : Matrix m n ℝ) (b : m → ℝ) :
    TauCeti.IsConvexPolyhedron {x : n → ℝ | LinearProgramming.IsPrimalFeasible A b x} := by
  classical
  have heq : {x : n → ℝ | LinearProgramming.IsPrimalFeasible A b x} =
      (⋂ r : m, cutHyperplane (A r) (b r)) ∩ ⋂ j : n, cutHalfspace (-Pi.single j 1) 0 := by
    ext x; simp only [Set.mem_ofPred_eq, LinearProgramming.isPrimalFeasible_iff, mem_inter_iff,
      mem_iInter, mem_cutHyperplane_iff, mem_cutHalfspace_iff, neg_dotProduct, single_dotProduct,
      one_mul, Left.neg_nonpos_iff, funext_iff, Matrix.mulVec]
  rw [heq]
  exact (isConvexPolyhedron_iInter fun r ↦ isConvexPolyhedron_cutHyperplane (A r) (b r)).inter
    (isConvexPolyhedron_iInter fun j ↦ isConvexPolyhedron_cutHalfspace (-Pi.single j 1) 0)

/-- **Polyhedral intersection cuts are disjunctive cuts.** -/
theorem SimplexBasis.isDisjunctiveCut_neg_intersectionCutVec_of_isConvexPolyhedron [Finite m]
    (B : SimplexBasis A) {b : m → ℝ} {J : Set n} {K : Set (n → ℝ)}
    (hK : TauCeti.IsConvexPolyhedron K) (hxbar : B.basicSol b ∈ interior K)
    (hdisj : Disjoint (interior K) (mixedIntPoints J))
    (hsep : ∃ x ∈ {x | LinearProgramming.IsPrimalFeasible A b x},
      -1 < (-B.intersectionCutVec b K) ⬝ᵥ x) :
    IsDisjunctiveCut {x | LinearProgramming.IsPrimalFeasible A b x} J
      (-B.intersectionCutVec b K) (-1) := by
  classical
  have hconv : Convex ℝ K := hK.convex
  obtain ⟨k, g, rfl⟩ := TauCeti.isConvexPolyhedron_iff.mp hK
  let S : Finset (Fin k) := Finset.univ.filter fun t ↦ (g t).toAffineMap.linear ≠ 0
  have hconst_le : ∀ t ∉ S, ∀ x : n → ℝ, g t x ≤ 0 := fun t ht x ↦ by
    have hvsub := AffineMap.linear_apply_vsub (g t).toAffineMap x (B.basicSol b)
    rw [show (g t).toAffineMap.linear = 0 by simpa [S] using ht] at hvsub
    simp only [LinearMap.zero_apply, ContinuousAffineMap.coe_toAffineMap, vsub_eq_sub] at hvsub
    linarith [(interior_subset hxbar) t]
  have hint_eq : interior {x : n → ℝ | ∀ t : Fin k, g t x ≤ 0} =
      {x : n → ℝ | ∀ t ∈ S, g t x < 0} := by
    refine Subset.antisymm (fun x hx t ht ↦ ?_) (interior_maximal (fun x hx t ↦ ?_) ?_)
    · have hnot := mt LinearMap.ext (Finset.mem_filter.mp ht).2; push Not at hnot
      obtain ⟨v, hv⟩ := hnot
      let w : n → ℝ := if 0 < (g t).toAffineMap.linear v then v else -v
      have hw_pos : 0 < (g t).toAffineMap.linear w := by
        dsimp [w]; split_ifs with h
        · exact h
        · rw [map_neg, Left.neg_pos_iff]; exact lt_of_le_of_ne (not_lt.mp h) hv
      let φ : ℝ → (n → ℝ) := fun s ↦ x + s • w
      have hcont : Continuous φ := continuous_const.add (continuous_id.smul continuous_const)
      have hnhds : φ ⁻¹' {y : n → ℝ | ∀ t : Fin k, g t y ≤ 0} ∈ 𝓝 (0 : ℝ) :=
        hcont.continuousAt.preimage_mem_nhds (by simpa [φ] using mem_interior_iff_mem_nhds.mp hx)
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
      have hle : g t (x + (ε / 2) • w) ≤ 0 := hball (by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
        linarith) t
      have haff := AffineMap.linear_apply_vsub (g t).toAffineMap (x + (ε / 2) • w) x
      simp only [ContinuousAffineMap.coe_toAffineMap, vsub_eq_sub, add_sub_cancel_left,
        map_smul, smul_eq_mul] at haff
      linarith [mul_pos (half_pos hε) hw_pos]
    · by_cases ht : t ∈ S <;> [exact (hx t ht).le; exact hconst_le t ht x]
    · rw [show {x : n → ℝ | ∀ t ∈ S, g t x < 0} = ⋂ t ∈ S, {x | g t x < 0} by ext; simp]
      exact isOpen_biInter_finset fun t _ ↦ isOpen_lt (g t).continuous continuous_const
  let e : Fin S.card ≃ S := S.equivFin.symm
  let P : Set (n → ℝ) := {x | LinearProgramming.IsPrimalFeasible A b x}
  let D : Fin S.card → Set (n → ℝ) := fun s ↦ P ∩ {x | (-g (e s).val) x ≤ 0}
  have hU : (⋃ s : Fin S.card, D s) = P \ interior {x : n → ℝ | ∀ t, g t x ≤ 0} := by
    rw [hint_eq]; ext x; simp only [mem_iUnion, D, mem_inter_iff, Set.mem_ofPred_eq,
      ContinuousAffineMap.neg_apply, neg_nonpos, mem_sdiff]
    refine ⟨fun ⟨s, hxP, hge⟩ ↦ ⟨hxP, fun hall ↦ not_lt_of_ge hge (hall (e s).val (e s).property)⟩,
      fun ⟨hxP, hnot⟩ ↦ ?_⟩
    push Not at hnot; obtain ⟨t, htS, hge⟩ := hnot
    exact ⟨e.symm ⟨t, htS⟩, hxP, by simpa using hge⟩
  refine isDisjunctiveCut_iff.mpr ⟨S.card, D, isPolyhedralDisjunction_iff.mpr ⟨fun s ↦
    ⟨inter_subset_left, (isConvexPolyhedron_setOf_isPrimalFeasible A b).inter
      (TauCeti.isConvexPolyhedron_setOf_le _)⟩, ?_⟩, fun s x hxs ↦ ?_, ?_⟩
  · rw [hU]; exact fun x hx ↦ ⟨hx.1, disjoint_right.mp hdisj hx.2⟩
  · have hx_diff : x ∈ P \ interior {x : n → ℝ | ∀ t, g t x ≤ 0} := hU ▸ mem_iUnion.mpr ⟨s, hxs⟩
    have h1 := B.one_le_intersectionCutLhs_of_mem_cornerPolyhedron_diff hconv hxbar
      ⟨B.setOf_isPrimalFeasible_subset_cornerPolyhedron b hx_diff.1, hx_diff.2⟩
    rwa [neg_dotProduct, neg_le_neg_iff, ← B.intersectionCutLhs_def]
  · obtain ⟨x₀, hx₀P, hx₀_lt⟩ := hsep; refine ⟨x₀, ?_, hx₀_lt⟩; rw [hU]
    refine ⟨hx₀P, fun hx₀_not ↦ ?_⟩
    have h1 := B.one_le_intersectionCutLhs_of_mem_cornerPolyhedron_diff hconv hxbar
      ⟨B.setOf_isPrimalFeasible_subset_cornerPolyhedron b hx₀P, hx₀_not.2⟩
    rw [neg_dotProduct, ← B.intersectionCutLhs_def] at hx₀_lt; linarith

/-- Specialization of `isDisjunctiveCut_neg_intersectionCutVec_of_isConvexPolyhedron` to
`K = ⋂ t : Fin k, cutHalfspace (d t) (e t)`. -/
theorem SimplexBasis.isDisjunctiveCut_neg_intersectionCutVec_iInter_cutHalfspace [Finite m]
    (B : SimplexBasis A) {b : m → ℝ} {J : Set n} {k : ℕ} (d : Fin k → n → ℝ) (e : Fin k → ℝ)
    (hxbar : B.basicSol b ∈ interior (⋂ t : Fin k, cutHalfspace (d t) (e t)))
    (hdisj : Disjoint (interior (⋂ t : Fin k, cutHalfspace (d t) (e t))) (mixedIntPoints J))
    (hsep : ∃ x ∈ {x | LinearProgramming.IsPrimalFeasible A b x},
      -1 < (-B.intersectionCutVec b (⋂ t : Fin k, cutHalfspace (d t) (e t))) ⬝ᵥ x) :
    IsDisjunctiveCut {x | LinearProgramming.IsPrimalFeasible A b x} J
      (-B.intersectionCutVec b (⋂ t : Fin k, cutHalfspace (d t) (e t))) (-1) :=
  B.isDisjunctiveCut_neg_intersectionCutVec_of_isConvexPolyhedron
    (isConvexPolyhedron_iInter fun t ↦ isConvexPolyhedron_cutHalfspace (d t) (e t)) hxbar hdisj hsep

end IntersectionValidity

/-! ### 3. Tableau weak-GMI and GMI cuts as split intersection cuts -/

section SplitIntersectionGMI

/-- Closed-form Minkowski gauge of a shifted closed split slab `splitClosedSlab π π₀` centered at
`x₀ ∈ splitOpenSet π π₀`. -/
theorem gauge_preimage_add_splitClosedSlab {n : Type*} [Fintype n] {π : n → ℤ} {π₀ : ℤ}
    {x₀ : n → ℝ} (hxbar : x₀ ∈ splitOpenSet π π₀) (v : n → ℝ) :
    gauge ((fun d ↦ x₀ + d) ⁻¹' splitClosedSlab π π₀) v =
      max (((fun i ↦ (π i : ℝ)) ⬝ᵥ v) / (1 - ((fun i ↦ (π i : ℝ)) ⬝ᵥ x₀ - (π₀ : ℝ))))
        (-((fun i ↦ (π i : ℝ)) ⬝ᵥ v) / ((fun i ↦ (π i : ℝ)) ⬝ᵥ x₀ - (π₀ : ℝ))) := by
  rcases mem_splitOpenSet_iff.mp hxbar with ⟨hlo, hhi⟩
  set f₀ : ℝ := (fun i ↦ (π i : ℝ)) ⬝ᵥ x₀ - (π₀ : ℝ)
  have hf₀_pos : 0 < f₀ := sub_pos.mpr hlo
  have h1_pos : 0 < 1 - f₀ := by dsimp [f₀]; linarith
  set μ : ℝ := (fun i ↦ (π i : ℝ)) ⬝ᵥ v; set M : ℝ := max (μ / (1 - f₀)) (-μ / f₀)
  have hM_nn : 0 ≤ M := (le_or_gt 0 μ).elim
    (fun hμ ↦ (div_nonneg hμ h1_pos.le).trans (le_max_left _ _))
    (fun hμ ↦ (div_nonneg (neg_nonneg.mpr hμ.le) hf₀_pos.le).trans (le_max_right _ _))
  rw [gauge_def']
  have hset : {t ∈ Set.Ioi (0 : ℝ) | t⁻¹ • v ∈ (fun d ↦ x₀ + d) ⁻¹' splitClosedSlab π π₀} =
      {t : ℝ | 0 < t ∧ M ≤ t} := by
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_Ioi, mem_preimage, mem_splitClosedSlab_iff]
    refine and_congr_right fun ht ↦ ?_; rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    have h1 : ((π₀ : ℝ) ≤ (fun i ↦ (π i : ℝ)) ⬝ᵥ x₀ + t⁻¹ * μ) ↔ -μ / f₀ ≤ t := by
      rw [div_le_iff₀ hf₀_pos]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have hle := (inv_mul_le_iff₀ ht).mp (show t⁻¹ * (-μ) ≤ f₀ by dsimp [f₀]; linarith)
        linarith
      · have ht' := (inv_mul_le_iff₀ ht).mpr (show -μ ≤ t * f₀ by linarith)
        dsimp [f₀] at ht'; linarith
    have h2 : ((fun i ↦ (π i : ℝ)) ⬝ᵥ x₀ + t⁻¹ * μ ≤ (π₀ + 1 : ℝ)) ↔ μ / (1 - f₀) ≤ t := by
      rw [div_le_iff₀ h1_pos]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have hle := (inv_mul_le_iff₀ ht).mp (show t⁻¹ * μ ≤ 1 - f₀ by dsimp [f₀]; linarith)
        linarith
      · have ht' := (inv_mul_le_iff₀ ht).mpr (show μ ≤ t * (1 - f₀) by linarith)
        dsimp [f₀] at ht'; linarith
    rw [h1, h2, max_le_iff, and_comm]
  rw [hset]; refine le_antisymm ?_ (le_csInf ⟨M + 1, by linarith, by linarith⟩ fun _ ht ↦ ht.2)
  exact le_of_forall_pos_le_add fun ε hε ↦
    csInf_le ⟨0, fun _ ht ↦ ht.1.le⟩ ⟨by linarith, by linarith⟩

namespace SimplexBasis
section SplitVecDefs
variable {m n : Type*} {A : Matrix m n ℝ}

/-- Integer split vector $\pi^G \in \mathbb{Z}^n$ supported on `J` for tableau row `j`. -/
noncomputable def gmiSplitVec (B : SimplexBasis A) (J : Set n) (j : n) (b : m → ℝ) (i : n) : ℤ := by
  classical exact if i = j then 1 else if i ∈ B.carrier then 0 else if i ∈ J then
    if Int.fract (B.tableauCoeff j i) ≤ Int.fract (B.basicSol b j) then ⌊B.tableauCoeff j i⌋
    else ⌈B.tableauCoeff j i⌉ else 0

/-- Coordinatewise `if`-`then`-`else` formula for `B.gmiSplitVec J j b i`. -/
lemma gmiSplitVec_def [DecidableEq n] (B : SimplexBasis A) (J : Set n) (j : n) (b : m → ℝ)
    (i : n) [Decidable (i ∈ J)] : B.gmiSplitVec J j b i =
      if i = j then 1 else if i ∈ B.carrier then 0 else if i ∈ J then
        if Int.fract (B.tableauCoeff j i) ≤ Int.fract (B.basicSol b j) then ⌊B.tableauCoeff j i⌋
        else ⌈B.tableauCoeff j i⌉ else 0 := by unfold gmiSplitVec; split_ifs <;> rfl

@[simp] lemma gmiSplitVec_self (B : SimplexBasis A) (J : Set n) (j : n) (b : m → ℝ) :
    B.gmiSplitVec J j b j = 1 := by classical rw [B.gmiSplitVec_def]; simp

/-- `B.gmiSplitVec J j b` vanishes at every other basic index `i ∈ B.carrier` with `i ≠ j`. -/
lemma gmiSplitVec_of_mem_of_ne (B : SimplexBasis A) (J : Set n) {j i : n} (b : m → ℝ)
    (hi : i ∈ B.carrier) (hij : i ≠ j) : B.gmiSplitVec J j b i = 0 := by
  classical rw [B.gmiSplitVec_def]; simp [hij, hi]

/-- When `j ∈ J`, `B.gmiSplitVec J j b` vanishes at every continuous index `i ∉ J`. -/
lemma gmiSplitVec_of_notMem_J (B : SimplexBasis A) {J : Set n} {j i : n} (b : m → ℝ)
    (hjJ : j ∈ J) (hiJ : i ∉ J) : B.gmiSplitVec J j b i = 0 := by
  classical rw [B.gmiSplitVec_def]; simp [show i ≠ j from fun h ↦ hiJ (h ▸ hjJ), hiJ]

/-- When `j ∈ J`, `B.gmiSplitVec J j b` is a valid `J`-supported split vector. -/
theorem isSplitVector_gmiSplitVec (B : SimplexBasis A) {J : Set n} {j : n} (b : m → ℝ)
    (hjJ : j ∈ J) : IsSplitVector J (B.gmiSplitVec J j b) :=
  isSplitVector_iff.mpr fun _ hiJ ↦ B.gmiSplitVec_of_notMem_J b hjJ hiJ

/-- `B.gmiSplitVec J j b` is always nonzero (`1` at coordinate `j`). -/
theorem gmiSplitVec_ne_zero (B : SimplexBasis A) (J : Set n) (j : n) (b : m → ℝ) :
    B.gmiSplitVec J j b ≠ 0 := fun h ↦ by have hj := congrFun h j; simp at hj

/-- Specializing `J = {j}` reduces `B.gmiSplitVec {j} j b` to `elemSplitVec j`. -/
theorem gmiSplitVec_singleton_eq_elemSplitVec [DecidableEq n] (B : SimplexBasis A) (j : n)
    (b : m → ℝ) : B.gmiSplitVec ({j} : Set n) j b = elemSplitVec j := by
  ext i; by_cases hij : i = j
  · subst hij; simp
  · rw [elemSplitVec_apply]; simp [hij, B.gmiSplitVec_of_notMem_J b (Set.mem_singleton j) hij]
end SplitVecDefs

section SplitIntersectionTheorems
variable {m n : Type*} [Fintype n] {A : Matrix m n ℝ}

private lemma cast_gmiSplitVec_dotProduct_basicSol (B : SimplexBasis A) (J : Set n) (j : n)
    (b b' : m → ℝ) : (fun k ↦ (B.gmiSplitVec J j b k : ℝ)) ⬝ᵥ B.basicSol b' = B.basicSol b' j := by
  rw [dotProduct, Finset.sum_eq_single j]
  · simp
  · intro k _ hkj; by_cases hkB : k ∈ B.carrier <;>
      [rw [B.gmiSplitVec_of_mem_of_ne J b hkB hkj, Int.cast_zero, zero_mul];
        rw [B.basicSol_of_notMem b' hkB, mul_zero]]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

/-- Whenever `0 < Int.fract (B.basicSol b j)`, `B.basicSol b` lies in
`splitOpenSet (B.gmiSplitVec J j b) ⌊B.basicSol b j⌋`. -/
theorem basicSol_mem_splitOpenSet_gmiSplitVec (B : SimplexBasis A) (J : Set n) {j : n}
    {b : m → ℝ} (hfrac : 0 < Int.fract (B.basicSol b j)) :
    B.basicSol b ∈ splitOpenSet (B.gmiSplitVec J j b) ⌊B.basicSol b j⌋ := by
  rw [mem_splitOpenSet_iff, B.cast_gmiSplitVec_dotProduct_basicSol J j b b]
  have hsub : 0 < B.basicSol b j - ⌊B.basicSol b j⌋ := hfrac
  exact ⟨by linarith, Int.lt_floor_add_one (B.basicSol b j)⟩

/-- Whenever `0 < Int.fract (B.basicSol b j)`, `B.basicSol b` lies in
`splitOpenSet (elemSplitVec j) ⌊B.basicSol b j⌋`. -/
theorem basicSol_mem_splitOpenSet_elemSplitVec [DecidableEq n] (B : SimplexBasis A) {j : n}
    {b : m → ℝ} (hfrac : 0 < Int.fract (B.basicSol b j)) :
    B.basicSol b ∈ splitOpenSet (elemSplitVec j) ⌊B.basicSol b j⌋ := by
  rw [← B.gmiSplitVec_singleton_eq_elemSplitVec j b]
  exact B.basicSol_mem_splitOpenSet_gmiSplitVec {j} hfrac

/-- **GMI cut equals split intersection cut.** -/
theorem intersectionCutVec_splitClosedSlab_gmiSplitVec (B : SimplexBasis A) {J : Set n} {j : n}
    {b : m → ℝ} (hjB : j ∈ B.carrier) (hjJ : j ∈ J) (hfrac : 0 < Int.fract (B.basicSol b j)) :
    B.intersectionCutVec b (splitClosedSlab (B.gmiSplitVec J j b) ⌊B.basicSol b j⌋) =
      gmiCutVec J (B.tableauRowVec j) (B.basicSol b j) := by
  classical
  have hxbar := B.basicSol_mem_splitOpenSet_gmiSplitVec J hfrac
  have hf0_eq : (fun k ↦ (B.gmiSplitVec J j b k : ℝ)) ⬝ᵥ B.basicSol b - (⌊B.basicSol b j⌋ : ℝ) =
      Int.fract (B.basicSol b j) := by rw [B.cast_gmiSplitVec_dotProduct_basicSol J j b b]; rfl
  have hf1_pos : 0 < 1 - Int.fract (B.basicSol b j) := sub_pos.mpr (Int.fract_lt_one _)
  ext i; rw [B.intersectionCutVec_apply, gmiCutVec_apply]
  by_cases hiB : i ∈ B.carrier
  · rw [B.intersectionCutCoeff_of_mem _ _ hiB]; by_cases hij : i = j
    · rcases hij.symm with rfl; exact (gmiCoeff_eq_zero_of_mem_of_intCast hjJ (z := 1)
        (by rw [B.tableauRowVec_self hjB, Int.cast_one])).symm
    · exact (gmiCoeff_eq_zero_of_eq_zero (B.tableauRowVec_of_mem_of_ne hjB hiB hij)).symm
  · rw [B.intersectionCutCoeff_of_notMem _ _ hiB, gauge_preimage_add_splitClosedSlab hxbar, hf0_eq]
    have hij : i ≠ j := fun h ↦ hiB (h ▸ hjB)
    rw [show (fun k ↦ (B.gmiSplitVec J j b k : ℝ)) ⬝ᵥ B.cornerRay i =
        (B.gmiSplitVec J j b i : ℝ) - B.tableauCoeff j i by
      rw [B.cornerRay_eq_single_sub hiB, dotProduct_sub, dotProduct_single_one,
        B.cast_gmiSplitVec_dotProduct_basicSol, B.tableauCoeff_def]]
    have hrow_i : B.tableauRowVec j i = B.tableauCoeff j i := B.tableauRowVec_of_notMem hjB hiB
    by_cases hiJ : i ∈ J
    · by_cases hle : Int.fract (B.tableauCoeff j i) ≤ Int.fract (B.basicSol b j)
      · rw [show B.gmiSplitVec J j b i = ⌊B.tableauCoeff j i⌋ by
            rw [B.gmiSplitVec_def]; simp [hij, hiB, hiJ, hle],
          show (⌊B.tableauCoeff j i⌋ : ℝ) - B.tableauCoeff j i = -Int.fract (B.tableauCoeff j i) by
            linarith [Int.floor_add_fract (B.tableauCoeff j i)],
          neg_neg, gmiCoeff_of_mem_of_le hiJ (by rwa [hrow_i]), hrow_i]
        exact max_eq_right ((div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Int.fract_nonneg _))
          hf1_pos.le).trans (div_nonneg (Int.fract_nonneg _) hfrac.le))
      · rw [show B.gmiSplitVec J j b i = ⌈B.tableauCoeff j i⌉ by
            rw [B.gmiSplitVec_def]; simp [hij, hiB, hiJ, hle],
          show (⌈B.tableauCoeff j i⌉ : ℝ) - B.tableauCoeff j i =
            1 - Int.fract (B.tableauCoeff j i) by
            linarith [ceil_add_fract_sub_one_eq
              (lt_of_le_of_lt (Int.fract_nonneg _) (not_le.mp hle))],
          gmiCoeff_of_mem_of_gt hiJ (by rw [hrow_i]; exact not_le.mp hle), hrow_i]
        exact max_eq_left ((div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (sub_nonneg.mpr (Int.fract_lt_one _).le)) hfrac.le).trans
          (div_nonneg (sub_nonneg.mpr (Int.fract_lt_one _).le) hf1_pos.le))
    · rw [B.gmiSplitVec_of_notMem_J b hjJ hiJ, Int.cast_zero, zero_sub, neg_neg]
      by_cases ha : 0 ≤ B.tableauCoeff j i
      · rw [gmiCoeff_of_notMem_of_nonneg hiJ (by rwa [hrow_i]), hrow_i]
        exact max_eq_right ((div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) hf1_pos.le).trans
          (div_nonneg ha hfrac.le))
      · have ha' : B.tableauCoeff j i < 0 := lt_of_not_ge ha
        rw [gmiCoeff_of_notMem_of_neg hiJ (by rwa [hrow_i]), hrow_i]
        exact max_eq_left ((div_nonpos_of_nonpos_of_nonneg ha'.le hfrac.le).trans
          (div_nonneg (neg_nonneg.mpr ha'.le) hf1_pos.le))

/-- **Weak-GMI cut equals elementary-split intersection cut.** -/
theorem intersectionCutVec_splitClosedSlab_elemSplitVec [DecidableEq n] (B : SimplexBasis A)
    {j : n} {b : m → ℝ} (hjB : j ∈ B.carrier) (hfrac : 0 < Int.fract (B.basicSol b j)) :
    B.intersectionCutVec b (splitClosedSlab (elemSplitVec j) ⌊B.basicSol b j⌋) =
      gmiCutVec ({j} : Set n) (B.tableauRowVec j) (B.basicSol b j) ∧
      ∀ i, gmiCutVec ({j} : Set n) (B.tableauRowVec j) (B.basicSol b j) i =
        if i ∈ B.carrier then 0 else weakGmiCoeff (B.tableauCoeff j) (B.basicSol b j) i := by
  have heq : B.intersectionCutVec b (splitClosedSlab (elemSplitVec j) ⌊B.basicSol b j⌋) =
      gmiCutVec ({j} : Set n) (B.tableauRowVec j) (B.basicSol b j) := by
    rw [← B.gmiSplitVec_singleton_eq_elemSplitVec j b]
    exact B.intersectionCutVec_splitClosedSlab_gmiSplitVec hjB (Set.mem_singleton j) hfrac
  refine ⟨heq, fun i ↦ ?_⟩; by_cases hiB : i ∈ B.carrier
  · rw [← heq, B.intersectionCutVec_apply, B.intersectionCutCoeff_of_mem _ _ hiB]; simp [hiB]
  · simp only [hiB, ↓reduceIte, gmiCutVec_apply]
    have hij : i ∉ ({j} : Set n) := fun h ↦ hiB (Set.mem_singleton_iff.mp h ▸ hjB)
    have hrow_i := B.tableauRowVec_of_notMem hjB hiB
    by_cases ha : 0 ≤ B.tableauCoeff j i
    · rw [gmiCoeff_of_notMem_of_nonneg hij (by rwa [hrow_i]), hrow_i, weakGmiCoeff_of_nonneg ha]
    · rw [gmiCoeff_of_notMem_of_neg hij (by rw [hrow_i]; exact lt_of_not_ge ha), hrow_i,
        weakGmiCoeff_of_neg (lt_of_not_ge ha)]

/-- Every tableau GMI cut from a primal-feasible basis `B` is an `IsIntersectionCut`. -/
theorem isIntersectionCut_neg_gmiCutVec_tableauRowVec (B : SimplexBasis A) {J : Set n} {j : n}
    {b : m → ℝ} (hfeas : LinearProgramming.IsPrimalFeasible A b (B.basicSol b))
    (hjB : j ∈ B.carrier) (hjJ : j ∈ J) (hfrac : 0 < Int.fract (B.basicSol b j)) :
    IsIntersectionCut A b J (-gmiCutVec J (B.tableauRowVec j) (B.basicSol b j)) (-1) := by
  have hπ_ne := B.gmiSplitVec_ne_zero J j b
  have hcut_eq := B.intersectionCutVec_splitClosedSlab_gmiSplitVec hjB hjJ hfrac
  refine isIntersectionCut_iff.mpr ⟨B, splitClosedSlab (B.gmiSplitVec J j b) ⌊B.basicSol b j⌋,
    convex_splitClosedSlab _ _, isClosed_splitClosedSlab _ _,
    (by rw [interior_splitClosedSlab_eq_splitOpenSet hπ_ne]
        exact B.basicSol_mem_splitOpenSet_gmiSplitVec J hfrac),
    (B.isSplitVector_gmiSplitVec b hjJ).disjoint_interior_splitClosedSlab_mixedIntPoints hπ_ne _,
    ⟨B.basicSol b, hfeas, by rw [← hcut_eq, neg_dotProduct, ← B.intersectionCutLhs_def,
      B.intersectionCutLhs_basicSol]; norm_num⟩, hcut_eq.symm ▸ rfl, rfl⟩

/-- Every tableau GMI cut from a primal-feasible basis `B` is an `IsSplitCut`. -/
theorem isSplitCut_neg_gmiCutVec_tableauRowVec (B : SimplexBasis A) {J : Set n} {j : n}
    {b : m → ℝ} (hfeas : LinearProgramming.IsPrimalFeasible A b (B.basicSol b))
    (hjB : j ∈ B.carrier) (hjJ : j ∈ J) (hfrac : 0 < Int.fract (B.basicSol b j)) :
    IsSplitCut {x | LinearProgramming.IsPrimalFeasible A b x} J
      (-gmiCutVec J (B.tableauRowVec j) (B.basicSol b j)) (-1) := by
  let π := B.gmiSplitVec J j b; let π₀ := ⌊B.basicSol b j⌋
  have hπ_ne := B.gmiSplitVec_ne_zero J j b
  have hxbar_int : B.basicSol b ∈ interior (splitClosedSlab π π₀) := by
    rw [interior_splitClosedSlab_eq_splitOpenSet hπ_ne]
    exact B.basicSol_mem_splitOpenSet_gmiSplitVec J hfrac
  have hcut_eq := B.intersectionCutVec_splitClosedSlab_gmiSplitVec hjB hjJ hfrac
  have hval : ∀ x ∈ {x | LinearProgramming.IsPrimalFeasible A b x} \ splitOpenSet π π₀,
      (-gmiCutVec J (B.tableauRowVec j) (B.basicSol b j)) ⬝ᵥ x ≤ -1 := fun x hx ↦ by
    have h1 := B.one_le_intersectionCutLhs_of_mem_cornerPolyhedron_diff
      (convex_splitClosedSlab π π₀) hxbar_int ⟨B.setOf_isPrimalFeasible_subset_cornerPolyhedron b
        hx.1, by rw [interior_splitClosedSlab_eq_splitOpenSet hπ_ne]; exact hx.2⟩
    rwa [← hcut_eq, neg_dotProduct, neg_le_neg_iff, ← B.intersectionCutLhs_def]
  refine isSplitCut_iff.mpr ⟨π, π₀, B.isSplitVector_gmiSplitVec b hjJ,
    fun x hx ↦ hval x (by rw [← splitLeft_union_splitRight_eq_diff]; exact Or.inl hx),
    fun x hx ↦ hval x (by rw [← splitLeft_union_splitRight_eq_diff]; exact Or.inr hx),
    B.basicSol b, ⟨B.basicSol_mem_splitOpenSet_gmiSplitVec J hfrac, hfeas⟩, ?_⟩
  rw [← hcut_eq, neg_dotProduct, ← B.intersectionCutLhs_def, B.intersectionCutLhs_basicSol]
  norm_num

/-- Every tableau GMI cut from a primal-feasible basis (`[Finite m]`) is an `IsDisjunctiveCut`. -/
theorem isDisjunctiveCut_neg_gmiCutVec_tableauRowVec [Finite m] (B : SimplexBasis A) {J : Set n}
    {j : n} {b : m → ℝ} (hfeas : LinearProgramming.IsPrimalFeasible A b (B.basicSol b))
    (hjB : j ∈ B.carrier) (hjJ : j ∈ J) (hfrac : 0 < Int.fract (B.basicSol b j)) :
    IsDisjunctiveCut {x | LinearProgramming.IsPrimalFeasible A b x} J
      (-gmiCutVec J (B.tableauRowVec j) (B.basicSol b j)) (-1) :=
  (B.isSplitCut_neg_gmiCutVec_tableauRowVec hfeas hjB hjJ hfrac).isDisjunctiveCut
    (isConvexPolyhedron_setOf_isPrimalFeasible A b)

/-- Every tableau GMI cut from a primal-feasible basis is an `IsClassicalCut`. -/
theorem isClassicalCut_neg_gmiCutVec_tableauRowVec (B : SimplexBasis A) {J : Set n} {j : n}
    {b : m → ℝ} (hfeas : LinearProgramming.IsPrimalFeasible A b (B.basicSol b))
    (hjB : j ∈ B.carrier) (hjJ : j ∈ J) (hfrac : 0 < Int.fract (B.basicSol b j)) :
    IsClassicalCut {x | LinearProgramming.IsPrimalFeasible A b x} J
      (-gmiCutVec J (B.tableauRowVec j) (B.basicSol b j)) (-1) :=
  (B.isSplitCut_neg_gmiCutVec_tableauRowVec hfeas hjB hjJ hfrac).isClassicalCut
end SplitIntersectionTheorems
end SimplexBasis
end SplitIntersectionGMI

/-! ### 4. Closed-form Euclidean efficacy of tableau GMI and weak-GMI cuts -/

namespace SimplexBasis
section EfficacyComparison
variable {m n : Type*} [Fintype n] {A : Matrix m n ℝ}

/-- For `j ∈ B.carrier` with `j ∈ I`, `gmiCutLhs I (B.tableauRowVec j) (B.basicSol b j)` vanishes
at `B.basicSol b`. -/
theorem gmiCutLhs_tableauRowVec_basicSol (B : SimplexBasis A) {I : Set n} {j : n}
    (b : m → ℝ) (hjB : j ∈ B.carrier) (hjI : j ∈ I) :
    gmiCutLhs I (B.tableauRowVec j) (B.basicSol b j) (B.basicSol b) = 0 := by
  rw [gmiCutLhs_eq_sum]; refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hiB : i ∈ B.carrier
  · by_cases hij : i = j
    · rcases hij.symm with rfl; rw [gmiCoeff_eq_zero_of_mem_of_intCast hjI (z := 1)
        (by rw [B.tableauRowVec_self hjB, Int.cast_one]), zero_mul]
    · rw [gmiCoeff_eq_zero_of_eq_zero (B.tableauRowVec_of_mem_of_ne hjB hiB hij), zero_mul]
  · rw [B.basicSol_of_notMem b hiB, mul_zero]

/-- Closed-form Euclidean efficacy of `(-gmiCutVec I ..., -1)` at `B.basicSol b`. -/
theorem cutEfficacy_neg_gmiCutVec_basicSol (B : SimplexBasis A) {I : Set n} {j : n} (b : m → ℝ)
    (hjB : j ∈ B.carrier) (hjI : j ∈ I) :
    cutEfficacy (-gmiCutVec I (B.tableauRowVec j) (B.basicSol b j)) (-1) (B.basicSol b) =
      1 / ‖WithLp.toLp 2 (gmiCutVec I (B.tableauRowVec j) (B.basicSol b j))‖ := by
  rw [cutEfficacy_def, neg_dotProduct, ← gmiCutLhs_def, B.gmiCutLhs_tableauRowVec_basicSol b hjB
    hjI, neg_zero, zero_sub, neg_neg, show WithLp.toLp 2 (-gmiCutVec I (B.tableauRowVec j)
      (B.basicSol b j)) = -WithLp.toLp 2 (gmiCutVec I (B.tableauRowVec j) (B.basicSol b j))
      from rfl, norm_neg]

/-- Nonvanishing of `gmiCutVec I (B.tableauRowVec j) (B.basicSol b j)` on nonempty MILPs. -/
theorem gmiCutVec_tableauRowVec_ne_zero_of_nonempty (B : SimplexBasis A) {I J : Set n} {j : n}
    {b : m → ℝ} (hne : (milpStdFeasibleSet A b J).Nonempty) (hIJ : I ⊆ J) (hjB : j ∈ B.carrier)
    (hfrac : 0 < Int.fract (B.basicSol b j)) :
    gmiCutVec I (B.tableauRowVec j) (B.basicSol b j) ≠ 0 := by
  obtain ⟨xStar, hxStar⟩ := hne; rcases mem_milpStdFeasibleSet_iff.mp hxStar with ⟨hfeas, hxJ⟩
  exact gmiCutVec_ne_zero_of_exists_feasible hfrac ⟨xStar, hfeas.nonneg,
    mixedIntPoints_anti hIJ hxJ, B.tableauRowVec_dotProduct_eq_basicSol hfeas.mulVec_eq hjB⟩

/-- Strict positivity of weak-GMI (`{j}`) tableau cut efficacy at `B.basicSol b`. -/
theorem cutEfficacy_weakGmi_pos_basicSol (B : SimplexBasis A) {J : Set n} {j : n} {b : m → ℝ}
    (hne : (milpStdFeasibleSet A b J).Nonempty) (hjB : j ∈ B.carrier) (hjJ : j ∈ J)
    (hfrac : 0 < Int.fract (B.basicSol b j)) :
    0 < cutEfficacy (-gmiCutVec ({j} : Set n) (B.tableauRowVec j) (B.basicSol b j)) (-1)
      (B.basicSol b) := by
  rw [B.cutEfficacy_neg_gmiCutVec_basicSol b hjB (Set.mem_singleton j)]
  exact div_pos zero_lt_one (norm_pos_iff.mpr (toLp_two_ne_zero_iff.mpr
    (B.gmiCutVec_tableauRowVec_ne_zero_of_nonempty hne (Set.singleton_subset_iff.mpr hjJ)
      hjB hfrac)))

/-- **Tableau GMI cut efficacy dominates weak-GMI cut efficacy at `B.basicSol b`.** -/
theorem cutEfficacy_weakGmi_le_gmi_basicSol (B : SimplexBasis A) {J : Set n} {j : n} {b : m → ℝ}
    (hne : (milpStdFeasibleSet A b J).Nonempty) (hjB : j ∈ B.carrier) (hjJ : j ∈ J)
    (hfrac : 0 < Int.fract (B.basicSol b j)) :
    cutEfficacy (-gmiCutVec ({j} : Set n) (B.tableauRowVec j) (B.basicSol b j)) (-1)
        (B.basicSol b) ≤
      cutEfficacy (-gmiCutVec J (B.tableauRowVec j) (B.basicSol b j)) (-1) (B.basicSol b) := by
  have hj_sub : ({j} : Set n) ⊆ J := Set.singleton_subset_iff.mpr hjJ
  rw [B.cutEfficacy_neg_gmiCutVec_basicSol b hjB (Set.mem_singleton j),
    B.cutEfficacy_neg_gmiCutVec_basicSol b hjB hjJ]
  refine one_div_le_one_div_of_le (norm_pos_iff.mpr (toLp_two_ne_zero_iff.mpr
    (B.gmiCutVec_tableauRowVec_ne_zero_of_nonempty hne Subset.rfl hjB hfrac)))
    (le_of_sq_le_sq ?_ (norm_nonneg _))
  rw [norm_toLp_two_sq, norm_toLp_two_sq]
  exact Finset.sum_le_sum fun k _ ↦ mul_le_mul (gmiCoeff_antitone hfrac hj_sub k)
    (gmiCoeff_antitone hfrac hj_sub k) (gmiCoeff_nonneg hfrac k) (gmiCoeff_nonneg hfrac k)

/-- Strict efficacy inequality at `B.basicSol b` whenever a nonbasic `i ∈ J` has
`B.tableauCoeff j i ∉ Set.Icc (Int.fract (B.basicSol b j) - 1) (Int.fract (B.basicSol b j))`. -/
theorem cutEfficacy_weakGmi_lt_gmi_basicSol_of_mem_diff (B : SimplexBasis A) {J : Set n}
    {j i : n} {b : m → ℝ} (hne : (milpStdFeasibleSet A b J).Nonempty) (hjB : j ∈ B.carrier)
    (hjJ : j ∈ J) (hfrac : 0 < Int.fract (B.basicSol b j)) (hiB : i ∉ B.carrier) (hiJ : i ∈ J)
    (ha : B.tableauCoeff j i ∉
      Set.Icc (Int.fract (B.basicSol b j) - 1) (Int.fract (B.basicSol b j))) :
    cutEfficacy (-gmiCutVec ({j} : Set n) (B.tableauRowVec j) (B.basicSol b j)) (-1)
        (B.basicSol b) <
      cutEfficacy (-gmiCutVec J (B.tableauRowVec j) (B.basicSol b j)) (-1) (B.basicSol b) := by
  have hj_sub : ({j} : Set n) ⊆ J := Set.singleton_subset_iff.mpr hjJ
  rw [B.cutEfficacy_neg_gmiCutVec_basicSol b hjB (Set.mem_singleton j),
    B.cutEfficacy_neg_gmiCutVec_basicSol b hjB hjJ]
  have hlt_i := gmiCoeff_lt_of_mem_diff (J₁ := {j}) (J₂ := J) (a := B.tableauRowVec j) hfrac hiJ
    (fun h ↦ hiB (Set.mem_singleton_iff.mp h ▸ hjB)) (by rwa [B.tableauRowVec_of_notMem hjB hiB])
  have hsq_lt : ‖WithLp.toLp 2 (gmiCutVec J (B.tableauRowVec j) (B.basicSol b j))‖ ^ 2 <
      ‖WithLp.toLp 2 (gmiCutVec ({j} : Set n) (B.tableauRowVec j) (B.basicSol b j))‖ ^ 2 := by
    rw [norm_toLp_two_sq, norm_toLp_two_sq]
    refine Finset.sum_lt_sum (fun k _ ↦ mul_le_mul (gmiCoeff_antitone hfrac hj_sub k)
      (gmiCoeff_antitone hfrac hj_sub k) (gmiCoeff_nonneg hfrac k) (gmiCoeff_nonneg hfrac k))
      ⟨i, Finset.mem_univ i, ?_⟩
    have hnn := gmiCoeff_nonneg (J := J) (a := B.tableauRowVec j) hfrac i
    change gmiCoeff J (B.tableauRowVec j) (B.basicSol b j) i *
        gmiCoeff J (B.tableauRowVec j) (B.basicSol b j) i <
      gmiCoeff ({j} : Set n) (B.tableauRowVec j) (B.basicSol b j) i *
        gmiCoeff ({j} : Set n) (B.tableauRowVec j) (B.basicSol b j) i; nlinarith
  refine one_div_lt_one_div_of_lt (norm_pos_iff.mpr (toLp_two_ne_zero_iff.mpr
    (B.gmiCutVec_tableauRowVec_ne_zero_of_nonempty hne Subset.rfl hjB hfrac))) ?_
  by_contra hge; exact not_le_of_gt hsq_lt (pow_le_pow_left₀ (norm_nonneg _) (not_lt.mp hge) 2)

/-- Strict efficacy inequality at `B.basicSol b` holds if and only if some nonbasic `i ∈ J` has
`B.tableauCoeff j i ∉ Set.Icc (Int.fract (B.basicSol b j) - 1) (Int.fract (B.basicSol b j))`. -/
theorem cutEfficacy_weakGmi_lt_gmi_basicSol_iff (B : SimplexBasis A) {J : Set n} {j : n}
    {b : m → ℝ} (hne : (milpStdFeasibleSet A b J).Nonempty) (hjB : j ∈ B.carrier) (hjJ : j ∈ J)
    (hfrac : 0 < Int.fract (B.basicSol b j)) :
    cutEfficacy (-gmiCutVec ({j} : Set n) (B.tableauRowVec j) (B.basicSol b j)) (-1)
        (B.basicSol b) <
      cutEfficacy (-gmiCutVec J (B.tableauRowVec j) (B.basicSol b j)) (-1) (B.basicSol b) ↔
      ∃ i ∉ B.carrier, i ∈ J ∧ B.tableauCoeff j i ∉
        Set.Icc (Int.fract (B.basicSol b j) - 1) (Int.fract (B.basicSol b j)) := by
  refine ⟨fun hlt ↦ ?_, fun ⟨i, hiB, hiJ, ha⟩ ↦
    B.cutEfficacy_weakGmi_lt_gmi_basicSol_of_mem_diff hne hjB hjJ hfrac hiB hiJ ha⟩
  by_contra hno; push Not at hno
  have heq : gmiCutVec J (B.tableauRowVec j) (B.basicSol b j) =
      gmiCutVec ({j} : Set n) (B.tableauRowVec j) (B.basicSol b j) := by
    ext i; simp only [gmiCutVec_apply]; by_cases hiB : i ∈ B.carrier
    · by_cases hij : i = j
      · rcases hij.symm with rfl; have h1 : B.tableauRowVec j j = ((1 : ℤ) : ℝ) := by
          rw [B.tableauRowVec_self hjB, Int.cast_one]
        rw [gmiCoeff_eq_zero_of_mem_of_intCast hjJ h1,
          gmiCoeff_eq_zero_of_mem_of_intCast (Set.mem_singleton j) h1]
      · have h0 := B.tableauRowVec_of_mem_of_ne hjB hiB hij
        rw [gmiCoeff_eq_zero_of_eq_zero h0, gmiCoeff_eq_zero_of_eq_zero h0]
    · have hij : i ∉ ({j} : Set n) := fun h ↦ hiB (Set.mem_singleton_iff.mp h ▸ hjB)
      by_cases hiJ : i ∈ J
      · have hmem : B.tableauRowVec j i ∈
            Set.Icc (Int.fract (B.basicSol b j) - 1) (Int.fract (B.basicSol b j)) := by
          rw [B.tableauRowVec_of_notMem hjB hiB]; exact hno i hiB hiJ
        exact eq_of_le_of_not_lt (gmiCoeff_antitone hfrac (Set.singleton_subset_iff.mpr hjJ) i)
          fun hlt' ↦ ((gmiCoeff_lt_iff_notMem_Icc_of_mem_diff hfrac hiJ hij).mp hlt') hmem
      · by_cases ha : 0 ≤ B.tableauRowVec j i
        · rw [gmiCoeff_of_notMem_of_nonneg hiJ ha, gmiCoeff_of_notMem_of_nonneg hij ha]
        · rw [gmiCoeff_of_notMem_of_neg hiJ (lt_of_not_ge ha),
            gmiCoeff_of_notMem_of_neg hij (lt_of_not_ge ha)]
  rw [heq] at hlt; exact lt_irrefl _ hlt
end EfficacyComparison
end SimplexBasis
end Optimization
