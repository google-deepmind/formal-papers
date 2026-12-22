module

public import PaperLib.Optimization.BoxProjection.ExtendedBox
public import PaperLib.Optimization.NonsmoothOptimization.WeightedL1

import PaperLib.Optimization.LinearProgramming.StrongDuality

/-!
# Extended-Box Weighted Basis Pursuit, Weighted Lasso, and KKT Strong Duality

Variational attainment, consistency comparison bounds, and unconditional Karush–Kuhn–Tucker
strong-duality theory for diagonal-weighted $\ell^1$ minimization (basis pursuit) and quadratically
penalized weighted $\ell^1$ recovery (weighted Lasso) over `BoxProjection.extendedBox 0 (fun _ ↦ s)`
in `EuclideanSpace ℝ n`.

## Main declarations

- `BoxProjection.isCompact_extendedBox_coe`, `BoxProjection.extendedBox_mono_right`,
  `BoxProjection.mem_extendedBox_zero_const_iff`, `BoxProjection.extendedBox_zero_top`,
  `BoxProjection.mem_extendedBox_zero_coe_iff`,
  `BoxProjection.mem_extendedBox_zero_const_of_nonneg_of_norm_le`: compactness of finite
  hyperrectangles and upper-box characterizations on `BoxProjection.extendedBox`.
- `Optimization.IsBoxBasisPursuitFeasible`, `Optimization.IsBoxBasisPursuitSol`,
  `Optimization.IsBoxBasisPursuitSol.eq_sInf`,
  `Optimization.exists_isBoxBasisPursuitSol_of_feasible`:
  extended-box weighted basis pursuit and unconditional attainment across all `s : EReal`.
- `Optimization.boxWeightedLassoObj`, `Optimization.convexOn_boxWeightedLassoObj`,
  `Optimization.continuous_boxWeightedLassoObj`, `Optimization.IsBoxWeightedLassoMin`,
  `Optimization.IsBoxWeightedLassoMin.diagWeightedL1_le_of_eq`,
  `Optimization.IsBoxWeightedLassoMin.norm_sub_sq_le_of_eq`,
  `Optimization.exists_isBoxWeightedLassoMin`: extended-box weighted Lasso objective, consistency
  comparison bounds, and coercive attainment for `w > 0`, `α > 0`, and `s ≥ 0`.
- `Optimization.IsNonnegBasisPursuitKKT`, `Optimization.isBoxBasisPursuitSol_top_iff_exists_kkt`:
  nonnegative basis pursuit Karush–Kuhn–Tucker system and unconditional strong-duality equivalence.
- `Optimization.exists_isNonnegBasisPursuitKKT_fin3`,
  `Optimization.exists_isBoxBasisPursuitSol_one_and_top_fin3`,
  `Optimization.exists_feasible_not_isBoxBasisPursuitSol_fin3`,
  `Optimization.exists_feasible_not_isNonnegBasisPursuitKKT_fin3`,
  `Optimization.exists_isBoxWeightedLassoMin_and_not_zero_fin2`: nondegenerate separation witnesses
  in `EuclideanSpace ℝ (Fin 2)` and `EuclideanSpace ℝ (Fin 3)`.

## References

* Ole Løseth Elvetun, Bjørn Fredrik Nielsen, *Box constraints and weighted sparsity
  regularization for identifying sources in elliptic PDEs*, arXiv:2206.06069 (2022) (source
  licensed under CC BY 4.0).
-/

public section

open scoped InnerProductSpace Matrix

namespace BoxProjection

section ExtendedBoxAPI
variable {n : Type*}

/-- Membership characterization for `extendedBox 0 (fun _ ↦ s)` at upper bound `s : EReal`. -/
theorem mem_extendedBox_zero_const_iff {s : EReal} {x : EuclideanSpace ℝ n} :
    x ∈ extendedBox 0 (fun _ ↦ s) ↔ (∀ i, 0 ≤ x i) ∧ ∀ i, (x i : EReal) ≤ s := by
  simp [forall_and]

/-- At `s = ⊤`, `extendedBox 0 (fun _ ↦ ⊤)` is the nonnegative orthant `{x | ∀ i, 0 ≤ x i}`. -/
theorem extendedBox_zero_top :
    extendedBox (0 : n → EReal) (fun _ ↦ ⊤) = {x : EuclideanSpace ℝ n | ∀ i, 0 ≤ x i} := by
  ext x; simp

/-- Membership characterization for `extendedBox 0 (fun _ ↦ (r : EReal))` at finite `r : ℝ`. -/
theorem mem_extendedBox_zero_coe_iff {r : ℝ} {x : EuclideanSpace ℝ n} :
    x ∈ extendedBox 0 (fun _ ↦ (r : EReal)) ↔ (∀ i, 0 ≤ x i) ∧ ∀ i, x i ≤ r := by
  simp [EReal.coe_le_coe_iff, forall_and]

/-- Monotonicity of `extendedBox l u` in the upper endpoint family `u`. -/
theorem extendedBox_mono_right {l u₁ u₂ : n → EReal} (hu : ∀ i, u₁ i ≤ u₂ i) :
    extendedBox l u₁ ⊆ extendedBox l u₂ :=
  fun _ hx i ↦ ⟨(hx i).1, (hx i).2.trans (hu i)⟩

/-- Any nonnegative vector with `(‖x.ofLp‖ : EReal) ≤ s` belongs to `extendedBox 0 (fun _ ↦ s)`. -/
theorem mem_extendedBox_zero_const_of_nonneg_of_norm_le [Fintype n] {x : EuclideanSpace ℝ n}
    {s : EReal} (hx : ∀ i, 0 ≤ x i) (hs : (‖x.ofLp‖ : EReal) ≤ s) :
    x ∈ extendedBox 0 (fun _ ↦ s) :=
  mem_extendedBox_zero_const_iff.mpr ⟨hx, fun i ↦
    (EReal.coe_le_coe_iff.mpr ((le_abs_self (x i)).trans (norm_le_pi_norm x.ofLp i))).trans hs⟩

/-- Every finite-endpoint hyperrectangle `extendedBox (l ·) (u ·)` in a finite-dimensional
`EuclideanSpace ℝ n` is compact. -/
theorem isCompact_extendedBox_coe [Finite n] (l u : n → ℝ) :
    IsCompact (extendedBox (fun i ↦ (l i : EReal)) (fun i ↦ (u i : EReal))) := by
  let _ := Fintype.ofFinite n
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_extendedBox _ _) ?_
  rw [isBounded_iff_forall_norm_le]
  refine ⟨Real.sqrt (∑ i : n, max |l i| |u i| ^ 2), fun x hx ↦ ?_⟩
  rw [EuclideanSpace.norm_eq]; refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  have hi : l i ≤ x i ∧ x i ≤ u i := by simpa [EReal.coe_le_coe_iff] using hx i
  have habs : |x i| ≤ max |l i| |u i| := abs_le.mpr
    ⟨by linarith [neg_le_abs (l i), le_max_left |l i| |u i|, hi.1],
      by linarith [le_abs_self (u i), le_max_right |l i| |u i|, hi.2]⟩
  rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2

end ExtendedBoxAPI

end BoxProjection

namespace Optimization

open BoxProjection

/-! ### 1. Extended-box weighted basis pursuit -/

section BoxBasisPursuit
variable {m n : Type*} [Fintype n]

private noncomputable def matEucLin (A : Matrix m n ℝ) :
    EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ m := by classical exact A.toEuclideanLin

private lemma matEucLin_apply (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    matEucLin A x = WithLp.toLp 2 (A *ᵥ x.ofLp) := by
  classical simp [matEucLin, Matrix.toLpLin_apply]

/-- Feasibility predicate for box-constrained basis pursuit on `extendedBox 0 (fun _ ↦ s)`. -/
def IsBoxBasisPursuitFeasible (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (s : EReal)
    (x : EuclideanSpace ℝ n) : Prop :=
  x ∈ extendedBox 0 (fun _ ↦ s) ∧ WithLp.toLp 2 (A *ᵥ x.ofLp) = b

lemma isBoxBasisPursuitFeasible_def (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (s : EReal)
    (x : EuclideanSpace ℝ n) :
    IsBoxBasisPursuitFeasible A b s x =
      (x ∈ extendedBox 0 (fun _ ↦ s) ∧ WithLp.toLp 2 (A *ᵥ x.ofLp) = b) := by rfl

section
variable {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m} {s s₁ s₂ : EReal} {x : EuclideanSpace ℝ n}

@[simp, grind =] lemma isBoxBasisPursuitFeasible_iff :
    IsBoxBasisPursuitFeasible A b s x ↔
      x ∈ extendedBox 0 (fun _ ↦ s) ∧ WithLp.toLp 2 (A *ᵥ x.ofLp) = b := by rfl

lemma IsBoxBasisPursuitFeasible.mem_extendedBox (h : IsBoxBasisPursuitFeasible A b s x) :
    x ∈ extendedBox 0 (fun _ ↦ s) := by exact h.1

lemma IsBoxBasisPursuitFeasible.nonneg (h : IsBoxBasisPursuitFeasible A b s x) (i : n) :
    0 ≤ x i := by exact (mem_extendedBox_zero_const_iff.mp h.1).1 i

lemma IsBoxBasisPursuitFeasible.le_bound (h : IsBoxBasisPursuitFeasible A b s x) (i : n) :
    (x i : EReal) ≤ s := by exact (mem_extendedBox_zero_const_iff.mp h.1).2 i

lemma IsBoxBasisPursuitFeasible.toEuclideanLin_eq (h : IsBoxBasisPursuitFeasible A b s x) :
    WithLp.toLp 2 (A *ᵥ x.ofLp) = b := by exact h.2

lemma IsBoxBasisPursuitFeasible.mono_bound (hs : s₁ ≤ s₂)
    (h : IsBoxBasisPursuitFeasible A b s₁ x) : IsBoxBasisPursuitFeasible A b s₂ x := by
  exact ⟨extendedBox_mono_right (fun _ ↦ hs) h.1, h.2⟩
end

/-- Optimality predicate for box-constrained weighted basis pursuit at upper bound `s : EReal`. -/
def IsBoxBasisPursuitSol (w : n → ℝ) (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (s : EReal)
    (y : EuclideanSpace ℝ n) : Prop :=
  IsBoxBasisPursuitFeasible A b s y ∧
    ∀ x, IsBoxBasisPursuitFeasible A b s x → diagWeightedL1 w y ≤ diagWeightedL1 w x

lemma isBoxBasisPursuitSol_def (w : n → ℝ) (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (s : EReal) (y : EuclideanSpace ℝ n) :
    IsBoxBasisPursuitSol w A b s y =
      (IsBoxBasisPursuitFeasible A b s y ∧
        ∀ x, IsBoxBasisPursuitFeasible A b s x → diagWeightedL1 w y ≤ diagWeightedL1 w x) := by rfl

section
variable {w : n → ℝ} {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m} {s : EReal}
  {y x y₁ y₂ : EuclideanSpace ℝ n}

@[simp, grind =] lemma isBoxBasisPursuitSol_iff :
    IsBoxBasisPursuitSol w A b s y ↔
      IsBoxBasisPursuitFeasible A b s y ∧
        ∀ x, IsBoxBasisPursuitFeasible A b s x →
          diagWeightedL1 w y ≤ diagWeightedL1 w x := by rfl

lemma IsBoxBasisPursuitSol.feasible (h : IsBoxBasisPursuitSol w A b s y) :
    IsBoxBasisPursuitFeasible A b s y := by exact h.1

lemma IsBoxBasisPursuitSol.le (hy : IsBoxBasisPursuitSol w A b s y)
    (hx : IsBoxBasisPursuitFeasible A b s x) : diagWeightedL1 w y ≤ diagWeightedL1 w x := by
  exact hy.2 x hx

/-- Any two solutions of the same box-constrained weighted basis pursuit program attain the same
`diagWeightedL1 w` objective value. -/
lemma IsBoxBasisPursuitSol.diagWeightedL1_eq_of_sol (hy₁ : IsBoxBasisPursuitSol w A b s y₁)
    (hy₂ : IsBoxBasisPursuitSol w A b s y₂) : diagWeightedL1 w y₁ = diagWeightedL1 w y₂ :=
  le_antisymm (hy₁.le hy₂.feasible) (hy₂.le hy₁.feasible)
end

/-- Restriction to a tighter box bound: if `y` solves box-constrained weighted basis pursuit at
`s₂`, `s₁ ≤ s₂`, and `y ∈ extendedBox 0 (fun _ ↦ s₁)`, then `y` also solves it at `s₁`. -/
lemma IsBoxBasisPursuitSol.of_le_bound {w : n → ℝ} {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    {s₁ s₂ : EReal} {y : EuclideanSpace ℝ n} (hy : IsBoxBasisPursuitSol w A b s₂ y)
    (hs : s₁ ≤ s₂) (hy₁ : y ∈ extendedBox 0 (fun _ ↦ s₁)) :
    IsBoxBasisPursuitSol w A b s₁ y := by
  exact ⟨⟨hy₁, hy.feasible.toEuclideanLin_eq⟩, fun _ hx ↦ hy.le (hx.mono_bound hs)⟩

/-- The objective value of any box-constrained weighted basis pursuit solution equals the infimum
`sInf` of `diagWeightedL1 w` over the feasible set. -/
theorem IsBoxBasisPursuitSol.eq_sInf {w : n → ℝ} {A : Matrix m n ℝ}
    {b : EuclideanSpace ℝ m} {s : EReal} {y : EuclideanSpace ℝ n}
    (hy : IsBoxBasisPursuitSol w A b s y) :
    diagWeightedL1 w y = sInf (diagWeightedL1 w '' {x | IsBoxBasisPursuitFeasible A b s x}) :=
  (show IsLeast (diagWeightedL1 w '' {x | IsBoxBasisPursuitFeasible A b s x})
      (diagWeightedL1 w y) from
    ⟨⟨y, hy.feasible, rfl⟩, by rintro _ ⟨x, hx, rfl⟩; exact hy.le hx⟩).csInf_eq.symm

private lemma isBoxBasisPursuitFeasible_top_iff_isPrimalFeasible {A : Matrix m n ℝ}
    {b : EuclideanSpace ℝ m} {x : EuclideanSpace ℝ n} :
    IsBoxBasisPursuitFeasible A b ⊤ x ↔ LinearProgramming.IsPrimalFeasible A b.ofLp x.ofLp := by
  rw [isBoxBasisPursuitFeasible_iff, extendedBox_zero_top, Set.mem_ofPred_eq,
    LinearProgramming.isPrimalFeasible_iff, and_comm]
  exact and_congr ⟨fun h ↦ congrArg WithLp.ofLp h, fun h ↦ congrArg (WithLp.toLp 2) h⟩ Iff.rfl

private lemma diagWeightedL1_eq_dotProduct_of_nonneg (w : n → ℝ) {x : EuclideanSpace ℝ n}
    (hx : ∀ i, 0 ≤ x i) : diagWeightedL1 w x = w ⬝ᵥ x.ofLp := by
  rw [diagWeightedL1_of_nonneg w hx, dotProduct_comm]; rfl

private lemma isCompact_zero_coe {n' : Type*} [Finite n'] (r : ℝ) :
    IsCompact (extendedBox (0 : n' → EReal) (fun _ ↦ (r : EReal))) := by
  simpa only [EReal.coe_zero, Pi.zero_def] using
    isCompact_extendedBox_coe (fun _ : n' ↦ 0) fun _ ↦ r

/-- **Unconditional attainment for box-constrained weighted basis pursuit across all `s : EReal`:**
whenever `w ≥ 0` and the feasible set is nonempty, there exists an optimal solution `y`. -/
theorem exists_isBoxBasisPursuitSol_of_feasible [Finite m] {w : n → ℝ} (hw : ∀ i, 0 ≤ w i)
    {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m} {s : EReal}
    (hfeas : ∃ x, IsBoxBasisPursuitFeasible A b s x) :
    ∃ y, IsBoxBasisPursuitSol w A b s y := by
  let _ := Fintype.ofFinite m; obtain ⟨x₀, hx₀⟩ := hfeas
  induction s with
  | bot =>
    by_cases hn : Nonempty n
    · obtain ⟨i₀⟩ := hn; exact False.elim ((EReal.bot_lt_coe (x₀ i₀)).not_ge (hx₀.le_bound i₀))
    · have : IsEmpty n := not_nonempty_iff.mp hn
      exact ⟨x₀, hx₀, fun x _ ↦ by rw [Subsingleton.elim x₀ x]⟩
  | coe r =>
    have hclosed : IsClosed {x : EuclideanSpace ℝ n | WithLp.toLp 2 (A *ᵥ x.ofLp) = b} := by
      simp_rw [← matEucLin_apply]
      exact isClosed_eq (matEucLin A).continuous_of_finiteDimensional continuous_const
    obtain ⟨y, hyF, hymin⟩ := ((isCompact_zero_coe r).inter_right hclosed).exists_isMinOn
      ⟨x₀, hx₀⟩ (continuous_diagWeightedL1 w).continuousOn
    exact ⟨y, hyF, fun x hx ↦ hymin hx⟩
  | top =>
    have hLP_feas : ∃ u : n → ℝ, LinearProgramming.IsPrimalFeasible A b.ofLp u :=
      ⟨x₀.ofLp, isBoxBasisPursuitFeasible_top_iff_isPrimalFeasible.mp hx₀⟩
    have hLP_bdd : BddBelow ((w ⬝ᵥ ·) '' {u | LinearProgramming.IsPrimalFeasible A b.ofLp u}) :=
      ⟨0, by
        rintro _ ⟨u, hu, rfl⟩; exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (hu.nonneg i)⟩
    obtain ⟨u, _, huOpt, -, -⟩ :=
      LinearProgramming.exists_isPrimalOptimal_and_isDualOptimal_eq_of_bddBelow hLP_feas hLP_bdd
    refine ⟨WithLp.toLp 2 u,
      isBoxBasisPursuitFeasible_top_iff_isPrimalFeasible.mpr huOpt.isPrimalFeasible, fun x hx ↦ ?_⟩
    rw [diagWeightedL1_eq_dotProduct_of_nonneg w (fun i ↦ huOpt.isPrimalFeasible.nonneg i),
      diagWeightedL1_eq_dotProduct_of_nonneg w hx.nonneg]
    exact huOpt.le_dotProduct (isBoxBasisPursuitFeasible_top_iff_isPrimalFeasible.mp hx)

end BoxBasisPursuit

/-! ### 2. Extended-box weighted Lasso and coercive attainment -/

section BoxWeightedLasso
variable {m n : Type*} [Fintype m] [Fintype n]

/-- Box-constrained weighted Lasso objective
$\mathcal{L}_{w, A, b, \alpha}(x) = \frac{1}{2} \|A x - b\|_2^2 + \alpha \Phi_w(x)$. -/
noncomputable def boxWeightedLassoObj (w : n → ℝ) (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (α : ℝ) (x : EuclideanSpace ℝ n) : ℝ :=
  (1 / 2 : ℝ) * ‖WithLp.toLp 2 (A *ᵥ x.ofLp) - b‖ ^ 2 + α * diagWeightedL1 w x

lemma boxWeightedLassoObj_def (w : n → ℝ) (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (α : ℝ) (x : EuclideanSpace ℝ n) :
    boxWeightedLassoObj w A b α x =
      (1 / 2 : ℝ) * ‖WithLp.toLp 2 (A *ᵥ x.ofLp) - b‖ ^ 2 + α * diagWeightedL1 w x := by rfl

@[simp, grind =] lemma boxWeightedLassoObj_zero_var (w : n → ℝ) (A : Matrix m n ℝ)
    (b : EuclideanSpace ℝ m) (α : ℝ) :
    boxWeightedLassoObj w A b α 0 = (1 / 2 : ℝ) * ‖b‖ ^ 2 := by simp [boxWeightedLassoObj]

/-- Global convexity of `boxWeightedLassoObj w A b α` when `w ≥ 0` and `α ≥ 0`. -/
theorem convexOn_boxWeightedLassoObj {w : n → ℝ} (hw : ∀ i, 0 ≤ w i) (A : Matrix m n ℝ)
    (b : EuclideanSpace ℝ m) {α : ℝ} (hα : 0 ≤ α) :
    ConvexOn ℝ Set.univ (boxWeightedLassoObj w A b α) := by
  have hquad : ConvexOn ℝ Set.univ
      (fun x : EuclideanSpace ℝ n ↦ ‖WithLp.toLp 2 (A *ᵥ x.ofLp) - b‖ ^ 2) := by
    simp_rw [← matEucLin_apply]; refine ⟨convex_univ, fun x _ y _ u v hu hv huv ↦ ?_⟩
    simp only [smul_eq_mul]
    have hcomb : matEucLin A (u • x + v • y) - b =
        u • (matEucLin A x - b) + v • (matEucLin A y - b) := by
      rw [map_add, map_smul, map_smul, smul_sub, smul_sub]
      conv_lhs => rw [show b = u • b + v • b by rw [← add_smul, huv, one_smul]]
      abel
    rw [hcomb]; set rx := ‖matEucLin A x - b‖; set ry := ‖matEucLin A y - b‖
    have hnorm : ‖u • (matEucLin A x - b) + v • (matEucLin A y - b)‖ ≤ u * rx + v * ry :=
      (norm_add_le _ _).trans_eq <| by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hu, Real.norm_of_nonneg hv]
    have hsq1 : ‖u • (matEucLin A x - b) + v • (matEucLin A y - b)‖ ^ 2 ≤ (u * rx + v * ry) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have hdiff : u * rx ^ 2 + v * ry ^ 2 - (u * rx + v * ry) ^ 2 = u * v * (rx - ry) ^ 2 := by
      rw [show u * rx ^ 2 + v * ry ^ 2 - (u * rx + v * ry) ^ 2 =
        u * (1 - u) * rx ^ 2 + v * (1 - v) * ry ^ 2 - 2 * u * v * rx * ry by ring,
        show 1 - u = v by linarith, show 1 - v = u by linarith]; ring
    nlinarith [mul_nonneg hu hv, sq_nonneg (rx - ry)]
  exact (hquad.smul (by positivity : (0 : ℝ) ≤ 1 / 2)).add ((convexOn_diagWeightedL1 hw).smul hα)

/-- Global continuity of `boxWeightedLassoObj w A b α` on `EuclideanSpace ℝ n`. -/
@[continuity, fun_prop] theorem continuous_boxWeightedLassoObj (w : n → ℝ) (A : Matrix m n ℝ)
    (b : EuclideanSpace ℝ m) (α : ℝ) : Continuous (boxWeightedLassoObj w A b α) := by
  unfold boxWeightedLassoObj; simp_rw [← matEucLin_apply]
  exact (continuous_const.mul
    ((((matEucLin A).continuous_of_finiteDimensional.sub continuous_const).norm).pow 2)).add
      (continuous_const.mul (continuous_diagWeightedL1 w))

/-- Optimality predicate for a box-constrained weighted Lasso minimizer on
`extendedBox 0 (fun _ ↦ s)`. -/
def IsBoxWeightedLassoMin (w : n → ℝ) (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (α : ℝ)
    (s : EReal) (y : EuclideanSpace ℝ n) : Prop :=
  y ∈ extendedBox 0 (fun _ ↦ s) ∧
    ∀ x ∈ extendedBox 0 (fun _ ↦ s), boxWeightedLassoObj w A b α y ≤ boxWeightedLassoObj w A b α x

lemma isBoxWeightedLassoMin_def (w : n → ℝ) (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (α : ℝ)
    (s : EReal) (y : EuclideanSpace ℝ n) :
    IsBoxWeightedLassoMin w A b α s y =
      (y ∈ extendedBox 0 (fun _ ↦ s) ∧
        ∀ x ∈ extendedBox 0 (fun _ ↦ s),
          boxWeightedLassoObj w A b α y ≤ boxWeightedLassoObj w A b α x) := by rfl

section
variable {w : n → ℝ} {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m} {α : ℝ} {s : EReal}
  {y x : EuclideanSpace ℝ n}

@[simp, grind =] lemma isBoxWeightedLassoMin_iff :
    IsBoxWeightedLassoMin w A b α s y ↔
      y ∈ extendedBox 0 (fun _ ↦ s) ∧
        ∀ x ∈ extendedBox 0 (fun _ ↦ s),
          boxWeightedLassoObj w A b α y ≤ boxWeightedLassoObj w A b α x := by rfl

lemma IsBoxWeightedLassoMin.mem_extendedBox (h : IsBoxWeightedLassoMin w A b α s y) :
    y ∈ extendedBox 0 (fun _ ↦ s) := by exact h.1

lemma IsBoxWeightedLassoMin.nonneg (h : IsBoxWeightedLassoMin w A b α s y) (i : n) :
    0 ≤ y i := by exact (mem_extendedBox_zero_const_iff.mp h.1).1 i

lemma IsBoxWeightedLassoMin.le_bound (h : IsBoxWeightedLassoMin w A b α s y) (i : n) :
    (y i : EReal) ≤ s := by exact (mem_extendedBox_zero_const_iff.mp h.1).2 i

lemma IsBoxWeightedLassoMin.le (hy : IsBoxWeightedLassoMin w A b α s y)
    (hx : x ∈ extendedBox 0 (fun _ ↦ s)) :
    boxWeightedLassoObj w A b α y ≤ boxWeightedLassoObj w A b α x := by exact hy.2 x hx
end

/-- **Lasso weighted-$\ell^1$ comparison bound** against any consistent
`z ∈ extendedBox 0 (fun _ ↦ s)`. -/
theorem IsBoxWeightedLassoMin.diagWeightedL1_le_of_eq {w : n → ℝ}
    {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m} {α : ℝ} (hα : 0 < α) {s : EReal}
    {y z : EuclideanSpace ℝ n} (hy : IsBoxWeightedLassoMin w A b α s y)
    (hz : z ∈ extendedBox 0 (fun _ ↦ s))
    (hAz : WithLp.toLp 2 (A *ᵥ z.ofLp) = b) : diagWeightedL1 w y ≤ diagWeightedL1 w z := by
  have hle := hy.le hz
  rw [boxWeightedLassoObj_def, boxWeightedLassoObj_def, hAz, sub_self, norm_zero] at hle
  have hsq : 0 ≤ (1 / 2 : ℝ) * ‖WithLp.toLp 2 (A *ᵥ y.ofLp) - b‖ ^ 2 := by positivity
  exact le_of_mul_le_mul_left (by linarith) hα

/-- **Lasso residual comparison bound** against any consistent `z ∈ extendedBox 0 (fun _ ↦ s)`. -/
theorem IsBoxWeightedLassoMin.norm_sub_sq_le_of_eq {w : n → ℝ} (hw : ∀ i, 0 ≤ w i)
    {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m} {α : ℝ} (hα : 0 < α) {s : EReal}
    {y z : EuclideanSpace ℝ n} (hy : IsBoxWeightedLassoMin w A b α s y)
    (hz : z ∈ extendedBox 0 (fun _ ↦ s))
    (hAz : WithLp.toLp 2 (A *ᵥ z.ofLp) = b) :
    ‖WithLp.toLp 2 (A *ᵥ y.ofLp) - b‖ ^ 2 ≤ 2 * α * diagWeightedL1 w z := by
  have hle := hy.le hz
  rw [boxWeightedLassoObj_def, boxWeightedLassoObj_def, hAz, sub_self, norm_zero] at hle
  linarith [mul_nonneg hα.le (diagWeightedL1_nonneg hw y)]

/-- **Coercive attainment for box-constrained weighted Lasso** for `w > 0`, `α > 0`, and `s ≥ 0`. -/
theorem exists_isBoxWeightedLassoMin {w : n → ℝ} (hw : ∀ i, 0 < w i) (A : Matrix m n ℝ)
    (b : EuclideanSpace ℝ m) {α : ℝ} (hα : 0 < α) {s : EReal} (hs : (0 : EReal) ≤ s) :
    ∃ y, IsBoxWeightedLassoMin w A b α s y := by
  have h0_mem : (0 : EuclideanSpace ℝ n) ∈ extendedBox 0 (fun _ ↦ s) :=
    mem_extendedBox_zero_const_iff.mpr ⟨fun _ ↦ le_rfl, fun _ ↦ by simpa using hs⟩
  by_cases hn : Nonempty n
  · obtain ⟨i_min, -, hi_min⟩ := Finset.exists_min_image Finset.univ w Finset.univ_nonempty
    have hw_min_pos : 0 < w i_min := hw i_min
    let M : ℝ := boxWeightedLassoObj w A b α 0
    have hM_nonneg : 0 ≤ M := by dsimp [M]; rw [boxWeightedLassoObj_zero_var]; positivity
    let R : ℝ := M / (α * w i_min)
    have h0K : (0 : EuclideanSpace ℝ n) ∈
        extendedBox 0 (fun _ ↦ s) ∩ extendedBox 0 (fun _ ↦ (R : EReal)) :=
      ⟨h0_mem, mem_extendedBox_zero_coe_iff.mpr ⟨fun _ ↦ le_rfl,
        fun _ ↦ div_nonneg hM_nonneg (mul_pos hα hw_min_pos).le⟩⟩
    obtain ⟨y, hyK, hymin⟩ := ((isCompact_zero_coe R).inter_left
      (isClosed_extendedBox 0 _)).exists_isMinOn ⟨0, h0K⟩
        (continuous_boxWeightedLassoObj w A b α).continuousOn
    refine ⟨y, hyK.1, fun x hx ↦ ?_⟩
    by_cases hxR : x ∈ extendedBox 0 (fun _ ↦ (R : EReal))
    · exact hymin ⟨hx, hxR⟩
    · rw [mem_extendedBox_zero_coe_iff, not_and_or] at hxR
      rcases hxR with hneg | hgt
      · exact False.elim (hneg (mem_extendedBox_zero_const_iff.mp hx).1)
      · push Not at hgt; obtain ⟨i₀, hi₀⟩ := hgt
        have hx0 := (mem_extendedBox_zero_const_iff.mp hx).1
        have hsingle : w i₀ * |x i₀| ≤ diagWeightedL1 w x := by
          rw [diagWeightedL1_def]
          exact Finset.single_le_sum (fun j _ ↦ mul_nonneg (hw j).le (abs_nonneg (x j)))
            (Finset.mem_univ i₀)
        have hmin_le : w i_min * x i₀ ≤ w i₀ * |x i₀| := by
          rw [abs_of_nonneg (hx0 i₀)]
          exact mul_le_mul_of_nonneg_right (hi_min i₀ (Finset.mem_univ i₀)) (hx0 i₀)
        have hR_eq : α * (w i_min * R) = M := by
          dsimp [R]; rw [← mul_assoc]; exact mul_div_cancel₀ M (mul_pos hα hw_min_pos).ne'
        have hlt : M < boxWeightedLassoObj w A b α x := calc
          M = α * (w i_min * R) := hR_eq.symm
          _ < α * (w i_min * x i₀) :=
              mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hi₀ hw_min_pos) hα
          _ ≤ α * diagWeightedL1 w x := mul_le_mul_of_nonneg_left (hmin_le.trans hsingle) hα.le
          _ ≤ boxWeightedLassoObj w A b α x := by
              rw [boxWeightedLassoObj_def]
              linarith [show 0 ≤ (1 / 2 : ℝ) * ‖WithLp.toLp 2 (A *ᵥ x.ofLp) - b‖ ^ 2 by positivity]
        exact (hymin h0K).trans hlt.le
  · have : IsEmpty n := not_nonempty_iff.mp hn
    exact ⟨0, h0_mem, fun x _ ↦ by rw [Subsingleton.elim (0 : EuclideanSpace ℝ n) x]⟩

end BoxWeightedLasso

/-! ### 3. Unconditional nonnegative basis pursuit KKT optimality system -/

section NonnegKKT
variable {m n : Type*} [Fintype m] [Fintype n]

/-- Karush–Kuhn–Tucker optimality system for nonnegative weighted basis pursuit (`s = ⊤`). -/
def IsNonnegBasisPursuitKKT (w : n → ℝ) (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (x : EuclideanSpace ℝ n) (lam : EuclideanSpace ℝ m) (μ : EuclideanSpace ℝ n) : Prop :=
  IsBoxBasisPursuitFeasible A b ⊤ x ∧ (∀ i, 0 ≤ μ i) ∧ ⟪x, μ⟫_ℝ = 0 ∧
    (WithLp.toLp 2 (Aᵀ *ᵥ lam.ofLp) + μ) ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ n))
      (fun z ↦ (diagWeightedL1 w z : EReal)) x

lemma isNonnegBasisPursuitKKT_def (w : n → ℝ) (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (x : EuclideanSpace ℝ n) (lam : EuclideanSpace ℝ m) (μ : EuclideanSpace ℝ n) :
    IsNonnegBasisPursuitKKT w A b x lam μ =
      (IsBoxBasisPursuitFeasible A b ⊤ x ∧ (∀ i, 0 ≤ μ i) ∧ ⟪x, μ⟫_ℝ = 0 ∧
        (WithLp.toLp 2 (Aᵀ *ᵥ lam.ofLp) + μ) ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ n))
          (fun z ↦ (diagWeightedL1 w z : EReal)) x) := by rfl

section
variable {w : n → ℝ} {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m} {x : EuclideanSpace ℝ n}
  {lam : EuclideanSpace ℝ m} {μ : EuclideanSpace ℝ n}

@[simp, grind =] lemma isNonnegBasisPursuitKKT_iff :
    IsNonnegBasisPursuitKKT w A b x lam μ ↔
      IsBoxBasisPursuitFeasible A b ⊤ x ∧ (∀ i, 0 ≤ μ i) ∧ ⟪x, μ⟫_ℝ = 0 ∧
        (WithLp.toLp 2 (Aᵀ *ᵥ lam.ofLp) + μ) ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ n))
          (fun z ↦ (diagWeightedL1 w z : EReal)) x := by rfl

lemma IsNonnegBasisPursuitKKT.feasible (h : IsNonnegBasisPursuitKKT w A b x lam μ) :
    IsBoxBasisPursuitFeasible A b ⊤ x := by exact h.1

lemma IsNonnegBasisPursuitKKT.mu_nonneg (h : IsNonnegBasisPursuitKKT w A b x lam μ) (i : n) :
    0 ≤ μ i := by exact h.2.1 i

lemma IsNonnegBasisPursuitKKT.inner_eq_zero (h : IsNonnegBasisPursuitKKT w A b x lam μ) :
    ⟪x, μ⟫_ℝ = 0 := by exact h.2.2.1

lemma IsNonnegBasisPursuitKKT.mem_subdifferential (h : IsNonnegBasisPursuitKKT w A b x lam μ) :
    (WithLp.toLp 2 (Aᵀ *ᵥ lam.ofLp) + μ) ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ n))
      (fun z ↦ (diagWeightedL1 w z : EReal)) x := by exact h.2.2.2

/-- Every orthant multiplier coordinate `μ j` vanishes on `Function.support x`. -/
theorem IsNonnegBasisPursuitKKT.mu_eq_zero_of_mem_support
    (h : IsNonnegBasisPursuitKKT w A b x lam μ) {j : n} (hj : j ∈ Function.support x) :
    μ j = 0 := by
  have hinner := h.inner_eq_zero
  simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real] at hinner
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    mul_nonneg (h.mu_nonneg i) (h.feasible.nonneg i)).mp hinner
  exact (mul_eq_zero.mp (hall j (Finset.mem_univ j))).resolve_right (Function.mem_support.mp hj)

/-- Active-set dual equality: on `Function.support x`, `(Aᵀ *ᵥ lam.ofLp) j = w j`. -/
theorem IsNonnegBasisPursuitKKT.apply_eq_on_support (hw : ∀ i, 0 ≤ w i)
    (h : IsNonnegBasisPursuitKKT w A b x lam μ) :
    ∀ j ∈ Function.support x, (Aᵀ *ᵥ lam.ofLp) j = w j := by
  have hsub := (mem_subdifferential_diagWeightedL1_of_nonneg_iff hw h.feasible.nonneg).mp
    h.mem_subdifferential
  intro j hj; have hgj := hsub.1 j hj
  rw [PiLp.add_apply, h.mu_eq_zero_of_mem_support hj, add_zero] at hgj; exact hgj

/-- Inactive-set dual bound including `μ`: outside `Function.support x`,
`(Aᵀ *ᵥ lam.ofLp) i + μ i ≤ w i`. -/
theorem IsNonnegBasisPursuitKKT.apply_add_mu_le_on_compl (hw : ∀ i, 0 ≤ w i)
    (h : IsNonnegBasisPursuitKKT w A b x lam μ) :
    ∀ i ∈ (Function.support x)ᶜ, (Aᵀ *ᵥ lam.ofLp) i + μ i ≤ w i := fun i hi ↦
  (((mem_subdifferential_diagWeightedL1_of_nonneg_iff hw h.feasible.nonneg).mp
    h.mem_subdifferential).2 i hi).2

/-- Inactive-set dual bound: outside `Function.support x`, `(Aᵀ *ᵥ lam.ofLp) i ≤ w i`. -/
theorem IsNonnegBasisPursuitKKT.apply_le_on_compl (hw : ∀ i, 0 ≤ w i)
    (h : IsNonnegBasisPursuitKKT w A b x lam μ) :
    ∀ i ∈ (Function.support x)ᶜ, (Aᵀ *ᵥ lam.ofLp) i ≤ w i := fun i hi ↦
  by linarith [h.apply_add_mu_le_on_compl hw i hi, h.mu_nonneg i]

/-- Strict dual slackness `(Aᵀ *ᵥ lam.ofLp) i < w i` on `(Function.support x)ᶜ` when `μ > 0`. -/
theorem IsNonnegBasisPursuitKKT.apply_lt_on_compl_of_mu_pos (hw : ∀ i, 0 ≤ w i)
    (h : IsNonnegBasisPursuitKKT w A b x lam μ)
    (hμ : ∀ i ∈ (Function.support x)ᶜ, 0 < μ i) :
    ∀ i ∈ (Function.support x)ᶜ, (Aᵀ *ᵥ lam.ofLp) i < w i := fun i hi ↦
  by linarith [h.apply_add_mu_le_on_compl hw i hi, hμ i hi]
end

private lemma inner_transpose_mulVec_right (A : Matrix m n ℝ)
    (u : EuclideanSpace ℝ n) (lam : EuclideanSpace ℝ m) :
    ⟪u, WithLp.toLp 2 (Aᵀ *ᵥ lam.ofLp)⟫_ℝ = ⟪WithLp.toLp 2 (A *ᵥ u.ofLp), lam⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real]
  change (Aᵀ *ᵥ lam.ofLp) ⬝ᵥ u.ofLp = lam.ofLp ⬝ᵥ (A *ᵥ u.ofLp)
  rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, dotProduct_comm]

/-- **Unconditional strong-duality KKT equivalence for nonnegative weighted basis pursuit:**
for `w ≥ 0`, `x` solves box-constrained weighted basis pursuit at `s = ⊤` if and only if there
exist multipliers `(lam, μ)` satisfying `IsNonnegBasisPursuitKKT w A b x lam μ`. -/
theorem isBoxBasisPursuitSol_top_iff_exists_kkt {w : n → ℝ} (hw : ∀ i, 0 ≤ w i)
    {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m} {x : EuclideanSpace ℝ n} :
    IsBoxBasisPursuitSol w A b ⊤ x ↔
      ∃ (lam : EuclideanSpace ℝ m) (μ : EuclideanSpace ℝ n),
        IsNonnegBasisPursuitKKT w A b x lam μ := by
  refine ⟨fun hxSol ↦ ?_, fun ⟨lam, μ, hkkt⟩ ↦ ⟨hkkt.feasible, fun z hz ↦ ?_⟩⟩
  · have hxLP : LinearProgramming.IsPrimalOptimal A b.ofLp w x.ofLp := by
      refine ⟨isBoxBasisPursuitFeasible_top_iff_isPrimalFeasible.mp hxSol.feasible, fun u hu ↦ ?_⟩
      have hle := hxSol.le (isBoxBasisPursuitFeasible_top_iff_isPrimalFeasible.mpr hu)
      rwa [diagWeightedL1_eq_dotProduct_of_nonneg w hxSol.feasible.nonneg,
        diagWeightedL1_eq_dotProduct_of_nonneg w (fun i ↦ hu.nonneg i)] at hle
    obtain ⟨y, hyDual, hEq⟩ := LinearProgramming.exists_isDualFeasible_of_isPrimalOptimal hxLP
    let lam : EuclideanSpace ℝ m := WithLp.toLp 2 y
    let μ : EuclideanSpace ℝ n := WithLp.toLp 2 w - WithLp.toLp 2 (Aᵀ *ᵥ lam.ofLp)
    refine ⟨lam, μ, hxSol.feasible, fun i ↦ sub_nonneg.mpr (hyDual.le i), ?_, ?_⟩
    · rw [inner_sub_right, inner_transpose_mulVec_right, hxSol.feasible.toEuclideanLin_eq]
      have h1 : ⟪x, WithLp.toLp 2 w⟫_ℝ = w ⬝ᵥ x.ofLp := by simp [PiLp.inner_apply, dotProduct]
      have h2 : ⟪b, lam⟫_ℝ = b.ofLp ⬝ᵥ y := by simp [lam, PiLp.inner_apply, dotProduct, mul_comm]
      rw [h1, h2, hEq, sub_self]
    · rw [add_sub_cancel, mem_subdifferential_diagWeightedL1_iff hw]
      intro i; change |w i| ≤ w i ∧ w i * x i = w i * |x i|
      rw [abs_of_nonneg (hw i), abs_of_nonneg (hxSol.feasible.nonneg i)]; exact ⟨le_rfl, rfl⟩
  · have hsub := (TauCeti.mem_subdifferential_coe_iff (innerₗ (EuclideanSpace ℝ n))
      (diagWeightedL1 w)).mp hkkt.mem_subdifferential z
    simp only [innerₗ_apply_apply] at hsub
    have hadj : ⟪z - x, WithLp.toLp 2 (Aᵀ *ᵥ lam.ofLp)⟫_ℝ = 0 := by
      rw [inner_transpose_mulVec_right]
      have hdiff : WithLp.toLp 2 (A *ᵥ (z - x).ofLp) =
          WithLp.toLp 2 (A *ᵥ z.ofLp) - WithLp.toLp 2 (A *ᵥ x.ofLp) := by
        ext i; simp [Matrix.mulVec_sub]
      rw [hdiff, hz.toEuclideanLin_eq, hkkt.feasible.toEuclideanLin_eq, sub_self, inner_zero_left]
    have hzmu : 0 ≤ ⟪z, μ⟫_ℝ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real]
      exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hkkt.mu_nonneg i) (hz.nonneg i)
    rw [inner_add_right, hadj, zero_add, inner_sub_left, hkkt.inner_eq_zero, sub_zero] at hsub
    linarith

end NonnegKKT

/-! ### 4. Concrete `Fin 2` and `Fin 3` positive and negative separation witnesses -/

section Witnesses

private def exMat : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) ∨ j = 2 then 1 else 0

private noncomputable def exRhs : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ ↦ 1

private def exW : Fin 3 → ℝ := fun j ↦ if j = 2 then 3 else 2

private noncomputable def exSol : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]

private noncomputable def exSubopt : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 0]

private lemma exW_pos (j : Fin 3) : 0 < exW j := by fin_cases j <;> norm_num [exW]

private lemma exW_nonneg (j : Fin 3) : 0 ≤ exW j := (exW_pos j).le

private lemma exSol_feas_one : IsBoxBasisPursuitFeasible exMat exRhs 1 exSol :=
  ⟨mem_extendedBox_zero_coe_iff.mpr ⟨fun j ↦ by fin_cases j <;> norm_num [exSol],
      fun j ↦ by fin_cases j <;> norm_num [exSol]⟩,
    by ext i; fin_cases i <;> norm_num [exMat, exRhs, exSol, Matrix.mulVec,
      dotProduct, Fin.sum_univ_three]⟩

private lemma exSubopt_feas_one : IsBoxBasisPursuitFeasible exMat exRhs 1 exSubopt :=
  ⟨mem_extendedBox_zero_coe_iff.mpr ⟨fun j ↦ by fin_cases j <;> norm_num [exSubopt],
      fun j ↦ by fin_cases j <;> norm_num [exSubopt]⟩,
    by ext i; fin_cases i <;> norm_num [exMat, exRhs, exSubopt, Matrix.mulVec,
      dotProduct, Fin.sum_univ_three]⟩

private lemma exKKT :
    IsNonnegBasisPursuitKKT exW exMat exRhs exSol
      (WithLp.toLp 2 ![3 / 2, 3 / 2]) (WithLp.toLp 2 ![1 / 2, 1 / 2, 0]) := by
  let lam : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 2, 3 / 2]
  let μ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 / 2, 1 / 2, 0]
  refine ⟨exSol_feas_one.mono_bound le_top, fun j ↦ by fin_cases j <;> norm_num,
    by simp [exSol, PiLp.inner_apply, Fin.sum_univ_three], ?_⟩
  rw [mem_subdifferential_diagWeightedL1_iff exW_nonneg]; intro j
  have hg : (WithLp.toLp 2 (exMatᵀ *ᵥ lam.ofLp) + μ) j = exW j := by
    fin_cases j <;>
      norm_num [exMat, lam, μ, exW, Matrix.mulVec, dotProduct, Matrix.vecHead, Matrix.vecTail]
  change |(WithLp.toLp 2 (exMatᵀ *ᵥ lam.ofLp) + μ) j| ≤ exW j ∧
    (WithLp.toLp 2 (exMatᵀ *ᵥ lam.ofLp) + μ) j * exSol j = exW j * |exSol j|
  rw [hg]; fin_cases j <;> norm_num [exW, exSol]

/-- Positive `Fin 3` witness inhabiting `IsNonnegBasisPursuitKKT` on an underdetermined $2 \times 3$
linear system with strict off-support slack. -/
theorem exists_isNonnegBasisPursuitKKT_fin3 :
    ∃ (w : Fin 3 → ℝ) (A : Matrix (Fin 2) (Fin 3) ℝ) (b lam : EuclideanSpace ℝ (Fin 2))
      (x μ : EuclideanSpace ℝ (Fin 3)),
      (∀ i, 0 < w i) ∧ x ≠ 0 ∧ IsNonnegBasisPursuitKKT w A b x lam μ := by
  refine ⟨exW, exMat, exRhs, _, exSol, _, exW_pos, fun h0 ↦ ?_, exKKT⟩
  have h := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h0; norm_num [exSol] at h

/-- Positive `Fin 3` witness solving box-constrained weighted basis pursuit at both `s = 1` and
`s = ⊤`. -/
theorem exists_isBoxBasisPursuitSol_one_and_top_fin3 :
    ∃ (w : Fin 3 → ℝ) (A : Matrix (Fin 2) (Fin 3) ℝ) (b : EuclideanSpace ℝ (Fin 2))
      (x : EuclideanSpace ℝ (Fin 3)),
      (∀ i, 0 < w i) ∧ IsBoxBasisPursuitSol w A b 1 x ∧ IsBoxBasisPursuitSol w A b ⊤ x := by
  have htop : IsBoxBasisPursuitSol exW exMat exRhs ⊤ exSol :=
    (isBoxBasisPursuitSol_top_iff_exists_kkt exW_nonneg).mpr ⟨_, _, exKKT⟩
  exact ⟨exW, exMat, exRhs, exSol, exW_pos,
    htop.of_le_bound le_top exSol_feas_one.mem_extendedBox, htop⟩

private lemma exSubopt_not_sol_one :
    ¬ IsBoxBasisPursuitSol exW exMat exRhs 1 exSubopt := fun hsol ↦ by
  have hle := hsol.le exSol_feas_one
  have h1 : diagWeightedL1 exW exSubopt = 4 := by
    rw [diagWeightedL1_def, Fin.sum_univ_three]; norm_num [exW, exSubopt]
  have h2 : diagWeightedL1 exW exSol = 3 := by
    rw [diagWeightedL1_def, Fin.sum_univ_three]; norm_num [exW, exSol]
  linarith

/-- Negative `Fin 3` witness separating feasible points from optimal basis pursuit solutions at
`s = 1` and `s = ⊤`. -/
theorem exists_feasible_not_isBoxBasisPursuitSol_fin3 :
    ∃ (w : Fin 3 → ℝ) (A : Matrix (Fin 2) (Fin 3) ℝ) (b : EuclideanSpace ℝ (Fin 2))
      (x : EuclideanSpace ℝ (Fin 3)),
      (∀ i, 0 < w i) ∧ IsBoxBasisPursuitFeasible A b 1 x ∧
        ¬ IsBoxBasisPursuitSol w A b 1 x ∧ ¬ IsBoxBasisPursuitSol w A b ⊤ x :=
  ⟨exW, exMat, exRhs, exSubopt, exW_pos, exSubopt_feas_one, exSubopt_not_sol_one, fun htop ↦
    exSubopt_not_sol_one (htop.of_le_bound le_top exSubopt_feas_one.mem_extendedBox)⟩

/-- Negative `Fin 3` witness separating primal feasibility from `IsNonnegBasisPursuitKKT`. -/
theorem exists_feasible_not_isNonnegBasisPursuitKKT_fin3 :
    ∃ (w : Fin 3 → ℝ) (A : Matrix (Fin 2) (Fin 3) ℝ) (b : EuclideanSpace ℝ (Fin 2))
      (x : EuclideanSpace ℝ (Fin 3)),
      (∀ i, 0 < w i) ∧ IsBoxBasisPursuitFeasible A b ⊤ x ∧
        ¬ ∃ lam μ, IsNonnegBasisPursuitKKT w A b x lam μ := by
  refine ⟨exW, exMat, exRhs, exSubopt, exW_pos, exSubopt_feas_one.mono_bound le_top, ?_⟩
  rw [← isBoxBasisPursuitSol_top_iff_exists_kkt exW_nonneg]
  exact fun htop ↦ exSubopt_not_sol_one (htop.of_le_bound le_top exSubopt_feas_one.mem_extendedBox)

private def lassoW : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 else 2

private noncomputable def lassoB : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i ↦ if i = 0 then 3 else -1

private noncomputable def lassoY : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun j ↦ if j = 0 then 1 else 0

private lemma norm_sq_fin2 (u : EuclideanSpace ℝ (Fin 2)) : ‖u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

private lemma lassoY_val : boxWeightedLassoObj lassoW 1 lassoB 1 lassoY = 7 / 2 := by
  rw [boxWeightedLassoObj_def, norm_sq_fin2, diagWeightedL1_def, Fin.sum_univ_two]
  norm_num [lassoW, lassoB, lassoY]

/-- Combined positive and negative `Fin 2` witness for `IsBoxWeightedLassoMin` at finite bound
`s = 1`, separating the boundary-active minimizer `(1, 0)` from the feasible origin `(0, 0)`. -/
theorem exists_isBoxWeightedLassoMin_and_not_zero_fin2 :
    ∃ (w : Fin 2 → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) (b y : EuclideanSpace ℝ (Fin 2)),
      (∀ i, 0 < w i) ∧ IsBoxWeightedLassoMin w A b 1 1 y ∧
        (0 : EuclideanSpace ℝ (Fin 2)) ∈ extendedBox 0 (fun _ ↦ (1 : EReal)) ∧
        ¬ IsBoxWeightedLassoMin w A b 1 1 0 := by
  have hy_min : IsBoxWeightedLassoMin lassoW 1 lassoB 1 1 lassoY := by
    refine ⟨mem_extendedBox_zero_coe_iff.mpr ⟨fun j ↦ by fin_cases j <;> norm_num [lassoY],
      fun j ↦ by fin_cases j <;> norm_num [lassoY]⟩, fun x hx ↦ ?_⟩
    obtain ⟨hx0, hx1⟩ := mem_extendedBox_zero_coe_iff.mp hx
    have hx_val : boxWeightedLassoObj lassoW 1 lassoB 1 x =
        (1 / 2 : ℝ) * ((x 0 - 3) ^ 2 + (x 1 + 1) ^ 2) + (x 0 + 2 * x 1) := by
      rw [boxWeightedLassoObj_def, norm_sq_fin2, diagWeightedL1_def, Fin.sum_univ_two]
      have h0 : (WithLp.toLp 2 ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x.ofLp) - lassoB) 0 =
          x 0 - 3 := by simp [lassoB]
      have h1 : (WithLp.toLp 2 ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x.ofLp) - lassoB) 1 =
          x 1 + 1 := by simp [lassoB, sub_neg_eq_add]
      rw [h0, h1, abs_of_nonneg (hx0 0), abs_of_nonneg (hx0 1)]; norm_num [lassoW]
    rw [lassoY_val, hx_val]; nlinarith [hx1 0, hx0 1, sq_nonneg (x 1),
      mul_nonneg (show 0 ≤ 1 - x 0 by linarith [hx1 0]) (show 0 ≤ 3 - x 0 by linarith [hx1 0])]
  refine ⟨lassoW, 1, lassoB, lassoY, fun j ↦ by fin_cases j <;> norm_num [lassoW], hy_min,
    mem_extendedBox_zero_coe_iff.mpr ⟨fun _ ↦ le_rfl, fun _ ↦ zero_le_one⟩, fun h0 ↦ ?_⟩
  have hle := h0.le hy_min.mem_extendedBox
  have h0_val : boxWeightedLassoObj lassoW 1 lassoB 1 0 = 5 := by
    rw [boxWeightedLassoObj_zero_var, norm_sq_fin2]; norm_num [lassoB]
  linarith [lassoY_val]

end Witnesses

end Optimization
