module

public import PaperLib.Probability.Decision.MarkovDecisionProcess.UnichainLP

import Mathlib.Analysis.Convex.Continuous

/-!
# Parametric Linear Programming and Critical-Point Sensitivity for Unichain MDPs

Parametric standard-form linear programming over `ℝ` and exact critical-point sensitivity
analysis for finite unichain average-cost Markov decision processes (MDPs) under affine cost
perturbations `c₀ + y • c₁` (`y : ℝ`):

1. **Abstract parametric standard-form LP (`namespace LinearProgramming`)**:
   parametric objective `paramLPObj`, optimal-value function `paramLPVal`, `IsLeast`/`csInf`
   characterizations, global concavity `concaveOn_paramLPVal`, and global continuity
   `continuous_paramLPVal`.
2. **Unichain MDP basis matrix, constant shifts, and relative advantage
   (`namespace ProbabilityTheory`)**: constant-shift invariance of `unichainPotential` and
   `unichainReducedCost` (`unichainPotential_const`, `unichainReducedCost_const_self`,
   `unichainReducedCost_add_const`), policy basis submatrix `unichainPolicyBasisMatrix` with
   `(B_d)ᵀ = 1 - P^d + 1 1ᵀ`, invertibility `isUnit_unichainPolicyBasisMatrix`, and dual multiplier
   formula `v_d = (B_d⁻¹)ᵀ *ᵥ c_d`, plus relative advantage `unichainAdvantage` and its exact
   duality `unichainReducedCost = -unichainAdvantage`.
3. **Linear parametric cost `c₀ + y • c₁` on unichain MDPs**: linearity of shifted potentials and
   reduced costs (`unichainPotential_linear`, `unichainReducedCost_linear_potential`), exact
   `EReal` critical-point endpoints (`unichainParamLower`, `unichainParamUpper`), interval
   characterization of dual feasibility (`isDualFeasible_unichainPotential_linear_iff`),
   critical-point partitions on `[⊥, ⊤]` (`exists_critical_intervals_unichain_linear_ereal`)
   and `[a, b]` (`exists_critical_intervals_unichain_linear_Icc`), and global concavity, continuity,
   and piecewise affinity of `y ↦ optimalAverageCost hU (c₀ + y • c₁)`.
4. **Sharp `[Nontrivial]` `Fin 2 × Bool` witnesses**: two-piece parametric unichain MDP on
   `absorbentUnichainMDP` with interior switch point `y_c = 1` (`min y 1`), and an everywhere
   dual-infeasible witness with `ζ₁ = 0` and `0 < ζ₀`.

## Main declarations

* `LinearProgramming.paramLPObj`, `LinearProgramming.paramLPVal`,
  `LinearProgramming.concaveOn_paramLPVal`, `LinearProgramming.continuous_paramLPVal`.
* `ProbabilityTheory.unichainPotential_const`, `ProbabilityTheory.unichainReducedCost_const_self`,
  `ProbabilityTheory.unichainReducedCost_add_const`,
  `ProbabilityTheory.unichainPolicyBasisMatrix`,
  `ProbabilityTheory.transpose_unichainPolicyBasisMatrix`,
  `ProbabilityTheory.isUnit_unichainPolicyBasisMatrix`,
  `ProbabilityTheory.inv_transpose_unichainPolicyBasisMatrix`,
  `ProbabilityTheory.unichainPotential_eq_inv_transpose_basis_mulVec`,
  `ProbabilityTheory.unichainAdvantage`, `ProbabilityTheory.unichainAdvantage_eq_unichainPotential`,
  `ProbabilityTheory.unichainReducedCost_eq_neg_unichainAdvantage`,
  `ProbabilityTheory.unichainAdvantage_lt_zero_iff_unichainReducedCost_pos`.
* `ProbabilityTheory.unichainPotential_linear`,
  `ProbabilityTheory.unichainReducedCost_linear_potential`,
  `ProbabilityTheory.unichainParamLower`, `ProbabilityTheory.unichainParamUpper`,
  `ProbabilityTheory.isDualFeasible_unichainPotential_linear_iff`,
  `ProbabilityTheory.exists_isDualFeasible_unichainPotential_linear`,
  `ProbabilityTheory.exists_critical_intervals_unichain_linear_ereal`,
  `ProbabilityTheory.exists_critical_intervals_unichain_linear_Icc`,
  `ProbabilityTheory.optimalAverageCost_linear_eq_paramLPVal`,
  `ProbabilityTheory.concaveOn_optimalAverageCost_linear`,
  `ProbabilityTheory.continuous_optimalAverageCost_linear`,
  `ProbabilityTheory.optimalAverageCost_linear_eq_affine_on`.
* `ProbabilityTheory.absorbentUnichainMDP_param_switch_witness`,
  `ProbabilityTheory.absorbentUnichainMDP_param_infeasible_witness`.

## References

* Li Xia, Shuai Ma, *Global Algorithms for Mean-Variance Optimization in Markov Decision
  Processes*, arXiv:2302.13710 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset ProbabilityTheory Topology
open scoped BigOperators Matrix Topology

/-! ### Part 1: Abstract Parametric Standard-Form Linear Programming -/

namespace LinearProgramming

section ParametricStandardLP

variable {m n : Type*} [Fintype n]

/-- Linearly parameterized objective `(c₀ + y • c₁) ⬝ᵥ x` at parameter `y : ℝ`. -/
def paramLPObj (c₀ c₁ : n → ℝ) (y : ℝ) (x : n → ℝ) : ℝ :=
  (c₀ + y • c₁) ⬝ᵥ x

/-- Definitional equality for `LinearProgramming.paramLPObj`. -/
lemma paramLPObj_def (c₀ c₁ : n → ℝ) (y : ℝ) (x : n → ℝ) :
    paramLPObj c₀ c₁ y x = (c₀ + y • c₁) ⬝ᵥ x := rfl

/-- Expanded evaluation of `LinearProgramming.paramLPObj`. -/
@[simp, grind =]
lemma paramLPObj_apply (c₀ c₁ : n → ℝ) (y : ℝ) (x : n → ℝ) :
    paramLPObj c₀ c₁ y x = c₀ ⬝ᵥ x + y * (c₁ ⬝ᵥ x) := by
  rw [paramLPObj_def, add_dotProduct, smul_dotProduct, smul_eq_mul]

/-- Optimal value function `y ↦ inf { (c₀ + y • c₁) ⬝ᵥ x | A *ᵥ x = b, x ≥ 0 }` of a
parametric standard-form linear program over `ℝ`. -/
noncomputable def paramLPVal (A : Matrix m n ℝ) (b : m → ℝ) (c₀ c₁ : n → ℝ) (y : ℝ) : ℝ :=
  sInf ((fun x ↦ (c₀ + y • c₁) ⬝ᵥ x) '' {x | IsPrimalFeasible A b x})

/-- Definitional equality for `LinearProgramming.paramLPVal`. -/
lemma paramLPVal_def (A : Matrix m n ℝ) (b : m → ℝ) (c₀ c₁ : n → ℝ) (y : ℝ) :
    paramLPVal A b c₀ c₁ y =
      sInf ((fun x ↦ (c₀ + y • c₁) ⬝ᵥ x) '' {x | IsPrimalFeasible A b x}) := rfl

/-- Characterization of `paramLPVal` as `sInf` of the image of `paramLPObj`. -/
lemma paramLPVal_eq_sInf_paramLPObj (A : Matrix m n ℝ) (b : m → ℝ) (c₀ c₁ : n → ℝ) (y : ℝ) :
    paramLPVal A b c₀ c₁ y = sInf (paramLPObj c₀ c₁ y '' {x | IsPrimalFeasible A b x}) := rfl

/-- Upper bound on `paramLPVal` by any primal-feasible vector `x`, guarded by `BddBelow`. -/
theorem paramLPVal_le_of_isPrimalFeasible {A : Matrix m n ℝ} {b : m → ℝ} {c₀ c₁ : n → ℝ} {y : ℝ}
    (hbdd : BddBelow ((fun x ↦ (c₀ + y • c₁) ⬝ᵥ x) '' {x | IsPrimalFeasible A b x}))
    {x : n → ℝ} (hx : IsPrimalFeasible A b x) :
    paramLPVal A b c₀ c₁ y ≤ (c₀ + y • c₁) ⬝ᵥ x :=
  csInf_le hbdd ⟨x, hx, rfl⟩

/-- Lower bound on `paramLPVal` from a uniform lower bound over all primal-feasible vectors,
guarded by primal feasibility. -/
theorem le_paramLPVal_of_forall {A : Matrix m n ℝ} {b : m → ℝ} {c₀ c₁ : n → ℝ} {y r : ℝ}
    (hfeas : ∃ x, IsPrimalFeasible A b x)
    (hle : ∀ x, IsPrimalFeasible A b x → r ≤ (c₀ + y • c₁) ⬝ᵥ x) :
    r ≤ paramLPVal A b c₀ c₁ y := by
  obtain ⟨x₀, hx₀⟩ := hfeas
  refine le_csInf ⟨(c₀ + y • c₁) ⬝ᵥ x₀, x₀, hx₀, rfl⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  exact hle x hx

/-- Identification of `paramLPVal` from an `IsLeast` witness. -/
theorem paramLPVal_eq_of_isLeast {A : Matrix m n ℝ} {b : m → ℝ} {c₀ c₁ : n → ℝ} {y v : ℝ}
    (hv : IsLeast ((fun x ↦ (c₀ + y • c₁) ⬝ᵥ x) '' {x | IsPrimalFeasible A b x}) v) :
    paramLPVal A b c₀ c₁ y = v :=
  hv.csInf_eq

/-- Identification of `paramLPVal` from a primal-optimal vector `x`. -/
theorem paramLPVal_eq_of_isPrimalOptimal {A : Matrix m n ℝ} {b : m → ℝ} {c₀ c₁ : n → ℝ} {y : ℝ}
    {x : n → ℝ} (hx : IsPrimalOptimal A b (c₀ + y • c₁) x) :
    paramLPVal A b c₀ c₁ y = (c₀ + y • c₁) ⬝ᵥ x :=
  paramLPVal_eq_of_isLeast ⟨⟨x, hx.isPrimalFeasible, rfl⟩, by
    rintro _ ⟨x', hx', rfl⟩; exact hx.le_dotProduct hx'⟩

/-- Global concavity of the parametric standard-form LP optimal value function `paramLPVal` when
the feasible region is nonempty and every objective image is bounded below. -/
theorem concaveOn_paramLPVal (A : Matrix m n ℝ) (b : m → ℝ) (c₀ c₁ : n → ℝ)
    (hfeas : ∃ x, IsPrimalFeasible A b x)
    (hbdd : ∀ y : ℝ, BddBelow ((fun x ↦ (c₀ + y • c₁) ⬝ᵥ x) '' {x | IsPrimalFeasible A b x})) :
    ConcaveOn ℝ Set.univ (paramLPVal A b c₀ c₁) := by
  refine ⟨convex_univ, fun y₁ _ y₂ _ a bw ha hbw hab ↦ ?_⟩
  simp only [smul_eq_mul]
  refine le_paramLPVal_of_forall hfeas fun x hx ↦ ?_
  have h1 := mul_le_mul_of_nonneg_left (paramLPVal_le_of_isPrimalFeasible (hbdd y₁) hx) ha
  have h2 := mul_le_mul_of_nonneg_left (paramLPVal_le_of_isPrimalFeasible (hbdd y₂) hx) hbw
  have hlin : a * ((c₀ + y₁ • c₁) ⬝ᵥ x) + bw * ((c₀ + y₂ • c₁) ⬝ᵥ x) =
      (c₀ + (a * y₁ + bw * y₂) • c₁) ⬝ᵥ x := by
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]
    calc a * (c₀ ⬝ᵥ x + y₁ * (c₁ ⬝ᵥ x)) + bw * (c₀ ⬝ᵥ x + y₂ * (c₁ ⬝ᵥ x))
        = (a + bw) * (c₀ ⬝ᵥ x) + (a * y₁ + bw * y₂) * (c₁ ⬝ᵥ x) := by ring
      _ = c₀ ⬝ᵥ x + (a * y₁ + bw * y₂) * (c₁ ⬝ᵥ x) := by rw [hab, one_mul]
  linarith

/-- Global continuity of the parametric standard-form LP optimal value function `paramLPVal`
over `ℝ` when the feasible region is nonempty and every objective image is bounded below. -/
theorem continuous_paramLPVal (A : Matrix m n ℝ) (b : m → ℝ) (c₀ c₁ : n → ℝ)
    (hfeas : ∃ x, IsPrimalFeasible A b x)
    (hbdd : ∀ y : ℝ, BddBelow ((fun x ↦ (c₀ + y • c₁) ⬝ᵥ x) '' {x | IsPrimalFeasible A b x})) :
    Continuous (paramLPVal A b c₀ c₁) :=
  continuousOn_univ.mp ((concaveOn_paramLPVal A b c₀ c₁ hfeas hbdd).continuousOn isOpen_univ)

end ParametricStandardLP

end LinearProgramming

/-! ### Part 2: Unichain Basis Matrix, Constant Shifts, and Relative Advantage -/

namespace ProbabilityTheory

section ConstantShiftsAndLinearity

section PolicyCostHelpers

variable {S A : Type*} [Fintype A]

private lemma mdpPolicyCost_const (α : ℝ) {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π) :
    mdpPolicyCost (fun _ _ ↦ α) π = fun _ ↦ α := by
  ext s
  simp [mdpPolicyCost_apply, ← Finset.mul_sum, hπ.row_sum s]

private lemma mdpPolicyCost_add' (c₁ c₂ : S → A → ℝ) (π : Matrix S A ℝ) :
    mdpPolicyCost (c₁ + c₂) π = mdpPolicyCost c₁ π + mdpPolicyCost c₂ π := by
  ext s
  simp [mdpPolicyCost_apply, add_mul, Finset.sum_add_distrib]

private lemma mdpPolicyCost_smul' (r : ℝ) (c : S → A → ℝ) (π : Matrix S A ℝ) :
    mdpPolicyCost (r • c) π = r • mdpPolicyCost c π := by
  ext s
  simp [mdpPolicyCost_apply, Finset.mul_sum, mul_assoc]

end PolicyCostHelpers

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]

/-- Additivity of `policyAverageCost` in the cost function `c`. -/
theorem policyAverageCost_add {P : S → A → S → ℝ} (c₁ c₂ : S → A → ℝ) {π : Matrix S A ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    policyAverageCost (c₁ + c₂) hPπ = policyAverageCost c₁ hPπ + policyAverageCost c₂ hPπ := by
  simp only [policyAverageCost_def, mdpPolicyCost_add', Pi.add_apply, mul_add,
    Finset.sum_add_distrib]

/-- Scalar homogeneity of `policyAverageCost` in the cost function `c`. -/
theorem policyAverageCost_smul {P : S → A → S → ℝ} (r : ℝ) (c : S → A → ℝ) {π : Matrix S A ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    policyAverageCost (r • c) hPπ = r * policyAverageCost c hPπ := by
  simp only [policyAverageCost_def, mdpPolicyCost_smul', Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ by ring

/-- Affine linearity of `policyAverageCost` under `c₀ + y • c₁`. -/
theorem policyAverageCost_linear {P : S → A → S → ℝ} (c₀ c₁ : S → A → ℝ) (y : ℝ)
    {π : Matrix S A ℝ} (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    policyAverageCost (c₀ + y • c₁) hPπ =
      policyAverageCost c₀ hPπ + y * policyAverageCost c₁ hPπ := by
  rw [policyAverageCost_add, policyAverageCost_smul]

/-- Shifted potential of a constant cost `fun _ _ ↦ α` under any row-stochastic unichain
policy `π` is the uniform vector `fun _ ↦ α / Fintype.card S`. -/
theorem unichainPotential_const_of_isStochasticMatrix {P : S → A → S → ℝ} (α : ℝ)
    {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π)
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    unichainPotential (fun _ _ ↦ α) hPπ = fun _ ↦ α / Fintype.card S := by
  have : Nonempty S := hPπ.nonempty
  have hcard : (Fintype.card S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let B : Matrix S S ℝ :=
    1 - mdpPolicyTransitionMatrix P π + Matrix.of fun _ _ : S ↦ (1 : ℝ)
  have hB_mul : B *ᵥ (fun _ : S ↦ α / Fintype.card S) = mdpPolicyCost (fun _ _ ↦ α) π := by
    rw [mdpPolicyCost_const α hπ]
    ext s
    rw [Matrix.mulVec, dotProduct]
    have hterm (s' : S) :
        B s s' * (α / Fintype.card S) =
          (if s = s' then α / Fintype.card S else 0) -
            mdpPolicyTransitionMatrix P π s s' * (α / Fintype.card S) + α / Fintype.card S := by
      simp only [B, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply]
      split_ifs <;> ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.sum_mul,
      hPπ.isStochasticMatrix.row_sum s, one_mul, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_div_cancel₀ _ hcard]
    ring
  calc unichainPotential (fun _ _ ↦ α) hPπ
      = B⁻¹ *ᵥ (B *ᵥ fun _ : S ↦ α / Fintype.card S) := by rw [unichainPotential_def, hB_mul]
    _ = (B⁻¹ * B) *ᵥ fun _ : S ↦ α / Fintype.card S := Matrix.mulVec_mulVec _ _ _
    _ = fun _ : S ↦ α / Fintype.card S := by
        rw [hPπ.inv_mul_one_sub_add_ones, Matrix.one_mulVec]

/-- Shifted potential of a constant cost `fun _ _ ↦ α` under a deterministic unichain rule `d`
equals `fun _ ↦ α / Fintype.card S`. -/
theorem unichainPotential_const {P : S → A → S → ℝ} (α : ℝ) {d : S → A}
    (hPd : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)).IsUnichain) :
    unichainPotential (fun _ _ ↦ α) hPd = fun _ ↦ α / Fintype.card S :=
  unichainPotential_const_of_isStochasticMatrix α
    (isStochasticMatrix_deterministicPolicyMatrix d) hPd

/-- Constant-cost self reduced-cost vanishing for any row-stochastic unichain policy `π` on an
MDP transition kernel `P`. -/
theorem unichainReducedCost_const_self_of_isStochasticMatrix {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (α : ℝ) {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π)
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    unichainReducedCost P (fun _ _ ↦ α) (unichainPotential (fun _ _ ↦ α) hPπ) = 0 := by
  have : Nonempty S := hPπ.nonempty
  have hcard : (Fintype.card S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [unichainPotential_const_of_isStochasticMatrix α hπ hPπ]
  ext sa
  rw [unichainReducedCost_eq, Pi.zero_apply]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hcard,
    ← Finset.sum_mul, hP.sum_eq_one sa.1 sa.2, one_mul]
  ring

/-- Constant-cost self reduced-cost vanishing for a deterministic unichain rule `d` on an MDP
transition kernel `P`. -/
theorem unichainReducedCost_const_self {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (α : ℝ) {d : S → A}
    (hPd : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)).IsUnichain) :
    unichainReducedCost P (fun _ _ ↦ α) (unichainPotential (fun _ _ ↦ α) hPd) = 0 :=
  unichainReducedCost_const_self_of_isStochasticMatrix hP α
    (isStochasticMatrix_deterministicPolicyMatrix d) hPd

/-- Constant-shift invariance of `unichainReducedCost` for any row-stochastic unichain policy `π`
on an MDP transition kernel `P`. -/
theorem unichainReducedCost_add_const_of_isStochasticMatrix {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (c : S → A → ℝ) (α : ℝ) {π : Matrix S A ℝ}
    (hπ : IsStochasticMatrix π) (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    unichainReducedCost P (fun s a ↦ c s a + α)
        (unichainPotential (fun s a ↦ c s a + α) hPπ) =
      unichainReducedCost P c (unichainPotential c hPπ) := by
  have hc : (fun s a ↦ c s a + α) = c + fun _ _ ↦ α := rfl
  rw [hc, unichainPotential_add, unichainReducedCost_add,
    unichainReducedCost_const_self_of_isStochasticMatrix hP α hπ hPπ, add_zero]

/-- Constant-shift invariance of `unichainReducedCost` for any deterministic unichain rule `d` on
an MDP transition kernel `P`. -/
theorem unichainReducedCost_add_const {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (c : S → A → ℝ) (α : ℝ) {d : S → A}
    (hPd : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)).IsUnichain) :
    unichainReducedCost P (fun s a ↦ c s a + α)
        (unichainPotential (fun s a ↦ c s a + α) hPd) =
      unichainReducedCost P c (unichainPotential c hPd) :=
  unichainReducedCost_add_const_of_isStochasticMatrix hP c α
    (isStochasticMatrix_deterministicPolicyMatrix d) hPd

end ConstantShiftsAndLinearity

section PolicyBasisMatrix

/-- Square basis submatrix `B_d ∈ ℝ^{S × S}` obtained by restricting the augmented occupancy LP
matrix `unichainOccupancyLPMatrix P` to the columns `{(j, d j) | j ∈ S}` of a deterministic
decision rule `d : S → A`. -/
def unichainPolicyBasisMatrix {S A : Type*} [DecidableEq S] (P : S → A → S → ℝ)
    (d : S → A) : Matrix S S ℝ :=
  Matrix.of fun i j ↦ unichainOccupancyLPMatrix P i (j, d j)

/-- Definitional equality for `ProbabilityTheory.unichainPolicyBasisMatrix`. -/
lemma unichainPolicyBasisMatrix_def {S A : Type*} [DecidableEq S] (P : S → A → S → ℝ)
    (d : S → A) :
    unichainPolicyBasisMatrix P d =
      Matrix.of fun i j ↦ unichainOccupancyLPMatrix P i (j, d j) := rfl

/-- Entrywise evaluation of `ProbabilityTheory.unichainPolicyBasisMatrix`. -/
@[simp, grind =]
lemma unichainPolicyBasisMatrix_apply {S A : Type*} [DecidableEq S] (P : S → A → S → ℝ)
    (d : S → A) (i j : S) :
    unichainPolicyBasisMatrix P d i j = unichainOccupancyLPMatrix P i (j, d j) := rfl

/-- Transpose identity `(B_d)ᵀ = I - P^d + 1 1ᵀ` relating the basis submatrix of a deterministic
policy `d` to its shifted unichain transition matrix. -/
theorem transpose_unichainPolicyBasisMatrix {S A : Type*} [DecidableEq S] [Fintype A]
    (P : S → A → S → ℝ) (d : S → A) :
    (unichainPolicyBasisMatrix P d)ᵀ =
      1 - mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d) +
        Matrix.of fun _ _ : S ↦ (1 : ℝ) := by
  ext i j
  rw [Matrix.transpose_apply, unichainPolicyBasisMatrix_apply, unichainOccupancyLPMatrix_apply,
    Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply,
    mdpPolicyTransitionMatrix_deterministicPolicyMatrix]
  simp only [eq_comm]

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]

/-- Invertibility of the policy basis matrix `unichainPolicyBasisMatrix P d` for every unichain
deterministic policy `d`. -/
theorem isUnit_unichainPolicyBasisMatrix {P : S → A → S → ℝ} {d : S → A}
    (hPd : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)).IsUnichain) :
    IsUnit (unichainPolicyBasisMatrix P d) := by
  rw [Matrix.isUnit_iff_isUnit_det, ← Matrix.det_transpose, transpose_unichainPolicyBasisMatrix,
    ← Matrix.isUnit_iff_isUnit_det]
  exact hPd.isUnit_one_sub_add_ones

/-- Inverse-transpose identity `((B_d)⁻¹)ᵀ = (I - P^d + 1 1ᵀ)⁻¹`. -/
theorem inv_transpose_unichainPolicyBasisMatrix (P : S → A → S → ℝ) (d : S → A) :
    ((unichainPolicyBasisMatrix P d)⁻¹)ᵀ =
      (1 - mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d) +
        Matrix.of fun _ _ : S ↦ (1 : ℝ))⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, transpose_unichainPolicyBasisMatrix]

/-- Simplex dual multiplier representation `v_d = ((B_d)⁻¹)ᵀ *ᵥ c_d` for the shifted Poisson
potential of a deterministic unichain policy `d`. -/
theorem unichainPotential_eq_inv_transpose_basis_mulVec {P : S → A → S → ℝ} (c : S → A → ℝ)
    {d : S → A} (hPd : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)).IsUnichain) :
    unichainPotential c hPd =
      ((unichainPolicyBasisMatrix P d)⁻¹)ᵀ *ᵥ mdpPolicyCost c (deterministicPolicyMatrix d) := by
  rw [unichainPotential_def, inv_transpose_unichainPolicyBasisMatrix]

/-- Primal basis equation `B_d *ᵥ π_stat = 1` for a deterministic unichain policy `d`. -/
theorem unichainPolicyBasisMatrix_mulVec_policyStationary {P : S → A → S → ℝ} {d : S → A}
    (hPd : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)).IsUnichain) :
    unichainPolicyBasisMatrix P d *ᵥ policyStationary hPd = (1 : S → ℝ) := by
  ext i
  rw [Matrix.mulVec, dotProduct, Pi.one_apply]
  have hterm (j : S) :
      unichainPolicyBasisMatrix P d i j * policyStationary hPd j =
        (if i = j then policyStationary hPd j else 0) -
          policyStationary hPd j *
            mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d) j i +
          policyStationary hPd j := by
    rw [unichainPolicyBasisMatrix_apply, unichainOccupancyLPMatrix_apply,
      mdpPolicyTransitionMatrix_deterministicPolicyMatrix]
    split_ifs <;> ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hstat := congrFun (isStationaryMeasure_policyStationary hPd) i
  rw [Matrix.vecMul, dotProduct] at hstat
  rw [hstat, sub_self, zero_add, (isProbDist_policyStationary hPd).sum_eq_one]

/-- Primal basic solution formula `π_stat = B_d⁻¹ *ᵥ 1` for a deterministic unichain policy `d`. -/
theorem policyStationary_eq_inv_basis_mulVec {P : S → A → S → ℝ} {d : S → A}
    (hPd : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)).IsUnichain) :
    policyStationary hPd = (unichainPolicyBasisMatrix P d)⁻¹ *ᵥ (1 : S → ℝ) := by
  have hdet : IsUnit (unichainPolicyBasisMatrix P d).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_unichainPolicyBasisMatrix hPd)
  calc policyStationary hPd
      = ((unichainPolicyBasisMatrix P d)⁻¹ * unichainPolicyBasisMatrix P d) *ᵥ
          policyStationary hPd := by
        rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
    _ = (unichainPolicyBasisMatrix P d)⁻¹ *ᵥ
          (unichainPolicyBasisMatrix P d *ᵥ policyStationary hPd) :=
        (Matrix.mulVec_mulVec _ _ _).symm
    _ = (unichainPolicyBasisMatrix P d)⁻¹ *ᵥ (1 : S → ℝ) := by
        rw [unichainPolicyBasisMatrix_mulVec_policyStationary hPd]

end PolicyBasisMatrix

section RelativeAdvantage

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]

/-- Relative advantage (Bellman excess) of action `sa.2` at state `sa.1` relative to a unichain
policy `π`: `c(s, a) + ∑ s', P(s, a, s') * h_π(s') - (g_π + h_π(s))`. -/
noncomputable def unichainAdvantage (P : S → A → S → ℝ) (c : S → A → ℝ) {π : Matrix S A ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) (sa : S × A) : ℝ :=
  c sa.1 sa.2 + ∑ s' : S, P sa.1 sa.2 s' * policyBias c hPπ s' -
    (policyAverageCost c hPπ + policyBias c hPπ sa.1)

/-- Definitional equality for `ProbabilityTheory.unichainAdvantage`. -/
lemma unichainAdvantage_def (P : S → A → S → ℝ) (c : S → A → ℝ) {π : Matrix S A ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    unichainAdvantage P c hPπ = fun sa ↦
      c sa.1 sa.2 + ∑ s' : S, P sa.1 sa.2 s' * policyBias c hPπ s' -
        (policyAverageCost c hPπ + policyBias c hPπ sa.1) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.unichainAdvantage`. -/
@[simp, grind =]
lemma unichainAdvantage_apply (P : S → A → S → ℝ) (c : S → A → ℝ) {π : Matrix S A ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) (sa : S × A) :
    unichainAdvantage P c hPπ sa =
      c sa.1 sa.2 + ∑ s' : S, P sa.1 sa.2 s' * policyBias c hPπ s' -
        (policyAverageCost c hPπ + policyBias c hPπ sa.1) := rfl

/-- Shifted-potential representation of `unichainAdvantage` for an MDP transition kernel `P`:
constant shifts between `policyBias` and `unichainPotential` cancel via `∑ s', P(s, a, s') = 1`. -/
theorem unichainAdvantage_eq_unichainPotential {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (c : S → A → ℝ) {π : Matrix S A ℝ} (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain)
    (sa : S × A) :
    unichainAdvantage P c hPπ sa =
      c sa.1 sa.2 + ∑ s' : S, P sa.1 sa.2 s' * unichainPotential c hPπ s' -
        unichainPotential c hPπ sa.1 - ∑ s' : S, unichainPotential c hPπ s' := by
  let v := unichainPotential c hPπ
  let α := policyStationary hPπ ⬝ᵥ v
  have hbias (u : S) : policyBias c hPπ u = v u - α := by
    have h := congrFun (policyBias_eq_unichainPotential_sub_const c hPπ) u
    simpa [v, α] using h
  have hsum : ∑ s' : S, P sa.1 sa.2 s' * policyBias c hPπ s' =
      (∑ s' : S, P sa.1 sa.2 s' * v s') - α := by
    simp_rw [hbias, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      hP.sum_eq_one sa.1 sa.2, one_mul]
  rw [unichainAdvantage_apply, hsum, hbias sa.1, sum_unichainPotential c hPπ]
  ring

/-- The signed LP reduced cost of `unichainPotential c hPπ` is the negation of
`unichainAdvantage P c hPπ`. -/
theorem unichainReducedCost_eq_neg_unichainAdvantage {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (c : S → A → ℝ) {π : Matrix S A ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) (sa : S × A) :
    unichainReducedCost P c (unichainPotential c hPπ) sa = -unichainAdvantage P c hPπ sa := by
  rw [unichainReducedCost_eq, unichainAdvantage_eq_unichainPotential hP c hPπ sa]
  ring

/-- Strict suboptimality characterization: negative relative advantage is equivalent to strictly
positive LP reduced cost. -/
theorem unichainAdvantage_lt_zero_iff_unichainReducedCost_pos {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (c : S → A → ℝ) {π : Matrix S A ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) (sa : S × A) :
    unichainAdvantage P c hPπ sa < 0 ↔
      0 < unichainReducedCost P c (unichainPotential c hPπ) sa := by
  rw [unichainReducedCost_eq_neg_unichainAdvantage hP c hPπ sa, neg_pos]

/-- Dual feasibility of `unichainPotential c hPπ` is equivalent to coordinatewise nonnegativity of
`unichainAdvantage P c hPπ`. -/
theorem isDualFeasible_unichainPotential_iff_unichainAdvantage_nonneg {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (c : S → A → ℝ) {π : Matrix S A ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    LinearProgramming.IsDualFeasible (unichainOccupancyLPMatrix P) (Function.uncurry c)
        (unichainPotential c hPπ) ↔
      ∀ sa, 0 ≤ unichainAdvantage P c hPπ sa := by
  rw [isDualFeasible_iff_unichainReducedCost_nonpos]
  refine forall_congr' fun sa ↦ ?_
  rw [unichainReducedCost_eq_neg_unichainAdvantage hP c hPπ sa, neg_nonpos]

/-- On a deterministic unichain policy `d`, `unichainAdvantage` vanishes along `(s, d s)`. -/
theorem unichainAdvantage_self {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (c : S → A → ℝ) {d : S → A}
    (hPd : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)).IsUnichain) (s : S) :
    unichainAdvantage P c hPd (s, d s) = 0 := by
  have hrc := unichainReducedCost_unichainPotential_self c hPd s
  rw [unichainReducedCost_eq_neg_unichainAdvantage hP c hPd (s, d s), neg_eq_zero] at hrc
  exact hrc

end RelativeAdvantage

/-! ### Part 3: Linear Parametric Cost `c₀ + y • c₁` on Unichain MDPs -/

section ParametricUnichainMDP

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]

/-- Affine linearity of `unichainPotential` under `c₀ + y • c₁`. -/
theorem unichainPotential_linear {P : S → A → S → ℝ} (c₀ c₁ : S → A → ℝ) (y : ℝ)
    {π : Matrix S A ℝ} (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    unichainPotential (c₀ + y • c₁) hPπ =
      unichainPotential c₀ hPπ + y • unichainPotential c₁ hPπ := by
  rw [unichainPotential_add, unichainPotential_smul]

/-- Affine linearity of the reduced-cost vector `unichainReducedCost` of `unichainPotential`
under `c₀ + y • c₁`. -/
theorem unichainReducedCost_linear_potential (P : S → A → S → ℝ) (c₀ c₁ : S → A → ℝ) (y : ℝ)
    {π : Matrix S A ℝ} (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    unichainReducedCost P (c₀ + y • c₁) (unichainPotential (c₀ + y • c₁) hPπ) =
      unichainReducedCost P c₀ (unichainPotential c₀ hPπ) +
        y • unichainReducedCost P c₁ (unichainPotential c₁ hPπ) := by
  rw [unichainPotential_linear, unichainReducedCost_linear]

/-- Extended-real lower critical endpoint for dual feasibility of a unichain policy `π` under the
parametric cost `c₀ + y • c₁`, equal to `sSup` of `-ζ₀ sa / ζ₁ sa` over `{sa | ζ₁ sa < 0}`
(and `⊥` when empty). -/
noncomputable def unichainParamLower (P : S → A → S → ℝ) (c₀ c₁ : S → A → ℝ) {π : Matrix S A ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) : EReal :=
  let ζ₀ := unichainReducedCost P c₀ (unichainPotential c₀ hPπ)
  let ζ₁ := unichainReducedCost P c₁ (unichainPotential c₁ hPπ)
  sSup ((fun sa : S × A ↦ ((-ζ₀ sa / ζ₁ sa : ℝ) : EReal)) '' {sa : S × A | ζ₁ sa < 0})

/-- Definitional equality for `ProbabilityTheory.unichainParamLower`. -/
lemma unichainParamLower_def (P : S → A → S → ℝ) (c₀ c₁ : S → A → ℝ) {π : Matrix S A ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    unichainParamLower P c₀ c₁ hPπ =
      let ζ₀ := unichainReducedCost P c₀ (unichainPotential c₀ hPπ)
      let ζ₁ := unichainReducedCost P c₁ (unichainPotential c₁ hPπ)
      sSup ((fun sa : S × A ↦ ((-ζ₀ sa / ζ₁ sa : ℝ) : EReal)) '' {sa : S × A | ζ₁ sa < 0}) :=
  rfl

/-- Extended-real upper critical endpoint for dual feasibility of a unichain policy `π` under the
parametric cost `c₀ + y • c₁`, equal to `sInf` of `-ζ₀ sa / ζ₁ sa` over `{sa | 0 < ζ₁ sa}`
(and `⊤` when empty). -/
noncomputable def unichainParamUpper (P : S → A → S → ℝ) (c₀ c₁ : S → A → ℝ) {π : Matrix S A ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) : EReal :=
  let ζ₀ := unichainReducedCost P c₀ (unichainPotential c₀ hPπ)
  let ζ₁ := unichainReducedCost P c₁ (unichainPotential c₁ hPπ)
  sInf ((fun sa : S × A ↦ ((-ζ₀ sa / ζ₁ sa : ℝ) : EReal)) '' {sa : S × A | 0 < ζ₁ sa})

/-- Definitional equality for `ProbabilityTheory.unichainParamUpper`. -/
lemma unichainParamUpper_def (P : S → A → S → ℝ) (c₀ c₁ : S → A → ℝ) {π : Matrix S A ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    unichainParamUpper P c₀ c₁ hPπ =
      let ζ₀ := unichainReducedCost P c₀ (unichainPotential c₀ hPπ)
      let ζ₁ := unichainReducedCost P c₁ (unichainPotential c₁ hPπ)
      sInf ((fun sa : S × A ↦ ((-ζ₀ sa / ζ₁ sa : ℝ) : EReal)) '' {sa : S × A | 0 < ζ₁ sa}) :=
  rfl

/-- Order characterization of `unichainParamLower P c₀ c₁ hPπ ≤ z`. -/
theorem unichainParamLower_le_iff (P : S → A → S → ℝ) (c₀ c₁ : S → A → ℝ) {π : Matrix S A ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) (z : EReal) :
    unichainParamLower P c₀ c₁ hPπ ≤ z ↔
      ∀ sa : S × A,
        unichainReducedCost P c₁ (unichainPotential c₁ hPπ) sa < 0 →
          ((-unichainReducedCost P c₀ (unichainPotential c₀ hPπ) sa /
            unichainReducedCost P c₁ (unichainPotential c₁ hPπ) sa : ℝ) : EReal) ≤ z := by
  rw [unichainParamLower_def]
  dsimp only
  rw [sSup_le_iff]
  exact ⟨fun h sa hsa ↦ h _ ⟨sa, hsa, rfl⟩, fun h _ ⟨sa, hsa, hEq⟩ ↦ hEq ▸ h sa hsa⟩

/-- Order characterization of `z ≤ unichainParamUpper P c₀ c₁ hPπ`. -/
theorem le_unichainParamUpper_iff (P : S → A → S → ℝ) (c₀ c₁ : S → A → ℝ) {π : Matrix S A ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) (z : EReal) :
    z ≤ unichainParamUpper P c₀ c₁ hPπ ↔
      ∀ sa : S × A,
        0 < unichainReducedCost P c₁ (unichainPotential c₁ hPπ) sa →
          z ≤ ((-unichainReducedCost P c₀ (unichainPotential c₀ hPπ) sa /
            unichainReducedCost P c₁ (unichainPotential c₁ hPπ) sa : ℝ) : EReal) := by
  rw [unichainParamUpper_def]
  dsimp only
  rw [le_sInf_iff]
  exact ⟨fun h sa hsa ↦ h _ ⟨sa, hsa, rfl⟩, fun h _ ⟨sa, hsa, hEq⟩ ↦ hEq ▸ h sa hsa⟩

/-- `unichainParamLower` equals `⊥` if and only if the parametric reduced cost `ζ₁` is
nonnegative everywhere. -/
theorem unichainParamLower_eq_bot_iff (P : S → A → S → ℝ) (c₀ c₁ : S → A → ℝ) {π : Matrix S A ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    unichainParamLower P c₀ c₁ hPπ = ⊥ ↔
      ∀ sa : S × A, 0 ≤ unichainReducedCost P c₁ (unichainPotential c₁ hPπ) sa := by
  rw [← le_bot_iff, unichainParamLower_le_iff]
  refine ⟨fun h sa ↦ not_lt.mp fun hsa ↦ ?_, fun h sa hsa ↦ absurd (h sa) (not_le.mpr hsa)⟩
  have hbot := h sa hsa
  exact not_lt.mpr hbot (EReal.bot_lt_coe _)

/-- `unichainParamUpper` equals `⊤` if and only if the parametric reduced cost `ζ₁` is
nonpositive everywhere. -/
theorem unichainParamUpper_eq_top_iff (P : S → A → S → ℝ) (c₀ c₁ : S → A → ℝ) {π : Matrix S A ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    unichainParamUpper P c₀ c₁ hPπ = ⊤ ↔
      ∀ sa : S × A, unichainReducedCost P c₁ (unichainPotential c₁ hPπ) sa ≤ 0 := by
  rw [← top_le_iff, le_unichainParamUpper_iff]
  refine ⟨fun h sa ↦ not_lt.mp fun hsa ↦ ?_, fun h sa hsa ↦ absurd (h sa) (not_le.mpr hsa)⟩
  have htop := h sa hsa
  exact not_lt.mpr htop (EReal.coe_lt_top _)

/-- Evaluation of `unichainParamLower` to `(r : EReal)` via a maximizing pair `sa₀` with
`ζ₁ sa₀ < 0`. -/
theorem unichainParamLower_eq_coe {P : S → A → S → ℝ} {c₀ c₁ : S → A → ℝ} {π : Matrix S A ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) {r : ℝ} {sa₀ : S × A}
    (hsa₀ : unichainReducedCost P c₁ (unichainPotential c₁ hPπ) sa₀ < 0)
    (heq : -unichainReducedCost P c₀ (unichainPotential c₀ hPπ) sa₀ /
      unichainReducedCost P c₁ (unichainPotential c₁ hPπ) sa₀ = r)
    (hmax : ∀ sa, unichainReducedCost P c₁ (unichainPotential c₁ hPπ) sa < 0 →
      -unichainReducedCost P c₀ (unichainPotential c₀ hPπ) sa /
        unichainReducedCost P c₁ (unichainPotential c₁ hPπ) sa ≤ r) :
    unichainParamLower P c₀ c₁ hPπ = (r : EReal) := by
  refine le_antisymm ?_ ?_
  · rw [unichainParamLower_le_iff]
    exact fun sa hsa ↦ EReal.coe_le_coe_iff.mpr (hmax sa hsa)
  · rw [unichainParamLower_def]
    exact le_sSup ⟨sa₀, hsa₀, congrArg ((↑) : ℝ → EReal) heq⟩

/-- Evaluation of `unichainParamUpper` to `(r : EReal)` via a minimizing pair `sa₀` with
`0 < ζ₁ sa₀`. -/
theorem unichainParamUpper_eq_coe {P : S → A → S → ℝ} {c₀ c₁ : S → A → ℝ} {π : Matrix S A ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) {r : ℝ} {sa₀ : S × A}
    (hsa₀ : 0 < unichainReducedCost P c₁ (unichainPotential c₁ hPπ) sa₀)
    (heq : -unichainReducedCost P c₀ (unichainPotential c₀ hPπ) sa₀ /
      unichainReducedCost P c₁ (unichainPotential c₁ hPπ) sa₀ = r)
    (hmin : ∀ sa, 0 < unichainReducedCost P c₁ (unichainPotential c₁ hPπ) sa →
      r ≤ -unichainReducedCost P c₀ (unichainPotential c₀ hPπ) sa /
        unichainReducedCost P c₁ (unichainPotential c₁ hPπ) sa) :
    unichainParamUpper P c₀ c₁ hPπ = (r : EReal) := by
  refine le_antisymm ?_ ?_
  · rw [unichainParamUpper_def]
    exact sInf_le ⟨sa₀, hsa₀, congrArg ((↑) : ℝ → EReal) heq⟩
  · rw [le_unichainParamUpper_iff]
    exact fun sa hsa ↦ EReal.coe_le_coe_iff.mpr (hmin sa hsa)

/-- **Exact critical-point interval characterization of dual feasibility:** for a unichain policy
`π` and parameter `y : ℝ`, `unichainPotential (c₀ + y • c₁) hPπ` is dual feasible if and only if
`ζ₀ sa ≤ 0` on all coordinates with `ζ₁ sa = 0` and `(y : EReal)` lies in
`[unichainParamLower P c₀ c₁ hPπ, unichainParamUpper P c₀ c₁ hPπ]`. -/
theorem isDualFeasible_unichainPotential_linear_iff (P : S → A → S → ℝ) (c₀ c₁ : S → A → ℝ)
    (y : ℝ) {π : Matrix S A ℝ} (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    LinearProgramming.IsDualFeasible (unichainOccupancyLPMatrix P)
        (Function.uncurry (c₀ + y • c₁)) (unichainPotential (c₀ + y • c₁) hPπ) ↔
      (∀ sa, unichainReducedCost P c₁ (unichainPotential c₁ hPπ) sa = 0 →
          unichainReducedCost P c₀ (unichainPotential c₀ hPπ) sa ≤ 0) ∧
        unichainParamLower P c₀ c₁ hPπ ≤ (y : EReal) ∧
        (y : EReal) ≤ unichainParamUpper P c₀ c₁ hPπ := by
  rw [isDualFeasible_iff_unichainReducedCost_nonpos, unichainReducedCost_linear_potential,
    unichainParamLower_le_iff, le_unichainParamUpper_iff]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, EReal.coe_le_coe_iff]
  constructor
  · intro h
    refine ⟨fun sa h0 ↦ ?_, fun sa hneg ↦ ?_, fun sa hpos ↦ ?_⟩
    · have hsa := h sa
      rw [h0, mul_zero, add_zero] at hsa
      exact hsa
    · have hle : unichainReducedCost P c₀ (unichainPotential c₀ hPπ) sa ≤
          y * (-unichainReducedCost P c₁ (unichainPotential c₁ hPπ) sa) := by linarith [h sa]
      have hdiv := (div_le_iff₀ (neg_pos.mpr hneg)).mpr hle
      rwa [div_neg, ← neg_div] at hdiv
    · have hle : y * unichainReducedCost P c₁ (unichainPotential c₁ hPπ) sa ≤
          -unichainReducedCost P c₀ (unichainPotential c₀ hPπ) sa := by linarith [h sa]
      exact (le_div_iff₀ hpos).mpr hle
  · rintro ⟨hzero, hlow, hup⟩ sa
    rcases lt_trichotomy (unichainReducedCost P c₁ (unichainPotential c₁ hPπ) sa) 0 with
      hneg | h0 | hpos
    · have hdiv := hlow sa hneg
      rw [neg_div, ← div_neg] at hdiv
      have hmul := (div_le_iff₀ (neg_pos.mpr hneg)).mp hdiv
      linarith
    · have hsa := hzero sa h0
      rw [h0, mul_zero, add_zero]
      exact hsa
    · have hmul := (le_div_iff₀ hpos).mp (hup sa hpos)
      linarith

/-- At every parameter `y : ℝ`, the ACOE greedy deterministic rule `optimalAvgGreedyRule` for
`c₀ + y • c₁` yields a dual-feasible potential and attains `optimalAverageCost`. -/
theorem exists_isDualFeasible_unichainPotential_linear [Nonempty A] {P : S → A → S → ℝ}
    (hU : IsUnichainMDP P) (c₀ c₁ : S → A → ℝ) (y : ℝ) :
    let d := optimalAvgGreedyRule hU (c₀ + y • c₁)
    LinearProgramming.IsDualFeasible (unichainOccupancyLPMatrix P)
        (Function.uncurry (c₀ + y • c₁))
        (unichainPotential (c₀ + y • c₁) (hU.isUnichain_deterministic d)) ∧
      policyAverageCost (c₀ + y • c₁) (hU.isUnichain_deterministic d) =
        optimalAverageCost hU (c₀ + y • c₁) :=
  ⟨isDualFeasible_unichainPotential_optimalAvgGreedyRule hU (c₀ + y • c₁),
    policyAverageCost_optimalAvgGreedyRule hU (c₀ + y • c₁)⟩

private lemma exists_real_between_ereal {a b : EReal} (hab : a < b) :
    ∃ r : ℝ, a < (r : EReal) ∧ (r : EReal) < b := by
  induction a using EReal.rec with
  | bot =>
    induction b using EReal.rec with
    | bot => exact absurd hab (lt_irrefl _)
    | coe y => exact ⟨y - 1, EReal.bot_lt_coe _, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
    | top => exact ⟨0, EReal.bot_lt_coe 0, EReal.coe_lt_top 0⟩
  | coe x =>
    induction b using EReal.rec with
    | bot => exact absurd hab (not_lt_of_ge bot_le)
    | coe y =>
      have hxy : x < y := EReal.coe_lt_coe_iff.mp hab
      exact ⟨(x + y) / 2, EReal.coe_lt_coe_iff.mpr (by linarith),
        EReal.coe_lt_coe_iff.mpr (by linarith)⟩
    | top => exact ⟨x + 1, EReal.coe_lt_coe_iff.mpr (by linarith), EReal.coe_lt_top _⟩
  | top => exact absurd hab (not_lt_of_ge le_top)

private lemma iUnion_Icc_castSucc_succ {α : Type*} [LinearOrder α] {K : ℕ} (hK : 1 ≤ K)
    {y : Fin (K + 1) → α} (hy : Monotone y) :
    ⋃ k : Fin K, Set.Icc (y k.castSucc) (y k.succ) =
      Set.Icc (y ⟨0, Nat.zero_lt_succ K⟩) (y ⟨K, Nat.lt_succ_self K⟩) := by
  ext z
  simp only [Set.mem_iUnion, Set.mem_Icc]
  constructor
  · rintro ⟨k, hk1, hk2⟩
    exact ⟨(hy (Fin.zero_le k.castSucc)).trans hk1, hk2.trans (hy (Fin.le_last k.succ))⟩
  · induction K with
    | zero => omega
    | succ m ih =>
      rintro ⟨hz0, hzK⟩
      by_cases hm : m = 0
      · subst hm
        exact ⟨⟨0, Nat.zero_lt_one⟩, hz0, hzK⟩
      · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
        by_cases hz_last : y ⟨m, by omega⟩ ≤ z
        · exact ⟨⟨m, Nat.lt_succ_self m⟩, hz_last, hzK⟩
        · have hz_lt : z ≤ y ⟨m, by omega⟩ := (not_le.mp hz_last).le
          have hy' : Monotone (y ∘ Fin.castSucc) := fun _ _ h ↦ hy h
          obtain ⟨k, hk1, hk2⟩ := ih hm1 hy' ⟨hz0, hz_lt⟩
          exact ⟨k.castSucc, hk1, hk2⟩

/-- **Global finite critical-point partition in `EReal`:** for any finite unichain MDP `hU` and
costs `c₀, c₁`, there exists a finite strictly increasing sequence of breakpoints
`⊥ = y₀ < y₁ < ... < y_K = ⊤` (`K ≥ 1`) in `EReal` and deterministic rules `d : Fin K → (S → A)`
such that the intervals `[y_k, y_{k+1}]` cover `EReal` and on each interval `[y_k, y_{k+1}]`,
`d k` has a dual-feasible shifted potential and attains `optimalAverageCost hU (c₀ + z • c₁)` for
every finite parameter `z : ℝ` with `(z : EReal) ∈ Set.Icc (y k.castSucc) (y k.succ)`. -/
theorem exists_critical_intervals_unichain_linear_ereal [Nonempty A] {P : S → A → S → ℝ}
    (hU : IsUnichainMDP P) (c₀ c₁ : S → A → ℝ) :
    ∃ K ≥ 1, ∃ (y : Fin (K + 1) → EReal) (d : Fin K → (S → A)),
      y ⟨0, Nat.zero_lt_succ K⟩ = ⊥ ∧
        y ⟨K, Nat.lt_succ_self K⟩ = ⊤ ∧
        StrictMono y ∧
        (⋃ k : Fin K, Set.Icc (y k.castSucc) (y k.succ) = Set.univ) ∧
        ∀ (k : Fin K) (z : ℝ), (z : EReal) ∈ Set.Icc (y k.castSucc) (y k.succ) →
          LinearProgramming.IsDualFeasible (unichainOccupancyLPMatrix P)
              (Function.uncurry (c₀ + z • c₁))
              (unichainPotential (c₀ + z • c₁) (hU.isUnichain_deterministic (d k))) ∧
            policyAverageCost (c₀ + z • c₁) (hU.isUnichain_deterministic (d k)) =
              optimalAverageCost hU (c₀ + z • c₁) := by
  classical
  let E : Finset EReal :=
    insert ⊥ (insert ⊤
      (Finset.univ.image (fun d : S → A ↦
          unichainParamLower P c₀ c₁ (hU.isUnichain_deterministic d)) ∪
       Finset.univ.image (fun d : S → A ↦
          unichainParamUpper P c₀ c₁ (hU.isUnichain_deterministic d))))
  have hbot : (⊥ : EReal) ∈ E := Finset.mem_insert_self _ _
  have htop : (⊤ : EReal) ∈ E := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hpair : ({⊥, ⊤} : Finset EReal) ⊆ E := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> assumption
  have hcard2 : 2 ≤ E.card := by
    have h2 : ({⊥, ⊤} : Finset EReal).card = 2 :=
      Finset.card_pair (ne_of_lt (bot_lt_top : (⊥ : EReal) < ⊤))
    exact h2 ▸ Finset.card_le_card hpair
  let K : ℕ := E.card - 1
  have hK1 : 1 ≤ K := by omega
  have hKcard : E.card = K + 1 := by omega
  let yEmb : Fin (K + 1) ↪o EReal := E.orderEmbOfFin hKcard
  let y : Fin (K + 1) → EReal := yEmb
  have hy_strict : StrictMono y := yEmb.strictMono
  have hy_rng : Set.range y = (E : Set EReal) := Finset.range_orderEmbOfFin E hKcard
  have hy0 : y ⟨0, Nat.zero_lt_succ K⟩ = ⊥ := by
    have hmem : (⊥ : EReal) ∈ Set.range y := hy_rng ▸ hbot
    obtain ⟨i₀, hi₀⟩ := hmem
    exact le_antisymm (hi₀ ▸ hy_strict.monotone (Fin.zero_le i₀)) bot_le
  have hyK : y ⟨K, Nat.lt_succ_self K⟩ = ⊤ := by
    have hmem : (⊤ : EReal) ∈ Set.range y := hy_rng ▸ htop
    obtain ⟨iK, hiK⟩ := hmem
    exact le_antisymm le_top (hiK ▸ hy_strict.monotone (Fin.le_last iK))
  have hcov : ⋃ k : Fin K, Set.Icc (y k.castSucc) (y k.succ) = Set.univ := by
    rw [iUnion_Icc_castSucc_succ hK1 hy_strict.monotone, hy0, hyK]
    ext w
    simp
  have hmid (k : Fin K) : ∃ r₀ : ℝ, y k.castSucc < (r₀ : EReal) ∧ (r₀ : EReal) < y k.succ :=
    exists_real_between_ereal (hy_strict Fin.castSucc_lt_succ)
  let r₀ : Fin K → ℝ := fun k ↦ (hmid k).choose
  have hr₀_spec (k : Fin K) :
      y k.castSucc < (r₀ k : EReal) ∧ (r₀ k : EReal) < y k.succ := (hmid k).choose_spec
  let d : Fin K → (S → A) := fun k ↦ optimalAvgGreedyRule hU (c₀ + r₀ k • c₁)
  refine ⟨K, hK1, y, d, hy0, hyK, hy_strict, hcov, fun k z hz ↦ ?_⟩
  have hfeas₀ := isDualFeasible_unichainPotential_optimalAvgGreedyRule hU (c₀ + r₀ k • c₁)
  have hchar₀ :=
    (isDualFeasible_unichainPotential_linear_iff P c₀ c₁ (r₀ k)
      (hU.isUnichain_deterministic (d k))).mp hfeas₀
  obtain ⟨hzero, hlow_r₀, hup_r₀⟩ := hchar₀
  have hL_mem : unichainParamLower P c₀ c₁ (hU.isUnichain_deterministic (d k)) ∈ Set.range y := by
    rw [hy_rng]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ (d k)))))
  have hU_mem : unichainParamUpper P c₀ c₁ (hU.isUnichain_deterministic (d k)) ∈ Set.range y := by
    rw [hy_rng]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ (d k)))))
  obtain ⟨jL, hjL⟩ := hL_mem
  obtain ⟨jU, hjU⟩ := hU_mem
  have hL_le : unichainParamLower P c₀ c₁ (hU.isUnichain_deterministic (d k)) ≤ y k.castSucc := by
    have hjL_lt : y jL < y k.succ := hjL.symm ▸ hlow_r₀.trans_lt (hr₀_spec k).2
    have hjL_idx : jL < k.succ := yEmb.lt_iff_lt.mp hjL_lt
    have hjL_le : jL ≤ k.castSucc := Fin.le_iff_val_le_val.mpr (Nat.le_of_lt_succ hjL_idx)
    exact hjL ▸ hy_strict.monotone hjL_le
  have hU_ge : y k.succ ≤ unichainParamUpper P c₀ c₁ (hU.isUnichain_deterministic (d k)) := by
    have hjU_gt : y k.castSucc < y jU := hjU.symm ▸ (hr₀_spec k).1.trans_le hup_r₀
    have hk_lt : k.castSucc < jU := yEmb.lt_iff_lt.mp hjU_gt
    have hk_le : k.succ ≤ jU := Fin.le_iff_val_le_val.mpr hk_lt
    exact hjU ▸ hy_strict.monotone hk_le
  have hdual_z :
      LinearProgramming.IsDualFeasible (unichainOccupancyLPMatrix P)
        (Function.uncurry (c₀ + z • c₁))
        (unichainPotential (c₀ + z • c₁) (hU.isUnichain_deterministic (d k))) :=
    (isDualFeasible_unichainPotential_linear_iff P c₀ c₁ z
      (hU.isUnichain_deterministic (d k))).mpr
      ⟨hzero, hL_le.trans hz.1, hz.2.trans hU_ge⟩
  exact ⟨hdual_z, policyAverageCost_eq_optimalAverageCost_of_isDualFeasible_unichainPotential hU
    (c₀ + z • c₁) hdual_z⟩

/-- **Finite critical-point partition on compact intervals `[a, b]`:** for any finite unichain
MDP `hU`, costs `c₀, c₁`, and `a ≤ b`, there exists a finite partition
`a = y₀ ≤ y₁ ≤ ... ≤ y_K = b` (`K ≥ 1`, strictly increasing whenever `a < b`) and deterministic
rules `d : Fin K → (S → A)` such that on each closed subinterval `[y_k, y_{k+1}]`, `d k` has
dual-feasible shifted potential and attains `optimalAverageCost hU (c₀ + y' • c₁)`. -/
theorem exists_critical_intervals_unichain_linear_Icc [Nonempty A] {P : S → A → S → ℝ}
    (hU : IsUnichainMDP P) (c₀ c₁ : S → A → ℝ) {a b : ℝ} (hab : a ≤ b) :
    ∃ K ≥ 1, ∃ (y : Fin (K + 1) → ℝ) (d : Fin K → (S → A)),
      y ⟨0, Nat.zero_lt_succ K⟩ = a ∧
        y ⟨K, Nat.lt_succ_self K⟩ = b ∧
        Monotone y ∧
        (a < b → StrictMono y) ∧
        (⋃ k : Fin K, Set.Icc (y k.castSucc) (y k.succ) = Set.Icc a b) ∧
        ∀ (k : Fin K) (y' : ℝ), y' ∈ Set.Icc (y k.castSucc) (y k.succ) →
          LinearProgramming.IsDualFeasible (unichainOccupancyLPMatrix P)
              (Function.uncurry (c₀ + y' • c₁))
              (unichainPotential (c₀ + y' • c₁) (hU.isUnichain_deterministic (d k))) ∧
            policyAverageCost (c₀ + y' • c₁) (hU.isUnichain_deterministic (d k)) =
              optimalAverageCost hU (c₀ + y' • c₁) := by
  classical
  rcases hab.eq_or_lt with rfl | hab_lt
  · refine ⟨1, le_rfl, (fun _ ↦ a), (fun _ ↦ optimalAvgGreedyRule hU (c₀ + a • c₁)),
      rfl, rfl, monotone_const, fun hlt ↦ absurd hlt (lt_irrefl a), ?_, fun _ y' hy' ↦ ?_⟩
    · ext z
      simp
    · obtain ⟨hy1, hy2⟩ := hy'
      have hya : y' = a := le_antisymm hy2 hy1
      subst hya
      exact exists_isDualFeasible_unichainPotential_linear hU c₀ c₁ y'
  · obtain ⟨K_e, _, y_e, d_e, _, _, hy_e_strict, hcov_e, hopt_e⟩ :=
      exists_critical_intervals_unichain_linear_ereal hU c₀ c₁
    let midSet : Finset EReal :=
      ((Finset.univ : Finset (Fin (K_e + 1))).image y_e).filter
        (fun w ↦ (a : EReal) < w ∧ w < (b : EReal))
    let F : Finset ℝ := insert a (insert b (midSet.image EReal.toReal))
    have ha_mem : a ∈ F := Finset.mem_insert_self _ _
    have hb_mem : b ∈ F := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hF_card2 : 2 ≤ F.card := by
      have h2 : ({a, b} : Finset ℝ).card = 2 := Finset.card_pair hab_lt.ne
      refine h2 ▸ Finset.card_le_card fun x hx ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    let K : ℕ := F.card - 1
    have hK1 : 1 ≤ K := by omega
    have hKcard : F.card = K + 1 := by omega
    let yEmb : Fin (K + 1) ↪o ℝ := F.orderEmbOfFin hKcard
    let y : Fin (K + 1) → ℝ := yEmb
    have hy_strict : StrictMono y := yEmb.strictMono
    have hy_mono : Monotone y := hy_strict.monotone
    have hy_rng : Set.range y = (F : Set ℝ) := Finset.range_orderEmbOfFin F hKcard
    have hF_bounds : ∀ r ∈ F, a ≤ r ∧ r ≤ b := fun r hr ↦ by
      simp only [F, Finset.mem_insert, Finset.mem_image, midSet, Finset.mem_filter,
        Finset.mem_univ, true_and] at hr
      rcases hr with rfl | rfl | ⟨w, ⟨⟨_, _⟩, haw, hwb⟩, rfl⟩
      · exact ⟨le_rfl, hab_lt.le⟩
      · exact ⟨hab_lt.le, le_rfl⟩
      · have hw_bot : w ≠ ⊥ := ne_of_gt (EReal.bot_lt_coe a |>.trans haw)
        have hw_top : w ≠ ⊤ := ne_of_lt (hwb.trans (EReal.coe_lt_top b))
        have hcoe : (w.toReal : EReal) = w := EReal.coe_toReal hw_top hw_bot
        exact ⟨(EReal.coe_lt_coe_iff.mp (hcoe.symm ▸ haw)).le,
          (EReal.coe_lt_coe_iff.mp (hcoe.symm ▸ hwb)).le⟩
    have hy0 : y ⟨0, Nat.zero_lt_succ K⟩ = a := by
      obtain ⟨i₀, hi₀⟩ := hy_rng ▸ Finset.mem_coe.mpr ha_mem
      exact le_antisymm (hi₀ ▸ hy_mono (Fin.zero_le i₀))
        (hF_bounds _ (Finset.orderEmbOfFin_mem F hKcard _)).1
    have hyK : y ⟨K, Nat.lt_succ_self K⟩ = b := by
      obtain ⟨iK, hiK⟩ := hy_rng ▸ Finset.mem_coe.mpr hb_mem
      exact le_antisymm (hF_bounds _ (Finset.orderEmbOfFin_mem F hKcard _)).2
        (hiK ▸ hy_mono (Fin.le_last iK))
    have hcov : ⋃ k : Fin K, Set.Icc (y k.castSucc) (y k.succ) = Set.Icc a b := by
      rw [iUnion_Icc_castSucc_succ hK1 hy_mono, hy0, hyK]
    have hsub (k : Fin K) :
        ∃ j : Fin K_e,
          y_e j.castSucc ≤ (y k.castSucc : EReal) ∧ (y k.succ : EReal) ≤ y_e j.succ := by
      let r₀ : ℝ := (y k.castSucc + y k.succ) / 2
      have hk_lt : y k.castSucc < y k.succ := hy_strict Fin.castSucc_lt_succ
      have hr₀_1 : y k.castSucc < r₀ := by dsimp [r₀]; linarith
      have hr₀_2 : r₀ < y k.succ := by dsimp [r₀]; linarith
      have ha_le : a ≤ y k.castSucc :=
        (hF_bounds _ (Finset.orderEmbOfFin_mem F hKcard k.castSucc)).1
      have hb_ge : y k.succ ≤ b :=
        (hF_bounds _ (Finset.orderEmbOfFin_mem F hKcard k.succ)).2
      have hmem_e : (r₀ : EReal) ∈ ⋃ j : Fin K_e, Set.Icc (y_e j.castSucc) (y_e j.succ) := by
        rw [hcov_e]
        exact Set.mem_univ _
      simp only [Set.mem_iUnion, Set.mem_Icc] at hmem_e
      obtain ⟨j, hj1, hj2⟩ := hmem_e
      have hno_between (w : EReal) (hw : w ∈ Set.range y_e)
          (h1 : (y k.castSucc : EReal) < w) (h2 : w < (y k.succ : EReal)) : False := by
        have ha_w : (a : EReal) < w := (EReal.coe_le_coe_iff.mpr ha_le).trans_lt h1
        have hw_b : w < (b : EReal) := h2.trans_le (EReal.coe_le_coe_iff.mpr hb_ge)
        obtain ⟨idx, rfl⟩ := hw
        have hw_mid : y_e idx ∈ midSet :=
          Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), ha_w, hw_b⟩
        have hr_mem : (y_e idx).toReal ∈ F :=
          Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hw_mid))
        have hw_bot : y_e idx ≠ ⊥ := ne_of_gt (EReal.bot_lt_coe a |>.trans ha_w)
        have hw_top : y_e idx ≠ ⊤ := ne_of_lt (hw_b.trans (EReal.coe_lt_top b))
        have hcoe : ((y_e idx).toReal : EReal) = y_e idx := EReal.coe_toReal hw_top hw_bot
        obtain ⟨m, hm⟩ := hy_rng ▸ Finset.mem_coe.mpr hr_mem
        have hm' : yEmb m = (y_e idx).toReal := hm
        have hi1 : k.castSucc < m :=
          yEmb.lt_iff_lt.mp (EReal.coe_lt_coe_iff.mp (by rw [hm', hcoe]; exact h1))
        have hi2 : m < k.succ :=
          yEmb.lt_iff_lt.mp (EReal.coe_lt_coe_iff.mp (by rw [hm', hcoe]; exact h2))
        rw [Fin.lt_def] at hi1 hi2
        simp only [Fin.val_castSucc, Fin.val_succ] at hi1 hi2
        omega
      refine ⟨j, ?_, ?_⟩
      · by_contra hnot
        exact hno_between (y_e j.castSucc) (Set.mem_range_self _) (not_le.mp hnot)
          (hj1.trans_lt (EReal.coe_lt_coe_iff.mpr hr₀_2))
      · by_contra hnot
        exact hno_between (y_e j.succ) (Set.mem_range_self _)
          ((EReal.coe_lt_coe_iff.mpr hr₀_1).trans_le hj2) (not_le.mp hnot)
    let jIdx : Fin K → Fin K_e := fun k ↦ (hsub k).choose
    refine ⟨K, hK1, y, (fun k ↦ d_e (jIdx k)), hy0, hyK, hy_mono, fun _ ↦ hy_strict, hcov,
      fun k y' hy' ↦ ?_⟩
    have hj_spec := (hsub k).choose_spec
    exact hopt_e (jIdx k) y'
      ⟨hj_spec.1.trans (EReal.coe_le_coe_iff.mpr hy'.1),
        (EReal.coe_le_coe_iff.mpr hy'.2).trans hj_spec.2⟩

/-- Identification of the parametric unichain optimal average cost
`y ↦ optimalAverageCost hU (c₀ + y • c₁)` with the abstract parametric occupancy LP value
`LinearProgramming.paramLPVal`. -/
theorem optimalAverageCost_linear_eq_paramLPVal [Nonempty A] {P : S → A → S → ℝ}
    (hU : IsUnichainMDP P) (c₀ c₁ : S → A → ℝ) (y : ℝ) :
    optimalAverageCost hU (c₀ + y • c₁) =
      LinearProgramming.paramLPVal (unichainOccupancyLPMatrix P) (1 : S → ℝ)
        (Function.uncurry c₀) (Function.uncurry c₁) y := by
  have hleast := isLeast_dotProduct_unichainOccupancyLP hU (c₀ + y • c₁)
  have huncurry :
      Function.uncurry (c₀ + y • c₁) = Function.uncurry c₀ + y • Function.uncurry c₁ := rfl
  rw [huncurry] at hleast
  exact (LinearProgramming.paramLPVal_eq_of_isLeast hleast).symm

/-- Global concavity of the parametric optimal average cost
`y ↦ optimalAverageCost hU (c₀ + y • c₁)` on `ℝ`. -/
theorem concaveOn_optimalAverageCost_linear [Nonempty A] {P : S → A → S → ℝ}
    (hU : IsUnichainMDP P) (c₀ c₁ : S → A → ℝ) :
    ConcaveOn ℝ Set.univ (fun y : ℝ ↦ optimalAverageCost hU (c₀ + y • c₁)) := by
  have hfn : (fun y : ℝ ↦ optimalAverageCost hU (c₀ + y • c₁)) =
      LinearProgramming.paramLPVal (unichainOccupancyLPMatrix P) (1 : S → ℝ)
        (Function.uncurry c₀) (Function.uncurry c₁) :=
    funext (optimalAverageCost_linear_eq_paramLPVal hU c₀ c₁)
  rw [hfn]
  have hfeas :
      ∃ x, LinearProgramming.IsPrimalFeasible (unichainOccupancyLPMatrix P) (1 : S → ℝ) x := by
    let d : S → A := fun _ ↦ Classical.arbitrary A
    exact ⟨policyStateActionOccupancy (hU.isUnichain_deterministic d),
      isPrimalFeasible_policyStateActionOccupancy hU.isMDPTransitionKernel
        (isStochasticMatrix_deterministicPolicyMatrix d) (hU.isUnichain_deterministic d)⟩
  have hbdd : ∀ y : ℝ,
      BddBelow ((fun x ↦ (Function.uncurry c₀ + y • Function.uncurry c₁) ⬝ᵥ x) ''
        {x | LinearProgramming.IsPrimalFeasible (unichainOccupancyLPMatrix P) (1 : S → ℝ) x}) :=
    fun y ↦ by
      have hleast := isLeast_dotProduct_unichainOccupancyLP hU (c₀ + y • c₁)
      have huncurry :
          Function.uncurry (c₀ + y • c₁) = Function.uncurry c₀ + y • Function.uncurry c₁ := rfl
      rw [huncurry] at hleast
      exact hleast.bddBelow
  exact LinearProgramming.concaveOn_paramLPVal (unichainOccupancyLPMatrix P) (1 : S → ℝ)
    (Function.uncurry c₀) (Function.uncurry c₁) hfeas hbdd

/-- Global continuity of the parametric optimal average cost
`y ↦ optimalAverageCost hU (c₀ + y • c₁)` on `ℝ`. -/
theorem continuous_optimalAverageCost_linear [Nonempty A] {P : S → A → S → ℝ}
    (hU : IsUnichainMDP P) (c₀ c₁ : S → A → ℝ) :
    Continuous (fun y : ℝ ↦ optimalAverageCost hU (c₀ + y • c₁)) :=
  continuousOn_univ.mp ((concaveOn_optimalAverageCost_linear hU c₀ c₁).continuousOn isOpen_univ)

/-- On any set `I : Set ℝ` where a deterministic policy `d` attains `optimalAverageCost`, the
optimal parametric average cost agrees with the affine function
`y ↦ policyAverageCost c₀ hPd + y * policyAverageCost c₁ hPd`. -/
theorem optimalAverageCost_linear_eq_affine_on [Nonempty A] {P : S → A → S → ℝ}
    (hU : IsUnichainMDP P) (c₀ c₁ : S → A → ℝ) {d : S → A} {I : Set ℝ}
    (hI : ∀ y ∈ I, policyAverageCost (c₀ + y • c₁) (hU.isUnichain_deterministic d) =
      optimalAverageCost hU (c₀ + y • c₁)) :
    ∀ y ∈ I, optimalAverageCost hU (c₀ + y • c₁) =
      policyAverageCost c₀ (hU.isUnichain_deterministic d) +
        y * policyAverageCost c₁ (hU.isUnichain_deterministic d) := fun y hy ↦ by
  rw [← hI y hy, policyAverageCost_linear]

/-- On any set `I : Set ℝ` where the shifted potential of a deterministic policy `d` is dual
feasible for `c₀ + y • c₁`, the optimal parametric average cost equals the affine function
`y ↦ policyAverageCost c₀ hPd + y * policyAverageCost c₁ hPd`. -/
theorem optimalAverageCost_linear_eq_affine_on_of_isDualFeasible [Nonempty A] {P : S → A → S → ℝ}
    (hU : IsUnichainMDP P) (c₀ c₁ : S → A → ℝ) {d : S → A} {I : Set ℝ}
    (hI : ∀ y ∈ I, LinearProgramming.IsDualFeasible (unichainOccupancyLPMatrix P)
      (Function.uncurry (c₀ + y • c₁))
      (unichainPotential (c₀ + y • c₁) (hU.isUnichain_deterministic d))) :
    ∀ y ∈ I, optimalAverageCost hU (c₀ + y • c₁) =
      policyAverageCost c₀ (hU.isUnichain_deterministic d) +
        y * policyAverageCost c₁ (hU.isUnichain_deterministic d) :=
  optimalAverageCost_linear_eq_affine_on hU c₀ c₁ fun y hy ↦
    policyAverageCost_eq_optimalAverageCost_of_isDualFeasible_unichainPotential hU
      (c₀ + y • c₁) (hI y hy)

end ParametricUnichainMDP

/-! ### Part 4: Sharp `[Nontrivial]` `Fin 2 × Bool` Parametric Witnesses -/

section Witnesses

/-- Base cost `c₀` on `Fin 2 × Bool` for the two-piece parametric switch witness on
`absorbentUnichainMDP`: `(0, false) ↦ 1`, `(0, true) ↦ 2`, `(1, false) ↦ 0`, `(1, true) ↦ 1`. -/
def paramSwitchBaseCost : Fin 2 → Bool → ℝ :=
  fun s a ↦ if s = 0 then (if a then 2 else 1) else (if a then 1 else 0)

/-- Perturbation cost `c₁` on `Fin 2 × Bool` for the two-piece parametric switch witness on
`absorbentUnichainMDP`: `(0, false) ↦ 1`, `(0, true) ↦ 1`, `(1, false) ↦ 1`, `(1, true) ↦ 0`. -/
def paramSwitchPerturbCost : Fin 2 → Bool → ℝ :=
  fun s a ↦ if s = 0 then 1 else (if a then 0 else 1)

/-- Definitional equality for `ProbabilityTheory.paramSwitchBaseCost`. -/
lemma paramSwitchBaseCost_def :
    paramSwitchBaseCost =
      fun s a ↦ if s = 0 then (if a then 2 else 1) else (if a then 1 else 0) := rfl

/-- Pointwise evaluation for `ProbabilityTheory.paramSwitchBaseCost`. -/
@[simp, grind =]
lemma paramSwitchBaseCost_apply (s : Fin 2) (a : Bool) :
    paramSwitchBaseCost s a =
      if s = 0 then (if a then 2 else 1) else (if a then 1 else 0) := rfl

/-- Definitional equality for `ProbabilityTheory.paramSwitchPerturbCost`. -/
lemma paramSwitchPerturbCost_def :
    paramSwitchPerturbCost = fun s a ↦ if s = 0 then 1 else (if a then 0 else 1) := rfl

/-- Pointwise evaluation for `ProbabilityTheory.paramSwitchPerturbCost`. -/
@[simp, grind =]
lemma paramSwitchPerturbCost_apply (s : Fin 2) (a : Bool) :
    paramSwitchPerturbCost s a = if s = 0 then 1 else (if a then 0 else 1) := rfl

private lemma unichainPotential_absorbent_eq_of_cost (c : Fin 2 → Bool → ℝ) (d : Fin 2 → Bool)
    (v0 : Fin 2 → ℝ)
    (hv0 : (1 - mdpPolicyTransitionMatrix absorbentUnichainMDP (deterministicPolicyMatrix d) +
        Matrix.of fun _ _ : Fin 2 ↦ (1 : ℝ)) *ᵥ v0 =
      mdpPolicyCost c (deterministicPolicyMatrix d)) :
    let hU := isUnichainMDP_absorbentUnichainMDP.2.2
    unichainPotential c (hU.isUnichain_deterministic d) = v0 := by
  dsimp only
  let hU := isUnichainMDP_absorbentUnichainMDP.2.2
  let hPd := hU.isUnichain_deterministic d
  let B := 1 - mdpPolicyTransitionMatrix absorbentUnichainMDP (deterministicPolicyMatrix d) +
    Matrix.of fun _ _ : Fin 2 ↦ (1 : ℝ)
  calc unichainPotential c hPd
      = B⁻¹ *ᵥ (B *ᵥ v0) := by rw [unichainPotential_def, hv0]
    _ = (B⁻¹ * B) *ᵥ v0 := Matrix.mulVec_mulVec _ _ _
    _ = v0 := by rw [hPd.inv_mul_one_sub_add_ones, Matrix.one_mulVec]

private lemma pot_switch_false_0 :
    let hU := isUnichainMDP_absorbentUnichainMDP.2.2
    let d₁ : Fin 2 → Bool := fun _ ↦ false
    unichainPotential paramSwitchBaseCost (hU.isUnichain_deterministic d₁) =
      fun s : Fin 2 ↦ if s = 0 then (1 : ℝ) else -1 := by
  refine unichainPotential_absorbent_eq_of_cost paramSwitchBaseCost (fun _ ↦ false)
    (fun s : Fin 2 ↦ if s = 0 then (1 : ℝ) else -1) ?_
  ext s
  fin_cases s <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    mdpPolicyTransitionMatrix_deterministicPolicyMatrix,
    mdpPolicyCost_deterministicPolicyMatrix, absorbentUnichainMDP_apply,
    paramSwitchBaseCost_apply]

private lemma pot_switch_false_1 :
    let hU := isUnichainMDP_absorbentUnichainMDP.2.2
    let d₁ : Fin 2 → Bool := fun _ ↦ false
    unichainPotential paramSwitchPerturbCost (hU.isUnichain_deterministic d₁) =
      fun _ : Fin 2 ↦ (1 / 2 : ℝ) := by
  refine unichainPotential_absorbent_eq_of_cost paramSwitchPerturbCost (fun _ ↦ false)
    (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) ?_
  ext s
  fin_cases s <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    mdpPolicyTransitionMatrix_deterministicPolicyMatrix,
    mdpPolicyCost_deterministicPolicyMatrix, absorbentUnichainMDP_apply,
    paramSwitchPerturbCost_apply]

private lemma pot_switch_true_0 :
    let hU := isUnichainMDP_absorbentUnichainMDP.2.2
    let d₂ : Fin 2 → Bool := fun _ ↦ true
    unichainPotential paramSwitchBaseCost (hU.isUnichain_deterministic d₂) =
      fun s : Fin 2 ↦ if s = 0 then (1 : ℝ) else 0 := by
  refine unichainPotential_absorbent_eq_of_cost paramSwitchBaseCost (fun _ ↦ true)
    (fun s : Fin 2 ↦ if s = 0 then (1 : ℝ) else 0) ?_
  ext s
  fin_cases s <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    mdpPolicyTransitionMatrix_deterministicPolicyMatrix,
    mdpPolicyCost_deterministicPolicyMatrix, absorbentUnichainMDP_apply,
    paramSwitchBaseCost_apply]

private lemma pot_switch_true_1 :
    let hU := isUnichainMDP_absorbentUnichainMDP.2.2
    let d₂ : Fin 2 → Bool := fun _ ↦ true
    unichainPotential paramSwitchPerturbCost (hU.isUnichain_deterministic d₂) =
      fun s : Fin 2 ↦ if s = 0 then (1 / 2 : ℝ) else -1 / 2 := by
  refine unichainPotential_absorbent_eq_of_cost paramSwitchPerturbCost (fun _ ↦ true)
    (fun s : Fin 2 ↦ if s = 0 then (1 / 2 : ℝ) else -1 / 2) ?_
  ext s
  fin_cases s <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    mdpPolicyTransitionMatrix_deterministicPolicyMatrix,
    mdpPolicyCost_deterministicPolicyMatrix, absorbentUnichainMDP_apply,
    paramSwitchPerturbCost_apply]

/-- Positive `[Nontrivial]` two-piece parametric unichain MDP witness on `Fin 2 × Bool` using
`absorbentUnichainMDP`, `paramSwitchBaseCost`, and `paramSwitchPerturbCost`, with explicit
interior critical switch point `y_c = 1`:
- `d₁ ≡ false` has critical interval `[⊥, 1]` and attains `optimalAverageCost = y` for `y ≤ 1`;
- `d₂ ≡ true` has critical interval `[1, ⊤]` and attains `optimalAverageCost = 1` for `1 ≤ y`;
- globally `optimalAverageCost hU (paramSwitchBaseCost + y • paramSwitchPerturbCost) = min y 1`.
-/
theorem absorbentUnichainMDP_param_switch_witness :
    let hU := isUnichainMDP_absorbentUnichainMDP.2.2
    let d₁ : Fin 2 → Bool := fun _ ↦ false
    let d₂ : Fin 2 → Bool := fun _ ↦ true
    let hPd₁ := hU.isUnichain_deterministic d₁
    let hPd₂ := hU.isUnichain_deterministic d₂
    Nontrivial (Fin 2) ∧ Nontrivial Bool ∧
      unichainParamLower absorbentUnichainMDP paramSwitchBaseCost
        paramSwitchPerturbCost hPd₁ = ⊥ ∧
      unichainParamUpper absorbentUnichainMDP paramSwitchBaseCost
        paramSwitchPerturbCost hPd₁ = (1 : EReal) ∧
      unichainParamLower absorbentUnichainMDP paramSwitchBaseCost
        paramSwitchPerturbCost hPd₂ = (1 : EReal) ∧
      unichainParamUpper absorbentUnichainMDP paramSwitchBaseCost
        paramSwitchPerturbCost hPd₂ = ⊤ ∧
      (∀ y : ℝ,
        (LinearProgramming.IsDualFeasible (unichainOccupancyLPMatrix absorbentUnichainMDP)
          (Function.uncurry (paramSwitchBaseCost + y • paramSwitchPerturbCost))
          (unichainPotential (paramSwitchBaseCost + y • paramSwitchPerturbCost) hPd₁) ↔
            y ≤ 1) ∧
        (LinearProgramming.IsDualFeasible (unichainOccupancyLPMatrix absorbentUnichainMDP)
          (Function.uncurry (paramSwitchBaseCost + y • paramSwitchPerturbCost))
          (unichainPotential (paramSwitchBaseCost + y • paramSwitchPerturbCost) hPd₂) ↔
            1 ≤ y) ∧
        optimalAverageCost hU (paramSwitchBaseCost + y • paramSwitchPerturbCost) = min y 1) := by
  dsimp only
  let hU := isUnichainMDP_absorbentUnichainMDP.2.2
  let d₁ : Fin 2 → Bool := fun _ ↦ false
  let d₂ : Fin 2 → Bool := fun _ ↦ true
  let hPd₁ := hU.isUnichain_deterministic d₁
  let hPd₂ := hU.isUnichain_deterministic d₂
  have hrc1_0 : ∀ sa : Fin 2 × Bool,
      unichainReducedCost absorbentUnichainMDP paramSwitchBaseCost
        (unichainPotential paramSwitchBaseCost hPd₁) sa =
          if sa = (1, true) then -1 else 0 := fun ⟨s, a⟩ ↦ by
    rw [unichainReducedCost_eq, pot_switch_false_0]
    fin_cases s <;> cases a <;>
      norm_num [Fin.sum_univ_two, absorbentUnichainMDP_apply, paramSwitchBaseCost_apply]
  have hrc1_1 : ∀ sa : Fin 2 × Bool,
      unichainReducedCost absorbentUnichainMDP paramSwitchPerturbCost
        (unichainPotential paramSwitchPerturbCost hPd₁) sa =
          if sa = (1, true) then 1 else 0 := fun ⟨s, a⟩ ↦ by
    rw [unichainReducedCost_eq, pot_switch_false_1]
    fin_cases s <;> cases a <;>
      norm_num [Fin.sum_univ_two, absorbentUnichainMDP_apply, paramSwitchPerturbCost_apply]
  have hrc2_0 : ∀ sa : Fin 2 × Bool,
      unichainReducedCost absorbentUnichainMDP paramSwitchBaseCost
        (unichainPotential paramSwitchBaseCost hPd₂) sa =
          if sa = (0, false) then 1 / 2 else if sa = (1, false) then 1 else 0 := fun ⟨s, a⟩ ↦ by
    rw [unichainReducedCost_eq, pot_switch_true_0]
    fin_cases s <;> cases a <;>
      norm_num [Fin.sum_univ_two, absorbentUnichainMDP_apply, paramSwitchBaseCost_apply]
  have hrc2_1 : ∀ sa : Fin 2 × Bool,
      unichainReducedCost absorbentUnichainMDP paramSwitchPerturbCost
        (unichainPotential paramSwitchPerturbCost hPd₂) sa =
          if sa = (0, false) then -1 / 2 else if sa = (1, false) then -1 else 0 := fun ⟨s, a⟩ ↦ by
    rw [unichainReducedCost_eq, pot_switch_true_1]
    fin_cases s <;> cases a <;>
      norm_num [Fin.sum_univ_two, absorbentUnichainMDP_apply, paramSwitchPerturbCost_apply]
  have hL1 : unichainParamLower absorbentUnichainMDP paramSwitchBaseCost
      paramSwitchPerturbCost hPd₁ = ⊥ := by
    rw [unichainParamLower_eq_bot_iff]
    intro ⟨s, a⟩
    rw [hrc1_1]
    fin_cases s <;> cases a <;> norm_num
  have hU1 : unichainParamUpper absorbentUnichainMDP paramSwitchBaseCost
      paramSwitchPerturbCost hPd₁ = (1 : EReal) := by
    refine unichainParamUpper_eq_coe hPd₁ (sa₀ := (1, true))
      (by rw [hrc1_1]; norm_num) (by rw [hrc1_0, hrc1_1]; norm_num) fun ⟨s, a⟩ hsa ↦ ?_
    rw [hrc1_1] at hsa
    have hsa_eq : (s, a) = (1, true) := by
      fin_cases s <;> cases a <;> simp_all
    rw [hsa_eq, hrc1_0, hrc1_1]
    norm_num
  have hL2 : unichainParamLower absorbentUnichainMDP paramSwitchBaseCost
      paramSwitchPerturbCost hPd₂ = (1 : EReal) := by
    refine unichainParamLower_eq_coe hPd₂ (sa₀ := (1, false))
      (by rw [hrc2_1]; norm_num) (by rw [hrc2_0, hrc2_1]; norm_num) fun ⟨s, a⟩ hsa ↦ ?_
    rw [hrc2_1] at hsa
    rw [hrc2_0, hrc2_1]
    fin_cases s <;> cases a <;> dsimp only at hsa ⊢
    · norm_num
    · exfalso; norm_num at hsa
    · norm_num
    · exfalso; norm_num at hsa
  have hU2 : unichainParamUpper absorbentUnichainMDP paramSwitchBaseCost
      paramSwitchPerturbCost hPd₂ = ⊤ := by
    rw [unichainParamUpper_eq_top_iff]
    intro ⟨s, a⟩
    rw [hrc2_1]
    fin_cases s <;> cases a <;> norm_num
  have hg1 : policyAverageCost paramSwitchBaseCost hPd₁ = 0 ∧
      policyAverageCost paramSwitchPerturbCost hPd₁ = 1 := by
    rw [← sum_unichainPotential paramSwitchBaseCost hPd₁,
      ← sum_unichainPotential paramSwitchPerturbCost hPd₁, pot_switch_false_0, pot_switch_false_1]
    constructor <;> norm_num [Fin.sum_univ_two]
  have hg2 : policyAverageCost paramSwitchBaseCost hPd₂ = 1 ∧
      policyAverageCost paramSwitchPerturbCost hPd₂ = 0 := by
    rw [← sum_unichainPotential paramSwitchBaseCost hPd₂,
      ← sum_unichainPotential paramSwitchPerturbCost hPd₂, pot_switch_true_0, pot_switch_true_1]
    constructor <;> norm_num [Fin.sum_univ_two]
  refine ⟨inferInstance, inferInstance, hL1, hU1, hL2, hU2, fun y ↦ ?_⟩
  have hiff1 : LinearProgramming.IsDualFeasible (unichainOccupancyLPMatrix absorbentUnichainMDP)
      (Function.uncurry (paramSwitchBaseCost + y • paramSwitchPerturbCost))
      (unichainPotential (paramSwitchBaseCost + y • paramSwitchPerturbCost) hPd₁) ↔ y ≤ 1 := by
    rw [isDualFeasible_unichainPotential_linear_iff, hL1, hU1, ← EReal.coe_one,
      EReal.coe_le_coe_iff]
    refine ⟨fun ⟨_, _, hy⟩ ↦ hy, fun hy ↦ ⟨fun ⟨s, a⟩ _ ↦ ?_, bot_le, hy⟩⟩
    rw [hrc1_0]
    fin_cases s <;> cases a <;> norm_num
  have hiff2 : LinearProgramming.IsDualFeasible (unichainOccupancyLPMatrix absorbentUnichainMDP)
      (Function.uncurry (paramSwitchBaseCost + y • paramSwitchPerturbCost))
      (unichainPotential (paramSwitchBaseCost + y • paramSwitchPerturbCost) hPd₂) ↔ 1 ≤ y := by
    rw [isDualFeasible_unichainPotential_linear_iff, hL2, hU2, ← EReal.coe_one,
      EReal.coe_le_coe_iff]
    refine ⟨fun ⟨_, hy, _⟩ ↦ hy, fun hy ↦ ⟨fun ⟨s, a⟩ h0 ↦ ?_, hy, le_top⟩⟩
    rw [hrc2_1] at h0
    rw [hrc2_0]
    fin_cases s <;> cases a <;> simp at h0 ⊢
  refine ⟨hiff1, hiff2, ?_⟩
  rcases le_total y 1 with hy1 | hy1
  · have hopt := policyAverageCost_eq_optimalAverageCost_of_isDualFeasible_unichainPotential hU
      (paramSwitchBaseCost + y • paramSwitchPerturbCost) (hiff1.mpr hy1)
    rw [← hopt, policyAverageCost_linear, hg1.1, hg1.2, zero_add, mul_one, min_eq_left hy1]
  · have hopt := policyAverageCost_eq_optimalAverageCost_of_isDualFeasible_unichainPotential hU
      (paramSwitchBaseCost + y • paramSwitchPerturbCost) (hiff2.mpr hy1)
    rw [← hopt, policyAverageCost_linear, hg2.1, hg2.2, mul_zero, add_zero, min_eq_right hy1]

/-- Negative `[Nontrivial]` parametric witness on `Fin 2 × Bool`: for `absorbentUnichainMDP`,
base cost `absorbentCost`, constant perturbation `c₁ ≡ 1`, and `d ≡ false`, the parametric
reduced cost `ζ₁` vanishes identically via constant-shift invariance while `ζ₀ (1, true) = 1 > 0`,
so the dual-feasibility parameter set of `d` is empty (`∀ y, ¬ IsDualFeasible ...`). -/
theorem absorbentUnichainMDP_param_infeasible_witness :
    let hU := isUnichainMDP_absorbentUnichainMDP.2.2
    let d : Fin 2 → Bool := fun _ ↦ false
    let hPd := hU.isUnichain_deterministic d
    let c₁ : Fin 2 → Bool → ℝ := fun _ _ ↦ 1
    Nontrivial (Fin 2) ∧ Nontrivial Bool ∧
      (∀ sa : Fin 2 × Bool, unichainReducedCost absorbentUnichainMDP c₁
        (unichainPotential c₁ hPd) sa = 0) ∧
      0 < unichainReducedCost absorbentUnichainMDP absorbentCost
        (unichainPotential absorbentCost hPd) (1, true) ∧
      ∀ y : ℝ, ¬ LinearProgramming.IsDualFeasible (unichainOccupancyLPMatrix absorbentUnichainMDP)
        (Function.uncurry (absorbentCost + y • c₁))
        (unichainPotential (absorbentCost + y • c₁) hPd) := by
  dsimp only
  let hU := isUnichainMDP_absorbentUnichainMDP.2.2
  let d : Fin 2 → Bool := fun _ ↦ false
  let hPd := hU.isUnichain_deterministic d
  let c₁ : Fin 2 → Bool → ℝ := fun _ _ ↦ 1
  have hrc1 : ∀ sa : Fin 2 × Bool,
      unichainReducedCost absorbentUnichainMDP c₁ (unichainPotential c₁ hPd) sa = 0 := by
    intro sa
    rw [unichainReducedCost_const_self hU.isMDPTransitionKernel 1 hPd, Pi.zero_apply]
  have hrc0 : 0 < unichainReducedCost absorbentUnichainMDP absorbentCost
      (unichainPotential absorbentCost hPd) (1, true) := by
    have hpot : unichainPotential absorbentCost hPd =
        fun s : Fin 2 ↦ if s = 0 then (9 : ℝ) else -7 := by
      refine unichainPotential_absorbent_eq_of_cost absorbentCost (fun _ ↦ false)
        (fun s : Fin 2 ↦ if s = 0 then (9 : ℝ) else -7) ?_
      ext s
      fin_cases s <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        mdpPolicyTransitionMatrix_deterministicPolicyMatrix,
        mdpPolicyCost_deterministicPolicyMatrix, absorbentUnichainMDP_apply, absorbentCost_apply]
    rw [unichainReducedCost_eq, hpot]
    norm_num [Fin.sum_univ_two, absorbentUnichainMDP_apply, absorbentCost_apply]
  refine ⟨inferInstance, inferInstance, hrc1, hrc0, fun y hdual ↦ ?_⟩
  have h0 := (isDualFeasible_unichainPotential_linear_iff absorbentUnichainMDP absorbentCost c₁ y
    hPd).mp hdual |>.1 (1, true) (hrc1 (1, true))
  linarith

end Witnesses

end ProbabilityTheory
