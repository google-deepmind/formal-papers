module

public import PaperLib.Probability.Control.BellmanDuality
public import PaperLib.Probability.MarkovGame.Basic

/-!
# Matrix Resolvent Representation, Cost-Minimization LP Duality, and Parametric Concavity

This module develops matrix resolvent representations, componentwise and positive-weight policy
minimization, cost-minimization Bellman linear programming duality, parametric concavity and
finite-affine piecewise-linearity, and concrete non-vacuity and sharpness witnesses on top of
`PaperLib.Probability.Control.BellmanDuality`:

1. **Matrix resolvent formula**: entrywise unit bound `IsStochasticMatrix.le_one`, Neumann series
   matrix `neumannSeriesMatrix`, two-sided inversion identities for `1 - γ • M` and `1 - γ • Mᵀ`
   when `IsStochasticMatrix M` and `0 ≤ γ < 1`, entrywise nonnegativity, `tsum` matrix-vector
   expansions, and the resolvent formula `mdpPolicyValue_deterministic_eq_inv_mulVec`.
2. **Componentwise & positive-weight policy minimization**: deterministic policy lower bounds,
   pointwise and nonnegative-weight `Finset.inf'` formulas, and characterization of deterministic
   policy optimality via minimization of strictly positive weighted sums.
3. **Cost-minimization Bellman primal & dual linear programming**: Bellman subharmonicity
   (`IsMdpSubharmonic`), primal maximization attainment and strict-weight uniqueness
   (`isGreatest_mdpSubharmonic_obj`, `eq_mdpOptimalValue_of_isMdpSubharmonic_of_sum_pos_eq`,
   `argmax_mdpSubharmonic_eq_singleton`), cost occupancy flows (`IsMdpCostOccupancyFlow`,
   `mdpCostOccupancyFlow`), weak duality, complementary slackness, and strong LP duality
   (`mdp_cost_weak_duality`, `mdp_cost_complementary_slackness_iff`, `mdp_cost_strong_lp_duality`).
4. **Parametric concavity & finite-affine piecewise-linearity**: concavity of policy values, optimal
   values, and nonnegative-weight sums under parametrically concave costs
   (`concaveOn_mdpPolicyValue`, `concaveOn_mdpOptimalValue`, `concaveOn_sum_mdpOptimalValue`),
   together with affine-map representation `mdpPolicyValueAffineMap`, finite-affine `inf'` formulas,
   and continuity (`continuous_mdpOptimalValue_of_affine`,
   `continuous_sum_mdpOptimalValue_of_affine`).
5. **Concrete non-vacuity and sharpness witnesses**: positive and negative witnesses on `Bool` for
   `IsMdpSubharmonic` and `IsMdpCostOccupancyFlow`, boundary-weight non-uniqueness at `w true = 0`,
   and a `Fin 1 × Fin 2` affine-cost witness giving `v*(x) = -2 * |x|` that fails convexity.

## Main declarations

* `ProbabilityTheory.IsStochasticMatrix.le_one`, `ProbabilityTheory.neumannSeriesMatrix`,
  `ProbabilityTheory.one_sub_smul_mul_neumannSeriesMatrix`,
  `ProbabilityTheory.neumannSeriesMatrix_mul_one_sub_smul`,
  `ProbabilityTheory.inv_one_sub_smul_eq_neumannSeriesMatrix`,
  `ProbabilityTheory.inv_one_sub_smul_nonneg`,
  `ProbabilityTheory.inv_one_sub_smul_mulVec_eq_tsum`,
  `ProbabilityTheory.isUnit_one_sub_smul_transpose`,
  `ProbabilityTheory.inv_one_sub_smul_transpose_eq`,
  `ProbabilityTheory.inv_one_sub_smul_transpose_nonneg`,
  `ProbabilityTheory.inv_one_sub_smul_transpose_mulVec_eq_tsum`,
  `ProbabilityTheory.mdpPolicyValue_deterministic_eq_inv_mulVec`.
* `ProbabilityTheory.mdpOptimalValue_le_mdpPolicyValue_deterministic`,
  `ProbabilityTheory.mdpOptimalValue_eq_inf'_deterministic`,
  `ProbabilityTheory.sum_nonneg_mul_mdpOptimalValue_eq_inf'`,
  `ProbabilityTheory.mdpPolicyValue_deterministic_eq_optimal_iff_isMin_sum_pos`.
* `ProbabilityTheory.IsMdpSubharmonic`,
  `ProbabilityTheory.isMdpSubharmonic_iff_le_mdpBellmanValueOp`,
  `ProbabilityTheory.IsMdpSubharmonic.le_mdpOptimalValue`,
  `ProbabilityTheory.isMdpSubharmonic_mdpOptimalValue`,
  `ProbabilityTheory.isGreatest_mdpSubharmonic_obj`,
  `ProbabilityTheory.eq_mdpOptimalValue_of_isMdpSubharmonic_of_sum_pos_eq`,
  `ProbabilityTheory.argmax_mdpSubharmonic_eq_singleton`,
  `ProbabilityTheory.IsMdpCostOccupancyFlow`, `ProbabilityTheory.mdpCostOccupancyFlow`,
  `ProbabilityTheory.isMdpCostOccupancyFlow_mdpCostOccupancyFlow`,
  `ProbabilityTheory.sum_mdpCostOccupancyFlow_mul_cost`,
  `ProbabilityTheory.mdp_cost_weak_duality`,
  `ProbabilityTheory.mdp_cost_complementary_slackness_iff`,
  `ProbabilityTheory.mdp_cost_strong_lp_duality`.
* `ProbabilityTheory.concaveOn_mdpPolicyValue`, `ProbabilityTheory.concaveOn_mdpOptimalValue`,
  `ProbabilityTheory.concaveOn_sum_mdpOptimalValue`, `ProbabilityTheory.mdpPolicyValueAffineMap`,
  `ProbabilityTheory.mdpOptimalValue_eq_inf'_affineMap`,
  `ProbabilityTheory.sum_mdpOptimalValue_eq_inf'_affineMap`,
  `ProbabilityTheory.continuous_mdpOptimalValue_of_affine`,
  `ProbabilityTheory.continuous_sum_mdpOptimalValue_of_affine`.
* `ProbabilityTheory.exists_nontrivial_isMdpSubharmonic_bool`,
  `ProbabilityTheory.exists_not_isMdpSubharmonic_bool`,
  `ProbabilityTheory.exists_nontrivial_isMdpCostOccupancyFlow_bool`,
  `ProbabilityTheory.exists_not_isMdpCostOccupancyFlow_bool`,
  `ProbabilityTheory.exists_isMdpSubharmonic_unique_of_pos_weight_bool`,
  `ProbabilityTheory.exists_isMdpSubharmonic_eq_sum_ne_mdpOptimalValue_of_zero_weight`,
  `ProbabilityTheory.not_convexOn_mdpOptimalValue_fin_one_fin_two`.

## References

* Seth Brown, Saumya Sinha, Andrew J Schaefer, *Markov Decision Process Design: A Framework for
  Integrating Strategic and Operational Decisions*, arXiv:2304.03765 (2023) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Finset Matrix
open scoped BigOperators

namespace ProbabilityTheory

/-! ### 1. Matrix Resolvent Formula -/

section MatrixResolvent

/-- Every entry of a row-stochastic matrix over an ordered additive monoid is at most $1$. -/
theorem IsStochasticMatrix.le_one {S₁ S₂ R : Type*} [Fintype S₂] [Semiring R] [PartialOrder R]
    [IsOrderedAddMonoid R] {M : Matrix S₁ S₂ R} (hM : IsStochasticMatrix M) (x : S₁) (y : S₂) :
    M x y ≤ 1 :=
  hM.row_sum x ▸ Finset.single_le_sum (fun z _ ↦ hM.nonneg x z) (Finset.mem_univ y)

private lemma isStochasticMatrix_pow {S : Type*} [Fintype S] [DecidableEq S] {M : Matrix S S ℝ}
    (hM : IsStochasticMatrix M) (t : ℕ) : IsStochasticMatrix (M ^ t) := by
  induction t with
  | zero => rw [pow_zero]; exact isStochasticMatrix_one
  | succ _ ih => rw [pow_succ]; exact ih.mul hM

private lemma summable_pow_mul_entry {S : Type*} [Fintype S] [DecidableEq S] {M : Matrix S S ℝ}
    (hM : IsStochasticMatrix M) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s s' : S) :
    Summable (fun t : ℕ ↦ γ ^ t * (M ^ t) s s') := by
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one hγ₀ hγ₁) fun t ↦ ?_
  have hMt := isStochasticMatrix_pow hM t
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ t),
    abs_of_nonneg (hMt.nonneg s s')]
  exact mul_le_of_le_one_right (pow_nonneg hγ₀ t) (hMt.le_one s s')

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Neumann series matrix $\sum_{t=0}^\infty \gamma^t M^t$ defined entrywise on a finite state
space $S$. -/
noncomputable def neumannSeriesMatrix (M : Matrix S S ℝ) (γ : ℝ) : Matrix S S ℝ :=
  Matrix.of fun s s' ↦ ∑' t : ℕ, γ ^ t * (M ^ t) s s'

/-- Definitional formula for `neumannSeriesMatrix M γ`. -/
lemma neumannSeriesMatrix_def (M : Matrix S S ℝ) (γ : ℝ) :
    neumannSeriesMatrix M γ = Matrix.of fun s s' ↦ ∑' t : ℕ, γ ^ t * (M ^ t) s s' := rfl

/-- Entrywise evaluation of `neumannSeriesMatrix M γ` at states `s` and `s'`. -/
@[simp, grind =]
lemma neumannSeriesMatrix_apply (M : Matrix S S ℝ) (γ : ℝ) (s s' : S) :
    neumannSeriesMatrix M γ s s' = ∑' t : ℕ, γ ^ t * (M ^ t) s s' := rfl

/-- Left resolvent identity $(I - \gamma M) \sum_{t=0}^\infty \gamma^t M^t = I$ for a
row-stochastic matrix $M$ and $0 \le \gamma < 1$. -/
theorem one_sub_smul_mul_neumannSeriesMatrix {M : Matrix S S ℝ} (hM : IsStochasticMatrix M)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    (1 - γ • M) * neumannSeriesMatrix M γ = 1 := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
  ext s s'
  have hsum := summable_pow_mul_entry hM hγ₀ hγ₁ s s'
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    neumannSeriesMatrix_apply]
  have htail : γ * ∑ k, M s k * (∑' t : ℕ, γ ^ t * (M ^ t) k s') =
      ∑' t : ℕ, γ ^ (t + 1) * (M ^ (t + 1)) s s' := by
    rw [Finset.mul_sum]
    have hterm : ∀ k : S, γ * (M s k * ∑' t : ℕ, γ ^ t * (M ^ t) k s') =
        ∑' t : ℕ, γ * M s k * (γ ^ t * (M ^ t) k s') := fun _ ↦ by
      rw [← mul_assoc, ← tsum_mul_left]
    simp_rw [hterm]
    rw [← Summable.tsum_finsetSum
      (fun k _ ↦ (summable_pow_mul_entry hM hγ₀ hγ₁ k s').mul_left _)]
    refine tsum_congr fun t ↦ ?_
    rw [pow_succ', pow_succ', Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [htail, hsum.tsum_eq_zero_add]
  simp [pow_zero]

/-- Right resolvent identity $\bigl(\sum_{t=0}^\infty \gamma^t M^t\bigr)(I - \gamma M) = I$ for a
row-stochastic matrix $M$ and $0 \le \gamma < 1$. -/
theorem neumannSeriesMatrix_mul_one_sub_smul {M : Matrix S S ℝ} (hM : IsStochasticMatrix M)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    neumannSeriesMatrix M γ * (1 - γ • M) = 1 :=
  mul_eq_one_comm.mp (one_sub_smul_mul_neumannSeriesMatrix hM hγ₀ hγ₁)

/-- Exact inverse formula $(I - \gamma M)^{-1} = \sum_{t=0}^\infty \gamma^t M^t$ for a
row-stochastic matrix $M$ and $0 \le \gamma < 1$. -/
theorem inv_one_sub_smul_eq_neumannSeriesMatrix {M : Matrix S S ℝ} (hM : IsStochasticMatrix M)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    (1 - γ • M)⁻¹ = neumannSeriesMatrix M γ :=
  Matrix.inv_eq_right_inv (one_sub_smul_mul_neumannSeriesMatrix hM hγ₀ hγ₁)

/-- Entrywise nonnegativity of the matrix resolvent $(I - \gamma M)^{-1}$ for row-stochastic $M$
and $0 \le \gamma < 1$. -/
theorem inv_one_sub_smul_nonneg {M : Matrix S S ℝ} (hM : IsStochasticMatrix M) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ∀ s s', 0 ≤ (1 - γ • M)⁻¹ s s' := by
  rw [inv_one_sub_smul_eq_neumannSeriesMatrix hM hγ₀ hγ₁]
  intro s s'
  rw [neumannSeriesMatrix_apply]
  exact tsum_nonneg fun t ↦
    mul_nonneg (pow_nonneg hγ₀ t) ((isStochasticMatrix_pow hM t).nonneg s s')

/-- Neumann-series action $((I - \gamma M)^{-1} *_{\mathrm{v}} h)(s) =
\sum_{t=0}^\infty \gamma^t (M^t *_{\mathrm{v}} h)(s)$ for row-stochastic $M$ and
$0 \le \gamma < 1$. -/
theorem inv_one_sub_smul_mulVec_eq_tsum {M : Matrix S S ℝ} (hM : IsStochasticMatrix M) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (h : S → ℝ) (s : S) :
    ((1 - γ • M)⁻¹ *ᵥ h) s = ∑' t : ℕ, γ ^ t * ((M ^ t) *ᵥ h) s :=
  one_sub_smul_inv_mulVec_eq_tsum hM hγ₀ hγ₁ h s

/-- For a row-stochastic matrix $M$ and $0 \le \gamma < 1$, $I - \gamma M^{\mathsf{T}}$ is a
unit. -/
theorem isUnit_one_sub_smul_transpose {M : Matrix S S ℝ} (hM : IsStochasticMatrix M) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    IsUnit (1 - γ • Mᵀ) := by
  have hT : (1 - γ • M)ᵀ = 1 - γ • Mᵀ := by simp
  have hmul : (1 - γ • Mᵀ) * (neumannSeriesMatrix M γ)ᵀ = 1 := by
    rw [← hT, ← Matrix.transpose_mul, neumannSeriesMatrix_mul_one_sub_smul hM hγ₀ hγ₁,
      Matrix.transpose_one]
  exact ⟨⟨1 - γ • Mᵀ, (neumannSeriesMatrix M γ)ᵀ, hmul, mul_eq_one_comm.mp hmul⟩, rfl⟩

/-- Exact transpose resolvent formula $(I - \gamma M^{\mathsf{T}})^{-1} =
(\sum_{t=0}^\infty \gamma^t M^t)^{\mathsf{T}}$ for row-stochastic $M$ and $0 \le \gamma < 1$. -/
theorem inv_one_sub_smul_transpose_eq {M : Matrix S S ℝ} (hM : IsStochasticMatrix M) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    (1 - γ • Mᵀ)⁻¹ = (neumannSeriesMatrix M γ)ᵀ := by
  have hT : (1 - γ • M)ᵀ = 1 - γ • Mᵀ := by simp
  rw [← hT, ← Matrix.transpose_nonsing_inv, inv_one_sub_smul_eq_neumannSeriesMatrix hM hγ₀ hγ₁]

/-- Entrywise nonnegativity of the transpose resolvent $(I - \gamma M^{\mathsf{T}})^{-1}$ for
row-stochastic $M$ and $0 \le \gamma < 1$. -/
theorem inv_one_sub_smul_transpose_nonneg {M : Matrix S S ℝ} (hM : IsStochasticMatrix M) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ∀ s s', 0 ≤ (1 - γ • Mᵀ)⁻¹ s s' := by
  rw [inv_one_sub_smul_transpose_eq hM hγ₀ hγ₁, ← inv_one_sub_smul_eq_neumannSeriesMatrix hM hγ₀
    hγ₁]
  intro s s'
  exact inv_one_sub_smul_nonneg hM hγ₀ hγ₁ s' s

/-- Neumann-series action $((I - \gamma M^{\mathsf{T}})^{-1} *_{\mathrm{v}} w)(s) =
\sum_{t=0}^\infty \gamma^t ((M^{\mathsf{T}})^t *_{\mathrm{v}} w)(s)$ for row-stochastic $M$ and
$0 \le \gamma < 1$. -/
theorem inv_one_sub_smul_transpose_mulVec_eq_tsum {M : Matrix S S ℝ} (hM : IsStochasticMatrix M)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (w : S → ℝ) (s : S) :
    ((1 - γ • Mᵀ)⁻¹ *ᵥ w) s = ∑' t : ℕ, γ ^ t * ((Mᵀ ^ t) *ᵥ w) s := by
  rw [inv_one_sub_smul_transpose_eq hM hγ₀ hγ₁]
  have hsum : HasSum (fun t : ℕ ↦ ∑ s', γ ^ t * ((Mᵀ ^ t) s s' * w s'))
      (∑ s', neumannSeriesMatrix M γ s' s * w s') := by
    refine hasSum_sum fun s' _ ↦ ?_
    have ht : (fun t : ℕ ↦ γ ^ t * ((Mᵀ ^ t) s s' * w s')) =
        fun t : ℕ ↦ (γ ^ t * (M ^ t) s' s) * w s' := by
      funext t
      rw [← Matrix.transpose_pow, Matrix.transpose_apply, mul_assoc]
    rw [ht]
    exact ((summable_pow_mul_entry hM hγ₀ hγ₁ s' s).hasSum).mul_right (w s')
  simpa only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum] using
    hsum.tsum_eq.symm

/-- Resolvent representation $V^{\pi_d} = (I - \gamma P^{\pi_d})^{-1} *_{\mathrm{v}} c_d$ of
the discounted value vector of any deterministic decision rule $d : S \to A$. -/
theorem mdpPolicyValue_deterministic_eq_inv_mulVec {A : Type*} [Fintype A] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (c : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (d : S → A) :
    mdpPolicyValue P c γ (deterministicPolicyMatrix d) =
      (1 - γ • mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d))⁻¹ *ᵥ
        (fun s ↦ c s (d s)) := by
  set π := deterministicPolicyMatrix d
  set M := mdpPolicyTransitionMatrix P π
  set V := (1 - γ • M)⁻¹ *ᵥ (fun s ↦ c s (d s))
  have hπ : IsStochasticMatrix π := isStochasticMatrix_deterministicPolicyMatrix d
  have hM : IsStochasticMatrix M := isStochasticMatrix_mdpPolicyTransitionMatrix hP hπ
  have hdet : IsUnit (1 - γ • M).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_smul_of_isStochasticMatrix hM hγ₀ hγ₁)
  have hmul : (1 - γ • M) *ᵥ V = fun s ↦ c s (d s) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hfp : mdpPolicyBellmanOp P c γ π V = V := by
    ext s
    have hs := congr_fun hmul s
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul] at hs
    rw [mdpPolicyBellmanOp_apply, mdpPolicyCost_deterministicPolicyMatrix]
    simp only [Matrix.mulVec, dotProduct] at hs
    linarith
  exact (eq_mdpPolicyValue_of_fixedPt hP c hγ₀ hγ₁ hπ hfp).symm

end MatrixResolvent

/-! ### 2. Componentwise & Positive-Weight Policy Minimization -/

section PolicyMinimization

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]

/-- Componentwise optimality over deterministic stationary policies: $V^*(s) \le V^{\pi_d}(s)$ for
every $d : S \to A$ and $s \in S$. -/
theorem mdpOptimalValue_le_mdpPolicyValue_deterministic {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (c : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (d : S → A) (s : S) :
    mdpOptimalValue P c γ s ≤ mdpPolicyValue P c γ (deterministicPolicyMatrix d) s :=
  mdpOptimalValue_le_mdpPolicyValue hP c hγ₀ hγ₁ (isStochasticMatrix_deterministicPolicyMatrix d) s

/-- Componentwise deterministic minimization formula
$V^*(s) = \min_{d : S \to A} V^{\pi_d}(s)$ at every state $s \in S$. -/
theorem mdpOptimalValue_eq_inf'_deterministic [DecidableEq S] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (c : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (s : S) :
    mdpOptimalValue P c γ s =
      Finset.univ.inf' Finset.univ_nonempty
        (fun d : S → A ↦ mdpPolicyValue P c γ (deterministicPolicyMatrix d) s) := by
  refine le_antisymm ?_ ?_
  · exact Finset.le_inf' Finset.univ_nonempty _ fun d _ ↦
      mdpOptimalValue_le_mdpPolicyValue_deterministic hP c hγ₀ hγ₁ d s
  · rw [← congr_fun (mdpPolicyValue_mdpGreedyRule hP c hγ₀ hγ₁) s]
    exact Finset.inf'_le (fun d : S → A ↦ mdpPolicyValue P c γ (deterministicPolicyMatrix d) s)
      (Finset.mem_univ (mdpGreedyRule P c γ))

/-- For any nonnegative state weights $\beta \ge 0$, the weighted optimal value equals the minimum
weighted deterministic policy value over all $d : S \to A$. -/
theorem sum_nonneg_mul_mdpOptimalValue_eq_inf' [DecidableEq S] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (c : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {β : S → ℝ} (hβ : ∀ s, 0 ≤ β s) :
    ∑ s, β s * mdpOptimalValue P c γ s =
      Finset.univ.inf' Finset.univ_nonempty
        (fun d : S → A ↦ ∑ s, β s * mdpPolicyValue P c γ (deterministicPolicyMatrix d) s) := by
  refine le_antisymm ?_ ?_
  · exact Finset.le_inf' Finset.univ_nonempty _ fun d _ ↦ Finset.sum_le_sum fun s _ ↦
      mul_le_mul_of_nonneg_left
        (mdpOptimalValue_le_mdpPolicyValue_deterministic hP c hγ₀ hγ₁ d s) (hβ s)
  · have hgreed := mdpPolicyValue_mdpGreedyRule hP c hγ₀ hγ₁
    calc
      Finset.univ.inf' Finset.univ_nonempty
          (fun d : S → A ↦ ∑ s, β s * mdpPolicyValue P c γ (deterministicPolicyMatrix d) s)
        ≤ ∑ s, β s * mdpPolicyValue P c γ (deterministicPolicyMatrix (mdpGreedyRule P c γ)) s :=
          Finset.inf'_le _ (Finset.mem_univ _)
      _ = ∑ s, β s * mdpOptimalValue P c γ s := by simp_rw [hgreed]

/-- For strictly positive state weights $\beta(s) > 0$, a deterministic decision rule $d$ attains
$V^{\pi_d} = V^*$ if and only if $d$ minimizes $\sum_s \beta(s)\,V^{\pi_{d'}}(s)$ over all
$d' : S \to A$. -/
theorem mdpPolicyValue_deterministic_eq_optimal_iff_isMin_sum_pos {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (c : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {β : S → ℝ} (hβ : ∀ s, 0 < β s) (d : S → A) :
    mdpPolicyValue P c γ (deterministicPolicyMatrix d) = mdpOptimalValue P c γ ↔
      IsMinOn
        (fun d' : S → A ↦ ∑ s, β s * mdpPolicyValue P c γ (deterministicPolicyMatrix d') s)
        Set.univ d := by
  constructor
  · intro hd d' _
    dsimp only
    rw [hd]
    exact Finset.sum_le_sum fun s _ ↦
      mul_le_mul_of_nonneg_left
        (mdpOptimalValue_le_mdpPolicyValue_deterministic hP c hγ₀ hγ₁ d' s) (hβ s).le
  · intro hmin
    have hle : ∑ s, β s * mdpPolicyValue P c γ (deterministicPolicyMatrix d) s ≤
        ∑ s, β s * mdpOptimalValue P c γ s := by
      have h := hmin (Set.mem_univ (mdpGreedyRule P c γ))
      change ∑ s, β s * mdpPolicyValue P c γ (deterministicPolicyMatrix d) s ≤
          ∑ s, β s * mdpPolicyValue P c γ (deterministicPolicyMatrix (mdpGreedyRule P c γ)) s
        at h
      rwa [mdpPolicyValue_mdpGreedyRule hP c hγ₀ hγ₁] at h
    have hdiff : ∑ s, β s *
        (mdpPolicyValue P c γ (deterministicPolicyMatrix d) s - mdpOptimalValue P c γ s) = 0 := by
      have hge : ∑ s, β s * mdpOptimalValue P c γ s ≤
          ∑ s, β s * mdpPolicyValue P c γ (deterministicPolicyMatrix d) s :=
        Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
          (mdpOptimalValue_le_mdpPolicyValue_deterministic hP c hγ₀ hγ₁ d s) (hβ s).le
      have heq : ∑ s, β s * mdpPolicyValue P c γ (deterministicPolicyMatrix d) s =
          ∑ s, β s * mdpOptimalValue P c γ s := le_antisymm hle hge
      simp only [mul_sub, Finset.sum_sub_distrib, heq, sub_self]
    have hnn : ∀ s ∈ (Finset.univ : Finset S), 0 ≤ β s *
        (mdpPolicyValue P c γ (deterministicPolicyMatrix d) s - mdpOptimalValue P c γ s) :=
      fun s _ ↦ mul_nonneg (hβ s).le (sub_nonneg.mpr
        (mdpOptimalValue_le_mdpPolicyValue_deterministic hP c hγ₀ hγ₁ d s))
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdiff
    ext s
    exact sub_eq_zero.mp ((mul_eq_zero.mp (hall s (Finset.mem_univ s))).resolve_left (hβ s).ne')

end PolicyMinimization

/-! ### 3. Cost-Minimization Bellman Primal & Dual Linear Programming -/

section CostLinearProgramming

section SubharmonicDefs

variable {S A : Type*} [Fintype S]

/-- Cost-minimization Bellman subharmonicity: $v \in \mathbb{R}^S$ satisfies
$v(s) \le c(s, a) + \gamma \sum_{s' \in S} P(s, a, s')\,v(s')$ for all $(s, a) \in S \times A$. -/
def IsMdpSubharmonic (P : S → A → S → ℝ) (c : S → A → ℝ) (γ : ℝ) (v : S → ℝ) : Prop :=
  ∀ s a, v s ≤ c s a + γ * ∑ s', P s a s' * v s'

/-- Definitional formula for `IsMdpSubharmonic P c γ v`. -/
lemma isMdpSubharmonic_def (P : S → A → S → ℝ) (c : S → A → ℝ) (γ : ℝ) (v : S → ℝ) :
    IsMdpSubharmonic P c γ v = ∀ s a, v s ≤ c s a + γ * ∑ s', P s a s' * v s' := rfl

/-- Entrywise characterization of `IsMdpSubharmonic`. -/
@[simp, grind =]
lemma isMdpSubharmonic_iff (P : S → A → S → ℝ) (c : S → A → ℝ) (γ : ℝ) (v : S → ℝ) :
    IsMdpSubharmonic P c γ v ↔ ∀ s a, v s ≤ c s a + γ * ∑ s', P s a s' * v s' := Iff.rfl

/-- Characterization of Bellman subharmonicity as $v \le B v$. -/
lemma isMdpSubharmonic_iff_le_mdpBellmanValueOp [Fintype A] [Nonempty A] (P : S → A → S → ℝ)
    (c : S → A → ℝ) (γ : ℝ) (v : S → ℝ) :
    IsMdpSubharmonic P c γ v ↔ v ≤ mdpBellmanValueOp P c γ v := by
  simp only [isMdpSubharmonic_iff, Pi.le_def, mdpBellmanValueOp_apply,
    Finset.le_inf'_iff Finset.univ_nonempty, Finset.mem_univ, forall_true_left]

/-- Every Bellman subharmonic vector $v$ is bounded above pointwise by $V^*$. -/
theorem IsMdpSubharmonic.le_mdpOptimalValue [Fintype A] [Nonempty A] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {c : S → A → ℝ} {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {v : S → ℝ} (hv : IsMdpSubharmonic P c γ v) :
    v ≤ mdpOptimalValue P c γ := by
  have hmono : Monotone (mdpBellmanValueOp P c γ) := fun u₁ u₂ hu s ↦
    Finset.le_inf' Finset.univ_nonempty _ fun a _ ↦
      (Finset.inf'_le _ (Finset.mem_univ a)).trans (add_le_add_right
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s' _ ↦
          mul_le_mul_of_nonneg_left (hu s') (hP.nonneg s a s')) hγ₀) _)
  have hstep : v ≤ mdpBellmanValueOp P c γ v :=
    (isMdpSubharmonic_iff_le_mdpBellmanValueOp P c γ v).mp hv
  have hiter : ∀ n : ℕ, v ≤ (mdpBellmanValueOp P c γ)^[n] v := fun n ↦ by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hstep.trans (hmono ih)
  intro s
  exact ge_of_tendsto'
    (((continuous_apply s).tendsto _).comp (tendsto_iterate_mdpBellmanValueOp hP c hγ₀ hγ₁ v))
    fun n ↦ hiter n s

/-- The optimal state-value function $V^*$ is Bellman subharmonic. -/
theorem isMdpSubharmonic_mdpOptimalValue [Fintype A] [Nonempty A] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (c : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    IsMdpSubharmonic P c γ (mdpOptimalValue P c γ) :=
  (isMdpSubharmonic_iff_le_mdpBellmanValueOp P c γ _).mpr
    (mdpBellmanValueOp_mdpOptimalValue hP c hγ₀ hγ₁).ge

end SubharmonicDefs

section PrimalLP

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]

/-- Primal linear-programming attainment: for nonnegative weights $w \ge 0$, the maximum of
$\sum_s w(s)\,v(s)$ over Bellman subharmonic vectors equals $\sum_s w(s)\,V^*(s)$. -/
theorem isGreatest_mdpSubharmonic_obj {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (c : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) :
    IsGreatest ((fun v : S → ℝ ↦ ∑ s, w s * v s) '' {v | IsMdpSubharmonic P c γ v})
      (∑ s, w s * mdpOptimalValue P c γ s) := by
  refine ⟨⟨mdpOptimalValue P c γ, isMdpSubharmonic_mdpOptimalValue hP c hγ₀ hγ₁, rfl⟩, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  exact Finset.sum_le_sum fun s _ ↦
    mul_le_mul_of_nonneg_left (hv.le_mdpOptimalValue hP hγ₀ hγ₁ s) (hw s)

/-- Strict-weight uniqueness: when $w(s) > 0$ for every $s \in S$, $V^*$ is the unique Bellman
subharmonic vector attaining $\sum_s w(s)\,v(s) = \sum_s w(s)\,V^*(s)$. -/
theorem eq_mdpOptimalValue_of_isMdpSubharmonic_of_sum_pos_eq {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (c : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {w : S → ℝ} (hw : ∀ s, 0 < w s) {v : S → ℝ} (hv : IsMdpSubharmonic P c γ v)
    (hsum : ∑ s, w s * v s = ∑ s, w s * mdpOptimalValue P c γ s) :
    v = mdpOptimalValue P c γ := by
  have hle := hv.le_mdpOptimalValue hP hγ₀ hγ₁
  have hdiff : ∑ s, w s * (mdpOptimalValue P c γ s - v s) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, hsum, sub_self]
  have hnn : ∀ s ∈ (Finset.univ : Finset S), 0 ≤ w s * (mdpOptimalValue P c γ s - v s) :=
    fun s _ ↦ mul_nonneg (hw s).le (sub_nonneg.mpr (hle s))
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdiff
  ext s
  exact (sub_eq_zero.mp
    ((mul_eq_zero.mp (hall s (Finset.mem_univ s))).resolve_left (hw s).ne')).symm

/-- When $w(s) > 0$ for every $s \in S$, the set of primal maximizers over Bellman subharmonic
vectors is the singleton $\{V^*\}$. -/
theorem argmax_mdpSubharmonic_eq_singleton {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (c : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {w : S → ℝ} (hw : ∀ s, 0 < w s) :
    {v : S → ℝ | IsMdpSubharmonic P c γ v ∧
        IsMaxOn (fun u ↦ ∑ s, w s * u s) {u | IsMdpSubharmonic P c γ u} v} =
      {mdpOptimalValue P c γ} := by
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hv, hmax⟩
    have hVstar : IsMdpSubharmonic P c γ (mdpOptimalValue P c γ) :=
      isMdpSubharmonic_mdpOptimalValue hP c hγ₀ hγ₁
    have hsum : ∑ s, w s * v s = ∑ s, w s * mdpOptimalValue P c γ s := le_antisymm
      (Finset.sum_le_sum fun s _ ↦
        mul_le_mul_of_nonneg_left (hv.le_mdpOptimalValue hP hγ₀ hγ₁ s) (hw s).le)
      (hmax hVstar)
    exact eq_mdpOptimalValue_of_isMdpSubharmonic_of_sum_pos_eq hP c hγ₀ hγ₁ hw hv hsum
  · rintro rfl
    refine ⟨isMdpSubharmonic_mdpOptimalValue hP c hγ₀ hγ₁, fun u hu ↦ ?_⟩
    exact (isGreatest_mdpSubharmonic_obj hP c hγ₀ hγ₁ fun s ↦ (hw s).le).2 ⟨u, hu, rfl⟩

end PrimalLP

section OccupancyFlow

variable {S A : Type*} [Fintype S] [Fintype A]

/-- Discounted cost-minimization state-action occupancy flow predicate: $\mu \ge 0$ and
$\sum_{a \in A} \mu(s, a) - \gamma \sum_{s', a} \mu(s', a)\,P(s', a, s) = w(s)$ for all
$s \in S$. -/
def IsMdpCostOccupancyFlow (P : S → A → S → ℝ) (γ : ℝ) (w : S → ℝ) (μ : S × A → ℝ) : Prop :=
  (∀ s a, 0 ≤ μ (s, a)) ∧ ∀ s, (∑ a, μ (s, a)) - γ * ∑ s', ∑ a, μ (s', a) * P s' a s = w s

/-- Definitional formula for `IsMdpCostOccupancyFlow P γ w μ`. -/
lemma isMdpCostOccupancyFlow_def (P : S → A → S → ℝ) (γ : ℝ) (w : S → ℝ) (μ : S × A → ℝ) :
    IsMdpCostOccupancyFlow P γ w μ =
      ((∀ s a, 0 ≤ μ (s, a)) ∧
        ∀ s, (∑ a, μ (s, a)) - γ * ∑ s', ∑ a, μ (s', a) * P s' a s = w s) := rfl

/-- Characterization of `IsMdpCostOccupancyFlow` by nonnegativity and flow balance. -/
@[simp, grind =]
lemma isMdpCostOccupancyFlow_iff (P : S → A → S → ℝ) (γ : ℝ) (w : S → ℝ) (μ : S × A → ℝ) :
    IsMdpCostOccupancyFlow P γ w μ ↔
      (∀ s a, 0 ≤ μ (s, a)) ∧ ∀ s, (∑ a, μ (s, a)) - γ * ∑ s', ∑ a, μ (s', a) * P s' a s = w s :=
  Iff.rfl

/-- Every entry of an MDP cost occupancy flow is nonnegative. -/
lemma IsMdpCostOccupancyFlow.nonneg {P : S → A → S → ℝ} {γ : ℝ} {w : S → ℝ} {μ : S × A → ℝ}
    (hμ : IsMdpCostOccupancyFlow P γ w μ) (s : S) (a : A) : 0 ≤ μ (s, a) :=
  hμ.1 s a

/-- Flow balance equation of an MDP cost occupancy flow at state `s`. -/
lemma IsMdpCostOccupancyFlow.flow_eq {P : S → A → S → ℝ} {γ : ℝ} {w : S → ℝ} {μ : S × A → ℝ}
    (hμ : IsMdpCostOccupancyFlow P γ w μ) (s : S) :
    (∑ a, μ (s, a)) - γ * ∑ s', ∑ a, μ (s', a) * P s' a s = w s :=
  hμ.2 s

/-- Total mass identity $(1 - \gamma) \sum_{s, a} \mu(s, a) = \sum_s w(s)$ for an MDP cost
occupancy flow. -/
theorem IsMdpCostOccupancyFlow.one_sub_mul_sum_eq {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {γ : ℝ} {w : S → ℝ} {μ : S × A → ℝ}
    (hμ : IsMdpCostOccupancyFlow P γ w μ) :
    (1 - γ) * ∑ s, ∑ a, μ (s, a) = ∑ s, w s := by
  have hsum : ∑ s, ((∑ a, μ (s, a)) - γ * ∑ s', ∑ a, μ (s', a) * P s' a s) = ∑ s, w s :=
    Finset.sum_congr rfl fun s _ ↦ hμ.flow_eq s
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  have htrans : ∑ s, ∑ s', ∑ a, μ (s', a) * P s' a s = ∑ s', ∑ a, μ (s', a) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hP.sum_eq_one s', mul_one]
  rw [htrans] at hsum
  linarith

/-- Total occupancy mass formula $\sum_{s, a} \mu(s, a) = \bigl(\sum_s w(s)\bigr) / (1 - \gamma)$
when $\gamma \ne 1$. -/
theorem IsMdpCostOccupancyFlow.sum_eq_div_one_sub {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {γ : ℝ} (hγ : γ ≠ 1) {w : S → ℝ} {μ : S × A → ℝ}
    (hμ : IsMdpCostOccupancyFlow P γ w μ) :
    ∑ s, ∑ a, μ (s, a) = (∑ s, w s) / (1 - γ) :=
  eq_div_of_mul_eq (sub_ne_zero.mpr hγ.symm) ((mul_comm _ _).trans (hμ.one_sub_mul_sum_eq hP))

/-- Coordinatewise upper bound $\mu(s, a) \le \bigl(\sum_{s'} w(s')\bigr) / (1 - \gamma)$ when
$\gamma < 1$. -/
theorem IsMdpCostOccupancyFlow.le_div_one_sub {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {γ : ℝ} (hγ₁ : γ < 1) {w : S → ℝ} {μ : S × A → ℝ} (hμ : IsMdpCostOccupancyFlow P γ w μ)
    (s : S) (a : A) :
    μ (s, a) ≤ (∑ s', w s') / (1 - γ) := by
  classical
  have hle_a : μ (s, a) ≤ ∑ a', μ (s, a') :=
    Finset.single_le_sum (fun a' _ ↦ hμ.nonneg s a') (Finset.mem_univ a)
  have hle_s : ∑ a', μ (s, a') ≤ ∑ s', ∑ a', μ (s', a') :=
    Finset.single_le_sum (fun s' _ ↦ Finset.sum_nonneg fun a' _ ↦ hμ.nonneg s' a')
      (Finset.mem_univ s)
  exact (hle_a.trans hle_s).trans_eq (hμ.sum_eq_div_one_sub hP hγ₁.ne)

/-- Nonnegative scalar homogeneity of `IsMdpCostOccupancyFlow`. -/
lemma IsMdpCostOccupancyFlow.smul {P : S → A → S → ℝ} {γ : ℝ} {w : S → ℝ} {μ : S × A → ℝ}
    (hμ : IsMdpCostOccupancyFlow P γ w μ) {t : ℝ} (ht : 0 ≤ t) :
    IsMdpCostOccupancyFlow P γ (t • w) (t • μ) := by
  refine ⟨fun s a ↦ mul_nonneg ht (hμ.nonneg s a), fun s ↦ ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  calc
    t * ∑ a, μ (s, a) - γ * ∑ s', ∑ a, t * μ (s', a) * P s' a s
        = t * ∑ a, μ (s, a) - γ * ∑ s', t * ∑ a, μ (s', a) * P s' a s := by
          congr 2; exact Finset.sum_congr rfl fun s' _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ mul_assoc _ _ _
    _ = t * ((∑ a, μ (s, a)) - γ * ∑ s', ∑ a, μ (s', a) * P s' a s) := by
          rw [← Finset.mul_sum]; ring
    _ = t * w s := by rw [hμ.flow_eq s]

/-- Positive inverse scalar homogeneity of `IsMdpCostOccupancyFlow`. -/
lemma IsMdpCostOccupancyFlow.smul_inv_of_pos {P : S → A → S → ℝ} {γ : ℝ} {w : S → ℝ}
    {μ : S × A → ℝ} (hμ : IsMdpCostOccupancyFlow P γ w μ) {t : ℝ} (ht : 0 < t) :
    IsMdpCostOccupancyFlow P γ (t⁻¹ • w) (t⁻¹ • μ) :=
  hμ.smul (inv_nonneg.mpr ht.le)

/-- Deterministic policy cost occupancy flow
$\mu_d(s, a) = \mathbf{1}_{\{a = d(s)\}} \bigl((I - \gamma (P^{\pi_d})^{\mathsf{T}})^{-1}
*_{\mathrm{v}} w\bigr)(s)$. -/
noncomputable def mdpCostOccupancyFlow [DecidableEq S] (P : S → A → S → ℝ) (γ : ℝ) (w : S → ℝ)
    (d : S → A) (sa : S × A) : ℝ := by
  classical
  exact if sa.2 = d sa.1 then
    ((1 - γ • (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d))ᵀ)⁻¹ *ᵥ w) sa.1
  else 0

/-- Definitional formula for `mdpCostOccupancyFlow P γ w d`. -/
lemma mdpCostOccupancyFlow_def [DecidableEq S] (P : S → A → S → ℝ) (γ : ℝ) (w : S → ℝ)
    (d : S → A) :
    mdpCostOccupancyFlow P γ w d = fun sa ↦ by
      classical
      exact if sa.2 = d sa.1 then
        ((1 - γ • (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d))ᵀ)⁻¹ *ᵥ w) sa.1
      else 0 := rfl

/-- Evaluation of `mdpCostOccupancyFlow` on the policy action `(s, d s)`. -/
@[simp, grind =]
lemma mdpCostOccupancyFlow_apply_self [DecidableEq S] (P : S → A → S → ℝ) (γ : ℝ) (w : S → ℝ)
    (d : S → A) (s : S) :
    mdpCostOccupancyFlow P γ w d (s, d s) =
      ((1 - γ • (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d))ᵀ)⁻¹ *ᵥ w) s := by
  rw [mdpCostOccupancyFlow_def]; classical simp

/-- `mdpCostOccupancyFlow` vanishes off the graph of `d`. -/
lemma mdpCostOccupancyFlow_apply_of_ne [DecidableEq S] (P : S → A → S → ℝ) (γ : ℝ) (w : S → ℝ)
    (d : S → A) {s : S} {a : A} (h : a ≠ d s) :
    mdpCostOccupancyFlow P γ w d (s, a) = 0 := by
  rw [mdpCostOccupancyFlow_def]; classical simp [h]

/-- Entrywise evaluation of `mdpCostOccupancyFlow` under `[DecidableEq A]`. -/
@[simp, grind =]
lemma mdpCostOccupancyFlow_apply [DecidableEq S] [DecidableEq A] (P : S → A → S → ℝ) (γ : ℝ)
    (w : S → ℝ) (d : S → A) (sa : S × A) :
    mdpCostOccupancyFlow P γ w d sa =
      if sa.2 = d sa.1 then
        ((1 - γ • (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d))ᵀ)⁻¹ *ᵥ w) sa.1
      else 0 := by
  by_cases h : sa.2 = d sa.1
  · simp only [h, ↓reduceIte]
    have hself := mdpCostOccupancyFlow_apply_self P γ w d sa.1
    rwa [← h] at hself
  · simp only [h, ↓reduceIte]
    exact mdpCostOccupancyFlow_apply_of_ne P γ w d h

/-- Nonnegativity of `mdpCostOccupancyFlow` for $w \ge 0$ and $0 \le \gamma < 1$. -/
theorem mdpCostOccupancyFlow_nonneg [DecidableEq S] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {w : S → ℝ}
    (hw : ∀ s, 0 ≤ w s) (d : S → A) (sa : S × A) :
    0 ≤ mdpCostOccupancyFlow P γ w d sa := by
  classical
  rw [mdpCostOccupancyFlow_apply]
  split_ifs
  · have hM :
        IsStochasticMatrix (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)) :=
      isStochasticMatrix_mdpPolicyTransitionMatrix hP
        (isStochasticMatrix_deterministicPolicyMatrix d)
    exact Finset.sum_nonneg fun s' _ ↦
      mul_nonneg (inv_one_sub_smul_transpose_nonneg hM hγ₀ hγ₁ sa.1 s') (hw s')
  · exact le_rfl

/-- For nonnegative $w \ge 0$ and $0 \le \gamma < 1$, `mdpCostOccupancyFlow P γ w d` is a feasible
cost occupancy flow. -/
theorem isMdpCostOccupancyFlow_mdpCostOccupancyFlow [DecidableEq S] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {w : S → ℝ}
    (hw : ∀ s, 0 ≤ w s) (d : S → A) :
    IsMdpCostOccupancyFlow P γ w (mdpCostOccupancyFlow P γ w d) := by
  classical
  set M := mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)
  set ρ := (1 - γ • Mᵀ)⁻¹ *ᵥ w
  have hM : IsStochasticMatrix M :=
    isStochasticMatrix_mdpPolicyTransitionMatrix hP (isStochasticMatrix_deterministicPolicyMatrix d)
  have hdet : IsUnit (1 - γ • Mᵀ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_smul_transpose hM hγ₀ hγ₁)
  have hflow : (1 - γ • Mᵀ) *ᵥ ρ = w := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  refine ⟨fun s a ↦ mdpCostOccupancyFlow_nonneg hP hγ₀ hγ₁ hw d (s, a), fun s ↦ ?_⟩
  have hsum_a : ∀ u : S, ∑ a, mdpCostOccupancyFlow P γ w d (u, a) = ρ u := fun u ↦ by
    rw [Finset.sum_eq_single (d u) (fun a _ ha ↦ mdpCostOccupancyFlow_apply_of_ne P γ w d ha)
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    exact mdpCostOccupancyFlow_apply_self P γ w d u
  have hsum_sa : ∀ s' : S, ∑ a, mdpCostOccupancyFlow P γ w d (s', a) * P s' a s =
      Mᵀ s s' * ρ s' := fun s' ↦ by
    rw [Finset.sum_eq_single (d s')
      (fun a _ ha ↦ by rw [mdpCostOccupancyFlow_apply_of_ne P γ w d ha, zero_mul])
      (fun h ↦ absurd (Finset.mem_univ _) h),
      mdpCostOccupancyFlow_apply_self]
    rw [Matrix.transpose_apply, ← mdpPolicyTransitionMatrix_deterministicPolicyMatrix P d s' s]
    exact mul_comm _ _
  have hs := congr_fun hflow s
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul] at hs
  simp_rw [hsum_a s, hsum_sa]
  simpa only [Matrix.mulVec, dotProduct] using hs

/-- Dual objective identity:
$\sum_{s, a} \mu_d(s, a)\,c(s, a) = \sum_s w(s)\,V^{\pi_d}(s)$. -/
theorem sum_mdpCostOccupancyFlow_mul_cost [DecidableEq S] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (c : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (w : S → ℝ) (d : S → A) :
    ∑ s, ∑ a, mdpCostOccupancyFlow P γ w d (s, a) * c s a =
      ∑ s, w s * mdpPolicyValue P c γ (deterministicPolicyMatrix d) s := by
  classical
  set M := mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)
  have hM : IsStochasticMatrix M :=
    isStochasticMatrix_mdpPolicyTransitionMatrix hP (isStochasticMatrix_deterministicPolicyMatrix d)
  have hlhs : ∑ s, ∑ a, mdpCostOccupancyFlow P γ w d (s, a) * c s a =
      ((1 - γ • Mᵀ)⁻¹ *ᵥ w) ⬝ᵥ (fun s ↦ c s (d s)) := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_eq_single (d s)
      (fun a _ ha ↦ by rw [mdpCostOccupancyFlow_apply_of_ne P γ w d ha, zero_mul])
      (fun h ↦ absurd (Finset.mem_univ _) h),
      mdpCostOccupancyFlow_apply_self]
  have hT : (1 - γ • Mᵀ)⁻¹ = (1 - γ • M)⁻¹ᵀ := by
    rw [inv_one_sub_smul_transpose_eq hM hγ₀ hγ₁,
      inv_one_sub_smul_eq_neumannSeriesMatrix hM hγ₀ hγ₁]
  rw [hlhs, hT, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec,
    ← mdpPolicyValue_deterministic_eq_inv_mulVec hP c hγ₀ hγ₁ d]
  rfl

end OccupancyFlow

section Duality

variable {S A : Type*} [Fintype S] [Fintype A]

private lemma sum_cost_flow_gap_eq (P : S → A → S → ℝ) (c : S → A → ℝ) (γ : ℝ)
    (w : S → ℝ) (v : S → ℝ) (μ : S × A → ℝ) (hμ : IsMdpCostOccupancyFlow P γ w μ) :
    ∑ s, ∑ a, μ (s, a) * (c s a + γ * ∑ s', P s a s' * v s' - v s) =
      (∑ s, ∑ a, μ (s, a) * c s a) - ∑ s, w s * v s := by
  have hinner : ∑ s, ∑ a, μ (s, a) * (v s - γ * ∑ s', P s a s' * v s') = ∑ s, w s * v s := by
    have hsplit : ∀ s a, μ (s, a) * (v s - γ * ∑ s', P s a s' * v s') =
        μ (s, a) * v s - ∑ s', γ * (μ (s, a) * P s a s') * v s' := fun s a ↦ by
      rw [mul_sub, ← mul_assoc, Finset.mul_sum]
      exact congr_arg _ (Finset.sum_congr rfl fun _ _ ↦ by ring)
    simp_rw [hsplit, Finset.sum_sub_distrib]
    have h1 : ∑ s, ∑ a, μ (s, a) * v s = ∑ s', (∑ a, μ (s', a)) * v s' :=
      Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
    have h2 : ∑ s, ∑ a, ∑ s', γ * (μ (s, a) * P s a s') * v s' =
        ∑ s', (γ * ∑ s, ∑ a, μ (s, a) * P s a s') * v s' := by
      rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun s' _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [h1, h2, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s' _ ↦ by rw [← sub_mul, hμ.flow_eq s']
  calc
    ∑ s, ∑ a, μ (s, a) * (c s a + γ * ∑ s', P s a s' * v s' - v s)
        = ∑ s, ∑ a, (μ (s, a) * c s a - μ (s, a) * (v s - γ * ∑ s', P s a s' * v s')) :=
          Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
    _ = (∑ s, ∑ a, μ (s, a) * c s a) -
          ∑ s, ∑ a, μ (s, a) * (v s - γ * ∑ s', P s a s' * v s') := by
          simp_rw [Finset.sum_sub_distrib]
    _ = (∑ s, ∑ a, μ (s, a) * c s a) - ∑ s, w s * v s := by rw [hinner]

/-- Weak linear-programming duality: if $v$ is Bellman subharmonic and $\mu$ is a cost occupancy
flow for $w$, then $\sum_s w(s)\,v(s) \le \sum_{s, a} \mu(s, a)\,c(s, a)$. -/
theorem mdp_cost_weak_duality {P : S → A → S → ℝ} {c : S → A → ℝ} {γ : ℝ} {w : S → ℝ}
    {v : S → ℝ} {μ : S × A → ℝ} (hv : IsMdpSubharmonic P c γ v)
    (hμ : IsMdpCostOccupancyFlow P γ w μ) :
    ∑ s, w s * v s ≤ ∑ s, ∑ a, μ (s, a) * c s a := by
  have hgap : 0 ≤ ∑ s, ∑ a, μ (s, a) * (c s a + γ * ∑ s', P s a s' * v s' - v s) :=
    Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun a _ ↦
      mul_nonneg (hμ.nonneg s a) (sub_nonneg.mpr (hv s a))
  rw [sum_cost_flow_gap_eq P c γ w v μ hμ] at hgap
  linarith

/-- Complementary slackness characterization: for feasible primal $v$ (`IsMdpSubharmonic`) and
dual $\mu$ (`IsMdpCostOccupancyFlow`), strong equality holds iff the Bellman inequality at $(s, a)$
is binding whenever $\mu(s, a) > 0$. -/
theorem mdp_cost_complementary_slackness_iff {P : S → A → S → ℝ} {c : S → A → ℝ} {γ : ℝ}
    {w : S → ℝ} {v : S → ℝ} {μ : S × A → ℝ} (hv : IsMdpSubharmonic P c γ v)
    (hμ : IsMdpCostOccupancyFlow P γ w μ) :
    ∑ s, w s * v s = ∑ s, ∑ a, μ (s, a) * c s a ↔
      ∀ s a, 0 < μ (s, a) → v s = c s a + γ * ∑ s', P s a s' * v s' := by
  have hnn : ∀ s ∈ (Finset.univ : Finset S), ∀ a ∈ (Finset.univ : Finset A),
      0 ≤ μ (s, a) * (c s a + γ * ∑ s', P s a s' * v s' - v s) :=
    fun s _ a _ ↦ mul_nonneg (hμ.nonneg s a) (sub_nonneg.mpr (hv s a))
  have hgap_eq :
      (∑ s, w s * v s = ∑ s, ∑ a, μ (s, a) * c s a) ↔
        ∑ s, ∑ a, μ (s, a) * (c s a + γ * ∑ s', P s a s' * v s' - v s) = 0 := by
    rw [sum_cost_flow_gap_eq P c γ w v μ hμ, sub_eq_zero, eq_comm]
  rw [hgap_eq, Finset.sum_eq_zero_iff_of_nonneg fun s hs ↦ Finset.sum_nonneg (hnn s hs)]
  constructor
  · intro h s a hpos
    have hs := (Finset.sum_eq_zero_iff_of_nonneg (hnn s (Finset.mem_univ s))).mp
      (h s (Finset.mem_univ s)) a (Finset.mem_univ a)
    have hdiff0 := (mul_eq_zero.mp hs).resolve_left hpos.ne'
    linarith
  · intro h s _
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rcases (hμ.nonneg s a).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul]
    · rw [h s a hpos, sub_self, mul_zero]

/-- Dual linear-programming attainment: for $w \ge 0$, the minimum of
$\sum_{s, a} \mu(s, a)\,c(s, a)$ over cost occupancy flows equals $\sum_s w(s)\,V^*(s)$. -/
theorem isLeast_mdpCostOccupancyFlow_obj [Nonempty A] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (c : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) :
    IsLeast
      ((fun μ : S × A → ℝ ↦ ∑ s, ∑ a, μ (s, a) * c s a) '' {μ | IsMdpCostOccupancyFlow P γ w μ})
      (∑ s, w s * mdpOptimalValue P c γ s) := by
  classical
  let dStar := mdpGreedyRule P c γ
  refine ⟨⟨mdpCostOccupancyFlow P γ w dStar,
    isMdpCostOccupancyFlow_mdpCostOccupancyFlow hP hγ₀ hγ₁ hw dStar, ?_⟩, ?_⟩
  · dsimp only
    rw [sum_mdpCostOccupancyFlow_mul_cost hP c hγ₀ hγ₁ w dStar,
      mdpPolicyValue_mdpGreedyRule hP c hγ₀ hγ₁]
  · rintro _ ⟨μ, hμ, rfl⟩
    exact mdp_cost_weak_duality (isMdpSubharmonic_mdpOptimalValue hP c hγ₀ hγ₁) hμ

/-- Strong cost-minimization Bellman LP duality: for $w \ge 0$, both the primal maximum over
Bellman subharmonic vectors and the dual minimum over cost occupancy flows are attained and equal
to $\sum_s w(s)\,V^*(s)$. -/
theorem mdp_cost_strong_lp_duality [Nonempty A] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (c : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) :
    IsGreatest ((fun v : S → ℝ ↦ ∑ s, w s * v s) '' {v | IsMdpSubharmonic P c γ v})
        (∑ s, w s * mdpOptimalValue P c γ s) ∧
      IsLeast
        ((fun μ : S × A → ℝ ↦ ∑ s, ∑ a, μ (s, a) * c s a) ''
          {μ | IsMdpCostOccupancyFlow P γ w μ})
        (∑ s, w s * mdpOptimalValue P c γ s) :=
  ⟨isGreatest_mdpSubharmonic_obj hP c hγ₀ hγ₁ hw,
    isLeast_mdpCostOccupancyFlow_obj hP c hγ₀ hγ₁ hw⟩

end Duality

end CostLinearProgramming

/-! ### 4. Parametric Concavity and Finite-Affine Piecewise-Linearity -/

section ParametricConcavity

section GeneralConcavity

variable {S A E : Type*} [Fintype S] [Fintype A] [AddCommMonoid E] [SMul ℝ E]

/-- Parametric concavity of stationary policy values: if $x \mapsto c(x, s, a)$ is concave on a
convex set $C$ for every $(s, a)$, then $x \mapsto V^\pi(c(x))(s)$ is concave on $C$. -/
theorem concaveOn_mdpPolicyValue {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (c : E → S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π : Matrix S A ℝ}
    (hπ : IsStochasticMatrix π) {C : Set E} (hC : Convex ℝ C)
    (hc : ∀ s a, ConcaveOn ℝ C (fun x ↦ c x s a)) (s : S) :
    ConcaveOn ℝ C (fun x ↦ mdpPolicyValue P (c x) γ π s) := by
  refine ⟨hC, fun x hx y hy a b ha hb hab ↦ ?_⟩
  let step : (S → ℝ) → (S → ℝ) := fun v ↦ mdpPolicyTransitionMatrix P π *ᵥ v
  have hM : IsStochasticMatrix (mdpPolicyTransitionMatrix P π) :=
    isStochasticMatrix_mdpPolicyTransitionMatrix hP hπ
  have hcost : ∀ u, a * mdpPolicyCost (c x) π u + b * mdpPolicyCost (c y) π u ≤
      mdpPolicyCost (c (a • x + b • y)) π u := fun u ↦ by
    simp only [mdpPolicyCost_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a' _ ↦ ?_
    have hconc := (hc u a').2 hx hy ha hb hab
    simp only [smul_eq_mul] at hconc
    calc
      a * (c x u a' * π u a') + b * (c y u a' * π u a')
          = (a * c x u a' + b * c y u a') * π u a' := by ring
      _ ≤ c (a • x + b • y) u a' * π u a' := mul_le_mul_of_nonneg_right hconc (hπ.nonneg u a')
  have hstep_comb : ∀ t : ℕ, ∀ u,
      a * (step^[t] (mdpPolicyCost (c x) π)) u + b * (step^[t] (mdpPolicyCost (c y) π)) u ≤
        (step^[t] (mdpPolicyCost (c (a • x + b • y)) π)) u := fun t ↦ by
    induction t with
    | zero => exact hcost
    | succ t ih =>
      intro u
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply']
      simp only [step, Matrix.mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun s' _ ↦ ?_
      calc
        a * (mdpPolicyTransitionMatrix P π u s' * (step^[t] (mdpPolicyCost (c x) π)) s') +
            b * (mdpPolicyTransitionMatrix P π u s' * (step^[t] (mdpPolicyCost (c y) π)) s')
            = mdpPolicyTransitionMatrix P π u s' *
                (a * (step^[t] (mdpPolicyCost (c x) π)) s' +
                  b * (step^[t] (mdpPolicyCost (c y) π)) s') := by ring
        _ ≤ mdpPolicyTransitionMatrix P π u s' *
              (step^[t] (mdpPolicyCost (c (a • x + b • y)) π)) s' :=
            mul_le_mul_of_nonneg_left (ih s') (hM.nonneg u s')
  have hsum_x := summable_mdpPolicyValue hP (c x) hγ₀ hγ₁ hπ s
  have hsum_y := summable_mdpPolicyValue hP (c y) hγ₀ hγ₁ hπ s
  have hsum_z := summable_mdpPolicyValue hP (c (a • x + b • y)) hγ₀ hγ₁ hπ s
  simp only [smul_eq_mul, mdpPolicyValue_apply]
  rw [← tsum_mul_left, ← tsum_mul_left, ← (hsum_x.mul_left a).tsum_add (hsum_y.mul_left b)]
  refine Summable.tsum_le_tsum (fun t ↦ ?_)
    ((hsum_x.mul_left a).add (hsum_y.mul_left b)) hsum_z
  calc
    a * (γ ^ t * (step^[t] (mdpPolicyCost (c x) π)) s) +
        b * (γ ^ t * (step^[t] (mdpPolicyCost (c y) π)) s)
        = γ ^ t * (a * (step^[t] (mdpPolicyCost (c x) π)) s +
            b * (step^[t] (mdpPolicyCost (c y) π)) s) := by ring
    _ ≤ γ ^ t * (step^[t] (mdpPolicyCost (c (a • x + b • y)) π)) s :=
        mul_le_mul_of_nonneg_left (hstep_comb t s) (pow_nonneg hγ₀ t)

/-- Parametric concavity of the optimal state-value function: if $x \mapsto c(x, s, a)$ is concave
on a convex set $C$ for every $(s, a)$, then $x \mapsto V^*(c(x))(s)$ is concave on $C$. -/
theorem concaveOn_mdpOptimalValue [Nonempty A] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (c : E → S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {C : Set E} (hC : Convex ℝ C) (hc : ∀ s a, ConcaveOn ℝ C (fun x ↦ c x s a)) (s : S) :
    ConcaveOn ℝ C (fun x ↦ mdpOptimalValue P (c x) γ s) := by
  refine ⟨hC, fun x hx y hy a b ha hb hab ↦ ?_⟩
  let d := mdpGreedyRule P (c (a • x + b • y)) γ
  have hπ : IsStochasticMatrix (deterministicPolicyMatrix d) :=
    isStochasticMatrix_deterministicPolicyMatrix d
  have hconc := (concaveOn_mdpPolicyValue hP c hγ₀ hγ₁ hπ hC hc s).2 hx hy ha hb hab
  simp only [smul_eq_mul] at hconc ⊢
  calc
    a * mdpOptimalValue P (c x) γ s + b * mdpOptimalValue P (c y) γ s
        ≤ a * mdpPolicyValue P (c x) γ (deterministicPolicyMatrix d) s +
            b * mdpPolicyValue P (c y) γ (deterministicPolicyMatrix d) s :=
          add_le_add
            (mul_le_mul_of_nonneg_left
              (mdpOptimalValue_le_mdpPolicyValue_deterministic hP (c x) hγ₀ hγ₁ d s) ha)
            (mul_le_mul_of_nonneg_left
              (mdpOptimalValue_le_mdpPolicyValue_deterministic hP (c y) hγ₀ hγ₁ d s) hb)
    _ ≤ mdpPolicyValue P (c (a • x + b • y)) γ (deterministicPolicyMatrix d) s := hconc
    _ = mdpOptimalValue P (c (a • x + b • y)) γ s := by
        rw [mdpPolicyValue_mdpGreedyRule hP (c (a • x + b • y)) hγ₀ hγ₁]

/-- Parametric concavity of nonnegative-weight sums $\sum_s \alpha(s)\,V^*(c(x))(s)$. -/
theorem concaveOn_sum_mdpOptimalValue [Nonempty A] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (c : E → S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {C : Set E} (hC : Convex ℝ C) (hc : ∀ s a, ConcaveOn ℝ C (fun x ↦ c x s a))
    {α : S → ℝ} (hα : ∀ s, 0 ≤ α s) :
    ConcaveOn ℝ C (fun x ↦ ∑ s, α s * mdpOptimalValue P (c x) γ s) := by
  refine ⟨hC, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  have hconc := (concaveOn_mdpOptimalValue hP c hγ₀ hγ₁ hC hc s).2 hx hy ha hb hab
  simp only [smul_eq_mul] at hconc
  calc
    a * (α s * mdpOptimalValue P (c x) γ s) + b * (α s * mdpOptimalValue P (c y) γ s)
        = α s * (a * mdpOptimalValue P (c x) γ s + b * mdpOptimalValue P (c y) γ s) := by ring
    _ ≤ α s * mdpOptimalValue P (c (a • x + b • y)) γ s :=
        mul_le_mul_of_nonneg_left hconc (hα s)

end GeneralConcavity

section AffineCosts

variable {S A E : Type*} [Fintype S] [Fintype A] [AddCommGroup E] [Module ℝ E]

/-- Affine-map representation of deterministic policy value
$x \mapsto V^{\pi_d}(c_{\mathrm{aff}}(x))(s)$ as $(I - \gamma P^{\pi_d})^{-1}$ acting on
$s' \mapsto c_{\mathrm{aff}}(s', d(s'))$. -/
noncomputable def mdpPolicyValueAffineMap [DecidableEq S] (P : S → A → S → ℝ)
    (cAff : S → A → (E →ᵃ[ℝ] ℝ)) (γ : ℝ) (d : S → A) (s : S) : E →ᵃ[ℝ] ℝ :=
  ∑ s' : S, (1 - γ • mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d))⁻¹ s s' •
    cAff s' (d s')

/-- Definitional formula for `mdpPolicyValueAffineMap P cAff γ d s`. -/
lemma mdpPolicyValueAffineMap_def [DecidableEq S] (P : S → A → S → ℝ)
    (cAff : S → A → (E →ᵃ[ℝ] ℝ)) (γ : ℝ) (d : S → A) (s : S) :
    mdpPolicyValueAffineMap P cAff γ d s =
      ∑ s' : S, (1 - γ • mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d))⁻¹ s s' •
        cAff s' (d s') := rfl

private lemma affineMap_sum_apply {ι : Type*} (t : Finset ι) (f : ι → E →ᵃ[ℝ] ℝ) (x : E) :
    (∑ i ∈ t, f i) x = ∑ i ∈ t, f i x := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi, ih]

/-- For an MDP kernel $P$ and $0 \le \gamma < 1$, evaluating `mdpPolicyValueAffineMap P cAff γ d s`
at $x \in E$ equals `mdpPolicyValue P (fun s' a ↦ cAff s' a x) γ (deterministicPolicyMatrix d) s`.
-/
theorem mdpPolicyValueAffineMap_apply [DecidableEq S] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (cAff : S → A → (E →ᵃ[ℝ] ℝ)) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (d : S → A) (s : S) (x : E) :
    mdpPolicyValueAffineMap P cAff γ d s x =
      mdpPolicyValue P (fun s' a ↦ cAff s' a x) γ (deterministicPolicyMatrix d) s := by
  rw [mdpPolicyValueAffineMap_def, affineMap_sum_apply]
  rw [congr_fun (mdpPolicyValue_deterministic_eq_inv_mulVec hP (fun s' a ↦ cAff s' a x) hγ₀ hγ₁ d)
    s]
  simp only [Matrix.mulVec, dotProduct, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]

/-- Finite-affine piecewise-linear representation
$V^*(c_{\mathrm{aff}}(x))(s) = \min_{d : S \to A} L_{d, s}(x)$ where each $L_{d, s}$ is an affine
map on $E$. -/
theorem mdpOptimalValue_eq_inf'_affineMap [DecidableEq S] [Nonempty A] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (cAff : S → A → (E →ᵃ[ℝ] ℝ)) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (s : S) (x : E) :
    mdpOptimalValue P (fun s' a ↦ cAff s' a x) γ s =
      Finset.univ.inf' Finset.univ_nonempty
        (fun d : S → A ↦ mdpPolicyValueAffineMap P cAff γ d s x) := by
  rw [mdpOptimalValue_eq_inf'_deterministic hP _ hγ₀ hγ₁ s]
  congr 1
  ext d
  exact (mdpPolicyValueAffineMap_apply hP cAff hγ₀ hγ₁ d s x).symm

/-- Finite-affine piecewise-linear representation for nonnegative state weights $\alpha \ge 0$:
$\sum_s \alpha(s)\,V^*(c_{\mathrm{aff}}(x))(s) = \min_{d : S \to A} \bigl(\sum_s \alpha(s)
L_{d, s}\bigr)(x)$. -/
theorem sum_mdpOptimalValue_eq_inf'_affineMap [DecidableEq S] [Nonempty A] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (cAff : S → A → (E →ᵃ[ℝ] ℝ)) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) {α : S → ℝ} (hα : ∀ s, 0 ≤ α s) (x : E) :
    ∑ s, α s * mdpOptimalValue P (fun s' a ↦ cAff s' a x) γ s =
      Finset.univ.inf' Finset.univ_nonempty
        (fun d : S → A ↦ (∑ s, α s • mdpPolicyValueAffineMap P cAff γ d s) x) := by
  rw [sum_nonneg_mul_mdpOptimalValue_eq_inf' hP _ hγ₀ hγ₁ hα]
  congr 1
  ext d
  rw [affineMap_sum_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    mdpPolicyValueAffineMap_apply hP cAff hγ₀ hγ₁ d s x]

/-- Continuity of $x \mapsto V^*(c_{\mathrm{aff}}(x))(s)$ whenever every affine cost map
$c_{\mathrm{aff}}(s', a)$ is continuous. -/
theorem continuous_mdpOptimalValue_of_affine [TopologicalSpace E] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) (cAff : S → A → (E →ᵃ[ℝ] ℝ))
    (hc : ∀ s a, Continuous (cAff s a)) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) :
    Continuous (fun x ↦ mdpOptimalValue P (fun s' a ↦ cAff s' a x) γ s) := by
  classical
  have hfun : (fun x ↦ mdpOptimalValue P (fun s' a ↦ cAff s' a x) γ s) =
      fun x ↦ Finset.univ.inf' Finset.univ_nonempty
        (fun d : S → A ↦ mdpPolicyValueAffineMap P cAff γ d s x) :=
    funext fun x ↦ mdpOptimalValue_eq_inf'_affineMap hP cAff hγ₀ hγ₁ s x
  rw [hfun]
  refine Continuous.finset_inf'_apply Finset.univ_nonempty fun d _ ↦ ?_
  have hcont : Continuous (fun x ↦ ∑ s',
      (1 - γ • mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d))⁻¹ s s' *
        cAff s' (d s') x) :=
    continuous_finsetSum Finset.univ fun s' _ ↦ continuous_const.mul (hc s' (d s'))
  refine hcont.congr fun x ↦ ?_
  rw [mdpPolicyValueAffineMap_def, affineMap_sum_apply]
  exact Finset.sum_congr rfl fun s' _ ↦ by
    simp [smul_eq_mul]

/-- Continuity of $x \mapsto \sum_s \alpha(s)\,V^*(c_{\mathrm{aff}}(x))(s)$ whenever every
affine cost map $c_{\mathrm{aff}}(s', a)$ is continuous. -/
theorem continuous_sum_mdpOptimalValue_of_affine [TopologicalSpace E] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) (cAff : S → A → (E →ᵃ[ℝ] ℝ))
    (hc : ∀ s a, Continuous (cAff s a)) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (α : S → ℝ) :
    Continuous (fun x ↦ ∑ s, α s * mdpOptimalValue P (fun s' a ↦ cAff s' a x) γ s) :=
  continuous_finsetSum Finset.univ fun s _ ↦
    continuous_const.mul (continuous_mdpOptimalValue_of_affine hP cAff hc hγ₀ hγ₁ s)

end AffineCosts

end ParametricConcavity

/-! ### 5. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private def boolTargetKernel : Bool → Bool → Bool → ℝ :=
  fun _ a s' ↦ if s' = a then 1 else 0

private lemma isMDPTransitionKernel_boolTargetKernel :
    IsMDPTransitionKernel boolTargetKernel := by
  rw [isMDPTransitionKernel_iff]
  intro a
  refine ⟨fun s s' ↦ by dsimp [boolTargetKernel]; split_ifs <;> norm_num,
    fun s ↦ by cases a <;> cases s <;> norm_num [boolTargetKernel, Fintype.sum_bool]⟩

/-- Positive witness for `IsMdpSubharmonic` on `Bool` with nonzero value vector `v ≠ 0`. -/
theorem exists_nontrivial_isMdpSubharmonic_bool :
    ∃ (P : Bool → Bool → Bool → ℝ) (c : Bool → Bool → ℝ) (v : Bool → ℝ),
      IsMDPTransitionKernel P ∧ v ≠ 0 ∧ IsMdpSubharmonic P c (1 / 2) v := by
  refine ⟨boolTargetKernel, fun _ a ↦ if a then 2 else 1, fun _ ↦ 2,
    isMDPTransitionKernel_boolTargetKernel, fun h ↦ by simpa using congr_fun h false, ?_⟩
  rw [isMdpSubharmonic_iff]
  intro s a
  cases s <;> cases a <;> norm_num [boolTargetKernel, Fintype.sum_bool]

/-- Negative witness for `IsMdpSubharmonic` on `Bool`. -/
theorem exists_not_isMdpSubharmonic_bool :
    ∃ (P : Bool → Bool → Bool → ℝ) (c : Bool → Bool → ℝ) (v : Bool → ℝ),
      IsMDPTransitionKernel P ∧ ¬ IsMdpSubharmonic P c (1 / 2) v := by
  refine ⟨boolTargetKernel, fun _ a ↦ if a then 2 else 1, fun _ ↦ 3,
    isMDPTransitionKernel_boolTargetKernel, ?_⟩
  rw [isMdpSubharmonic_iff]
  push Not
  exact ⟨false, false, by norm_num [boolTargetKernel, Fintype.sum_bool]⟩

/-- Positive witness for `IsMdpCostOccupancyFlow` on `Bool` with nonzero weight `w` and nonzero
flow `μ`. -/
theorem exists_nontrivial_isMdpCostOccupancyFlow_bool :
    ∃ (P : Bool → Bool → Bool → ℝ) (w : Bool → ℝ) (μ : Bool × Bool → ℝ),
      IsMDPTransitionKernel P ∧ w ≠ 0 ∧ μ ≠ 0 ∧ IsMdpCostOccupancyFlow P (1 / 2) w μ := by
  refine ⟨boolTargetKernel, fun _ ↦ 1 / 2, fun _ ↦ 1 / 2,
    isMDPTransitionKernel_boolTargetKernel, fun h ↦ by simpa using congr_fun h false,
    fun h ↦ by simpa using congr_fun h (false, false), ?_⟩
  rw [isMdpCostOccupancyFlow_iff]
  refine ⟨fun _ _ ↦ by norm_num, fun s ↦ ?_⟩
  cases s <;> norm_num [boolTargetKernel, Fintype.sum_bool]

/-- Negative witness for `IsMdpCostOccupancyFlow` on `Bool`. -/
theorem exists_not_isMdpCostOccupancyFlow_bool :
    ∃ (P : Bool → Bool → Bool → ℝ) (w : Bool → ℝ) (μ : Bool × Bool → ℝ),
      IsMDPTransitionKernel P ∧ ¬ IsMdpCostOccupancyFlow P (1 / 2) w μ := by
  refine ⟨boolTargetKernel, fun _ ↦ 1 / 2, 0, isMDPTransitionKernel_boolTargetKernel, ?_⟩
  rw [isMdpCostOccupancyFlow_iff]
  push Not
  exact fun _ ↦ ⟨false, by norm_num⟩

/-- Sharpness witness showing that strict positivity $w > 0$ is essential for primal uniqueness:
when $w(\mathrm{true}) = 0$, a Bellman subharmonic vector $v \ne V^*$ can achieve the exact
weighted optimum $\sum_s w(s)\,v(s) = \sum_s w(s)\,V^*(s)$. -/
theorem exists_isMdpSubharmonic_eq_sum_ne_mdpOptimalValue_of_zero_weight :
    ∃ (P : Bool → Bool → Bool → ℝ) (c : Bool → Bool → ℝ) (w v : Bool → ℝ),
      IsMDPTransitionKernel P ∧ (∀ s, 0 ≤ w s) ∧ IsMdpSubharmonic P c (1 / 2) v ∧
        ∑ s, w s * v s = ∑ s, w s * mdpOptimalValue P c (1 / 2) s ∧
        v ≠ mdpOptimalValue P c (1 / 2) := by
  let P : Bool → Bool → Bool → ℝ := fun s _ s' ↦ if s' = s then 1 else 0
  let c : Bool → Bool → ℝ := fun _ _ ↦ 0
  let w : Bool → ℝ := fun s ↦ if s then 0 else 1
  let v : Bool → ℝ := fun s ↦ if s then -1 else 0
  have hP : IsMDPTransitionKernel P := by
    rw [isMDPTransitionKernel_iff]
    intro a
    exact ⟨fun s s' ↦ by dsimp [P]; split_ifs <;> norm_num,
      fun s ↦ by cases s <;> norm_num [P, Fintype.sum_bool]⟩
  have hopt : mdpOptimalValue P c (1 / 2) = 0 := by
    refine (eq_mdpOptimalValue_of_fixedPt hP c (by norm_num) (by norm_num) ?_).symm
    ext s
    cases s <;> norm_num [mdpBellmanValueOp_apply, P, c, Fintype.sum_bool]
  refine ⟨P, c, w, v, hP, fun s ↦ by cases s <;> norm_num [w], ?_, ?_, ?_⟩
  · rw [isMdpSubharmonic_iff]
    intro s a
    cases s <;> norm_num [P, c, v, Fintype.sum_bool]
  · rw [hopt]
    simp [w, v]
  · intro h
    have hval := congr_fun h true
    rw [hopt] at hval
    simp [v] at hval

/-- Parametric `Fin 1 × Fin 2` affine-cost witness: on a single-state two-action MDP with
$c_{\mathrm{aff}}(0, 0)(x) = x$, $c_{\mathrm{aff}}(0, 1)(x) = -x$, and $\gamma = 1 / 2$, the
optimal value equals $V^*(x)(0) = -2 |x|$ and therefore fails convexity on $\mathbb{R}$. -/
theorem not_convexOn_mdpOptimalValue_fin_one_fin_two :
    let P : Fin 1 → Fin 2 → Fin 1 → ℝ := fun _ _ _ ↦ 1
    let cAff : Fin 1 → Fin 2 → (ℝ →ᵃ[ℝ] ℝ) :=
      fun _ a ↦ if a = 0 then AffineMap.id ℝ ℝ else -AffineMap.id ℝ ℝ
    IsMDPTransitionKernel P ∧
      (∀ x : ℝ, mdpOptimalValue P (fun s a ↦ cAff s a x) (1 / 2) 0 = -2 * |x|) ∧
      ¬ ConvexOn ℝ Set.univ (fun x : ℝ ↦ mdpOptimalValue P (fun s a ↦ cAff s a x) (1 / 2) 0) := by
  let P : Fin 1 → Fin 2 → Fin 1 → ℝ := fun _ _ _ ↦ 1
  let cAff : Fin 1 → Fin 2 → (ℝ →ᵃ[ℝ] ℝ) :=
    fun _ a ↦ if a = 0 then AffineMap.id ℝ ℝ else -AffineMap.id ℝ ℝ
  have hP : IsMDPTransitionKernel P := by
    rw [isMDPTransitionKernel_iff]
    intro a
    exact ⟨fun _ _ ↦ zero_le_one, fun _ ↦ by simp [P]⟩
  have hval : ∀ x : ℝ, mdpOptimalValue P (fun s a ↦ cAff s a x) (1 / 2) 0 = -2 * |x| := fun x ↦ by
    have hfp : mdpBellmanValueOp P (fun s a ↦ cAff s a x) (1 / 2) (fun _ ↦ -2 * |x|) =
        fun _ ↦ -2 * |x| := by
      ext s
      fin_cases s
      rw [mdpBellmanValueOp_apply]
      have h0 : Finset.univ.inf' Finset.univ_nonempty
          (fun a : Fin 2 ↦ cAff 0 a x + (1 / 2 : ℝ) * ∑ s', P 0 a s' * (-2 * |x|)) =
          min (x - |x|) (-x - |x|) := by
        refine le_antisymm ?_ ?_
        · refine le_min ?_ ?_
          · exact (Finset.inf'_le _ (Finset.mem_univ (0 : Fin 2))).trans_eq (by
              simp [cAff, P]; ring)
          · exact (Finset.inf'_le _ (Finset.mem_univ (1 : Fin 2))).trans_eq (by
              simp [cAff, P]; ring)
        · refine Finset.le_inf' Finset.univ_nonempty _ fun a _ ↦ ?_
          fin_cases a
          · exact (min_le_left _ _).trans_eq (by simp [cAff, P]; ring)
          · exact (min_le_right _ _).trans_eq (by simp [cAff, P]; ring)
      rw [h0]
      rcases le_total 0 x with hx | hx
      · rw [abs_of_nonneg hx, min_eq_right (by linarith)]; ring
      · rw [abs_of_nonpos hx, min_eq_left (by linarith)]; ring
    exact congr_fun (eq_mdpOptimalValue_of_fixedPt hP _ (by norm_num) (by norm_num) hfp).symm 0
  refine ⟨hP, hval, fun hconv ↦ ?_⟩
  have hineq := hconv.2 (Set.mem_univ (-1 : ℝ)) (Set.mem_univ (1 : ℝ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmid : (1 / 2 : ℝ) • (-1 : ℝ) + (1 / 2 : ℝ) • (1 : ℝ) = 0 := by norm_num
  rw [hmid] at hineq
  simp only [smul_eq_mul] at hineq
  have hneg := hval (-1)
  have hpos := hval 1
  have hzero := hval 0
  dsimp only [P, cAff] at hneg hpos hzero hineq
  rw [hneg, hpos, hzero] at hineq
  norm_num at hineq

/-- Concrete `Bool` uniqueness witness at strictly positive weights $w(s) = 1 > 0$, contrasting
with `exists_isMdpSubharmonic_eq_sum_ne_mdpOptimalValue_of_zero_weight`. -/
theorem exists_isMdpSubharmonic_unique_of_pos_weight_bool :
    ∃ (P : Bool → Bool → Bool → ℝ) (c : Bool → Bool → ℝ) (w : Bool → ℝ),
      IsMDPTransitionKernel P ∧ (∀ s, 0 < w s) ∧
        (∀ v : Bool → ℝ, IsMdpSubharmonic P c (1 / 2) v →
          ∑ s, w s * v s = ∑ s, w s * mdpOptimalValue P c (1 / 2) s →
          v = mdpOptimalValue P c (1 / 2)) := by
  let P : Bool → Bool → Bool → ℝ := fun s _ s' ↦ if s' = s then 1 else 0
  let c : Bool → Bool → ℝ := fun _ _ ↦ 0
  let w : Bool → ℝ := fun _ ↦ 1
  have hP : IsMDPTransitionKernel P := by
    rw [isMDPTransitionKernel_iff]
    intro a
    exact ⟨fun s s' ↦ by dsimp [P]; split_ifs <;> norm_num,
      fun s ↦ by cases s <;> norm_num [P, Fintype.sum_bool]⟩
  exact ⟨P, c, w, hP, fun _ ↦ zero_lt_one, fun v hv hsum ↦
    eq_mdpOptimalValue_of_isMdpSubharmonic_of_sum_pos_eq hP c (by norm_num) (by norm_num)
      (fun _ ↦ zero_lt_one) hv hsum⟩

end Witnesses

end ProbabilityTheory
