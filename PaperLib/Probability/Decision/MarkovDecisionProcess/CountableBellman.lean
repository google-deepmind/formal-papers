module

public import PaperLib.Probability.Decision.MarkovDecisionProcess.Countable
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Bellman Contraction Theory and Optimal Stationary Policies for Countable-State MDPs

Operator-theoretic and Banach fixed-point theory on $\ell^\infty(S)$ for infinite-horizon
discounted Markov decision processes (`CountableMDP S A`): pointwise Bellman evaluation and
optimality operators, uniform bounds, monotonicity, constant-shift equivariance,
$\gamma$-contraction on `lp (fun _ : S ↦ ℝ) ∞`, fixed-point characterization and verification
principles for `valueFn`, existence and uniqueness of `optValueFn` and deterministic stationary
(Puterman 2014, Theorem 6.2.10), geometric value-iteration convergence, canonical embedding
`CountableMDP.ofFinite` of finite-state MDPs, and concrete witnesses on `ℕ`.

## Main declarations

- `ProbabilityTheory.CountableMDP.bellmanActionVal`,
  `ProbabilityTheory.CountableMDP.policyBellmanOp`,
  `ProbabilityTheory.CountableMDP.optBellmanOp`,
  `ProbabilityTheory.CountableMDP.IsGreedyPolicy`: Bellman operators and greedy predicate.
- `ProbabilityTheory.CountableMDP.policyBellmanOpLp`,
  `ProbabilityTheory.CountableMDP.contractingWith_policyBellmanOpLp`,
  `ProbabilityTheory.CountableMDP.optBellmanOpLp`,
  `ProbabilityTheory.CountableMDP.contractingWith_optBellmanOpLp`: $\ell^\infty(S)$ contractions.
- `ProbabilityTheory.CountableMDP.valueFn_memℓp`, `ProbabilityTheory.CountableMDP.valueFnLp`,
  `ProbabilityTheory.CountableMDP.policyBellmanOp_valueFn`,
  `ProbabilityTheory.CountableMDP.valueFn_eq_of_policyBellmanOp_eq`,
  `ProbabilityTheory.CountableMDP.valueFn_le_of_policyBellmanOp_le`,
  `ProbabilityTheory.CountableMDP.le_valueFn_of_le_policyBellmanOp`,
  `ProbabilityTheory.CountableMDP.valueFn_deterministicPolicy_le_of_le_policyBellmanOp`:
  policy fixed-point characterization, verification principles, and Howard improvement.
- `ProbabilityTheory.CountableMDP.bellmanOptValue`, `ProbabilityTheory.CountableMDP.greedySelector`,
  `ProbabilityTheory.CountableMDP.optValueFn_eq_bellmanOptValue`,
  `ProbabilityTheory.CountableMDP.optBellmanOp_optValueFn`,
  `ProbabilityTheory.CountableMDP.optValueFn_unique`,
  `ProbabilityTheory.CountableMDP.optValueFn_le_of_optBellmanOp_le`,
  `ProbabilityTheory.CountableMDP.le_optValueFn_of_le_optBellmanOp`,
  `ProbabilityTheory.CountableMDP.norm_iterate_optBellmanOpLp_sub_optValueFnLp_le`,
  `ProbabilityTheory.CountableMDP.isOptimalPolicy_greedyPolicy`,
  `ProbabilityTheory.CountableMDP.exists_isOptimalPolicy_deterministic`: optimality equation and
  existence of deterministic stationary optimal policies under standard Lean axioms.
- `ProbabilityTheory.CountableMDP.ofFinite`, `ProbabilityTheory.CountableMDP.stateTrans_ofFinite`,
  `ProbabilityTheory.CountableMDP.expectedReward_ofFinite`,
  `ProbabilityTheory.CountableMDP.isAdmissiblePolicy_ofFinite`,
  `ProbabilityTheory.CountableMDP.exists_isOptimalPolicy_nat`,
  `ProbabilityTheory.CountableMDP.exists_isAdmissiblePolicy_not_isOptimalPolicy_nat`: embedding of
  finite-state MDPs and concrete positive/negative witnesses on `ℕ`.

## References

* Tobias Joosten, Karl-Heinz Küfer, *Hidden Symmetries and Model Reduction in Markov Decision
  Processes: Explained and Applied to the Multi-period Newsvendor Problem*, arXiv:2209.10295
  (2022) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter Set
open scoped BigOperators ENNReal NNReal Topology

universe u v
namespace ProbabilityTheory
namespace CountableMDP

section BoundednessHelpers

private lemma memℓp_infty_of_forall_abs_le {S : Type u} {v : S → ℝ} {B : ℝ} (hv : ∀ s, |v s| ≤ B) :
    Memℓp v ∞ :=
  memℓp_infty ⟨B, fun _ ⟨s, hs⟩ ↦ hs ▸ by simpa [Real.norm_eq_abs] using hv s⟩

private lemma memℓp_infty_iff_bddAbove_abs {S : Type u} {v : S → ℝ} :
    Memℓp v ∞ ↔ BddAbove (Set.range fun s ↦ |v s|) := by
  simpa only [Real.norm_eq_abs] using memℓp_infty_iff (f := v)

private lemma memℓp_infty_const {S : Type u} (c : ℝ) : Memℓp (Function.const S c) ∞ :=
  memℓp_infty_of_forall_abs_le (B := |c|) fun _ ↦ le_rfl

private lemma exists_abs_le_of_memℓp {S : Type u} {v : S → ℝ} (hv : Memℓp v ∞) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : S, |v s| ≤ B := by
  let x : lp (fun _ : S ↦ ℝ) ∞ := ⟨v, hv⟩
  refine ⟨‖x‖, norm_nonneg x, fun s ↦ ?_⟩
  simpa [x, Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero x s

end BoundednessHelpers

section BellmanOperators
variable {S : Type u} {A : Type v} (M : CountableMDP S A)

/-- Summability of `s' ↦ M.stateTrans s a ha s' * v s'` when `|v s'| ≤ B` uniformly. -/
lemma summable_stateTrans_mul_of_forall_abs_le {v : S → ℝ} {B : ℝ} (hv : ∀ s', |v s'| ≤ B)
    (s : S) (a : A) (ha : a ∈ M.admissible s) :
    Summable fun s' : S ↦ M.stateTrans s a ha s' * v s' := by
  refine Summable.of_norm_bounded ((M.summable_stateTrans s a ha).mul_right B) fun s' ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (M.stateTrans_nonneg s a ha s')]
  exact mul_le_mul_of_nonneg_left (hv s') (M.stateTrans_nonneg s a ha s')

/-- Summability of `s' ↦ M.stateTrans s a ha s' * v s'` when `v` is $\ell^\infty$-bounded. -/
lemma summable_stateTrans_mul {v : S → ℝ} (hv : Memℓp v ∞) (s : S) (a : A)
    (ha : a ∈ M.admissible s) : Summable fun s' : S ↦ M.stateTrans s a ha s' * v s' := by
  obtain ⟨B, _, hB⟩ := exists_abs_le_of_memℓp hv
  exact M.summable_stateTrans_mul_of_forall_abs_le hB s a ha

/-- State--action Bellman evaluation
$R^{\mathcal{M}}(s, a) + \gamma \sum_{s' \in S} p(s' \mid s, a)\, v(s')$. -/
def bellmanActionVal (γ : ℝ) (v : S → ℝ) (s : S) (a : A) (ha : a ∈ M.admissible s) : ℝ :=
  M.expectedReward s a ha + γ * ∑' s' : S, M.stateTrans s a ha s' * v s'

/-- Definitional unfolding of `CountableMDP.bellmanActionVal`. -/
lemma bellmanActionVal_def (γ : ℝ) (v : S → ℝ) (s : S) (a : A) (ha : a ∈ M.admissible s) :
    M.bellmanActionVal γ v s a ha =
      M.expectedReward s a ha + γ * ∑' s' : S, M.stateTrans s a ha s' * v s' := by rfl

/-- At $\gamma = 0$, `bellmanActionVal` reduces to `M.expectedReward`. -/
@[simp, grind =]
lemma bellmanActionVal_zero_discount (v : S → ℝ) (s : S) (a : A) (ha : a ∈ M.admissible s) :
    M.bellmanActionVal 0 v s a ha = M.expectedReward s a ha := by
  simp [bellmanActionVal_def]

/-- At `v = 0`, `bellmanActionVal` reduces to `M.expectedReward`. -/
@[simp, grind =]
lemma bellmanActionVal_zero_val (γ : ℝ) (s : S) (a : A) (ha : a ∈ M.admissible s) :
    M.bellmanActionVal γ 0 s a ha = M.expectedReward s a ha := by
  simp [bellmanActionVal_def]

/-- For $\gamma \ge 0$, `bellmanActionVal` is monotone on bounded value functions. -/
lemma bellmanActionVal_mono {γ : ℝ} (hγ₀ : 0 ≤ γ) {v w : S → ℝ} (hv : Memℓp v ∞)
    (hw : Memℓp w ∞) (hvw : v ≤ w) (s : S) (a : A) (ha : a ∈ M.admissible s) :
    M.bellmanActionVal γ v s a ha ≤ M.bellmanActionVal γ w s a ha := by
  rw [bellmanActionVal_def, bellmanActionVal_def]
  refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ hγ₀) _
  exact (M.summable_stateTrans_mul hv s a ha).tsum_le_tsum
    (fun s' ↦ mul_le_mul_of_nonneg_left (hvw s') (M.stateTrans_nonneg s a ha s'))
    (M.summable_stateTrans_mul hw s a ha)

/-- Constant-shift equivariance of `bellmanActionVal` for bounded `v`. -/
lemma bellmanActionVal_add_const (γ : ℝ) {v : S → ℝ} (hv : Memℓp v ∞) (c : ℝ) (s : S) (a : A)
    (ha : a ∈ M.admissible s) :
    M.bellmanActionVal γ (v + Function.const S c) s a ha =
      M.bellmanActionVal γ v s a ha + γ * c := by
  rw [bellmanActionVal_def, bellmanActionVal_def]
  have hterm : (∑' s' : S, M.stateTrans s a ha s' * (v + Function.const S c) s') =
      (∑' s' : S, M.stateTrans s a ha s' * v s') + c := by
    simp only [Pi.add_apply, Function.const_apply, mul_add]
    rw [(M.summable_stateTrans_mul hv s a ha).tsum_add
      ((M.summable_stateTrans s a ha).mul_right c),
      tsum_mul_right, M.tsum_stateTrans_eq_one s a ha, one_mul]
  rw [hterm]; ring

private lemma abs_bellmanActionVal_le_abs (γ : ℝ) {v : S → ℝ} {B : ℝ} (hv : ∀ s', |v s'| ≤ B)
    (s : S) (a : A) (ha : a ∈ M.admissible s) :
    |M.bellmanActionVal γ v s a ha| ≤ M.rewardBound + |γ| * B := by
  rw [bellmanActionVal_def]
  have hsum := M.summable_stateTrans_mul_of_forall_abs_le hv s a ha
  have htsum : |∑' s' : S, M.stateTrans s a ha s' * v s'| ≤ B := by
    calc |∑' s' : S, M.stateTrans s a ha s' * v s'|
        ≤ ∑' s' : S, |M.stateTrans s a ha s' * v s'| := by
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum.norm
      _ ≤ ∑' s' : S, M.stateTrans s a ha s' * B := by
          refine hsum.norm.tsum_le_tsum (fun s' ↦ ?_)
            ((M.summable_stateTrans s a ha).mul_right B)
          rw [abs_mul, abs_of_nonneg (M.stateTrans_nonneg s a ha s')]
          exact mul_le_mul_of_nonneg_left (hv s') (M.stateTrans_nonneg s a ha s')
      _ = B := by rw [tsum_mul_right, M.tsum_stateTrans_eq_one s a ha, one_mul]
  calc |M.expectedReward s a ha + γ * ∑' s' : S, M.stateTrans s a ha s' * v s'|
      ≤ |M.expectedReward s a ha| + |γ * ∑' s' : S, M.stateTrans s a ha s' * v s'| :=
        abs_add_le _ _
    _ ≤ M.rewardBound + |γ| * B := by
        rw [abs_mul]
        exact add_le_add (M.abs_expectedReward_le_rewardBound s a ha)
          (mul_le_mul_of_nonneg_left htsum (abs_nonneg γ))

/-- Uniform bound on `bellmanActionVal` when $\gamma \ge 0$ and $|v(s')| \le B$ everywhere. -/
lemma abs_bellmanActionVal_le {γ : ℝ} (hγ₀ : 0 ≤ γ) {v : S → ℝ} {B : ℝ} (hv : ∀ s', |v s'| ≤ B)
    (s : S) (a : A) (ha : a ∈ M.admissible s) :
    |M.bellmanActionVal γ v s a ha| ≤ M.rewardBound + γ * B := by
  simpa only [abs_of_nonneg hγ₀] using M.abs_bellmanActionVal_le_abs γ hv s a ha

/-- Stationary policy Bellman operator $T^\pi$ averaging `bellmanActionVal` over admissible
actions with respect to $\pi(\cdot \mid s)$. -/
def policyBellmanOp (γ : ℝ) (π : S → PMF A) (v : S → ℝ) : S → ℝ :=
  fun s ↦ ∑ a ∈ (M.admissible s).attach,
      (π s a.val).toReal * M.bellmanActionVal γ v s a.val a.property

/-- Definitional unfolding of `CountableMDP.policyBellmanOp`. -/
lemma policyBellmanOp_def (γ : ℝ) (π : S → PMF A) (v : S → ℝ) :
    M.policyBellmanOp γ π v =
      fun s ↦ ∑ a ∈ (M.admissible s).attach,
        (π s a.val).toReal * M.bellmanActionVal γ v s a.val a.property := by rfl

/-- Pointwise evaluation formula for `CountableMDP.policyBellmanOp`. -/
@[simp, grind =]
lemma policyBellmanOp_apply (γ : ℝ) (π : S → PMF A) (v : S → ℝ) (s : S) :
    M.policyBellmanOp γ π v s =
      ∑ a ∈ (M.admissible s).attach,
          (π s a.val).toReal * M.bellmanActionVal γ v s a.val a.property := by
  rfl

/-- Evaluation of `policyBellmanOp` at an admissible deterministic policy. -/
lemma policyBellmanOp_deterministicPolicy (γ : ℝ) {d : S → A} (hd : ∀ s, d s ∈ M.admissible s)
    (v : S → ℝ) (s : S) :
    M.policyBellmanOp γ (deterministicPolicy d) v s =
      M.bellmanActionVal γ v s (d s) (hd s) := by
  classical
  rw [policyBellmanOp_apply]
  refine (Finset.sum_eq_single ⟨d s, hd s⟩ (fun a _ hne ↦ ?_) (fun hnot ↦ ?_)).trans ?_
  · have hne' : a.val ≠ d s := fun h ↦ hne (Subtype.ext h)
    simp [deterministicPolicy_apply, PMF.pure_apply, hne']
  · exact absurd (Finset.mem_attach _ _) hnot
  · simp [deterministicPolicy_apply, PMF.pure_apply]

/-- For $\gamma \ge 0$, `policyBellmanOp γ π` is monotone on bounded value functions. -/
lemma policyBellmanOp_mono {γ : ℝ} (hγ₀ : 0 ≤ γ) (π : S → PMF A) {v w : S → ℝ} (hv : Memℓp v ∞)
    (hw : Memℓp w ∞) (hvw : v ≤ w) :
    M.policyBellmanOp γ π v ≤ M.policyBellmanOp γ π w := fun s ↦
  Finset.sum_le_sum fun a _ ↦
    mul_le_mul_of_nonneg_left
      (M.bellmanActionVal_mono hγ₀ hv hw hvw s a.val a.property) ENNReal.toReal_nonneg

/-- Constant-shift equivariance $T^\pi(v + c\,\mathbf{1}_S) = T^\pi v + \gamma c\,\mathbf{1}_S$
for an admissible policy $\pi$ and bounded $v$. -/
lemma policyBellmanOp_add_const (γ : ℝ) {π : S → PMF A} (hπ : M.IsAdmissiblePolicy π)
    {v : S → ℝ} (hv : Memℓp v ∞) (c : ℝ) :
    M.policyBellmanOp γ π (v + Function.const S c) =
      M.policyBellmanOp γ π v + Function.const S (γ * c) := by
  ext s
  simp only [policyBellmanOp_apply, M.bellmanActionVal_add_const γ hv c, mul_add,
    Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_attach (M.admissible s) fun a ↦
      (π s a).toReal, hπ.sum_toReal_eq_one s, one_mul, Pi.add_apply, Function.const_apply]

private lemma abs_policyBellmanOp_le_abs (γ : ℝ) {π : S → PMF A} (hπ : M.IsAdmissiblePolicy π)
    {v : S → ℝ} {B : ℝ} (hv : ∀ s', |v s'| ≤ B) (s : S) :
    |M.policyBellmanOp γ π v s| ≤ M.rewardBound + |γ| * B := by
  rw [policyBellmanOp_apply]
  calc |∑ a ∈ (M.admissible s).attach,
      (π s a.val).toReal * M.bellmanActionVal γ v s a.val a.property|
      ≤ ∑ a ∈ (M.admissible s).attach,
          |(π s a.val).toReal * M.bellmanActionVal γ v s a.val a.property| :=
              Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a ∈ (M.admissible s).attach,
        (π s a.val).toReal * |M.bellmanActionVal γ v s a.val a.property| :=
        Finset.sum_congr rfl fun a _ ↦ by rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ ≤ ∑ a ∈ (M.admissible s).attach, (π s a.val).toReal * (M.rewardBound + |γ| * B) :=
        Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
          (M.abs_bellmanActionVal_le_abs γ hv s a.val a.property) ENNReal.toReal_nonneg
    _ = M.rewardBound + |γ| * B := by
        rw [← Finset.sum_mul, Finset.sum_attach (M.admissible s) fun a ↦ (π s a).toReal,
          hπ.sum_toReal_eq_one s, one_mul]

/-- Uniform bound on `policyBellmanOp` when $\gamma \ge 0$, $\pi$ is admissible, and
$|v(s')| \le B$. -/
lemma abs_policyBellmanOp_le {γ : ℝ} (hγ₀ : 0 ≤ γ) {π : S → PMF A} (hπ : M.IsAdmissiblePolicy π)
    {v : S → ℝ} {B : ℝ} (hv : ∀ s', |v s'| ≤ B) (s : S) :
    |M.policyBellmanOp γ π v s| ≤ M.rewardBound + γ * B := by
  simpa only [abs_of_nonneg hγ₀] using M.abs_policyBellmanOp_le_abs γ hπ hv s

/-- Optimal Bellman operator $(T^* v)(s) = \max_{a \in \mathcal{A}(s)} \bigl(R^{\mathcal{M}}(s, a)
+ \gamma \sum_{s'} p(s' \mid s, a)\, v(s')\bigr)$. -/
def optBellmanOp (γ : ℝ) (v : S → ℝ) : S → ℝ :=
  fun s ↦ (M.admissible s).attach.sup' (Finset.attach_nonempty_iff.mpr (M.admissible_nonempty s))
    fun a ↦ M.bellmanActionVal γ v s a.val a.property

/-- Definitional unfolding of `CountableMDP.optBellmanOp`. -/
lemma optBellmanOp_def (γ : ℝ) (v : S → ℝ) :
    M.optBellmanOp γ v = fun s ↦ (M.admissible s).attach.sup'
      (Finset.attach_nonempty_iff.mpr (M.admissible_nonempty s))
      fun a ↦ M.bellmanActionVal γ v s a.val a.property := by rfl

/-- Pointwise evaluation formula for `CountableMDP.optBellmanOp`. -/
@[simp, grind =]
lemma optBellmanOp_apply (γ : ℝ) (v : S → ℝ) (s : S) :
    M.optBellmanOp γ v s =
      (M.admissible s).attach.sup' (Finset.attach_nonempty_iff.mpr (M.admissible_nonempty s))
        fun a ↦ M.bellmanActionVal γ v s a.val a.property := by rfl

/-- Every admissible state--action Bellman value is at most `optBellmanOp`. -/
lemma bellmanActionVal_le_optBellmanOp (γ : ℝ) (v : S → ℝ) (s : S) (a : A)
    (ha : a ∈ M.admissible s) :
    M.bellmanActionVal γ v s a ha ≤ M.optBellmanOp γ v s :=
  Finset.le_sup' (fun b : {a // a ∈ M.admissible s} ↦ M.bellmanActionVal γ v s b.val b.property)
    (Finset.mem_attach (M.admissible s) ⟨a, ha⟩)

/-- Pointwise upper-bound characterization of `optBellmanOp`. -/
lemma optBellmanOp_le_iff (γ : ℝ) (v w : S → ℝ) :
    M.optBellmanOp γ v ≤ w ↔ ∀ s a (ha : a ∈ M.admissible s), M.bellmanActionVal γ v s a ha ≤ w s :=
  ⟨fun h s a ha ↦ (M.bellmanActionVal_le_optBellmanOp γ v s a ha).trans (h s),
    fun h s ↦ Finset.sup'_le _ _ fun a _ ↦ h s a.val a.property⟩

/-- For every admissible policy $\pi$, $T^\pi v \le T^* v$. -/
lemma policyBellmanOp_le_optBellmanOp (γ : ℝ) {π : S → PMF A} (hπ : M.IsAdmissiblePolicy π)
    (v : S → ℝ) : M.policyBellmanOp γ π v ≤ M.optBellmanOp γ v := fun s ↦ by
  calc M.policyBellmanOp γ π v s
      = ∑ a ∈ (M.admissible s).attach,
          (π s a.val).toReal * M.bellmanActionVal γ v s a.val a.property :=
        M.policyBellmanOp_apply γ π v s
    _ ≤ ∑ a ∈ (M.admissible s).attach, (π s a.val).toReal * M.optBellmanOp γ v s :=
        Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
          (M.bellmanActionVal_le_optBellmanOp γ v s a.val a.property) ENNReal.toReal_nonneg
    _ = M.optBellmanOp γ v s := by
        rw [← Finset.sum_mul, Finset.sum_attach (M.admissible s) fun a ↦ (π s a).toReal,
          hπ.sum_toReal_eq_one s, one_mul]

/-- For $\gamma \ge 0$, `optBellmanOp γ` is monotone on bounded value functions. -/
lemma optBellmanOp_mono {γ : ℝ} (hγ₀ : 0 ≤ γ) {v w : S → ℝ} (hv : Memℓp v ∞) (hw : Memℓp w ∞)
    (hvw : v ≤ w) : M.optBellmanOp γ v ≤ M.optBellmanOp γ w := fun s ↦
  Finset.sup'_le _ _ fun a _ ↦
    (M.bellmanActionVal_mono hγ₀ hv hw hvw s a.val a.property).trans
      (M.bellmanActionVal_le_optBellmanOp γ w s a.val a.property)

/-- Constant-shift equivariance $T^*(v + c\,\mathbf{1}_S) = T^* v + \gamma c\,\mathbf{1}_S$
for bounded $v$. -/
lemma optBellmanOp_add_const (γ : ℝ) {v : S → ℝ} (hv : Memℓp v ∞) (c : ℝ) :
    M.optBellmanOp γ (v + Function.const S c) =
      M.optBellmanOp γ v + Function.const S (γ * c) := by
  ext s
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun a _ ↦ ?_
    rw [M.bellmanActionVal_add_const γ hv c, Pi.add_apply, Function.const_apply]
    linarith [M.bellmanActionVal_le_optBellmanOp γ v s a.val a.property]
  · obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup'
      (Finset.attach_nonempty_iff.mpr (M.admissible_nonempty s))
      fun b ↦ M.bellmanActionVal γ v s b.val b.property
    rw [Pi.add_apply, Function.const_apply, optBellmanOp_apply, ha,
      ← M.bellmanActionVal_add_const γ hv c]
    exact M.bellmanActionVal_le_optBellmanOp γ (v + Function.const S c) s a.val a.property

private lemma abs_optBellmanOp_le_abs (γ : ℝ) {v : S → ℝ} {B : ℝ} (hv : ∀ s', |v s'| ≤ B)
    (s : S) : |M.optBellmanOp γ v s| ≤ M.rewardBound + |γ| * B := by
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup'
    (Finset.attach_nonempty_iff.mpr (M.admissible_nonempty s))
    fun b ↦ M.bellmanActionVal γ v s b.val b.property
  rw [optBellmanOp_apply, ha]
  exact M.abs_bellmanActionVal_le_abs γ hv s a.val a.property

/-- Uniform bound on `optBellmanOp` when $\gamma \ge 0$ and $|v(s')| \le B$ everywhere. -/
lemma abs_optBellmanOp_le {γ : ℝ} (hγ₀ : 0 ≤ γ) {v : S → ℝ} {B : ℝ} (hv : ∀ s', |v s'| ≤ B)
    (s : S) : |M.optBellmanOp γ v s| ≤ M.rewardBound + γ * B := by
  simpa only [abs_of_nonneg hγ₀] using M.abs_optBellmanOp_le_abs γ hv s

/-- A selector `d : S → A` is greedy for `M` with respect to `v : S → ℝ` at discount `γ` if
`d s ∈ M.admissible s` for all `s` and `policyBellmanOp` along `d` attains `optBellmanOp`. -/
def IsGreedyPolicy (γ : ℝ) (v : S → ℝ) (d : S → A) : Prop :=
  (∀ s, d s ∈ M.admissible s) ∧ M.policyBellmanOp γ (deterministicPolicy d) v = M.optBellmanOp γ v

/-- Definitional unfolding of `CountableMDP.IsGreedyPolicy`. -/
lemma isGreedyPolicy_def (γ : ℝ) (v : S → ℝ) (d : S → A) :
    M.IsGreedyPolicy γ v d = ((∀ s, d s ∈ M.admissible s) ∧
      M.policyBellmanOp γ (deterministicPolicy d) v = M.optBellmanOp γ v) := by rfl

/-- Characterization of `CountableMDP.IsGreedyPolicy`. -/
@[simp, grind =]
lemma isGreedyPolicy_iff {γ : ℝ} {v : S → ℝ} {d : S → A} :
    M.IsGreedyPolicy γ v d ↔ (∀ s, d s ∈ M.admissible s) ∧
      M.policyBellmanOp γ (deterministicPolicy d) v = M.optBellmanOp γ v := Iff.rfl

end BellmanOperators

section LpContraction
variable {S : Type u} {A : Type v} (M : CountableMDP S A)

/-- For an admissible policy $\pi$ and bounded $v \in \ell^\infty(S)$,
$T^\pi v \in \ell^\infty(S)$. -/
lemma memℓp_policyBellmanOp (γ : ℝ) {π : S → PMF A} (hπ : M.IsAdmissiblePolicy π) {v : S → ℝ}
    (hv : Memℓp v ∞) : Memℓp (M.policyBellmanOp γ π v) ∞ := by
  obtain ⟨B, _, hB⟩ := exists_abs_le_of_memℓp hv
  exact memℓp_infty_of_forall_abs_le fun s ↦ M.abs_policyBellmanOp_le_abs γ hπ hB s

/-- For bounded $v \in \ell^\infty(S)$, $T^* v \in \ell^\infty(S)$. -/
lemma memℓp_optBellmanOp (γ : ℝ) {v : S → ℝ} (hv : Memℓp v ∞) : Memℓp (M.optBellmanOp γ v) ∞ := by
  obtain ⟨B, _, hB⟩ := exists_abs_le_of_memℓp hv
  exact memℓp_infty_of_forall_abs_le fun s ↦ M.abs_optBellmanOp_le_abs γ hB s

/-- Policy Bellman operator $T^\pi$ acting on $\ell^\infty(S) = \mathrm{lp}(\mathbb{R}, \infty)$. -/
def policyBellmanOpLp (γ : ℝ) {π : S → PMF A} (hπ : M.IsAdmissiblePolicy π) :
    lp (fun _ : S ↦ ℝ) ∞ → lp (fun _ : S ↦ ℝ) ∞ :=
  fun x ↦ ⟨M.policyBellmanOp γ π x, M.memℓp_policyBellmanOp γ hπ (lp.memℓp x)⟩

/-- Definitional unfolding of `CountableMDP.policyBellmanOpLp`. -/
lemma policyBellmanOpLp_def (γ : ℝ) {π : S → PMF A} (hπ : M.IsAdmissiblePolicy π)
    (x : lp (fun _ : S ↦ ℝ) ∞) :
    M.policyBellmanOpLp γ hπ x =
      ⟨M.policyBellmanOp γ π x, M.memℓp_policyBellmanOp γ hπ (lp.memℓp x)⟩ := by rfl

/-- Pointwise evaluation formula for `CountableMDP.policyBellmanOpLp`. -/
@[simp, grind =]
lemma policyBellmanOpLp_apply (γ : ℝ) {π : S → PMF A} (hπ : M.IsAdmissiblePolicy π)
    (x : lp (fun _ : S ↦ ℝ) ∞) (s : S) :
    (M.policyBellmanOpLp γ hπ x) s = M.policyBellmanOp γ π x s := by rfl

/-- Optimal Bellman operator $T^*$ acting on $\ell^\infty(S) = \mathrm{lp}(\mathbb{R}, \infty)$. -/
def optBellmanOpLp (γ : ℝ) : lp (fun _ : S ↦ ℝ) ∞ → lp (fun _ : S ↦ ℝ) ∞ :=
  fun x ↦ ⟨M.optBellmanOp γ x, M.memℓp_optBellmanOp γ (lp.memℓp x)⟩

/-- Definitional unfolding of `CountableMDP.optBellmanOpLp`. -/
lemma optBellmanOpLp_def (γ : ℝ) (x : lp (fun _ : S ↦ ℝ) ∞) :
    M.optBellmanOpLp γ x = ⟨M.optBellmanOp γ x, M.memℓp_optBellmanOp γ (lp.memℓp x)⟩ := by rfl

/-- Pointwise evaluation formula for `CountableMDP.optBellmanOpLp`. -/
@[simp, grind =]
lemma optBellmanOpLp_apply (γ : ℝ) (x : lp (fun _ : S ↦ ℝ) ∞) (s : S) :
    (M.optBellmanOpLp γ x) s = M.optBellmanOp γ x s := by rfl

private lemma norm_lpOp_sub_le_of_mono_add_const {T : (S → ℝ) → (S → ℝ)}
    {Tlp : lp (fun _ : S ↦ ℝ) ∞ → lp (fun _ : S ↦ ℝ) ∞}
    (hTlp : ∀ (x : lp (fun _ : S ↦ ℝ) ∞) (s : S), Tlp x s = T x s)
    {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hmono : ∀ {v w : S → ℝ}, Memℓp v ∞ → Memℓp w ∞ → v ≤ w → T v ≤ T w)
    (hshift : ∀ {v : S → ℝ}, Memℓp v ∞ → ∀ c : ℝ,
      T (v + Function.const S c) = T v + Function.const S (γ * c))
    (x y : lp (fun _ : S ↦ ℝ) ∞) :
    ‖Tlp x - Tlp y‖ ≤ γ * ‖x - y‖ := by
  refine lp.norm_le_of_forall_le (mul_nonneg hγ₀ (norm_nonneg (x - y))) fun s ↦ ?_
  have hc : Memℓp (Function.const S ‖x - y‖) ∞ := memℓp_infty_const ‖x - y‖
  have hbound : ∀ s' : S, |x s' - y s'| ≤ ‖x - y‖ := fun s' ↦ by
    simpa only [Real.norm_eq_abs, FunLike.coe_sub, Pi.sub_apply] using
      lp.norm_apply_le_norm ENNReal.top_ne_zero (x - y) s'
  have hxy : (x : S → ℝ) ≤ (y : S → ℝ) + Function.const S ‖x - y‖ := fun s' ↦ by
    rw [Pi.add_apply, Function.const_apply]; linarith [(abs_le.mp (hbound s')).2]
  have hyx : (y : S → ℝ) ≤ (x : S → ℝ) + Function.const S ‖x - y‖ := fun s' ↦ by
    rw [Pi.add_apply, Function.const_apply]; linarith [(abs_le.mp (hbound s')).1]
  have hup := hmono (lp.memℓp x) ((lp.memℓp y).add hc) hxy s
  have hlo := hmono (lp.memℓp y) ((lp.memℓp x).add hc) hyx s
  rw [hshift (lp.memℓp y), Pi.add_apply, Function.const_apply] at hup
  rw [hshift (lp.memℓp x), Pi.add_apply, Function.const_apply] at hlo
  rw [Real.norm_eq_abs, FunLike.coe_sub, Pi.sub_apply, hTlp x s, hTlp y s]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Supremum-norm Lipschitz bound $\|T^\pi x - T^\pi y\|_\infty \le \gamma \|x - y\|_\infty$. -/
theorem norm_policyBellmanOpLp_sub_le {γ : ℝ} (hγ₀ : 0 ≤ γ) {π : S → PMF A}
    (hπ : M.IsAdmissiblePolicy π) (x y : lp (fun _ : S ↦ ℝ) ∞) :
    ‖M.policyBellmanOpLp γ hπ x - M.policyBellmanOpLp γ hπ y‖ ≤ γ * ‖x - y‖ :=
  norm_lpOp_sub_le_of_mono_add_const (M.policyBellmanOpLp_apply γ hπ) hγ₀
    (fun hv hw hvw ↦ M.policyBellmanOp_mono hγ₀ π hv hw hvw)
    (fun hv c ↦ M.policyBellmanOp_add_const γ hπ hv c) x y

/-- For $\gamma \in [0, 1)$ and admissible $\pi$, `policyBellmanOpLp` is a $\gamma$-contraction
on $\ell^\infty(S)$. -/
theorem contractingWith_policyBellmanOpLp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π : S → PMF A}
    (hπ : M.IsAdmissiblePolicy π) :
    ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) (M.policyBellmanOpLp γ hπ) := by
  refine ⟨NNReal.coe_lt_coe.mp hγ₁, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  change dist (M.policyBellmanOpLp γ hπ x) (M.policyBellmanOpLp γ hπ y) ≤ γ * dist x y
  simpa only [dist_eq_norm] using M.norm_policyBellmanOpLp_sub_le hγ₀ hπ x y

/-- Supremum-norm Lipschitz bound $\|T^* x - T^* y\|_\infty \le \gamma \|x - y\|_\infty$. -/
theorem norm_optBellmanOpLp_sub_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (x y : lp (fun _ : S ↦ ℝ) ∞) :
    ‖M.optBellmanOpLp γ x - M.optBellmanOpLp γ y‖ ≤ γ * ‖x - y‖ :=
  norm_lpOp_sub_le_of_mono_add_const (M.optBellmanOpLp_apply γ) hγ₀
    (fun hv hw hvw ↦ M.optBellmanOp_mono hγ₀ hv hw hvw)
    (fun hv c ↦ M.optBellmanOp_add_const γ hv c) x y

/-- For $\gamma \in [0, 1)$, `optBellmanOpLp` is a $\gamma$-contraction on $\ell^\infty(S)$. -/
theorem contractingWith_optBellmanOpLp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) (M.optBellmanOpLp γ) := by
  refine ⟨NNReal.coe_lt_coe.mp hγ₁, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  change dist (M.optBellmanOpLp γ x) (M.optBellmanOpLp γ y) ≤ γ * dist x y
  simpa only [dist_eq_norm] using M.norm_optBellmanOpLp_sub_le hγ₀ x y

private lemma fixedPoint_le_of_lpOp_le {T : lp (fun _ : S ↦ ℝ) ∞ → lp (fun _ : S ↦ ℝ) ∞}
    {K : ℝ≥0} (hmono : ∀ ⦃x y : lp (fun _ : S ↦ ℝ) ∞⦄, (x : S → ℝ) ≤ y → (T x : S → ℝ) ≤ T y)
    (hf : ContractingWith K T) {x : lp (fun _ : S ↦ ℝ) ∞} (hx : (T x : S → ℝ) ≤ x) :
    ((hf.fixedPoint T : lp (fun _ : S ↦ ℝ) ∞) : S → ℝ) ≤ x := by
  have hiter : ∀ n : ℕ, (T^[n] x : S → ℝ) ≤ x := fun n ↦ by
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact Function.iterate_succ_apply' T n x ▸ (hmono ih).trans hx
  exact fun s ↦ le_of_tendsto'
    ((lp.evalCLM ℝ (fun _ : S ↦ ℝ) ∞ s).continuous.tendsto _ |>.comp
      (hf.tendsto_iterate_fixedPoint x)) fun n ↦ hiter n s

private lemma le_fixedPoint_of_le_lpOp {T : lp (fun _ : S ↦ ℝ) ∞ → lp (fun _ : S ↦ ℝ) ∞}
    {K : ℝ≥0} (hmono : ∀ ⦃x y : lp (fun _ : S ↦ ℝ) ∞⦄, (x : S → ℝ) ≤ y → (T x : S → ℝ) ≤ T y)
    (hf : ContractingWith K T) {x : lp (fun _ : S ↦ ℝ) ∞} (hx : (x : S → ℝ) ≤ T x) :
    (x : S → ℝ) ≤ (hf.fixedPoint T : lp (fun _ : S ↦ ℝ) ∞) := by
  have hiter : ∀ n : ℕ, (x : S → ℝ) ≤ T^[n] x := fun n ↦ by
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact Function.iterate_succ_apply' T n x ▸ hx.trans (hmono ih)
  exact fun s ↦ ge_of_tendsto'
    ((lp.evalCLM ℝ (fun _ : S ↦ ℝ) ∞ s).continuous.tendsto _ |>.comp
      (hf.tendsto_iterate_fixedPoint x)) fun n ↦ hiter n s

end LpContraction

section PolicyVerification
variable {S : Type u} {A : Type v} (M : CountableMDP S A)

/-- For $0 \le \gamma < 1$ and an admissible policy $\pi$, $V_\pi^{\mathcal{M}} \in
\ell^\infty(S)$. -/
lemma valueFn_memℓp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π : S → PMF A}
    (hπ : M.IsAdmissiblePolicy π) : Memℓp (M.valueFn γ π) ∞ :=
  memℓp_infty_of_forall_abs_le fun s ↦ M.abs_valueFn_le hγ₀ hγ₁ hπ s

/-- Trajectory policy value $V_\pi^{\mathcal{M}}$ packaged as an element of $\ell^\infty(S)$. -/
def valueFnLp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π : S → PMF A}
    (hπ : M.IsAdmissiblePolicy π) : lp (fun _ : S ↦ ℝ) ∞ :=
  ⟨M.valueFn γ π, M.valueFn_memℓp hγ₀ hγ₁ hπ⟩

/-- Definitional unfolding of `CountableMDP.valueFnLp`. -/
lemma valueFnLp_def {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π : S → PMF A}
    (hπ : M.IsAdmissiblePolicy π) :
    M.valueFnLp hγ₀ hγ₁ hπ = ⟨M.valueFn γ π, M.valueFn_memℓp hγ₀ hγ₁ hπ⟩ := by rfl

/-- Pointwise evaluation formula for `CountableMDP.valueFnLp`. -/
@[simp, grind =]
lemma valueFnLp_apply {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π : S → PMF A}
    (hπ : M.IsAdmissiblePolicy π) (s : S) :
    M.valueFnLp hγ₀ hγ₁ hπ s = M.valueFn γ π s := by rfl

/-- Operator form of the one-step Bellman evaluation equation: $T^\pi V_\pi^{\mathcal{M}} =
V_\pi^{\mathcal{M}}$. -/
theorem policyBellmanOp_valueFn {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π : S → PMF A}
    (hπ : M.IsAdmissiblePolicy π) :
    M.policyBellmanOp γ π (M.valueFn γ π) = M.valueFn γ π := by
  ext s
  simpa only [policyBellmanOp_apply, bellmanActionVal_def] using
    (M.valueFn_bellman_step hγ₀ hγ₁ hπ s).symm

/-- Fixed-point equation $T^\pi V_\pi^{\mathcal{M}} = V_\pi^{\mathcal{M}}$ in $\ell^\infty(S)$. -/
theorem policyBellmanOpLp_valueFnLp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π : S → PMF A}
    (hπ : M.IsAdmissiblePolicy π) :
    M.policyBellmanOpLp γ hπ (M.valueFnLp hγ₀ hγ₁ hπ) = M.valueFnLp hγ₀ hγ₁ hπ := by
  ext s; exact congr_fun (M.policyBellmanOp_valueFn hγ₀ hγ₁ hπ) s

/-- Identification of `valueFnLp` with the unique Banach fixed point of `policyBellmanOpLp`. -/
theorem valueFnLp_eq_fixedPoint {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π : S → PMF A}
    (hπ : M.IsAdmissiblePolicy π) :
    M.valueFnLp hγ₀ hγ₁ hπ =
      (M.contractingWith_policyBellmanOpLp hγ₀ hγ₁ hπ).fixedPoint (M.policyBellmanOpLp γ hπ) :=
  (M.contractingWith_policyBellmanOpLp hγ₀ hγ₁ hπ).fixedPoint_unique
    (M.policyBellmanOpLp_valueFnLp hγ₀ hγ₁ hπ)

/-- Uniqueness of the bounded solution to the Bellman evaluation equation: any bounded
$v \in \ell^\infty(S)$ satisfying $T^\pi v = v$ equals $V_\pi^{\mathcal{M}}$. -/
theorem valueFn_eq_of_policyBellmanOp_eq {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π : S → PMF A}
    (hπ : M.IsAdmissiblePolicy π) {v : S → ℝ} (hv_bdd : Memℓp v ∞)
    (hv : M.policyBellmanOp γ π v = v) : M.valueFn γ π = v := by
  have hfix : M.policyBellmanOpLp γ hπ ⟨v, hv_bdd⟩ = ⟨v, hv_bdd⟩ := by
    ext s; exact congr_fun hv s
  have heq : (⟨v, hv_bdd⟩ : lp (fun _ : S ↦ ℝ) ∞) = M.valueFnLp hγ₀ hγ₁ hπ := by
    rw [M.valueFnLp_eq_fixedPoint hγ₀ hγ₁ hπ]
    exact (M.contractingWith_policyBellmanOpLp hγ₀ hγ₁ hπ).fixedPoint_unique hfix
  exact congrArg (fun x : lp (fun _ : S ↦ ℝ) ∞ ↦ (x : S → ℝ)) heq.symm

/-- Superharmonic verification principle for $T^\pi$: if $v$ is bounded above in absolute value
and $T^\pi v \le v$, then $V_\pi^{\mathcal{M}} \le v$. -/
theorem valueFn_le_of_policyBellmanOp_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π : S → PMF A}
    (hπ : M.IsAdmissiblePolicy π) {v : S → ℝ} (hv_bdd : BddAbove (Set.range fun s ↦ |v s|))
    (hv : M.policyBellmanOp γ π v ≤ v) : M.valueFn γ π ≤ v := by
  have hle := fixedPoint_le_of_lpOp_le
    (fun x y hxy ↦ M.policyBellmanOp_mono hγ₀ π (lp.memℓp x) (lp.memℓp y) hxy)
    (M.contractingWith_policyBellmanOpLp hγ₀ hγ₁ hπ)
    (x := ⟨v, memℓp_infty_iff_bddAbove_abs.mpr hv_bdd⟩) hv
  rw [← M.valueFnLp_eq_fixedPoint hγ₀ hγ₁ hπ] at hle
  exact hle

/-- Subharmonic verification principle for $T^\pi$: if $v$ is bounded above in absolute value and
$v \le T^\pi v$, then $v \le V_\pi^{\mathcal{M}}$. -/
theorem le_valueFn_of_le_policyBellmanOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π : S → PMF A}
    (hπ : M.IsAdmissiblePolicy π) {v : S → ℝ} (hv_bdd : BddAbove (Set.range fun s ↦ |v s|))
    (hv : v ≤ M.policyBellmanOp γ π v) : v ≤ M.valueFn γ π := by
  have hle := le_fixedPoint_of_le_lpOp
    (fun x y hxy ↦ M.policyBellmanOp_mono hγ₀ π (lp.memℓp x) (lp.memℓp y) hxy)
    (M.contractingWith_policyBellmanOpLp hγ₀ hγ₁ hπ)
    (x := ⟨v, memℓp_infty_iff_bddAbove_abs.mpr hv_bdd⟩) hv
  rw [← M.valueFnLp_eq_fixedPoint hγ₀ hγ₁ hπ] at hle
  exact hle

/-- Howard policy improvement for admissible deterministic policies on countable state spaces:
if $V_d^{\mathcal{M}} \le T^{d'} V_d^{\mathcal{M}}$, then $V_d^{\mathcal{M}} \le
V_{d'}^{\mathcal{M}}$. -/
theorem valueFn_deterministicPolicy_le_of_le_policyBellmanOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {d d' : S → A} (hd : ∀ s, d s ∈ M.admissible s) (hd' : ∀ s, d' s ∈ M.admissible s)
    (himp : M.valueFn γ (deterministicPolicy d) ≤
      M.policyBellmanOp γ (deterministicPolicy d') (M.valueFn γ (deterministicPolicy d))) :
    M.valueFn γ (deterministicPolicy d) ≤ M.valueFn γ (deterministicPolicy d') :=
  M.le_valueFn_of_le_policyBellmanOp hγ₀ hγ₁
    (M.isAdmissiblePolicy_deterministicPolicy_iff.mpr hd')
    (memℓp_infty_iff_bddAbove_abs.mp
      (M.valueFn_memℓp hγ₀ hγ₁ (M.isAdmissiblePolicy_deterministicPolicy_iff.mpr hd)))
    himp

end PolicyVerification

section BellmanOptimality
variable {S : Type u} {A : Type v} (M : CountableMDP S A)

/-- Unique fixed point of `optBellmanOpLp` in $\ell^\infty(S)$ for $0 \le \gamma < 1$. -/
def bellmanOptValueLp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) : lp (fun _ : S ↦ ℝ) ∞ :=
  (M.contractingWith_optBellmanOpLp hγ₀ hγ₁).fixedPoint (M.optBellmanOpLp γ)

/-- Definitional unfolding of `CountableMDP.bellmanOptValueLp`. -/
lemma bellmanOptValueLp_def {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    M.bellmanOptValueLp hγ₀ hγ₁ =
      (M.contractingWith_optBellmanOpLp hγ₀ hγ₁).fixedPoint (M.optBellmanOpLp γ) := by rfl

/-- Underlying state-value function of the unique $\ell^\infty(S)$ fixed point of $T^*$. -/
def bellmanOptValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) : S → ℝ :=
  ⇑(M.bellmanOptValueLp hγ₀ hγ₁)

/-- Definitional unfolding of `CountableMDP.bellmanOptValue`. -/
lemma bellmanOptValue_def {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    M.bellmanOptValue hγ₀ hγ₁ = ⇑(M.bellmanOptValueLp hγ₀ hγ₁) := by rfl

/-- `bellmanOptValue` belongs to $\ell^\infty(S)$. -/
lemma bellmanOptValue_memℓp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    Memℓp (M.bellmanOptValue hγ₀ hγ₁) ∞ :=
  lp.memℓp (M.bellmanOptValueLp hγ₀ hγ₁)

/-- Fixed-point equation $T^* v^* = v^*$ for `bellmanOptValue`. -/
lemma optBellmanOp_bellmanOptValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    M.optBellmanOp γ (M.bellmanOptValue hγ₀ hγ₁) = M.bellmanOptValue hγ₀ hγ₁ := by
  ext s
  have hfix := (M.contractingWith_optBellmanOpLp hγ₀ hγ₁).fixedPoint_isFixedPt
  exact congr_fun (congrArg (fun x : lp (fun _ : S ↦ ℝ) ∞ ↦ (x : S → ℝ)) hfix) s

/-- Deterministic greedy selector choosing an admissible action maximizing `bellmanActionVal γ v s`
at each state $s \in S$. -/
def greedySelector (γ : ℝ) (v : S → ℝ) (s : S) : A :=
  (Finset.exists_mem_eq_sup' (Finset.attach_nonempty_iff.mpr (M.admissible_nonempty s))
    fun a ↦ M.bellmanActionVal γ v s a.val a.property).choose.val

/-- Definitional unfolding of `CountableMDP.greedySelector`. -/
lemma greedySelector_def (γ : ℝ) (v : S → ℝ) (s : S) :
    M.greedySelector γ v s =
      (Finset.exists_mem_eq_sup' (Finset.attach_nonempty_iff.mpr (M.admissible_nonempty s))
        fun a ↦ M.bellmanActionVal γ v s a.val a.property).choose.val := by rfl

/-- The action chosen by `greedySelector` at state `s` belongs to `M.admissible s`. -/
lemma greedySelector_mem_admissible (γ : ℝ) (v : S → ℝ) (s : S) :
    M.greedySelector γ v s ∈ M.admissible s :=
  (Finset.exists_mem_eq_sup' (Finset.attach_nonempty_iff.mpr (M.admissible_nonempty s))
    fun a ↦ M.bellmanActionVal γ v s a.val a.property).choose.property

/-- Evaluating `bellmanActionVal` at `M.greedySelector γ v s` attains `M.optBellmanOp γ v s`. -/
@[simp, grind =]
lemma bellmanActionVal_greedySelector (γ : ℝ) (v : S → ℝ) (s : S) :
    M.bellmanActionVal γ v s (M.greedySelector γ v s)
      (M.greedySelector_mem_admissible γ v s) = M.optBellmanOp γ v s :=
  (Finset.exists_mem_eq_sup' (Finset.attach_nonempty_iff.mpr (M.admissible_nonempty s))
    fun a ↦ M.bellmanActionVal γ v s a.val a.property).choose_spec.2.symm

/-- `M.greedySelector γ v` is a greedy policy with respect to `v`. -/
theorem isGreedyPolicy_greedySelector (γ : ℝ) (v : S → ℝ) :
    M.IsGreedyPolicy γ v (M.greedySelector γ v) := by
  refine ⟨M.greedySelector_mem_admissible γ v, ?_⟩
  ext s
  rw [M.policyBellmanOp_deterministicPolicy γ (M.greedySelector_mem_admissible γ v) v s,
    M.bellmanActionVal_greedySelector γ v s]

/-- The deterministic stationary greedy policy for `bellmanOptValue` attains `bellmanOptValue`. -/
theorem valueFn_greedySelector_bellmanOptValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    M.valueFn γ (deterministicPolicy (M.greedySelector γ (M.bellmanOptValue hγ₀ hγ₁))) =
      M.bellmanOptValue hγ₀ hγ₁ := by
  have hπ :
      M.IsAdmissiblePolicy
        (deterministicPolicy (M.greedySelector γ (M.bellmanOptValue hγ₀ hγ₁))) :=
    M.isAdmissiblePolicy_deterministicPolicy_iff.mpr
      (M.greedySelector_mem_admissible γ (M.bellmanOptValue hγ₀ hγ₁))
  refine M.valueFn_eq_of_policyBellmanOp_eq hγ₀ hγ₁ hπ (M.bellmanOptValue_memℓp hγ₀ hγ₁) ?_
  rw [(M.isGreedyPolicy_greedySelector γ (M.bellmanOptValue hγ₀ hγ₁)).2,
    M.optBellmanOp_bellmanOptValue hγ₀ hγ₁]

/-- Every admissible stationary policy $\pi$ satisfies $V_\pi^{\mathcal{M}} \le v^*$ where
$v^*$ is `bellmanOptValue`. -/
theorem valueFn_le_bellmanOptValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π : S → PMF A}
    (hπ : M.IsAdmissiblePolicy π) : M.valueFn γ π ≤ M.bellmanOptValue hγ₀ hγ₁ :=
  M.valueFn_le_of_policyBellmanOp_le hγ₀ hγ₁ hπ
    (memℓp_infty_iff_bddAbove_abs.mp (M.bellmanOptValue_memℓp hγ₀ hγ₁))
    ((M.policyBellmanOp_le_optBellmanOp γ hπ _).trans_eq
      (M.optBellmanOp_bellmanOptValue hγ₀ hγ₁))

/-- Identification of $V_*^{\mathcal{M}}$ with the unique $\ell^\infty(S)$ fixed point of
$T^*$. -/
theorem optValueFn_eq_bellmanOptValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    M.optValueFn γ = M.bellmanOptValue hγ₀ hγ₁ := by
  ext s
  let dStar := M.greedySelector γ (M.bellmanOptValue hγ₀ hγ₁)
  have hdStar : M.IsAdmissiblePolicy (deterministicPolicy dStar) :=
    M.isAdmissiblePolicy_deterministicPolicy_iff.mpr (M.greedySelector_mem_admissible γ _)
  have hval := M.valueFn_greedySelector_bellmanOptValue hγ₀ hγ₁
  have hne :
      (Set.range fun π : {π : S → PMF A // M.IsAdmissiblePolicy π} ↦
        M.valueFn γ π.val s).Nonempty :=
    ⟨M.valueFn γ (deterministicPolicy dStar) s, ⟨⟨deterministicPolicy dStar, hdStar⟩, rfl⟩⟩
  have hbdd :
      BddAbove (Set.range fun π : {π : S → PMF A // M.IsAdmissiblePolicy π} ↦
        M.valueFn γ π.val s) :=
    ⟨M.bellmanOptValue hγ₀ hγ₁ s, by
      rintro _ ⟨⟨π, hπ⟩, rfl⟩; exact M.valueFn_le_bellmanOptValue hγ₀ hγ₁ hπ s⟩
  rw [optValueFn_def]
  refine le_antisymm (csSup_le hne ?_) ?_
  · rintro _ ⟨⟨π, hπ⟩, rfl⟩; exact M.valueFn_le_bellmanOptValue hγ₀ hγ₁ hπ s
  · rw [← congr_fun hval s]; exact le_csSup hbdd ⟨⟨deterministicPolicy dStar, hdStar⟩, rfl⟩

/-- For $0 \le \gamma < 1$, $V_*^{\mathcal{M}} \in \ell^\infty(S)$. -/
lemma optValueFn_memℓp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) : Memℓp (M.optValueFn γ) ∞ := by
  rw [M.optValueFn_eq_bellmanOptValue hγ₀ hγ₁]; exact M.bellmanOptValue_memℓp hγ₀ hγ₁

/-- Optimal value function $V_*^{\mathcal{M}}$ packaged as an element of $\ell^\infty(S)$. -/
def optValueFnLp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) : lp (fun _ : S ↦ ℝ) ∞ :=
  ⟨M.optValueFn γ, M.optValueFn_memℓp hγ₀ hγ₁⟩

/-- Definitional unfolding of `CountableMDP.optValueFnLp`. -/
lemma optValueFnLp_def {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    M.optValueFnLp hγ₀ hγ₁ = ⟨M.optValueFn γ, M.optValueFn_memℓp hγ₀ hγ₁⟩ := by rfl

/-- Pointwise evaluation formula for `CountableMDP.optValueFnLp`. -/
@[simp, grind =]
lemma optValueFnLp_apply {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) :
    M.optValueFnLp hγ₀ hγ₁ s = M.optValueFn γ s := by rfl

lemma optValueFnLp_eq_bellmanOptValueLp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    M.optValueFnLp hγ₀ hγ₁ = M.bellmanOptValueLp hγ₀ hγ₁ := by
  ext s; exact congr_fun (M.optValueFn_eq_bellmanOptValue hγ₀ hγ₁) s

/-- Every admissible stationary policy $\pi$ satisfies $V_\pi^{\mathcal{M}}(s) \le
V_*^{\mathcal{M}}(s)$. -/
theorem valueFn_le_optValueFn {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π : S → PMF A}
    (hπ : M.IsAdmissiblePolicy π) (s : S) : M.valueFn γ π s ≤ M.optValueFn γ s := by
  rw [M.optValueFn_eq_bellmanOptValue hγ₀ hγ₁]; exact M.valueFn_le_bellmanOptValue hγ₀ hγ₁ hπ s

/-- Uniform discounted bound $|V_*^{\mathcal{M}}(s)| \le C / (1 - \gamma)$. -/
lemma abs_optValueFn_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) :
    |M.optValueFn γ s| ≤ M.rewardBound / (1 - γ) := by
  rw [M.optValueFn_eq_bellmanOptValue hγ₀ hγ₁,
    ← congr_fun (M.valueFn_greedySelector_bellmanOptValue hγ₀ hγ₁) s]
  exact M.abs_valueFn_le hγ₀ hγ₁
    (M.isAdmissiblePolicy_deterministicPolicy_iff.mpr (M.greedySelector_mem_admissible γ _)) s

/-- Bellman optimality equation $T^* V_*^{\mathcal{M}} = V_*^{\mathcal{M}}$. -/
@[simp, grind =]
theorem optBellmanOp_optValueFn {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    M.optBellmanOp γ (M.optValueFn γ) = M.optValueFn γ := by
  rw [M.optValueFn_eq_bellmanOptValue hγ₀ hγ₁]; exact M.optBellmanOp_bellmanOptValue hγ₀ hγ₁

/-- Uniqueness of the bounded solution to the Bellman optimality equation: any
$v \in \ell^\infty(S)$ satisfying $T^* v = v$ equals $V_*^{\mathcal{M}}$. -/
theorem optValueFn_unique {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {v : S → ℝ}
    (hv_bdd : Memℓp v ∞) (hv : M.optBellmanOp γ v = v) : v = M.optValueFn γ := by
  have hfix : M.optBellmanOpLp γ ⟨v, hv_bdd⟩ = ⟨v, hv_bdd⟩ := by
    ext s; exact congr_fun hv s
  have heq : (⟨v, hv_bdd⟩ : lp (fun _ : S ↦ ℝ) ∞) = M.optValueFnLp hγ₀ hγ₁ := by
    rw [M.optValueFnLp_eq_bellmanOptValueLp hγ₀ hγ₁, bellmanOptValueLp_def]
    exact (M.contractingWith_optBellmanOpLp hγ₀ hγ₁).fixedPoint_unique hfix
  exact congrArg (fun x : lp (fun _ : S ↦ ℝ) ∞ ↦ (x : S → ℝ)) heq

/-- Superharmonic verification principle for $T^*$: if $v$ is bounded above in absolute value and
$T^* v \le v$, then $V_*^{\mathcal{M}} \le v$. -/
theorem optValueFn_le_of_optBellmanOp_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {v : S → ℝ}
    (hv_bdd : BddAbove (Set.range fun s ↦ |v s|)) (hv : M.optBellmanOp γ v ≤ v) :
    M.optValueFn γ ≤ v := by
  have hle := fixedPoint_le_of_lpOp_le
    (fun x y hxy ↦ M.optBellmanOp_mono hγ₀ (lp.memℓp x) (lp.memℓp y) hxy)
    (M.contractingWith_optBellmanOpLp hγ₀ hγ₁)
    (x := ⟨v, memℓp_infty_iff_bddAbove_abs.mpr hv_bdd⟩) hv
  rw [← M.bellmanOptValueLp_def hγ₀ hγ₁, ← M.optValueFnLp_eq_bellmanOptValueLp hγ₀ hγ₁] at hle
  exact hle

/-- Subharmonic verification principle for $T^*$: if $v$ is bounded above in absolute value and
$v \le T^* v$, then $v \le V_*^{\mathcal{M}}$. -/
theorem le_optValueFn_of_le_optBellmanOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {v : S → ℝ}
    (hv_bdd : BddAbove (Set.range fun s ↦ |v s|)) (hv : v ≤ M.optBellmanOp γ v) :
    v ≤ M.optValueFn γ := by
  have hle := le_fixedPoint_of_le_lpOp
    (fun x y hxy ↦ M.optBellmanOp_mono hγ₀ (lp.memℓp x) (lp.memℓp y) hxy)
    (M.contractingWith_optBellmanOpLp hγ₀ hγ₁)
    (x := ⟨v, memℓp_infty_iff_bddAbove_abs.mpr hv_bdd⟩) hv
  rw [← M.bellmanOptValueLp_def hγ₀ hγ₁, ← M.optValueFnLp_eq_bellmanOptValueLp hγ₀ hγ₁] at hle
  exact hle

/-- Geometric value-iteration error bound in $\ell^\infty(S)$:
$\|(T^*)^{(n)} v_0 - V_*^{\mathcal{M}}\|_\infty \le
\frac{\gamma^n}{1 - \gamma} \|T^* v_0 - v_0\|_\infty$. -/
theorem norm_iterate_optBellmanOpLp_sub_optValueFnLp_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (v₀ : lp (fun _ : S ↦ ℝ) ∞) (n : ℕ) :
    ‖(M.optBellmanOpLp γ)^[n] v₀ - M.optValueFnLp hγ₀ hγ₁‖ ≤
      γ ^ n / (1 - γ) * ‖M.optBellmanOpLp γ v₀ - v₀‖ := by
  rw [M.optValueFnLp_eq_bellmanOptValueLp hγ₀ hγ₁, bellmanOptValueLp_def]
  have h := (M.contractingWith_optBellmanOpLp hγ₀ hγ₁).apriori_dist_iterate_fixedPoint_le v₀ n
  change dist ((M.optBellmanOpLp γ)^[n] v₀) _ ≤ dist v₀ _ * γ ^ n / (1 - γ) at h
  rw [dist_eq_norm, dist_comm v₀ _, dist_eq_norm] at h
  exact h.trans_eq (by ring)

/-- Any deterministic policy greedy with respect to $V_*^{\mathcal{M}}$ attains $V_*^{\mathcal{M}}$
(Puterman, Theorem 6.2.10). -/
theorem valueFn_eq_optValueFn_of_isGreedyPolicy {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {d : S → A} (hd : M.IsGreedyPolicy γ (M.optValueFn γ) d) :
    M.valueFn γ (deterministicPolicy d) = M.optValueFn γ := by
  refine M.valueFn_eq_of_policyBellmanOp_eq hγ₀ hγ₁
    (M.isAdmissiblePolicy_deterministicPolicy_iff.mpr hd.1) (M.optValueFn_memℓp hγ₀ hγ₁) ?_
  rw [hd.2, M.optBellmanOp_optValueFn hγ₀ hγ₁]

/-- The canonical deterministic greedy policy for $V_*^{\mathcal{M}}$ is optimal for `M`. -/
theorem isOptimalPolicy_greedyPolicy {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    M.IsOptimalPolicy γ (deterministicPolicy (M.greedySelector γ (M.optValueFn γ))) := by
  rw [isOptimalPolicy_iff]
  have hd := M.isGreedyPolicy_greedySelector γ (M.optValueFn γ)
  refine ⟨M.isAdmissiblePolicy_deterministicPolicy_iff.mpr hd.1, fun s ↦ ?_⟩
  exact congr_fun (M.valueFn_eq_optValueFn_of_isGreedyPolicy hγ₀ hγ₁ hd) s

/-- Existence of an optimal deterministic stationary policy for any countable-state MDP at discount
$\gamma \in [0, 1)$ (Puterman, Theorem 6.2.10). -/
theorem exists_isOptimalPolicy_deterministic {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ∃ d : S → A, M.IsOptimalPolicy γ (deterministicPolicy d) :=
  ⟨M.greedySelector γ (M.optValueFn γ), M.isOptimalPolicy_greedyPolicy hγ₀ hγ₁⟩

end BellmanOptimality

section FiniteBridgeAndWitnesses

/-- Canonical embedding of a finite-state finite-action MDP `(P, r)` into `CountableMDP S A`. -/
def ofFinite {S : Type u} {A : Type v} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (r : S → A → ℝ) : CountableMDP S A where
  admissible _ := Finset.univ
  admissible_nonempty _ := Finset.univ_nonempty
  rewardSet := Set.range (Function.uncurry r)
  rewardSet_bdd := (Set.finite_range (Function.uncurry r)).isBounded
  dyn s a _ := (P s a).map fun s' ↦ (s', r s a)
  dyn_reward_mem s a _ s' r' hne := by
    rw [← PMF.mem_support_iff, PMF.mem_support_map_iff] at hne
    obtain ⟨s₀, _, hs₀⟩ := hne
    have hr' : r' = r s a := (Prod.ext_iff.mp hs₀).2.symm
    exact hr' ▸ ⟨(s, a), rfl⟩

/-- Admissible action set of `CountableMDP.ofFinite`. -/
@[simp, grind =]
lemma admissible_ofFinite {S : Type u} {A : Type v} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (r : S → A → ℝ) (s : S) :
    (ofFinite P r).admissible s = Finset.univ := by rfl

/-- Transition PMF of `CountableMDP.ofFinite`. -/
@[simp, grind =]
lemma dyn_ofFinite {S : Type u} {A : Type v} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (r : S → A → ℝ) (s : S) (a : A)
    (ha : a ∈ (ofFinite P r).admissible s) :
    (ofFinite P r).dyn s a ha = (P s a).map fun s' ↦ (s', r s a) := by rfl

/-- Marginal state transition probability of `CountableMDP.ofFinite` equals `(P s a s').toReal`. -/
@[simp, grind =]
lemma stateTrans_ofFinite {S : Type u} {A : Type v} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (r : S → A → ℝ) (s : S) (a : A)
    (ha : a ∈ (ofFinite P r).admissible s) (s' : S) :
    (ofFinite P r).stateTrans s a ha s' = (P s a s').toReal := by
  rw [stateTrans_def, dyn_ofFinite, PMF.map_comp,
    show Prod.fst ∘ (fun s'' ↦ (s'', r s a)) = id from rfl, PMF.map_id]

/-- Expected immediate reward of `CountableMDP.ofFinite` equals `r s a`. -/
@[simp, grind =]
lemma expectedReward_ofFinite {S : Type u} {A : Type v} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (r : S → A → ℝ) (s : S) (a : A)
    (ha : a ∈ (ofFinite P r).admissible s) :
    (ofFinite P r).expectedReward s a ha = r s a := by
  classical
  rw [expectedReward_def]
  let f : S → S × ℝ := fun s' ↦ (s', r s a)
  have hf_inj : Function.Injective f := fun s₁ s₂ h ↦ (Prod.ext_iff.mp h).1
  have htsum :
      (∑' p : S × ℝ, p.2 * ((ofFinite P r).dyn s a ha p).toReal) =
        ∑ p ∈ Finset.univ.image f, p.2 * ((ofFinite P r).dyn s a ha p).toReal := by
    refine tsum_eq_sum fun p hp ↦ ?_
    have hzero : (ofFinite P r).dyn s a ha p = 0 := by
      by_contra hne
      rw [dyn_ofFinite, ← ne_eq, ← PMF.mem_support_iff, PMF.mem_support_map_iff] at hne
      obtain ⟨s', _, hs'⟩ := hne
      exact hp (Finset.mem_image.mpr ⟨s', Finset.mem_univ s', hs'⟩)
    rw [hzero, ENNReal.toReal_zero, mul_zero]
  rw [htsum, Finset.sum_image fun s₁ _ s₂ _ h ↦ hf_inj h]
  have hdyn : ∀ s' : S, (ofFinite P r).dyn s a ha (f s') = P s a s' := fun s' ↦ by
    rw [dyn_ofFinite, PMF.map_apply]
    exact (tsum_eq_single s' fun s'' hs'' ↦ by simp [f, hs''.symm]).trans (by simp [f])
  simp_rw [hdyn]
  have hsum_one : ∑ s' : S, (P s a s').toReal = 1 := by
    have h1 := (ofFinite P r).tsum_stateTrans_eq_one s a ha
    rw [tsum_fintype] at h1
    simpa only [stateTrans_ofFinite] using h1
  simp only [f, ← Finset.mul_sum, hsum_one, mul_one]

/-- Every stationary policy is admissible for `CountableMDP.ofFinite`. -/
lemma isAdmissiblePolicy_ofFinite {S : Type u} {A : Type v} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (r : S → A → ℝ) (π : S → PMF A) :
    (ofFinite P r).IsAdmissiblePolicy π :=
  (ofFinite P r).isAdmissiblePolicy_iff.mpr fun s a _ ↦ by
    rw [admissible_ofFinite]; exact Finset.mem_univ a

private def natStepMDP : CountableMDP ℕ (Fin 2) where
  admissible s := if s = 0 then {0} else Finset.univ
  admissible_nonempty s := by
    split_ifs <;> [exact Finset.singleton_nonempty 0; exact Finset.univ_nonempty]
  rewardSet := {(0 : ℝ), 1}
  rewardSet_bdd := (Set.finite_singleton (1 : ℝ) |>.insert (0 : ℝ)).isBounded
  dyn s a _ :=
    if s = 0 then PMF.pure (0, 0)
    else if a = 0 then PMF.pure (s, 0)
    else PMF.pure (s + 1, 1)
  dyn_reward_mem s a _ s' r hne := by
    split_ifs at hne <;>
      · rw [← PMF.mem_support_iff, PMF.support_pure, Set.mem_singleton_iff] at hne
        rcases Prod.ext_iff.mp hne with ⟨_, rfl⟩
        simp

private lemma bellmanActionVal_pure_eq {S : Type u} {A : Type v} (M : CountableMDP S A)
    (γ : ℝ) (v : S → ℝ) (s s' : S) (a : A) (ha : a ∈ M.admissible s) (r : ℝ)
    (hd : M.dyn s a ha = PMF.pure (s', r)) :
    M.bellmanActionVal γ v s a ha = r + γ * v s' := by
  classical
  have hexp : M.expectedReward s a ha = r := by
    rw [expectedReward_def, hd]
    exact (tsum_eq_single (s', r) fun p hp ↦ by simp [PMF.pure_apply, hp]).trans (by simp)
  have htrans : (∑' t : S, M.stateTrans s a ha t * v t) = v s' := by
    have hs : ∀ t : S, M.stateTrans s a ha t = if t = s' then 1 else 0 := fun t ↦ by
      rw [stateTrans_def, hd, PMF.pure_map, PMF.pure_apply]; split_ifs <;> simp
    simp_rw [hs]
    exact (tsum_eq_single s' fun t ht ↦ by simp [ht]).trans (by simp)
  rw [bellmanActionVal_def, hexp, htrans]

private lemma natStepMDP_bav_zero (v : ℕ → ℝ) (a : Fin 2) (ha : a ∈ natStepMDP.admissible 0) :
    natStepMDP.bellmanActionVal (1 / 2) v 0 a ha = 1 / 2 * v 0 := by
  have hd : natStepMDP.dyn 0 a ha = PMF.pure (0, 0) := by simp [natStepMDP]
  simpa using bellmanActionVal_pure_eq natStepMDP (1 / 2) v 0 0 a ha 0 hd

private lemma natStepMDP_bav_succ_zero (v : ℕ → ℝ) (n : ℕ)
    (ha : (0 : Fin 2) ∈ natStepMDP.admissible (n + 1)) :
    natStepMDP.bellmanActionVal (1 / 2) v (n + 1) 0 ha = 1 / 2 * v (n + 1) := by
  have hd : natStepMDP.dyn (n + 1) 0 ha = PMF.pure (n + 1, 0) := by simp [natStepMDP]
  simpa using bellmanActionVal_pure_eq natStepMDP (1 / 2) v (n + 1) (n + 1) 0 ha 0 hd

private lemma natStepMDP_bav_succ_one (v : ℕ → ℝ) (n : ℕ)
    (ha : (1 : Fin 2) ∈ natStepMDP.admissible (n + 1)) :
    natStepMDP.bellmanActionVal (1 / 2) v (n + 1) 1 ha = 1 + 1 / 2 * v (n + 2) := by
  have hd : natStepMDP.dyn (n + 1) 1 ha = PMF.pure (n + 2, 1) := by simp [natStepMDP]
  simpa using bellmanActionVal_pure_eq natStepMDP (1 / 2) v (n + 1) (n + 2) 1 ha 1 hd

private lemma natStepMDP_optValueFn :
    natStepMDP.optValueFn (1 / 2) = fun s : ℕ ↦ if s = 0 then (0 : ℝ) else 2 := by
  let vStar : ℕ → ℝ := fun s ↦ if s = 0 then 0 else 2
  have hv_bdd : Memℓp vStar ∞ := memℓp_infty_of_forall_abs_le (B := 2) fun s ↦ by
    dsimp [vStar]; split_ifs <;> norm_num
  have hv_fix : natStepMDP.optBellmanOp (1 / 2) vStar = vStar := by
    ext s
    rcases s with _ | n
    · refine le_antisymm ?_ ?_
      · rw [optBellmanOp_apply]
        refine Finset.sup'_le _ _ fun a _ ↦ ?_
        rw [natStepMDP_bav_zero]; simp [vStar]
      · have h0 : (0 : Fin 2) ∈ natStepMDP.admissible 0 := by simp [natStepMDP]
        have hle := natStepMDP.bellmanActionVal_le_optBellmanOp (1 / 2) vStar 0 0 h0
        rw [natStepMDP_bav_zero] at hle
        simpa [vStar] using hle
    · refine le_antisymm ?_ ?_
      · rw [optBellmanOp_apply]
        refine Finset.sup'_le _ _ fun ⟨a, ha⟩ _ ↦ ?_
        by_cases ha0 : a = 0
        · subst ha0; rw [natStepMDP_bav_succ_zero]; norm_num [vStar]
        · have ha1 : a = 1 := by omega
          subst ha1; rw [natStepMDP_bav_succ_one]; norm_num [vStar]
      · have h1 : (1 : Fin 2) ∈ natStepMDP.admissible (n + 1) := by simp [natStepMDP]
        have hle := natStepMDP.bellmanActionVal_le_optBellmanOp (1 / 2) vStar (n + 1) 1 h1
        rw [natStepMDP_bav_succ_one] at hle
        have hv1 : vStar (n + 1) = 2 := by simp [vStar]
        have hv2 : (1 : ℝ) + 1 / 2 * vStar (n + 2) = 2 := by simp [vStar]; norm_num
        rw [hv1]; rw [hv2] at hle; exact hle
  exact (natStepMDP.optValueFn_unique (by norm_num) (by norm_num) hv_bdd hv_fix).symm

/-- Nontrivial positive witness on `ℕ`: there exists a countable infinite-state MDP with
state-dependent admissible action sets, a non-constant optimal value function, and an optimal
deterministic stationary policy. -/
theorem exists_isOptimalPolicy_nat :
    ∃ (M : CountableMDP ℕ (Fin 2)) (d : ℕ → Fin 2),
      M.IsOptimalPolicy (1 / 2) (deterministicPolicy d) ∧
        M.optValueFn (1 / 2) 0 ≠ M.optValueFn (1 / 2) 1 := by
  let dStar : ℕ → Fin 2 := fun s ↦ if s = 0 then 0 else 1
  have hdStar_adm : ∀ s, dStar s ∈ natStepMDP.admissible s := fun s ↦ by
    rcases s with _ | n <;> simp [dStar, natStepMDP]
  have hgreedy : natStepMDP.IsGreedyPolicy (1 / 2) (natStepMDP.optValueFn (1 / 2)) dStar := by
    refine ⟨hdStar_adm, ?_⟩
    have hopt := natStepMDP.optBellmanOp_optValueFn (γ := 1 / 2) (by norm_num) (by norm_num)
    rw [natStepMDP_optValueFn] at hopt ⊢
    ext s
    rw [natStepMDP.policyBellmanOp_deterministicPolicy (1 / 2) hdStar_adm _ s, congr_fun hopt s]
    rcases s with _ | n
    · have h0 : dStar 0 = 0 := rfl
      rw [natStepMDP_bav_zero]; simp
    · simp only [dStar, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      rw [natStepMDP_bav_succ_one]; norm_num
  have hval :=
    natStepMDP.valueFn_eq_optValueFn_of_isGreedyPolicy (by norm_num) (by norm_num) hgreedy
  refine ⟨natStepMDP, dStar, natStepMDP.isOptimalPolicy_iff.mpr
    ⟨natStepMDP.isAdmissiblePolicy_deterministicPolicy_iff.mpr hdStar_adm,
      fun s ↦ congr_fun hval s⟩, ?_⟩
  rw [natStepMDP_optValueFn]; norm_num

/-- Nontrivial negative witness on `ℕ`: there exists a countable infinite-state MDP and an
admissible deterministic stationary policy that is not optimal. -/
theorem exists_isAdmissiblePolicy_not_isOptimalPolicy_nat :
    ∃ (M : CountableMDP ℕ (Fin 2)) (π : ℕ → PMF (Fin 2)),
      M.IsAdmissiblePolicy π ∧ ¬ M.IsOptimalPolicy (1 / 2) π := by
  let dZero : ℕ → Fin 2 := fun _ ↦ 0
  have hdZero_adm : ∀ s, dZero s ∈ natStepMDP.admissible s := fun s ↦ by
    rcases s with _ | n <;> simp [dZero, natStepMDP]
  have hπ : natStepMDP.IsAdmissiblePolicy (deterministicPolicy dZero) :=
    natStepMDP.isAdmissiblePolicy_deterministicPolicy_iff.mpr hdZero_adm
  have hfix : natStepMDP.policyBellmanOp (1 / 2) (deterministicPolicy dZero) 0 = 0 := by
    ext s
    rw [natStepMDP.policyBellmanOp_deterministicPolicy (1 / 2) hdZero_adm _ s]
    rcases s with _ | n
    · rw [natStepMDP_bav_zero]; simp
    · rw [natStepMDP_bav_succ_zero]; simp
  have hval : natStepMDP.valueFn (1 / 2) (deterministicPolicy dZero) = 0 :=
    natStepMDP.valueFn_eq_of_policyBellmanOp_eq (by norm_num) (by norm_num) hπ
      (memℓp_infty_const 0) hfix
  refine ⟨natStepMDP, deterministicPolicy dZero, hπ, ?_⟩
  rw [isOptimalPolicy_iff]; rintro ⟨_, hopt⟩
  have h1 := hopt 1
  rw [hval, natStepMDP_optValueFn] at h1
  norm_num at h1

end FiniteBridgeAndWitnesses

end CountableMDP
end ProbabilityTheory
end
