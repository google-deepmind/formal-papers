module

public import PaperLib.Probability.Decision.MarkovDecisionProcess.Basic

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Discounted Markov Decision Processes: Primal–Dual Linear Programming Duality

Occupancy-flow adjoint operator on `PiLp 1`, stationary discounted state-occupancy vectors and
policy occupancy flows, weak Bellman linear-programming duality, policy-occupancy inner-product
return identities, strong primal–dual linear-programming attainment, and uniqueness of the optimal
primal superharmonic vector under strictly positive initial weights.

## Main declarations

- `ProbabilityTheory.sum_occupancy_mul_reward_le_of_optBellmanOp_le`,
  `ProbabilityTheory.sum_policy_occupancy_mul_reward_eq`: weak Bellman linear-programming duality
  and inner-product return identity for policy occupancy flows.
- `ProbabilityTheory.occupancyAdjointOp`, `ProbabilityTheory.sum_abs_occupancyAdjointOp_sub_le`,
  `ProbabilityTheory.occupancyAdjointLp`, `ProbabilityTheory.contractingWith_occupancyAdjointLp`:
  adjoint state-occupancy operator and its $\ell_1$ contraction on `PiLp 1`.
- `ProbabilityTheory.stateOccupancy`, `ProbabilityTheory.occupancyAdjointOp_stateOccupancy`,
  `ProbabilityTheory.stateOccupancy_flow_eq`, `ProbabilityTheory.stateOccupancy_unique`,
  `ProbabilityTheory.stateOccupancy_nonneg`, `ProbabilityTheory.policyOccupancyFlow`,
  `ProbabilityTheory.isBellmanOccupancyFlow_policyOccupancyFlow`,
  `ProbabilityTheory.sum_policyOccupancyFlow_mul_reward`: stationary discounted state occupancy and
  feasible policy occupancy flows.
- `ProbabilityTheory.isGreatest_bellmanOccupancyFlow_obj`,
  `ProbabilityTheory.isLeast_bellmanSuperharmonic_obj`,
  `ProbabilityTheory.bellman_strong_lp_duality`,
  `ProbabilityTheory.eq_optValue_of_optBellmanOp_le_of_sum_eq`: primal and dual LP attainment,
  strong Bellman LP duality, and strict-weight uniqueness of `optValue`.

## References

* Jiacai Liu, Jinchi Chen, Ke Wei, *On the Linear Convergence of Policy Gradient under Hadamard
  Parameterization*, arXiv:2305.19575 (2023) (source licensed under CC BY 4.0).
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Bellman Primal–Dual Linear Programming Duality -/

section WeakDualityAndAdjoint
variable {S A : Type*} [Fintype S] [Fintype A] (P : S → A → PMF S)

private lemma sum_flow_inner_eq (γ : ℝ) (ν : S × A → ℝ) (v : S → ℝ) :
    ∑ s : S, ∑ a : A, ν (s, a) * (v s - γ * ∑ s' : S, (P s a s').toReal * v s') =
      ∑ s' : S, (∑ a : A, ν (s', a) -
        γ * ∑ s : S, ∑ a : A, ν (s, a) * (P s a s').toReal) * v s' := by
  have hsplit : ∀ s a, ν (s, a) * (v s - γ * ∑ s' : S, (P s a s').toReal * v s') =
      ν (s, a) * v s - ∑ s' : S, γ * (ν (s, a) * (P s a s').toReal) * v s' := fun s a ↦ by
    rw [mul_sub, ← mul_assoc, Finset.mul_sum]
    exact congr_arg _ (Finset.sum_congr rfl fun _ _ ↦ by ring)
  simp_rw [hsplit, Finset.sum_sub_distrib]
  have h1 : ∑ s : S, ∑ a : A, ν (s, a) * v s = ∑ s' : S, (∑ a : A, ν (s', a)) * v s' :=
    Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
  have h2 : ∑ s : S, ∑ a : A, ∑ s' : S, γ * (ν (s, a) * (P s a s').toReal) * v s' =
      ∑ s' : S, (γ * ∑ s : S, ∑ a : A, ν (s, a) * (P s a s').toReal) * v s' := by
    rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
  rw [h1, h2, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ (sub_mul _ _ _).symm

/-- Weak Bellman linear-programming duality: if $T^* v \le v$ and $\nu$ is a Bellman occupancy flow
for $\mu$, then $\sum_{s, a} \nu(s, a)\,r(s, a) \le \sum_s \mu(s)\,v(s)$. -/
theorem sum_occupancy_mul_reward_le_of_optBellmanOp_le [Nonempty A] (r : S → A → ℝ) (γ : ℝ)
    (μ : S → ℝ) {v : S → ℝ} {ν : S × A → ℝ} (hv : optBellmanOp P r γ v ≤ v)
    (hν : IsBellmanOccupancyFlow P γ μ ν) :
    ∑ s : S, ∑ a : A, ν (s, a) * r s a ≤ ∑ s : S, μ s * v s := by
  have hpt : ∀ s a, ν (s, a) * r s a ≤
      ν (s, a) * (v s - γ * ∑ s' : S, (P s a s').toReal * v s') := fun s a ↦ by
    have h1 := (optBellmanOp_le_iff P r γ v v).mp hv s a
    rw [bellmanActionVal_def] at h1
    exact mul_le_mul_of_nonneg_left (by linarith) (hν.nonneg (s, a))
  refine (Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun a _ ↦ hpt s a).trans_eq ?_
  rw [sum_flow_inner_eq P γ ν v]
  exact Finset.sum_congr rfl fun s' _ ↦ by rw [hν.flow_eq s']

/-- Policy occupancy inner-product return identity: if $\nu_\pi(s, a) = \rho_\pi(s)\,\pi(a \mid s)$
where $\rho_\pi$ satisfies the state-flow equation for $\mu$, then
$\sum_{s, a} \nu_\pi(s, a)\,r(s, a) = \sum_s \mu(s)\,v^\pi(s)$. -/
theorem sum_policy_occupancy_mul_reward_eq (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (μ : S → ℝ) (π : S → PMF A) {ρ : S → ℝ} {ν : S × A → ℝ}
    (hν : ∀ s a, ν (s, a) = ρ s * (π s a).toReal)
    (hρ : ∀ s', ρ s' - γ * ∑ s : S, ∑ a : A, ρ s * (π s a).toReal * (P s a s').toReal = μ s') :
    ∑ s : S, ∑ a : A, ν (s, a) * r s a = ∑ s : S, μ s * randPolicyValue P r hγ₀ hγ₁ π s := by
  set vπ := randPolicyValue P r hγ₀ hγ₁ π
  have hrow : ∀ s, ∑ a : A, ν (s, a) * r s a =
      ∑ a : A, ν (s, a) * (vπ s - γ * ∑ s' : S, (P s a s').toReal * vπ s') := fun s ↦ by
    have hv := congr_fun (randPolicyBellmanOp_randPolicyValue P r hγ₀ hγ₁ π) s
    rw [randPolicyBellmanOp_apply] at hv
    have hlhs : ∑ a : A, ν (s, a) * r s a = ρ s * ∑ a : A, (π s a).toReal * r s a := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by rw [hν s a, mul_assoc]
    have hrhs : ∑ a : A, ν (s, a) * (vπ s - γ * ∑ s' : S, (P s a s').toReal * vπ s') =
        ρ s * ∑ a : A, (π s a).toReal * (vπ s - γ * ∑ s' : S, (P s a s').toReal * vπ s') := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by rw [hν s a, mul_assoc]
    have hbell : ∑ a : A, (π s a).toReal * r s a =
        ∑ a : A, (π s a).toReal * (vπ s - γ * ∑ s' : S, (P s a s').toReal * vπ s') := by
      simp only [bellmanActionVal_def, mul_add, Finset.sum_add_distrib] at hv
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
      linarith
    rw [hlhs, hrhs, hbell]
  simp_rw [hrow, sum_flow_inner_eq P γ ν vπ]
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  have hsum_a : ∑ a : A, ν (s', a) = ρ s' := by
    simp_rw [hν s', ← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
  have hsum_sa : ∑ s : S, ∑ a : A, ν (s, a) * (P s a s').toReal =
      ∑ s : S, ∑ a : A, ρ s * (π s a).toReal * (P s a s').toReal :=
    Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ by rw [hν s a]
  rw [hsum_a, hsum_sa, hρ s']

/-- Adjoint state-occupancy operator
$(B_\pi \rho)(s') = \mu(s') + \gamma \sum_{s, a} \rho(s)\,\pi(a \mid s)\,P(s' \mid s, a)$. -/
def occupancyAdjointOp (γ : ℝ) (μ : S → ℝ) (π : S → PMF A) (ρ : S → ℝ) : S → ℝ :=
  fun s' ↦ μ s' + γ * ∑ s : S, ∑ a : A, ρ s * (π s a).toReal * (P s a s').toReal

/-- Definitional unfolding of `ProbabilityTheory.occupancyAdjointOp`. -/
lemma occupancyAdjointOp_def (γ : ℝ) (μ : S → ℝ) (π : S → PMF A) (ρ : S → ℝ) :
    occupancyAdjointOp P γ μ π ρ =
      fun s' ↦ μ s' + γ * ∑ s : S, ∑ a : A, ρ s * (π s a).toReal * (P s a s').toReal := (rfl)

/-- Evaluation formula for `ProbabilityTheory.occupancyAdjointOp` at a state `s'`. -/
@[simp, grind =]
lemma occupancyAdjointOp_apply (γ : ℝ) (μ : S → ℝ) (π : S → PMF A) (ρ : S → ℝ) (s' : S) :
    occupancyAdjointOp P γ μ π ρ s' =
      μ s' + γ * ∑ s : S, ∑ a : A, ρ s * (π s a).toReal * (P s a s').toReal := (rfl)

/-- For $\gamma \ge 0$ and $\mu \ge 0$, `occupancyAdjointOp` preserves pointwise nonnegativity. -/
lemma occupancyAdjointOp_nonneg {γ : ℝ} (hγ₀ : 0 ≤ γ) {μ : S → ℝ} (hμ : ∀ s, 0 ≤ μ s)
    (π : S → PMF A) {ρ : S → ℝ} (hρ : ∀ s, 0 ≤ ρ s) (s' : S) :
    0 ≤ occupancyAdjointOp P γ μ π ρ s' :=
  add_nonneg (hμ s') (mul_nonneg hγ₀ (Finset.sum_nonneg fun s _ ↦
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (mul_nonneg (hρ s) ENNReal.toReal_nonneg)
      ENNReal.toReal_nonneg))

/-- $\ell_1$-norm bound $\|B_\pi \rho_1 - B_\pi \rho_2\|_1 \le \gamma \|\rho_1 - \rho_2\|_1$. -/
theorem sum_abs_occupancyAdjointOp_sub_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (μ : S → ℝ) (π : S → PMF A)
    (ρ₁ ρ₂ : S → ℝ) :
    ∑ s' : S, |occupancyAdjointOp P γ μ π ρ₁ s' - occupancyAdjointOp P γ μ π ρ₂ s'| ≤
      γ * ∑ s : S, |ρ₁ s - ρ₂ s| := by
  have hpt : ∀ s' : S,
      |occupancyAdjointOp P γ μ π ρ₁ s' - occupancyAdjointOp P γ μ π ρ₂ s'| ≤
        γ * ∑ s : S, ∑ a : A, |ρ₁ s - ρ₂ s| * (π s a).toReal * (P s a s').toReal := fun s' ↦ by
    have hdiff : occupancyAdjointOp P γ μ π ρ₁ s' - occupancyAdjointOp P γ μ π ρ₂ s' =
        γ * ∑ s : S, ∑ a : A, (ρ₁ s - ρ₂ s) * ((π s a).toReal * (P s a s').toReal) := by
      simp only [occupancyAdjointOp_apply, add_sub_add_left_eq_sub, ← mul_sub,
        ← Finset.sum_sub_distrib]
      exact congr_arg _ (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
    rw [hdiff, abs_mul, abs_of_nonneg hγ₀]
    refine mul_le_mul_of_nonneg_left ?_ hγ₀
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun s _ ↦ Finset.abs_sum_le_sum_abs _ _).trans_eq ?_)
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    rw [abs_mul, abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg), mul_assoc]
  calc
    ∑ s' : S, |occupancyAdjointOp P γ μ π ρ₁ s' - occupancyAdjointOp P γ μ π ρ₂ s'|
      ≤ ∑ s' : S, γ * ∑ s : S, ∑ a : A,
          |ρ₁ s - ρ₂ s| * (π s a).toReal * (P s a s').toReal := Finset.sum_le_sum fun s' _ ↦ hpt s'
    _ = γ * ∑ s' : S, ∑ s : S, ∑ a : A,
          |ρ₁ s - ρ₂ s| * (π s a).toReal * (P s a s').toReal := (Finset.mul_sum _ _ _).symm
    _ = γ * ∑ s : S, |ρ₁ s - ρ₂ s| := by
        congr 1; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]

/-- Lifting of `occupancyAdjointOp` to the $\ell_1$ Banach space `PiLp 1 (fun _ : S ↦ ℝ)`. -/
def occupancyAdjointLp (γ : ℝ) (μ : S → ℝ) (π : S → PMF A)
    (x : PiLp 1 (fun _ : S ↦ ℝ)) : PiLp 1 (fun _ : S ↦ ℝ) :=
  WithLp.toLp 1 (occupancyAdjointOp P γ μ π x.ofLp)

/-- Definitional unfolding of `ProbabilityTheory.occupancyAdjointLp`. -/
lemma occupancyAdjointLp_def (γ : ℝ) (μ : S → ℝ) (π : S → PMF A) (x : PiLp 1 (fun _ : S ↦ ℝ)) :
    occupancyAdjointLp P γ μ π x = WithLp.toLp 1 (occupancyAdjointOp P γ μ π x.ofLp) := (rfl)

/-- Unwrapping `WithLp.ofLp` on `ProbabilityTheory.occupancyAdjointLp` recovers
`ProbabilityTheory.occupancyAdjointOp`. -/
@[simp, grind =]
lemma ofLp_occupancyAdjointLp (γ : ℝ) (μ : S → ℝ) (π : S → PMF A) (x : PiLp 1 (fun _ : S ↦ ℝ)) :
    (occupancyAdjointLp P γ μ π x).ofLp = occupancyAdjointOp P γ μ π x.ofLp := (rfl)

/-- For $\gamma \in [0, 1)$, `occupancyAdjointLp P γ μ π` is a $\gamma$-contraction on `PiLp 1`. -/
theorem contractingWith_occupancyAdjointLp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (μ : S → ℝ) (π : S → PMF A) :
    ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) (occupancyAdjointLp P γ μ π) := by
  refine ⟨NNReal.coe_lt_one.mp hγ₁, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  change dist (occupancyAdjointLp P γ μ π x) (occupancyAdjointLp P γ μ π y) ≤ γ * dist x y
  rw [dist_eq_norm, dist_eq_norm, PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L1]
  simpa only [PiLp.sub_apply, ofLp_occupancyAdjointLp, Real.norm_eq_abs] using
    sum_abs_occupancyAdjointOp_sub_le P hγ₀ μ π x.ofLp y.ofLp

/-- Unique stationary discounted state-occupancy vector $\rho_\pi \in \mathbb{R}^S$ solving
$B_\pi \rho_\pi = \rho_\pi$ for $\gamma \in [0, 1)$. -/
def stateOccupancy {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (μ : S → ℝ) (π : S → PMF A) : S → ℝ :=
  ((contractingWith_occupancyAdjointLp P hγ₀ hγ₁ μ π).fixedPoint
    (occupancyAdjointLp P γ μ π)).ofLp

/-- Definitional unfolding of `ProbabilityTheory.stateOccupancy`. -/
lemma stateOccupancy_def {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (μ : S → ℝ) (π : S → PMF A) :
    stateOccupancy P hγ₀ hγ₁ μ π =
      ((contractingWith_occupancyAdjointLp P hγ₀ hγ₁ μ π).fixedPoint
        (occupancyAdjointLp P γ μ π)).ofLp := (rfl)

/-- Fixed-point equation $B_\pi \rho_\pi = \rho_\pi$ for `stateOccupancy`. -/
@[simp, grind =]
theorem occupancyAdjointOp_stateOccupancy {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (μ : S → ℝ)
    (π : S → PMF A) :
    occupancyAdjointOp P γ μ π (stateOccupancy P hγ₀ hγ₁ μ π) = stateOccupancy P hγ₀ hγ₁ μ π :=
  congr_arg WithLp.ofLp (contractingWith_occupancyAdjointLp P hγ₀ hγ₁ μ π).fixedPoint_isFixedPt

/-- State-flow balance equation for `stateOccupancy`. -/
theorem stateOccupancy_flow_eq {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (μ : S → ℝ) (π : S → PMF A)
    (s' : S) :
    stateOccupancy P hγ₀ hγ₁ μ π s' -
      γ * ∑ s : S, ∑ a : A,
        stateOccupancy P hγ₀ hγ₁ μ π s * (π s a).toReal * (P s a s').toReal = μ s' := by
  have h := congr_fun (occupancyAdjointOp_stateOccupancy P hγ₀ hγ₁ μ π) s'
  rw [occupancyAdjointOp_apply] at h; linarith

/-- Uniqueness of `stateOccupancy` among fixed points of `occupancyAdjointOp`. -/
theorem stateOccupancy_unique {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (μ : S → ℝ) (π : S → PMF A)
    {ρ : S → ℝ} (hρ : occupancyAdjointOp P γ μ π ρ = ρ) : ρ = stateOccupancy P hγ₀ hγ₁ μ π := by
  have hlp : Function.IsFixedPt (occupancyAdjointLp P γ μ π) (WithLp.toLp 1 ρ) := by
    ext s; simpa only [ofLp_occupancyAdjointLp] using congr_fun hρ s
  exact congr_arg WithLp.ofLp
    ((contractingWith_occupancyAdjointLp P hγ₀ hγ₁ μ π).fixedPoint_unique hlp)

/-- When $\mu \ge 0$, the unique stationary state-occupancy vector $\rho_\pi$ is nonnegative. -/
theorem stateOccupancy_nonneg {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {μ : S → ℝ}
    (hμ : ∀ s, 0 ≤ μ s) (π : S → PMF A) (s : S) :
    0 ≤ stateOccupancy P hγ₀ hγ₁ μ π s := by
  let B := occupancyAdjointLp P γ μ π
  have hB := contractingWith_occupancyAdjointLp P hγ₀ hγ₁ μ π
  have hiter : ∀ (n : ℕ) (s' : S), 0 ≤ (B^[n] 0).ofLp s' := fun n ↦ by
    induction n with
    | zero =>
      intro s'
      simp
    | succ n ih =>
      exact fun s' ↦ Function.iterate_succ_apply' B n 0 ▸
        occupancyAdjointOp_nonneg P hγ₀ hμ π ih s'
  have htend : Filter.Tendsto (fun n ↦ (B^[n] 0).ofLp s) Filter.atTop
      (nhds (stateOccupancy P hγ₀ hγ₁ μ π s)) :=
    ((continuous_apply s).comp (PiLp.continuous_ofLp 1 (fun _ : S ↦ ℝ))).tendsto _ |>.comp
      (hB.tendsto_iterate_fixedPoint 0)
  exact ge_of_tendsto' htend fun n ↦ hiter n s

/-- Discounted state-action occupancy flow $\nu_\pi(s, a) = \rho_\pi(s)\,\pi(a \mid s)$. -/
def policyOccupancyFlow {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (μ : S → ℝ) (π : S → PMF A) :
    S × A → ℝ := fun sa ↦ stateOccupancy P hγ₀ hγ₁ μ π sa.1 * (π sa.1 sa.2).toReal

/-- Definitional unfolding of `ProbabilityTheory.policyOccupancyFlow`. -/
lemma policyOccupancyFlow_def {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (μ : S → ℝ) (π : S → PMF A) :
    policyOccupancyFlow P hγ₀ hγ₁ μ π =
      fun sa ↦ stateOccupancy P hγ₀ hγ₁ μ π sa.1 * (π sa.1 sa.2).toReal := (rfl)

/-- Evaluation formula for `ProbabilityTheory.policyOccupancyFlow` at a state-action pair `sa`. -/
@[simp, grind =] lemma policyOccupancyFlow_apply {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (μ : S → ℝ)
    (π : S → PMF A) (sa : S × A) :
    policyOccupancyFlow P hγ₀ hγ₁ μ π sa =
      stateOccupancy P hγ₀ hγ₁ μ π sa.1 * (π sa.1 sa.2).toReal := (rfl)

/-- For $\mu \ge 0$, `policyOccupancyFlow P hγ₀ hγ₁ μ π` satisfies `IsBellmanOccupancyFlow`. -/
theorem isBellmanOccupancyFlow_policyOccupancyFlow {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {μ : S → ℝ} (hμ : ∀ s, 0 ≤ μ s) (π : S → PMF A) :
    IsBellmanOccupancyFlow P γ μ (policyOccupancyFlow P hγ₀ hγ₁ μ π) := by
  rw [isBellmanOccupancyFlow_iff]
  refine ⟨fun sa ↦ mul_nonneg (stateOccupancy_nonneg P hγ₀ hγ₁ hμ π sa.1) ENNReal.toReal_nonneg,
    fun s' ↦ ?_⟩
  simp only [policyOccupancyFlow_apply, ← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
  exact stateOccupancy_flow_eq P hγ₀ hγ₁ μ π s'

/-- Inner-product return identity $\sum_{s, a} \nu_\pi(s, a)\,r(s, a) = \sum_s \mu(s)\,v^\pi(s)$. -/
theorem sum_policyOccupancyFlow_mul_reward (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (μ : S → ℝ) (π : S → PMF A) :
    ∑ s : S, ∑ a : A, policyOccupancyFlow P hγ₀ hγ₁ μ π (s, a) * r s a =
      ∑ s : S, μ s * randPolicyValue P r hγ₀ hγ₁ π s :=
  sum_policy_occupancy_mul_reward_eq P r hγ₀ hγ₁ μ π (fun _ _ ↦ rfl)
    (stateOccupancy_flow_eq P hγ₀ hγ₁ μ π)
end WeakDualityAndAdjoint

section StrongLPDuality
variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] (P : S → A → PMF S) (r : S → A → ℝ)

/-- Dual linear-programming attainment: for $\mu \ge 0$, the maximum of
$\sum_{s, a} \nu(s, a)\,r(s, a)$ over Bellman occupancy flows equals $\sum_s \mu(s)\,v^*(s)$. -/
theorem isGreatest_bellmanOccupancyFlow_obj {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {μ : S → ℝ} (hμ : ∀ s, 0 ≤ μ s) :
    IsGreatest
      ((fun ν : S × A → ℝ ↦ ∑ s : S, ∑ a : A, ν (s, a) * r s a) ''
        {ν | IsBellmanOccupancyFlow P γ μ ν})
      (∑ s : S, μ s * optValue P r hγ₀ hγ₁ s) := by
  let dStar := greedyPolicy P r γ (optValue P r hγ₀ hγ₁)
  let πStar : S → PMF A := fun s ↦ PMF.pure (dStar s)
  refine ⟨⟨policyOccupancyFlow P hγ₀ hγ₁ μ πStar,
    isBellmanOccupancyFlow_policyOccupancyFlow P hγ₀ hγ₁ hμ πStar, ?_⟩, ?_⟩
  · dsimp only
    rw [sum_policyOccupancyFlow_mul_reward P r hγ₀ hγ₁ μ πStar,
      randPolicyValue_pure P r hγ₀ hγ₁ dStar,
      policyValue_eq_optValue_of_isGreedyPolicy P r hγ₀ hγ₁
        (isGreedyPolicy_greedyPolicy P r γ (optValue P r hγ₀ hγ₁))]
  · rintro _ ⟨ν, hν, rfl⟩
    exact sum_occupancy_mul_reward_le_of_optBellmanOp_le P r γ μ
      (optBellmanOp_optValue P r hγ₀ hγ₁).le hν

/-- Primal linear-programming attainment: for $\mu \ge 0$, the minimum of $\sum_s \mu(s)\,v(s)$
over Bellman superharmonic vectors $\{v \mid T^* v \le v\}$ equals $\sum_s \mu(s)\,v^*(s)$. -/
theorem isLeast_bellmanSuperharmonic_obj {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {μ : S → ℝ} (hμ : ∀ s, 0 ≤ μ s) :
    IsLeast
      ((fun v : S → ℝ ↦ ∑ s : S, μ s * v s) '' {v | optBellmanOp P r γ v ≤ v})
      (∑ s : S, μ s * optValue P r hγ₀ hγ₁ s) := by
  refine ⟨⟨optValue P r hγ₀ hγ₁, (optBellmanOp_optValue P r hγ₀ hγ₁).le, rfl⟩, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  exact Finset.sum_le_sum fun s _ ↦
    mul_le_mul_of_nonneg_left (optValue_le_of_optBellmanOp_le P r hγ₀ hγ₁ hv s) (hμ s)

/-- Strong Bellman primal–dual linear-programming duality: both the dual occupancy-flow maximum
and the primal superharmonic minimum attain the common optimal value $\sum_s \mu(s)\,v^*(s)$. -/
theorem bellman_strong_lp_duality {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {μ : S → ℝ} (hμ : ∀ s, 0 ≤ μ s) :
    IsGreatest
        ((fun ν : S × A → ℝ ↦ ∑ s : S, ∑ a : A, ν (s, a) * r s a) ''
          {ν | IsBellmanOccupancyFlow P γ μ ν})
        (∑ s : S, μ s * optValue P r hγ₀ hγ₁ s) ∧
      IsLeast
        ((fun v : S → ℝ ↦ ∑ s : S, μ s * v s) '' {v | optBellmanOp P r γ v ≤ v})
        (∑ s : S, μ s * optValue P r hγ₀ hγ₁ s) :=
  ⟨isGreatest_bellmanOccupancyFlow_obj P r hγ₀ hγ₁ hμ,
    isLeast_bellmanSuperharmonic_obj P r hγ₀ hγ₁ hμ⟩

/-- Under strictly positive initial weights $\mu(s) > 0$, $v^*$ is the unique Bellman superharmonic
vector attaining the primal minimum $\sum_s \mu(s)\,v^*(s)$. -/
theorem eq_optValue_of_optBellmanOp_le_of_sum_eq {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {μ : S → ℝ} (hμ : ∀ s, 0 < μ s) {v : S → ℝ} (hv : optBellmanOp P r γ v ≤ v)
    (hsum : ∑ s : S, μ s * v s = ∑ s : S, μ s * optValue P r hγ₀ hγ₁ s) :
    v = optValue P r hγ₀ hγ₁ := by
  have hle := optValue_le_of_optBellmanOp_le P r hγ₀ hγ₁ hv
  have hdiff : ∑ s : S, μ s * (v s - optValue P r hγ₀ hγ₁ s) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, hsum, sub_self]
  have hnn : ∀ s ∈ (Finset.univ : Finset S), 0 ≤ μ s * (v s - optValue P r hγ₀ hγ₁ s) :=
    fun s _ ↦ mul_nonneg (hμ s).le (sub_nonneg.mpr (hle s))
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdiff
  ext s
  exact sub_eq_zero.mp ((mul_eq_zero.mp (hall s (Finset.mem_univ s))).resolve_left (hμ s).ne')
end StrongLPDuality

end ProbabilityTheory

end
end
