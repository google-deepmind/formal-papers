module

public import PaperLib.Probability.MarkovGame.Basic
public import PaperLib.Optimization.GameTheory.Kakutani

/-!
# Stationary Mixed Nash Equilibria in Discounted General-Sum Markov Games

This module establishes Fink's (1964) theorem on the existence of stationary mixed Nash equilibria
in finite-state, finite-action two-player general-sum discounted Markov games under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Unregularized discounted policy value**: `mgDiscPolicyValue`, its identification with the
   unregularized limit `τ = 0` of `mgRegPolicyValue`, its Bellman policy-evaluation equation,
   superharmonic and subharmonic comparison, Bellman uniqueness, Neumann-resolvent policy
   perturbation bound `mgDiscPolicyValue_sub_le`, and continuity `continuousOn_mgDiscPolicyValue`
   on the product of row-stochastic policy polytopes.
2. **Single-player best-response MDP Bellman operator**: fixing an opponent policy `y`, the stage
   action-value `mgBestResponseQOfVal`, Bellman maximization operator `mgBestResponseBellmanOp`,
   sup-norm contraction `contractingWith_mgBestResponseBellmanOp`, optimal best-response value
   `mgBestResponseValue`, and joint-continuity proof of `continuousOn_mgBestResponseValue`.
3. **Best-response correspondence and optimality equivalence**: optimal Q-table `mgBestResponseQ`,
   best-response policy correspondence `mgBestResponseSet`, nonemptiness via statewise argmax
   selectors, convexity, closed-graph regularity (`hasClosedGraphOn_mgBestResponseSet`) via
   continuous value functions, global policy dominance (`mgDiscPolicyValue_le_mgBestResponseValue`),
   and exact value-attainment characterization
   (`mgDiscPolicyValue_eq_mgBestResponseValue_iff_mem_mgBestResponseSet`).
4. **Fink's equilibrium existence theorem**:
   `exists_stationary_mixed_nash_discounted_markov_game`, proved by applying Kakutani's
   fixed-point theorem (`GameTheory.kakutani_fixed_point`) to the product best-response
   correspondence on row-stochastic policy matrices with possibly distinct discount factors
   `γ₁, γ₂ ∈ [0, 1)`.
5. **Non-degenerate witnesses**: a two-state two-action general-sum discounted Markov game witness
   (`exists_nontrivial_discounted_markov_game_nash`) and a discounted Matching Pennies Markov game
   showing strict necessity of mixed policies (`exists_discounted_markov_game_no_pure_nash`).

## Main declarations

* `ProbabilityTheory.mgDiscPolicyValue`, `ProbabilityTheory.mgDiscPolicyValue_eq_mgRegPolicyValue`,
  `ProbabilityTheory.mgDiscPolicyValue_bellman_eq`,
  `ProbabilityTheory.mgDiscPolicyValue_le_of_bellman_ge`,
  `ProbabilityTheory.le_mgDiscPolicyValue_of_bellman_le`,
  `ProbabilityTheory.eq_mgDiscPolicyValue_of_bellman_eq`,
  `ProbabilityTheory.mgDiscPolicyValue_sub_le`, `ProbabilityTheory.continuousOn_mgDiscPolicyValue`.
* `ProbabilityTheory.mgBestResponseQOfVal`, `ProbabilityTheory.mgBestResponseBellmanOp`,
  `ProbabilityTheory.contractingWith_mgBestResponseBellmanOp`,
  `ProbabilityTheory.mgBestResponseValue`,
  `ProbabilityTheory.mgBestResponseBellmanOp_mgBestResponseValue`,
  `ProbabilityTheory.eq_mgBestResponseValue_of_fixedPt`,
  `ProbabilityTheory.continuousOn_mgBestResponseValue`.
* `ProbabilityTheory.mgBestResponseQ`, `ProbabilityTheory.mgBestResponseSet`,
  `ProbabilityTheory.mgBestResponseSet_subset`, `ProbabilityTheory.nonempty_mgBestResponseSet`,
  `ProbabilityTheory.convex_mgBestResponseSet`,
  `ProbabilityTheory.hasClosedGraphOn_mgBestResponseSet`,
  `ProbabilityTheory.mgDiscPolicyValue_le_mgBestResponseValue`,
  `ProbabilityTheory.mgDiscPolicyValue_eq_mgBestResponseValue_iff_mem_mgBestResponseSet`.
* `ProbabilityTheory.exists_stationary_mixed_nash_discounted_markov_game`.
* `ProbabilityTheory.exists_nontrivial_discounted_markov_game_nash`,
  `ProbabilityTheory.exists_discounted_markov_game_no_pure_nash`.
-/

public section

namespace ProbabilityTheory

/-! ### 1. Unregularized discounted policy value and continuity -/

section DiscPolicyValue

open Finset Matrix Filter Topology

variable {S A B : Type*}

/-- Infinite-horizon unregularized discounted policy value
$V_\gamma^{x, y} = (1 - \gamma P_{x, y})^{-1} *_{\mathrm{v}} r_{x, y}$ for a reward kernel
$r : S \to A \to B \to \mathbb{R}$. -/
noncomputable def mgDiscPolicyValue [Fintype S] [DecidableEq S] [Fintype A] [Fintype B]
    (P : S → A → B → S → ℝ) (r : S → A → B → ℝ) (γ : ℝ) (x : Matrix S A ℝ) (y : Matrix S B ℝ) :
    S → ℝ :=
  (1 - γ • mgPolicyTransitionMatrix P x y)⁻¹ *ᵥ mgPolicyCost r x y

/-- Definitional equality for `mgDiscPolicyValue`. -/
lemma mgDiscPolicyValue_def [Fintype S] [DecidableEq S] [Fintype A] [Fintype B]
    (P : S → A → B → S → ℝ) (r : S → A → B → ℝ) (γ : ℝ) (x : Matrix S A ℝ) (y : Matrix S B ℝ) :
    mgDiscPolicyValue P r γ x y =
      (1 - γ • mgPolicyTransitionMatrix P x y)⁻¹ *ᵥ mgPolicyCost r x y := by rfl

/-- Pointwise evaluation formula for `mgDiscPolicyValue`. -/
@[simp, grind =]
lemma mgDiscPolicyValue_apply [Fintype S] [DecidableEq S] [Fintype A] [Fintype B]
    (P : S → A → B → S → ℝ) (r : S → A → B → ℝ) (γ : ℝ) (x : Matrix S A ℝ) (y : Matrix S B ℝ)
    (s : S) :
    mgDiscPolicyValue P r γ x y s =
      ((1 - γ • mgPolicyTransitionMatrix P x y)⁻¹ *ᵥ mgPolicyCost r x y) s := by rfl

/-- `mgDiscPolicyValue` coincides with the unregularized ($\tau = 0$) case of
`mgRegPolicyValue`. -/
theorem mgDiscPolicyValue_eq_mgRegPolicyValue [Fintype S] [DecidableEq S] [Fintype A] [Fintype B]
    (P : S → A → B → S → ℝ) (r : S → A → B → ℝ) (γ : ℝ) (x : Matrix S A ℝ) (y : Matrix S B ℝ) :
    mgDiscPolicyValue P r γ x y =
      mgRegPolicyValue P r (fun _ ↦ 0) (fun _ ↦ 0) γ 0 x y := by
  rw [mgDiscPolicyValue_def, mgRegPolicyValue_def, zero_smul, add_zero]

/-- Bellman policy evaluation equation for `mgDiscPolicyValue` when $0 \le \gamma < 1$ and $x, y$
are row-stochastic. -/
theorem mgDiscPolicyValue_bellman_eq [Fintype S] [DecidableEq S] [Fintype A] [Fintype B]
    {P : S → A → B → S → ℝ} (hP : IsMarkovGameKernel P) (r : S → A → B → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {x : Matrix S A ℝ} {y : Matrix S B ℝ}
    (hx : IsStochasticMatrix x) (hy : IsStochasticMatrix y) (s : S) :
    mgDiscPolicyValue P r γ x y s = mgPolicyCost r x y s +
      γ * ∑ s', mgPolicyTransitionMatrix P x y s s' * mgDiscPolicyValue P r γ x y s' := by
  rw [mgDiscPolicyValue_eq_mgRegPolicyValue]
  simpa using mgRegPolicyValue_bellman_eq hP r (fun _ ↦ 0) (fun _ ↦ 0) hγ₀ hγ₁ 0 hx hy s

private lemma mgDiscPolicyValue_sub_vec_eq [Fintype S] [DecidableEq S] [Fintype A] [Fintype B]
    {P : S → A → B → S → ℝ} (hP : IsMarkovGameKernel P) (r : S → A → B → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {x : Matrix S A ℝ} {y : Matrix S B ℝ}
    (hx : IsStochasticMatrix x) (hy : IsStochasticMatrix y) (v : S → ℝ) :
    mgDiscPolicyValue P r γ x y - v =
      (1 - γ • mgPolicyTransitionMatrix P x y)⁻¹ *ᵥ
        (mgPolicyCost r x y + γ • (mgPolicyTransitionMatrix P x y *ᵥ v) - v) := by
  let M := mgPolicyTransitionMatrix P x y
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp
    (isUnit_one_sub_smul_of_isStochasticMatrix
      (isStochasticMatrix_mgPolicyTransitionMatrix hP hx hy) hγ₀ hγ₁)
  have hv : (1 - γ • M)⁻¹ *ᵥ ((1 - γ • M) *ᵥ v) = v := by
    rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, one_mulVec]
  have hsub : mgPolicyCost r x y + γ • (M *ᵥ v) - v =
      mgPolicyCost r x y - (1 - γ • M) *ᵥ v := by
    ext s; simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; ring
  rw [hsub, mulVec_sub, hv, mgDiscPolicyValue_def]

/-- Superharmonic comparison principle: any vector $v$ satisfying $r_{x, y} + \gamma P_{x, y} v
\le v$ pointwise bounds $V_\gamma^{x, y}$ from above. -/
theorem mgDiscPolicyValue_le_of_bellman_ge [Fintype S] [DecidableEq S] [Fintype A] [Fintype B]
    {P : S → A → B → S → ℝ} (hP : IsMarkovGameKernel P) (r : S → A → B → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {x : Matrix S A ℝ} {y : Matrix S B ℝ}
    (hx : IsStochasticMatrix x) (hy : IsStochasticMatrix y) {v : S → ℝ}
    (hv : ∀ s, mgPolicyCost r x y s +
      γ * ∑ s', mgPolicyTransitionMatrix P x y s s' * v s' ≤ v s) (s : S) :
    mgDiscPolicyValue P r γ x y s ≤ v s := by
  have hM := isStochasticMatrix_mgPolicyTransitionMatrix hP hx hy
  have hle : mgPolicyCost r x y + γ • (mgPolicyTransitionMatrix P x y *ᵥ v) - v ≤ 0 := fun s' ↦ by
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct,
      Pi.zero_apply, sub_nonpos]
    exact hv s'
  have hmono := one_sub_smul_inv_mulVec_mono hM hγ₀ hγ₁ hle s
  have hdiff := congr_fun (mgDiscPolicyValue_sub_vec_eq hP r hγ₀ hγ₁ hx hy v) s
  rw [mulVec_zero, Pi.zero_apply] at hmono
  rw [Pi.sub_apply] at hdiff
  linarith

/-- Subharmonic comparison principle: any vector $v$ satisfying $v \le r_{x, y} + \gamma P_{x, y} v$
pointwise bounds $V_\gamma^{x, y}$ from below. -/
theorem le_mgDiscPolicyValue_of_bellman_le [Fintype S] [DecidableEq S] [Fintype A] [Fintype B]
    {P : S → A → B → S → ℝ} (hP : IsMarkovGameKernel P) (r : S → A → B → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {x : Matrix S A ℝ} {y : Matrix S B ℝ}
    (hx : IsStochasticMatrix x) (hy : IsStochasticMatrix y) {v : S → ℝ}
    (hv : ∀ s, v s ≤ mgPolicyCost r x y s +
      γ * ∑ s', mgPolicyTransitionMatrix P x y s s' * v s') (s : S) :
    v s ≤ mgDiscPolicyValue P r γ x y s := by
  have hM := isStochasticMatrix_mgPolicyTransitionMatrix hP hx hy
  have hge : ∀ s', 0 ≤ (mgPolicyCost r x y + γ • (mgPolicyTransitionMatrix P x y *ᵥ v) - v) s' :=
    fun s' ↦ by
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct,
        sub_nonneg]
      exact hv s'
  have hnn := one_sub_smul_inv_mulVec_nonneg hM hγ₀ hγ₁ hge s
  have hdiff := congr_fun (mgDiscPolicyValue_sub_vec_eq hP r hγ₀ hγ₁ hx hy v) s
  rw [Pi.sub_apply] at hdiff
  linarith

/-- Uniqueness of solutions to the discounted Bellman policy evaluation equation. -/
theorem eq_mgDiscPolicyValue_of_bellman_eq [Fintype S] [DecidableEq S] [Fintype A] [Fintype B]
    {P : S → A → B → S → ℝ} (hP : IsMarkovGameKernel P) (r : S → A → B → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {x : Matrix S A ℝ} {y : Matrix S B ℝ}
    (hx : IsStochasticMatrix x) (hy : IsStochasticMatrix y) {v : S → ℝ}
    (hv : ∀ s, mgPolicyCost r x y s +
      γ * ∑ s', mgPolicyTransitionMatrix P x y s s' * v s' = v s) :
    v = mgDiscPolicyValue P r γ x y := by
  ext s
  exact le_antisymm
    (le_mgDiscPolicyValue_of_bellman_le hP r hγ₀ hγ₁ hx hy (fun s' ↦ (hv s').symm.le) s)
    (mgDiscPolicyValue_le_of_bellman_ge hP r hγ₀ hγ₁ hx hy (fun s' ↦ (hv s').le) s)

/-- Neumann-resolvent policy value perturbation bound between row-stochastic policy pairs
$(x, y)$ and $(x', y')$. -/
theorem mgDiscPolicyValue_sub_le [Fintype S] [DecidableEq S] [Fintype A] [Fintype B]
    {P : S → A → B → S → ℝ} (hP : IsMarkovGameKernel P) (r : S → A → B → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {x x' : Matrix S A ℝ} {y y' : Matrix S B ℝ}
    (hx : IsStochasticMatrix x) (hy : IsStochasticMatrix y)
    (hx' : IsStochasticMatrix x') (hy' : IsStochasticMatrix y') :
    ‖mgDiscPolicyValue P r γ x' y' - mgDiscPolicyValue P r γ x y‖ ≤
      ‖(mgPolicyCost r x' y' - mgPolicyCost r x y) +
        γ • ((mgPolicyTransitionMatrix P x' y' - mgPolicyTransitionMatrix P x y) *ᵥ
          mgDiscPolicyValue P r γ x y)‖ / (1 - γ) := by
  let v := mgDiscPolicyValue P r γ x y
  have hres : mgPolicyCost r x' y' + γ • (mgPolicyTransitionMatrix P x' y' *ᵥ v) - v =
      (mgPolicyCost r x' y' - mgPolicyCost r x y) +
        γ • ((mgPolicyTransitionMatrix P x' y' - mgPolicyTransitionMatrix P x y) *ᵥ v) := by
    ext s
    have hb := mgDiscPolicyValue_bellman_eq hP r hγ₀ hγ₁ hx hy s
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.sub_mulVec,
      mulVec, dotProduct]
    linarith
  have hdiff := mgDiscPolicyValue_sub_vec_eq hP r hγ₀ hγ₁ hx' hy' v
  rw [hres] at hdiff
  rw [hdiff]
  exact norm_one_sub_smul_inv_mulVec_le
    (isStochasticMatrix_mgPolicyTransitionMatrix hP hx' hy') hγ₀ hγ₁ _

/-- Joint continuity of $(x, y) \mapsto V_\gamma^{x, y}$ on the product of row-stochastic
stationary policy sets when $P$ is a Markov game kernel and $0 \le \gamma < 1$. -/
theorem continuousOn_mgDiscPolicyValue [Fintype S] [DecidableEq S] [Fintype A] [Fintype B]
    {P : S → A → B → S → ℝ} (hP : IsMarkovGameKernel P) (r : S → A → B → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ContinuousOn
      (fun xy : (S → A → ℝ) × (S → B → ℝ) ↦
        mgDiscPolicyValue P r γ (Matrix.of xy.1) (Matrix.of xy.2))
      ({x : S → A → ℝ | IsStochasticMatrix (Matrix.of x)} ×ˢ
        {y : S → B → ℝ | IsStochasticMatrix (Matrix.of y)}) := by
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let v := mgDiscPolicyValue P r γ (Matrix.of x) (Matrix.of y)
  let g : (S → A → ℝ) × (S → B → ℝ) → (S → ℝ) := fun xy ↦
    (mgPolicyCost r (Matrix.of xy.1) (Matrix.of xy.2) -
      mgPolicyCost r (Matrix.of x) (Matrix.of y)) +
      γ • ((mgPolicyTransitionMatrix P (Matrix.of xy.1) (Matrix.of xy.2) -
        mgPolicyTransitionMatrix P (Matrix.of x) (Matrix.of y)) *ᵥ v)
  have hg_cont : Continuous g := by
    refine continuous_pi fun s ↦ ?_
    simp only [g, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.sub_mulVec,
      mulVec, dotProduct, mgPolicyCost_apply, mgPolicyTransitionMatrix_apply, Matrix.of_apply]
    fun_prop
  have hg_zero : g (x, y) = 0 := by simp [g]
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hg_cont.continuousAt (ε * (1 - γ))
    (mul_pos hε h1γ)
  refine ⟨δ, hδ_pos, fun xy hxy hdist ↦ ?_⟩
  have hbound := mgDiscPolicyValue_sub_le hP r hγ₀ hγ₁ hx hy hxy.1 hxy.2
  have hnorm_lt : ‖g xy‖ < ε * (1 - γ) := by
    simpa [g, hg_zero, dist_eq_norm] using hδ hdist
  rw [dist_eq_norm]
  exact hbound.trans_lt ((div_lt_iff₀ h1γ).mpr hnorm_lt)

end DiscPolicyValue

/-! ### 2. Single-player best-response MDP Bellman operator and continuity -/

section BestResponseMDP

open Finset Matrix Filter Topology

variable {S A B : Type*}

/-- Stage action-value $(Q_{\mathrm{BR}}(y, v))(s, a) = \sum_b y(s, b) \bigl(r(s, a, b) + \gamma
\sum_{s'} P(s, a, b, s')\,v(s')\bigr)$ for player 1 facing fixed opponent policy $y$. -/
def mgBestResponseQOfVal [Fintype S] [Fintype B] (P : S → A → B → S → ℝ) (r : S → A → B → ℝ)
    (γ : ℝ) (y : Matrix S B ℝ) (v : S → ℝ) (s : S) (a : A) : ℝ :=
  ∑ b, y s b * (r s a b + γ * ∑ s', P s a b s' * v s')

/-- Definitional equality for `mgBestResponseQOfVal`. -/
lemma mgBestResponseQOfVal_def [Fintype S] [Fintype B] (P : S → A → B → S → ℝ)
    (r : S → A → B → ℝ) (γ : ℝ) (y : Matrix S B ℝ) (v : S → ℝ) :
    mgBestResponseQOfVal P r γ y v =
      fun s a ↦ ∑ b, y s b * (r s a b + γ * ∑ s', P s a b s' * v s') := by rfl

/-- Pointwise evaluation formula for `mgBestResponseQOfVal`. -/
@[simp, grind =]
lemma mgBestResponseQOfVal_apply [Fintype S] [Fintype B] (P : S → A → B → S → ℝ)
    (r : S → A → B → ℝ) (γ : ℝ) (y : Matrix S B ℝ) (v : S → ℝ) (s : S) (a : A) :
    mgBestResponseQOfVal P r γ y v s a =
      ∑ b, y s b * (r s a b + γ * ∑ s', P s a b s' * v s') := by rfl

/-- Single-player best-response Bellman maximization operator against fixed opponent policy $y$. -/
def mgBestResponseBellmanOp [Fintype S] [Fintype A] [Nonempty A] [Fintype B]
    (P : S → A → B → S → ℝ) (r : S → A → B → ℝ) (γ : ℝ) (y : Matrix S B ℝ)
    (v : S → ℝ) (s : S) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (mgBestResponseQOfVal P r γ y v s)

/-- Definitional equality for `mgBestResponseBellmanOp`. -/
lemma mgBestResponseBellmanOp_def [Fintype S] [Fintype A] [Nonempty A] [Fintype B]
    (P : S → A → B → S → ℝ) (r : S → A → B → ℝ) (γ : ℝ) (y : Matrix S B ℝ) (v : S → ℝ) :
    mgBestResponseBellmanOp P r γ y v =
      fun s ↦ Finset.univ.sup' Finset.univ_nonempty (mgBestResponseQOfVal P r γ y v s) := by rfl

/-- Pointwise evaluation formula for `mgBestResponseBellmanOp`. -/
@[simp, grind =]
lemma mgBestResponseBellmanOp_apply [Fintype S] [Fintype A] [Nonempty A] [Fintype B]
    (P : S → A → B → S → ℝ) (r : S → A → B → ℝ) (γ : ℝ) (y : Matrix S B ℝ)
    (v : S → ℝ) (s : S) :
    mgBestResponseBellmanOp P r γ y v s =
      Finset.univ.sup' Finset.univ_nonempty (mgBestResponseQOfVal P r γ y v s) := by rfl

private lemma dist_sup'_le {X : Type*} [Fintype X] [Nonempty X] {g₁ g₂ : X → ℝ} {C : ℝ}
    (h : ∀ x, dist (g₁ x) (g₂ x) ≤ C) :
    dist (Finset.univ.sup' Finset.univ_nonempty g₁)
      (Finset.univ.sup' Finset.univ_nonempty g₂) ≤ C := by
  have hsub : ∀ u₁ u₂ : X → ℝ, (∀ x, u₁ x - u₂ x ≤ C) →
      Finset.univ.sup' Finset.univ_nonempty u₁ -
        Finset.univ.sup' Finset.univ_nonempty u₂ ≤ C := fun u₁ u₂ hu ↦ by
    suffices Finset.univ.sup' Finset.univ_nonempty u₁ ≤
        Finset.univ.sup' Finset.univ_nonempty u₂ + C by linarith
    exact (Finset.sup'_le_iff _ _).mpr fun x _ ↦ by linarith [Finset.le_sup' u₂ (mem_univ x), hu x]
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨hsub g₁ g₂ fun x ↦ (abs_sub_le_iff.mp (Real.dist_eq (g₁ x) (g₂ x) ▸ h x)).1,
    hsub g₂ g₁ fun x ↦ (abs_sub_le_iff.mp (Real.dist_eq (g₁ x) (g₂ x) ▸ h x)).2⟩

/-- Contraction property of `mgBestResponseBellmanOp P r γ y` with factor $\gamma$ when $P$ is a
Markov game kernel, $y$ is row-stochastic, and $0 \le \gamma < 1$. -/
theorem contractingWith_mgBestResponseBellmanOp [Fintype S] [Fintype A] [Nonempty A] [Fintype B]
    {P : S → A → B → S → ℝ} (hP : IsMarkovGameKernel P) (r : S → A → B → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {y : Matrix S B ℝ} (hy : IsStochasticMatrix y) :
    ContractingWith ⟨γ, hγ₀⟩ (mgBestResponseBellmanOp P r γ y) := by
  refine ⟨by exact_mod_cast hγ₁, LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ ?_⟩
  refine (dist_pi_le_iff (mul_nonneg hγ₀ dist_nonneg)).mpr fun s ↦ dist_sup'_le fun a ↦ ?_
  rw [Real.dist_eq, mgBestResponseQOfVal_apply, mgBestResponseQOfVal_apply, ← sum_sub_distrib]
  have hdiff : ∑ b, (y s b * (r s a b + γ * ∑ s', P s a b s' * v₁ s') -
      y s b * (r s a b + γ * ∑ s', P s a b s' * v₂ s')) =
      ∑ b, y s b * (γ * ∑ s', P s a b s' * (v₁ s' - v₂ s')) := by
    refine sum_congr rfl fun b _ ↦ ?_
    rw [← mul_sub, add_sub_add_left_eq_sub, ← mul_sub, ← sum_sub_distrib]
    congr 2; exact sum_congr rfl fun s' _ ↦ by ring
  rw [hdiff]
  calc
    |∑ b, y s b * (γ * ∑ s', P s a b s' * (v₁ s' - v₂ s'))|
        ≤ ∑ b, y s b * (γ * ∑ s', P s a b s' * |v₁ s' - v₂ s'|) :=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ ↦ by
        rw [abs_mul, abs_of_nonneg (hy.nonneg s b), abs_mul, abs_of_nonneg hγ₀]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hγ₀) (hy.nonneg s b)
        exact (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun s' _ ↦ by
          rw [abs_mul, abs_of_nonneg (hP.nonneg s a b s')]))
    _ ≤ ∑ b, y s b * (γ * ∑ s', P s a b s' * dist v₁ v₂) :=
      sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left
          (Real.dist_eq (v₁ s') (v₂ s') ▸ dist_le_pi_dist v₁ v₂ s')
          (hP.nonneg s a b s')) hγ₀) (hy.nonneg s b)
    _ = γ * dist v₁ v₂ := by
      have hinner : ∀ b, ∑ s', P s a b s' * dist v₁ v₂ = dist v₁ v₂ := fun b ↦ by
        rw [← sum_mul, hP.sum_eq_one s a b, one_mul]
      simp_rw [hinner, ← sum_mul, hy.row_sum s, one_mul]

/-- Optimal best-response discounted value vector $v^*(y) \in \mathbb{R}^S$ against opponent
policy $y$, defined via the Banach fixed point of `mgBestResponseBellmanOp` in the contractive
regime (and `0` otherwise). -/
noncomputable def mgBestResponseValue [Fintype S] [Fintype A] [Nonempty A] [Fintype B]
    (P : S → A → B → S → ℝ) (r : S → A → B → ℝ) (γ : ℝ) (y : Matrix S B ℝ) : S → ℝ := by
  classical
  exact if h : IsMarkovGameKernel P ∧ IsStochasticMatrix y ∧ 0 ≤ γ ∧ γ < 1 then
    (contractingWith_mgBestResponseBellmanOp h.1 r h.2.2.1 h.2.2.2 h.2.1).fixedPoint
      (mgBestResponseBellmanOp P r γ y)
  else 0

/-- Characterization of `mgBestResponseValue` as the Banach fixed point in the contractive
regime. -/
lemma mgBestResponseValue_eq_fixedPoint [Fintype S] [Fintype A] [Nonempty A] [Fintype B]
    {P : S → A → B → S → ℝ} (hP : IsMarkovGameKernel P) (r : S → A → B → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {y : Matrix S B ℝ} (hy : IsStochasticMatrix y) :
    mgBestResponseValue P r γ y =
      (contractingWith_mgBestResponseBellmanOp hP r hγ₀ hγ₁ hy).fixedPoint
        (mgBestResponseBellmanOp P r γ y) :=
  dite_eq_left ⟨hP, hy, hγ₀, hγ₁⟩

/-- Outside the contractive Markov game regime, `mgBestResponseValue` evaluates to `0`. -/
lemma mgBestResponseValue_of_not [Fintype S] [Fintype A] [Nonempty A] [Fintype B]
    (P : S → A → B → S → ℝ) (r : S → A → B → ℝ) (γ : ℝ) (y : Matrix S B ℝ)
    (h : ¬ (IsMarkovGameKernel P ∧ IsStochasticMatrix y ∧ 0 ≤ γ ∧ γ < 1)) :
    mgBestResponseValue P r γ y = 0 :=
  dite_eq_right h

/-- Fixed-point equation $T_y v^*(y) = v^*(y)$ for the best-response Bellman operator. -/
theorem mgBestResponseBellmanOp_mgBestResponseValue [Fintype S] [Fintype A] [Nonempty A]
    [Fintype B] {P : S → A → B → S → ℝ} (hP : IsMarkovGameKernel P) (r : S → A → B → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {y : Matrix S B ℝ} (hy : IsStochasticMatrix y) :
    mgBestResponseBellmanOp P r γ y (mgBestResponseValue P r γ y) =
      mgBestResponseValue P r γ y := by
  rw [mgBestResponseValue_eq_fixedPoint hP r hγ₀ hγ₁ hy]
  exact (contractingWith_mgBestResponseBellmanOp hP r hγ₀ hγ₁ hy).fixedPoint_isFixedPt

/-- Uniqueness of the fixed point of `mgBestResponseBellmanOp`. -/
theorem eq_mgBestResponseValue_of_fixedPt [Fintype S] [Fintype A] [Nonempty A] [Fintype B]
    {P : S → A → B → S → ℝ} (hP : IsMarkovGameKernel P) (r : S → A → B → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {y : Matrix S B ℝ} (hy : IsStochasticMatrix y)
    {v : S → ℝ} (hv : mgBestResponseBellmanOp P r γ y v = v) :
    v = mgBestResponseValue P r γ y := by
  rw [mgBestResponseValue_eq_fixedPoint hP r hγ₀ hγ₁ hy]
  exact (contractingWith_mgBestResponseBellmanOp hP r hγ₀ hγ₁ hy).fixedPoint_unique hv

/-- Continuity of $y \mapsto v^*(y)$ on the compact polytope of row-stochastic opponent
policies. -/
theorem continuousOn_mgBestResponseValue [Fintype S] [Fintype A] [Nonempty A] [Fintype B]
    {P : S → A → B → S → ℝ} (hP : IsMarkovGameKernel P) (r : S → A → B → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ContinuousOn (fun y : S → B → ℝ ↦ mgBestResponseValue P r γ (Matrix.of y))
      {y : S → B → ℝ | IsStochasticMatrix (Matrix.of y)} := by
  intro y hy
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let v := mgBestResponseValue P r γ (Matrix.of y)
  have hv_fp : mgBestResponseBellmanOp P r γ (Matrix.of y) v = v :=
    mgBestResponseBellmanOp_mgBestResponseValue hP r hγ₀ hγ₁ hy
  let F : (S → B → ℝ) → (S → ℝ) := fun y' ↦ mgBestResponseBellmanOp P r γ (Matrix.of y') v
  have hF_cont : Continuous F := by
    refine continuous_pi fun s ↦ ?_
    change Continuous (fun y' : S → B → ℝ ↦
      Finset.univ.sup' Finset.univ_nonempty
        (fun a ↦ mgBestResponseQOfVal P r γ (Matrix.of y') v s a))
    have hq_cont : ∀ a : A, Continuous (fun y' : S → B → ℝ ↦
        mgBestResponseQOfVal P r γ (Matrix.of y') v s a) := fun a ↦ by
      simp only [mgBestResponseQOfVal_apply, Matrix.of_apply]
      fun_prop
    rw [Metric.continuous_iff]
    intro y₀ η hη
    choose δs hδs_pos hδs using
      fun a : A ↦ Metric.continuous_iff.mp (hq_cont a) y₀ (η / 2) (half_pos hη)
    refine ⟨Finset.univ.inf' Finset.univ_nonempty δs, ?_, fun y' hy' ↦ ?_⟩
    · exact (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun a _ ↦ hδs_pos a
    · exact (dist_sup'_le fun a ↦
        (hδs a y' (hy'.trans_le (Finset.inf'_le _ (mem_univ a)))).le).trans_lt (half_lt_self hη)
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hF_cont.continuousAt (ε * (1 - γ))
    (mul_pos hε h1γ)
  refine ⟨δ, hδ_pos, fun y' hy' hdist ↦ ?_⟩
  let v' := mgBestResponseValue P r γ (Matrix.of y')
  have hv'_fp : mgBestResponseBellmanOp P r γ (Matrix.of y') v' = v' :=
    mgBestResponseBellmanOp_mgBestResponseValue hP r hγ₀ hγ₁ hy'
  have hcontr : dist (mgBestResponseBellmanOp P r γ (Matrix.of y') v')
      (mgBestResponseBellmanOp P r γ (Matrix.of y') v) ≤ γ * dist v' v :=
    (contractingWith_mgBestResponseBellmanOp hP r hγ₀ hγ₁ hy').2.dist_le_mul v' v
  have htri : dist v' v ≤ dist (F y') (F y) + γ * dist v' v := by
    calc
      dist v' v = dist (mgBestResponseBellmanOp P r γ (Matrix.of y') v')
          (mgBestResponseBellmanOp P r γ (Matrix.of y) v) := by rw [hv'_fp, hv_fp]
      _ ≤ dist (mgBestResponseBellmanOp P r γ (Matrix.of y') v')
            (mgBestResponseBellmanOp P r γ (Matrix.of y') v) +
          dist (mgBestResponseBellmanOp P r γ (Matrix.of y') v)
            (mgBestResponseBellmanOp P r γ (Matrix.of y) v) :=
        dist_triangle _ _ _
      _ ≤ dist (F y') (F y) + γ * dist v' v := by
        rw [add_comm]
        exact add_le_add_right hcontr _
  have hFy_lt : dist (F y') (F y) < ε * (1 - γ) := hδ hdist
  have hmul : (1 - γ) * dist v' v < ε * (1 - γ) := by linarith
  exact (lt_div_iff₀ h1γ).mpr (by simpa [mul_comm] using hmul) |>.trans_eq (by
    rw [mul_div_cancel_right₀ _ h1γ.ne'])

end BestResponseMDP

/-! ### 3. Best-response Q-table, correspondence regularity, and optimality equivalence -/

section BestResponseCorrespondence

open Finset Matrix Filter Set Topology

variable {S A B : Type*}

/-- Optimal best-response stage Q-table
$Q^*(y)(s, a) = \sum_b y(s, b)\bigl(r(s, a, b) + \gamma \sum_{s'} P(s, a, b, s')\,v^*(y)(s')\bigr)$
against opponent policy $y$. -/
noncomputable def mgBestResponseQ [Fintype S] [Fintype A] [Nonempty A] [Fintype B]
    (P : S → A → B → S → ℝ) (r : S → A → B → ℝ) (γ : ℝ) (y : Matrix S B ℝ)
    (s : S) (a : A) : ℝ :=
  mgBestResponseQOfVal P r γ y (mgBestResponseValue P r γ y) s a

/-- Definitional equality for `mgBestResponseQ`. -/
lemma mgBestResponseQ_def [Fintype S] [Fintype A] [Nonempty A] [Fintype B]
    (P : S → A → B → S → ℝ) (r : S → A → B → ℝ) (γ : ℝ) (y : Matrix S B ℝ) :
    mgBestResponseQ P r γ y =
      mgBestResponseQOfVal P r γ y (mgBestResponseValue P r γ y) := by rfl

/-- Pointwise evaluation formula for `mgBestResponseQ`. -/
@[simp, grind =]
lemma mgBestResponseQ_apply [Fintype S] [Fintype A] [Nonempty A] [Fintype B]
    (P : S → A → B → S → ℝ) (r : S → A → B → ℝ) (γ : ℝ) (y : Matrix S B ℝ)
    (s : S) (a : A) :
    mgBestResponseQ P r γ y s a =
      ∑ b, y s b * (r s a b + γ * ∑ s', P s a b s' * mgBestResponseValue P r γ y s') := by
  simp only [mgBestResponseQ, mgBestResponseQOfVal_apply]

/-- Best-response correspondence $\mathrm{BR}_1(y)$ consisting of all row-stochastic policies $x$
maximizing the optimal action-value $a \mapsto Q^*(y)(s, a)$ at every state $s \in S$. -/
def mgBestResponseSet [Fintype S] [Fintype A] [Nonempty A] [Fintype B]
    (P : S → A → B → S → ℝ) (r : S → A → B → ℝ) (γ : ℝ) (y : Matrix S B ℝ) :
    Set (S → A → ℝ) :=
  {x | IsStochasticMatrix (Matrix.of x) ∧
    ∀ s a, mgBestResponseQ P r γ y s a ≤ ∑ a', x s a' * mgBestResponseQ P r γ y s a'}

/-- Definitional equality for `mgBestResponseSet`. -/
lemma mgBestResponseSet_def [Fintype S] [Fintype A] [Nonempty A] [Fintype B]
    (P : S → A → B → S → ℝ) (r : S → A → B → ℝ) (γ : ℝ) (y : Matrix S B ℝ) :
    mgBestResponseSet P r γ y =
      {x | IsStochasticMatrix (Matrix.of x) ∧
        ∀ s a, mgBestResponseQ P r γ y s a ≤ ∑ a', x s a' * mgBestResponseQ P r γ y s a'} := by
  rfl

/-- Membership characterization for `mgBestResponseSet`. -/
lemma mem_mgBestResponseSet_iff [Fintype S] [Fintype A] [Nonempty A] [Fintype B]
    {P : S → A → B → S → ℝ} {r : S → A → B → ℝ} {γ : ℝ} {y : Matrix S B ℝ}
    {x : S → A → ℝ} :
    x ∈ mgBestResponseSet P r γ y ↔
      IsStochasticMatrix (Matrix.of x) ∧
        ∀ s a, mgBestResponseQ P r γ y s a ≤ ∑ a', x s a' * mgBestResponseQ P r γ y s a' := by
  rfl

/-- Every best-response policy belongs to the set of row-stochastic policy matrices. -/
theorem mgBestResponseSet_subset [Fintype S] [Fintype A] [Nonempty A] [Fintype B]
    (P : S → A → B → S → ℝ) (r : S → A → B → ℝ) (γ : ℝ) (y : Matrix S B ℝ) :
    mgBestResponseSet P r γ y ⊆ {x : S → A → ℝ | IsStochasticMatrix (Matrix.of x)} :=
  fun _ hx ↦ hx.1

/-- Nonemptiness of `mgBestResponseSet P r γ y` via statewise pure best-response selection. -/
theorem nonempty_mgBestResponseSet [Fintype S] [Fintype A] [Nonempty A] [Fintype B]
    (P : S → A → B → S → ℝ) (r : S → A → B → ℝ) (γ : ℝ) (y : Matrix S B ℝ) :
    (mgBestResponseSet P r γ y).Nonempty := by
  classical
  have hmax : ∀ s : S, ∃ a₀ : A, ∀ a : A,
      mgBestResponseQ P r γ y s a ≤ mgBestResponseQ P r γ y s a₀ := fun s ↦ by
    obtain ⟨a₀, _, ha₀⟩ := Finset.exists_max_image Finset.univ (mgBestResponseQ P r γ y s)
      Finset.univ_nonempty
    exact ⟨a₀, fun a ↦ ha₀ a (mem_univ a)⟩
  choose d hd using hmax
  refine ⟨fun s a' ↦ if d s = a' then 1 else 0, ?_⟩
  rw [mem_mgBestResponseSet_iff]
  refine ⟨(isStochasticMatrix_iff _).mpr ⟨fun _ _ ↦ by
    dsimp only [Matrix.of_apply]; split_ifs <;> norm_num, fun s ↦ by simp⟩, fun s a ↦ ?_⟩
  rw [Finset.sum_eq_single (d s)]
  · simp only [↓reduceIte, one_mul, hd s a]
  · intro a' _ ha'
    simp [ha'.symm]
  · intro ha; exact False.elim (ha (mem_univ (d s)))

/-- Convexity of `mgBestResponseSet P r γ y`. -/
theorem convex_mgBestResponseSet [Fintype S] [Fintype A] [Nonempty A] [Fintype B]
    (P : S → A → B → S → ℝ) (r : S → A → B → ℝ) (γ : ℝ) (y : Matrix S B ℝ) :
    Convex ℝ (mgBestResponseSet P r γ y) := by
  rintro x₁ hx₁ x₂ hx₂ c₁ c₂ hc₁ hc₂ hsum
  rw [mem_mgBestResponseSet_iff] at hx₁ hx₂ ⊢
  refine ⟨(isStochasticMatrix_iff _).mpr ⟨fun s a ↦ ?_, fun s ↦ ?_⟩, fun s a ↦ ?_⟩
  · exact add_nonneg (mul_nonneg hc₁ (hx₁.1.nonneg s a)) (mul_nonneg hc₂ (hx₂.1.nonneg s a))
  · have h₁ : ∑ a, x₁ s a = 1 := by simpa only [Matrix.of_apply] using hx₁.1.row_sum s
    have h₂ : ∑ a, x₂ s a = 1 := by simpa only [Matrix.of_apply] using hx₂.1.row_sum s
    simp only [Matrix.of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib,
      ← mul_sum, h₁, h₂, mul_one, hsum]
  · have h1 := mul_le_mul_of_nonneg_left (hx₁.2 s a) hc₁
    have h2 := mul_le_mul_of_nonneg_left (hx₂.2 s a) hc₂
    calc
      mgBestResponseQ P r γ y s a
          = c₁ * mgBestResponseQ P r γ y s a + c₂ * mgBestResponseQ P r γ y s a := by
        rw [← add_mul, hsum, one_mul]
      _ ≤ c₁ * ∑ a', x₁ s a' * mgBestResponseQ P r γ y s a' +
            c₂ * ∑ a', x₂ s a' * mgBestResponseQ P r γ y s a' := add_le_add h1 h2
      _ = ∑ a', (c₁ • x₁ + c₂ • x₂) s a' * mgBestResponseQ P r γ y s a' := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib, mul_assoc,
          ← mul_sum]

/-- Closed-graph regularity of `mgBestResponseSet P r γ` on the product of row-stochastic policy
spaces. -/
theorem hasClosedGraphOn_mgBestResponseSet [Fintype S] [Fintype A] [Nonempty A] [Fintype B]
    {P : S → A → B → S → ℝ} (hP : IsMarkovGameKernel P) (r : S → A → B → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    GameTheory.HasClosedGraphOn
      {y : S → B → ℝ | IsStochasticMatrix (Matrix.of y)}
      {x : S → A → ℝ | IsStochasticMatrix (Matrix.of x)}
      (fun y ↦ mgBestResponseSet P r γ (Matrix.of y)) := by
  rw [GameTheory.hasClosedGraphOn_iff]
  let KB : Set (S → B → ℝ) := {y | IsStochasticMatrix (Matrix.of y)}
  let KA : Set (S → A → ℝ) := {x | IsStochasticMatrix (Matrix.of x)}
  have hv_cont : Continuous (KB.domRestrict (fun y : S → B → ℝ ↦
      mgBestResponseValue P r γ (Matrix.of y))) :=
    continuousOn_iff_continuous_domRestrict.mp (continuousOn_mgBestResponseValue hP r hγ₀ hγ₁)
  have hQ_cont : ∀ s a, Continuous (fun p : ↥KB × ↥KA ↦
      mgBestResponseQ P r γ (Matrix.of p.1.val) s a) := fun s a ↦ by
    simp only [mgBestResponseQ_apply, Matrix.of_apply]
    refine continuous_finsetSum _ fun b _ ↦ Continuous.mul ?_ (Continuous.add continuous_const
      (Continuous.mul continuous_const (continuous_finsetSum _ fun s' _ ↦ Continuous.mul
        continuous_const ((continuous_apply s').comp (hv_cont.comp continuous_fst)))))
    exact (continuous_apply b).comp ((continuous_apply s).comp
      (continuous_subtypeVal.comp continuous_fst))
  have heq : {p : ↥KB × ↥KA |
      (p.2 : S → A → ℝ) ∈ mgBestResponseSet P r γ (Matrix.of (p.1 : S → B → ℝ))} =
      ⋂ s : S, ⋂ a : A, {p : ↥KB × ↥KA |
        mgBestResponseQ P r γ (Matrix.of p.1.val) s a ≤
          ∑ a', p.2.val s a' * mgBestResponseQ P r γ (Matrix.of p.1.val) s a'} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, mem_mgBestResponseSet_iff]
    exact ⟨fun h s a ↦ h.2 s a, fun h ↦ ⟨p.2.property, h⟩⟩
  rw [heq]
  refine isClosed_iInter fun s ↦ isClosed_iInter fun a ↦ isClosed_le (hQ_cont s a) ?_
  refine continuous_finsetSum _ fun a' _ ↦ Continuous.mul ?_ (hQ_cont s a')
  exact (continuous_apply a').comp ((continuous_apply s).comp
    (continuous_subtypeVal.comp continuous_snd))

private lemma sum_mul_mgBestResponseQ_eq [Fintype S] [Fintype A] [Nonempty A] [Fintype B]
    (P : S → A → B → S → ℝ) (r : S → A → B → ℝ) (γ : ℝ)
    (x : Matrix S A ℝ) (y : Matrix S B ℝ) (s : S) :
    ∑ a', x s a' * mgBestResponseQ P r γ y s a' =
      mgPolicyCost r x y s +
        γ * ∑ s', mgPolicyTransitionMatrix P x y s s' * mgBestResponseValue P r γ y s' := by
  simp only [mgBestResponseQ_apply, mgPolicyCost_apply, mgPolicyTransitionMatrix_apply]
  have h1 : ∀ a', x s a' * ∑ b, y s b * (r s a' b +
      γ * ∑ s', P s a' b s' * mgBestResponseValue P r γ y s') =
      ∑ b, x s a' * y s b * r s a' b +
        ∑ b, ∑ s', γ * (x s a' * y s b * P s a' b s' * mgBestResponseValue P r γ y s') := by
    intro a'
    simp only [mul_add, mul_sum, sum_add_distrib]
    congr 1
    · exact sum_congr rfl fun b _ ↦ by ring
    · exact sum_congr rfl fun b _ ↦ sum_congr rfl fun s' _ ↦ by ring
  simp_rw [h1, sum_add_distrib]
  congr 1
  have h2 : ∑ a', ∑ b, ∑ s',
      γ * (x s a' * y s b * P s a' b s' * mgBestResponseValue P r γ y s') =
      ∑ s', γ * ((∑ a', ∑ b, x s a' * y s b * P s a' b s') * mgBestResponseValue P r γ y s') := by
    rw [(sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm]
    refine sum_congr rfl fun s' _ ↦ ?_
    simp only [mul_sum, sum_mul]
  rw [h2, ← mul_sum]

private lemma mgBestResponseQ_le_mgBestResponseValue [Fintype S] [Fintype A] [Nonempty A]
    [Fintype B] {P : S → A → B → S → ℝ} (hP : IsMarkovGameKernel P) (r : S → A → B → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {y : Matrix S B ℝ} (hy : IsStochasticMatrix y)
    (s : S) (a : A) :
    mgBestResponseQ P r γ y s a ≤ mgBestResponseValue P r γ y s := by
  have hfp := congr_fun (mgBestResponseBellmanOp_mgBestResponseValue hP r hγ₀ hγ₁ hy) s
  rw [mgBestResponseBellmanOp_apply] at hfp
  rw [← hfp]
  exact Finset.le_sup' (mgBestResponseQOfVal P r γ y (mgBestResponseValue P r γ y) s) (mem_univ a)

private lemma exists_mgBestResponseQ_eq_mgBestResponseValue [Fintype S] [Fintype A] [Nonempty A]
    [Fintype B] {P : S → A → B → S → ℝ} (hP : IsMarkovGameKernel P) (r : S → A → B → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {y : Matrix S B ℝ} (hy : IsStochasticMatrix y)
    (s : S) :
    ∃ a : A, mgBestResponseQ P r γ y s a = mgBestResponseValue P r γ y s := by
  have hfp := congr_fun (mgBestResponseBellmanOp_mgBestResponseValue hP r hγ₀ hγ₁ hy) s
  rw [mgBestResponseBellmanOp_apply] at hfp
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (mgBestResponseQOfVal P r γ y (mgBestResponseValue P r γ y) s)
  exact ⟨a, ha.symm.trans hfp⟩

/-- Upper bound $V_\gamma^{x, y}(s) \le v^*(y)(s)$ for every row-stochastic policy $x$. -/
theorem mgDiscPolicyValue_le_mgBestResponseValue [Fintype S] [DecidableEq S] [Fintype A]
    [Nonempty A] [Fintype B] {P : S → A → B → S → ℝ} (hP : IsMarkovGameKernel P)
    (r : S → A → B → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {x : Matrix S A ℝ} {y : Matrix S B ℝ} (hx : IsStochasticMatrix x)
    (hy : IsStochasticMatrix y) (s : S) :
    mgDiscPolicyValue P r γ x y s ≤ mgBestResponseValue P r γ y s := by
  refine mgDiscPolicyValue_le_of_bellman_ge hP r hγ₀ hγ₁ hx hy (fun s' ↦ ?_) s
  rw [← sum_mul_mgBestResponseQ_eq]
  calc
    ∑ a', x s' a' * mgBestResponseQ P r γ y s' a'
        ≤ ∑ a', x s' a' * mgBestResponseValue P r γ y s' :=
      sum_le_sum fun a' _ ↦ mul_le_mul_of_nonneg_left
        (mgBestResponseQ_le_mgBestResponseValue hP r hγ₀ hγ₁ hy s' a') (hx.nonneg s' a')
    _ = mgBestResponseValue P r γ y s' := by rw [← sum_mul, hx.row_sum s', one_mul]

/-- Exact characterization of best-response policies: for row-stochastic $x, y$,
$V_\gamma^{x, y} = v^*(y)$ if and only if $x \in \mathrm{BR}_1(y)$. -/
theorem mgDiscPolicyValue_eq_mgBestResponseValue_iff_mem_mgBestResponseSet [Fintype S]
    [DecidableEq S] [Fintype A] [Nonempty A] [Fintype B] {P : S → A → B → S → ℝ}
    (hP : IsMarkovGameKernel P) (r : S → A → B → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {x : Matrix S A ℝ} {y : Matrix S B ℝ} (hx : IsStochasticMatrix x)
    (hy : IsStochasticMatrix y) :
    mgDiscPolicyValue P r γ x y = mgBestResponseValue P r γ y ↔
      Matrix.of.symm x ∈ mgBestResponseSet P r γ y := by
  have hsum_eq : ∀ s, ∑ a', Matrix.of.symm x s a' * mgBestResponseQ P r γ y s a' =
      ∑ a', x s a' * mgBestResponseQ P r γ y s a' := fun _ ↦ rfl
  constructor
  · intro heq
    rw [mem_mgBestResponseSet_iff]
    refine ⟨hx, fun s a ↦ ?_⟩
    rw [hsum_eq, sum_mul_mgBestResponseQ_eq, ← heq,
      ← mgDiscPolicyValue_bellman_eq hP r hγ₀ hγ₁ hx hy s, heq]
    exact mgBestResponseQ_le_mgBestResponseValue hP r hγ₀ hγ₁ hy s a
  · intro hxBR
    rw [mem_mgBestResponseSet_iff] at hxBR
    refine (eq_mgDiscPolicyValue_of_bellman_eq hP r hγ₀ hγ₁ hx hy fun s ↦ ?_).symm
    rw [← sum_mul_mgBestResponseQ_eq]
    refine le_antisymm ?_ ?_
    · calc
        ∑ a', x s a' * mgBestResponseQ P r γ y s a'
            ≤ ∑ a', x s a' * mgBestResponseValue P r γ y s :=
          sum_le_sum fun a' _ ↦ mul_le_mul_of_nonneg_left
            (mgBestResponseQ_le_mgBestResponseValue hP r hγ₀ hγ₁ hy s a') (hx.nonneg s a')
        _ = mgBestResponseValue P r γ y s := by rw [← sum_mul, hx.row_sum s, one_mul]
    · obtain ⟨aOpt, haOpt⟩ := exists_mgBestResponseQ_eq_mgBestResponseValue hP r hγ₀ hγ₁ hy s
      exact haOpt ▸ (hsum_eq s ▸ hxBR.2 s aOpt)

end BestResponseCorrespondence

/-! ### 4. Fink's existence theorem for general-sum discounted Markov games -/

section FinkExistence

open Finset Matrix Set

variable {S A B : Type*}

private lemma isCompact_isStochasticMatrix [Finite S] [Fintype A] :
    IsCompact {x : S → A → ℝ | IsStochasticMatrix (Matrix.of x)} := by
  have := Fintype.ofFinite S
  let K : Set (S → A → ℝ) := {x | IsStochasticMatrix (Matrix.of x)}
  let box : Set (S → A → ℝ) := Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1
  have hbox : IsCompact box :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : K ⊆ box := fun x hx s _ a _ ↦
    ⟨hx.nonneg s a, hx.row_sum s ▸ single_le_sum (fun a' _ ↦ hx.nonneg s a') (mem_univ a)⟩
  have hclosed : IsClosed K := by
    have heq : K = (⋂ s : S, ⋂ a : A, {x : S → A → ℝ | 0 ≤ x s a}) ∩
        ⋂ s : S, {x : S → A → ℝ | ∑ a, x s a = 1} := by
      ext x
      simp [K, isStochasticMatrix_iff]
    rw [heq]
    refine (isClosed_iInter fun s ↦ isClosed_iInter fun a ↦
      isClosed_le continuous_const (by fun_prop)).inter
      (isClosed_iInter fun s ↦ isClosed_eq (by fun_prop) continuous_const)
  exact hbox.of_isClosed_subset hclosed hsub

private lemma convex_isStochasticMatrix [Fintype A] :
    Convex ℝ {x : S → A → ℝ | IsStochasticMatrix (Matrix.of x)} := by
  rintro x₁ hx₁ x₂ hx₂ c₁ c₂ hc₁ hc₂ hsum
  change IsStochasticMatrix (Matrix.of (c₁ • x₁ + c₂ • x₂))
  rw [isStochasticMatrix_iff]
  refine ⟨fun s a ↦ add_nonneg (mul_nonneg hc₁ (hx₁.nonneg s a))
    (mul_nonneg hc₂ (hx₂.nonneg s a)), fun s ↦ ?_⟩
  have h₁ : ∑ a, x₁ s a = 1 := by simpa only [Matrix.of_apply] using hx₁.row_sum s
  have h₂ : ∑ a, x₂ s a = 1 := by simpa only [Matrix.of_apply] using hx₂.row_sum s
  simp only [Matrix.of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum,
    h₁, h₂, mul_one, hsum]

private lemma nonempty_isStochasticMatrix [Fintype A] [Nonempty A] :
    {x : S → A → ℝ | IsStochasticMatrix (Matrix.of x)}.Nonempty := by
  classical
  exact ⟨detKernel (R := ℝ) (fun _ : S ↦ Classical.arbitrary A), isStochasticMatrix_detKernel _⟩

private lemma mgPolicyCost_swap (r : S → A → B → ℝ) [Fintype A] [Fintype B]
    (x : Matrix S A ℝ) (y : Matrix S B ℝ) :
    mgPolicyCost (fun s b a ↦ r s a b) y x = mgPolicyCost r x y := by
  ext s
  simp only [mgPolicyCost_apply]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ by ring

private lemma mgPolicyTransitionMatrix_swap (P : S → A → B → S → ℝ) [Fintype A] [Fintype B]
    (x : Matrix S A ℝ) (y : Matrix S B ℝ) :
    mgPolicyTransitionMatrix (fun s b a s' ↦ P s a b s') y x = mgPolicyTransitionMatrix P x y := by
  ext s s'
  simp only [mgPolicyTransitionMatrix_apply]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ by ring

private lemma mgDiscPolicyValue_swap [Fintype S] [DecidableEq S] [Fintype A] [Fintype B]
    (P : S → A → B → S → ℝ) (r : S → A → B → ℝ) (γ : ℝ)
    (x : Matrix S A ℝ) (y : Matrix S B ℝ) :
    mgDiscPolicyValue (fun s b a s' ↦ P s a b s') (fun s b a ↦ r s a b) γ y x =
      mgDiscPolicyValue P r γ x y := by
  rw [mgDiscPolicyValue_def, mgDiscPolicyValue_def, mgPolicyTransitionMatrix_swap,
    mgPolicyCost_swap]

/-- **Fink's Equilibrium Existence Theorem (1964)**: every finite-state, finite-action
two-player general-sum discounted Markov game with Markov transition kernel $P$, player rewards
$r_1, r_2$, and discount factors $\gamma_1, \gamma_2 \in [0, 1)$ admits a stationary mixed Nash
equilibrium $(x, y)$ maximizing each player's discounted value vector simultaneously at every state
$s \in S$. -/
theorem exists_stationary_mixed_nash_discounted_markov_game [Fintype S] [DecidableEq S]
    [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    {P : S → A → B → S → ℝ} (hP : IsMarkovGameKernel P)
    (r₁ r₂ : S → A → B → ℝ) {γ₁ γ₂ : ℝ} (hγ₁₀ : 0 ≤ γ₁) (hγ₁₁ : γ₁ < 1)
    (hγ₂₀ : 0 ≤ γ₂) (hγ₂₁ : γ₂ < 1) :
    ∃ (x : Matrix S A ℝ) (y : Matrix S B ℝ),
      IsStochasticMatrix x ∧ IsStochasticMatrix y ∧
      (∀ x' : Matrix S A ℝ, IsStochasticMatrix x' → ∀ s : S,
        mgDiscPolicyValue P r₁ γ₁ x' y s ≤ mgDiscPolicyValue P r₁ γ₁ x y s) ∧
      (∀ y' : Matrix S B ℝ, IsStochasticMatrix y' → ∀ s : S,
        mgDiscPolicyValue P r₂ γ₂ x y' s ≤ mgDiscPolicyValue P r₂ γ₂ x y s) := by
  let KA : Set (S → A → ℝ) := {x | IsStochasticMatrix (Matrix.of x)}
  let KB : Set (S → B → ℝ) := {y | IsStochasticMatrix (Matrix.of y)}
  let P' : S → B → A → S → ℝ := fun s b a s' ↦ P s a b s'
  let r₂' : S → B → A → ℝ := fun s b a ↦ r₂ s a b
  have hP' : IsMarkovGameKernel P' := fun b a ↦ hP a b
  let K : Set ((S → A → ℝ) × (S → B → ℝ)) := KA ×ˢ KB
  let F : (S → A → ℝ) × (S → B → ℝ) → Set ((S → A → ℝ) × (S → B → ℝ)) :=
    fun xy ↦
      mgBestResponseSet P r₁ γ₁ (Matrix.of xy.2) ×ˢ
        mgBestResponseSet P' r₂' γ₂ (Matrix.of xy.1)
  have hK_ne : K.Nonempty := nonempty_isStochasticMatrix.prod nonempty_isStochasticMatrix
  have hK_comp : IsCompact K := isCompact_isStochasticMatrix.prod isCompact_isStochasticMatrix
  have hK_conv : Convex ℝ K := convex_isStochasticMatrix.prod convex_isStochasticMatrix
  have hF_sub : ∀ xy ∈ K, F xy ⊆ K := fun xy _ ↦
    Set.prod_mono (mgBestResponseSet_subset P r₁ γ₁ (Matrix.of xy.2))
      (mgBestResponseSet_subset P' r₂' γ₂ (Matrix.of xy.1))
  have hF_ne : ∀ xy ∈ K, (F xy).Nonempty := fun xy _ ↦
    (nonempty_mgBestResponseSet P r₁ γ₁ (Matrix.of xy.2)).prod
      (nonempty_mgBestResponseSet P' r₂' γ₂ (Matrix.of xy.1))
  have hF_conv : ∀ xy ∈ K, Convex ℝ (F xy) := fun xy _ ↦
    (convex_mgBestResponseSet P r₁ γ₁ (Matrix.of xy.2)).prod
      (convex_mgBestResponseSet P' r₂' γ₂ (Matrix.of xy.1))
  have hF_closed₁ : GameTheory.HasClosedGraphOn K KA
      (fun xy ↦ mgBestResponseSet P r₁ γ₁ (Matrix.of xy.2)) :=
    (hasClosedGraphOn_mgBestResponseSet hP r₁ hγ₁₀ hγ₁₁).comp_continuousOn
      continuous_snd.continuousOn (fun _ h ↦ h.2)
  have hF_closed₂ : GameTheory.HasClosedGraphOn K KB
      (fun xy ↦ mgBestResponseSet P' r₂' γ₂ (Matrix.of xy.1)) :=
    (hasClosedGraphOn_mgBestResponseSet hP' r₂' hγ₂₀ hγ₂₁).comp_continuousOn
      continuous_fst.continuousOn (fun _ h ↦ h.1)
  have hF_closed : GameTheory.HasClosedGraphOn K K F := hF_closed₁.prod hF_closed₂
  obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, ⟨hxBR, hyBR⟩⟩ :=
    GameTheory.kakutani_fixed_point hK_ne hK_comp hK_conv hF_sub hF_ne hF_conv hF_closed
  have hx_val : mgDiscPolicyValue P r₁ γ₁ (Matrix.of x) (Matrix.of y) =
      mgBestResponseValue P r₁ γ₁ (Matrix.of y) :=
    (mgDiscPolicyValue_eq_mgBestResponseValue_iff_mem_mgBestResponseSet
      hP r₁ hγ₁₀ hγ₁₁ hx hy).mpr hxBR
  have hy_val : mgDiscPolicyValue P' r₂' γ₂ (Matrix.of y) (Matrix.of x) =
      mgBestResponseValue P' r₂' γ₂ (Matrix.of x) :=
    (mgDiscPolicyValue_eq_mgBestResponseValue_iff_mem_mgBestResponseSet
      hP' r₂' hγ₂₀ hγ₂₁ hy hx).mpr hyBR
  refine ⟨Matrix.of x, Matrix.of y, hx, hy, fun x' hx' s ↦ ?_, fun y' hy' s ↦ ?_⟩
  · rw [hx_val]
    exact mgDiscPolicyValue_le_mgBestResponseValue hP r₁ hγ₁₀ hγ₁₁ hx' hy s
  · rw [← mgDiscPolicyValue_swap P r₂ γ₂ (Matrix.of x) y',
      ← mgDiscPolicyValue_swap P r₂ γ₂ (Matrix.of x) (Matrix.of y), hy_val]
    exact mgDiscPolicyValue_le_mgBestResponseValue hP' r₂' hγ₂₀ hγ₂₁ hy' hx s

end FinkExistence

/-! ### 5. Non-degenerate witnesses and necessity of mixed strategies -/

section Witnesses

open Finset Matrix

/-- Non-degenerate two-state, two-action general-sum discounted Markov game witness with
state-dependent rewards, action-dependent state transitions, and distinct discount factors
admitting a stationary mixed Nash equilibrium. -/
theorem exists_nontrivial_discounted_markov_game_nash :
    ∃ (P : Bool → Bool → Bool → Bool → ℝ) (r₁ r₂ : Bool → Bool → Bool → ℝ) (γ₁ γ₂ : ℝ),
      0 < γ₁ ∧ γ₁ < 1 ∧ 0 < γ₂ ∧ γ₂ < 1 ∧ γ₁ ≠ γ₂ ∧
      IsMarkovGameKernel P ∧
      P false true true false ≠ P false true false false ∧
      r₁ false ≠ r₁ true ∧ r₂ false ≠ r₂ true ∧ r₁ + r₂ ≠ 0 ∧
      ∃ (x y : Matrix Bool Bool ℝ), IsStochasticMatrix x ∧ IsStochasticMatrix y ∧
        (∀ x' : Matrix Bool Bool ℝ, IsStochasticMatrix x' → ∀ s : Bool,
          mgDiscPolicyValue P r₁ γ₁ x' y s ≤ mgDiscPolicyValue P r₁ γ₁ x y s) ∧
        (∀ y' : Matrix Bool Bool ℝ, IsStochasticMatrix y' → ∀ s : Bool,
          mgDiscPolicyValue P r₂ γ₂ x y' s ≤ mgDiscPolicyValue P r₂ γ₂ x y s) := by
  let P : Bool → Bool → Bool → Bool → ℝ := fun s a b s' ↦
    if a = b then (if s' = s then 1 else 0) else (if s' = !s then 1 else 0)
  let r₁ : Bool → Bool → Bool → ℝ := fun s a b ↦
    (if s then 2 else 0) + (if a = b then 1 else 0)
  let r₂ : Bool → Bool → Bool → ℝ := fun s a b ↦
    (if s then 0 else 3) + (if a != b then 1 else 0)
  have hP : IsMarkovGameKernel P := isMarkovGameKernel_iff.mpr fun a b ↦
    ⟨fun s s' ↦ by cases a <;> cases b <;> cases s <;> cases s' <;> norm_num [P],
      fun s ↦ by cases a <;> cases b <;> cases s <;> norm_num [P, Fintype.sum_bool]⟩
  have hγ₁₀ : (0 : ℝ) < 1 / 2 := by norm_num
  have hγ₁₁ : (1 / 2 : ℝ) < 1 := by norm_num
  have hγ₂₀ : (0 : ℝ) < 1 / 3 := by norm_num
  have hγ₂₁ : (1 / 3 : ℝ) < 1 := by norm_num
  have hγ_ne : (1 / 2 : ℝ) ≠ 1 / 3 := by norm_num
  have hr₁ : r₁ false ≠ r₁ true := fun h ↦ by
    have hv := congr_fun (congr_fun h true) true
    norm_num [r₁] at hv
  have hr₂ : r₂ false ≠ r₂ true := fun h ↦ by
    have hv := congr_fun (congr_fun h true) true
    norm_num [r₂] at hv
  have hgs : r₁ + r₂ ≠ 0 := fun h ↦ by
    have hv := congr_fun (congr_fun (congr_fun h false) true) true
    norm_num [r₁, r₂] at hv
  refine ⟨P, r₁, r₂, 1 / 2, 1 / 3, hγ₁₀, hγ₁₁, hγ₂₀, hγ₂₁, hγ_ne, hP, by norm_num [P], hr₁, hr₂,
    hgs, exists_stationary_mixed_nash_discounted_markov_game hP r₁ r₂ hγ₁₀.le hγ₁₁ hγ₂₀.le hγ₂₁⟩

private lemma unit_mgDiscPolicyValue_eq (P : Unit → Bool → Bool → Unit → ℝ)
    (hP_unit : ∀ a b, P () a b () = 1) (r : Unit → Bool → Bool → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {x y : Matrix Unit Bool ℝ}
    (hx : IsStochasticMatrix x) (hy : IsStochasticMatrix y) :
    mgDiscPolicyValue P r γ x y () = mgPolicyCost r x y () / (1 - γ) := by
  have hP : IsMarkovGameKernel P := isMarkovGameKernel_iff.mpr fun a b ↦
    ⟨fun _ _ ↦ by rw [hP_unit]; exact zero_le_one, fun _ ↦ by simp [hP_unit]⟩
  have hbell := mgDiscPolicyValue_bellman_eq hP r hγ₀ hγ₁ hx hy ()
  have hM : mgPolicyTransitionMatrix P x y () () = 1 := by
    simp only [mgPolicyTransitionMatrix_apply, hP_unit, mul_one]
    have hrow : ∀ a, ∑ b, x () a * y () b = x () a * ∑ b, y () b :=
      fun a ↦ (mul_sum _ _ _).symm
    simp only [hrow, hy.row_sum (), mul_one, hx.row_sum ()]
  rw [Fintype.sum_unique, hM, one_mul] at hbell
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hmul : (1 - γ) * mgDiscPolicyValue P r γ x y () = mgPolicyCost r x y () := by linarith
  exact eq_div_of_mul_eq h1γ.ne' (by linarith)

/-- Strict necessity of mixed policies: discounted Matching Pennies on `Unit × Bool × Bool`
admits no deterministic pure stationary Nash equilibrium, while Fink's theorem guarantees a
stationary mixed Nash equilibrium. -/
theorem exists_discounted_markov_game_no_pure_nash :
    ∃ (P : Unit → Bool → Bool → Unit → ℝ) (r₁ r₂ : Unit → Bool → Bool → ℝ) (γ : ℝ),
      0 < γ ∧ γ < 1 ∧ IsMarkovGameKernel P ∧
      (∀ d₁ d₂ : Unit → Bool,
        (∃ x' : Matrix Unit Bool ℝ, IsStochasticMatrix x' ∧
          mgDiscPolicyValue P r₁ γ (detKernel (R := ℝ) d₁) (detKernel (R := ℝ) d₂) () <
          mgDiscPolicyValue P r₁ γ x' (detKernel (R := ℝ) d₂) ()) ∨
        (∃ y' : Matrix Unit Bool ℝ, IsStochasticMatrix y' ∧
          mgDiscPolicyValue P r₂ γ (detKernel (R := ℝ) d₁) (detKernel (R := ℝ) d₂) () <
          mgDiscPolicyValue P r₂ γ (detKernel (R := ℝ) d₁) y' ())) ∧
      ∃ (x y : Matrix Unit Bool ℝ), IsStochasticMatrix x ∧ IsStochasticMatrix y ∧
        (∀ x' : Matrix Unit Bool ℝ, IsStochasticMatrix x' → ∀ s : Unit,
          mgDiscPolicyValue P r₁ γ x' y s ≤ mgDiscPolicyValue P r₁ γ x y s) ∧
        (∀ y' : Matrix Unit Bool ℝ, IsStochasticMatrix y' → ∀ s : Unit,
          mgDiscPolicyValue P r₂ γ x y' s ≤ mgDiscPolicyValue P r₂ γ x y s) := by
  let P : Unit → Bool → Bool → Unit → ℝ := fun _ _ _ _ ↦ 1
  let r₁ : Unit → Bool → Bool → ℝ := fun _ a b ↦ if a = b then 1 else -1
  let r₂ : Unit → Bool → Bool → ℝ := fun _ a b ↦ if a = b then -1 else 1
  have hP : IsMarkovGameKernel P := isMarkovGameKernel_iff.mpr fun _ _ ↦
    ⟨fun _ _ ↦ zero_le_one, fun _ ↦ by simp [P]⟩
  have hγ₀_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have hγ₀ : (0 : ℝ) ≤ 1 / 2 := hγ₀_pos.le
  have hγ₁ : (1 / 2 : ℝ) < 1 := by norm_num
  refine ⟨P, r₁, r₂, 1 / 2, hγ₀_pos, hγ₁, hP, fun d₁ d₂ ↦ ?_,
    exists_stationary_mixed_nash_discounted_markov_game hP r₁ r₂ hγ₀ hγ₁ hγ₀ hγ₁⟩
  have hcost : ∀ (r : Unit → Bool → Bool → ℝ) (f₁ f₂ : Unit → Bool),
      mgPolicyCost r (detKernel (R := ℝ) f₁) (detKernel (R := ℝ) f₂) () = r () (f₁ ()) (f₂ ()) :=
    fun r f₁ f₂ ↦ by
      simp only [mgPolicyCost_apply, detKernel_apply]
      rw [Finset.sum_eq_single (f₁ ())]
      · rw [Finset.sum_eq_single (f₂ ())]
        · simp
        · intro b _ hb; simp [hb.symm]
        · intro hb; exact False.elim (hb (mem_univ _))
      · intro a _ ha; simp [ha.symm]
      · intro ha; exact False.elim (ha (mem_univ _))
  by_cases h : d₁ () = d₂ ()
  · right
    refine ⟨detKernel (R := ℝ) (fun _ ↦ !d₂ ()), isStochasticMatrix_detKernel _, ?_⟩
    rw [unit_mgDiscPolicyValue_eq P (fun _ _ ↦ rfl) r₂ hγ₀ hγ₁
        (isStochasticMatrix_detKernel _) (isStochasticMatrix_detKernel _),
      unit_mgDiscPolicyValue_eq P (fun _ _ ↦ rfl) r₂ hγ₀ hγ₁
        (isStochasticMatrix_detKernel _) (isStochasticMatrix_detKernel _),
      hcost, hcost]
    cases hval : d₂ () <;> simp [r₂, h, hval] <;> norm_num
  · left
    refine ⟨detKernel (R := ℝ) (fun _ ↦ d₂ ()), isStochasticMatrix_detKernel _, ?_⟩
    rw [unit_mgDiscPolicyValue_eq P (fun _ _ ↦ rfl) r₁ hγ₀ hγ₁
        (isStochasticMatrix_detKernel _) (isStochasticMatrix_detKernel _),
      unit_mgDiscPolicyValue_eq P (fun _ _ ↦ rfl) r₁ hγ₀ hγ₁
        (isStochasticMatrix_detKernel _) (isStochasticMatrix_detKernel _),
      hcost, hcost]
    simp [r₁, h]
    norm_num

end Witnesses

end ProbabilityTheory
