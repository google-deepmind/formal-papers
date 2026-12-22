module

public import PaperLib.Probability.Control.BellmanDuality
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Countable-State Discounted Markov Decision Processes

This module develops infinite-horizon discounted Markov decision processes (MDPs) on arbitrary state
types `S : Type*` and finite nonempty action spaces `A : Type*` (`[Fintype A] [Nonempty A]`)
directly over `PMF`, bounded continuous functions `DiscreteSpace S →ᵇ ℝ`, and Banach contractions
(`ContractingWith`):

1. **Bellman operators & Banach fixed points**: `countableMdpBellmanOp`,
   `countableMdpBellmanQOp`, sup-norm `β`-contractions (`contractingWith_countableMdpBellmanOpBCF`,
   `contractingWith_countableMdpBellmanQOpBCF`), and unique bounded fixed-point value functions
   (`countableMdpOptimalValue`, `countableMdpOptimalQValue`).
2. **Fixed-point uniqueness, bounds, duality, & greedy rules**: fixed-point equations
   (`countableMdpBellmanOp_optimalValue`, `countableMdpBellmanQOp_optimalQValue`), uniqueness among
   uniformly bounded functions (`eq_countableMdpOptimalValue_of_fixedPt`,
   `eq_countableMdpOptimalQValue_of_fixedPt`), uniform value bound `|V^*(s)| ≤ L / (1 - β)`
   (`abs_countableMdpOptimalValue_le`), exact `V*`–`Q*` duality
   (`countableMdpOptimalValue_eq_inf_optimalQValue`, `countableMdpOptimalQValue_eq`), and greedy
   stationary decision rules (`countableMdpGreedyRule`, `countableMdpOptimalQValue_greedyRule`).
3. **Randomized causal strategies & discounted costs**: `RandCausalMdpStrategy` (`.ofDeterministic`,
   `.ofStationary`, `.ofStationaryPMF`), trajectory laws (`countableMdpTrajLaw`), stage and
   infinite-horizon discounted costs (`countableMdpStageCost`, `countableMdpDiscountedCost`),
   finite-horizon truncation error bounds (`abs_countableMdpDiscountedCost_sub_le_of_stageCost_eq`),
   and simultaneous optimality of greedy stationary rules over all randomized causal strategies
   (`countableMdpOptimalValue_eq_sInf_discountedCost`).
4. **Bisimulation invariance & benchmark**: countable-state bisimulation / state-abstraction
   invariance (`countableMdpOptimalValue_eq_of_bisim`, `countableMdpOptimalQValue_eq_of_bisim`) and
   an explicit two-state discounted MDP on `Bool` (`twoStateMdpOptimalValue_eq`,
   `twoStateMdpOptimalQValue_eq`).

## Main declarations

* `ProbabilityTheory.countableMdpBellmanOp`, `ProbabilityTheory.countableMdpBellmanQOp`,
  `ProbabilityTheory.DiscreteSpace`, `ProbabilityTheory.countableMdpBellmanOpBCF`,
  `ProbabilityTheory.countableMdpBellmanQOpBCF`,
  `ProbabilityTheory.contractingWith_countableMdpBellmanOpBCF`,
  `ProbabilityTheory.contractingWith_countableMdpBellmanQOpBCF`,
  `ProbabilityTheory.countableMdpOptimalValue`, `ProbabilityTheory.countableMdpOptimalQValue`:
  countable-state Bellman operators, Banach contractions on discrete bounded continuous functions,
  and optimal value and `Q`-value functions.
* `ProbabilityTheory.countableMdpBellmanOp_optimalValue`,
  `ProbabilityTheory.countableMdpBellmanQOp_optimalQValue`,
  `ProbabilityTheory.eq_countableMdpOptimalValue_of_fixedPt`,
  `ProbabilityTheory.eq_countableMdpOptimalQValue_of_fixedPt`,
  `ProbabilityTheory.abs_countableMdpOptimalValue_le`,
  `ProbabilityTheory.countableMdpOptimalValue_eq_inf_optimalQValue`,
  `ProbabilityTheory.countableMdpOptimalQValue_eq`,
  `ProbabilityTheory.countableMdpGreedyRule`,
  `ProbabilityTheory.countableMdpOptimalQValue_greedyRule`: fixed-point characterization,
  uniqueness among bounded functions, uniform value bound, exact state-value/`Q`-value duality, and
  greedy stationary selectors.
* `ProbabilityTheory.RandCausalMdpStrategy`, `ProbabilityTheory.countableMdpTrajLaw`,
  `ProbabilityTheory.countableMdpStageCost`, `ProbabilityTheory.countableMdpDiscountedCost`,
  `ProbabilityTheory.abs_countableMdpStageCost_le`,
  `ProbabilityTheory.summable_countableMdpDiscountedCost`,
  `ProbabilityTheory.abs_countableMdpDiscountedCost_le`,
  `ProbabilityTheory.abs_countableMdpDiscountedCost_sub_le_of_stageCost_eq`,
  `ProbabilityTheory.countableMdpOptimalValue_le_discountedCost`,
  `ProbabilityTheory.countableMdpDiscountedCost_ofStationary_greedy`,
  `ProbabilityTheory.countableMdpDiscountedCost_ofStationary_greedyRule`,
  `ProbabilityTheory.countableMdpOptimalValue_eq_sInf_discountedCost`: randomized causal strategy
  trajectory laws, discounted cost truncation bounds, and global optimality of greedy stationary
  policies.
* `ProbabilityTheory.countableMdpOptimalValue_eq_of_bisim`,
  `ProbabilityTheory.countableMdpOptimalQValue_eq_of_bisim`,
  `ProbabilityTheory.twoStateMdpKernel`, `ProbabilityTheory.twoStateMdpCost`,
  `ProbabilityTheory.twoStateMdpOptimalValue_eq`,
  `ProbabilityTheory.twoStateMdpOptimalQValue_eq`: state-abstraction bisimulation invariance and
  closed-form two-state benchmark on `Bool`.

## References

* Jalal Arabneydi, Aditya Mahajan, *Reinforcement Learning in Decentralized Stochastic Control
  Systems with Partial History Sharing*, arXiv:2012.02051 (2020) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter Finset Function Topology
open scoped BigOperators BoundedContinuousFunction ENNReal NNReal

namespace ProbabilityTheory

section PmfExpectationHelpers

private lemma tsum_pmf_toReal_eq_one {α : Type*} (p : PMF α) :
    ∑' a : α, (p a).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq p.apply_ne_top, p.tsum_coe, ENNReal.toReal_one]

private lemma summable_pmf_mul_of_bdd {α : Type*} (p : PMF α) {f : α → ℝ} {M : ℝ}
    (hf : ∀ a, |f a| ≤ M) :
    Summable fun a : α ↦ (p a).toReal * f a := by
  refine Summable.of_norm_bounded
    ((ENNReal.summable_toReal p.tsum_coe_ne_top).mul_right M) fun a ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_left (hf a) ENNReal.toReal_nonneg

private lemma abs_tsum_pmf_mul_le {α : Type*} (p : PMF α) {f : α → ℝ} {M : ℝ}
    (hf : ∀ a, |f a| ≤ M) :
    |∑' a : α, (p a).toReal * f a| ≤ M := by
  obtain ⟨a₀, _⟩ := p.support_nonempty
  have hM : 0 ≤ M := (abs_nonneg (f a₀)).trans (hf a₀)
  calc
    |∑' a : α, (p a).toReal * f a|
        ≤ ∑' a : α, ‖(p a).toReal * f a‖ :=
          norm_tsum_le_tsum_norm (summable_pmf_mul_of_bdd p hf).norm
    _ = ∑' a : α, (p a).toReal * |f a| :=
      tsum_congr fun a ↦ by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ ≤ ∑' a : α, (p a).toReal * M :=
      Summable.tsum_le_tsum
        (fun a ↦ mul_le_mul_of_nonneg_left (hf a) ENNReal.toReal_nonneg)
        (summable_pmf_mul_of_bdd p fun a ↦ by rw [abs_abs]; exact hf a)
        ((ENNReal.summable_toReal p.tsum_coe_ne_top).mul_right M)
    _ = M := by rw [tsum_mul_right, tsum_pmf_toReal_eq_one, one_mul]

private lemma tsum_pmf_bind_mul {α β : Type*} (p : PMF α) (q : α → PMF β) {f : β → ℝ} {M : ℝ}
    (hf : ∀ b, |f b| ≤ M) :
    ∑' b : β, ((p.bind q) b).toReal * f b =
      ∑' a : α, (p a).toReal * ∑' b : β, (q a b).toReal * f b := by
  obtain ⟨b₀, _⟩ := (p.bind q).support_nonempty
  have hM : 0 ≤ M := (abs_nonneg (f b₀)).trans (hf b₀)
  have hG : Summable fun ab : α × β ↦ (p ab.1).toReal * (q ab.1 ab.2).toReal * M := by
    rw [summable_prod_of_nonneg fun ab ↦ by positivity]
    refine ⟨fun a ↦ ((ENNReal.summable_toReal (q a).tsum_coe_ne_top).mul_left
      ((p a).toReal)).mul_right M, ?_⟩
    have hsimp : (fun a ↦ ∑' b : β, (p a).toReal * (q a b).toReal * M) =
        fun a ↦ (p a).toReal * M := by
      ext a
      rw [tsum_mul_right, tsum_mul_left, tsum_pmf_toReal_eq_one, mul_one]
    rw [hsimp]
    exact (ENNReal.summable_toReal p.tsum_coe_ne_top).mul_right M
  have hF : Summable (Function.uncurry fun a b ↦ (p a).toReal * (q a b).toReal * f b) := by
    refine Summable.of_norm_bounded hG fun ab ↦ ?_
    rw [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left (hf ab.2)
      (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  have hbind : ∀ b : β, ((p.bind q) b).toReal * f b =
      ∑' a : α, (p a).toReal * (q a b).toReal * f b := fun b ↦ by
    rw [PMF.bind_apply, ENNReal.tsum_toReal_eq
      (fun a ↦ ENNReal.mul_ne_top (p.apply_ne_top a) ((q a).apply_ne_top b)), ← tsum_mul_right]
    exact tsum_congr fun a ↦ by rw [ENNReal.toReal_mul]
  simp_rw [hbind]
  rw [hF.tsum_comm]
  exact tsum_congr fun a ↦ by simp_rw [mul_assoc, tsum_mul_left]

private lemma tsum_pmf_map_mul {α β : Type*} (p : PMF α) (g : α → β) {f : β → ℝ} {M : ℝ}
    (hf : ∀ b, |f b| ≤ M) :
    ∑' b : β, ((p.map g) b).toReal * f b = ∑' a : α, (p a).toReal * f (g a) := by
  rw [← PMF.bind_pure_comp, tsum_pmf_bind_mul p (PMF.pure ∘ g) hf]
  refine tsum_congr fun a ↦ ?_
  congr 1
  rw [tsum_eq_single (g a)]
  · simp
  · intro b hb
    simp [PMF.pure_apply, hb]

private lemma dist_inf'_le {A : Type*} [Fintype A] [Nonempty A] {g₁ g₂ : A → ℝ} {C : ℝ}
    (h : ∀ a, dist (g₁ a) (g₂ a) ≤ C) :
    dist (Finset.univ.inf' Finset.univ_nonempty g₁)
      (Finset.univ.inf' Finset.univ_nonempty g₂) ≤ C := by
  have hsub : ∀ f₁ f₂ : A → ℝ, (∀ a, f₁ a - f₂ a ≤ C) →
      Finset.univ.inf' Finset.univ_nonempty f₁ -
        Finset.univ.inf' Finset.univ_nonempty f₂ ≤ C := fun f₁ f₂ hf ↦ by
    suffices Finset.univ.inf' Finset.univ_nonempty f₁ - C ≤
        Finset.univ.inf' Finset.univ_nonempty f₂ by linarith
    rw [Finset.le_inf'_iff]
    intro a _
    linarith [Finset.inf'_le f₁ (mem_univ a), hf a]
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨hsub g₁ g₂ fun a ↦ (abs_sub_le_iff.mp (Real.dist_eq (g₁ a) (g₂ a) ▸ h a)).1,
    hsub g₂ g₁ fun a ↦ (abs_sub_le_iff.mp (Real.dist_eq (g₁ a) (g₂ a) ▸ h a)).2⟩

end PmfExpectationHelpers

section CountableMdpBellman

variable {S A : Type*} [Fintype A] [Nonempty A]

/-- Cost-minimization Bellman state-value operator on a countable state space $S$:
$(T V)(s) = \min_{a \in A}\bigl(c(s, a) + \beta \sum_{s' \in S} P(s' \mid s, a)\,V(s')\bigr)$. -/
noncomputable def countableMdpBellmanOp (P : S → A → PMF S) (c : S → A → ℝ) (β : ℝ)
    (V : S → ℝ) (s : S) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun a ↦ c s a + β * ∑' s', (P s a s').toReal * V s'

/-- Definitional formula for `countableMdpBellmanOp P c β V`. -/
lemma countableMdpBellmanOp_def (P : S → A → PMF S) (c : S → A → ℝ) (β : ℝ) (V : S → ℝ) :
    countableMdpBellmanOp P c β V = fun s ↦
      Finset.univ.inf' Finset.univ_nonempty fun a ↦ c s a + β * ∑' s', (P s a s').toReal * V s' :=
  rfl

/-- Pointwise evaluation of `countableMdpBellmanOp P c β V` at state `s`. -/
@[simp, grind =]
lemma countableMdpBellmanOp_apply (P : S → A → PMF S) (c : S → A → ℝ) (β : ℝ)
    (V : S → ℝ) (s : S) :
    countableMdpBellmanOp P c β V s =
      Finset.univ.inf' Finset.univ_nonempty fun a ↦ c s a + β * ∑' s', (P s a s').toReal * V s' :=
  rfl

/-- Cost-minimization Bellman state-action $Q$-operator on a countable state space $S$:
$(G Q)(s, a) = c(s, a) + \beta \sum_{s' \in S} P(s' \mid s, a) \min_{b \in A} Q(s', b)$. -/
noncomputable def countableMdpBellmanQOp (P : S → A → PMF S) (c : S → A → ℝ) (β : ℝ)
    (Q : S × A → ℝ) (sa : S × A) : ℝ :=
  c sa.1 sa.2 +
    β * ∑' s', (P sa.1 sa.2 s').toReal * Finset.univ.inf' Finset.univ_nonempty fun b ↦ Q (s', b)

/-- Definitional formula for `countableMdpBellmanQOp P c β Q`. -/
lemma countableMdpBellmanQOp_def (P : S → A → PMF S) (c : S → A → ℝ) (β : ℝ) (Q : S × A → ℝ) :
    countableMdpBellmanQOp P c β Q = fun sa ↦
      c sa.1 sa.2 +
        β * ∑' s', (P sa.1 sa.2 s').toReal *
          Finset.univ.inf' Finset.univ_nonempty fun b ↦ Q (s', b) :=
  rfl

/-- Pointwise evaluation of `countableMdpBellmanQOp P c β Q` at state-action pair `sa`. -/
@[simp, grind =]
lemma countableMdpBellmanQOp_apply (P : S → A → PMF S) (c : S → A → ℝ) (β : ℝ)
    (Q : S × A → ℝ) (sa : S × A) :
    countableMdpBellmanQOp P c β Q sa =
      c sa.1 sa.2 +
        β * ∑' s', (P sa.1 sa.2 s').toReal *
          Finset.univ.inf' Finset.univ_nonempty fun b ↦ Q (s', b) :=
  rfl

lemma abs_countableMdpBellmanOp_le {P : S → A → PMF S} {c : S → A → ℝ} {L : ℝ}
    (hc : ∀ s a, |c s a| ≤ L) (β : ℝ) {V : S → ℝ} {M : ℝ} (hV : ∀ s, |V s| ≤ M) (s : S) :
    |countableMdpBellmanOp P c β V s| ≤ L + |β| * M := by
  have hle : ∀ a : A, |c s a + β * ∑' s', (P s a s').toReal * V s'| ≤ L + |β| * M := fun a ↦ by
    calc
      |c s a + β * ∑' s', (P s a s').toReal * V s'|
          ≤ |c s a| + |β * ∑' s', (P s a s').toReal * V s'| := abs_add_le _ _
      _ = |c s a| + |β| * |∑' s', (P s a s').toReal * V s'| := by rw [abs_mul]
      _ ≤ L + |β| * M := add_le_add (hc s a)
        (mul_le_mul_of_nonneg_left (abs_tsum_pmf_mul_le (P s a) hV) (abs_nonneg β))
  obtain ⟨a₀, _, ha₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun a ↦ c s a + β * ∑' s', (P s a s').toReal * V s')
  rw [countableMdpBellmanOp_apply, ha₀]
  exact hle a₀

lemma abs_countableMdpBellmanQOp_le {P : S → A → PMF S} {c : S → A → ℝ} {L : ℝ}
    (hc : ∀ s a, |c s a| ≤ L) (β : ℝ) {Q : S × A → ℝ} {M : ℝ} (hQ : ∀ sa, |Q sa| ≤ M)
    (sa : S × A) :
    |countableMdpBellmanQOp P c β Q sa| ≤ L + |β| * M := by
  have hinf : ∀ s', |Finset.univ.inf' Finset.univ_nonempty fun b ↦ Q (s', b)| ≤ M := fun s' ↦ by
    obtain ⟨b₀, _, hb₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun b ↦ Q (s', b))
    rw [hb₀]
    exact hQ (s', b₀)
  calc
    |countableMdpBellmanQOp P c β Q sa|
        ≤ |c sa.1 sa.2| + |β| * |∑' s', (P sa.1 sa.2 s').toReal *
            Finset.univ.inf' Finset.univ_nonempty fun b ↦ Q (s', b)| := by
          rw [countableMdpBellmanQOp_apply, ← abs_mul]
          exact abs_add_le _ _
    _ ≤ L + |β| * M := add_le_add (hc sa.1 sa.2)
      (mul_le_mul_of_nonneg_left (abs_tsum_pmf_mul_le (P sa.1 sa.2) hinf) (abs_nonneg β))

/-- Discrete topological wrapper equipping any type `α` with the discrete topology `⊥`. -/
structure DiscreteSpace (α : Type*) where
  /-- Underlying element in `α`. -/
  val : α

instance {α : Type*} : TopologicalSpace (DiscreteSpace α) := ⊥

instance {α : Type*} : DiscreteTopology (DiscreteSpace α) := ⟨rfl⟩

/-- Lifted Bellman state-value operator acting on the Banach space `DiscreteSpace S →ᵇ ℝ`
of bounded functions on `S` when `c` is uniformly bounded. -/
noncomputable def countableMdpBellmanOpBCF (P : S → A → PMF S) (c : S → A → ℝ) (β : ℝ)
    (hL : ∃ L, ∀ s a, |c s a| ≤ L) (V : DiscreteSpace S →ᵇ ℝ) :
    DiscreteSpace S →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun s : DiscreteSpace S ↦ countableMdpBellmanOp P c β (fun s' ↦ V ⟨s'⟩) s.val)
    (hL.choose + |β| * ‖V‖)
    fun s ↦ abs_countableMdpBellmanOp_le hL.choose_spec β (fun s' ↦ V.norm_coe_le_norm ⟨s'⟩) s.val

@[simp]
private lemma countableMdpBellmanOpBCF_apply (P : S → A → PMF S) (c : S → A → ℝ) (β : ℝ)
    (hL : ∃ L, ∀ s a, |c s a| ≤ L) (V : DiscreteSpace S →ᵇ ℝ) (s : DiscreteSpace S) :
    countableMdpBellmanOpBCF P c β hL V s =
      countableMdpBellmanOp P c β (fun s' ↦ V ⟨s'⟩) s.val :=
  congrFun (BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete _ _ _) s

/-- For `0 ≤ β < 1` and uniformly bounded costs, `countableMdpBellmanOpBCF` is a `β`-contraction
on `DiscreteSpace S →ᵇ ℝ`. -/
theorem contractingWith_countableMdpBellmanOpBCF (P : S → A → PMF S) (c : S → A → ℝ)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hL : ∃ L, ∀ s a, |c s a| ≤ L) :
    ContractingWith ⟨β, hβ₀⟩ (countableMdpBellmanOpBCF P c β hL) := by
  refine ⟨by exact_mod_cast hβ₁, LipschitzWith.of_dist_le_mul fun V₁ V₂ ↦ ?_⟩
  refine (BoundedContinuousFunction.dist_le (mul_nonneg hβ₀ dist_nonneg)).mpr fun s ↦ ?_
  simp only [countableMdpBellmanOpBCF_apply, countableMdpBellmanOp_apply]
  refine dist_inf'_le fun a ↦ ?_
  rw [Real.dist_eq, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg hβ₀]
  refine mul_le_mul_of_nonneg_left ?_ hβ₀
  have hsub : (∑' s', (P s.val a s').toReal * V₁ ⟨s'⟩) -
      (∑' s', (P s.val a s').toReal * V₂ ⟨s'⟩) =
      ∑' s', (P s.val a s').toReal * (V₁ ⟨s'⟩ - V₂ ⟨s'⟩) := by
    rw [← Summable.tsum_sub]
    · exact tsum_congr fun s' ↦ by rw [mul_sub]
    · exact summable_pmf_mul_of_bdd (P s.val a) fun s' ↦ V₁.norm_coe_le_norm ⟨s'⟩
    · exact summable_pmf_mul_of_bdd (P s.val a) fun s' ↦ V₂.norm_coe_le_norm ⟨s'⟩
  rw [hsub]
  exact abs_tsum_pmf_mul_le (P s.val a) fun s' ↦
    Real.dist_eq (V₁ ⟨s'⟩) (V₂ ⟨s'⟩) ▸
      BoundedContinuousFunction.dist_coe_le_dist (⟨s'⟩ : DiscreteSpace S)

/-- Lifted Bellman state-action `Q`-operator acting on `DiscreteSpace (S × A) →ᵇ ℝ` when `c`
is uniformly bounded. -/
noncomputable def countableMdpBellmanQOpBCF (P : S → A → PMF S) (c : S → A → ℝ) (β : ℝ)
    (hL : ∃ L, ∀ s a, |c s a| ≤ L) (Q : DiscreteSpace (S × A) →ᵇ ℝ) :
    DiscreteSpace (S × A) →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun sa : DiscreteSpace (S × A) ↦
      countableMdpBellmanQOp P c β (fun sa' ↦ Q ⟨sa'⟩) sa.val)
    (hL.choose + |β| * ‖Q‖)
    fun sa ↦ abs_countableMdpBellmanQOp_le hL.choose_spec β
      (fun sa' ↦ Q.norm_coe_le_norm ⟨sa'⟩) sa.val

@[simp]
private lemma countableMdpBellmanQOpBCF_apply (P : S → A → PMF S) (c : S → A → ℝ) (β : ℝ)
    (hL : ∃ L, ∀ s a, |c s a| ≤ L) (Q : DiscreteSpace (S × A) →ᵇ ℝ)
    (sa : DiscreteSpace (S × A)) :
    countableMdpBellmanQOpBCF P c β hL Q sa =
      countableMdpBellmanQOp P c β (fun sa' ↦ Q ⟨sa'⟩) sa.val :=
  congrFun (BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete _ _ _) sa

/-- For `0 ≤ β < 1` and uniformly bounded costs, `countableMdpBellmanQOpBCF` is a
`β`-contraction on `DiscreteSpace (S × A) →ᵇ ℝ`. -/
theorem contractingWith_countableMdpBellmanQOpBCF (P : S → A → PMF S) (c : S → A → ℝ)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hL : ∃ L, ∀ s a, |c s a| ≤ L) :
    ContractingWith ⟨β, hβ₀⟩ (countableMdpBellmanQOpBCF P c β hL) := by
  refine ⟨by exact_mod_cast hβ₁, LipschitzWith.of_dist_le_mul fun Q₁ Q₂ ↦ ?_⟩
  refine (BoundedContinuousFunction.dist_le (mul_nonneg hβ₀ dist_nonneg)).mpr fun sa ↦ ?_
  simp only [countableMdpBellmanQOpBCF_apply, countableMdpBellmanQOp_apply]
  rw [Real.dist_eq, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg hβ₀]
  refine mul_le_mul_of_nonneg_left ?_ hβ₀
  let v₁ : S → ℝ := fun s' ↦ Finset.univ.inf' Finset.univ_nonempty fun b ↦ Q₁ ⟨(s', b)⟩
  let v₂ : S → ℝ := fun s' ↦ Finset.univ.inf' Finset.univ_nonempty fun b ↦ Q₂ ⟨(s', b)⟩
  have hv₁ : ∀ s', |v₁ s'| ≤ ‖Q₁‖ := fun s' ↦ by
    obtain ⟨b₀, _, hb₀⟩ :=
      Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun b ↦ Q₁ ⟨(s', b)⟩)
    rw [show v₁ s' = Q₁ ⟨(s', b₀)⟩ from hb₀]
    exact Q₁.norm_coe_le_norm ⟨(s', b₀)⟩
  have hv₂ : ∀ s', |v₂ s'| ≤ ‖Q₂‖ := fun s' ↦ by
    obtain ⟨b₀, _, hb₀⟩ :=
      Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun b ↦ Q₂ ⟨(s', b)⟩)
    rw [show v₂ s' = Q₂ ⟨(s', b₀)⟩ from hb₀]
    exact Q₂.norm_coe_le_norm ⟨(s', b₀)⟩
  have hsub : (∑' s', (P sa.val.1 sa.val.2 s').toReal * v₁ s') -
      (∑' s', (P sa.val.1 sa.val.2 s').toReal * v₂ s') =
      ∑' s', (P sa.val.1 sa.val.2 s').toReal * (v₁ s' - v₂ s') := by
    rw [← Summable.tsum_sub]
    · exact tsum_congr fun s' ↦ by rw [mul_sub]
    · exact summable_pmf_mul_of_bdd (P sa.val.1 sa.val.2) hv₁
    · exact summable_pmf_mul_of_bdd (P sa.val.1 sa.val.2) hv₂
  rw [show (∑' s', (P sa.val.1 sa.val.2 s').toReal *
      Finset.univ.inf' Finset.univ_nonempty fun b ↦ Q₁ ⟨(s', b)⟩) -
      (∑' s', (P sa.val.1 sa.val.2 s').toReal *
      Finset.univ.inf' Finset.univ_nonempty fun b ↦ Q₂ ⟨(s', b)⟩) =
      ∑' s', (P sa.val.1 sa.val.2 s').toReal * (v₁ s' - v₂ s') from hsub]
  exact abs_tsum_pmf_mul_le (P sa.val.1 sa.val.2) fun s' ↦
    Real.dist_eq (v₁ s') (v₂ s') ▸ dist_inf'_le fun b ↦
      BoundedContinuousFunction.dist_coe_le_dist (⟨(s', b)⟩ : DiscreteSpace (S × A))

/-- Optimal discounted state-value function $V^* : S \to \mathbb{R}$ for a countable-state MDP,
defined via the unique Banach fixed point on `DiscreteSpace S →ᵇ ℝ` when `0 ≤ β < 1` and `c`
is uniformly bounded (and `0` outside that regime). -/
noncomputable def countableMdpOptimalValue (P : S → A → PMF S) (c : S → A → ℝ) (β : ℝ) :
    S → ℝ := by
  classical
  exact if h : 0 ≤ β ∧ β < 1 ∧ ∃ L, ∀ s a, |c s a| ≤ L then
    fun s ↦ ((contractingWith_countableMdpBellmanOpBCF P c h.1 h.2.1 h.2.2).fixedPoint
      (countableMdpBellmanOpBCF P c β h.2.2)) ⟨s⟩
  else 0

/-- Definitional formula for `countableMdpOptimalValue P c β`. -/
lemma countableMdpOptimalValue_def (P : S → A → PMF S) (c : S → A → ℝ) (β : ℝ) :
    countableMdpOptimalValue P c β = by
      classical
      exact if h : 0 ≤ β ∧ β < 1 ∧ ∃ L, ∀ s a, |c s a| ≤ L then
        fun s ↦ ((contractingWith_countableMdpBellmanOpBCF P c h.1 h.2.1 h.2.2).fixedPoint
          (countableMdpBellmanOpBCF P c β h.2.2)) ⟨s⟩
      else 0 :=
  rfl

/-- Pointwise evaluation of `countableMdpOptimalValue P c β` at state `s`. -/
@[simp, grind =]
lemma countableMdpOptimalValue_apply (P : S → A → PMF S) (c : S → A → ℝ) (β : ℝ) (s : S) :
    countableMdpOptimalValue P c β s = by
      classical
      exact if h : 0 ≤ β ∧ β < 1 ∧ ∃ L, ∀ s' a, |c s' a| ≤ L then
        ((contractingWith_countableMdpBellmanOpBCF P c h.1 h.2.1 h.2.2).fixedPoint
          (countableMdpBellmanOpBCF P c β h.2.2)) ⟨s⟩
      else 0 := by
  classical
  rw [countableMdpOptimalValue_def]
  split_ifs <;> rfl

private lemma countableMdpOptimalValue_eq_fixedPoint (P : S → A → PMF S) (c : S → A → ℝ)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hL : ∃ L, ∀ s a, |c s a| ≤ L) :
    countableMdpOptimalValue P c β =
      fun s ↦ ((contractingWith_countableMdpBellmanOpBCF P c hβ₀ hβ₁ hL).fixedPoint
        (countableMdpBellmanOpBCF P c β hL)) ⟨s⟩ := by
  classical
  ext s
  rw [countableMdpOptimalValue_apply]
  split_ifs with h
  · rfl
  · exact absurd ⟨hβ₀, hβ₁, hL⟩ h

/-- Fixed-point equation $T V^* = V^*$ for the countable-state optimal value function. -/
theorem countableMdpBellmanOp_optimalValue (P : S → A → PMF S) (c : S → A → ℝ)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hL : ∃ L, ∀ s a, |c s a| ≤ L) :
    countableMdpBellmanOp P c β (countableMdpOptimalValue P c β) =
      countableMdpOptimalValue P c β := by
  rw [countableMdpOptimalValue_eq_fixedPoint P c hβ₀ hβ₁ hL]
  ext s
  have hfp := (contractingWith_countableMdpBellmanOpBCF P c hβ₀ hβ₁ hL).fixedPoint_isFixedPt
  have hpt := congrArg (fun f : DiscreteSpace S →ᵇ ℝ ↦ f ⟨s⟩) hfp
  rwa [countableMdpBellmanOpBCF_apply] at hpt

/-- Uniqueness of the countable-state Bellman fixed point among uniformly bounded functions. -/
theorem eq_countableMdpOptimalValue_of_fixedPt (P : S → A → PMF S) (c : S → A → ℝ)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hL : ∃ L, ∀ s a, |c s a| ≤ L)
    {V : S → ℝ} (hM : ∃ M, ∀ s, |V s| ≤ M) (hV : countableMdpBellmanOp P c β V = V) :
    V = countableMdpOptimalValue P c β := by
  let Vb : DiscreteSpace S →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
      (fun x : DiscreteSpace S ↦ V x.val) hM.choose fun x ↦ hM.choose_spec x.val
  have hVb : ∀ s' : S, Vb ⟨s'⟩ = V s' := fun s' ↦
    congrFun (BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete _ _ _)
      (⟨s'⟩ : DiscreteSpace S)
  have hfp : countableMdpBellmanOpBCF P c β hL Vb = Vb := by
    ext x
    rw [countableMdpBellmanOpBCF_apply, hVb x.val]
    simp_rw [hVb]
    exact congr_fun hV x.val
  have huniq :=
    (contractingWith_countableMdpBellmanOpBCF P c hβ₀ hβ₁ hL).fixedPoint_unique hfp
  rw [countableMdpOptimalValue_eq_fixedPoint P c hβ₀ hβ₁ hL]
  ext s
  rw [← hVb s]
  exact congrArg (fun f : DiscreteSpace S →ᵇ ℝ ↦ f ⟨s⟩) huniq

/-- Uniform bound $|V^*(s)| \le L / (1 - \beta)$ on the countable-state optimal value function. -/
theorem abs_countableMdpOptimalValue_le (P : S → A → PMF S) (c : S → A → ℝ)
    {β L : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hc : ∀ s a, |c s a| ≤ L) (s : S) :
    |countableMdpOptimalValue P c β s| ≤ L / (1 - β) := by
  let Vstar :=
    (contractingWith_countableMdpBellmanOpBCF P c hβ₀ hβ₁ ⟨L, hc⟩).fixedPoint
      (countableMdpBellmanOpBCF P c β ⟨L, hc⟩)
  have hL₀ : 0 ≤ L := (abs_nonneg (c s (Classical.arbitrary A))).trans (hc s _)
  have hnorm_nonneg : 0 ≤ L + β * ‖Vstar‖ := by positivity
  have hnorm : ‖Vstar‖ ≤ L + β * ‖Vstar‖ := by
    rw [BoundedContinuousFunction.norm_le hnorm_nonneg]
    intro x
    have hfp : Vstar x = countableMdpBellmanOpBCF P c β ⟨L, hc⟩ Vstar x :=
      congrArg (fun f : DiscreteSpace S →ᵇ ℝ ↦ f x)
        (contractingWith_countableMdpBellmanOpBCF P c hβ₀ hβ₁ ⟨L, hc⟩).fixedPoint_isFixedPt.symm
    rw [Real.norm_eq_abs, hfp, countableMdpBellmanOpBCF_apply]
    simpa only [abs_of_nonneg hβ₀] using
      abs_countableMdpBellmanOp_le hc β (fun s' ↦ Vstar.norm_coe_le_norm ⟨s'⟩) x.val
  have h1β : 0 < 1 - β := sub_pos.mpr hβ₁
  have hVnorm : ‖Vstar‖ ≤ L / (1 - β) := by
    rw [le_div_iff₀ h1β]
    linarith
  rw [countableMdpOptimalValue_eq_fixedPoint P c hβ₀ hβ₁ ⟨L, hc⟩]
  exact (Real.norm_eq_abs (Vstar ⟨s⟩) ▸ Vstar.norm_coe_le_norm ⟨s⟩).trans hVnorm

/-- Optimal discounted state-action $Q$-value function $Q^* : S \times A \to \mathbb{R}$ for a
countable-state MDP, defined via the unique Banach fixed point on `DiscreteSpace (S × A) →ᵇ ℝ` when
`0 ≤ β < 1` and `c` is uniformly bounded (and `0` outside that regime). -/
noncomputable def countableMdpOptimalQValue (P : S → A → PMF S) (c : S → A → ℝ) (β : ℝ) :
    S × A → ℝ := by
  classical
  exact if h : 0 ≤ β ∧ β < 1 ∧ ∃ L, ∀ s a, |c s a| ≤ L then
    fun sa ↦ ((contractingWith_countableMdpBellmanQOpBCF P c h.1 h.2.1 h.2.2).fixedPoint
      (countableMdpBellmanQOpBCF P c β h.2.2)) ⟨sa⟩
  else 0

/-- Definitional formula for `countableMdpOptimalQValue P c β`. -/
lemma countableMdpOptimalQValue_def (P : S → A → PMF S) (c : S → A → ℝ) (β : ℝ) :
    countableMdpOptimalQValue P c β = by
      classical
      exact if h : 0 ≤ β ∧ β < 1 ∧ ∃ L, ∀ s a, |c s a| ≤ L then
        fun sa ↦ ((contractingWith_countableMdpBellmanQOpBCF P c h.1 h.2.1 h.2.2).fixedPoint
          (countableMdpBellmanQOpBCF P c β h.2.2)) ⟨sa⟩
      else 0 :=
  rfl

/-- Pointwise evaluation of `countableMdpOptimalQValue P c β` at state-action pair `sa`. -/
@[simp, grind =]
lemma countableMdpOptimalQValue_apply (P : S → A → PMF S) (c : S → A → ℝ) (β : ℝ)
    (sa : S × A) :
    countableMdpOptimalQValue P c β sa = by
      classical
      exact if h : 0 ≤ β ∧ β < 1 ∧ ∃ L, ∀ s a, |c s a| ≤ L then
        ((contractingWith_countableMdpBellmanQOpBCF P c h.1 h.2.1 h.2.2).fixedPoint
          (countableMdpBellmanQOpBCF P c β h.2.2)) ⟨sa⟩
      else 0 := by
  classical
  rw [countableMdpOptimalQValue_def]
  split_ifs <;> rfl

private lemma countableMdpOptimalQValue_eq_fixedPoint (P : S → A → PMF S) (c : S → A → ℝ)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hL : ∃ L, ∀ s a, |c s a| ≤ L) :
    countableMdpOptimalQValue P c β =
      fun sa ↦ ((contractingWith_countableMdpBellmanQOpBCF P c hβ₀ hβ₁ hL).fixedPoint
        (countableMdpBellmanQOpBCF P c β hL)) ⟨sa⟩ := by
  classical
  ext sa
  rw [countableMdpOptimalQValue_apply]
  split_ifs with h
  · rfl
  · exact absurd ⟨hβ₀, hβ₁, hL⟩ h

/-- Fixed-point equation $G Q^* = Q^*$ for the countable-state optimal $Q$-value function. -/
theorem countableMdpBellmanQOp_optimalQValue (P : S → A → PMF S) (c : S → A → ℝ)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hL : ∃ L, ∀ s a, |c s a| ≤ L) :
    countableMdpBellmanQOp P c β (countableMdpOptimalQValue P c β) =
      countableMdpOptimalQValue P c β := by
  rw [countableMdpOptimalQValue_eq_fixedPoint P c hβ₀ hβ₁ hL]
  ext sa
  have hfp := (contractingWith_countableMdpBellmanQOpBCF P c hβ₀ hβ₁ hL).fixedPoint_isFixedPt
  have hpt := congrArg (fun f : DiscreteSpace (S × A) →ᵇ ℝ ↦ f ⟨sa⟩) hfp
  rwa [countableMdpBellmanQOpBCF_apply] at hpt

/-- Uniqueness of the countable-state Bellman $Q$-value fixed point among uniformly bounded
functions. -/
theorem eq_countableMdpOptimalQValue_of_fixedPt (P : S → A → PMF S) (c : S → A → ℝ)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hL : ∃ L, ∀ s a, |c s a| ≤ L)
    {Q : S × A → ℝ} (hM : ∃ M, ∀ sa, |Q sa| ≤ M)
    (hQ : countableMdpBellmanQOp P c β Q = Q) :
    Q = countableMdpOptimalQValue P c β := by
  let Qb : DiscreteSpace (S × A) →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
      (fun x : DiscreteSpace (S × A) ↦ Q x.val) hM.choose fun x ↦ hM.choose_spec x.val
  have hQb : ∀ sa' : S × A, Qb ⟨sa'⟩ = Q sa' := fun sa' ↦
    congrFun (BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete _ _ _)
      (⟨sa'⟩ : DiscreteSpace (S × A))
  have hfp : countableMdpBellmanQOpBCF P c β hL Qb = Qb := by
    ext x
    rw [countableMdpBellmanQOpBCF_apply, hQb x.val]
    simp_rw [hQb]
    exact congr_fun hQ x.val
  have huniq :=
    (contractingWith_countableMdpBellmanQOpBCF P c hβ₀ hβ₁ hL).fixedPoint_unique hfp
  rw [countableMdpOptimalQValue_eq_fixedPoint P c hβ₀ hβ₁ hL]
  ext sa
  rw [← hQb sa]
  exact congrArg (fun f : DiscreteSpace (S × A) →ᵇ ℝ ↦ f ⟨sa⟩) huniq

/-- Exact state-value/$Q$-value duality for countable-state discounted MDPs:
$V^*(s) = \min_{a \in A} Q^*(s, a)$. -/
theorem countableMdpOptimalValue_eq_inf_optimalQValue (P : S → A → PMF S) (c : S → A → ℝ)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hL : ∃ L, ∀ s a, |c s a| ≤ L) (s : S) :
    countableMdpOptimalValue P c β s =
      Finset.univ.inf' Finset.univ_nonempty fun a ↦ countableMdpOptimalQValue P c β (s, a) := by
  let Qstar :=
    (contractingWith_countableMdpBellmanQOpBCF P c hβ₀ hβ₁ hL).fixedPoint
      (countableMdpBellmanQOpBCF P c β hL)
  let V_Q : S → ℝ := fun u ↦
    Finset.univ.inf' Finset.univ_nonempty fun a ↦ countableMdpOptimalQValue P c β (u, a)
  have hbdd : ∃ M, ∀ u, |V_Q u| ≤ M := by
    refine ⟨‖Qstar‖, fun u ↦ ?_⟩
    obtain ⟨a₀, _, ha₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun a ↦ countableMdpOptimalQValue P c β (u, a))
    rw [show V_Q u = countableMdpOptimalQValue P c β (u, a₀) from ha₀,
      countableMdpOptimalQValue_eq_fixedPoint P c hβ₀ hβ₁ hL]
    exact Real.norm_eq_abs (Qstar ⟨(u, a₀)⟩) ▸ Qstar.norm_coe_le_norm ⟨(u, a₀)⟩
  have hfp : countableMdpBellmanOp P c β V_Q = V_Q := by
    ext u
    simp only [countableMdpBellmanOp_apply, V_Q]
    congr 1
    ext a
    simpa only [countableMdpBellmanQOp_apply] using
      congr_fun (countableMdpBellmanQOp_optimalQValue P c hβ₀ hβ₁ hL) (u, a)
  exact (congr_fun (eq_countableMdpOptimalValue_of_fixedPt P c hβ₀ hβ₁ hL hbdd hfp) s).symm

/-- Exact $Q$-value/state-value duality for countable-state discounted MDPs:
$Q^*(s, a) = c(s, a) + \beta \sum_{s' \in S} P(s' \mid s, a)\,V^*(s')$. -/
theorem countableMdpOptimalQValue_eq (P : S → A → PMF S) (c : S → A → ℝ)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hL : ∃ L, ∀ s a, |c s a| ≤ L) (s : S) (a : A) :
    countableMdpOptimalQValue P c β (s, a) =
      c s a + β * ∑' s', (P s a s').toReal * countableMdpOptimalValue P c β s' := by
  rw [← congr_fun (countableMdpBellmanQOp_optimalQValue P c hβ₀ hβ₁ hL) (s, a),
    countableMdpBellmanQOp_apply]
  congr 2
  exact tsum_congr fun s' ↦ by
    rw [countableMdpOptimalValue_eq_inf_optimalQValue P c hβ₀ hβ₁ hL s']

/-- Canonical greedy stationary decision rule $\pi^* : S \to A$ selecting at each state $s \in S$
an action attaining $\min_{a \in A} Q^*(s, a)$. -/
noncomputable def countableMdpGreedyRule (P : S → A → PMF S) (c : S → A → ℝ) (β : ℝ) (s : S) :
    A :=
  (Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun a ↦ countableMdpOptimalQValue P c β (s, a))).choose

/-- Definitional formula for `countableMdpGreedyRule P c β`. -/
lemma countableMdpGreedyRule_def (P : S → A → PMF S) (c : S → A → ℝ) (β : ℝ) :
    countableMdpGreedyRule P c β = fun s ↦
      (Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun a ↦ countableMdpOptimalQValue P c β (s, a))).choose :=
  rfl

/-- Pointwise evaluation of `countableMdpGreedyRule P c β` at state `s`. -/
@[simp, grind =]
lemma countableMdpGreedyRule_apply (P : S → A → PMF S) (c : S → A → ℝ) (β : ℝ) (s : S) :
    countableMdpGreedyRule P c β s =
      (Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun a ↦ countableMdpOptimalQValue P c β (s, a))).choose :=
  rfl

/-- At every state $s \in S$, `countableMdpGreedyRule P c β s` attains
$\min_{a \in A} Q^*(s, a)$. -/
theorem countableMdpOptimalQValue_greedyRule (P : S → A → PMF S) (c : S → A → ℝ) (β : ℝ) (s : S) :
    countableMdpOptimalQValue P c β (s, countableMdpGreedyRule P c β s) =
      Finset.univ.inf' Finset.univ_nonempty fun a ↦ countableMdpOptimalQValue P c β (s, a) :=
  (Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun a ↦ countableMdpOptimalQValue P c β (s, a))).choose_spec.2.symm

end CountableMdpBellman

section CountableMdpStrategies

/-- History-dependent randomized causal MDP strategy: at stage $t \in \mathbb{N}$, maps observed
state history $h : \mathrm{Fin}(t + 1) \to S$ to an action distribution in `PMF A`. -/
def RandCausalMdpStrategy (S A : Type*) : Type _ :=
  ∀ t : ℕ, (Fin (t + 1) → S) → PMF A

/-- Embed a deterministic history-dependent strategy $d_t : (\mathrm{Fin}(t + 1) \to S) \to A$
into `RandCausalMdpStrategy S A`. -/
noncomputable def RandCausalMdpStrategy.ofDeterministic {S A : Type*}
    (d : ∀ t : ℕ, (Fin (t + 1) → S) → A) : RandCausalMdpStrategy S A :=
  fun t h ↦ PMF.pure (d t h)

/-- Definitional formula for `RandCausalMdpStrategy.ofDeterministic d`. -/
lemma RandCausalMdpStrategy.ofDeterministic_def {S A : Type*}
    (d : ∀ t : ℕ, (Fin (t + 1) → S) → A) :
    RandCausalMdpStrategy.ofDeterministic d = fun t h ↦ PMF.pure (d t h) :=
  rfl

/-- Pointwise evaluation of `RandCausalMdpStrategy.ofDeterministic d`. -/
@[simp, grind =]
lemma RandCausalMdpStrategy.ofDeterministic_apply {S A : Type*}
    (d : ∀ t : ℕ, (Fin (t + 1) → S) → A) (t : ℕ) (h : Fin (t + 1) → S) :
    RandCausalMdpStrategy.ofDeterministic d t h = PMF.pure (d t h) :=
  rfl

/-- Embed a deterministic stationary decision rule $\pi : S \to A$ into
`RandCausalMdpStrategy S A` by evaluating $\pi$ at the current state $h(\mathrm{last}\,t)$. -/
noncomputable def RandCausalMdpStrategy.ofStationary {S A : Type*} (π : S → A) :
    RandCausalMdpStrategy S A :=
  fun t h ↦ PMF.pure (π (h (Fin.last t)))

/-- Definitional formula for `RandCausalMdpStrategy.ofStationary π`. -/
lemma RandCausalMdpStrategy.ofStationary_def {S A : Type*} (π : S → A) :
    RandCausalMdpStrategy.ofStationary π = fun t h ↦ PMF.pure (π (h (Fin.last t))) :=
  rfl

/-- Pointwise evaluation of `RandCausalMdpStrategy.ofStationary π`. -/
@[simp, grind =]
lemma RandCausalMdpStrategy.ofStationary_apply {S A : Type*} (π : S → A) (t : ℕ)
    (h : Fin (t + 1) → S) :
    RandCausalMdpStrategy.ofStationary π t h = PMF.pure (π (h (Fin.last t))) :=
  rfl

/-- Embed a randomized stationary policy $\pi : S \to \mathrm{PMF}\,A$ into
`RandCausalMdpStrategy S A`. -/
def RandCausalMdpStrategy.ofStationaryPMF {S A : Type*} (π : S → PMF A) :
    RandCausalMdpStrategy S A :=
  fun t h ↦ π (h (Fin.last t))

/-- Definitional formula for `RandCausalMdpStrategy.ofStationaryPMF π`. -/
lemma RandCausalMdpStrategy.ofStationaryPMF_def {S A : Type*} (π : S → PMF A) :
    RandCausalMdpStrategy.ofStationaryPMF π = fun t h ↦ π (h (Fin.last t)) :=
  rfl

/-- Pointwise evaluation of `RandCausalMdpStrategy.ofStationaryPMF π`. -/
@[simp, grind =]
lemma RandCausalMdpStrategy.ofStationaryPMF_apply {S A : Type*} (π : S → PMF A) (t : ℕ)
    (h : Fin (t + 1) → S) :
    RandCausalMdpStrategy.ofStationaryPMF π t h = π (h (Fin.last t)) :=
  rfl

/-- Finite-horizon state-trajectory law on $\mathrm{Fin}(t + 1) \to S$ induced by initial state
distribution $\mu_0$, transition kernel $P$, and causal strategy $\sigma$. -/
noncomputable def countableMdpTrajLaw {S A : Type*} (μ₀ : PMF S) (P : S → A → PMF S)
    (σ : RandCausalMdpStrategy S A) : ∀ t : ℕ, PMF (Fin (t + 1) → S)
  | 0 => μ₀.map fun s _ ↦ s
  | t + 1 =>
    (countableMdpTrajLaw μ₀ P σ t).bind fun h ↦
      (σ t h).bind fun a ↦
        (P (h (Fin.last t)) a).map fun s' ↦ Fin.snoc h s'

/-- Base case $t = 0$ of `countableMdpTrajLaw`. -/
@[simp, grind =]
lemma countableMdpTrajLaw_zero {S A : Type*} (μ₀ : PMF S) (P : S → A → PMF S)
    (σ : RandCausalMdpStrategy S A) :
    countableMdpTrajLaw μ₀ P σ 0 = μ₀.map fun s _ ↦ s :=
  rfl

/-- Inductive step $t + 1$ of `countableMdpTrajLaw`. -/
@[simp, grind =]
lemma countableMdpTrajLaw_succ {S A : Type*} (μ₀ : PMF S) (P : S → A → PMF S)
    (σ : RandCausalMdpStrategy S A) (t : ℕ) :
    countableMdpTrajLaw μ₀ P σ (t + 1) =
      (countableMdpTrajLaw μ₀ P σ t).bind fun h ↦
        (σ t h).bind fun a ↦
          (P (h (Fin.last t)) a).map fun s' ↦ Fin.snoc h s' :=
  rfl

/-- Expected stage-$t$ cost under initial state distribution $\mu_0$, transition kernel $P$,
stage cost $c$, and causal strategy $\sigma$. -/
noncomputable def countableMdpStageCost {S A : Type*} [Fintype A] (μ₀ : PMF S)
    (P : S → A → PMF S) (c : S → A → ℝ) (σ : RandCausalMdpStrategy S A) (t : ℕ) : ℝ :=
  ∑' h : Fin (t + 1) → S,
    (countableMdpTrajLaw μ₀ P σ t h).toReal *
      ∑ a : A, (σ t h a).toReal * c (h (Fin.last t)) a

/-- Definitional formula for `countableMdpStageCost`. -/
lemma countableMdpStageCost_def {S A : Type*} [Fintype A] (μ₀ : PMF S) (P : S → A → PMF S)
    (c : S → A → ℝ) (σ : RandCausalMdpStrategy S A) (t : ℕ) :
    countableMdpStageCost μ₀ P c σ t =
      ∑' h : Fin (t + 1) → S,
        (countableMdpTrajLaw μ₀ P σ t h).toReal *
          ∑ a : A, (σ t h a).toReal * c (h (Fin.last t)) a :=
  rfl

/-- Pointwise evaluation of `countableMdpStageCost`. -/
@[simp, grind =]
lemma countableMdpStageCost_apply {S A : Type*} [Fintype A] (μ₀ : PMF S) (P : S → A → PMF S)
    (c : S → A → ℝ) (σ : RandCausalMdpStrategy S A) (t : ℕ) :
    countableMdpStageCost μ₀ P c σ t =
      ∑' h : Fin (t + 1) → S,
        (countableMdpTrajLaw μ₀ P σ t h).toReal *
          ∑ a : A, (σ t h a).toReal * c (h (Fin.last t)) a :=
  rfl

/-- Infinite-horizon $\beta$-discounted expected cost of causal strategy $\sigma$ starting from
initial state distribution $\mu_0$. -/
noncomputable def countableMdpDiscountedCost {S A : Type*} [Fintype A] (μ₀ : PMF S)
    (P : S → A → PMF S) (c : S → A → ℝ) (β : ℝ) (σ : RandCausalMdpStrategy S A) : ℝ :=
  ∑' t : ℕ, β ^ t * countableMdpStageCost μ₀ P c σ t

/-- Definitional formula for `countableMdpDiscountedCost`. -/
lemma countableMdpDiscountedCost_def {S A : Type*} [Fintype A] (μ₀ : PMF S) (P : S → A → PMF S)
    (c : S → A → ℝ) (β : ℝ) (σ : RandCausalMdpStrategy S A) :
    countableMdpDiscountedCost μ₀ P c β σ =
      ∑' t : ℕ, β ^ t * countableMdpStageCost μ₀ P c σ t :=
  rfl

/-- Pointwise evaluation of `countableMdpDiscountedCost`. -/
@[simp, grind =]
lemma countableMdpDiscountedCost_apply {S A : Type*} [Fintype A] (μ₀ : PMF S)
    (P : S → A → PMF S) (c : S → A → ℝ) (β : ℝ) (σ : RandCausalMdpStrategy S A) :
    countableMdpDiscountedCost μ₀ P c β σ =
      ∑' t : ℕ, β ^ t * countableMdpStageCost μ₀ P c σ t :=
  rfl

/-- Uniform stage-cost bound: if $|c(s, a)| \le L$ everywhere, then every stage cost satisfies
$|\mathrm{stageCost}(t)| \le L$. -/
theorem abs_countableMdpStageCost_le {S A : Type*} [Fintype A] (μ₀ : PMF S) (P : S → A → PMF S)
    {c : S → A → ℝ} {L : ℝ} (hc : ∀ s a, |c s a| ≤ L) (σ : RandCausalMdpStrategy S A) (t : ℕ) :
    |countableMdpStageCost μ₀ P c σ t| ≤ L := by
  obtain ⟨h₀, _⟩ := (countableMdpTrajLaw μ₀ P σ t).support_nonempty
  obtain ⟨a₀, _⟩ := (σ t h₀).support_nonempty
  have hL₀ : 0 ≤ L := (abs_nonneg (c (h₀ (Fin.last t)) a₀)).trans (hc _ _)
  rw [countableMdpStageCost_apply]
  refine abs_tsum_pmf_mul_le (countableMdpTrajLaw μ₀ P σ t) fun h ↦ ?_
  calc
    |∑ a : A, (σ t h a).toReal * c (h (Fin.last t)) a|
        ≤ ∑ a : A, |(σ t h a).toReal * c (h (Fin.last t)) a| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a : A, (σ t h a).toReal * |c (h (Fin.last t)) a| :=
      Finset.sum_congr rfl fun a _ ↦ by rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ ≤ ∑ a : A, (σ t h a).toReal * L :=
      Finset.sum_le_sum fun a _ ↦
        mul_le_mul_of_nonneg_left (hc _ _) ENNReal.toReal_nonneg
    _ = L := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

/-- Absolute summability of the infinite-horizon discounted cost series for $0 \le \beta < 1$ and
uniformly bounded stage costs. -/
theorem summable_countableMdpDiscountedCost {S A : Type*} [Fintype A] (μ₀ : PMF S)
    (P : S → A → PMF S) {c : S → A → ℝ} (hL : ∃ L, ∀ s a, |c s a| ≤ L)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (σ : RandCausalMdpStrategy S A) :
    Summable fun t : ℕ ↦ β ^ t * countableMdpStageCost μ₀ P c σ t := by
  obtain ⟨L, hc⟩ := hL
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hβ₀ hβ₁).mul_right L) fun t ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ₀ t)]
  exact mul_le_mul_of_nonneg_left (abs_countableMdpStageCost_le μ₀ P hc σ t) (pow_nonneg hβ₀ t)

/-- Uniform discounted-cost bound $|J^\sigma(\mu_0)| \le L / (1 - \beta)$. -/
theorem abs_countableMdpDiscountedCost_le {S A : Type*} [Fintype A] (μ₀ : PMF S)
    (P : S → A → PMF S) {c : S → A → ℝ} {L : ℝ} (hc : ∀ s a, |c s a| ≤ L)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (σ : RandCausalMdpStrategy S A) :
    |countableMdpDiscountedCost μ₀ P c β σ| ≤ L / (1 - β) := by
  have hsum := summable_countableMdpDiscountedCost μ₀ P ⟨L, hc⟩ hβ₀ hβ₁ σ
  calc
    |countableMdpDiscountedCost μ₀ P c β σ|
        ≤ ∑' t : ℕ, ‖β ^ t * countableMdpStageCost μ₀ P c σ t‖ :=
          norm_tsum_le_tsum_norm hsum.norm
    _ = ∑' t : ℕ, β ^ t * |countableMdpStageCost μ₀ P c σ t| :=
      tsum_congr fun t ↦ by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ₀ t)]
    _ ≤ ∑' t : ℕ, β ^ t * L :=
      Summable.tsum_le_tsum
        (fun t ↦ mul_le_mul_of_nonneg_left (abs_countableMdpStageCost_le μ₀ P hc σ t)
          (pow_nonneg hβ₀ t))
        (hsum.norm.congr fun t ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ₀ t)])
        ((summable_geometric_of_lt_one hβ₀ hβ₁).mul_right L)
    _ = L / (1 - β) := by
      rw [tsum_mul_right, tsum_geometric_of_lt_one hβ₀ hβ₁, div_eq_mul_inv, mul_comm]

private lemma countableMdpDiscountedCost_tail_le {S A : Type*} [Fintype A] (μ : PMF S)
    (P : S → A → PMF S) (c : S → A → ℝ) {L : ℝ} (hc : ∀ s a, |c s a| ≤ L)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (σ : RandCausalMdpStrategy S A) (N : ℕ) :
    |∑' k : ℕ, β ^ (k + N) * countableMdpStageCost μ P c σ (k + N)| ≤
      L * β ^ N / (1 - β) := by
  have hs := summable_countableMdpDiscountedCost μ P ⟨L, hc⟩ hβ₀ hβ₁ σ
  have hsh : Summable fun k : ℕ ↦ β ^ (k + N) * countableMdpStageCost μ P c σ (k + N) :=
    (summable_nat_add_iff N).mpr hs
  calc
    |∑' k : ℕ, β ^ (k + N) * countableMdpStageCost μ P c σ (k + N)|
        ≤ ∑' k : ℕ, ‖β ^ (k + N) * countableMdpStageCost μ P c σ (k + N)‖ :=
          norm_tsum_le_tsum_norm hsh.norm
    _ = ∑' k : ℕ, β ^ (k + N) * |countableMdpStageCost μ P c σ (k + N)| :=
      tsum_congr fun k ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ₀ _)]
    _ ≤ ∑' k : ℕ, (L * β ^ N) * β ^ k :=
      Summable.tsum_le_tsum
        (fun k ↦ by
          calc
            β ^ (k + N) * |countableMdpStageCost μ P c σ (k + N)|
                = (β ^ N * |countableMdpStageCost μ P c σ (k + N)|) * β ^ k := by ring
            _ ≤ (β ^ N * L) * β ^ k := by
              gcongr
              exact abs_countableMdpStageCost_le μ P hc σ (k + N)
            _ = (L * β ^ N) * β ^ k := by ring)
        (hsh.norm.congr fun k ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ₀ _)])
        ((summable_geometric_of_lt_one hβ₀ hβ₁).mul_left (L * β ^ N))
    _ = L * β ^ N / (1 - β) := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hβ₀ hβ₁, div_eq_mul_inv]

/-- Finite-horizon agreement error bound: if two countable MDPs/strategies have identical stage
costs for all $t < N$ and both have stage costs bounded by $L$, then their discounted costs differ
by at most $2 L \beta^N / (1 - \beta)$. -/
theorem abs_countableMdpDiscountedCost_sub_le_of_stageCost_eq
    {S₁ A₁ S₂ A₂ : Type*} [Fintype A₁] [Fintype A₂]
    (μ₁ : PMF S₁) (P₁ : S₁ → A₁ → PMF S₁) {c₁ : S₁ → A₁ → ℝ}
    (μ₂ : PMF S₂) (P₂ : S₂ → A₂ → PMF S₂) {c₂ : S₂ → A₂ → ℝ}
    {L : ℝ} (hc₁ : ∀ s a, |c₁ s a| ≤ L) (hc₂ : ∀ s a, |c₂ s a| ≤ L)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (σ₁ : RandCausalMdpStrategy S₁ A₁) (σ₂ : RandCausalMdpStrategy S₂ A₂)
    {N : ℕ} (heq : ∀ t < N, countableMdpStageCost μ₁ P₁ c₁ σ₁ t =
      countableMdpStageCost μ₂ P₂ c₂ σ₂ t) :
    |countableMdpDiscountedCost μ₁ P₁ c₁ β σ₁ - countableMdpDiscountedCost μ₂ P₂ c₂ β σ₂| ≤
      2 * L * β ^ N / (1 - β) := by
  have hs₁ := summable_countableMdpDiscountedCost μ₁ P₁ ⟨L, hc₁⟩ hβ₀ hβ₁ σ₁
  have hs₂ := summable_countableMdpDiscountedCost μ₂ P₂ ⟨L, hc₂⟩ hβ₀ hβ₁ σ₂
  have hsplit₁ := (hs₁.sum_add_tsum_nat_add N).symm
  have hsplit₂ := (hs₂.sum_add_tsum_nat_add N).symm
  rw [countableMdpDiscountedCost_apply, countableMdpDiscountedCost_apply, hsplit₁, hsplit₂]
  have hpref : ∑ t ∈ Finset.range N, β ^ t * countableMdpStageCost μ₁ P₁ c₁ σ₁ t =
      ∑ t ∈ Finset.range N, β ^ t * countableMdpStageCost μ₂ P₂ c₂ σ₂ t :=
    Finset.sum_congr rfl fun t ht ↦ by rw [heq t (Finset.mem_range.mp ht)]
  rw [hpref, add_sub_add_left_eq_sub]
  calc
    |(∑' k : ℕ, β ^ (k + N) * countableMdpStageCost μ₁ P₁ c₁ σ₁ (k + N)) -
        (∑' k : ℕ, β ^ (k + N) * countableMdpStageCost μ₂ P₂ c₂ σ₂ (k + N))|
        ≤ |∑' k : ℕ, β ^ (k + N) * countableMdpStageCost μ₁ P₁ c₁ σ₁ (k + N)| +
          |∑' k : ℕ, β ^ (k + N) * countableMdpStageCost μ₂ P₂ c₂ σ₂ (k + N)| := abs_sub _ _
    _ ≤ L * β ^ N / (1 - β) + L * β ^ N / (1 - β) :=
      add_le_add
        (countableMdpDiscountedCost_tail_le μ₁ P₁ c₁ hc₁ hβ₀ hβ₁ σ₁ N)
        (countableMdpDiscountedCost_tail_le μ₂ P₂ c₂ hc₂ hβ₀ hβ₁ σ₂ N)
    _ = 2 * L * β ^ N / (1 - β) := by ring

private noncomputable def countableMdpTerminalValue {S A : Type*} (μ₀ : PMF S)
    (P : S → A → PMF S) (σ : RandCausalMdpStrategy S A) (V : S → ℝ) (N : ℕ) : ℝ :=
  ∑' h : Fin (N + 1) → S, (countableMdpTrajLaw μ₀ P σ N h).toReal * V (h (Fin.last N))

private lemma countableMdpTerminalValue_zero_pure {S A : Type*} (s : S) (P : S → A → PMF S)
    (σ : RandCausalMdpStrategy S A) {V : S → ℝ} {M : ℝ} (hV : ∀ u, |V u| ≤ M) :
    countableMdpTerminalValue (PMF.pure s) P σ V 0 = V s := by
  calc
    countableMdpTerminalValue (PMF.pure s) P σ V 0
        = ∑' h : Fin 1 → S, ((PMF.pure s).map (fun x (_ : Fin 1) ↦ x) h).toReal *
            V (h (Fin.last 0)) := rfl
    _ = ∑' x : S, (PMF.pure s x).toReal * V x :=
      tsum_pmf_map_mul (PMF.pure s) (fun x (_ : Fin 1) ↦ x)
        (f := fun h ↦ V (h (Fin.last 0))) (fun h ↦ hV (h (Fin.last 0)))
    _ = V s := by
      rw [tsum_eq_single s]
      · simp
      · intro u hu
        simp [PMF.pure_apply, hu]

private lemma countableMdpTerminalValue_succ {S A : Type*} [Fintype A] (μ₀ : PMF S)
    (P : S → A → PMF S) (σ : RandCausalMdpStrategy S A) {V : S → ℝ} {M : ℝ} (hV : ∀ u, |V u| ≤ M)
    (N : ℕ) :
    countableMdpTerminalValue μ₀ P σ V (N + 1) =
      ∑' h : Fin (N + 1) → S, (countableMdpTrajLaw μ₀ P σ N h).toReal *
        ∑ a : A, (σ N h a).toReal * ∑' s' : S, (P (h (Fin.last N)) a s').toReal * V s' := by
  calc
    countableMdpTerminalValue μ₀ P σ V (N + 1)
        = ∑' h' : Fin (N + 2) → S, (((countableMdpTrajLaw μ₀ P σ N).bind fun h ↦
            (σ N h).bind fun a ↦ (P (h (Fin.last N)) a).map fun s' ↦ Fin.snoc h s') h').toReal *
            V (h' (Fin.last (N + 1))) := rfl
    _ = ∑' h : Fin (N + 1) → S, (countableMdpTrajLaw μ₀ P σ N h).toReal *
          ∑' h' : Fin (N + 2) → S, (((σ N h).bind fun a ↦
            (P (h (Fin.last N)) a).map fun s' ↦ Fin.snoc h s') h').toReal *
            V (h' (Fin.last (N + 1))) :=
      tsum_pmf_bind_mul (countableMdpTrajLaw μ₀ P σ N)
        (fun h ↦ (σ N h).bind fun a ↦ (P (h (Fin.last N)) a).map fun s' ↦ Fin.snoc h s')
        (f := fun h' : Fin (N + 2) → S ↦ V (h' (Fin.last (N + 1))))
        (fun h' ↦ hV (h' (Fin.last (N + 1))))
    _ = ∑' h : Fin (N + 1) → S, (countableMdpTrajLaw μ₀ P σ N h).toReal *
          ∑ a : A, (σ N h a).toReal * ∑' s' : S, (P (h (Fin.last N)) a s').toReal * V s' := by
      refine tsum_congr fun h ↦ ?_
      congr 1
      calc
        ∑' h' : Fin (N + 2) → S, (((σ N h).bind fun a ↦
            (P (h (Fin.last N)) a).map fun s' ↦ Fin.snoc h s') h').toReal *
            V (h' (Fin.last (N + 1)))
            = ∑' a : A, (σ N h a).toReal *
                ∑' h' : Fin (N + 2) → S,
                  (((P (h (Fin.last N)) a).map fun s' ↦ Fin.snoc h s') h').toReal *
                    V (h' (Fin.last (N + 1))) :=
          tsum_pmf_bind_mul (σ N h)
            (fun a ↦ (P (h (Fin.last N)) a).map fun s' ↦ Fin.snoc h s')
            (f := fun h' : Fin (N + 2) → S ↦ V (h' (Fin.last (N + 1))))
            (fun h' ↦ hV (h' (Fin.last (N + 1))))
        _ = ∑ a : A, (σ N h a).toReal *
              ∑' s' : S, (P (h (Fin.last N)) a s').toReal * V s' := by
          rw [tsum_fintype]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          congr 1
          calc
            ∑' h' : Fin (N + 2) → S,
                (((P (h (Fin.last N)) a).map fun s' ↦ Fin.snoc h s') h').toReal *
                  V (h' (Fin.last (N + 1)))
                = ∑' s' : S, (P (h (Fin.last N)) a s').toReal *
                    V ((Fin.snoc h s' : Fin (N + 2) → S) (Fin.last (N + 1))) :=
              tsum_pmf_map_mul (P (h (Fin.last N)) a)
                (fun s' ↦ (Fin.snoc h s' : Fin (N + 2) → S))
                (f := fun h' : Fin (N + 2) → S ↦ V (h' (Fin.last (N + 1))))
                (fun h' ↦ hV (h' (Fin.last (N + 1))))
            _ = ∑' s' : S, (P (h (Fin.last N)) a s').toReal * V s' :=
              tsum_congr fun s' ↦ by rw [Fin.snoc_last]

private lemma countableMdp_bellman_step_rel {S A : Type*} [Fintype A] [Nonempty A]
    (μ₀ : PMF S) (P : S → A → PMF S) {c : S → A → ℝ} {L : ℝ} (hc : ∀ s a, |c s a| ≤ L)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (σ : RandCausalMdpStrategy S A) (N : ℕ) :
    countableMdpTerminalValue μ₀ P σ (countableMdpOptimalValue P c β) N ≤
      countableMdpStageCost μ₀ P c σ N +
        β * countableMdpTerminalValue μ₀ P σ (countableMdpOptimalValue P c β) (N + 1) := by
  let Vstar := countableMdpOptimalValue P c β
  have hV : ∀ u, |Vstar u| ≤ L / (1 - β) := fun u ↦
    abs_countableMdpOptimalValue_le P c hβ₀ hβ₁ hc u
  have hterm : countableMdpTerminalValue μ₀ P σ Vstar (N + 1) =
      ∑' h : Fin (N + 1) → S, (countableMdpTrajLaw μ₀ P σ N h).toReal *
        ∑ a : A, (σ N h a).toReal * ∑' s' : S, (P (h (Fin.last N)) a s').toReal * Vstar s' :=
    countableMdpTerminalValue_succ μ₀ P σ hV N
  have hsum_c : Summable fun h : Fin (N + 1) → S ↦
      (countableMdpTrajLaw μ₀ P σ N h).toReal *
        ∑ a : A, (σ N h a).toReal * c (h (Fin.last N)) a := by
    refine summable_pmf_mul_of_bdd (M := L) (countableMdpTrajLaw μ₀ P σ N) fun h ↦ ?_
    calc
      |∑ a : A, (σ N h a).toReal * c (h (Fin.last N)) a|
          ≤ ∑ a : A, (σ N h a).toReal * |c (h (Fin.last N)) a| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun a _ ↦ ?_)
            rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      _ ≤ ∑ a : A, (σ N h a).toReal * L :=
        Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hc _ _) ENNReal.toReal_nonneg
      _ = L := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  have hsum_v : Summable fun h : Fin (N + 1) → S ↦
      (countableMdpTrajLaw μ₀ P σ N h).toReal * (β *
        ∑ a : A, (σ N h a).toReal * ∑' s' : S, (P (h (Fin.last N)) a s').toReal * Vstar s') := by
    refine summable_pmf_mul_of_bdd (M := β * (L / (1 - β)))
      (countableMdpTrajLaw μ₀ P σ N) fun h ↦ ?_
    rw [abs_mul, abs_of_nonneg hβ₀]
    refine mul_le_mul_of_nonneg_left ?_ hβ₀
    calc
      |∑ a : A, (σ N h a).toReal * ∑' s' : S, (P (h (Fin.last N)) a s').toReal * Vstar s'|
          ≤ ∑ a : A, (σ N h a).toReal *
              |∑' s' : S, (P (h (Fin.last N)) a s').toReal * Vstar s'| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun a _ ↦ ?_)
            rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      _ ≤ ∑ a : A, (σ N h a).toReal * (L / (1 - β)) :=
        Finset.sum_le_sum fun a _ ↦
          mul_le_mul_of_nonneg_left (abs_tsum_pmf_mul_le _ hV) ENNReal.toReal_nonneg
      _ = L / (1 - β) := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  rw [countableMdpStageCost_apply, hterm, ← tsum_mul_left]
  have hterm_rw : (∑' h : Fin (N + 1) → S,
      β * ((countableMdpTrajLaw μ₀ P σ N h).toReal *
        ∑ a : A, (σ N h a).toReal * ∑' s' : S, (P (h (Fin.last N)) a s').toReal * Vstar s')) =
      ∑' h : Fin (N + 1) → S,
        (countableMdpTrajLaw μ₀ P σ N h).toReal * (β *
          ∑ a : A, (σ N h a).toReal *
            ∑' s' : S, (P (h (Fin.last N)) a s').toReal * Vstar s') :=
    tsum_congr fun h ↦ by ring
  rw [hterm_rw, ← hsum_c.tsum_add hsum_v]
  refine Summable.tsum_le_tsum (fun h ↦ ?_)
    (summable_pmf_mul_of_bdd (M := L / (1 - β)) _ fun h ↦ hV _) (hsum_c.add hsum_v)
  have hbell : Vstar (h (Fin.last N)) ≤
      ∑ a : A, (σ N h a).toReal *
        (c (h (Fin.last N)) a + β * ∑' s' : S, (P (h (Fin.last N)) a s').toReal * Vstar s') := by
    calc
      Vstar (h (Fin.last N)) = ∑ a : A, (σ N h a).toReal * Vstar (h (Fin.last N)) := by
        rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
      _ ≤ ∑ a : A, (σ N h a).toReal *
          (c (h (Fin.last N)) a + β * ∑' s' : S, (P (h (Fin.last N)) a s').toReal * Vstar s') := by
        refine Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        have hfp : countableMdpBellmanOp P c β Vstar (h (Fin.last N)) = Vstar (h (Fin.last N)) :=
          congr_fun (countableMdpBellmanOp_optimalValue P c hβ₀ hβ₁ ⟨L, hc⟩) (h (Fin.last N))
        rw [← hfp]
        exact Finset.inf'_le _ (mem_univ a)
  have hrhs : (countableMdpTrajLaw μ₀ P σ N h).toReal *
      ∑ a : A, (σ N h a).toReal *
        (c (h (Fin.last N)) a + β * ∑' s' : S, (P (h (Fin.last N)) a s').toReal * Vstar s') =
      (countableMdpTrajLaw μ₀ P σ N h).toReal *
        ∑ a : A, (σ N h a).toReal * c (h (Fin.last N)) a +
      (countableMdpTrajLaw μ₀ P σ N h).toReal * (β *
        ∑ a : A, (σ N h a).toReal * ∑' s' : S, (P (h (Fin.last N)) a s').toReal * Vstar s') := by
    have hsplit : ∑ a : A, (σ N h a).toReal *
        (c (h (Fin.last N)) a + β * ∑' s' : S, (P (h (Fin.last N)) a s').toReal * Vstar s') =
        (∑ a : A, (σ N h a).toReal * c (h (Fin.last N)) a) +
        β * ∑ a : A, (σ N h a).toReal * ∑' s' : S, (P (h (Fin.last N)) a s').toReal * Vstar s' := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun a _ ↦ by ring
    rw [hsplit, mul_add]
  rw [← hrhs]
  exact mul_le_mul_of_nonneg_left hbell ENNReal.toReal_nonneg

/-- Bellman optimality lower bound over all causal strategies: for every initial state $s \in S$
and every causal strategy $\sigma$, $V^*(s) \le J^\sigma(\delta_s)$. -/
theorem countableMdpOptimalValue_le_discountedCost {S A : Type*} [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (c : S → A → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hL : ∃ L, ∀ s a, |c s a| ≤ L) (σ : RandCausalMdpStrategy S A) (s : S) :
    countableMdpOptimalValue P c β s ≤ countableMdpDiscountedCost (PMF.pure s) P c β σ := by
  obtain ⟨L, hc⟩ := hL
  let Vstar := countableMdpOptimalValue P c β
  have hV : ∀ u, |Vstar u| ≤ L / (1 - β) := fun u ↦
    abs_countableMdpOptimalValue_le P c hβ₀ hβ₁ hc u
  have hfin : ∀ N : ℕ, Vstar s ≤
      (∑ t ∈ Finset.range N, β ^ t * countableMdpStageCost (PMF.pure s) P c σ t) +
        β ^ N * countableMdpTerminalValue (PMF.pure s) P σ Vstar N := fun N ↦ by
    induction N with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, pow_zero, zero_add, one_mul]
      exact (countableMdpTerminalValue_zero_pure s P σ hV).ge
    | succ N ih =>
      have hstep := countableMdp_bellman_step_rel (PMF.pure s) P hc hβ₀ hβ₁ σ N
      have hmul := mul_le_mul_of_nonneg_left hstep (pow_nonneg hβ₀ N)
      rw [Finset.sum_range_succ, pow_succ]
      linarith
  have hrem : Tendsto
      (fun N : ℕ ↦ β ^ N * countableMdpTerminalValue (PMF.pure s) P σ Vstar N)
      atTop (𝓝 0) := by
    have hL₀ : 0 ≤ L := (abs_nonneg (c s (Classical.arbitrary A))).trans (hc s _)
    have hpow : Tendsto (fun N : ℕ ↦ β ^ N * (L / (1 - β))) atTop (𝓝 0) := by
      simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hβ₀ hβ₁).mul_const (L / (1 - β))
    refine squeeze_zero_norm (fun N ↦ ?_) hpow
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ₀ N)]
    exact mul_le_mul_of_nonneg_left (abs_tsum_pmf_mul_le _ fun h ↦ hV (h (Fin.last N)))
      (pow_nonneg hβ₀ N)
  have hsum := (summable_countableMdpDiscountedCost (PMF.pure s) P ⟨L, hc⟩ hβ₀ hβ₁ σ).hasSum
  exact ge_of_tendsto (by simpa only [countableMdpDiscountedCost_apply, add_zero] using
    hsum.tendsto_sum_nat.add hrem) (Eventually.of_forall hfin)

/-- Optimality of any greedy stationary rule $\pi : S \to A$: if
$Q^*(u, \pi(u)) = V^*(u)$ at every state $u \in S$, then the induced stationary strategy attains
$J^{\pi}(\delta_s) = V^*(s)$ for every $s \in S$. -/
theorem countableMdpDiscountedCost_ofStationary_greedy {S A : Type*} [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (c : S → A → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hL : ∃ L, ∀ s a, |c s a| ≤ L) {π : S → A}
    (hπ : ∀ u, countableMdpOptimalQValue P c β (u, π u) = countableMdpOptimalValue P c β u)
    (s : S) :
    countableMdpDiscountedCost (PMF.pure s) P c β (RandCausalMdpStrategy.ofStationary π) =
      countableMdpOptimalValue P c β s := by
  obtain ⟨L, hc⟩ := hL
  let Vstar := countableMdpOptimalValue P c β
  let σ := RandCausalMdpStrategy.ofStationary π
  have hV : ∀ u, |Vstar u| ≤ L / (1 - β) := fun u ↦
    abs_countableMdpOptimalValue_le P c hβ₀ hβ₁ hc u
  have hstep : ∀ N : ℕ, countableMdpTerminalValue (PMF.pure s) P σ Vstar N =
      countableMdpStageCost (PMF.pure s) P c σ N +
        β * countableMdpTerminalValue (PMF.pure s) P σ Vstar (N + 1) := fun N ↦ by
    have hterm := countableMdpTerminalValue_succ (PMF.pure s) P σ hV N
    rw [countableMdpStageCost_apply, hterm]
    have hc_eq : ∀ h : Fin (N + 1) → S,
        (∑ a : A, (σ N h a).toReal * c (h (Fin.last N)) a) =
          c (h (Fin.last N)) (π (h (Fin.last N))) :=
      fun h ↦ by
        rw [Finset.sum_eq_single (π (h (Fin.last N)))]
        · simp [σ]
        · intro a _ ha
          simp [σ, PMF.pure_apply, ha]
        · intro hmem
          exact absurd (mem_univ _) hmem
    have hv_eq : ∀ h : Fin (N + 1) → S,
        (∑ a : A, (σ N h a).toReal * ∑' s' : S, (P (h (Fin.last N)) a s').toReal * Vstar s') =
          ∑' s' : S, (P (h (Fin.last N)) (π (h (Fin.last N))) s').toReal * Vstar s' :=
      fun h ↦ by
        rw [Finset.sum_eq_single (π (h (Fin.last N)))]
        · simp [σ]
        · intro a _ ha
          simp [σ, PMF.pure_apply, ha]
        · intro hmem
          exact absurd (mem_univ _) hmem
    have hinner1 : (∑' h : Fin (N + 1) → S,
        (countableMdpTrajLaw (PMF.pure s) P σ N h).toReal *
          ∑ a : A, (σ N h a).toReal * c (h (Fin.last N)) a) =
        ∑' h : Fin (N + 1) → S,
          (countableMdpTrajLaw (PMF.pure s) P σ N h).toReal *
            c (h (Fin.last N)) (π (h (Fin.last N))) :=
      tsum_congr fun h ↦ by rw [hc_eq h]
    have hinner2 : (β * ∑' h : Fin (N + 1) → S,
        (countableMdpTrajLaw (PMF.pure s) P σ N h).toReal *
          ∑ a : A, (σ N h a).toReal * ∑' s' : S, (P (h (Fin.last N)) a s').toReal * Vstar s') =
        ∑' h : Fin (N + 1) → S,
          β * ((countableMdpTrajLaw (PMF.pure s) P σ N h).toReal *
            ∑' s' : S, (P (h (Fin.last N)) (π (h (Fin.last N))) s').toReal * Vstar s') := by
      rw [← tsum_mul_left]
      exact tsum_congr fun h ↦ by rw [hv_eq h]
    rw [hinner1, hinner2]
    have hsum1 : Summable fun h : Fin (N + 1) → S ↦
        (countableMdpTrajLaw (PMF.pure s) P σ N h).toReal *
          c (h (Fin.last N)) (π (h (Fin.last N))) :=
      summable_pmf_mul_of_bdd (M := L) _ fun h ↦ hc _ _
    have hsum2 : Summable fun h : Fin (N + 1) → S ↦
        β * ((countableMdpTrajLaw (PMF.pure s) P σ N h).toReal *
          ∑' s' : S, (P (h (Fin.last N)) (π (h (Fin.last N))) s').toReal * Vstar s') :=
      (summable_pmf_mul_of_bdd (M := L / (1 - β)) _ fun h ↦ abs_tsum_pmf_mul_le _ hV).mul_left β
    rw [← hsum1.tsum_add hsum2]
    refine tsum_congr fun h ↦ ?_
    have hq := hπ (h (Fin.last N))
    rw [countableMdpOptimalQValue_eq P c hβ₀ hβ₁ ⟨L, hc⟩] at hq
    calc
      (countableMdpTrajLaw (PMF.pure s) P σ N h).toReal * Vstar (h (Fin.last N))
          = (countableMdpTrajLaw (PMF.pure s) P σ N h).toReal *
              (c (h (Fin.last N)) (π (h (Fin.last N))) +
                β * ∑' s' : S,
                  (P (h (Fin.last N)) (π (h (Fin.last N))) s').toReal * Vstar s') := by
            rw [hq]
      _ = (countableMdpTrajLaw (PMF.pure s) P σ N h).toReal *
            c (h (Fin.last N)) (π (h (Fin.last N))) +
          β * ((countableMdpTrajLaw (PMF.pure s) P σ N h).toReal *
            ∑' s' : S, (P (h (Fin.last N)) (π (h (Fin.last N))) s').toReal * Vstar s') := by
          ring
  have hfin : ∀ N : ℕ, Vstar s =
      (∑ t ∈ Finset.range N, β ^ t * countableMdpStageCost (PMF.pure s) P c σ t) +
        β ^ N * countableMdpTerminalValue (PMF.pure s) P σ Vstar N := fun N ↦ by
    induction N with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, pow_zero, zero_add, one_mul]
      exact (countableMdpTerminalValue_zero_pure s P σ hV).symm
    | succ N ih =>
      rw [ih, hstep N, Finset.sum_range_succ, pow_succ]
      ring
  have hrem : Tendsto
      (fun N : ℕ ↦ β ^ N * countableMdpTerminalValue (PMF.pure s) P σ Vstar N)
      atTop (𝓝 0) := by
    have hpow : Tendsto (fun N : ℕ ↦ β ^ N * (L / (1 - β))) atTop (𝓝 0) := by
      simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hβ₀ hβ₁).mul_const (L / (1 - β))
    refine squeeze_zero_norm (fun N ↦ ?_) hpow
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ₀ N)]
    exact mul_le_mul_of_nonneg_left (abs_tsum_pmf_mul_le _ fun h ↦ hV (h (Fin.last N)))
      (pow_nonneg hβ₀ N)
  have hsum := (summable_countableMdpDiscountedCost (PMF.pure s) P ⟨L, hc⟩ hβ₀ hβ₁ σ).hasSum
  have htend : Tendsto
      (fun N : ℕ ↦ (∑ t ∈ Finset.range N, β ^ t * countableMdpStageCost (PMF.pure s) P c σ t) +
        β ^ N * countableMdpTerminalValue (PMF.pure s) P σ Vstar N)
      atTop (𝓝 (countableMdpDiscountedCost (PMF.pure s) P c β σ)) := by
    simpa only [countableMdpDiscountedCost_apply, add_zero] using hsum.tendsto_sum_nat.add hrem
  have hconst : Tendsto (fun _ : ℕ ↦ Vstar s) atTop
      (𝓝 (countableMdpDiscountedCost (PMF.pure s) P c β σ)) :=
    htend.congr fun N ↦ (hfin N).symm
  exact (tendsto_const_nhds_iff.mp hconst).symm

/-- The canonical greedy stationary rule `countableMdpGreedyRule P c β` achieves
$J^{\pi^*}(\delta_s) = V^*(s)$ at every state $s \in S$. -/
theorem countableMdpDiscountedCost_ofStationary_greedyRule {S A : Type*} [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (c : S → A → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hL : ∃ L, ∀ s a, |c s a| ≤ L) (s : S) :
    countableMdpDiscountedCost (PMF.pure s) P c β
        (RandCausalMdpStrategy.ofStationary (countableMdpGreedyRule P c β)) =
      countableMdpOptimalValue P c β s :=
  countableMdpDiscountedCost_ofStationary_greedy P c hβ₀ hβ₁ hL
    (fun u ↦ (countableMdpOptimalQValue_greedyRule P c β u).trans
      (countableMdpOptimalValue_eq_inf_optimalQValue P c hβ₀ hβ₁ hL u).symm)
    s

/-- Global infimum characterization over all randomized causal MDP strategies:
$V^*(s) = \inf_{\sigma} J^\sigma(\delta_s)$ for every state $s \in S$. -/
theorem countableMdpOptimalValue_eq_sInf_discountedCost {S A : Type*} [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (c : S → A → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hL : ∃ L, ∀ s a, |c s a| ≤ L) (s : S) :
    countableMdpOptimalValue P c β s =
      sInf (Set.range fun σ : RandCausalMdpStrategy S A ↦
        countableMdpDiscountedCost (PMF.pure s) P c β σ) := by
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨_, ⟨fun _ _ ↦ PMF.pure (Classical.arbitrary A), rfl⟩⟩ ?_
    rintro _ ⟨σ, rfl⟩
    exact countableMdpOptimalValue_le_discountedCost P c hβ₀ hβ₁ hL σ s
  · rw [← countableMdpDiscountedCost_ofStationary_greedyRule P c hβ₀ hβ₁ hL s]
    exact csInf_le ⟨countableMdpOptimalValue P c β s, by
      rintro _ ⟨σ, rfl⟩
      exact countableMdpOptimalValue_le_discountedCost P c hβ₀ hβ₁ hL σ s⟩ ⟨_, rfl⟩

end CountableMdpStrategies

section CountableMdpBisimulation

/-- Countable-state bisimulation / state-abstraction invariance for $V^*$: if $\varphi : S \to S'$
preserves stage costs $c'(\varphi(s), a) = c(s, a)$ and pushforward transition kernels
$(P(s, a)).\mathrm{map}\,\varphi = P'(\varphi(s), a)$, then $V^*(s) = {V'}^*(\varphi(s))$. -/
theorem countableMdpOptimalValue_eq_of_bisim {S S' A : Type*} [Fintype A] [Nonempty A]
    (φ : S → S') (P : S → A → PMF S) (c : S → A → ℝ)
    (P' : S' → A → PMF S') (c' : S' → A → ℝ)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hL' : ∃ L, ∀ s' a, |c' s' a| ≤ L)
    (hc_eq : ∀ s a, c' (φ s) a = c s a) (hP_eq : ∀ s a, (P s a).map φ = P' (φ s) a)
    (s : S) :
    countableMdpOptimalValue P c β s = countableMdpOptimalValue P' c' β (φ s) := by
  obtain ⟨L, hc'⟩ := hL'
  have hL : ∃ L, ∀ u a, |c u a| ≤ L := ⟨L, fun u a ↦ hc_eq u a ▸ hc' (φ u) a⟩
  let Vstar' := countableMdpOptimalValue P' c' β
  have hV' : ∀ u', |Vstar' u'| ≤ L / (1 - β) := fun u' ↦
    abs_countableMdpOptimalValue_le P' c' hβ₀ hβ₁ hc' u'
  have hbdd : ∃ M, ∀ u, |Vstar' (φ u)| ≤ M := ⟨L / (1 - β), fun u ↦ hV' (φ u)⟩
  have hfp : countableMdpBellmanOp P c β (fun u ↦ Vstar' (φ u)) = fun u ↦ Vstar' (φ u) := by
    ext u
    rw [countableMdpBellmanOp_apply]
    have hterm : ∀ a : A,
        c u a + β * ∑' v : S, (P u a v).toReal * Vstar' (φ v) =
          c' (φ u) a + β * ∑' v' : S', (P' (φ u) a v').toReal * Vstar' v' := fun a ↦ by
      rw [← hc_eq u a, ← tsum_pmf_map_mul (P u a) φ hV', hP_eq u a]
    simp_rw [hterm]
    exact congr_fun (countableMdpBellmanOp_optimalValue P' c' hβ₀ hβ₁ ⟨L, hc'⟩) (φ u)
  exact (congr_fun (eq_countableMdpOptimalValue_of_fixedPt P c hβ₀ hβ₁ hL hbdd hfp) s).symm

/-- Countable-state bisimulation / state-abstraction invariance for $Q^*$: under a state
abstraction $\varphi : S \to S'$ preserving stage costs and pushforward transition kernels,
$Q^*(s, a) = {Q'}^*(\varphi(s), a)$ for all $(s, a) \in S \times A$. -/
theorem countableMdpOptimalQValue_eq_of_bisim {S S' A : Type*} [Fintype A] [Nonempty A]
    (φ : S → S') (P : S → A → PMF S) (c : S → A → ℝ)
    (P' : S' → A → PMF S') (c' : S' → A → ℝ)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hL' : ∃ L, ∀ s' a, |c' s' a| ≤ L)
    (hc_eq : ∀ s a, c' (φ s) a = c s a) (hP_eq : ∀ s a, (P s a).map φ = P' (φ s) a)
    (s : S) (a : A) :
    countableMdpOptimalQValue P c β (s, a) = countableMdpOptimalQValue P' c' β (φ s, a) := by
  obtain ⟨L, hc'⟩ := hL'
  have hL : ∃ L, ∀ u b, |c u b| ≤ L := ⟨L, fun u b ↦ hc_eq u b ▸ hc' (φ u) b⟩
  rw [countableMdpOptimalQValue_eq P c hβ₀ hβ₁ hL s a,
    countableMdpOptimalQValue_eq P' c' hβ₀ hβ₁ ⟨L, hc'⟩ (φ s) a, hc_eq s a]
  congr 2
  have hV' : ∀ u', |countableMdpOptimalValue P' c' β u'| ≤ L / (1 - β) := fun u' ↦
    abs_countableMdpOptimalValue_le P' c' hβ₀ hβ₁ hc' u'
  have hVeq : ∀ v : S,
      (P s a v).toReal * countableMdpOptimalValue P c β v =
        (P s a v).toReal * countableMdpOptimalValue P' c' β (φ v) := fun v ↦ by
    rw [countableMdpOptimalValue_eq_of_bisim φ P c P' c' hβ₀ hβ₁ ⟨L, hc'⟩ hc_eq hP_eq v]
  rw [tsum_congr hVeq, ← tsum_pmf_map_mul (P s a) φ hV', hP_eq s a]

end CountableMdpBisimulation

section CountableMdpBenchmark

/-- Benchmark two-state transition kernel on `Bool`:
from `false`, action `false` transitions uniformly (`1/2`, `1/2`) while action `true` jumps
deterministically to `true`; from `true`, action `false` jumps to `false` with probability `3/4`
and stays at `true` with probability `1/4`, while action `true` jumps deterministically to `false`.
-/
noncomputable def twoStateMdpKernel : Bool → Bool → PMF Bool
  | false, false =>
      PMF.ofFintype (fun b : Bool ↦ if b then (1 : ℝ≥0∞) / 2 else 1 / 2)
        (by rw [Fintype.sum_bool]; exact ENNReal.add_halves 1)
  | false, true => PMF.pure true
  | true, false =>
      PMF.ofFintype (fun b : Bool ↦ if b then (1 : ℝ≥0∞) / 4 else 3 / 4) (by
        rw [Fintype.sum_bool]
        change (1 : ℝ≥0∞) / 4 + 3 / 4 = 1
        rw [← ENNReal.add_div, show (1 : ℝ≥0∞) + 3 = 4 by norm_num]
        exact ENNReal.div_self (by norm_num) (by norm_num))
  | true, true => PMF.pure false

@[simp]
private lemma twoStateMdpKernel_ff (b : Bool) :
    twoStateMdpKernel false false b = if b then (1 : ℝ≥0∞) / 2 else 1 / 2 := rfl

@[simp]
private lemma twoStateMdpKernel_ft :
    twoStateMdpKernel false true = PMF.pure true := rfl

@[simp]
private lemma twoStateMdpKernel_tf (b : Bool) :
    twoStateMdpKernel true false b = if b then (1 : ℝ≥0∞) / 4 else 3 / 4 := rfl

@[simp]
private lemma twoStateMdpKernel_tt :
    twoStateMdpKernel true true = PMF.pure false := rfl

/-- Benchmark two-state stage cost function on `Bool`. -/
def twoStateMdpCost : Bool → Bool → ℝ
  | false, false => 2
  | false, true => 1
  | true, false => 0
  | true, true => 3

private lemma abs_twoStateMdpCost_le (s a : Bool) : |twoStateMdpCost s a| ≤ 3 := by
  cases s <;> cases a <;> norm_num [twoStateMdpCost]

private lemma tsum_bool_eq (f : Bool → ℝ) : (∑' b : Bool, f b) = f false + f true := by
  rw [tsum_fintype, Fintype.sum_bool, add_comm]

private lemma inf'_bool_eq (f : Bool → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty f = min (f false) (f true) := by
  refine le_antisymm ?_ ?_
  · exact le_min (Finset.inf'_le _ (mem_univ false)) (Finset.inf'_le _ (mem_univ true))
  · refine Finset.le_inf' _ _ fun b _ ↦ ?_
    cases b
    · exact min_le_left _ _
    · exact min_le_right _ _

/-- Closed-form optimal state-value function $V^*$ for the benchmark two-state discounted MDP at
discount factor $\beta = 1 / 2$: $V^*(\mathrm{false}) = 14 / 11$ and $V^*(\mathrm{true}) = 6 / 11$.
-/
theorem twoStateMdpOptimalValue_eq (s : Bool) :
    countableMdpOptimalValue twoStateMdpKernel twoStateMdpCost (1 / 2) s =
      if s then 6 / 11 else 14 / 11 := by
  let V : Bool → ℝ := fun b ↦ if b then 6 / 11 else 14 / 11
  have hbdd : ∃ M, ∀ b, |V b| ≤ M := ⟨14 / 11, fun b ↦ by cases b <;> norm_num [V]⟩
  have hfp : countableMdpBellmanOp twoStateMdpKernel twoStateMdpCost (1 / 2) V = V := by
    ext b
    rw [countableMdpBellmanOp_apply, inf'_bool_eq]
    simp_rw [tsum_bool_eq]
    cases b <;> norm_num [twoStateMdpCost, V, PMF.pure_apply]
  exact (congr_fun (eq_countableMdpOptimalValue_of_fixedPt twoStateMdpKernel twoStateMdpCost
    (by norm_num) (by norm_num) ⟨3, abs_twoStateMdpCost_le⟩ hbdd hfp) s).symm

/-- Closed-form optimal state-action $Q$-values for the benchmark two-state discounted MDP at
$\beta = 1 / 2$:
$Q^*(\mathrm{false}, \mathrm{false}) = 27 / 11$, $Q^*(\mathrm{false}, \mathrm{true}) = 14 / 11$,
$Q^*(\mathrm{true}, \mathrm{false}) = 6 / 11$, $Q^*(\mathrm{true}, \mathrm{true}) = 40 / 11$. -/
theorem twoStateMdpOptimalQValue_eq (s a : Bool) :
    countableMdpOptimalQValue twoStateMdpKernel twoStateMdpCost (1 / 2) (s, a) =
      match s, a with
      | false, false => 27 / 11
      | false, true => 14 / 11
      | true, false => 6 / 11
      | true, true => 40 / 11 := by
  rw [countableMdpOptimalQValue_eq twoStateMdpKernel twoStateMdpCost
    (by norm_num) (by norm_num) ⟨3, abs_twoStateMdpCost_le⟩ s a, tsum_bool_eq,
    twoStateMdpOptimalValue_eq false, twoStateMdpOptimalValue_eq true]
  cases s <;> cases a <;> norm_num [twoStateMdpCost, PMF.pure_apply]

end CountableMdpBenchmark

end ProbabilityTheory

end
