module

public import PaperLib.Optimization.GameTheory.Kakutani
public import PaperLib.Probability.MarkovGame.Basic

/-!
# Fink's Equilibrium Theorem for Finite $N$-Player Discounted Stochastic Games

This module formalizes finite $N$-player discounted stochastic games and proves **Fink's
Theorem** (1964) on the existence of stationary Nash equilibria in mixed strategies under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Stochastic game kernels, induced rewards, and induced transitions**:
   `ProbabilityTheory.IsStochasticGameKernel`, `ProbabilityTheory.sgPolicyReward`,
   `ProbabilityTheory.sgPolicyTransition`, and row-stochasticity
   `ProbabilityTheory.isStochasticMatrix_sgPolicyTransition`.
2. **Discounted policy evaluation, Bellman characterization, and continuity**:
   `ProbabilityTheory.sgPolicyValue`, the Bellman identity
   `ProbabilityTheory.sgPolicyValue_bellman_eq`, uniqueness
   `ProbabilityTheory.eq_sgPolicyValue_of_bellman`, monotone Bellman inequality
   `ProbabilityTheory.sgPolicyValue_le_of_bellman_le`, and joint continuity
   `ProbabilityTheory.continuous_sgPolicyValue` on the compact convex strategy simplex.
3. **Stage continuation payoffs and Bellman optimality characterization of Nash equilibria**:
   `ProbabilityTheory.sgContinuationQ`, self-evaluation `ProbabilityTheory.sgContinuationQ_self_eq`,
   unilateral deviation evaluation `ProbabilityTheory.sgContinuationQ_update_eq`,
   `ProbabilityTheory.IsStationaryNashEquilibrium`, and the one-shot deviation characterization
   `ProbabilityTheory.isStationaryNashEquilibrium_iff_bellman`.
4. **Fink's equilibrium existence theorem and concrete example**:
   `ProbabilityTheory.exists_stationaryNashEquilibrium` proved by applying Kakutani's fixed-point
   theorem (`GameTheory.kakutani_fixed_point`) to the product best-response correspondence on the
   compact convex strategy simplex, together with a concrete two-player two-state two-action
   example `ProbabilityTheory.exists_nontrivial_stationaryNashEquilibrium`.

## Main declarations

* `ProbabilityTheory.IsStochasticGameKernel`, `ProbabilityTheory.isStochasticGameKernel_def`,
  `ProbabilityTheory.isStochasticGameKernel_iff`, `ProbabilityTheory.IsStochasticGameKernel.nonneg`,
  `ProbabilityTheory.IsStochasticGameKernel.sum_eq_one`, `ProbabilityTheory.sgPolicyReward`,
  `ProbabilityTheory.sgPolicyReward_def`, `ProbabilityTheory.sgPolicyReward_apply`,
  `ProbabilityTheory.sgPolicyTransition`, `ProbabilityTheory.sgPolicyTransition_def`,
  `ProbabilityTheory.sgPolicyTransition_apply`,
  `ProbabilityTheory.isStochasticMatrix_sgPolicyTransition`.
* `ProbabilityTheory.sgPolicyValue`, `ProbabilityTheory.sgPolicyValue_def`,
  `ProbabilityTheory.sgPolicyValue_bellman_eq`, `ProbabilityTheory.eq_sgPolicyValue_of_bellman`,
  `ProbabilityTheory.sgPolicyValue_le_of_bellman_le`, `ProbabilityTheory.continuous_sgPolicyValue`.
* `ProbabilityTheory.sgContinuationQ`, `ProbabilityTheory.sgContinuationQ_def`,
  `ProbabilityTheory.sgContinuationQ_apply`, `ProbabilityTheory.sgContinuationQ_self_eq`,
  `ProbabilityTheory.sgContinuationQ_update_eq`, `ProbabilityTheory.IsStationaryNashEquilibrium`,
  `ProbabilityTheory.isStationaryNashEquilibrium_def`,
  `ProbabilityTheory.isStationaryNashEquilibrium_iff_bellman`.
* `ProbabilityTheory.exists_stationaryNashEquilibrium`,
  `ProbabilityTheory.exists_nontrivial_stationaryNashEquilibrium`.

## References

* Ath. Kehagias, G. Gkyzis, A. Karakoulakis, A. Kyprianidis, *A Game Theoretic Analysis of the
  Three-Gambler Ruin Game*, arXiv:2406.07878 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace ProbabilityTheory

/-! ### 1. Stochastic game kernels, induced rewards, and induced transitions -/

section GameOperators

open Finset Matrix

variable {ι S : Type*} {A : ι → Type*}

/-- On a finite state space $S$, $P : S \to (\prod_j A_j) \to S \to \mathbb{R}$ is a stochastic
game transition kernel if $(P(s, a, s'))_{s, s' \in S}$ is row-stochastic for every joint action
profile $a \in \prod_j A_j$. -/
@[expose] def IsStochasticGameKernel [Fintype S] (P : S → (∀ j, A j) → S → ℝ) : Prop :=
  ∀ a, IsStochasticMatrix (Matrix.of fun s s' ↦ P s a s')

/-- Definitional equality for `ProbabilityTheory.IsStochasticGameKernel`. -/
lemma isStochasticGameKernel_def [Fintype S] (P : S → (∀ j, A j) → S → ℝ) :
    IsStochasticGameKernel P = ∀ a, IsStochasticMatrix (Matrix.of fun s s' ↦ P s a s') :=
  rfl

/-- Characterization of `ProbabilityTheory.IsStochasticGameKernel` by entrywise nonnegativity and
unit row sums. -/
lemma isStochasticGameKernel_iff [Fintype S] {P : S → (∀ j, A j) → S → ℝ} :
    IsStochasticGameKernel P ↔ ∀ a, (∀ s s', 0 ≤ P s a s') ∧ ∀ s, ∑ s', P s a s' = 1 := by
  change (∀ a, IsStochasticMatrix (Matrix.of fun s s' ↦ P s a s')) ↔ _
  simp only [isStochasticMatrix_iff, Matrix.of_apply]

/-- Every transition probability of a stochastic game kernel is nonnegative. -/
lemma IsStochasticGameKernel.nonneg [Fintype S] {P : S → (∀ j, A j) → S → ℝ}
    (hP : IsStochasticGameKernel P) (s : S) (a : ∀ j, A j) (s' : S) : 0 ≤ P s a s' :=
  (hP a).nonneg s s'

/-- From every state and joint action profile, the transition probabilities of a stochastic game
kernel sum to $1$. -/
lemma IsStochasticGameKernel.sum_eq_one [Fintype S] {P : S → (∀ j, A j) → S → ℝ}
    (hP : IsStochasticGameKernel P) (s : S) (a : ∀ j, A j) : ∑ s', P s a s' = 1 :=
  (hP a).row_sum s

/-- Expected one-step reward
$r_i^\sigma(s) = \sum_{a \in \prod_j A_j} (\prod_j \sigma_j(s, a_j))\, u_i(s, a)$
for player $i$ under stationary behavioral strategy profile $\sigma$. -/
@[expose] def sgPolicyReward [Fintype ι] [DecidableEq ι] [∀ j, Fintype (A j)]
    (u : ι → S → (∀ j, A j) → ℝ) (σ : ∀ j, S → A j → ℝ) (i : ι) (s : S) : ℝ :=
  ∑ a : (∀ j, A j), (∏ j, σ j s (a j)) * u i s a

/-- Definitional equality for `ProbabilityTheory.sgPolicyReward`. -/
lemma sgPolicyReward_def [Fintype ι] [DecidableEq ι] [∀ j, Fintype (A j)]
    (u : ι → S → (∀ j, A j) → ℝ) (σ : ∀ j, S → A j → ℝ) (i : ι) :
    sgPolicyReward u σ i = fun s ↦ ∑ a : (∀ j, A j), (∏ j, σ j s (a j)) * u i s a :=
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.sgPolicyReward`. -/
@[simp, grind =]
lemma sgPolicyReward_apply [Fintype ι] [DecidableEq ι] [∀ j, Fintype (A j)]
    (u : ι → S → (∀ j, A j) → ℝ) (σ : ∀ j, S → A j → ℝ) (i : ι) (s : S) :
    sgPolicyReward u σ i s = ∑ a : (∀ j, A j), (∏ j, σ j s (a j)) * u i s a :=
  rfl

/-- Induced state transition matrix
$P_\sigma(s, s') = \sum_{a \in \prod_j A_j} (\prod_j \sigma_j(s, a_j))\, P(s, a, s')$
under stationary strategy profile $\sigma$. -/
@[expose] def sgPolicyTransition [Fintype ι] [DecidableEq ι] [∀ j, Fintype (A j)]
    (P : S → (∀ j, A j) → S → ℝ) (σ : ∀ j, S → A j → ℝ) : Matrix S S ℝ :=
  Matrix.of fun s s' ↦ ∑ a : (∀ j, A j), (∏ j, σ j s (a j)) * P s a s'

/-- Definitional equality for `ProbabilityTheory.sgPolicyTransition`. -/
lemma sgPolicyTransition_def [Fintype ι] [DecidableEq ι] [∀ j, Fintype (A j)]
    (P : S → (∀ j, A j) → S → ℝ) (σ : ∀ j, S → A j → ℝ) :
    sgPolicyTransition P σ =
      Matrix.of fun s s' ↦ ∑ a : (∀ j, A j), (∏ j, σ j s (a j)) * P s a s' :=
  rfl

/-- Entrywise evaluation of `ProbabilityTheory.sgPolicyTransition`. -/
@[simp, grind =]
lemma sgPolicyTransition_apply [Fintype ι] [DecidableEq ι] [∀ j, Fintype (A j)]
    (P : S → (∀ j, A j) → S → ℝ) (σ : ∀ j, S → A j → ℝ) (s s' : S) :
    sgPolicyTransition P σ s s' = ∑ a : (∀ j, A j), (∏ j, σ j s (a j)) * P s a s' :=
  rfl

private lemma sum_prod_pi_eq_one [Fintype ι] [DecidableEq ι] [∀ j, Fintype (A j)]
    {p : ∀ j, A j → ℝ} (hp : ∀ j, IsProbDist (p j)) :
    ∑ a : (∀ j, A j), ∏ j, p j (a j) = 1 := by
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun j _ ↦ (hp j).sum_eq_one

/-- For a stochastic game kernel $P$ and any profile $\sigma$ of statewise action probability
distributions, the induced transition matrix $P_\sigma$ is row-stochastic. -/
theorem isStochasticMatrix_sgPolicyTransition [Fintype ι] [DecidableEq ι] [Fintype S]
    [∀ j, Fintype (A j)] {P : S → (∀ j, A j) → S → ℝ} (hP : IsStochasticGameKernel P)
    {σ : ∀ j, S → A j → ℝ} (hσ : ∀ j s, IsProbDist (σ j s)) :
    IsStochasticMatrix (sgPolicyTransition P σ) := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun s s' ↦ sum_nonneg fun a _ ↦
    mul_nonneg (prod_nonneg fun j _ ↦ (hσ j s).nonneg (a j)) (hP.nonneg s a s'), fun s ↦ ?_⟩
  simp only [sgPolicyTransition_apply]
  rw [sum_comm]
  simp_rw [← mul_sum, hP.sum_eq_one, mul_one]
  exact sum_prod_pi_eq_one fun j ↦ hσ j s

end GameOperators

/-! ### 2. Discounted policy values, Bellman equations, and continuity -/

section PolicyEvaluation

open Finset Matrix Topology

variable {ι S : Type*} {A : ι → Type*}

/-- Infinite-horizon discounted policy value $V_i^\sigma = (I - \gamma P_\sigma)^{-1} r_i^\sigma$
for player $i$ under stationary strategy profile $\sigma$. -/
@[expose] noncomputable def sgPolicyValue [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
    [∀ j, Fintype (A j)] (P : S → (∀ j, A j) → S → ℝ) (u : ι → S → (∀ j, A j) → ℝ) (γ : ℝ)
    (σ : ∀ j, S → A j → ℝ) (i : ι) : S → ℝ :=
  (1 - γ • sgPolicyTransition P σ)⁻¹ *ᵥ sgPolicyReward u σ i

/-- Definitional equality for `ProbabilityTheory.sgPolicyValue`. -/
lemma sgPolicyValue_def [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
    [∀ j, Fintype (A j)] (P : S → (∀ j, A j) → S → ℝ) (u : ι → S → (∀ j, A j) → ℝ) (γ : ℝ)
    (σ : ∀ j, S → A j → ℝ) (i : ι) :
    sgPolicyValue P u γ σ i = (1 - γ • sgPolicyTransition P σ)⁻¹ *ᵥ sgPolicyReward u σ i :=
  rfl

/-- Bellman policy evaluation identity
$V_i^\sigma(s) = r_i^\sigma(s) + \gamma \sum_{s'} P_\sigma(s, s')\, V_i^\sigma(s')$. -/
theorem sgPolicyValue_bellman_eq [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
    [∀ j, Fintype (A j)] {P : S → (∀ j, A j) → S → ℝ} (hP : IsStochasticGameKernel P)
    (u : ι → S → (∀ j, A j) → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {σ : ∀ j, S → A j → ℝ} (hσ : ∀ j s, IsProbDist (σ j s)) (i : ι) (s : S) :
    sgPolicyValue P u γ σ i s = sgPolicyReward u σ i s +
      γ * ∑ s', sgPolicyTransition P σ s s' * sgPolicyValue P u γ σ i s' := by
  have hM := isStochasticMatrix_sgPolicyTransition hP hσ
  have hdet :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_smul_of_isStochasticMatrix hM hγ₀ hγ₁)
  have hmul : (1 - γ • sgPolicyTransition P σ) *ᵥ sgPolicyValue P u γ σ i =
      sgPolicyReward u σ i := by
    rw [sgPolicyValue_def, mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, one_mulVec]
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at hmul
  have hs := congr_fun hmul s
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct] at hs
  linarith

/-- Uniqueness of solutions to the policy Bellman equation: any $v : S \to \mathbb{R}$
satisfying $r_i^\sigma(s) + \gamma \sum_{s'} P_\sigma(s, s')\, v(s') = v(s)$ for all $s$ equals
$V_i^\sigma$. -/
theorem eq_sgPolicyValue_of_bellman [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
    [∀ j, Fintype (A j)] {P : S → (∀ j, A j) → S → ℝ} (hP : IsStochasticGameKernel P)
    (u : ι → S → (∀ j, A j) → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {σ : ∀ j, S → A j → ℝ} (hσ : ∀ j s, IsProbDist (σ j s)) (i : ι) {v : S → ℝ}
    (hv : ∀ s, sgPolicyReward u σ i s +
      γ * ∑ s', sgPolicyTransition P σ s s' * v s' = v s) :
    v = sgPolicyValue P u γ σ i := by
  have hM := isStochasticMatrix_sgPolicyTransition hP hσ
  have hdet :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_smul_of_isStochasticMatrix hM hγ₀ hγ₁)
  have hlin : (1 - γ • sgPolicyTransition P σ) *ᵥ v = sgPolicyReward u σ i := by
    ext s
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    have hs := hv s
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct]
    linarith
  rw [sgPolicyValue_def, ← hlin, mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, one_mulVec]

/-- Monotone Bellman inequality: if $v : S \to \mathbb{R}$ satisfies
$r_i^\sigma(s) + \gamma \sum_{s'} P_\sigma(s, s')\, v(s') \le v(s)$ for all $s \in S$, then
$V_i^\sigma(s) \le v(s)$ for all $s \in S$. -/
theorem sgPolicyValue_le_of_bellman_le [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
    [∀ j, Fintype (A j)] {P : S → (∀ j, A j) → S → ℝ} (hP : IsStochasticGameKernel P)
    (u : ι → S → (∀ j, A j) → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {σ : ∀ j, S → A j → ℝ} (hσ : ∀ j s, IsProbDist (σ j s)) (i : ι) {v : S → ℝ}
    (hv : ∀ s, sgPolicyReward u σ i s +
      γ * ∑ s', sgPolicyTransition P σ s s' * v s' ≤ v s) :
    ∀ s, sgPolicyValue P u γ σ i s ≤ v s := by
  have hM := isStochasticMatrix_sgPolicyTransition hP hσ
  have hdet :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_smul_of_isStochasticMatrix hM hγ₀ hγ₁)
  have hle : sgPolicyReward u σ i ≤ (1 - γ • sgPolicyTransition P σ) *ᵥ v := by
    intro s
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    have hs := hv s
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct]
    linarith
  have hmono := one_sub_smul_inv_mulVec_mono hM hγ₀ hγ₁ hle
  rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, one_mulVec] at hmono
  exact fun s ↦ hmono s

private lemma continuous_matrix_adjugate [Fintype S] [DecidableEq S] :
    Continuous (fun M : Matrix S S ℝ ↦ M.adjugate) := by
  refine continuous_pi fun s ↦ continuous_pi fun s' ↦ ?_
  simp only [Matrix.adjugate_apply]
  refine Continuous.matrix_det (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_)
  by_cases hi : i = s'
  · subst hi
    simp only [Matrix.updateRow_self]
    exact continuous_const
  · simp only [Matrix.updateRow_ne hi]
    exact (continuous_apply j).comp (continuous_apply i)

private lemma continuousOn_matrix_inv_entry [Fintype S] [DecidableEq S] (s s' : S) :
    ContinuousOn (fun M : S → S → ℝ ↦ (Matrix.of M)⁻¹ s s')
      {M : S → S → ℝ | IsUnit (Matrix.of M)} := by
  have hof : Continuous (fun M : S → S → ℝ ↦ Matrix.of M) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ (continuous_apply j).comp (continuous_apply i)
  have hdet_cont : Continuous (fun M : S → S → ℝ ↦ (Matrix.of M).det) :=
    Continuous.matrix_det hof
  have hadj_cont : Continuous (fun M : S → S → ℝ ↦ (Matrix.of M).adjugate s s') :=
    (continuous_apply s').comp ((continuous_apply s).comp (continuous_matrix_adjugate.comp hof))
  have hEq : (fun M : S → S → ℝ ↦ (Matrix.of M)⁻¹ s s') =
      fun M ↦ (Matrix.of M).det⁻¹ * (Matrix.of M).adjugate s s' :=
    funext fun M ↦ by rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
  rw [hEq]
  exact (hdet_cont.continuousOn.inv₀ fun M hM ↦
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det (Matrix.of M)).mp hM)).mul
      hadj_cont.continuousOn

/-- Continuity of the discounted policy value $\sigma \mapsto V_i^\sigma$ on the set of
stationary behavioral strategy profiles. -/
theorem continuous_sgPolicyValue [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
    [∀ j, Fintype (A j)] {P : S → (∀ j, A j) → S → ℝ} (hP : IsStochasticGameKernel P)
    (u : ι → S → (∀ j, A j) → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (i : ι) :
    ContinuousOn (fun σ : ∀ j, S → A j → ℝ ↦ sgPolicyValue P u γ σ i)
      {σ | ∀ j s, IsProbDist (σ j s)} := by
  let Q := Σ (j : ι) (_ : S), A j
  let toFlat (σ : ∀ j, S → A j → ℝ) : Q → ℝ := fun q ↦ σ q.1 q.2.1 q.2.2
  let ofFlat (x : Q → ℝ) : ∀ j, S → A j → ℝ := fun j s a ↦ x ⟨j, s, a⟩
  let K : Set (∀ j, S → A j → ℝ) := {σ | ∀ j s, IsProbDist (σ j s)}
  let KFlat : Set (Q → ℝ) := {x | ∀ j s, IsProbDist (ofFlat x j s)}
  have htoFlat_on : ContinuousOn toFlat K := by
    rw [Metric.continuousOn_iff]
    intro σ₀ _ ε hε
    refine ⟨ε, hε, fun σ _ hdist ↦ ?_⟩
    rw [dist_pi_lt_iff hε]
    intro q
    exact lt_of_le_of_lt
      ((dist_le_pi_dist (σ q.1 q.2.1) (σ₀ q.1 q.2.1) q.2.2).trans
        ((dist_le_pi_dist (σ q.1) (σ₀ q.1) q.2.1).trans
          (dist_le_pi_dist σ σ₀ q.1))) hdist
  have hrew_cont (s : S) : Continuous (fun x : Q → ℝ ↦ sgPolicyReward u (ofFlat x) i s) := by
    simp only [sgPolicyReward_def, ofFlat]
    refine continuous_finsetSum Finset.univ fun a _ ↦ ?_
    refine Continuous.mul ?_ continuous_const
    refine continuous_finsetProd (Finset.univ : Finset ι)
      (f := fun (j : ι) (x : Q → ℝ) ↦ x ⟨j, s, a j⟩) fun j _ ↦ ?_
    exact continuous_apply (⟨j, s, a j⟩ : Q)
  let matFun (x : Q → ℝ) (s s' : S) : ℝ :=
    (1 - γ • sgPolicyTransition P (ofFlat x)) s s'
  have hmat_cont : Continuous matFun := by
    refine continuous_pi fun s ↦ continuous_pi fun s' ↦ ?_
    simp only [matFun, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
      sgPolicyTransition_apply, ofFlat]
    refine continuous_const.sub (continuous_const.mul
      (continuous_finsetSum Finset.univ fun a _ ↦ ?_))
    refine Continuous.mul ?_ continuous_const
    refine continuous_finsetProd (Finset.univ : Finset ι)
      (f := fun (j : ι) (x : Q → ℝ) ↦ x ⟨j, s, a j⟩) fun j _ ↦ ?_
    exact continuous_apply (⟨j, s, a j⟩ : Q)
  have hmaps : Set.MapsTo matFun KFlat {M : S → S → ℝ | IsUnit (Matrix.of M)} := by
    intro x hx
    have hEq : Matrix.of (matFun x) = 1 - γ • sgPolicyTransition P (ofFlat x) := by
      ext s s'; rfl
    rw [Set.mem_ofPred_eq, hEq]
    exact isUnit_one_sub_smul_of_isStochasticMatrix
      (isStochasticMatrix_sgPolicyTransition hP hx) hγ₀ hγ₁
  have hflat_coord (s : S) :
      ContinuousOn (fun x : Q → ℝ ↦ sgPolicyValue P u γ (ofFlat x) i s) KFlat := by
    simp only [sgPolicyValue_def, mulVec, dotProduct]
    refine continuousOn_finsetSum Finset.univ fun s' _ ↦ ?_
    have hentry : ContinuousOn
        (fun x : Q → ℝ ↦ (1 - γ • sgPolicyTransition P (ofFlat x))⁻¹ s s') KFlat :=
      (continuousOn_matrix_inv_entry s s').comp hmat_cont.continuousOn hmaps
    exact hentry.mul (hrew_cont s').continuousOn
  have hflat_cont : ContinuousOn (fun x : Q → ℝ ↦ sgPolicyValue P u γ (ofFlat x) i) KFlat := by
    rw [Metric.continuousOn_iff]
    intro x₀ hx₀ ε hε
    have hep : ∀ s : S, ∃ δ > 0, ∀ x ∈ KFlat,
        dist x x₀ < δ →
          dist (sgPolicyValue P u γ (ofFlat x) i s) (sgPolicyValue P u γ (ofFlat x₀) i s) < ε :=
      fun s ↦ Metric.continuousOn_iff.mp (hflat_coord s) x₀ hx₀ ε hε
    choose δ hδ_pos hδ using hep
    by_cases hS : Nonempty S
    · refine ⟨Finset.univ.inf' Finset.univ_nonempty δ, ?_, fun x hx hdist ↦ ?_⟩
      · rw [gt_iff_lt, Finset.lt_inf'_iff]; exact fun s _ ↦ hδ_pos s
      · rw [dist_pi_lt_iff hε]
        intro s
        exact hδ s x hx (lt_of_lt_of_le hdist (Finset.inf'_le δ (Finset.mem_univ s)))
    · refine ⟨1, zero_lt_one, fun x _ _ ↦ ?_⟩
      rw [dist_pi_lt_iff hε]
      intro s
      exact False.elim (hS ⟨s⟩)
  have hmapsK : Set.MapsTo toFlat K KFlat := fun σ hσ ↦ hσ
  have hcomp := hflat_cont.comp htoFlat_on hmapsK
  have heq : ((fun x : Q → ℝ ↦ sgPolicyValue P u γ (ofFlat x) i) ∘ toFlat) =
      fun σ : ∀ j, S → A j → ℝ ↦ sgPolicyValue P u γ σ i :=
    funext fun σ ↦ by
      have hσ : ofFlat (toFlat σ) = σ := rfl
      rw [Function.comp_apply, hσ]
  rwa [heq] at hcomp

end PolicyEvaluation

/-! ### 3. Stage continuation payoffs and Bellman characterization of Nash equilibria -/

section StageContinuationAndNash

open Finset Matrix

variable {ι S : Type*} {A : ι → Type*}

/-- Stage continuation payoff
$Q_{v, \sigma, i}(s, y) = \sum_{a \in \prod_j A_j} y(a_i)
\left(\prod_{j \ne i} \sigma_j(s, a_j)\right)
\left(u_i(s, a) + \gamma \sum_{s'} P(s, a, s')\, v(s')\right)$
for player $i$ playing mixed action $y \in \mathbb{R}^{A_i}$ in state $s$ against $\sigma_{-i}$. -/
@[expose] def sgContinuationQ [Fintype ι] [DecidableEq ι] [Fintype S] [∀ j, Fintype (A j)]
    (P : S → (∀ j, A j) → S → ℝ) (u : ι → S → (∀ j, A j) → ℝ) (γ : ℝ)
    (v : S → ℝ) (σ : ∀ j, S → A j → ℝ) (i : ι) (s : S) (y : A i → ℝ) : ℝ :=
  ∑ a : (∀ j, A j),
    y (a i) * (∏ j ∈ Finset.univ.erase i, σ j s (a j)) * (u i s a + γ * ∑ s', P s a s' * v s')

/-- Definitional equality for `ProbabilityTheory.sgContinuationQ`. -/
lemma sgContinuationQ_def [Fintype ι] [DecidableEq ι] [Fintype S] [∀ j, Fintype (A j)]
    (P : S → (∀ j, A j) → S → ℝ) (u : ι → S → (∀ j, A j) → ℝ) (γ : ℝ)
    (v : S → ℝ) (σ : ∀ j, S → A j → ℝ) (i : ι) (s : S) (y : A i → ℝ) :
    sgContinuationQ P u γ v σ i s y = ∑ a : (∀ j, A j),
      y (a i) * (∏ j ∈ Finset.univ.erase i, σ j s (a j)) * (u i s a + γ * ∑ s', P s a s' * v s') :=
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.sgContinuationQ`. -/
@[simp, grind =]
lemma sgContinuationQ_apply [Fintype ι] [DecidableEq ι] [Fintype S] [∀ j, Fintype (A j)]
    (P : S → (∀ j, A j) → S → ℝ) (u : ι → S → (∀ j, A j) → ℝ) (γ : ℝ)
    (v : S → ℝ) (σ : ∀ j, S → A j → ℝ) (i : ι) (s : S) (y : A i → ℝ) :
    sgContinuationQ P u γ v σ i s y = ∑ a : (∀ j, A j),
      y (a i) * (∏ j ∈ Finset.univ.erase i, σ j s (a j)) * (u i s a + γ * ∑ s', P s a s' * v s') :=
  rfl

/-- Evaluating player $i$'s stage continuation payoff at their own strategy $\sigma_i(s)$ recovers
$r_i^\sigma(s) + \gamma \sum_{s'} P_\sigma(s, s')\, v(s')$. -/
theorem sgContinuationQ_self_eq [Fintype ι] [DecidableEq ι] [Fintype S] [∀ j, Fintype (A j)]
    (P : S → (∀ j, A j) → S → ℝ) (u : ι → S → (∀ j, A j) → ℝ) (γ : ℝ)
    (v : S → ℝ) (σ : ∀ j, S → A j → ℝ) (i : ι) (s : S) :
    sgContinuationQ P u γ v σ i s (σ i s) =
      sgPolicyReward u σ i s + γ * ∑ s', sgPolicyTransition P σ s s' * v s' := by
  simp only [sgContinuationQ_apply, sgPolicyReward_apply, sgPolicyTransition_apply]
  have hprod : ∀ a : (∀ j, A j),
      σ i s (a i) * (∏ j ∈ Finset.univ.erase i, σ j s (a j)) = ∏ j, σ j s (a j) := fun a ↦
    Finset.mul_prod_erase Finset.univ (fun j ↦ σ j s (a j)) (Finset.mem_univ i)
  simp_rw [hprod, mul_add, sum_add_distrib]
  congr 1
  have h1 : ∑ a : (∀ j, A j), (∏ j, σ j s (a j)) * (γ * ∑ s', P s a s' * v s') =
      ∑ a : (∀ j, A j), ∑ s', γ * ((∏ j, σ j s (a j)) * P s a s' * v s') := by
    simp_rw [Finset.mul_sum]
    exact sum_congr rfl fun a _ ↦ sum_congr rfl fun s' _ ↦ by ring
  rw [h1, sum_comm, Finset.mul_sum]
  refine sum_congr rfl fun s' _ ↦ ?_
  rw [Finset.sum_mul, Finset.mul_sum]

/-- Unilateral deviation identity: player $i$'s stage continuation payoff against $\sigma_{-i}$ at
mixed action $\tau(s)$ equals $r_i^{\sigma[i \mapsto \tau]}(s) + \gamma \sum_{s'}
P_{\sigma[i \mapsto \tau]}(s, s')\, v(s')$. -/
theorem sgContinuationQ_update_eq [Fintype ι] [DecidableEq ι] [Fintype S] [∀ j, Fintype (A j)]
    (P : S → (∀ j, A j) → S → ℝ) (u : ι → S → (∀ j, A j) → ℝ) (γ : ℝ)
    (v : S → ℝ) (σ : ∀ j, S → A j → ℝ) (i : ι) (s : S) (τ : S → A i → ℝ) :
    sgContinuationQ P u γ v σ i s (τ s) =
      sgPolicyReward u (Function.update σ i τ) i s +
        γ * ∑ s', sgPolicyTransition P (Function.update σ i τ) s s' * v s' := by
  rw [← sgContinuationQ_self_eq P u γ v (Function.update σ i τ) i s]
  simp only [sgContinuationQ_apply, Function.update_self]
  refine sum_congr rfl fun a _ ↦ ?_
  congr 2
  refine prod_congr rfl fun j hj ↦ ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- A stationary behavioral strategy profile $\sigma$ is a **Nash equilibrium** of the discounted
stochastic game $(P, u, \gamma)$ if every $\sigma_j(s)$ is a probability distribution and no player
$i$ can strictly improve their discounted value from any initial state $s_0$ by deviating
unilaterally to another stationary strategy $\tau : S \to \Delta(A_i)$. -/
@[expose] def IsStationaryNashEquilibrium [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
    [∀ j, Fintype (A j)] (P : S → (∀ j, A j) → S → ℝ) (u : ι → S → (∀ j, A j) → ℝ)
    (γ : ℝ) (σ : ∀ j, S → A j → ℝ) : Prop :=
  (∀ j s, IsProbDist (σ j s)) ∧
    ∀ (i : ι) (s₀ : S) (τ : S → A i → ℝ), (∀ s, IsProbDist (τ s)) →
      sgPolicyValue P u γ (Function.update σ i τ) i s₀ ≤ sgPolicyValue P u γ σ i s₀

/-- Definitional equality for `ProbabilityTheory.IsStationaryNashEquilibrium`. -/
lemma isStationaryNashEquilibrium_def [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
    [∀ j, Fintype (A j)] (P : S → (∀ j, A j) → S → ℝ) (u : ι → S → (∀ j, A j) → ℝ)
    (γ : ℝ) (σ : ∀ j, S → A j → ℝ) :
    IsStationaryNashEquilibrium P u γ σ =
      ((∀ j s, IsProbDist (σ j s)) ∧
        ∀ (i : ι) (s₀ : S) (τ : S → A i → ℝ), (∀ s, IsProbDist (τ s)) →
          sgPolicyValue P u γ (Function.update σ i τ) i s₀ ≤ sgPolicyValue P u γ σ i s₀) :=
  rfl

private lemma isProbDist_update_of_isProbDist [DecidableEq ι] [∀ j, Fintype (A j)]
    {σ : ∀ j, S → A j → ℝ} (hσ : ∀ j s, IsProbDist (σ j s))
    {i : ι} {τ : S → A i → ℝ} (hτ : ∀ s, IsProbDist (τ s)) :
    ∀ j s, IsProbDist (Function.update σ i τ j s) := by
  intro j s
  rcases eq_or_ne j i with rfl | hji
  · rw [Function.update_self]
    exact hτ s
  · rw [Function.update_of_ne hji]
    exact hσ j s

private lemma one_le_one_sub_smul_inv_diag [Fintype S] [DecidableEq S]
    {M : Matrix S S ℝ} (hM : IsStochasticMatrix M) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) :
    1 ≤ (1 - γ • M)⁻¹ s s := by
  have hdet :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_smul_of_isStochasticMatrix hM hγ₀ hγ₁)
  have hmul : ((1 - γ • M) * (1 - γ • M)⁻¹) s s = (1 : Matrix S S ℝ) s s := by
    rw [Matrix.mul_nonsing_inv _ hdet]
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul] at hmul
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.one_apply_eq] at hmul
  have hinv_nonneg : ∀ s', 0 ≤ (1 - γ • M)⁻¹ s' s := fun s' ↦ by
    have h0 := one_sub_smul_inv_mulVec_nonneg hM hγ₀ hγ₁
      (r := fun k ↦ if k = s then (1 : ℝ) else 0)
      (fun k ↦ by split_ifs <;> norm_num) s'
    simpa [mulVec, dotProduct] using h0
  have hsum_nonneg : 0 ≤ γ * ∑ s', M s s' * (1 - γ • M)⁻¹ s' s :=
    mul_nonneg hγ₀ (sum_nonneg fun s' _ ↦ mul_nonneg (hM.nonneg s s') (hinv_nonneg s'))
  linarith

/-- **One-shot deviation / Bellman optimality characterization of stationary Nash equilibrium**:
a profile $\sigma$ of statewise action distributions is a stationary Nash equilibrium if and only
if at every player $i$, state $s$, and mixed action $y \in \Delta(A_i)$,
$Q_{V_i^\sigma, \sigma, i}(s, y) \le V_i^\sigma(s)$. -/
theorem isStationaryNashEquilibrium_iff_bellman [Fintype ι] [DecidableEq ι] [Fintype S]
    [DecidableEq S] [∀ j, Fintype (A j)] {P : S → (∀ j, A j) → S → ℝ}
    (hP : IsStochasticGameKernel P) (u : ι → S → (∀ j, A j) → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {σ : ∀ j, S → A j → ℝ} :
    IsStationaryNashEquilibrium P u γ σ ↔
      (∀ j s, IsProbDist (σ j s)) ∧
        ∀ (i : ι) (s : S) (y : A i → ℝ), IsProbDist y →
          sgContinuationQ P u γ (sgPolicyValue P u γ σ i) σ i s y ≤
            sgPolicyValue P u γ σ i s := by
  refine ⟨fun ⟨hσ, hne⟩ ↦ ⟨hσ, fun i s y hy ↦ ?_⟩, fun ⟨hσ, hopt⟩ ↦ ⟨hσ, fun i s₀ τ hτ ↦ ?_⟩⟩
  · let τ : S → A i → ℝ := fun s' ↦ if s' = s then y else σ i s'
    have hτ : ∀ s', IsProbDist (τ s') := fun s' ↦ by
      dsimp [τ]; split_ifs
      · exact hy
      · exact hσ i s'
    let σ' := Function.update σ i τ
    have hσ' := isProbDist_update_of_isProbDist hσ hτ
    let M' := sgPolicyTransition P σ'
    have hM' := isStochasticMatrix_sgPolicyTransition hP hσ'
    have hdet' :=
      (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_smul_of_isStochasticMatrix hM' hγ₀ hγ₁)
    let v := sgPolicyValue P u γ σ i
    let v' := sgPolicyValue P u γ σ' i
    let d : S → ℝ := fun s' ↦ if s' = s then sgContinuationQ P u γ v σ i s y - v s else 0
    have hlin : (1 - γ • M') *ᵥ (v' - v) = d := by
      ext s'
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, d]
      by_cases hs' : s' = s
      · subst hs'
        have hτs : τ s' = y := by
          change (if s' = s' then y else σ i s') = y
          exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
        have hb := sgPolicyValue_bellman_eq hP u hγ₀ hγ₁ hσ' i s'
        have hq' := sgContinuationQ_update_eq P u γ v' σ i s' τ
        have hq := sgContinuationQ_update_eq P u γ v σ i s' τ
        rw [hτs] at hq' hq
        have hsum_diff : γ * ∑ k, M' s' k * (v' k - v k) =
            (γ * ∑ k, sgPolicyTransition P (Function.update σ i τ) s' k * v' k) -
              (γ * ∑ k, sgPolicyTransition P (Function.update σ i τ) s' k * v k) := by
          rw [← mul_sub, ← sum_sub_distrib]
          congr 1
          refine sum_congr rfl fun k _ ↦ ?_
          change sgPolicyTransition P (Function.update σ i τ) s' k * (v' k - v k) = _
          ring
        change sgPolicyValue P u γ (Function.update σ i τ) i s' - sgPolicyValue P u γ σ i s' -
          γ * ∑ k, M' s' k * (v' k - v k) =
            if s' = s' then sgContinuationQ P u γ v σ i s' y - sgPolicyValue P u γ σ i s' else 0
        rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        linarith
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs']
        have hagree : ∀ j, σ' j s' = σ j s' := fun j ↦ by
          dsimp [σ']
          rcases eq_or_ne j i with rfl | hji
          · rw [Function.update_self]
            exact ite_eq_right_iff.mpr fun h ↦ absurd h hs'
          · exact congr_fun (Function.update_of_ne hji τ σ) s'
        have hr_eq : sgPolicyReward u σ' i s' = sgPolicyReward u σ i s' := by
          simp only [sgPolicyReward_apply]
          refine sum_congr rfl fun a _ ↦ ?_
          congr 1
          exact prod_congr rfl fun j _ ↦ congr_fun (hagree j) (a j)
        have hM_eq : ∀ k, M' s' k = sgPolicyTransition P σ s' k := fun k ↦ by
          simp only [M', sgPolicyTransition_apply]
          refine sum_congr rfl fun a _ ↦ ?_
          congr 1
          exact prod_congr rfl fun j _ ↦ congr_fun (hagree j) (a j)
        have hv' := sgPolicyValue_bellman_eq hP u hγ₀ hγ₁ hσ' i s'
        have hv := sgPolicyValue_bellman_eq hP u hγ₀ hγ₁ hσ i s'
        have hsum_diff : γ * ∑ k, M' s' k * (v' k - v k) =
            (γ * ∑ k, sgPolicyTransition P (Function.update σ i τ) s' k * v' k) -
              (γ * ∑ k, sgPolicyTransition P σ s' k * v k) := by
          rw [← mul_sub, ← sum_sub_distrib]
          congr 1
          refine sum_congr rfl fun k _ ↦ ?_
          have hk : sgPolicyTransition P (Function.update σ i τ) s' k =
              sgPolicyTransition P σ s' k := hM_eq k
          rw [hM_eq k, hk]
          change sgPolicyTransition P σ s' k * (v' k - v k) = _
          ring
        change sgPolicyValue P u γ (Function.update σ i τ) i s' - sgPolicyValue P u γ σ i s' -
          γ * ∑ k, M' s' k * (v' k - v k) = 0
        have hr_eq' : sgPolicyReward u (Function.update σ i τ) i s' = sgPolicyReward u σ i s' :=
          hr_eq
        linarith
    have hsol : v' - v = (1 - γ • M')⁻¹ *ᵥ d := by
      rw [← hlin, mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet', one_mulVec]
    have hs_eval : v' s - v s = (1 - γ • M')⁻¹ s s * (sgContinuationQ P u γ v σ i s y - v s) := by
      have hs := congr_fun hsol s
      simp only [Pi.sub_apply, mulVec, dotProduct, d, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hs
      exact hs
    have hdiag_pos : 0 < (1 - γ • M')⁻¹ s s :=
      lt_of_lt_of_le zero_lt_one (one_le_one_sub_smul_inv_diag hM' hγ₀ hγ₁ s)
    have hle_zero : v' s - v s ≤ 0 := sub_nonpos.mpr (hne i s τ hτ)
    have hq_le : sgContinuationQ P u γ v σ i s y - v s ≤ 0 :=
      nonpos_of_mul_nonpos_right (hs_eval ▸ hle_zero) hdiag_pos
    exact sub_nonpos.mp hq_le
  · have hσ' := isProbDist_update_of_isProbDist hσ hτ
    refine sgPolicyValue_le_of_bellman_le hP u hγ₀ hγ₁ hσ' i (fun s ↦ ?_) s₀
    rw [← sgContinuationQ_update_eq]
    exact hopt i s (τ s) (hτ s)

end StageContinuationAndNash

/-! ### 4. Fink's Equilibrium Theorem (1964) and Concrete Example -/

section FinkTheorem

open Finset Filter Set Topology

variable {ι S : Type*} {A : ι → Type*}

private lemma isCompact_isProbDist {X : Type*} [Fintype X] :
    IsCompact {p : X → ℝ | IsProbDist p} := by
  have hclosed : IsClosed {p : X → ℝ | IsProbDist p} := by
    have heq : {p : X → ℝ | IsProbDist p} =
        (⋂ x : X, {p : X → ℝ | 0 ≤ p x}) ∩ {p : X → ℝ | ∑ x, p x = 1} := by
      ext p
      simp [isProbDist_iff]
    rw [heq]
    exact (isClosed_iInter fun x ↦ isClosed_le continuous_const (continuous_apply x)).inter
      (isClosed_eq (continuous_finsetSum Finset.univ fun x _ ↦ continuous_apply x) continuous_const)
  have hsub : {p : X → ℝ | IsProbDist p} ⊆ Set.univ.pi fun _ : X ↦ Set.Icc (0 : ℝ) 1 :=
    fun p hp x _ ↦ hp.mem_Icc x
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hclosed hsub

private lemma convex_isProbDist {X : Type*} [Fintype X] :
    Convex ℝ {p : X → ℝ | IsProbDist p} := by
  intro p hp q hq a b ha hb hab
  change IsProbDist p at hp
  change IsProbDist q at hq
  change IsProbDist (a • p + b • q)
  rw [isProbDist_iff]
  refine ⟨fun x ↦ add_nonneg (mul_nonneg ha (hp.nonneg x)) (mul_nonneg hb (hq.nonneg x)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, hp.sum_eq_one, hq.sum_eq_one, mul_one, hab]

private lemma nonempty_isProbDist {X : Type*} [Fintype X] [Nonempty X] :
    {p : X → ℝ | IsProbDist p}.Nonempty := by
  classical
  exact ⟨Pi.single (Classical.arbitrary X) 1, isProbDist_pi_single _⟩

/-- **Fink's Theorem (1964)**: every finite $N$-player discounted stochastic game with finite state
space $S$, nonempty finite action spaces $(A_j)_{j \in \iota}$, stochastic transition kernel $P$,
and discount factor $0 \le \gamma < 1$ admits a stationary Nash equilibrium in mixed strategies. -/
theorem exists_stationaryNashEquilibrium [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
    [∀ j, Fintype (A j)] [∀ j, Nonempty (A j)] {P : S → (∀ j, A j) → S → ℝ}
    (hP : IsStochasticGameKernel P) (u : ι → S → (∀ j, A j) → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ∃ σ : ∀ j, S → A j → ℝ, IsStationaryNashEquilibrium P u γ σ := by
  let K : Set (∀ j, S → A j → ℝ) := {σ | ∀ j s, IsProbDist (σ j s)}
  have hK_eq : K = Set.univ.pi fun j ↦ Set.univ.pi fun _ : S ↦ {p : A j → ℝ | IsProbDist p} := by
    ext σ
    simp [K]
  have hK_ne : K.Nonempty := by
    choose p₀ hp₀ using fun j : ι ↦ nonempty_isProbDist (X := A j)
    exact ⟨fun j _ ↦ p₀ j, fun j _ ↦ hp₀ j⟩
  have hK_comp : IsCompact K := by
    rw [hK_eq]
    exact isCompact_univ_pi fun j ↦ isCompact_univ_pi fun _ ↦ isCompact_isProbDist
  have hK_conv : Convex ℝ K := by
    rw [hK_eq]
    exact convex_pi fun j _ ↦ convex_pi fun _ _ ↦ convex_isProbDist
  let obj (i : ι) (s : S) (σ : ∀ j, S → A j → ℝ) (y : A i → ℝ) : ℝ :=
    sgContinuationQ P u γ (sgPolicyValue P u γ σ i) σ i s y
  let BR_is (i : ι) (s : S) (σ : ∀ j, S → A j → ℝ) : Set (A i → ℝ) :=
    GameTheory.argmaxOn {y : A i → ℝ | IsProbDist y} (obj i s) σ
  let BR (σ : ∀ j, S → A j → ℝ) : Set (∀ j, S → A j → ℝ) :=
    Set.pi Set.univ fun i ↦ Set.pi Set.univ fun s ↦ BR_is i s σ
  have hobj_add (i : ι) (s : S) (σ : ∀ j, S → A j → ℝ) (y₁ y₂ : A i → ℝ) :
      obj i s σ (y₁ + y₂) = obj i s σ y₁ + obj i s σ y₂ := by
    simp only [obj, sgContinuationQ_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  have hobj_smul (i : ι) (s : S) (σ : ∀ j, S → A j → ℝ) (c : ℝ) (y : A i → ℝ) :
      obj i s σ (c • y) = c * obj i s σ y := by
    simp only [obj, sgContinuationQ_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  have hobj_cont_y (i : ι) (s : S) (σ : ∀ j, S → A j → ℝ) : Continuous (obj i s σ) := by
    simp only [obj, sgContinuationQ_apply]
    exact continuous_finsetSum Finset.univ fun a _ ↦
      ((continuous_apply (a i)).mul continuous_const).mul continuous_const
  have hobj_cont_on (i : ι) (s : S) :
      ContinuousOn (Function.uncurry (obj i s)) (K ×ˢ {y : A i → ℝ | IsProbDist y}) := by
    change ContinuousOn (fun p : (∀ j, S → A j → ℝ) × (A i → ℝ) ↦ obj i s p.1 p.2)
      (K ×ˢ {y : A i → ℝ | IsProbDist y})
    simp only [obj, sgContinuationQ_apply]
    refine continuousOn_finsetSum Finset.univ fun a _ ↦ ?_
    have hy : ContinuousOn (fun p : (∀ j, S → A j → ℝ) × (A i → ℝ) ↦ p.2 (a i))
        (K ×ˢ {y : A i → ℝ | IsProbDist y}) :=
      ((continuous_apply (a i)).comp continuous_snd).continuousOn
    have hprod_other : ContinuousOn
        (fun p : (∀ j, S → A j → ℝ) × (A i → ℝ) ↦ ∏ j ∈ Finset.univ.erase i, p.1 j s (a j))
        (K ×ˢ {y : A i → ℝ | IsProbDist y}) := by
      refine continuousOn_finsetProd (Finset.univ.erase i) fun j _ ↦ ?_
      have hc : Continuous (fun p : (∀ j, S → A j → ℝ) × (A i → ℝ) ↦ p.1 j s (a j)) := by
        fun_prop
      exact hc.continuousOn
    have hval_cont : ContinuousOn
        (fun p : (∀ j, S → A j → ℝ) × (A i → ℝ) ↦
          u i s a + γ * ∑ s', P s a s' * sgPolicyValue P u γ p.1 i s')
        (K ×ˢ {y : A i → ℝ | IsProbDist y}) := by
      refine continuousOn_const.add (continuousOn_const.mul (continuousOn_finsetSum Finset.univ
        fun s' _ ↦ continuousOn_const.mul ?_))
      exact ((continuous_apply s').comp_continuousOn
        (continuous_sgPolicyValue hP u hγ₀ hγ₁ i)).comp
        continuous_fst.continuousOn (fun _ hp ↦ (Set.mem_prod.mp hp).1)
    exact (hy.mul hprod_other).mul hval_cont
  have hBR_sub : ∀ σ ∈ K, BR σ ⊆ K := by
    intro σ _ σ' hσ' i s
    have hmem : σ' i s ∈ BR_is i s σ := hσ' i (Set.mem_univ i) s (Set.mem_univ s)
    exact GameTheory.argmaxOn_subset hmem
  have hBR_ne : ∀ σ ∈ K, (BR σ).Nonempty := by
    intro σ _
    have hne_is : ∀ (i : ι) (s : S), (BR_is i s σ).Nonempty := fun i s ↦
      GameTheory.nonempty_argmaxOn nonempty_isProbDist isCompact_isProbDist
        (hobj_cont_y i s σ).continuousOn
    choose y hy using hne_is
    exact ⟨y, fun i _ s _ ↦ hy i s⟩
  have hBR_conv : ∀ σ ∈ K, Convex ℝ (BR σ) := by
    intro σ _
    refine convex_pi fun i _ ↦ convex_pi fun s _ ↦ ?_
    refine GameTheory.convex_argmaxOn fun r y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ ?_
    refine ⟨convex_isProbDist hy₁.1 hy₂.1 ha hb hab, ?_⟩
    rw [hobj_add, hobj_smul, hobj_smul]
    have h1 : a * r ≤ a * obj i s σ y₁ := mul_le_mul_of_nonneg_left hy₁.2 ha
    have h2 : b * r ≤ b * obj i s σ y₂ := mul_le_mul_of_nonneg_left hy₂.2 hb
    linarith [show (a + b) * r = r by rw [hab, one_mul]]
  have hBR_closed : GameTheory.HasClosedGraphOn K K BR := by
    have hclosed_is : ∀ (i : ι) (s : S),
        GameTheory.HasClosedGraphOn K {y : A i → ℝ | IsProbDist y} (BR_is i s) := fun i s ↦
      GameTheory.hasClosedGraphOn_argmaxOn (hobj_cont_on i s)
    have hclosed_i : ∀ i : ι,
        GameTheory.HasClosedGraphOn K
          (Set.pi Set.univ fun _ : S ↦ {y : A i → ℝ | IsProbDist y})
          (fun σ ↦ Set.pi Set.univ fun s ↦ BR_is i s σ) := fun i ↦
      GameTheory.HasClosedGraphOn.pi fun s ↦ hclosed_is i s
    have hclosed_all := GameTheory.HasClosedGraphOn.pi hclosed_i
    rwa [← hK_eq] at hclosed_all
  obtain ⟨σ, hσK, hσBR⟩ :=
    GameTheory.kakutani_fixed_point hK_ne hK_comp hK_conv hBR_sub hBR_ne hBR_conv hBR_closed
  refine ⟨σ, (isStationaryNashEquilibrium_iff_bellman hP u hγ₀ hγ₁).mpr ⟨hσK, fun i s y hy ↦ ?_⟩⟩
  have hmem : σ i s ∈ BR_is i s σ := hσBR i (Set.mem_univ i) s (Set.mem_univ s)
  have hmax : obj i s σ y ≤ obj i s σ (σ i s) := (GameTheory.mem_argmaxOn_iff.mp hmem).2 y hy
  have hself : obj i s σ (σ i s) = sgPolicyValue P u γ σ i s := by
    change sgContinuationQ P u γ (sgPolicyValue P u γ σ i) σ i s (σ i s) = sgPolicyValue P u γ σ i s
    rw [sgContinuationQ_self_eq, ← sgPolicyValue_bellman_eq hP u hγ₀ hγ₁ hσK i s]
  linarith

/-- Concrete example of Fink's theorem on a two-player (`Fin 2`), two-state (`Bool`),
two-action (`Bool`) discounted stochastic game with strictly interior state- and action-dependent
transition probabilities and non-constant payoffs. -/
theorem exists_nontrivial_stationaryNashEquilibrium :
    ∃ (P : Bool → (Fin 2 → Bool) → Bool → ℝ)
      (u : Fin 2 → Bool → (Fin 2 → Bool) → ℝ)
      (σ : Fin 2 → Bool → Bool → ℝ),
      IsStochasticGameKernel P ∧
      (∃ s a s', 0 < P s a s' ∧ P s a s' < 1) ∧
      (∃ i s a₁ a₂, u i s a₁ ≠ u i s a₂) ∧
      IsStationaryNashEquilibrium P u (1 / 2) σ := by
  let P : Bool → (Fin 2 → Bool) → Bool → ℝ := fun s a s' ↦
    if a 0 = a 1 then (if s' = s then 3 / 4 else 1 / 4)
    else (if s' = s then 1 / 4 else 3 / 4)
  let u : Fin 2 → Bool → (Fin 2 → Bool) → ℝ := fun i s a ↦
    if i = 0 then (if a 0 = a 1 then (if s then 2 else 1) else 0)
    else (if a 0 ≠ a 1 then (if s then 1 else 2) else 0)
  have hP : IsStochasticGameKernel P := by
    rw [isStochasticGameKernel_iff]
    intro a
    refine ⟨fun s s' ↦ ?_, fun s ↦ ?_⟩
    · dsimp [P]; split_ifs <;> norm_num
    · rw [Fintype.sum_bool]
      dsimp [P]
      cases s <;> by_cases ha : a 0 = a 1 <;> simp [ha] <;> norm_num
  obtain ⟨σ, hσ⟩ :=
    exists_stationaryNashEquilibrium hP u (γ := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨P, u, σ, hP, ⟨false, fun _ ↦ false, false, ?_⟩,
    ⟨0, false, fun _ ↦ false, fun i ↦ i = 0, ?_⟩, hσ⟩
  · dsimp [P]; norm_num
  · dsimp [u]; norm_num

end FinkTheorem

end ProbabilityTheory
