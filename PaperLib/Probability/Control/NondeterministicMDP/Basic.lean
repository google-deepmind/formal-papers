module

public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Algebra.Order.Group.Finset
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Discounted Nondeterministic Markov Decision Processes: Policy Evaluation and Trajectory Bounds

Operator-theoretic and pathwise foundations for infinite-horizon discounted nondeterministic Markov
decision processes (MDPs) on finite state spaces with transition correspondence
$\Delta : S \to A \to \mathcal{P}_{\mathrm{fin}}(S)$ and enabled-action sets
$E : S \to \mathcal{P}_{\mathrm{fin}}(A)$:

- Infinite-horizon discounted returns `ndReturn` along state-action trajectories, absolute
  summability (`summable_ndReturn`), zero-discount evaluation, one-step Bellman recursion
  (`ndReturn_succ`), and admissible runs (`IsAdmissibleRun`).
- Maximal (angelic) and minimal (adversarial) action-value Bellman evaluators (`ndMaxActionVal`,
  `ndMinActionVal`), stationary deterministic policy Bellman operators on $S \to \mathbb{R}$
  (`ndMaxPolicyBellmanOp`, `ndMinPolicyBellmanOp`), and policy $Q$-Bellman operators on
  $(\Sigma s : S, \{a : A // a \in E(s)\}) \to \mathbb{R}$ (`ndMaxPolicyQBellmanOp`,
  `ndMinPolicyQBellmanOp`).
- Supremum-norm $\gamma$-contractions (`ContractingWith`) for $0 \le \gamma < 1$, unique Banach
  fixed-point value and $Q$-value vectors (`ndMaxPolicyValue`, `ndMinPolicyValue`,
  `ndMaxPolicyQValue`, `ndMinPolicyQValue`), superharmonic and subharmonic verification principles,
  state-action consistency equations, reward-interval order preservation, pathwise discounted return
  bounds, and attainment of extremal trajectories.

## Main declarations

- `PaperLib.ProbabilityTheory.ndReturn`, `PaperLib.ProbabilityTheory.summable_ndReturn`,
  `PaperLib.ProbabilityTheory.ndReturn_zero_discount`, `PaperLib.ProbabilityTheory.ndReturn_succ`,
  `PaperLib.ProbabilityTheory.IsAdmissibleRun`: infinite-horizon discounted returns and
  admissible runs.
- `PaperLib.ProbabilityTheory.ndMaxActionVal`, `PaperLib.ProbabilityTheory.ndMinActionVal`,
  `PaperLib.ProbabilityTheory.ndMaxPolicyBellmanOp`,
  `PaperLib.ProbabilityTheory.ndMinPolicyBellmanOp`,
  `PaperLib.ProbabilityTheory.ndMaxPolicyQBellmanOp`,
  `PaperLib.ProbabilityTheory.ndMinPolicyQBellmanOp`: maximal and minimal action evaluators and
  deterministic policy state/$Q$-Bellman operators.
- `PaperLib.ProbabilityTheory.contractingWith_ndMaxPolicyBellmanOp`,
  `PaperLib.ProbabilityTheory.contractingWith_ndMinPolicyBellmanOp`,
  `PaperLib.ProbabilityTheory.contractingWith_ndMaxPolicyQBellmanOp`,
  `PaperLib.ProbabilityTheory.contractingWith_ndMinPolicyQBellmanOp`,
  `PaperLib.ProbabilityTheory.ndMaxPolicyValue`, `PaperLib.ProbabilityTheory.ndMinPolicyValue`,
  `PaperLib.ProbabilityTheory.ndMaxPolicyQValue`,
  `PaperLib.ProbabilityTheory.ndMinPolicyQValue`: Banach contractions, unique fixed points, and
  verification principles.
- `PaperLib.ProbabilityTheory.ndMaxPolicyValue_eq_ndMaxPolicyQValue`,
  `PaperLib.ProbabilityTheory.ndMaxPolicyQValue_apply_eq`,
  `PaperLib.ProbabilityTheory.ndMinPolicyValue_eq_ndMinPolicyQValue`,
  `PaperLib.ProbabilityTheory.ndMinPolicyQValue_apply_eq`,
  `PaperLib.ProbabilityTheory.ndMinPolicyValue_le_ndMaxPolicyValue`,
  `PaperLib.ProbabilityTheory.ndMinPolicyQValue_le_ndMaxPolicyQValue`: state/$Q$ consistency
  relations and reward-interval order preservation.
- `PaperLib.ProbabilityTheory.ndReturn_le_ndMaxPolicyValue`,
  `PaperLib.ProbabilityTheory.ndMinPolicyValue_le_ndReturn`,
  `PaperLib.ProbabilityTheory.exists_ndReturn_eq_ndMaxPolicyValue`,
  `PaperLib.ProbabilityTheory.exists_ndReturn_eq_ndMinPolicyValue`: pathwise return bounds and
  attainment of extremal trajectories.

## References

* Sadek Belamfedel Alaoui, Adnane Saoud, *How to discretize continuous state-action spaces in
  Q-learning: A symbolic control approach*, arXiv:2406.01548 (2024) (source licensed under CC BY
  4.0).
-/

public section
noncomputable section
open scoped BigOperators NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### Discounted Returns and Admissible Runs -/

section DiscountedReturn
variable {S A : Type*}

/-- Infinite-horizon discounted return $\sum_{i=0}^\infty \gamma^i r(s_{k+i}, a_{k+i})$ along
a state-action trajectory $(s, a)$ starting at step $k$. -/
def ndReturn (r : S → A → ℝ) (γ : ℝ) (s : ℕ → S) (a : ℕ → A) (k : ℕ) : ℝ :=
  ∑' i : ℕ, γ ^ i * r (s (k + i)) (a (k + i))

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.ndReturn`. -/
lemma ndReturn_def (r : S → A → ℝ) (γ : ℝ) (s : ℕ → S) (a : ℕ → A) (k : ℕ) :
    ndReturn r γ s a k = ∑' i : ℕ, γ ^ i * r (s (k + i)) (a (k + i)) := (rfl)

/-- At zero discount $\gamma = 0$, `ndReturn` reduces to the immediate reward $r(s_k, a_k)$. -/
@[simp, grind =]
theorem ndReturn_zero_discount (r : S → A → ℝ) (s : ℕ → S) (a : ℕ → A) (k : ℕ) :
    ndReturn r 0 s a k = r (s k) (a k) := by
  rw [ndReturn_def, tsum_eq_single 0]
  · simp
  · intro i hi
    simp [hi]

/-- Under identically zero rewards, `ndReturn` vanishes identically. -/
@[simp, grind =]
theorem ndReturn_zero_reward (γ : ℝ) (s : ℕ → S) (a : ℕ → A) (k : ℕ) :
    ndReturn (fun _ _ ↦ (0 : ℝ)) γ s a k = 0 := by
  simp [ndReturn_def]

/-- Absolute summability of `ndReturn` whenever rewards along the trajectory are bounded and
$|\gamma| < 1$. -/
theorem summable_ndReturn_of_bounded {r : S → A → ℝ} {γ M : ℝ} (hγ : |γ| < 1)
    (hr : ∀ x y, |r x y| ≤ M) (s : ℕ → S) (a : ℕ → A) (k : ℕ) :
    Summable (fun i : ℕ ↦ γ ^ i * r (s (k + i)) (a (k + i))) := by
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (abs_nonneg γ) hγ).mul_right M) fun i ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_left (hr _ _) (pow_nonneg (abs_nonneg γ) i)

/-- Absolute summability of `ndReturn` on finite state and action spaces for $|\gamma| < 1$. -/
theorem summable_ndReturn [Finite S] [Finite A] (r : S → A → ℝ) {γ : ℝ} (hγ : |γ| < 1)
    (s : ℕ → S) (a : ℕ → A) (k : ℕ) :
    Summable (fun i : ℕ ↦ γ ^ i * r (s (k + i)) (a (k + i))) := by
  let : Fintype S := Fintype.ofFinite S
  let : Fintype A := Fintype.ofFinite A
  let : Nonempty S := ⟨s 0⟩
  let : Nonempty A := ⟨a 0⟩
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun p : S × A ↦ |r p.1 p.2|)
  have hr : ∀ x y, |r x y| ≤ M := fun x y ↦
    Finset.le_sup' (fun p : S × A ↦ |r p.1 p.2|) (Finset.mem_univ (x, y))
  exact summable_ndReturn_of_bounded hγ hr s a k

/-- One-step tail recursion for `ndReturn` under a summability hypothesis. -/
theorem ndReturn_succ_of_summable {r : S → A → ℝ} {γ : ℝ} {s : ℕ → S} {a : ℕ → A} {k : ℕ}
    (hsum : Summable (fun i : ℕ ↦ γ ^ i * r (s (k + i)) (a (k + i)))) :
    ndReturn r γ s a k = r (s k) (a k) + γ * ndReturn r γ s a (k + 1) := by
  rw [ndReturn_def, hsum.tsum_eq_zero_add]
  simp only [pow_zero, add_zero, one_mul, pow_succ', mul_assoc]
  rw [tsum_mul_left]
  exact congr_arg (r (s k) (a k) + γ * ·)
    (tsum_congr fun i ↦ by rw [Nat.add_right_comm k 1 i, Nat.add_assoc])

/-- One-step consistency equation $G_k = r(s_k, a_k) + \gamma G_{k+1}$ on finite state and
action spaces for $|\gamma| < 1$. -/
theorem ndReturn_succ [Finite S] [Finite A] (r : S → A → ℝ) {γ : ℝ} (hγ : |γ| < 1)
    (s : ℕ → S) (a : ℕ → A) (k : ℕ) :
    ndReturn r γ s a k = r (s k) (a k) + γ * ndReturn r γ s a (k + 1) :=
  ndReturn_succ_of_summable (summable_ndReturn r hγ s a k)

/-- Pointwise monotonicity of `ndReturn` in the reward function for $0 \le \gamma < 1$. -/
theorem ndReturn_mono [Finite S] [Finite A] {r₁ r₂ : S → A → ℝ} (hr : r₁ ≤ r₂)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : ℕ → S) (a : ℕ → A) (k : ℕ) :
    ndReturn r₁ γ s a k ≤ ndReturn r₂ γ s a k := by
  have hγ : |γ| < 1 := abs_lt.mpr ⟨by linarith, hγ₁⟩
  refine Summable.tsum_le_tsum (fun i ↦ ?_)
    (summable_ndReturn r₁ hγ s a k) (summable_ndReturn r₂ hγ s a k)
  exact mul_le_mul_of_nonneg_left (hr _ _) (pow_nonneg hγ₀ i)

/-- Uniform bound $|G_k| \le M / (1 - |\gamma|)$ when $|r(x, y)| \le M$ everywhere and
$|\gamma| < 1$. -/
theorem abs_ndReturn_le {r : S → A → ℝ} {γ M : ℝ} (hγ : |γ| < 1) (hr : ∀ x y, |r x y| ≤ M)
    (s : ℕ → S) (a : ℕ → A) (k : ℕ) :
    |ndReturn r γ s a k| ≤ M / (1 - |γ|) := by
  have hbound : HasSum (fun i : ℕ ↦ |γ| ^ i * M) ((1 - |γ|)⁻¹ * M) :=
    (hasSum_geometric_of_lt_one (abs_nonneg γ) hγ).mul_right M
  rw [ndReturn_def, ← Real.norm_eq_abs]
  refine (tsum_of_norm_bounded hbound fun i ↦ ?_).trans_eq (by ring)
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_left (hr _ _) (pow_nonneg (abs_nonneg γ) i)

/-- A state-action trajectory $(s_t, a_t)_{t \in \mathbb{N}}$ is admissible for $(E, \Delta)$ if
$a_t \in E(s_t)$ and $s_{t+1} \in \Delta(s_t, a_t)$ at every step $t \in \mathbb{N}$. -/
def IsAdmissibleRun (E : S → Finset A) (Δ : S → A → Finset S)
    (s : ℕ → S) (a : ℕ → A) : Prop :=
  ∀ t : ℕ, a t ∈ E (s t) ∧ s (t + 1) ∈ Δ (s t) (a t)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsAdmissibleRun`. -/
lemma isAdmissibleRun_def (E : S → Finset A) (Δ : S → A → Finset S)
    (s : ℕ → S) (a : ℕ → A) :
    IsAdmissibleRun E Δ s a =
      (∀ t : ℕ, a t ∈ E (s t) ∧ s (t + 1) ∈ Δ (s t) (a t)) := (rfl)

/-- Characterization of `PaperLib.ProbabilityTheory.IsAdmissibleRun`. -/
@[grind =]
lemma isAdmissibleRun_iff {E : S → Finset A} {Δ : S → A → Finset S}
    {s : ℕ → S} {a : ℕ → A} :
    IsAdmissibleRun E Δ s a ↔ ∀ t : ℕ, a t ∈ E (s t) ∧ s (t + 1) ∈ Δ (s t) (a t) :=
  Iff.rfl

/-- Nontrivial positive witness on `Fin 2` for `IsAdmissibleRun`. -/
theorem exists_isAdmissibleRun_fin_two :
    ∃ (E : Fin 2 → Finset (Fin 2)) (Δ : Fin 2 → Fin 2 → Finset (Fin 2))
      (s : ℕ → Fin 2) (a : ℕ → Fin 2), IsAdmissibleRun E Δ s a := by
  refine ⟨fun _ ↦ Finset.univ, fun _ a ↦ {a}, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ ?_⟩
  simp

/-- Nontrivial negative witness on `Fin 2` violating `IsAdmissibleRun`. -/
theorem exists_not_isAdmissibleRun_fin_two :
    ∃ (E : Fin 2 → Finset (Fin 2)) (Δ : Fin 2 → Fin 2 → Finset (Fin 2))
      (s : ℕ → Fin 2) (a : ℕ → Fin 2), ¬ IsAdmissibleRun E Δ s a := by
  refine ⟨fun _ ↦ {0}, fun _ _ ↦ {0}, fun _ ↦ 0, fun _ ↦ 1, fun h ↦ ?_⟩
  exact absurd (h 0).1 (by decide)
end DiscountedReturn

/-! ### Maximal and Minimal Action Evaluators and Policy Bellman Operators -/

section ActionAndPolicyBellmanDefs
variable {S A : Type*} (E : S → Finset A) (Δ : S → A → Finset S)
  (hΔ : ∀ s, ∀ a ∈ E s, (Δ s a).Nonempty) (r : S → A → ℝ)

private lemma finset_inf'_add_const {ι : Type*} (t : Finset ι) (ht : t.Nonempty)
    (f : ι → ℝ) (c : ℝ) :
    t.inf' ht (fun i ↦ f i + c) = t.inf' ht f + c := by
  refine le_antisymm ?_ (Finset.le_inf' ht _ fun i hi ↦ add_le_add_left (Finset.inf'_le f hi) c)
  obtain ⟨i, hi, hmin⟩ := Finset.exists_mem_eq_inf' ht f
  rw [hmin]
  exact Finset.inf'_le (fun j ↦ f j + c) hi

/-- Maximal (angelic) state-action Bellman evaluator
$r(s, a) + \gamma \max_{s' \in \Delta(s, a)} v(s')$ for an enabled action $a \in E(s)$. -/
def ndMaxActionVal (γ : ℝ) (v : S → ℝ) (s : S) (a : {a : A // a ∈ E s}) : ℝ :=
  r s a.val + γ * (Δ s a.val).sup' (hΔ s a.val a.property) v

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.ndMaxActionVal`. -/
lemma ndMaxActionVal_def (γ : ℝ) (v : S → ℝ) (s : S) (a : {a : A // a ∈ E s}) :
    ndMaxActionVal E Δ hΔ r γ v s a =
      r s a.val + γ * (Δ s a.val).sup' (hΔ s a.val a.property) v := (rfl)

/-- At zero discount $\gamma = 0$, `ndMaxActionVal` reduces to the immediate reward. -/
@[simp, grind =]
lemma ndMaxActionVal_zero_discount (v : S → ℝ) (s : S) (a : {a : A // a ∈ E s}) :
    ndMaxActionVal E Δ hΔ r 0 v s a = r s a.val := by
  simp [ndMaxActionVal]

/-- Shifting $v$ by a constant $c$ shifts `ndMaxActionVal` by $\gamma c$. -/
lemma ndMaxActionVal_add_const (γ : ℝ) (v : S → ℝ) (c : ℝ) (s : S)
    (a : {a : A // a ∈ E s}) :
    ndMaxActionVal E Δ hΔ r γ (v + Function.const S c) s a =
      ndMaxActionVal E Δ hΔ r γ v s a + γ * c := by
  rw [ndMaxActionVal_def, ndMaxActionVal_def]
  change r s a.val + γ * (Δ s a.val).sup' (hΔ s a.val a.property) (fun x ↦ v x + c) =
    r s a.val + γ * (Δ s a.val).sup' (hΔ s a.val a.property) v + γ * c
  rw [← Finset.sup'_add (Δ s a.val) v c (hΔ s a.val a.property)]
  ring

/-- For $\gamma \ge 0$, `ndMaxActionVal` is monotone in $v$. -/
lemma ndMaxActionVal_mono {γ : ℝ} (hγ₀ : 0 ≤ γ) {v w : S → ℝ} (hvw : v ≤ w) (s : S)
    (a : {a : A // a ∈ E s}) :
    ndMaxActionVal E Δ hΔ r γ v s a ≤ ndMaxActionVal E Δ hΔ r γ w s a := by
  rw [ndMaxActionVal_def, ndMaxActionVal_def]
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (Finset.sup'_mono_fun fun s' _ ↦ hvw s') hγ₀) _

/-- Monotonicity of `ndMaxActionVal` in the reward function $r$. -/
lemma ndMaxActionVal_mono_reward {r₁ r₂ : S → A → ℝ} (hr : r₁ ≤ r₂) (γ : ℝ) (v : S → ℝ)
    (s : S) (a : {a : A // a ∈ E s}) :
    ndMaxActionVal E Δ hΔ r₁ γ v s a ≤ ndMaxActionVal E Δ hΔ r₂ γ v s a :=
  add_le_add_left (hr s a.val) _

/-- Minimal (adversarial) state-action Bellman evaluator
$r(s, a) + \gamma \min_{s' \in \Delta(s, a)} v(s')$ for an enabled action $a \in E(s)$. -/
def ndMinActionVal (γ : ℝ) (v : S → ℝ) (s : S) (a : {a : A // a ∈ E s}) : ℝ :=
  r s a.val + γ * (Δ s a.val).inf' (hΔ s a.val a.property) v

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.ndMinActionVal`. -/
lemma ndMinActionVal_def (γ : ℝ) (v : S → ℝ) (s : S) (a : {a : A // a ∈ E s}) :
    ndMinActionVal E Δ hΔ r γ v s a =
      r s a.val + γ * (Δ s a.val).inf' (hΔ s a.val a.property) v := (rfl)

/-- At zero discount $\gamma = 0$, `ndMinActionVal` reduces to the immediate reward. -/
@[simp, grind =]
lemma ndMinActionVal_zero_discount (v : S → ℝ) (s : S) (a : {a : A // a ∈ E s}) :
    ndMinActionVal E Δ hΔ r 0 v s a = r s a.val := by
  simp [ndMinActionVal]

/-- Shifting $v$ by a constant $c$ shifts `ndMinActionVal` by $\gamma c$. -/
lemma ndMinActionVal_add_const (γ : ℝ) (v : S → ℝ) (c : ℝ) (s : S)
    (a : {a : A // a ∈ E s}) :
    ndMinActionVal E Δ hΔ r γ (v + Function.const S c) s a =
      ndMinActionVal E Δ hΔ r γ v s a + γ * c := by
  rw [ndMinActionVal_def, ndMinActionVal_def]
  change r s a.val + γ * (Δ s a.val).inf' (hΔ s a.val a.property) (fun x ↦ v x + c) =
    r s a.val + γ * (Δ s a.val).inf' (hΔ s a.val a.property) v + γ * c
  rw [finset_inf'_add_const (Δ s a.val) (hΔ s a.val a.property) v c]
  ring

/-- For $\gamma \ge 0$, `ndMinActionVal` is monotone in $v$. -/
lemma ndMinActionVal_mono {γ : ℝ} (hγ₀ : 0 ≤ γ) {v w : S → ℝ} (hvw : v ≤ w) (s : S)
    (a : {a : A // a ∈ E s}) :
    ndMinActionVal E Δ hΔ r γ v s a ≤ ndMinActionVal E Δ hΔ r γ w s a := by
  rw [ndMinActionVal_def, ndMinActionVal_def]
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (Finset.inf'_mono_fun fun s' _ ↦ hvw s') hγ₀) _

/-- Monotonicity of `ndMinActionVal` in the reward function $r$. -/
lemma ndMinActionVal_mono_reward {r₁ r₂ : S → A → ℝ} (hr : r₁ ≤ r₂) (γ : ℝ) (v : S → ℝ)
    (s : S) (a : {a : A // a ∈ E s}) :
    ndMinActionVal E Δ hΔ r₁ γ v s a ≤ ndMinActionVal E Δ hΔ r₂ γ v s a :=
  add_le_add_left (hr s a.val) _

/-- Order comparison `ndMinActionVal ≤ ndMaxActionVal` whenever $r_{\min} \le r_{\max}$ and
$\gamma \ge 0$. -/
lemma ndMinActionVal_le_ndMaxActionVal {rMin rMax : S → A → ℝ} (hr : rMin ≤ rMax)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (v : S → ℝ) (s : S) (a : {a : A // a ∈ E s}) :
    ndMinActionVal E Δ hΔ rMin γ v s a ≤ ndMaxActionVal E Δ hΔ rMax γ v s a := by
  rw [ndMinActionVal_def, ndMaxActionVal_def]
  obtain ⟨s', hs'⟩ := hΔ s a.val a.property
  exact add_le_add (hr s a.val) (mul_le_mul_of_nonneg_left
    ((Finset.inf'_le _ hs').trans (Finset.le_sup' _ hs')) hγ₀)

/-- Maximal deterministic policy Bellman operator on $S \to \mathbb{R}$. -/
def ndMaxPolicyBellmanOp (γ : ℝ) (π : ∀ s : S, {a : A // a ∈ E s}) (v : S → ℝ) : S → ℝ :=
  fun s ↦ ndMaxActionVal E Δ hΔ r γ v s (π s)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.ndMaxPolicyBellmanOp`. -/
lemma ndMaxPolicyBellmanOp_def (γ : ℝ) (π : ∀ s : S, {a : A // a ∈ E s}) (v : S → ℝ) :
    ndMaxPolicyBellmanOp E Δ hΔ r γ π v =
      fun s ↦ ndMaxActionVal E Δ hΔ r γ v s (π s) := (rfl)

/-- Evaluation formula for `PaperLib.ProbabilityTheory.ndMaxPolicyBellmanOp` at a state `s`. -/
@[simp, grind =]
lemma ndMaxPolicyBellmanOp_apply (γ : ℝ) (π : ∀ s : S, {a : A // a ∈ E s}) (v : S → ℝ) (s : S) :
    ndMaxPolicyBellmanOp E Δ hΔ r γ π v s =
      r s (π s).val + γ * (Δ s (π s).val).sup' (hΔ s (π s).val (π s).property) v := (rfl)

/-- For $\gamma \ge 0$, `ndMaxPolicyBellmanOp` is monotone on $S \to \mathbb{R}$. -/
theorem ndMaxPolicyBellmanOp_mono {γ : ℝ} (hγ₀ : 0 ≤ γ) (π : ∀ s : S, {a : A // a ∈ E s}) :
    Monotone (ndMaxPolicyBellmanOp E Δ hΔ r γ π) :=
  fun _ _ hvw s ↦ ndMaxActionVal_mono E Δ hΔ r hγ₀ hvw s (π s)

/-- Constant-shift equivariance for `ndMaxPolicyBellmanOp`. -/
theorem ndMaxPolicyBellmanOp_add_const (γ : ℝ) (π : ∀ s : S, {a : A // a ∈ E s})
    (v : S → ℝ) (c : ℝ) :
    ndMaxPolicyBellmanOp E Δ hΔ r γ π (v + Function.const S c) =
      ndMaxPolicyBellmanOp E Δ hΔ r γ π v + Function.const S (γ * c) :=
  funext fun s ↦ ndMaxActionVal_add_const E Δ hΔ r γ v c s (π s)

/-- Minimal deterministic policy Bellman operator on $S \to \mathbb{R}$. -/
def ndMinPolicyBellmanOp (γ : ℝ) (π : ∀ s : S, {a : A // a ∈ E s}) (v : S → ℝ) : S → ℝ :=
  fun s ↦ ndMinActionVal E Δ hΔ r γ v s (π s)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.ndMinPolicyBellmanOp`. -/
lemma ndMinPolicyBellmanOp_def (γ : ℝ) (π : ∀ s : S, {a : A // a ∈ E s}) (v : S → ℝ) :
    ndMinPolicyBellmanOp E Δ hΔ r γ π v =
      fun s ↦ ndMinActionVal E Δ hΔ r γ v s (π s) := (rfl)

/-- Evaluation formula for `PaperLib.ProbabilityTheory.ndMinPolicyBellmanOp` at a state `s`. -/
@[simp, grind =]
lemma ndMinPolicyBellmanOp_apply (γ : ℝ) (π : ∀ s : S, {a : A // a ∈ E s}) (v : S → ℝ) (s : S) :
    ndMinPolicyBellmanOp E Δ hΔ r γ π v s =
      r s (π s).val + γ * (Δ s (π s).val).inf' (hΔ s (π s).val (π s).property) v := (rfl)

/-- For $\gamma \ge 0$, `ndMinPolicyBellmanOp` is monotone on $S \to \mathbb{R}$. -/
theorem ndMinPolicyBellmanOp_mono {γ : ℝ} (hγ₀ : 0 ≤ γ) (π : ∀ s : S, {a : A // a ∈ E s}) :
    Monotone (ndMinPolicyBellmanOp E Δ hΔ r γ π) :=
  fun _ _ hvw s ↦ ndMinActionVal_mono E Δ hΔ r hγ₀ hvw s (π s)

/-- Constant-shift equivariance for `ndMinPolicyBellmanOp`. -/
theorem ndMinPolicyBellmanOp_add_const (γ : ℝ) (π : ∀ s : S, {a : A // a ∈ E s})
    (v : S → ℝ) (c : ℝ) :
    ndMinPolicyBellmanOp E Δ hΔ r γ π (v + Function.const S c) =
      ndMinPolicyBellmanOp E Δ hΔ r γ π v + Function.const S (γ * c) :=
  funext fun s ↦ ndMinActionVal_add_const E Δ hΔ r γ v c s (π s)

/-- Maximal deterministic policy $Q$-Bellman operator on
$(\Sigma s : S, \{a : A // a \in E(s)\}) \to \mathbb{R}$. -/
def ndMaxPolicyQBellmanOp (γ : ℝ) (π : ∀ s : S, {a : A // a ∈ E s})
    (q : (Σ s : S, {a : A // a ∈ E s}) → ℝ) : (Σ s : S, {a : A // a ∈ E s}) → ℝ :=
  fun sa ↦ ndMaxActionVal E Δ hΔ r γ (fun s' ↦ q ⟨s', π s'⟩) sa.1 sa.2

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.ndMaxPolicyQBellmanOp`. -/
lemma ndMaxPolicyQBellmanOp_def (γ : ℝ) (π : ∀ s : S, {a : A // a ∈ E s})
    (q : (Σ s : S, {a : A // a ∈ E s}) → ℝ) :
    ndMaxPolicyQBellmanOp E Δ hΔ r γ π q =
      fun sa ↦ ndMaxActionVal E Δ hΔ r γ (fun s' ↦ q ⟨s', π s'⟩) sa.1 sa.2 := (rfl)

/-- Evaluation formula for `PaperLib.ProbabilityTheory.ndMaxPolicyQBellmanOp` at a state-action
pair. -/
@[simp, grind =]
lemma ndMaxPolicyQBellmanOp_apply (γ : ℝ) (π : ∀ s : S, {a : A // a ∈ E s})
    (q : (Σ s : S, {a : A // a ∈ E s}) → ℝ) (sa : Σ s : S, {a : A // a ∈ E s}) :
    ndMaxPolicyQBellmanOp E Δ hΔ r γ π q sa =
      r sa.1 sa.2.val + γ * (Δ sa.1 sa.2.val).sup' (hΔ sa.1 sa.2.val sa.2.property)
        (fun s' ↦ q ⟨s', π s'⟩) := (rfl)

/-- For $\gamma \ge 0$, `ndMaxPolicyQBellmanOp` is monotone. -/
theorem ndMaxPolicyQBellmanOp_mono {γ : ℝ} (hγ₀ : 0 ≤ γ) (π : ∀ s : S, {a : A // a ∈ E s}) :
    Monotone (ndMaxPolicyQBellmanOp E Δ hΔ r γ π) :=
  fun _ _ hqw sa ↦ ndMaxActionVal_mono E Δ hΔ r hγ₀ (fun s' ↦ hqw ⟨s', π s'⟩) sa.1 sa.2

/-- Constant-shift equivariance for `ndMaxPolicyQBellmanOp`. -/
theorem ndMaxPolicyQBellmanOp_add_const (γ : ℝ) (π : ∀ s : S, {a : A // a ∈ E s})
    (q : (Σ s : S, {a : A // a ∈ E s}) → ℝ) (c : ℝ) :
    ndMaxPolicyQBellmanOp E Δ hΔ r γ π (q + Function.const _ c) =
      ndMaxPolicyQBellmanOp E Δ hΔ r γ π q + Function.const _ (γ * c) :=
  funext fun sa ↦ ndMaxActionVal_add_const E Δ hΔ r γ (fun s' ↦ q ⟨s', π s'⟩) c sa.1 sa.2

/-- Minimal deterministic policy $Q$-Bellman operator on
$(\Sigma s : S, \{a : A // a \in E(s)\}) \to \mathbb{R}$. -/
def ndMinPolicyQBellmanOp (γ : ℝ) (π : ∀ s : S, {a : A // a ∈ E s})
    (q : (Σ s : S, {a : A // a ∈ E s}) → ℝ) : (Σ s : S, {a : A // a ∈ E s}) → ℝ :=
  fun sa ↦ ndMinActionVal E Δ hΔ r γ (fun s' ↦ q ⟨s', π s'⟩) sa.1 sa.2

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.ndMinPolicyQBellmanOp`. -/
lemma ndMinPolicyQBellmanOp_def (γ : ℝ) (π : ∀ s : S, {a : A // a ∈ E s})
    (q : (Σ s : S, {a : A // a ∈ E s}) → ℝ) :
    ndMinPolicyQBellmanOp E Δ hΔ r γ π q =
      fun sa ↦ ndMinActionVal E Δ hΔ r γ (fun s' ↦ q ⟨s', π s'⟩) sa.1 sa.2 := (rfl)

/-- Evaluation formula for `PaperLib.ProbabilityTheory.ndMinPolicyQBellmanOp` at a state-action
pair. -/
@[simp, grind =]
lemma ndMinPolicyQBellmanOp_apply (γ : ℝ) (π : ∀ s : S, {a : A // a ∈ E s})
    (q : (Σ s : S, {a : A // a ∈ E s}) → ℝ) (sa : Σ s : S, {a : A // a ∈ E s}) :
    ndMinPolicyQBellmanOp E Δ hΔ r γ π q sa =
      r sa.1 sa.2.val + γ * (Δ sa.1 sa.2.val).inf' (hΔ sa.1 sa.2.val sa.2.property)
        (fun s' ↦ q ⟨s', π s'⟩) := (rfl)

/-- For $\gamma \ge 0$, `ndMinPolicyQBellmanOp` is monotone. -/
theorem ndMinPolicyQBellmanOp_mono {γ : ℝ} (hγ₀ : 0 ≤ γ) (π : ∀ s : S, {a : A // a ∈ E s}) :
    Monotone (ndMinPolicyQBellmanOp E Δ hΔ r γ π) :=
  fun _ _ hqw sa ↦ ndMinActionVal_mono E Δ hΔ r hγ₀ (fun s' ↦ hqw ⟨s', π s'⟩) sa.1 sa.2

/-- Constant-shift equivariance for `ndMinPolicyQBellmanOp`. -/
theorem ndMinPolicyQBellmanOp_add_const (γ : ℝ) (π : ∀ s : S, {a : A // a ∈ E s})
    (q : (Σ s : S, {a : A // a ∈ E s}) → ℝ) (c : ℝ) :
    ndMinPolicyQBellmanOp E Δ hΔ r γ π (q + Function.const _ c) =
      ndMinPolicyQBellmanOp E Δ hΔ r γ π q + Function.const _ (γ * c) :=
  funext fun sa ↦ ndMinActionVal_add_const E Δ hΔ r γ (fun s' ↦ q ⟨s', π s'⟩) c sa.1 sa.2
end ActionAndPolicyBellmanDefs

/-! ### Supremum-Norm Contraction and Verification Principles -/

section MonotoneShiftHelpers
variable {ι : Type*} [Fintype ι]

private lemma norm_op_sub_le_of_mono_add_const {T : (ι → ℝ) → (ι → ℝ)} {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hmono : Monotone T)
    (hshift : ∀ (v : ι → ℝ) (c : ℝ), T (v + Function.const ι c) = T v + Function.const ι (γ * c))
    (v w : ι → ℝ) : ‖T v - T w‖ ≤ γ * ‖v - w‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hγ₀ (norm_nonneg (v - w)))).mpr fun i ↦ ?_
  have hvw : v ≤ w + Function.const ι ‖v - w‖ := fun i' ↦ by
    have hn : ‖(v - w) i'‖ ≤ ‖v - w‖ := norm_le_pi_norm (v - w) i'
    rw [Pi.sub_apply, Real.norm_eq_abs] at hn
    rw [Pi.add_apply, Function.const_apply]
    linarith [le_abs_self (v i' - w i')]
  have hwv : w ≤ v + Function.const ι ‖v - w‖ := fun i' ↦ by
    have hn : ‖(v - w) i'‖ ≤ ‖v - w‖ := norm_le_pi_norm (v - w) i'
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm] at hn
    rw [Pi.add_apply, Function.const_apply]
    linarith [le_abs_self (w i' - v i')]
  have hup := hmono hvw i
  have hlo := hmono hwv i
  rw [hshift, Pi.add_apply, Function.const_apply] at hup hlo
  rw [Pi.sub_apply, Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma contractingWith_of_norm_sub_le {T : (ι → ℝ) → (ι → ℝ)} {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hnorm : ∀ v w : ι → ℝ, ‖T v - T w‖ ≤ γ * ‖v - w‖) :
    ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) T := by
  refine ⟨Nonneg.mk_lt_mk.mpr hγ₁, LipschitzWith.of_dist_le_mul fun v w ↦ ?_⟩
  change dist (T v) (T w) ≤ γ * dist v w
  simpa only [dist_eq_norm] using hnorm v w

private lemma fixedPoint_le_of_op_le {T : (ι → ℝ) → (ι → ℝ)} {K : ℝ≥0}
    (hmono : Monotone T) (hf : ContractingWith K T) {v : ι → ℝ} (hv : T v ≤ v) :
    hf.fixedPoint T ≤ v := by
  have hiter : ∀ n : ℕ, T^[n] v ≤ v := fun n ↦ by
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact Function.iterate_succ_apply' T n v ▸ (hmono ih).trans hv
  exact fun i ↦ le_of_tendsto'
    ((continuous_apply i).tendsto _ |>.comp (hf.tendsto_iterate_fixedPoint v)) fun n ↦ hiter n i

private lemma le_fixedPoint_of_le_op {T : (ι → ℝ) → (ι → ℝ)} {K : ℝ≥0}
    (hmono : Monotone T) (hf : ContractingWith K T) {v : ι → ℝ} (hv : v ≤ T v) :
    v ≤ hf.fixedPoint T := by
  have hiter : ∀ n : ℕ, v ≤ T^[n] v := fun n ↦ by
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact Function.iterate_succ_apply' T n v ▸ hv.trans (hmono ih)
  exact fun i ↦ ge_of_tendsto'
    ((continuous_apply i).tendsto _ |>.comp (hf.tendsto_iterate_fixedPoint v)) fun n ↦ hiter n i
end MonotoneShiftHelpers

section PolicyBellmanContraction
variable {S A : Type*} [Fintype S] (E : S → Finset A) (Δ : S → A → Finset S)
  (hΔ : ∀ s, ∀ a ∈ E s, (Δ s a).Nonempty) (r : S → A → ℝ)

/-- Supremum-norm Lipschitz bound for `ndMaxPolicyBellmanOp`. -/
theorem norm_ndMaxPolicyBellmanOp_sub_le {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (π : ∀ s : S, {a : A // a ∈ E s}) (v w : S → ℝ) :
    ‖ndMaxPolicyBellmanOp E Δ hΔ r γ π v - ndMaxPolicyBellmanOp E Δ hΔ r γ π w‖ ≤
      γ * ‖v - w‖ :=
  norm_op_sub_le_of_mono_add_const hγ₀ (ndMaxPolicyBellmanOp_mono E Δ hΔ r hγ₀ π)
    (ndMaxPolicyBellmanOp_add_const E Δ hΔ r γ π) v w

/-- For $0 \le \gamma < 1$, `ndMaxPolicyBellmanOp` is a $\gamma$-contraction on
$S \to \mathbb{R}$. -/
theorem contractingWith_ndMaxPolicyBellmanOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ s : S, {a : A // a ∈ E s}) :
    ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) (ndMaxPolicyBellmanOp E Δ hΔ r γ π) :=
  contractingWith_of_norm_sub_le hγ₀ hγ₁ (norm_ndMaxPolicyBellmanOp_sub_le E Δ hΔ r hγ₀ π)

/-- Unique maximal policy value vector $\overline{v}^\pi \in \mathbb{R}^S$ for
$0 \le \gamma < 1$. -/
def ndMaxPolicyValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ s : S, {a : A // a ∈ E s}) : S → ℝ :=
  (contractingWith_ndMaxPolicyBellmanOp E Δ hΔ r hγ₀ hγ₁ π).fixedPoint
    (ndMaxPolicyBellmanOp E Δ hΔ r γ π)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.ndMaxPolicyValue`. -/
lemma ndMaxPolicyValue_def {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ s : S, {a : A // a ∈ E s}) :
    ndMaxPolicyValue E Δ hΔ r hγ₀ hγ₁ π =
      (contractingWith_ndMaxPolicyBellmanOp E Δ hΔ r hγ₀ hγ₁ π).fixedPoint
        (ndMaxPolicyBellmanOp E Δ hΔ r γ π) := (rfl)

/-- Fixed-point equation for `ndMaxPolicyValue`. -/
@[simp, grind =]
theorem ndMaxPolicyBellmanOp_ndMaxPolicyValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ s : S, {a : A // a ∈ E s}) :
    ndMaxPolicyBellmanOp E Δ hΔ r γ π (ndMaxPolicyValue E Δ hΔ r hγ₀ hγ₁ π) =
      ndMaxPolicyValue E Δ hΔ r hγ₀ hγ₁ π :=
  (contractingWith_ndMaxPolicyBellmanOp E Δ hΔ r hγ₀ hγ₁ π).fixedPoint_isFixedPt

/-- Fixed-point uniqueness for `ndMaxPolicyValue`. -/
theorem ndMaxPolicyValue_unique {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ s : S, {a : A // a ∈ E s}) {v : S → ℝ}
    (hv : ndMaxPolicyBellmanOp E Δ hΔ r γ π v = v) :
    v = ndMaxPolicyValue E Δ hΔ r hγ₀ hγ₁ π :=
  (contractingWith_ndMaxPolicyBellmanOp E Δ hΔ r hγ₀ hγ₁ π).fixedPoint_unique hv

/-- Superharmonic verification principle for `ndMaxPolicyValue`. -/
theorem ndMaxPolicyValue_le_of_ndMaxPolicyBellmanOp_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ s : S, {a : A // a ∈ E s}) {v : S → ℝ}
    (hv : ndMaxPolicyBellmanOp E Δ hΔ r γ π v ≤ v) :
    ndMaxPolicyValue E Δ hΔ r hγ₀ hγ₁ π ≤ v :=
  fixedPoint_le_of_op_le (ndMaxPolicyBellmanOp_mono E Δ hΔ r hγ₀ π)
    (contractingWith_ndMaxPolicyBellmanOp E Δ hΔ r hγ₀ hγ₁ π) hv

/-- Subharmonic verification principle for `ndMaxPolicyValue`. -/
theorem le_ndMaxPolicyValue_of_le_ndMaxPolicyBellmanOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ s : S, {a : A // a ∈ E s}) {v : S → ℝ}
    (hv : v ≤ ndMaxPolicyBellmanOp E Δ hΔ r γ π v) :
    v ≤ ndMaxPolicyValue E Δ hΔ r hγ₀ hγ₁ π :=
  le_fixedPoint_of_le_op (ndMaxPolicyBellmanOp_mono E Δ hΔ r hγ₀ π)
    (contractingWith_ndMaxPolicyBellmanOp E Δ hΔ r hγ₀ hγ₁ π) hv

/-- Supremum-norm Lipschitz bound for `ndMinPolicyBellmanOp`. -/
theorem norm_ndMinPolicyBellmanOp_sub_le {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (π : ∀ s : S, {a : A // a ∈ E s}) (v w : S → ℝ) :
    ‖ndMinPolicyBellmanOp E Δ hΔ r γ π v - ndMinPolicyBellmanOp E Δ hΔ r γ π w‖ ≤
      γ * ‖v - w‖ :=
  norm_op_sub_le_of_mono_add_const hγ₀ (ndMinPolicyBellmanOp_mono E Δ hΔ r hγ₀ π)
    (ndMinPolicyBellmanOp_add_const E Δ hΔ r γ π) v w

/-- For $0 \le \gamma < 1$, `ndMinPolicyBellmanOp` is a $\gamma$-contraction on
$S \to \mathbb{R}$. -/
theorem contractingWith_ndMinPolicyBellmanOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ s : S, {a : A // a ∈ E s}) :
    ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) (ndMinPolicyBellmanOp E Δ hΔ r γ π) :=
  contractingWith_of_norm_sub_le hγ₀ hγ₁ (norm_ndMinPolicyBellmanOp_sub_le E Δ hΔ r hγ₀ π)

/-- Unique minimal policy value vector $\underline{v}^\pi \in \mathbb{R}^S$ for
$0 \le \gamma < 1$. -/
def ndMinPolicyValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ s : S, {a : A // a ∈ E s}) : S → ℝ :=
  (contractingWith_ndMinPolicyBellmanOp E Δ hΔ r hγ₀ hγ₁ π).fixedPoint
    (ndMinPolicyBellmanOp E Δ hΔ r γ π)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.ndMinPolicyValue`. -/
lemma ndMinPolicyValue_def {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ s : S, {a : A // a ∈ E s}) :
    ndMinPolicyValue E Δ hΔ r hγ₀ hγ₁ π =
      (contractingWith_ndMinPolicyBellmanOp E Δ hΔ r hγ₀ hγ₁ π).fixedPoint
        (ndMinPolicyBellmanOp E Δ hΔ r γ π) := (rfl)

/-- Fixed-point equation for `ndMinPolicyValue`. -/
@[simp, grind =]
theorem ndMinPolicyBellmanOp_ndMinPolicyValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ s : S, {a : A // a ∈ E s}) :
    ndMinPolicyBellmanOp E Δ hΔ r γ π (ndMinPolicyValue E Δ hΔ r hγ₀ hγ₁ π) =
      ndMinPolicyValue E Δ hΔ r hγ₀ hγ₁ π :=
  (contractingWith_ndMinPolicyBellmanOp E Δ hΔ r hγ₀ hγ₁ π).fixedPoint_isFixedPt

/-- Fixed-point uniqueness for `ndMinPolicyValue`. -/
theorem ndMinPolicyValue_unique {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ s : S, {a : A // a ∈ E s}) {v : S → ℝ}
    (hv : ndMinPolicyBellmanOp E Δ hΔ r γ π v = v) :
    v = ndMinPolicyValue E Δ hΔ r hγ₀ hγ₁ π :=
  (contractingWith_ndMinPolicyBellmanOp E Δ hΔ r hγ₀ hγ₁ π).fixedPoint_unique hv

/-- Superharmonic verification principle for `ndMinPolicyValue`. -/
theorem ndMinPolicyValue_le_of_ndMinPolicyBellmanOp_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ s : S, {a : A // a ∈ E s}) {v : S → ℝ}
    (hv : ndMinPolicyBellmanOp E Δ hΔ r γ π v ≤ v) :
    ndMinPolicyValue E Δ hΔ r hγ₀ hγ₁ π ≤ v :=
  fixedPoint_le_of_op_le (ndMinPolicyBellmanOp_mono E Δ hΔ r hγ₀ π)
    (contractingWith_ndMinPolicyBellmanOp E Δ hΔ r hγ₀ hγ₁ π) hv

/-- Subharmonic verification principle for `ndMinPolicyValue`. -/
theorem le_ndMinPolicyValue_of_le_ndMinPolicyBellmanOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ s : S, {a : A // a ∈ E s}) {v : S → ℝ}
    (hv : v ≤ ndMinPolicyBellmanOp E Δ hΔ r γ π v) :
    v ≤ ndMinPolicyValue E Δ hΔ r hγ₀ hγ₁ π :=
  le_fixedPoint_of_le_op (ndMinPolicyBellmanOp_mono E Δ hΔ r hγ₀ π)
    (contractingWith_ndMinPolicyBellmanOp E Δ hΔ r hγ₀ hγ₁ π) hv
end PolicyBellmanContraction

section PolicyQBellmanContraction
variable {S A : Type*} [Fintype S] (E : S → Finset A) (Δ : S → A → Finset S)
  (hΔ : ∀ s, ∀ a ∈ E s, (Δ s a).Nonempty) (r : S → A → ℝ)

/-- Supremum-norm Lipschitz bound for `ndMaxPolicyQBellmanOp`. -/
theorem norm_ndMaxPolicyQBellmanOp_sub_le {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (π : ∀ s : S, {a : A // a ∈ E s}) (q₁ q₂ : (Σ s : S, {a : A // a ∈ E s}) → ℝ) :
    ‖ndMaxPolicyQBellmanOp E Δ hΔ r γ π q₁ - ndMaxPolicyQBellmanOp E Δ hΔ r γ π q₂‖ ≤
      γ * ‖q₁ - q₂‖ :=
  norm_op_sub_le_of_mono_add_const hγ₀ (ndMaxPolicyQBellmanOp_mono E Δ hΔ r hγ₀ π)
    (ndMaxPolicyQBellmanOp_add_const E Δ hΔ r γ π) q₁ q₂

/-- For $0 \le \gamma < 1$, `ndMaxPolicyQBellmanOp` is a $\gamma$-contraction. -/
theorem contractingWith_ndMaxPolicyQBellmanOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ s : S, {a : A // a ∈ E s}) :
    ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) (ndMaxPolicyQBellmanOp E Δ hΔ r γ π) :=
  contractingWith_of_norm_sub_le hγ₀ hγ₁ (norm_ndMaxPolicyQBellmanOp_sub_le E Δ hΔ r hγ₀ π)

/-- Unique maximal policy $Q$-value function $\overline{q}^\pi$ for $0 \le \gamma < 1$. -/
def ndMaxPolicyQValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ s : S, {a : A // a ∈ E s}) : (Σ s : S, {a : A // a ∈ E s}) → ℝ :=
  (contractingWith_ndMaxPolicyQBellmanOp E Δ hΔ r hγ₀ hγ₁ π).fixedPoint
    (ndMaxPolicyQBellmanOp E Δ hΔ r γ π)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.ndMaxPolicyQValue`. -/
lemma ndMaxPolicyQValue_def {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ s : S, {a : A // a ∈ E s}) :
    ndMaxPolicyQValue E Δ hΔ r hγ₀ hγ₁ π =
      (contractingWith_ndMaxPolicyQBellmanOp E Δ hΔ r hγ₀ hγ₁ π).fixedPoint
        (ndMaxPolicyQBellmanOp E Δ hΔ r γ π) := (rfl)

/-- Fixed-point equation for `ndMaxPolicyQValue`. -/
@[simp, grind =]
theorem ndMaxPolicyQBellmanOp_ndMaxPolicyQValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ s : S, {a : A // a ∈ E s}) :
    ndMaxPolicyQBellmanOp E Δ hΔ r γ π (ndMaxPolicyQValue E Δ hΔ r hγ₀ hγ₁ π) =
      ndMaxPolicyQValue E Δ hΔ r hγ₀ hγ₁ π :=
  (contractingWith_ndMaxPolicyQBellmanOp E Δ hΔ r hγ₀ hγ₁ π).fixedPoint_isFixedPt

/-- Fixed-point uniqueness for `ndMaxPolicyQValue`. -/
theorem ndMaxPolicyQValue_unique {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ s : S, {a : A // a ∈ E s}) {q : (Σ s : S, {a : A // a ∈ E s}) → ℝ}
    (hq : ndMaxPolicyQBellmanOp E Δ hΔ r γ π q = q) :
    q = ndMaxPolicyQValue E Δ hΔ r hγ₀ hγ₁ π :=
  (contractingWith_ndMaxPolicyQBellmanOp E Δ hΔ r hγ₀ hγ₁ π).fixedPoint_unique hq

/-- Superharmonic verification principle for `ndMaxPolicyQValue`. -/
theorem ndMaxPolicyQValue_le_of_ndMaxPolicyQBellmanOp_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ s : S, {a : A // a ∈ E s}) {q : (Σ s : S, {a : A // a ∈ E s}) → ℝ}
    (hq : ndMaxPolicyQBellmanOp E Δ hΔ r γ π q ≤ q) :
    ndMaxPolicyQValue E Δ hΔ r hγ₀ hγ₁ π ≤ q :=
  fixedPoint_le_of_op_le (ndMaxPolicyQBellmanOp_mono E Δ hΔ r hγ₀ π)
    (contractingWith_ndMaxPolicyQBellmanOp E Δ hΔ r hγ₀ hγ₁ π) hq

/-- Subharmonic verification principle for `ndMaxPolicyQValue`. -/
theorem le_ndMaxPolicyQValue_of_le_ndMaxPolicyQBellmanOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ s : S, {a : A // a ∈ E s}) {q : (Σ s : S, {a : A // a ∈ E s}) → ℝ}
    (hq : q ≤ ndMaxPolicyQBellmanOp E Δ hΔ r γ π q) :
    q ≤ ndMaxPolicyQValue E Δ hΔ r hγ₀ hγ₁ π :=
  le_fixedPoint_of_le_op (ndMaxPolicyQBellmanOp_mono E Δ hΔ r hγ₀ π)
    (contractingWith_ndMaxPolicyQBellmanOp E Δ hΔ r hγ₀ hγ₁ π) hq

/-- Supremum-norm Lipschitz bound for `ndMinPolicyQBellmanOp`. -/
theorem norm_ndMinPolicyQBellmanOp_sub_le {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (π : ∀ s : S, {a : A // a ∈ E s}) (q₁ q₂ : (Σ s : S, {a : A // a ∈ E s}) → ℝ) :
    ‖ndMinPolicyQBellmanOp E Δ hΔ r γ π q₁ - ndMinPolicyQBellmanOp E Δ hΔ r γ π q₂‖ ≤
      γ * ‖q₁ - q₂‖ :=
  norm_op_sub_le_of_mono_add_const hγ₀ (ndMinPolicyQBellmanOp_mono E Δ hΔ r hγ₀ π)
    (ndMinPolicyQBellmanOp_add_const E Δ hΔ r γ π) q₁ q₂

/-- For $0 \le \gamma < 1$, `ndMinPolicyQBellmanOp` is a $\gamma$-contraction. -/
theorem contractingWith_ndMinPolicyQBellmanOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ s : S, {a : A // a ∈ E s}) :
    ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) (ndMinPolicyQBellmanOp E Δ hΔ r γ π) :=
  contractingWith_of_norm_sub_le hγ₀ hγ₁ (norm_ndMinPolicyQBellmanOp_sub_le E Δ hΔ r hγ₀ π)

/-- Unique minimal policy $Q$-value function $\underline{q}^\pi$ for $0 \le \gamma < 1$. -/
def ndMinPolicyQValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ s : S, {a : A // a ∈ E s}) : (Σ s : S, {a : A // a ∈ E s}) → ℝ :=
  (contractingWith_ndMinPolicyQBellmanOp E Δ hΔ r hγ₀ hγ₁ π).fixedPoint
    (ndMinPolicyQBellmanOp E Δ hΔ r γ π)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.ndMinPolicyQValue`. -/
lemma ndMinPolicyQValue_def {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ s : S, {a : A // a ∈ E s}) :
    ndMinPolicyQValue E Δ hΔ r hγ₀ hγ₁ π =
      (contractingWith_ndMinPolicyQBellmanOp E Δ hΔ r hγ₀ hγ₁ π).fixedPoint
        (ndMinPolicyQBellmanOp E Δ hΔ r γ π) := (rfl)

/-- Fixed-point equation for `ndMinPolicyQValue`. -/
@[simp, grind =]
theorem ndMinPolicyQBellmanOp_ndMinPolicyQValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ s : S, {a : A // a ∈ E s}) :
    ndMinPolicyQBellmanOp E Δ hΔ r γ π (ndMinPolicyQValue E Δ hΔ r hγ₀ hγ₁ π) =
      ndMinPolicyQValue E Δ hΔ r hγ₀ hγ₁ π :=
  (contractingWith_ndMinPolicyQBellmanOp E Δ hΔ r hγ₀ hγ₁ π).fixedPoint_isFixedPt

/-- Fixed-point uniqueness for `ndMinPolicyQValue`. -/
theorem ndMinPolicyQValue_unique {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ s : S, {a : A // a ∈ E s}) {q : (Σ s : S, {a : A // a ∈ E s}) → ℝ}
    (hq : ndMinPolicyQBellmanOp E Δ hΔ r γ π q = q) :
    q = ndMinPolicyQValue E Δ hΔ r hγ₀ hγ₁ π :=
  (contractingWith_ndMinPolicyQBellmanOp E Δ hΔ r hγ₀ hγ₁ π).fixedPoint_unique hq

/-- Superharmonic verification principle for `ndMinPolicyQValue`. -/
theorem ndMinPolicyQValue_le_of_ndMinPolicyQBellmanOp_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ s : S, {a : A // a ∈ E s}) {q : (Σ s : S, {a : A // a ∈ E s}) → ℝ}
    (hq : ndMinPolicyQBellmanOp E Δ hΔ r γ π q ≤ q) :
    ndMinPolicyQValue E Δ hΔ r hγ₀ hγ₁ π ≤ q :=
  fixedPoint_le_of_op_le (ndMinPolicyQBellmanOp_mono E Δ hΔ r hγ₀ π)
    (contractingWith_ndMinPolicyQBellmanOp E Δ hΔ r hγ₀ hγ₁ π) hq

/-- Subharmonic verification principle for `ndMinPolicyQValue`. -/
theorem le_ndMinPolicyQValue_of_le_ndMinPolicyQBellmanOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ s : S, {a : A // a ∈ E s}) {q : (Σ s : S, {a : A // a ∈ E s}) → ℝ}
    (hq : q ≤ ndMinPolicyQBellmanOp E Δ hΔ r γ π q) :
    q ≤ ndMinPolicyQValue E Δ hΔ r hγ₀ hγ₁ π :=
  le_fixedPoint_of_le_op (ndMinPolicyQBellmanOp_mono E Δ hΔ r hγ₀ π)
    (contractingWith_ndMinPolicyQBellmanOp E Δ hΔ r hγ₀ hγ₁ π) hq
end PolicyQBellmanContraction

/-! ### State–Action Consistency Relations and Order Preservation -/

section ConsistencyAndOrder
variable {S A : Type*} [Fintype S] (E : S → Finset A) (Δ : S → A → Finset S)
  (hΔ : ∀ s, ∀ a ∈ E s, (Δ s a).Nonempty)

/-- State-to-$Q$ consistency for maximal policy values:
$\overline{v}^\pi(s) = \overline{q}^\pi(s, \pi(s))$. -/
theorem ndMaxPolicyValue_eq_ndMaxPolicyQValue (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ s : S, {a : A // a ∈ E s}) (s : S) :
    ndMaxPolicyValue E Δ hΔ r hγ₀ hγ₁ π s =
      ndMaxPolicyQValue E Δ hΔ r hγ₀ hγ₁ π ⟨s, π s⟩ := by
  let q := ndMaxPolicyQValue E Δ hΔ r hγ₀ hγ₁ π
  have hfp : ndMaxPolicyBellmanOp E Δ hΔ r γ π (fun u ↦ q ⟨u, π u⟩) = fun u ↦ q ⟨u, π u⟩ := by
    ext u
    simpa only [ndMaxPolicyBellmanOp_apply, ndMaxPolicyQBellmanOp_apply] using
      congr_fun (ndMaxPolicyQBellmanOp_ndMaxPolicyQValue E Δ hΔ r hγ₀ hγ₁ π) ⟨u, π u⟩
  exact (congr_fun (ndMaxPolicyValue_unique E Δ hΔ r hγ₀ hγ₁ π hfp) s).symm

/-- $Q$-to-state consistency for maximal policy $Q$-values in `ndMaxActionVal` form. -/
theorem ndMaxPolicyQValue_eq_ndMaxActionVal (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ s : S, {a : A // a ∈ E s}) (sa : Σ s : S, {a : A // a ∈ E s}) :
    ndMaxPolicyQValue E Δ hΔ r hγ₀ hγ₁ π sa =
      ndMaxActionVal E Δ hΔ r γ (ndMaxPolicyValue E Δ hΔ r hγ₀ hγ₁ π) sa.1 sa.2 := by
  rw [← congr_fun (ndMaxPolicyQBellmanOp_ndMaxPolicyQValue E Δ hΔ r hγ₀ hγ₁ π) sa,
    ndMaxPolicyQBellmanOp_apply, ndMaxActionVal_def]
  congr 2
  exact Finset.sup'_congr (hΔ sa.1 sa.2.val sa.2.property) rfl fun s' _ ↦
    (ndMaxPolicyValue_eq_ndMaxPolicyQValue E Δ hΔ r hγ₀ hγ₁ π s').symm

/-- $Q$-to-state consistency for maximal policy $Q$-values:
$\overline{q}^\pi(s, a) = r(s, a) + \gamma \max_{s' \in \Delta(s, a)} \overline{v}^\pi(s')$. -/
theorem ndMaxPolicyQValue_apply_eq (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ s : S, {a : A // a ∈ E s}) (s : S) (a : {a : A // a ∈ E s}) :
    ndMaxPolicyQValue E Δ hΔ r hγ₀ hγ₁ π ⟨s, a⟩ =
      r s a.val + γ * (Δ s a.val).sup' (hΔ s a.val a.property) (ndMaxPolicyValue E Δ hΔ r hγ₀ hγ₁ π)
        :=
  ndMaxPolicyQValue_eq_ndMaxActionVal E Δ hΔ r hγ₀ hγ₁ π ⟨s, a⟩

/-- State-to-$Q$ consistency for minimal policy values:
$\underline{v}^\pi(s) = \underline{q}^\pi(s, \pi(s))$. -/
theorem ndMinPolicyValue_eq_ndMinPolicyQValue (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ s : S, {a : A // a ∈ E s}) (s : S) :
    ndMinPolicyValue E Δ hΔ r hγ₀ hγ₁ π s =
      ndMinPolicyQValue E Δ hΔ r hγ₀ hγ₁ π ⟨s, π s⟩ := by
  let q := ndMinPolicyQValue E Δ hΔ r hγ₀ hγ₁ π
  have hfp : ndMinPolicyBellmanOp E Δ hΔ r γ π (fun u ↦ q ⟨u, π u⟩) = fun u ↦ q ⟨u, π u⟩ := by
    ext u
    simpa only [ndMinPolicyBellmanOp_apply, ndMinPolicyQBellmanOp_apply] using
      congr_fun (ndMinPolicyQBellmanOp_ndMinPolicyQValue E Δ hΔ r hγ₀ hγ₁ π) ⟨u, π u⟩
  exact (congr_fun (ndMinPolicyValue_unique E Δ hΔ r hγ₀ hγ₁ π hfp) s).symm

/-- $Q$-to-state consistency for minimal policy $Q$-values in `ndMinActionVal` form. -/
theorem ndMinPolicyQValue_eq_ndMinActionVal (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ s : S, {a : A // a ∈ E s}) (sa : Σ s : S, {a : A // a ∈ E s}) :
    ndMinPolicyQValue E Δ hΔ r hγ₀ hγ₁ π sa =
      ndMinActionVal E Δ hΔ r γ (ndMinPolicyValue E Δ hΔ r hγ₀ hγ₁ π) sa.1 sa.2 := by
  rw [← congr_fun (ndMinPolicyQBellmanOp_ndMinPolicyQValue E Δ hΔ r hγ₀ hγ₁ π) sa,
    ndMinPolicyQBellmanOp_apply, ndMinActionVal_def]
  congr 2
  exact Finset.inf'_congr (hΔ sa.1 sa.2.val sa.2.property) rfl fun s' _ ↦
    (ndMinPolicyValue_eq_ndMinPolicyQValue E Δ hΔ r hγ₀ hγ₁ π s').symm

/-- $Q$-to-state consistency for minimal policy $Q$-values:
$\underline{q}^\pi(s, a) = r(s, a) + \gamma \min_{s' \in \Delta(s, a)} \underline{v}^\pi(s')$. -/
theorem ndMinPolicyQValue_apply_eq (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ s : S, {a : A // a ∈ E s}) (s : S) (a : {a : A // a ∈ E s}) :
    ndMinPolicyQValue E Δ hΔ r hγ₀ hγ₁ π ⟨s, a⟩ =
      r s a.val + γ * (Δ s a.val).inf' (hΔ s a.val a.property) (ndMinPolicyValue E Δ hΔ r hγ₀ hγ₁ π)
        :=
  ndMinPolicyQValue_eq_ndMinActionVal E Δ hΔ r hγ₀ hγ₁ π ⟨s, a⟩

/-- Order preservation between minimal and maximal policy state values: if $r_{\min} \le r_{\max}$,
then $\underline{v}^\pi \le \overline{v}^\pi$. -/
theorem ndMinPolicyValue_le_ndMaxPolicyValue {rMin rMax : S → A → ℝ} (hr : rMin ≤ rMax)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : ∀ s : S, {a : A // a ∈ E s}) :
    ndMinPolicyValue E Δ hΔ rMin hγ₀ hγ₁ π ≤ ndMaxPolicyValue E Δ hΔ rMax hγ₀ hγ₁ π := by
  refine ndMinPolicyValue_le_of_ndMinPolicyBellmanOp_le E Δ hΔ rMin hγ₀ hγ₁ π fun s ↦ ?_
  calc
    ndMinPolicyBellmanOp E Δ hΔ rMin γ π (ndMaxPolicyValue E Δ hΔ rMax hγ₀ hγ₁ π) s
      = ndMinActionVal E Δ hΔ rMin γ (ndMaxPolicyValue E Δ hΔ rMax hγ₀ hγ₁ π) s (π s) := rfl
    _ ≤ ndMaxActionVal E Δ hΔ rMax γ (ndMaxPolicyValue E Δ hΔ rMax hγ₀ hγ₁ π) s (π s) :=
      ndMinActionVal_le_ndMaxActionVal E Δ hΔ hr hγ₀ _ s (π s)
    _ = ndMaxPolicyValue E Δ hΔ rMax hγ₀ hγ₁ π s :=
      congr_fun (ndMaxPolicyBellmanOp_ndMaxPolicyValue E Δ hΔ rMax hγ₀ hγ₁ π) s

/-- Order preservation between minimal and maximal policy $Q$-values: if $r_{\min} \le r_{\max}$,
then $\underline{q}^\pi \le \overline{q}^\pi$. -/
theorem ndMinPolicyQValue_le_ndMaxPolicyQValue {rMin rMax : S → A → ℝ} (hr : rMin ≤ rMax)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : ∀ s : S, {a : A // a ∈ E s}) :
    ndMinPolicyQValue E Δ hΔ rMin hγ₀ hγ₁ π ≤ ndMaxPolicyQValue E Δ hΔ rMax hγ₀ hγ₁ π := by
  refine ndMinPolicyQValue_le_of_ndMinPolicyQBellmanOp_le E Δ hΔ rMin hγ₀ hγ₁ π fun sa ↦ ?_
  calc
    ndMinPolicyQBellmanOp E Δ hΔ rMin γ π (ndMaxPolicyQValue E Δ hΔ rMax hγ₀ hγ₁ π) sa
      ≤ ndMaxPolicyQBellmanOp E Δ hΔ rMax γ π (ndMaxPolicyQValue E Δ hΔ rMax hγ₀ hγ₁ π) sa :=
        ndMinActionVal_le_ndMaxActionVal E Δ hΔ hr hγ₀ _ sa.1 sa.2
    _ = ndMaxPolicyQValue E Δ hΔ rMax hγ₀ hγ₁ π sa :=
      congr_fun (ndMaxPolicyQBellmanOp_ndMaxPolicyQValue E Δ hΔ rMax hγ₀ hγ₁ π) sa

/-- Monotonicity of `ndMaxPolicyValue` in the reward function $r$. -/
theorem ndMaxPolicyValue_mono_reward {r₁ r₂ : S → A → ℝ} (hr : r₁ ≤ r₂)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : ∀ s : S, {a : A // a ∈ E s}) :
    ndMaxPolicyValue E Δ hΔ r₁ hγ₀ hγ₁ π ≤ ndMaxPolicyValue E Δ hΔ r₂ hγ₀ hγ₁ π := by
  refine ndMaxPolicyValue_le_of_ndMaxPolicyBellmanOp_le E Δ hΔ r₁ hγ₀ hγ₁ π fun s ↦ ?_
  calc
    ndMaxPolicyBellmanOp E Δ hΔ r₁ γ π (ndMaxPolicyValue E Δ hΔ r₂ hγ₀ hγ₁ π) s
      ≤ ndMaxPolicyBellmanOp E Δ hΔ r₂ γ π (ndMaxPolicyValue E Δ hΔ r₂ hγ₀ hγ₁ π) s :=
        ndMaxActionVal_mono_reward E Δ hΔ hr γ _ s (π s)
    _ = ndMaxPolicyValue E Δ hΔ r₂ hγ₀ hγ₁ π s :=
      congr_fun (ndMaxPolicyBellmanOp_ndMaxPolicyValue E Δ hΔ r₂ hγ₀ hγ₁ π) s

/-- Monotonicity of `ndMinPolicyValue` in the reward function $r$. -/
theorem ndMinPolicyValue_mono_reward {r₁ r₂ : S → A → ℝ} (hr : r₁ ≤ r₂)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : ∀ s : S, {a : A // a ∈ E s}) :
    ndMinPolicyValue E Δ hΔ r₁ hγ₀ hγ₁ π ≤ ndMinPolicyValue E Δ hΔ r₂ hγ₀ hγ₁ π := by
  refine ndMinPolicyValue_le_of_ndMinPolicyBellmanOp_le E Δ hΔ r₁ hγ₀ hγ₁ π fun s ↦ ?_
  calc
    ndMinPolicyBellmanOp E Δ hΔ r₁ γ π (ndMinPolicyValue E Δ hΔ r₂ hγ₀ hγ₁ π) s
      ≤ ndMinPolicyBellmanOp E Δ hΔ r₂ γ π (ndMinPolicyValue E Δ hΔ r₂ hγ₀ hγ₁ π) s :=
        ndMinActionVal_mono_reward E Δ hΔ hr γ _ s (π s)
    _ = ndMinPolicyValue E Δ hΔ r₂ hγ₀ hγ₁ π s :=
      congr_fun (ndMinPolicyBellmanOp_ndMinPolicyValue E Δ hΔ r₂ hγ₀ hγ₁ π) s
end ConsistencyAndOrder

/-! ### Pathwise Discounted Return Bounds and Attainment of Extremal Runs -/

section PolicyReturnSummability
variable {S A : Type*} [Finite S] (E : S → Finset A)

/-- Absolute summability of discounted returns along any trajectory driven by policy $\pi$ on a
finite state space for $|\gamma| < 1$. -/
theorem summable_ndReturn_policy (r : S → A → ℝ) {γ : ℝ} (hγ : |γ| < 1)
    (π : ∀ s : S, {a : A // a ∈ E s}) (s : ℕ → S) (k : ℕ) :
    Summable (fun i : ℕ ↦ γ ^ i * r (s (k + i)) (π (s (k + i))).val) := by
  let : Fintype S := Fintype.ofFinite S
  let : Nonempty S := ⟨s 0⟩
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun u : S ↦ |r u (π u).val|)
  have hr : ∀ u : S, |r u (π u).val| ≤ M := fun u ↦
    Finset.le_sup' (fun x : S ↦ |r x (π x).val|) (Finset.mem_univ u)
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (abs_nonneg γ) hγ).mul_right M) fun i ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_left (hr _) (pow_nonneg (abs_nonneg γ) i)
end PolicyReturnSummability

section TrajectoryBoundsAndAttainment
variable {S A : Type*} [Fintype S] (E : S → Finset A) (Δ : S → A → Finset S)
  (hΔ : ∀ s, ∀ a ∈ E s, (Δ s a).Nonempty)

omit [Fintype S] in
private lemma tendsto_sub_pow_mul {γ M : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (v : S → ℝ) (hv : ∀ u, |v u| ≤ M) (s : ℕ → S) (k : ℕ) :
    Filter.Tendsto (fun N : ℕ ↦ v (s k) - γ ^ N * v (s (k + N)))
      Filter.atTop (𝓝 (v (s k))) := by
  have hrem0 : Filter.Tendsto (fun N : ℕ ↦ γ ^ N * v (s (k + N))) Filter.atTop (𝓝 0) := by
    have hpow : Filter.Tendsto (fun N : ℕ ↦ γ ^ N * M) Filter.atTop (𝓝 0) := by
      simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ₀ hγ₁).mul_const M
    refine squeeze_zero_norm (fun N ↦ ?_) hpow
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ N)]
    exact mul_le_mul_of_nonneg_left (hv (s (k + N))) (pow_nonneg hγ₀ N)
  simpa only [sub_zero] using tendsto_const_nhds.sub hrem0

omit [Fintype S] in
private lemma tendsto_sum_policy_return [Finite S] (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (π : ∀ s : S, {a : A // a ∈ E s}) (s : ℕ → S) (k : ℕ) :
    Filter.Tendsto
      (fun N : ℕ ↦ ∑ i ∈ Finset.range N, γ ^ i * r (s (k + i)) (π (s (k + i))).val)
      Filter.atTop (𝓝 (ndReturn r γ s (fun t ↦ (π (s t)).val) k)) :=
  (summable_ndReturn_policy E r (abs_lt.mpr ⟨by linarith, hγ₁⟩) π s k).hasSum.tendsto_sum_nat

/-- Pathwise upper bound: for any trajectory compatible with $(\Delta, \pi)$, the discounted
return from step $k$ is bounded above by $\overline{v}^\pi(s_k)$. -/
theorem ndReturn_le_ndMaxPolicyValue (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ s : S, {a : A // a ∈ E s}) {s : ℕ → S}
    (hs : ∀ t : ℕ, s (t + 1) ∈ Δ (s t) (π (s t)).val) (k : ℕ) :
    ndReturn r γ s (fun t ↦ (π (s t)).val) k ≤ ndMaxPolicyValue E Δ hΔ r hγ₀ hγ₁ π (s k) := by
  let v := ndMaxPolicyValue E Δ hΔ r hγ₀ hγ₁ π
  have hstep : ∀ i : ℕ, r (s (k + i)) (π (s (k + i))).val ≤
      v (s (k + i)) - γ * v (s (k + i + 1)) := fun i ↦ by
    have hfp := congr_fun (ndMaxPolicyBellmanOp_ndMaxPolicyValue E Δ hΔ r hγ₀ hγ₁ π) (s (k + i))
    rw [ndMaxPolicyBellmanOp_apply] at hfp
    have hsup : v (s (k + i + 1)) ≤
        (Δ (s (k + i)) (π (s (k + i))).val).sup'
          (hΔ (s (k + i)) (π (s (k + i))).val (π (s (k + i))).property) v :=
      Finset.le_sup' v (hs (k + i))
    have hmul : γ * v (s (k + i + 1)) ≤
        γ * (Δ (s (k + i)) (π (s (k + i))).val).sup'
          (hΔ (s (k + i)) (π (s (k + i))).val (π (s (k + i))).property) v :=
      mul_le_mul_of_nonneg_left hsup hγ₀
    linarith
  have hfin : ∀ N : ℕ,
      ∑ i ∈ Finset.range N, γ ^ i * r (s (k + i)) (π (s (k + i))).val ≤
        v (s k) - γ ^ N * v (s (k + N)) := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ← Nat.add_assoc k N 1]
      have h1 : γ ^ N * r (s (k + N)) (π (s (k + N))).val ≤
          γ ^ N * v (s (k + N)) - γ ^ (N + 1) * v (s (k + N + 1)) := by
        calc
          γ ^ N * r (s (k + N)) (π (s (k + N))).val
            ≤ γ ^ N * (v (s (k + N)) - γ * v (s (k + N + 1))) :=
              mul_le_mul_of_nonneg_left (hstep N) (pow_nonneg hγ₀ N)
          _ = γ ^ N * v (s (k + N)) - γ ^ (N + 1) * v (s (k + N + 1)) := by
              rw [pow_succ']; ring
      linarith
  have hv : ∀ u, |v u| ≤ ‖v‖ := fun u ↦ Real.norm_eq_abs (v u) ▸ norm_le_pi_norm v u
  exact le_of_tendsto_of_tendsto'
    (tendsto_sum_policy_return E r hγ₀ hγ₁ π s k) (tendsto_sub_pow_mul hγ₀ hγ₁ v hv s k) hfin

/-- Pathwise lower bound: for any trajectory compatible with $(\Delta, \pi)$, the discounted
return from step $k$ is bounded below by $\underline{v}^\pi(s_k)$. -/
theorem ndMinPolicyValue_le_ndReturn (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ s : S, {a : A // a ∈ E s}) {s : ℕ → S}
    (hs : ∀ t : ℕ, s (t + 1) ∈ Δ (s t) (π (s t)).val) (k : ℕ) :
    ndMinPolicyValue E Δ hΔ r hγ₀ hγ₁ π (s k) ≤ ndReturn r γ s (fun t ↦ (π (s t)).val) k := by
  let v := ndMinPolicyValue E Δ hΔ r hγ₀ hγ₁ π
  have hstep : ∀ i : ℕ, v (s (k + i)) - γ * v (s (k + i + 1)) ≤
      r (s (k + i)) (π (s (k + i))).val := fun i ↦ by
    have hfp := congr_fun (ndMinPolicyBellmanOp_ndMinPolicyValue E Δ hΔ r hγ₀ hγ₁ π) (s (k + i))
    rw [ndMinPolicyBellmanOp_apply] at hfp
    have hinf : (Δ (s (k + i)) (π (s (k + i))).val).inf'
        (hΔ (s (k + i)) (π (s (k + i))).val (π (s (k + i))).property) v ≤ v (s (k + i + 1)) :=
      Finset.inf'_le v (hs (k + i))
    have hmul : γ * (Δ (s (k + i)) (π (s (k + i))).val).inf'
        (hΔ (s (k + i)) (π (s (k + i))).val (π (s (k + i))).property) v ≤ γ * v (s (k + i + 1)) :=
      mul_le_mul_of_nonneg_left hinf hγ₀
    linarith
  have hfin : ∀ N : ℕ,
      v (s k) - γ ^ N * v (s (k + N)) ≤
        ∑ i ∈ Finset.range N, γ ^ i * r (s (k + i)) (π (s (k + i))).val := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ← Nat.add_assoc k N 1]
      have h1 : γ ^ N * v (s (k + N)) - γ ^ (N + 1) * v (s (k + N + 1)) ≤
          γ ^ N * r (s (k + N)) (π (s (k + N))).val := by
        calc
          γ ^ N * v (s (k + N)) - γ ^ (N + 1) * v (s (k + N + 1))
            = γ ^ N * (v (s (k + N)) - γ * v (s (k + N + 1))) := by
              rw [pow_succ']; ring
          _ ≤ γ ^ N * r (s (k + N)) (π (s (k + N))).val :=
              mul_le_mul_of_nonneg_left (hstep N) (pow_nonneg hγ₀ N)
      linarith
  have hv : ∀ u, |v u| ≤ ‖v‖ := fun u ↦ Real.norm_eq_abs (v u) ▸ norm_le_pi_norm v u
  exact le_of_tendsto_of_tendsto'
    (tendsto_sub_pow_mul hγ₀ hγ₁ v hv s k) (tendsto_sum_policy_return E r hγ₀ hγ₁ π s k) hfin

/-- Attainment of the maximal policy value: starting from any $s_0 \in S$, there exists an
admissible trajectory under $\pi$ whose discounted return from every step $k$ equals
$\overline{v}^\pi(s_k)$. -/
theorem exists_ndReturn_eq_ndMaxPolicyValue (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ s : S, {a : A // a ∈ E s}) (s₀ : S) :
    ∃ s : ℕ → S, s 0 = s₀ ∧ (∀ t : ℕ, s (t + 1) ∈ Δ (s t) (π (s t)).val) ∧
      ∀ k : ℕ, ndReturn r γ s (fun t ↦ (π (s t)).val) k =
        ndMaxPolicyValue E Δ hΔ r hγ₀ hγ₁ π (s k) := by
  let v := ndMaxPolicyValue E Δ hΔ r hγ₀ hγ₁ π
  have hchoice : ∀ u : S, ∃ u' ∈ Δ u (π u).val,
      (Δ u (π u).val).sup' (hΔ u (π u).val (π u).property) v = v u' := fun u ↦
    Finset.exists_mem_eq_sup' (hΔ u (π u).val (π u).property) v
  let succMax : S → S := fun u ↦ (hchoice u).choose
  have hsucc_mem : ∀ u : S, succMax u ∈ Δ u (π u).val := fun u ↦ (hchoice u).choose_spec.1
  have hsucc_eq : ∀ u : S,
      (Δ u (π u).val).sup' (hΔ u (π u).val (π u).property) v = v (succMax u) :=
    fun u ↦ (hchoice u).choose_spec.2
  let s : ℕ → S := Nat.rec s₀ (fun _ prev ↦ succMax prev)
  have hs_step : ∀ t : ℕ, s (t + 1) ∈ Δ (s t) (π (s t)).val := fun t ↦ hsucc_mem (s t)
  refine ⟨s, rfl, hs_step, fun k ↦ ?_⟩
  have hstep : ∀ i : ℕ, r (s (k + i)) (π (s (k + i))).val =
      v (s (k + i)) - γ * v (s (k + i + 1)) := fun i ↦ by
    have hfp : v (s (k + i)) =
        r (s (k + i)) (π (s (k + i))).val +
          γ * (Δ (s (k + i)) (π (s (k + i))).val).sup'
            (hΔ (s (k + i)) (π (s (k + i))).val (π (s (k + i))).property) v :=
      (congr_fun (ndMaxPolicyBellmanOp_ndMaxPolicyValue E Δ hΔ r hγ₀ hγ₁ π) (s (k + i))).symm
    rw [hsucc_eq (s (k + i))] at hfp
    linarith
  have hfin : ∀ N : ℕ,
      ∑ i ∈ Finset.range N, γ ^ i * r (s (k + i)) (π (s (k + i))).val =
        v (s k) - γ ^ N * v (s (k + N)) := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, hstep N, pow_succ', Nat.add_assoc k N 1]
      ring
  have hv : ∀ u, |v u| ≤ ‖v‖ := fun u ↦ Real.norm_eq_abs (v u) ▸ norm_le_pi_norm v u
  exact tendsto_nhds_unique (tendsto_sum_policy_return E r hγ₀ hγ₁ π s k)
    ((tendsto_sub_pow_mul hγ₀ hγ₁ v hv s k).congr'
      (Filter.Eventually.of_forall fun N ↦ (hfin N).symm))

/-- Attainment of the minimal policy value: starting from any $s_0 \in S$, there exists an
admissible trajectory under $\pi$ whose discounted return from every step $k$ equals
$\underline{v}^\pi(s_k)$. -/
theorem exists_ndReturn_eq_ndMinPolicyValue (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ s : S, {a : A // a ∈ E s}) (s₀ : S) :
    ∃ s : ℕ → S, s 0 = s₀ ∧ (∀ t : ℕ, s (t + 1) ∈ Δ (s t) (π (s t)).val) ∧
      ∀ k : ℕ, ndReturn r γ s (fun t ↦ (π (s t)).val) k =
        ndMinPolicyValue E Δ hΔ r hγ₀ hγ₁ π (s k) := by
  let v := ndMinPolicyValue E Δ hΔ r hγ₀ hγ₁ π
  have hchoice : ∀ u : S, ∃ u' ∈ Δ u (π u).val,
      (Δ u (π u).val).inf' (hΔ u (π u).val (π u).property) v = v u' := fun u ↦
    Finset.exists_mem_eq_inf' (hΔ u (π u).val (π u).property) v
  let succMin : S → S := fun u ↦ (hchoice u).choose
  have hsucc_mem : ∀ u : S, succMin u ∈ Δ u (π u).val := fun u ↦ (hchoice u).choose_spec.1
  have hsucc_eq : ∀ u : S,
      (Δ u (π u).val).inf' (hΔ u (π u).val (π u).property) v = v (succMin u) :=
    fun u ↦ (hchoice u).choose_spec.2
  let s : ℕ → S := Nat.rec s₀ (fun _ prev ↦ succMin prev)
  have hs_step : ∀ t : ℕ, s (t + 1) ∈ Δ (s t) (π (s t)).val := fun t ↦ hsucc_mem (s t)
  refine ⟨s, rfl, hs_step, fun k ↦ ?_⟩
  have hstep : ∀ i : ℕ, r (s (k + i)) (π (s (k + i))).val =
      v (s (k + i)) - γ * v (s (k + i + 1)) := fun i ↦ by
    have hfp : v (s (k + i)) =
        r (s (k + i)) (π (s (k + i))).val +
          γ * (Δ (s (k + i)) (π (s (k + i))).val).inf'
            (hΔ (s (k + i)) (π (s (k + i))).val (π (s (k + i))).property) v :=
      (congr_fun (ndMinPolicyBellmanOp_ndMinPolicyValue E Δ hΔ r hγ₀ hγ₁ π) (s (k + i))).symm
    rw [hsucc_eq (s (k + i))] at hfp
    linarith
  have hfin : ∀ N : ℕ,
      ∑ i ∈ Finset.range N, γ ^ i * r (s (k + i)) (π (s (k + i))).val =
        v (s k) - γ ^ N * v (s (k + N)) := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, hstep N, pow_succ', Nat.add_assoc k N 1]
      ring
  have hv : ∀ u, |v u| ≤ ‖v‖ := fun u ↦ Real.norm_eq_abs (v u) ▸ norm_le_pi_norm v u
  exact tendsto_nhds_unique (tendsto_sum_policy_return E r hγ₀ hγ₁ π s k)
    ((tendsto_sub_pow_mul hγ₀ hγ₁ v hv s k).congr'
      (Filter.Eventually.of_forall fun N ↦ (hfin N).symm))
end TrajectoryBoundsAndAttainment

end PaperLib.ProbabilityTheory

end
end
