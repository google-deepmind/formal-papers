module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Discrete Semi-Lagrangian Dynamic Programming and Pruned Tree Structure Algorithm

Domain-agnostic theory of discrete-time semi-Lagrangian dynamic programming and the pruned tree
structure algorithm (TSA) for finite-horizon discounted Bolza optimal control over real normed
vector spaces with finite discrete control sets: uniform grids, explicit Euler rollouts with
telescoping sums and discrete Grönwall bounds, backward semi-Lagrangian Bellman optimality and
Lipschitz propagation, mixed-radix `M`-ary Euler trees with exact node-wise Bellman agreement,
geometrically `ε_T`-pruned trees with canonical greedy builder `buildGreedyPrunedTree`,
`pruningRatio`, quadratic-threshold `O(dt)` error bounds, and planar `EuclideanSpace ℝ (Fin 2)`
witnesses for strict node compression and linear-vs-quadratic threshold sharpness.

## Main declarations
- `uniformTimeStep`, `uniformGridTime`, `eulerStep`, `eulerTraj`, `discreteBolzaCostFrom`,
  `discreteBolzaCost`, `slBellmanStep`, `slBellmanValue`, `slLipConst`, `slUniformLipBound`,
  `slGreedyAction`, `slOptimalControlSeq`, `isLeast_discreteBolzaCost`.
- `eulerTreeNode`, `radixAncestor`, `radixDigit`, `fullTreeCard`, `eulerTreeValue`.
- `PrunedEulerTree`, `buildGreedyPrunedTree`, `pruningRatio`, `prunedTreeValue`,
  `prunedGreedyControl`, `abs_prunedTreeValue_sub_slBellmanValue_le`,
  `abs_prunedTreeValue_root_sub_le_linear_dt`, `quadratic_vs_linear_threshold_sharpness`.

## References

* Maurizio Falcone, Gerhard Kirsten, Luca Saluzzi, *Approximation of Optimal Control Problems
  for the Navier-Stokes equation via multilinear HJB-POD*, arXiv:2207.07349 (2022) (source
  licensed under CC BY 4.0).
-/

public section
namespace OptimalControl
private lemma nat_backward_induction {n_t k : ℕ} {P : ℕ → Prop} (hk : k ≤ n_t) (hbase : P n_t)
    (hstep : ∀ m < n_t, P (m + 1) → P m) : P k := by
  suffices ∀ s m, m ≤ n_t → n_t - m = s → P m from this (n_t - k) k hk rfl
  intro s; induction s with
  | zero => intro m _ hs; exact (by omega : m = n_t) ▸ hbase
  | succ s ih => intro m _ hs; exact hstep m (by omega) (ih (m + 1) (by omega) (by omega))

private lemma abs_inf'_sub_inf'_le {α : Type*} {s : Finset α} (hs : s.Nonempty)
    (φ ψ : α → ℝ) {B : ℝ} (hB : ∀ a ∈ s, |φ a - ψ a| ≤ B) : |s.inf' hs φ - s.inf' hs ψ| ≤ B := by
  rw [abs_sub_le_iff]; refine ⟨?_, ?_⟩
  · linarith [show s.inf' hs φ - B ≤ s.inf' hs ψ from Finset.le_inf' hs ψ fun a ha ↦ by
      linarith [Finset.inf'_le φ ha, (abs_sub_le_iff.mp (hB a ha)).1]]
  · linarith [show s.inf' hs ψ - B ≤ s.inf' hs φ from Finset.le_inf' hs φ fun a ha ↦ by
      linarith [Finset.inf'_le ψ ha, (abs_sub_le_iff.mp (hB a ha)).2]]

/-! ### Section 1: Uniform Time Grid, Explicit Euler Rollout, and Semi-Lagrangian Bellman Scheme -/

/-- Uniform time step `(T - t₀) / n_t` dividing `[t₀, T]` into `n_t` equal subintervals. -/
noncomputable def uniformTimeStep (t₀ T : ℝ) (n_t : ℕ) : ℝ := (T - t₀) / n_t

theorem uniformTimeStep_def (t₀ T : ℝ) (n_t : ℕ) :
    uniformTimeStep t₀ T n_t = (T - t₀) / n_t := by rfl

/-- Nonnegativity of `uniformTimeStep` whenever `t₀ ≤ T`. -/
theorem uniformTimeStep_nonneg {t₀ T : ℝ} (ht : t₀ ≤ T) (n_t : ℕ) :
    0 ≤ uniformTimeStep t₀ T n_t := div_nonneg (sub_nonneg.mpr ht) (Nat.cast_nonneg n_t)

/-- Strict positivity of `uniformTimeStep` whenever `t₀ < T` and `1 ≤ n_t`. -/
theorem uniformTimeStep_pos {t₀ T : ℝ} (ht : t₀ < T) {n_t : ℕ} (hn : 1 ≤ n_t) :
    0 < uniformTimeStep t₀ T n_t := div_pos (sub_pos.mpr ht) (Nat.cast_pos.mpr hn)

/-- Multiplying `n_t` by `uniformTimeStep t₀ T n_t` recovers `T - t₀` when `1 ≤ n_t`. -/
theorem mul_uniformTimeStep_cancel (t₀ T : ℝ) {n_t : ℕ} (hn : 1 ≤ n_t) :
    (n_t : ℝ) * uniformTimeStep t₀ T n_t = T - t₀ :=
  mul_div_cancel₀ (T - t₀) (Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn))

/-- Grid time `t_k = t₀ + k * dt` at discrete step `k`. -/
def uniformGridTime (t₀ dt : ℝ) (k : ℕ) : ℝ := t₀ + k * dt

theorem uniformGridTime_def (t₀ dt : ℝ) (k : ℕ) : uniformGridTime t₀ dt k = t₀ + k * dt := by rfl

@[simp, grind =] theorem uniformGridTime_zero (t₀ dt : ℝ) : uniformGridTime t₀ dt 0 = t₀ := by
  simp [uniformGridTime]

@[simp, grind =] theorem uniformGridTime_succ (t₀ dt : ℝ) (k : ℕ) :
    uniformGridTime t₀ dt (k + 1) = uniformGridTime t₀ dt k + dt := by
  simp only [uniformGridTime, Nat.cast_add, Nat.cast_one]; ring

section ModuleRollout
variable {E U : Type*} [AddCommGroup E] [Module ℝ E]

/-- One-step explicit Euler update `x + dt • f x a t`. -/
def eulerStep (f : E → U → ℝ → E) (dt : ℝ) (x : E) (a : U) (t : ℝ) : E := x + dt • f x a t

theorem eulerStep_def (f : E → U → ℝ → E) (dt : ℝ) (x : E) (a : U) (t : ℝ) :
    eulerStep f dt x a t = x + dt • f x a t := by rfl

section TrajAndBolza
variable {M : ℕ} (f : E → U → ℝ → E) (L : E → U → ℝ → ℝ) (g : E → ℝ) (ctrl : Fin M → U)
/-- Discrete explicit Euler trajectory driven by control index sequence `u : ℕ → Fin M`. -/
def eulerTraj (x : E) (t₀ dt : ℝ) (u : ℕ → Fin M) : ℕ → E
  | 0 => x
  | k + 1 => eulerStep f dt (eulerTraj x t₀ dt u k) (ctrl (u k)) (uniformGridTime t₀ dt k)

@[simp, grind =] theorem eulerTraj_zero (x : E) (t₀ dt : ℝ) (u : ℕ → Fin M) :
    eulerTraj f ctrl x t₀ dt u 0 = x := by rfl

@[simp, grind =] theorem eulerTraj_succ (x : E) (t₀ dt : ℝ) (u : ℕ → Fin M) (k : ℕ) :
    eulerTraj f ctrl x t₀ dt u (k + 1) = eulerStep f dt (eulerTraj f ctrl x t₀ dt u k)
      (ctrl (u k)) (uniformGridTime t₀ dt k) := by rfl

/-- Telescoping closed-form sum formula for `eulerTraj` after `n` steps. -/
theorem eulerTraj_eq_add_smul_sum (x : E) (t₀ dt : ℝ) (u : ℕ → Fin M) (n : ℕ) :
    eulerTraj f ctrl x t₀ dt u n = x + dt • ∑ k ∈ Finset.range n,
      f (eulerTraj f ctrl x t₀ dt u k) (ctrl (u k)) (uniformGridTime t₀ dt k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [eulerTraj_succ, eulerStep_def, Finset.sum_range_succ, smul_add, ← add_assoc, ← ih]

/-- Discounted discrete Bolza cost from intermediate step `k` (`k ≤ n_t`) and state `x`. -/
noncomputable def discreteBolzaCostFrom (lam t₀ dt : ℝ) (n_t k : ℕ) (x : E) (u : ℕ → Fin M) : ℝ :=
  let y := eulerTraj f ctrl x (uniformGridTime t₀ dt k) dt (fun j ↦ u (k + j))
  (∑ j ∈ Finset.range (n_t - k), dt * L (y j) (ctrl (u (k + j))) (uniformGridTime t₀ dt (k + j)) *
    Real.exp (-lam * (j * dt))) + g (y (n_t - k)) * Real.exp (-lam * ((n_t - k : ℕ) * dt))

theorem discreteBolzaCostFrom_def (lam t₀ dt : ℝ) (n_t k : ℕ) (x : E) (u : ℕ → Fin M) :
    discreteBolzaCostFrom f L g ctrl lam t₀ dt n_t k x u = (∑ j ∈ Finset.range (n_t - k),
      dt * L (eulerTraj f ctrl x (uniformGridTime t₀ dt k) dt (fun m ↦ u (k + m)) j)
        (ctrl (u (k + j))) (uniformGridTime t₀ dt (k + j)) * Real.exp (-lam * (j * dt))) +
      g (eulerTraj f ctrl x (uniformGridTime t₀ dt k) dt (fun m ↦ u (k + m)) (n_t - k)) *
        Real.exp (-lam * ((n_t - k : ℕ) * dt)) := by rfl

@[simp, grind =] theorem discreteBolzaCostFrom_self (lam t₀ dt : ℝ) (n_t : ℕ) (x : E)
    (u : ℕ → Fin M) : discreteBolzaCostFrom f L g ctrl lam t₀ dt n_t n_t x u = g x := by
  simp [discreteBolzaCostFrom]

/-- Full-horizon discounted discrete Bolza cost starting from step `0` at initial state `x`. -/
noncomputable def discreteBolzaCost (lam t₀ dt : ℝ) (n_t : ℕ) (x : E) (u : ℕ → Fin M) : ℝ :=
  discreteBolzaCostFrom f L g ctrl lam t₀ dt n_t 0 x u

theorem discreteBolzaCost_def (lam t₀ dt : ℝ) (n_t : ℕ) (x : E) (u : ℕ → Fin M) :
    discreteBolzaCost f L g ctrl lam t₀ dt n_t x u =
      discreteBolzaCostFrom f L g ctrl lam t₀ dt n_t 0 x u := by rfl

/-- Explicit full-horizon discounted sum and terminal cost formula for `discreteBolzaCost`. -/
theorem discreteBolzaCost_eq (lam t₀ dt : ℝ) (n_t : ℕ) (x : E) (u : ℕ → Fin M) :
    discreteBolzaCost f L g ctrl lam t₀ dt n_t x u = (∑ k ∈ Finset.range n_t,
      dt * L (eulerTraj f ctrl x t₀ dt u k) (ctrl (u k)) (uniformGridTime t₀ dt k) *
        Real.exp (-lam * (k * dt))) + g (eulerTraj f ctrl x t₀ dt u n_t) *
          Real.exp (-lam * (n_t * dt)) := by
  rw [discreteBolzaCost_def, discreteBolzaCostFrom_def]
  simp only [Nat.sub_zero, uniformGridTime_zero, Nat.zero_add]
end TrajAndBolza
private lemma discreteBolzaCostFrom_of_lt {M : ℕ} {f : E → U → ℝ → E} {L : E → U → ℝ → ℝ}
    {g : E → ℝ} {ctrl : Fin M → U} {lam t₀ dt : ℝ} {n_t k : ℕ} (hk : k < n_t) (x : E)
    (u : ℕ → Fin M) : discreteBolzaCostFrom f L g ctrl lam t₀ dt n_t k x u =
      dt * L x (ctrl (u k)) (uniformGridTime t₀ dt k) + Real.exp (-lam * dt) *
        discreteBolzaCostFrom f L g ctrl lam t₀ dt n_t (k + 1)
          (eulerStep f dt x (ctrl (u k)) (uniformGridTime t₀ dt k)) u := by
  have htraj : ∀ j : ℕ, eulerTraj f ctrl x (uniformGridTime t₀ dt k) dt (fun m ↦ u (k + m))
      (j + 1) = eulerTraj f ctrl (eulerStep f dt x (ctrl (u k)) (uniformGridTime t₀ dt k))
        (uniformGridTime t₀ dt (k + 1)) dt (fun m ↦ u (k + 1 + m)) j := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [eulerTraj_succ, ih, eulerTraj_succ, show k + (j + 1) = k + 1 + j by omega]
      congr 1; simp only [uniformGridTime, Nat.cast_add, Nat.cast_one]; ring
  rw [discreteBolzaCostFrom_def, show n_t - k = (n_t - (k + 1)) + 1 by omega,
    Finset.sum_range_succ']
  simp only [eulerTraj_zero, Nat.add_zero, Nat.cast_zero, zero_mul, mul_zero, Real.exp_zero,
    mul_one]
  rw [htraj (n_t - (k + 1)), add_right_comm, add_comm _ (dt * _)]; congr 1
  rw [discreteBolzaCostFrom_def, mul_add, Finset.mul_sum]; congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hexp : -lam * (((j + 1 : ℕ) : ℝ) * dt) = (-lam * dt) + (-lam * ((j : ℝ) * dt)) := by
      push_cast; ring
    rw [htraj j, show k + (j + 1) = k + 1 + j by omega, hexp, Real.exp_add]; ring
  · have hexp : -lam * (((n_t - (k + 1) + 1 : ℕ) : ℝ) * dt) =
        (-lam * dt) + (-lam * ((n_t - (k + 1) : ℕ) * dt)) := by push_cast; ring
    rw [hexp, Real.exp_add]; ring
section Bellman
variable {M : ℕ} [NeZero M] {f : E → U → ℝ → E} {L : E → U → ℝ → ℝ} {g : E → ℝ}
  {ctrl : Fin M → U} {lam t₀ dt : ℝ}
/-- One-step backward semi-Lagrangian Bellman operator over discrete controls `ctrl`. -/
noncomputable def slBellmanStep (f : E → U → ℝ → E) (L : E → U → ℝ → ℝ)
    (ctrl : Fin M → U) (lam dt t_k : ℝ) (V : E → ℝ) (x : E) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun j : Fin M ↦
    dt * L x (ctrl j) t_k + Real.exp (-lam * dt) * V (eulerStep f dt x (ctrl j) t_k)

theorem slBellmanStep_def (f : E → U → ℝ → E) (L : E → U → ℝ → ℝ) (ctrl : Fin M → U)
    (lam dt t_k : ℝ) (V : E → ℝ) (x : E) :
    slBellmanStep f L ctrl lam dt t_k V x = Finset.univ.inf' Finset.univ_nonempty fun j : Fin M ↦
      dt * L x (ctrl j) t_k + Real.exp (-lam * dt) * V (eulerStep f dt x (ctrl j) t_k) := by rfl

private lemma slBellmanStep_le_apply {t_k : ℝ} (V : E → ℝ) (x : E) (j : Fin M) :
    slBellmanStep f L ctrl lam dt t_k V x ≤
      dt * L x (ctrl j) t_k + Real.exp (-lam * dt) * V (eulerStep f dt x (ctrl j) t_k) :=
  Finset.inf'_le _ (Finset.mem_univ j)

@[simp, grind =] theorem le_slBellmanStep_iff {t_k : ℝ} (V : E → ℝ) (x : E) (c : ℝ) :
    c ≤ slBellmanStep f L ctrl lam dt t_k V x ↔ ∀ j : Fin M,
      c ≤ dt * L x (ctrl j) t_k + Real.exp (-lam * dt) * V (eulerStep f dt x (ctrl j) t_k) := by
  simp [slBellmanStep]

/-- Pointwise monotonicity of `slBellmanStep`. -/
theorem slBellmanStep_mono {t_k : ℝ} {V₁ V₂ : E → ℝ} (hV : ∀ x, V₁ x ≤ V₂ x) (x : E) :
    slBellmanStep f L ctrl lam dt t_k V₁ x ≤ slBellmanStep f L ctrl lam dt t_k V₂ x := by
  rw [le_slBellmanStep_iff]; exact fun j ↦ (slBellmanStep_le_apply V₁ x j).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hV _) (Real.exp_nonneg _)))

/-- Sup-norm `exp (-lam * dt)`-contraction of `slBellmanStep`. -/
theorem abs_slBellmanStep_sub_le {t_k : ℝ} {V₁ V₂ : E → ℝ} {B : ℝ}
    (hV : ∀ x, |V₁ x - V₂ x| ≤ B) (x : E) :
    |slBellmanStep f L ctrl lam dt t_k V₁ x - slBellmanStep f L ctrl lam dt t_k V₂ x| ≤
      Real.exp (-lam * dt) * B := by
  refine abs_inf'_sub_inf'_le Finset.univ_nonempty _ _ fun j _ ↦ ?_
  have hsub : (dt * L x (ctrl j) t_k + Real.exp (-lam * dt) * V₁ (eulerStep f dt x (ctrl j) t_k)) -
      (dt * L x (ctrl j) t_k + Real.exp (-lam * dt) * V₂ (eulerStep f dt x (ctrl j) t_k)) =
      Real.exp (-lam * dt) * (V₁ (eulerStep f dt x (ctrl j) t_k) -
        V₂ (eulerStep f dt x (ctrl j) t_k)) := by ring
  rw [hsub, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (hV _) (Real.exp_nonneg _)

/-- Backward semi-Lagrangian Bellman value recursion over steps `k ≤ n_t`, terminating at `g`. -/
noncomputable def slBellmanValue (f : E → U → ℝ → E) (L : E → U → ℝ → ℝ) (g : E → ℝ)
    (ctrl : Fin M → U) (lam t₀ dt : ℝ) (n_t k : ℕ) : E → ℝ :=
  if k < n_t then slBellmanStep f L ctrl lam dt (uniformGridTime t₀ dt k)
    (slBellmanValue f L g ctrl lam t₀ dt n_t (k + 1)) else g
termination_by n_t - k

theorem slBellmanValue_def (f : E → U → ℝ → E) (L : E → U → ℝ → ℝ) (g : E → ℝ)
    (ctrl : Fin M → U) (lam t₀ dt : ℝ) (n_t k : ℕ) (x : E) :
    slBellmanValue f L g ctrl lam t₀ dt n_t k x = if k < n_t then slBellmanStep f L ctrl lam dt
      (uniformGridTime t₀ dt k) (slBellmanValue f L g ctrl lam t₀ dt n_t (k + 1)) x else g x := by
  rw [slBellmanValue]; split_ifs <;> rfl

@[simp, grind =] theorem slBellmanValue_self (n_t : ℕ) (x : E) :
    slBellmanValue f L g ctrl lam t₀ dt n_t n_t x = g x := by simp [slBellmanValue_def]

/-- Backward Bellman dynamic programming equation for `slBellmanValue` when `k < n_t`. -/
theorem slBellmanValue_of_lt {n_t k : ℕ} (hk : k < n_t) (x : E) :
    slBellmanValue f L g ctrl lam t₀ dt n_t k x = slBellmanStep f L ctrl lam dt
      (uniformGridTime t₀ dt k) (slBellmanValue f L g ctrl lam t₀ dt n_t (k + 1)) x := by
  simp [slBellmanValue_def, hk]

/-- Joint monotonicity of `slBellmanValue` in running cost `L` (`0 ≤ dt`) and terminal cost `g`. -/
theorem slBellmanValue_mono {L₁ L₂ : E → U → ℝ → ℝ} {g₁ g₂ : E → ℝ} (hdt : 0 ≤ dt)
    {n_t k : ℕ} (hk : k ≤ n_t) (hL : ∀ x a t, L₁ x a t ≤ L₂ x a t) (hg : ∀ x, g₁ x ≤ g₂ x)
    (x : E) :
    slBellmanValue f L₁ g₁ ctrl lam t₀ dt n_t k x ≤
      slBellmanValue f L₂ g₂ ctrl lam t₀ dt n_t k x := by
  revert x; apply nat_backward_induction hk (fun y ↦ by simpa using hg y); intro m hlt ih y
  rw [slBellmanValue_of_lt hlt, slBellmanValue_of_lt hlt, le_slBellmanStep_iff]
  exact fun j ↦ (slBellmanStep_le_apply _ y j).trans (add_le_add
    (mul_le_mul_of_nonneg_left (hL y (ctrl j) _) hdt)
    (mul_le_mul_of_nonneg_left (ih _) (Real.exp_nonneg _)))

/-- Greedy argmin feedback selector attaining `slBellmanStep f L ctrl lam dt t_k V x`. -/
noncomputable def slGreedyAction (f : E → U → ℝ → E) (L : E → U → ℝ → ℝ)
    (ctrl : Fin M → U) (lam dt t_k : ℝ) (V : E → ℝ) (x : E) : Fin M :=
  (Finset.exists_mem_eq_inf' Finset.univ_nonempty fun j : Fin M ↦
    dt * L x (ctrl j) t_k + Real.exp (-lam * dt) * V (eulerStep f dt x (ctrl j) t_k)).choose

/-- `slGreedyAction` attains the minimum in `slBellmanStep`. -/
theorem slGreedyAction_spec {t_k : ℝ} (V : E → ℝ) (x : E) :
    dt * L x (ctrl (slGreedyAction f L ctrl lam dt t_k V x)) t_k + Real.exp (-lam * dt) *
        V (eulerStep f dt x (ctrl (slGreedyAction f L ctrl lam dt t_k V x)) t_k) =
      slBellmanStep f L ctrl lam dt t_k V x :=
  (Finset.exists_mem_eq_inf' Finset.univ_nonempty fun j : Fin M ↦ dt * L x (ctrl j) t_k +
    Real.exp (-lam * dt) * V (eulerStep f dt x (ctrl j) t_k)).choose_spec.2.symm

private noncomputable def slOptimalTrajAux (f : E → U → ℝ → E) (L : E → U → ℝ → ℝ) (g : E → ℝ)
    (ctrl : Fin M → U) (lam t₀ dt : ℝ) (n_t : ℕ) (x : E) : ℕ → E
  | 0 => x
  | k + 1 =>
    let y := slOptimalTrajAux f L g ctrl lam t₀ dt n_t x k; let t_k := uniformGridTime t₀ dt k
    eulerStep f dt y (ctrl (slGreedyAction f L ctrl lam dt t_k
      (slBellmanValue f L g ctrl lam t₀ dt n_t (k + 1)) y)) t_k

/-- Optimal control sequence synthesized from greedy Bellman feedback rollout. -/
noncomputable def slOptimalControlSeq (f : E → U → ℝ → E) (L : E → U → ℝ → ℝ) (g : E → ℝ)
    (ctrl : Fin M → U) (lam t₀ dt : ℝ) (n_t : ℕ) (x : E) (k : ℕ) : Fin M :=
  slGreedyAction f L ctrl lam dt (uniformGridTime t₀ dt k)
    (slBellmanValue f L g ctrl lam t₀ dt n_t (k + 1))
    (slOptimalTrajAux f L g ctrl lam t₀ dt n_t x k)

/-- Global Bellman lower bound at step `0` over all control sequences `u : ℕ → Fin M`. -/
theorem slBellmanValue_zero_le_discreteBolzaCost (n_t : ℕ) (x : E) (u : ℕ → Fin M) :
    slBellmanValue f L g ctrl lam t₀ dt n_t 0 x ≤
      discreteBolzaCost f L g ctrl lam t₀ dt n_t x u := by
  suffices ∀ k ≤ n_t, ∀ y, slBellmanValue f L g ctrl lam t₀ dt n_t k y ≤
      discreteBolzaCostFrom f L g ctrl lam t₀ dt n_t k y u from this 0 (Nat.zero_le n_t) x
  intro k hk; apply nat_backward_induction hk (fun _ ↦ by simp); intro m hlt ih y
  rw [slBellmanValue_of_lt hlt, discreteBolzaCostFrom_of_lt hlt]
  exact (slBellmanStep_le_apply _ y (u m)).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (ih _) (Real.exp_nonneg _)))

/-- Exact Bellman optimality: `slOptimalControlSeq` attains `slBellmanValue ... 0 x`. -/
theorem discreteBolzaCost_slOptimalControlSeq (n_t : ℕ) (x : E) :
    discreteBolzaCost f L g ctrl lam t₀ dt n_t x (slOptimalControlSeq f L g ctrl lam t₀ dt n_t x) =
      slBellmanValue f L g ctrl lam t₀ dt n_t 0 x := by
  suffices ∀ k ≤ n_t, discreteBolzaCostFrom f L g ctrl lam t₀ dt n_t k
      (slOptimalTrajAux f L g ctrl lam t₀ dt n_t x k)
      (slOptimalControlSeq f L g ctrl lam t₀ dt n_t x) = slBellmanValue f L g ctrl lam t₀ dt n_t k
        (slOptimalTrajAux f L g ctrl lam t₀ dt n_t x k) from this 0 (Nat.zero_le n_t)
  intro k hk; apply nat_backward_induction hk (by simp); intro m hlt ih
  rw [discreteBolzaCostFrom_of_lt hlt]
  change _ + Real.exp (-lam * dt) * discreteBolzaCostFrom f L g ctrl lam t₀ dt n_t (m + 1)
      (slOptimalTrajAux f L g ctrl lam t₀ dt n_t x (m + 1)) _ = _
  rw [ih]; exact (slGreedyAction_spec _ _).trans (slBellmanValue_of_lt hlt _).symm

/-- `slBellmanValue ... 0 x` is the exact minimum (`IsLeast`) of `discreteBolzaCost`. -/
theorem isLeast_discreteBolzaCost (n_t : ℕ) (x : E) :
    IsLeast (Set.range (discreteBolzaCost f L g ctrl lam t₀ dt n_t x))
      (slBellmanValue f L g ctrl lam t₀ dt n_t 0 x) :=
  ⟨⟨slOptimalControlSeq f L g ctrl lam t₀ dt n_t x, discreteBolzaCost_slOptimalControlSeq n_t x⟩,
   by rintro _ ⟨u, rfl⟩; exact slBellmanValue_zero_le_discreteBolzaCost n_t x u⟩
end Bellman
/-- Control-set refinement monotonicity: embedding `ctrl₁` into `ctrl₂` via `ι` can only decrease
`slBellmanValue`. -/
theorem slBellmanValue_le_of_control_embed {M₁ M₂ : ℕ} [NeZero M₁] [NeZero M₂]
    {f : E → U → ℝ → E} {L : E → U → ℝ → ℝ} {g : E → ℝ} {ctrl₁ : Fin M₁ → U} {ctrl₂ : Fin M₂ → U}
    (ι : Fin M₁ → Fin M₂) (hι : ∀ j, ctrl₂ (ι j) = ctrl₁ j) {lam t₀ dt : ℝ} {n_t k : ℕ}
    (hk : k ≤ n_t) (x : E) :
    slBellmanValue f L g ctrl₂ lam t₀ dt n_t k x ≤
      slBellmanValue f L g ctrl₁ lam t₀ dt n_t k x := by
  revert x; apply nat_backward_induction hk (by simp); intro m hlt ih y
  rw [slBellmanValue_of_lt hlt, slBellmanValue_of_lt hlt, le_slBellmanStep_iff]
  intro j; rw [← hι j]; exact (slBellmanStep_le_apply _ y (ι j)).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (ih _) (Real.exp_nonneg _)))
end ModuleRollout

section NormedLipschitz
variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
private lemma norm_eulerStep_sub_le {f : E → U → ℝ → E} {dt L_f : ℝ} (hdt : 0 ≤ dt)
    (hf : ∀ x₁ x₂ a s, ‖f x₁ a s - f x₂ a s‖ ≤ L_f * ‖x₁ - x₂‖) (x₁ x₂ : E) (a : U) (t : ℝ) :
    ‖eulerStep f dt x₁ a t - eulerStep f dt x₂ a t‖ ≤ (1 + dt * L_f) * ‖x₁ - x₂‖ := by
  have hdiff : eulerStep f dt x₁ a t - eulerStep f dt x₂ a t =
      (x₁ - x₂) + dt • (f x₁ a t - f x₂ a t) := by simp only [eulerStep, smul_sub]; abel
  refine (hdiff ▸ norm_add_le _ _).trans ?_; rw [norm_smul, Real.norm_of_nonneg hdt]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hf x₁ x₂ a t) hdt)).trans_eq (by ring)

/-- Discrete Grönwall perturbation bound `(1 + dt * L_f) ^ n * ‖x₁ - x₂‖` for `eulerTraj`. -/
theorem norm_eulerTraj_sub_le_pow {M : ℕ} {f : E → U → ℝ → E} (ctrl : Fin M → U)
    {dt L_f : ℝ} (hdt : 0 ≤ dt) (hLf : 0 ≤ L_f)
    (hf : ∀ x₁ x₂ a s, ‖f x₁ a s - f x₂ a s‖ ≤ L_f * ‖x₁ - x₂‖)
    (x₁ x₂ : E) (t₀ : ℝ) (u : ℕ → Fin M) (n : ℕ) :
    ‖eulerTraj f ctrl x₁ t₀ dt u n - eulerTraj f ctrl x₂ t₀ dt u n‖ ≤
      (1 + dt * L_f) ^ n * ‖x₁ - x₂‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    exact (norm_eulerStep_sub_le hdt hf _ _ _ _).trans
      ((mul_le_mul_of_nonneg_left ih (by positivity)).trans_eq (by rw [pow_succ']; ring))

/-- Exponential discrete Grönwall bound `exp (n * dt * L_f) * ‖x₁ - x₂‖` for `eulerTraj`. -/
theorem norm_eulerTraj_sub_le_exp {M : ℕ} {f : E → U → ℝ → E} (ctrl : Fin M → U)
    {dt L_f : ℝ} (hdt : 0 ≤ dt) (hLf : 0 ≤ L_f)
    (hf : ∀ x₁ x₂ a s, ‖f x₁ a s - f x₂ a s‖ ≤ L_f * ‖x₁ - x₂‖)
    (x₁ x₂ : E) (t₀ : ℝ) (u : ℕ → Fin M) (n : ℕ) :
    ‖eulerTraj f ctrl x₁ t₀ dt u n - eulerTraj f ctrl x₂ t₀ dt u n‖ ≤
      Real.exp (n * dt * L_f) * ‖x₁ - x₂‖ := by
  refine (norm_eulerTraj_sub_le_pow ctrl hdt hLf hf x₁ x₂ t₀ u n).trans ?_
  have h1 : 1 + dt * L_f ≤ Real.exp (dt * L_f) := by linarith [Real.add_one_le_exp (dt * L_f)]
  exact mul_le_mul_of_nonneg_right
    ((pow_le_pow_left₀ (by positivity) h1 n).trans_eq (by rw [← Real.exp_natCast_mul]; ring_nf))
    (norm_nonneg _)

/-- Backward-propagated spatial Lipschitz constant of `slBellmanValue` across `s` steps. -/
noncomputable def slLipConst (L_f L_L L_g lam dt : ℝ) : ℕ → ℝ
  | 0 => L_g
  | s + 1 => dt * L_L + Real.exp (-lam * dt) * (1 + dt * L_f) * slLipConst L_f L_L L_g lam dt s

@[simp, grind =] theorem slLipConst_zero (L_f L_L L_g lam dt : ℝ) :
    slLipConst L_f L_L L_g lam dt 0 = L_g := by rfl

@[simp, grind =] theorem slLipConst_succ (L_f L_L L_g lam dt : ℝ) (s : ℕ) :
    slLipConst L_f L_L L_g lam dt (s + 1) =
      dt * L_L + Real.exp (-lam * dt) * (1 + dt * L_f) * slLipConst L_f L_L L_g lam dt s := by rfl

private lemma slLipConst_nonneg {L_f L_L L_g : ℝ} (hLf : 0 ≤ L_f) (hLL : 0 ≤ L_L) (hLg : 0 ≤ L_g)
    (lam : ℝ) {dt : ℝ} (hdt : 0 ≤ dt) (s : ℕ) : 0 ≤ slLipConst L_f L_L L_g lam dt s := by
  induction s with | zero => exact hLg | succ s ih => rw [slLipConst_succ]; positivity

/-- Horizon-uniform Lipschitz bound `(L_g + (T - t₀) * L_L) * exp (L_f * (T - t₀))`. -/
noncomputable def slUniformLipBound (L_f L_L L_g t₀ T : ℝ) : ℝ :=
  (L_g + (T - t₀) * L_L) * Real.exp (L_f * (T - t₀))

theorem slUniformLipBound_def (L_f L_L L_g t₀ T : ℝ) :
    slUniformLipBound L_f L_L L_g t₀ T = (L_g + (T - t₀) * L_L) * Real.exp (L_f * (T - t₀)) := by
  rfl

/-- Uniform upper bound on `slLipConst` across all `s ≤ n_t` for `dt = uniformTimeStep t₀ T n_t`. -/
theorem slLipConst_le_slUniformLipBound {L_f L_L L_g lam t₀ T dt : ℝ}
    (hLf : 0 ≤ L_f) (hLL : 0 ≤ L_L) (hLg : 0 ≤ L_g) (hlam : 0 ≤ lam) (ht : t₀ ≤ T)
    {n_t s : ℕ} (hn : 1 ≤ n_t) (hs : s ≤ n_t) (hdt : dt = uniformTimeStep t₀ T n_t) :
    slLipConst L_f L_L L_g lam dt s ≤ slUniformLipBound L_f L_L L_g t₀ T := by
  subst hdt; let dt' := uniformTimeStep t₀ T n_t
  have hdt0 : 0 ≤ dt' := uniformTimeStep_nonneg ht n_t
  have hpow_le : ∀ m, slLipConst L_f L_L L_g lam dt' m ≤
      (L_g + m * dt' * L_L) * (1 + dt' * L_f) ^ m := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [slLipConst_succ]
      have hexp : Real.exp (-lam * dt') ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have hnn := mul_nonneg (by positivity : 0 ≤ 1 + dt' * L_f)
        (slLipConst_nonneg hLf hLL hLg lam hdt0 m)
      have h1a : Real.exp (-lam * dt') * (1 + dt' * L_f) * slLipConst L_f L_L L_g lam dt' m ≤
          (1 + dt' * L_f) * slLipConst L_f L_L L_g lam dt' m := by
        simpa [mul_assoc] using mul_le_of_le_one_left hnn hexp
      have h1 : Real.exp (-lam * dt') * (1 + dt' * L_f) * slLipConst L_f L_L L_g lam dt' m ≤
          (L_g + m * dt' * L_L) * (1 + dt' * L_f) ^ (m + 1) :=
        h1a.trans ((mul_le_mul_of_nonneg_left ih (by positivity)).trans_eq
          (by rw [pow_succ']; ring))
      have h2 : dt' * L_L ≤ dt' * L_L * (1 + dt' * L_f) ^ (m + 1) :=
        le_mul_of_one_le_right (mul_nonneg hdt0 hLL)
          (one_le_pow₀ (by linarith [mul_nonneg hdt0 hLf]))
      exact (add_le_add h2 h1).trans_eq (by push_cast; ring)
  have hsdt := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) hdt0).trans_eq
    (mul_uniformTimeStep_cancel t₀ T hn)
  have h1 : 1 + dt' * L_f ≤ Real.exp (dt' * L_f) := by linarith [Real.add_one_le_exp (dt' * L_f)]
  have hpow := (pow_le_pow_left₀ (by positivity) h1 s).trans
    ((by rw [← Real.exp_natCast_mul]; ring_nf : _ = Real.exp (L_f * ((s : ℝ) * dt'))).trans_le
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsdt hLf)))
  rw [slUniformLipBound_def]; exact (hpow_le s).trans
    (mul_le_mul (by nlinarith) hpow (by positivity) (by nlinarith [sub_nonneg.mpr ht]))
section SpatialLip
variable {M : ℕ} [NeZero M] {f : E → U → ℝ → E} {L : E → U → ℝ → ℝ} {g : E → ℝ}
  (ctrl : Fin M → U) {L_f L_L L_g : ℝ} (hLf : 0 ≤ L_f) (hLL : 0 ≤ L_L) (hLg : 0 ≤ L_g)
  (hf : ∀ x₁ x₂ a s, ‖f x₁ a s - f x₂ a s‖ ≤ L_f * ‖x₁ - x₂‖)
  (hL : ∀ x₁ x₂ a s, |L x₁ a s - L x₂ a s| ≤ L_L * ‖x₁ - x₂‖)
  (hg : ∀ x₁ x₂, |g x₁ - g x₂| ≤ L_g * ‖x₁ - x₂‖)
include hLf hLL hLg hf hL hg
/-- Spatial Lipschitz continuity of `slBellmanValue` at step `k ≤ n_t` with constant
`slLipConst L_f L_L L_g lam dt (n_t - k)`. -/
theorem abs_slBellmanValue_sub_le_slLipConst (lam t₀ : ℝ) {dt : ℝ} (hdt : 0 ≤ dt)
    {n_t k : ℕ} (hk : k ≤ n_t) (x₁ x₂ : E) :
    |slBellmanValue f L g ctrl lam t₀ dt n_t k x₁ -
        slBellmanValue f L g ctrl lam t₀ dt n_t k x₂| ≤
      slLipConst L_f L_L L_g lam dt (n_t - k) * ‖x₁ - x₂‖ := by
  revert x₁ x₂; apply nat_backward_induction hk (fun y₁ y₂ ↦ by simpa using hg y₁ y₂)
  intro m hlt ih y₁ y₂
  rw [slBellmanValue_of_lt hlt, slBellmanValue_of_lt hlt,
    show n_t - m = (n_t - (m + 1)) + 1 by omega, slLipConst_succ]
  refine abs_inf'_sub_inf'_le Finset.univ_nonempty _ _ fun j _ ↦ ?_
  let t_m := uniformGridTime t₀ dt m
  let z₁ := eulerStep f dt y₁ (ctrl j) t_m; let z₂ := eulerStep f dt y₂ (ctrl j) t_m
  have hsplit : (dt * L y₁ (ctrl j) t_m + Real.exp (-lam * dt) * slBellmanValue f L g ctrl lam
        t₀ dt n_t (m + 1) z₁) - (dt * L y₂ (ctrl j) t_m + Real.exp (-lam * dt) *
        slBellmanValue f L g ctrl lam t₀ dt n_t (m + 1) z₂) =
      dt * (L y₁ (ctrl j) t_m - L y₂ (ctrl j) t_m) + Real.exp (-lam * dt) *
        (slBellmanValue f L g ctrl lam t₀ dt n_t (m + 1) z₁ -
          slBellmanValue f L g ctrl lam t₀ dt n_t (m + 1) z₂) := by ring
  refine (hsplit ▸ abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hdt, abs_of_pos (Real.exp_pos _)]
  exact (add_le_add (mul_le_mul_of_nonneg_left (hL y₁ y₂ (ctrl j) t_m) hdt)
    (mul_le_mul_of_nonneg_left ((ih z₁ z₂).trans (mul_le_mul_of_nonneg_left
      (norm_eulerStep_sub_le hdt hf y₁ y₂ (ctrl j) t_m)
      (slLipConst_nonneg hLf hLL hLg lam hdt _))) (Real.exp_nonneg _))).trans_eq (by ring)

/-- Horizon-uniform spatial Lipschitz bound for `slBellmanValue` on a uniform grid. -/
theorem abs_slBellmanValue_sub_le_slUniformLipBound {lam t₀ T dt : ℝ} (hlam : 0 ≤ lam)
    (ht : t₀ ≤ T) {n_t k : ℕ} (hn : 1 ≤ n_t) (hk : k ≤ n_t)
    (hdt : dt = uniformTimeStep t₀ T n_t) (x₁ x₂ : E) :
    |slBellmanValue f L g ctrl lam t₀ dt n_t k x₁ -
        slBellmanValue f L g ctrl lam t₀ dt n_t k x₂| ≤
      slUniformLipBound L_f L_L L_g t₀ T * ‖x₁ - x₂‖ :=
  (abs_slBellmanValue_sub_le_slLipConst ctrl hLf hLL hLg hf hL hg lam t₀
    (hdt ▸ uniformTimeStep_nonneg ht n_t) hk x₁ x₂).trans (mul_le_mul_of_nonneg_right
    (slLipConst_le_slUniformLipBound hLf hLL hLg hlam ht hn (Nat.sub_le n_t k) hdt)
    (norm_nonneg _))
end SpatialLip
end NormedLipschitz

/-! ### Section 2: Explicit Euler `M`-ary Tree and Mixed-Radix Indexing -/

private def eulerChildIdx (M : ℕ) {n : ℕ} (i : Fin (M ^ n)) (j : Fin M) : Fin (M ^ (n + 1)) :=
  ⟨i.val * M + j.val, by
    calc i.val * M + j.val < i.val * M + M := Nat.add_lt_add_left j.isLt (i.val * M)
      _ = (i.val + 1) * M := by ring
      _ ≤ M ^ (n + 1) := by rw [pow_succ]; exact Nat.mul_le_mul_right M (Nat.succ_le_of_lt i.isLt)⟩

private lemma div_eulerChildIdx (M : ℕ) {n : ℕ} (i : Fin (M ^ n)) (j : Fin M) :
    (eulerChildIdx M i j).val / M = i.val := by
  simp only [eulerChildIdx]; rw [Nat.mul_comm i.val M, Nat.mul_add_div (Nat.zero_lt_of_lt j.isLt),
    Nat.div_eq_of_lt j.isLt, add_zero]

private lemma mod_eulerChildIdx (M : ℕ) {n : ℕ} (i : Fin (M ^ n)) (j : Fin M) :
    (eulerChildIdx M i j).val % M = j.val := by
  simp only [eulerChildIdx]; rw [Nat.mul_comm i.val M, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]

/-- Mixed-radix ancestor index `i / M ^ (n - k) : Fin (M ^ k)` of `i : Fin (M ^ n)` at `k ≤ n`. -/
def radixAncestor (M : ℕ) [NeZero M] {n : ℕ} (i : Fin (M ^ n)) (k : ℕ) (hk : k ≤ n) : Fin (M ^ k) :=
  ⟨i.val / M ^ (n - k), by
    rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (NeZero.pos M)), ← pow_add, Nat.add_sub_of_le hk]
    exact i.isLt⟩

theorem radixAncestor_def (M : ℕ) [NeZero M] {n : ℕ} (i : Fin (M ^ n)) (k : ℕ) (hk : k ≤ n) :
    (radixAncestor M i k hk).val = i.val / M ^ (n - k) := by rfl

/-- Mixed-radix control digit `(i / M ^ (n - (k + 1))) % M : Fin M` at step `k : Fin n`. -/
def radixDigit (M : ℕ) [NeZero M] {n : ℕ} (i : Fin (M ^ n)) (k : Fin n) : Fin M :=
  ⟨(radixAncestor M i k.succ.val k.succ.is_le).val % M, Nat.mod_lt _ (NeZero.pos M)⟩

theorem radixDigit_def (M : ℕ) [NeZero M] {n : ℕ} (i : Fin (M ^ n)) (k : Fin n) :
    (radixDigit M i k).val = (i.val / M ^ (n - (k.val + 1))) % M := by rfl

/-- Mixed-radix ancestor recurrence: `radixAncestor` at `k.castSucc` is quotient by `M` of
`radixAncestor` at `k.succ`. -/
theorem radixAncestor_castSucc (M : ℕ) [NeZero M] {n : ℕ} (i : Fin (M ^ n)) (k : Fin n) :
    radixAncestor M i k.castSucc.val k.castSucc.is_le =
      ⟨(radixAncestor M i k.succ.val k.succ.is_le).val / M,
        (Nat.div_lt_iff_lt_mul (NeZero.pos M)).mpr
          (by simpa [pow_succ] using (radixAncestor M i k.succ.val k.succ.is_le).isLt)⟩ := by
  ext; simp only [radixAncestor_def, Fin.val_castSucc, Fin.val_succ, Nat.div_div_eq_div_mul]
  rw [← pow_succ]; exact congrArg (i.val / M ^ ·) (by omega)

@[simp, grind =] theorem val_radixDigit_eq_mod (M : ℕ) [NeZero M] {n : ℕ} (i : Fin (M ^ n))
    (k : Fin n) : (radixDigit M i k).val = (radixAncestor M i k.succ.val k.succ.is_le).val % M := by
      rfl

/-- Total node count `∑_{n=0}^{n_t} M ^ n` of the unpruned `M`-ary Euler tree up to level `n_t`. -/
def fullTreeCard (M n_t : ℕ) : ℕ := ∑ n ∈ Finset.range (n_t + 1), M ^ n

theorem fullTreeCard_def (M n_t : ℕ) :
    fullTreeCard M n_t = ∑ n ∈ Finset.range (n_t + 1), M ^ n := by rfl

@[simp, grind =] theorem fullTreeCard_zero_right (M : ℕ) : fullTreeCard M 0 = 1 := by
  simp [fullTreeCard]

@[simp, grind =] theorem fullTreeCard_succ (M n_t : ℕ) :
    fullTreeCard M (n_t + 1) = fullTreeCard M n_t + M ^ (n_t + 1) :=
  Finset.sum_range_succ _ (n_t + 1)

/-- Geometric-series identity `(M - 1) * fullTreeCard M n_t = M ^ (n_t + 1) - 1` for `1 ≤ M`. -/
theorem sub_one_mul_fullTreeCard {M : ℕ} (hM : 1 ≤ M) (n_t : ℕ) :
    (M - 1) * fullTreeCard M n_t = M ^ (n_t + 1) - 1 := by
  induction n_t with
  | zero => simp [fullTreeCard_zero_right]
  | succ n_t ih =>
    rw [fullTreeCard_succ, mul_add, ih]
    have hpow : 1 ≤ M ^ (n_t + 1) := Nat.one_le_pow (n_t + 1) M hM
    have hmul : (M - 1) * M ^ (n_t + 1) + M ^ (n_t + 1) = M ^ (n_t + 1 + 1) := by
      calc (M - 1) * M ^ (n_t + 1) + M ^ (n_t + 1) = (M - 1 + 1) * M ^ (n_t + 1) := by ring
        _ = M ^ (n_t + 1 + 1) := by rw [Nat.sub_add_cancel hM, ← pow_succ']
    omega

/-- Real geometric-series formula `(M ^ (n_t + 1) - 1) / (M - 1)` for `fullTreeCard` (`1 < M`). -/
theorem cast_fullTreeCard_eq {M : ℕ} (hM : 1 < M) (n_t : ℕ) :
    (fullTreeCard M n_t : ℝ) = ((M : ℝ) ^ (n_t + 1) - 1) / ((M : ℝ) - 1) := by
  have hM1 : 1 ≤ M := Nat.le_of_lt hM
  have hpow : 1 ≤ M ^ (n_t + 1) := Nat.one_le_pow (n_t + 1) M hM1
  have hnat := congrArg (Nat.cast (R := ℝ)) (sub_one_mul_fullTreeCard hM1 n_t)
  rw [Nat.cast_mul, Nat.cast_sub hM1, Nat.cast_sub hpow, Nat.cast_pow, Nat.cast_one] at hnat
  exact eq_div_of_mul_eq (sub_ne_zero.mpr (Nat.cast_ne_one.mpr (Nat.ne_of_gt hM))) (by linarith)

section EulerTreeNodes
variable {E U : Type*} [AddCommGroup E] [Module ℝ E] {M : ℕ} [NeZero M]
  (f : E → U → ℝ → E) (L : E → U → ℝ → ℝ) (g : E → ℝ) (ctrl : Fin M → U) (x : E) (lam t₀ dt : ℝ)
/-- Level-`n` nodes of the full explicit Euler `M`-ary tree rooted at `x`, indexed via
quotient `i / M` (parent) and remainder `i % M` (control). -/
def eulerTreeNode : (n : ℕ) → Fin (M ^ n) → E
  | 0, _ => x
  | n + 1, i => eulerStep f dt (eulerTreeNode n ⟨i.val / M, (Nat.div_lt_iff_lt_mul
      (NeZero.pos M)).mpr (by simpa [pow_succ] using i.isLt)⟩)
      (ctrl ⟨i.val % M, Nat.mod_lt i.val (NeZero.pos M)⟩) (uniformGridTime t₀ dt n)

@[simp, grind =] theorem eulerTreeNode_zero (i : Fin (M ^ 0)) :
    eulerTreeNode f ctrl x t₀ dt 0 i = x := by rfl

@[simp, grind =] theorem eulerTreeNode_succ (n : ℕ) (i : Fin (M ^ (n + 1))) :
    eulerTreeNode f ctrl x t₀ dt (n + 1) i = eulerStep f dt (eulerTreeNode f ctrl x t₀ dt n
      ⟨i.val / M, (Nat.div_lt_iff_lt_mul (NeZero.pos M)).mpr (by simpa [pow_succ] using i.isLt)⟩)
      (ctrl ⟨i.val % M, Nat.mod_lt i.val (NeZero.pos M)⟩) (uniformGridTime t₀ dt n) := by rfl

private lemma eulerTreeNode_eulerChildIdx {n : ℕ} (i : Fin (M ^ n)) (j : Fin M) :
    eulerTreeNode f ctrl x t₀ dt (n + 1) (eulerChildIdx M i j) =
      eulerStep f dt (eulerTreeNode f ctrl x t₀ dt n i) (ctrl j) (uniformGridTime t₀ dt n) := by
  have hp : (⟨(eulerChildIdx M i j).val / M, (Nat.div_lt_iff_lt_mul (NeZero.pos M)).mpr
      (by simpa [pow_succ] using (eulerChildIdx M i j).isLt)⟩ : Fin (M ^ n)) = i :=
    Fin.ext (div_eulerChildIdx M i j)
  rw [eulerTreeNode_succ, hp, (Fin.ext (mod_eulerChildIdx M i j) : ⟨_, _⟩ = j)]

/-- Closed-form explicit Euler sum along mixed-radix ancestors and control digits. -/
theorem eulerTreeNode_eq_add_smul_sum (n : ℕ) (i : Fin (M ^ n)) :
    eulerTreeNode f ctrl x t₀ dt n i = x + dt • ∑ k : Fin n,
      f (eulerTreeNode f ctrl x t₀ dt k.val (radixAncestor M i k.val k.isLt.le))
        (ctrl (radixDigit M i k)) (uniformGridTime t₀ dt k.val) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let p : Fin (M ^ n) :=
      ⟨i.val / M, (Nat.div_lt_iff_lt_mul (NeZero.pos M)).mpr (by simpa [pow_succ] using i.isLt)⟩
    rw [eulerTreeNode_succ, eulerStep_def, Fin.sum_univ_castSucc, smul_add, ← add_assoc]
    nth_rw 1 [ih p]; congr 2
    · congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      have ha : radixAncestor M p k.val k.isLt.le =
        radixAncestor M i k.val (Nat.le_succ_of_le k.isLt.le) :=
        Fin.ext (by simp only [radixAncestor_def, p, Nat.div_div_eq_div_mul, ← pow_succ']
                    exact congrArg (i.val / M ^ ·) (by omega))
      have hd : radixDigit M p k = radixDigit M i k.castSucc :=
        Fin.ext (by simp only [radixDigit_def, p, Fin.val_castSucc, Nat.div_div_eq_div_mul,
                      ← pow_succ']; exact congrArg (fun m ↦ (i.val / M ^ m) % M) (by omega))
      simp only [Fin.val_castSucc, ha, hd]
    · have hp : radixAncestor M i n (Nat.le_succ n) = p := by ext; simp [radixAncestor_def, p]
      have hd : radixDigit M i (Fin.last n) = ⟨i.val % M, Nat.mod_lt i.val (NeZero.pos M)⟩ := by
        ext; simp [radixDigit, radixAncestor]
      simp only [Fin.val_last, hp, hd, p]

/-- Backward dynamic programming value table on the finite unpruned Euler tree `𝒯`. -/
noncomputable def eulerTreeValue (n_t n : ℕ) (i : Fin (M ^ n)) : ℝ :=
  if n < n_t then Finset.univ.inf' Finset.univ_nonempty fun j : Fin M ↦
      dt * L (eulerTreeNode f ctrl x t₀ dt n i) (ctrl j) (uniformGridTime t₀ dt n) +
        Real.exp (-lam * dt) * eulerTreeValue n_t (n + 1) (eulerChildIdx M i j)
  else g (eulerTreeNode f ctrl x t₀ dt n i)
termination_by n_t - n

@[simp, grind =] theorem eulerTreeValue_self (n_t : ℕ) (i : Fin (M ^ n_t)) :
    eulerTreeValue f L g ctrl x lam t₀ dt n_t n_t i = g (eulerTreeNode f ctrl x t₀ dt n_t i) := by
  rw [eulerTreeValue]; simp

/-- Exact agreement: `eulerTreeValue` at every node `i : Fin (M ^ n)` (`n ≤ n_t`) equals
`slBellmanValue` evaluated at `eulerTreeNode f ctrl x t₀ dt n i`. -/
theorem eulerTreeValue_eq_slBellmanValue {n_t n : ℕ} (hn : n ≤ n_t) (i : Fin (M ^ n)) :
    eulerTreeValue f L g ctrl x lam t₀ dt n_t n i =
      slBellmanValue f L g ctrl lam t₀ dt n_t n (eulerTreeNode f ctrl x t₀ dt n i) := by
  revert i; apply nat_backward_induction hn (by simp); intro m hlt ih j
  have hstep : eulerTreeValue f L g ctrl x lam t₀ dt n_t m j =
      Finset.univ.inf' Finset.univ_nonempty fun a : Fin M ↦
        dt * L (eulerTreeNode f ctrl x t₀ dt m j) (ctrl a) (uniformGridTime t₀ dt m) +
          Real.exp (-lam * dt) * eulerTreeValue f L g ctrl x lam t₀ dt n_t (m + 1)
            (eulerChildIdx M j a) := by rw [eulerTreeValue]; simp [hlt]
  rw [hstep, slBellmanValue_of_lt hlt, slBellmanStep_def]
  refine Finset.inf'_congr Finset.univ_nonempty rfl fun a _ ↦ ?_
  rw [ih (eulerChildIdx M j a), eulerTreeNode_eulerChildIdx]

/-- At the root `(n = 0, i = 0)`, `eulerTreeValue` recovers `slBellmanValue ... 0 x`. -/
theorem eulerTreeValue_root_eq_slBellmanValue (n_t : ℕ) :
    eulerTreeValue f L g ctrl x lam t₀ dt n_t 0 0 =
      slBellmanValue f L g ctrl lam t₀ dt n_t 0 x := by
  rw [eulerTreeValue_eq_slBellmanValue _ _ _ _ _ _ _ _ (Nat.zero_le n_t), eulerTreeNode_zero]
end EulerTreeNodes
/-! ### Section 3: Geometric `ε_T`-Pruning, Pruning Ratio, and Quadratic-Threshold Error Bound -/
section GreedyNetHelpers
variable {E : Type*} [NormedAddCommGroup E]
private noncomputable def greedyInsert (ε_T : ℝ) (acc : List E) (y : E) : List E :=
  @ite _ (∃ k : ℕ, ∃ hk : k < acc.length, ‖acc[k] - y‖ ≤ ε_T) (Classical.propDecidable _)
    acc (acc ++ [y])

private noncomputable def greedyPruneList (ε_T : ℝ) (cands : List E) : List E :=
  cands.foldl (greedyInsert ε_T) []

private lemma foldl_greedyInsert_prefix (ε_T : ℝ) (cands acc : List E) :
    acc <+: cands.foldl (greedyInsert ε_T) acc := by
  induction cands generalizing acc with
  | nil => exact List.prefix_refl acc
  | cons c cs ih =>
    have hp : acc <+: greedyInsert ε_T acc c := by
      unfold greedyInsert; split_ifs; · exact List.prefix_refl acc
      exact List.prefix_append acc [c]
    exact hp.trans (ih _)

private lemma foldl_greedyInsert_length_le (ε_T : ℝ) (cands acc : List E) :
    (cands.foldl (greedyInsert ε_T) acc).length ≤ acc.length + cands.length := by
  induction cands generalizing acc with
  | nil => simp
  | cons c cs ih =>
    have h1 : (greedyInsert ε_T acc c).length ≤ acc.length + 1 := by
      unfold greedyInsert; split_ifs <;> simp
    have h2 := ih (greedyInsert ε_T acc c); simp only [List.foldl_cons, List.length_cons] at h2 ⊢
    omega

private lemma exists_lt_norm_sub_le_foldl {ε_T : ℝ} (hε : 0 ≤ ε_T) (cands acc : List E)
    {y : E} (hy : y ∈ cands) : ∃ k : ℕ, ∃ hk : k < (cands.foldl (greedyInsert ε_T) acc).length,
      ‖(cands.foldl (greedyInsert ε_T) acc)[k] - y‖ ≤ ε_T := by
  induction cands generalizing acc with
  | nil => cases hy
  | cons c cs ih =>
    simp only [List.foldl_cons]; rcases List.mem_cons.mp hy with rfl | hmem
    · have hins : ∃ k : ℕ, ∃ hk : k < (greedyInsert ε_T acc y).length,
          ‖(greedyInsert ε_T acc y)[k] - y‖ ≤ ε_T := by
        unfold greedyInsert; split_ifs with h; · exact h
        exact ⟨acc.length, by simp, by simpa using hε⟩
      obtain ⟨k, hk, hnorm⟩ := hins
      obtain ⟨t, ht⟩ := foldl_greedyInsert_prefix ε_T cs (greedyInsert ε_T acc y)
      exact ⟨k, ht ▸ Nat.lt_of_lt_of_le hk (by simp),
        by simpa [← ht, List.getElem_append_left hk] using hnorm⟩
    · exact ih (greedyInsert ε_T acc c) hmem

private lemma pairwise_sep_greedyPruneList (ε_T : ℝ) (cands : List E) :
    ∀ (a b : ℕ) (ha : a < (greedyPruneList ε_T cands).length)
      (hb : b < (greedyPruneList ε_T cands).length), a ≠ b →
      ε_T < ‖(greedyPruneList ε_T cands)[a] - (greedyPruneList ε_T cands)[b]‖ := by
  suffices ∀ acc, (∀ (a b : ℕ) (ha : a < acc.length) (hb : b < acc.length),
        a ≠ b → ε_T < ‖acc[a] - acc[b]‖) →
      ∀ (a b : ℕ) (ha : a < (cands.foldl (greedyInsert ε_T) acc).length)
        (hb : b < (cands.foldl (greedyInsert ε_T) acc).length), a ≠ b →
        ε_T < ‖(cands.foldl (greedyInsert ε_T) acc)[a] -
            (cands.foldl (greedyInsert ε_T) acc)[b]‖ from
    this [] (fun _ _ ha _ _ ↦ absurd ha (Nat.not_lt_zero _))
  intro acc hsep; induction cands generalizing acc with
  | nil => exact hsep
  | cons c cs ih =>
    refine ih (greedyInsert ε_T acc c) ?_; unfold greedyInsert; split_ifs with h; · exact hsep
    push Not at h; intro a b ha hb hab
    simp only [List.length_append, List.length_singleton] at ha hb
    rcases Nat.lt_succ_iff_lt_or_eq.mp ha with ha' | rfl <;>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hb' | rfl
    · simpa [List.getElem_append_left ha', List.getElem_append_left hb'] using hsep a b ha' hb' hab
    · simpa [List.getElem_append_left ha'] using h a ha'
    · rw [norm_sub_rev]; simpa [List.getElem_append_left hb'] using h b hb'
    · exact absurd rfl hab
end GreedyNetHelpers
section PrunedTree
variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- A geometrically `ε_T`-pruned explicit Euler `M`-ary tree up to horizon `n_t` rooted at `x`. -/
structure PrunedEulerTree {M : ℕ} (f : E → U → ℝ → E) (ctrl : Fin M → U)
    (x : E) (t₀ dt : ℝ) (n_t : ℕ) (ε_T : ℝ) where
  /-- Number of retained tree nodes at time level `n`. -/
  cardLevel : ℕ → ℕ
  /-- Every level contains at least one retained node. -/
  one_le_cardLevel : ∀ n, 1 ≤ cardLevel n
  /-- Spatial state of the `i`-th retained node at level `n`. -/
  nodeAt : (n : ℕ) → Fin (cardLevel n) → E
  /-- Level `0` consists of a single root node. -/
  cardLevel_zero : cardLevel 0 = 1
  /-- Every root-level index maps to the initial state `x`. -/
  nodeAt_root : ∀ i : Fin (cardLevel 0), nodeAt 0 i = x
  /-- Directed child transition index at level `n` under discrete control `j : Fin M`. -/
  childIdx : (n : ℕ) → Fin (cardLevel n) → Fin M → Fin (cardLevel (n + 1))
  /-- Geometric `ε_T`-pruning bound for every transition from level `n < n_t`. -/
  norm_nodeAt_childIdx_sub_le : ∀ {n : ℕ}, n < n_t → ∀ (i : Fin (cardLevel n)) (j : Fin M),
    ‖nodeAt (n + 1) (childIdx n i j) -
        eulerStep f dt (nodeAt n i) (ctrl j) (uniformGridTime t₀ dt n)‖ ≤ ε_T
section TreeProps
variable {M : ℕ} {f : E → U → ℝ → E} {ctrl : Fin M → U} {x : E} {t₀ dt : ℝ} {n_t : ℕ} {ε_T : ℝ}
/-- Every level of a `PrunedEulerTree` has positive cardinality (`NeZero`). -/
instance instNeZeroCardLevel (tree : PrunedEulerTree f ctrl x t₀ dt n_t ε_T) (n : ℕ) :
    NeZero (tree.cardLevel n) := ⟨Nat.one_le_iff_ne_zero.mp (tree.one_le_cardLevel n)⟩

@[simp, grind =] theorem nodeAt_zero_zero (tree : PrunedEulerTree f ctrl x t₀ dt n_t ε_T) :
    tree.nodeAt 0 0 = x := tree.nodeAt_root 0

/-- Total retained node count `∑_{n=0}^{n_t} tree.cardLevel n` up to horizon `n_t`. -/
def PrunedEulerTree.totalNodes (tree : PrunedEulerTree f ctrl x t₀ dt n_t ε_T) : ℕ :=
  ∑ n ∈ Finset.range (n_t + 1), tree.cardLevel n

theorem PrunedEulerTree.totalNodes_def (tree : PrunedEulerTree f ctrl x t₀ dt n_t ε_T) :
    tree.totalNodes = ∑ n ∈ Finset.range (n_t + 1), tree.cardLevel n := by rfl

private lemma one_le_totalNodes (tree : PrunedEulerTree f ctrl x t₀ dt n_t ε_T) :
    1 ≤ tree.totalNodes := (tree.one_le_cardLevel 0).trans
  (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.zero_lt_succ n_t)))
end TreeProps
private noncomputable def greedyLevelNodes {M : ℕ} (f : E → U → ℝ → E) (ctrl : Fin M → U)
    (x : E) (t₀ dt ε_T : ℝ) : ℕ → List E
  | 0 => [x]
  | n + 1 => greedyPruneList ε_T ((greedyLevelNodes f ctrl x t₀ dt ε_T n).flatMap fun z ↦
      (List.finRange M).map fun j ↦ eulerStep f dt z (ctrl j) (uniformGridTime t₀ dt n))

private lemma exists_child_greedy {M : ℕ} (f : E → U → ℝ → E) (ctrl : Fin M → U)
    (x : E) (t₀ dt : ℝ) {ε_T : ℝ} (hε : 0 ≤ ε_T) (n : ℕ)
    (i : Fin (greedyLevelNodes f ctrl x t₀ dt ε_T n).length) (j : Fin M) :
    ∃ c : Fin (greedyLevelNodes f ctrl x t₀ dt ε_T (n + 1)).length,
      ‖(greedyLevelNodes f ctrl x t₀ dt ε_T (n + 1))[c.val] - eulerStep f dt
        (greedyLevelNodes f ctrl x t₀ dt ε_T n)[i.val] (ctrl j) (uniformGridTime t₀ dt n)‖ ≤
          ε_T := by
  have hmem : eulerStep f dt (greedyLevelNodes f ctrl x t₀ dt ε_T n)[i.val] (ctrl j)
      (uniformGridTime t₀ dt n) ∈ (greedyLevelNodes f ctrl x t₀ dt ε_T n).flatMap fun w ↦
        (List.finRange M).map fun a ↦ eulerStep f dt w (ctrl a) (uniformGridTime t₀ dt n) :=
    List.mem_flatMap.mpr ⟨_, List.getElem_mem i.isLt, List.mem_map.mpr ⟨j, List.mem_finRange j,
      rfl⟩⟩
  obtain ⟨k, hk, hn⟩ := exists_lt_norm_sub_le_foldl hε _ [] hmem; exact ⟨⟨k, hk⟩, hn⟩

/-- Canonical constructive greedy `ε_T`-net pruned Euler tree builder for any `0 ≤ ε_T`. -/
noncomputable def buildGreedyPrunedTree {M : ℕ} [NeZero M] (f : E → U → ℝ → E)
    (ctrl : Fin M → U) (x : E) (t₀ dt : ℝ) (n_t : ℕ) {ε_T : ℝ} (hε : 0 ≤ ε_T) :
    PrunedEulerTree f ctrl x t₀ dt n_t ε_T where
  cardLevel n := (greedyLevelNodes f ctrl x t₀ dt ε_T n).length
  one_le_cardLevel n := by
    induction n with
    | zero => simp [greedyLevelNodes]
    | succ n ih =>
      exact Nat.zero_lt_of_lt (exists_child_greedy f ctrl x t₀ dt hε n ⟨0, ih⟩ 0).choose.isLt
  nodeAt n i := (greedyLevelNodes f ctrl x t₀ dt ε_T n)[i.val]
  cardLevel_zero := rfl
  nodeAt_root i := by have hi : i.val = 0 := Nat.lt_one_iff.mp i.isLt; simp [greedyLevelNodes, hi]
  childIdx n i j := (exists_child_greedy f ctrl x t₀ dt hε n i j).choose
  norm_nodeAt_childIdx_sub_le _ i j := (exists_child_greedy f ctrl x t₀ dt hε _ i j).choose_spec

/-- Total node count of `buildGreedyPrunedTree` never exceeds `fullTreeCard M n_t`. -/
theorem totalNodes_buildGreedyPrunedTree_le {M : ℕ} [NeZero M] (f : E → U → ℝ → E)
    (ctrl : Fin M → U) (x : E) (t₀ dt : ℝ) (n_t : ℕ) {ε_T : ℝ} (hε : 0 ≤ ε_T) :
    (buildGreedyPrunedTree f ctrl x t₀ dt n_t hε).totalNodes ≤ fullTreeCard M n_t := by
  have hle : ∀ n, (greedyLevelNodes f ctrl x t₀ dt ε_T n).length ≤ M ^ n := fun n ↦ by
    induction n with
    | zero => simp [greedyLevelNodes]
    | succ n ih =>
      have h1 := foldl_greedyInsert_length_le ε_T ((greedyLevelNodes f ctrl x t₀ dt ε_T n).flatMap
        fun z ↦ (List.finRange M).map fun j ↦ eulerStep f dt z (ctrl j)
          (uniformGridTime t₀ dt n)) []
      simp only [List.length_nil, zero_add, List.length_flatMap, List.map_const', List.length_map,
        List.length_finRange, List.sum_replicate, smul_eq_mul] at h1
      exact h1.trans (by rw [pow_succ]; exact Nat.mul_le_mul_right M ih)
  exact Finset.sum_le_sum fun n _ ↦ hle n

/-- Distinct retained nodes at each level of `buildGreedyPrunedTree` have distance `> ε_T`. -/
theorem pairwise_sep_buildGreedyPrunedTree {M : ℕ} [NeZero M] (f : E → U → ℝ → E)
    (ctrl : Fin M → U) (x : E) (t₀ dt : ℝ) (n_t : ℕ) {ε_T : ℝ} (hε : 0 ≤ ε_T) (n : ℕ)
    {i₁ i₂ : Fin ((buildGreedyPrunedTree f ctrl x t₀ dt n_t hε).cardLevel n)} (hne : i₁ ≠ i₂) :
    ε_T < ‖(buildGreedyPrunedTree f ctrl x t₀ dt n_t hε).nodeAt n i₁ -
        (buildGreedyPrunedTree f ctrl x t₀ dt n_t hε).nodeAt n i₂‖ := by
  have hval : i₁.val ≠ i₂.val := fun h ↦ hne (Fin.ext h); cases n with
  | zero => exact absurd ((Nat.lt_one_iff.mp i₁.isLt).trans (Nat.lt_one_iff.mp i₂.isLt).symm) hval
  | succ n => exact pairwise_sep_greedyPruneList ε_T _ i₁.val i₂.val i₁.isLt i₂.isLt hval

/-- Pruning ratio `fullTreeCard M n_t / prunedCard` measuring tree compression. -/
noncomputable def pruningRatio (M n_t prunedCard : ℕ) : ℝ := (fullTreeCard M n_t : ℝ) / prunedCard

theorem pruningRatio_def (M n_t prunedCard : ℕ) :
    pruningRatio M n_t prunedCard = (fullTreeCard M n_t : ℝ) / prunedCard := by rfl

/-- Closed-form geometric formula `(((M ^ (n_t + 1) - 1) / (M - 1)) / prunedCard)` for `1 < M`. -/
theorem pruningRatio_eq_geom {M : ℕ} (hM : 1 < M) (n_t prunedCard : ℕ) :
    pruningRatio M n_t prunedCard =
      (((M : ℝ) ^ (n_t + 1) - 1) / ((M : ℝ) - 1)) / (prunedCard : ℝ) := by
  rw [pruningRatio_def, cast_fullTreeCard_eq hM]

/-- Whenever `1 ≤ prunedCard ≤ fullTreeCard M n_t`, the pruning ratio is at least `1`. -/
theorem one_le_pruningRatio {M n_t prunedCard : ℕ} (hpos : 1 ≤ prunedCard)
    (hle : prunedCard ≤ fullTreeCard M n_t) : 1 ≤ pruningRatio M n_t prunedCard := by
  rw [pruningRatio_def, one_le_div (Nat.cast_pos.mpr hpos)]; exact Nat.cast_le.mpr hle

/-- Strict pruning gain (`1 < pruningRatio`) whenever `1 ≤ prunedCard < fullTreeCard M n_t`. -/
theorem one_lt_pruningRatio {M n_t prunedCard : ℕ} (hpos : 1 ≤ prunedCard)
    (hlt : prunedCard < fullTreeCard M n_t) : 1 < pruningRatio M n_t prunedCard := by
  rw [pruningRatio_def, one_lt_div (Nat.cast_pos.mpr hpos)]; exact Nat.cast_lt.mpr hlt
section PrunedDP
variable {M : ℕ} [NeZero M] {f : E → U → ℝ → E} {ctrl : Fin M → U} {x : E}
  {t₀ dt : ℝ} {n_t : ℕ} {ε_T : ℝ}
/-- Backward dynamic programming value recursion on a `PrunedEulerTree`. -/
noncomputable def prunedTreeValue (L : E → U → ℝ → ℝ) (g : E → ℝ) (lam : ℝ)
    (tree : PrunedEulerTree f ctrl x t₀ dt n_t ε_T) (k : ℕ) (i : Fin (tree.cardLevel k)) : ℝ :=
  if k < n_t then Finset.univ.inf' Finset.univ_nonempty fun j : Fin M ↦
      dt * L (tree.nodeAt k i) (ctrl j) (uniformGridTime t₀ dt k) +
        Real.exp (-lam * dt) * prunedTreeValue L g lam tree (k + 1) (tree.childIdx k i j)
  else g (tree.nodeAt k i)
termination_by n_t - k

@[simp, grind =] theorem prunedTreeValue_self (L : E → U → ℝ → ℝ) (g : E → ℝ) (lam : ℝ)
    (tree : PrunedEulerTree f ctrl x t₀ dt n_t ε_T) (i : Fin (tree.cardLevel n_t)) :
    prunedTreeValue L g lam tree n_t i = g (tree.nodeAt n_t i) := by rw [prunedTreeValue]; simp

private lemma prunedTreeValue_of_lt (L : E → U → ℝ → ℝ) (g : E → ℝ) (lam : ℝ)
    (tree : PrunedEulerTree f ctrl x t₀ dt n_t ε_T) {k : ℕ} (hk : k < n_t)
    (i : Fin (tree.cardLevel k)) :
    prunedTreeValue L g lam tree k i = Finset.univ.inf' Finset.univ_nonempty fun j : Fin M ↦
      dt * L (tree.nodeAt k i) (ctrl j) (uniformGridTime t₀ dt k) +
        Real.exp (-lam * dt) * prunedTreeValue L g lam tree (k + 1) (tree.childIdx k i j) := by
  rw [prunedTreeValue]; simp [hk]

/-- Greedy control sequence reconstructed from root `(0, 0)` on a `PrunedEulerTree`. -/
noncomputable def prunedGreedyControl (L : E → U → ℝ → ℝ) (g : E → ℝ) (lam : ℝ)
    (tree : PrunedEulerTree f ctrl x t₀ dt n_t ε_T) (k : ℕ) : Fin M :=
  let act (m : ℕ) (idx : Fin (tree.cardLevel m)) : Fin M :=
    (Finset.exists_mem_eq_inf' Finset.univ_nonempty fun j : Fin M ↦
      dt * L (tree.nodeAt m idx) (ctrl j) (uniformGridTime t₀ dt m) +
        Real.exp (-lam * dt) * prunedTreeValue L g lam tree (m + 1) (tree.childIdx m idx j)).choose
  let nodeSeq : (m : ℕ) → Fin (tree.cardLevel m) :=
    Nat.rec 0 fun m idx ↦ tree.childIdx m idx (act m idx)
  act k (nodeSeq k)
section PrunedErrorBounds
variable {L : E → U → ℝ → ℝ} {g : E → ℝ} {lam L_f L_L L_g : ℝ}
  (tree : PrunedEulerTree f ctrl x t₀ dt n_t ε_T) (hlam : 0 ≤ lam)
  (hLf : 0 ≤ L_f) (hLL : 0 ≤ L_L) (hLg : 0 ≤ L_g)
  (hf : ∀ x₁ x₂ a s, ‖f x₁ a s - f x₂ a s‖ ≤ L_f * ‖x₁ - x₂‖)
  (hL : ∀ x₁ x₂ a s, |L x₁ a s - L x₂ a s| ≤ L_L * ‖x₁ - x₂‖)
  (hg : ∀ x₁ x₂, |g x₁ - g x₂| ≤ L_g * ‖x₁ - x₂‖)
include hlam hLf hLL hLg hf hL hg
/-- Quantitative backward error bound between `prunedTreeValue` and `slBellmanValue` across every
level `k ≤ n_t` and retained node `i`. -/
theorem abs_prunedTreeValue_sub_slBellmanValue_le (hdt : 0 ≤ dt) (hε : 0 ≤ ε_T) {k : ℕ}
    (hk : k ≤ n_t) (i : Fin (tree.cardLevel k)) :
    |prunedTreeValue L g lam tree k i - slBellmanValue f L g ctrl lam t₀ dt n_t k
        (tree.nodeAt k i)| ≤ ∑ m ∈ Finset.Ico k n_t, slLipConst L_f L_L L_g lam dt
          (n_t - (m + 1)) * ε_T := by
  revert i; apply nat_backward_induction hk (by simp); intro m hlt ih i
  have hIco : Finset.Ico m n_t = insert m (Finset.Ico (m + 1) n_t) := by
    ext r; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [prunedTreeValue_of_lt L g lam tree hlt i, slBellmanValue_of_lt hlt, slBellmanStep_def,
    hIco, Finset.sum_insert (by simp)]
  refine abs_inf'_sub_inf'_le Finset.univ_nonempty _ _ fun j _ ↦ ?_
  let c := tree.childIdx m i j
  let y := eulerStep f dt (tree.nodeAt m i) (ctrl j) (uniformGridTime t₀ dt m)
  have hcancel : (dt * L (tree.nodeAt m i) (ctrl j) (uniformGridTime t₀ dt m) +
        Real.exp (-lam * dt) * prunedTreeValue L g lam tree (m + 1) c) -
      (dt * L (tree.nodeAt m i) (ctrl j) (uniformGridTime t₀ dt m) +
        Real.exp (-lam * dt) * slBellmanValue f L g ctrl lam t₀ dt n_t (m + 1) y) =
      Real.exp (-lam * dt) * ((prunedTreeValue L g lam tree (m + 1) c -
          slBellmanValue f L g ctrl lam t₀ dt n_t (m + 1) (tree.nodeAt (m + 1) c)) +
        (slBellmanValue f L g ctrl lam t₀ dt n_t (m + 1) (tree.nodeAt (m + 1) c) -
          slBellmanValue f L g ctrl lam t₀ dt n_t (m + 1) y)) := by ring
  have hlip := (abs_slBellmanValue_sub_le_slLipConst ctrl hLf hLL hLg hf hL hg lam t₀ hdt hlt
    (tree.nodeAt (m + 1) c) y).trans (mul_le_mul_of_nonneg_left
      (tree.norm_nodeAt_childIdx_sub_le hlt i j) (slLipConst_nonneg hLf hLL hLg lam hdt _))
  have hexp1 : Real.exp (-lam * dt) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hsum_nn := add_nonneg (mul_nonneg (slLipConst_nonneg hLf hLL hLg lam hdt (n_t - (m + 1))) hε)
    (Finset.sum_nonneg (s := Finset.Ico (m + 1) n_t) fun r _ ↦
      mul_nonneg (slLipConst_nonneg hLf hLL hLg lam hdt (n_t - (r + 1))) hε)
  rw [hcancel, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by linarith [ih c]))
    (Real.exp_nonneg _)).trans (mul_le_of_le_one_left hsum_nn hexp1)

/-- Root-level pruning error bound `K_lip * n_t * ε_T` on `[t₀, T]` (`1 ≤ n_t`, `t₀ ≤ T`). -/
theorem abs_prunedTreeValue_root_sub_le {T : ℝ} (ht : t₀ ≤ T) (hn : 1 ≤ n_t)
    (hdt : dt = uniformTimeStep t₀ T n_t) :
    |prunedTreeValue L g lam tree 0 0 - slBellmanValue f L g ctrl lam t₀ dt n_t 0 x| ≤
      slUniformLipBound L_f L_L L_g t₀ T * (n_t : ℝ) * ε_T := by
  have hε : 0 ≤ ε_T := (norm_nonneg _).trans (tree.norm_nodeAt_childIdx_sub_le hn 0 (0 : Fin M))
  have hbase := abs_prunedTreeValue_sub_slBellmanValue_le tree hlam hLf hLL hLg hf hL hg
    (hdt ▸ uniformTimeStep_nonneg ht n_t) hε (Nat.zero_le n_t) 0
  rw [nodeAt_zero_zero] at hbase
  refine hbase.trans ((Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_right
    (slLipConst_le_slUniformLipBound hLf hLL hLg hlam ht hn (Nat.sub_le _ _) hdt) hε).trans_eq ?_)
  simp only [Nat.Ico_zero_eq_range, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- Root-level pruning error bound `K_lip * ((T - t₀) / dt) * ε_T` when `t₀ < T`. -/
theorem abs_prunedTreeValue_root_sub_le_div_dt {T : ℝ} (ht : t₀ < T) (hn : 1 ≤ n_t)
    (hdt : dt = uniformTimeStep t₀ T n_t) :
    |prunedTreeValue L g lam tree 0 0 - slBellmanValue f L g ctrl lam t₀ dt n_t 0 x| ≤
      slUniformLipBound L_f L_L L_g t₀ T * ((T - t₀) / dt) * ε_T := by
  have hnt : (n_t : ℝ) = (T - t₀) / dt := eq_div_of_mul_eq
    (ne_of_gt (hdt ▸ uniformTimeStep_pos ht hn)) (hdt ▸ mul_uniformTimeStep_cancel t₀ T hn)
  rw [← hnt]; exact abs_prunedTreeValue_root_sub_le tree hlam hLf hLL hLg hf hL hg ht.le hn hdt

/-- First-order `O(dt)` pruning error corollary under quadratic threshold `ε_T ≤ c * dt ^ 2`. -/
theorem abs_prunedTreeValue_root_sub_le_linear_dt {T c : ℝ} (ht : t₀ < T) (hn : 1 ≤ n_t)
    (hdt : dt = uniformTimeStep t₀ T n_t) (hε_quad : ε_T ≤ c * dt ^ 2) :
    |prunedTreeValue L g lam tree 0 0 - slBellmanValue f L g ctrl lam t₀ dt n_t 0 x| ≤
      slUniformLipBound L_f L_L L_g t₀ T * (T - t₀) * c * dt := by
  have hT := sub_nonneg.mpr ht.le
  have hK : 0 ≤ slUniformLipBound L_f L_L L_g t₀ T := by rw [slUniformLipBound_def]; positivity
  have hnt_dt : (n_t : ℝ) * dt = T - t₀ := hdt ▸ mul_uniformTimeStep_cancel t₀ T hn
  refine (abs_prunedTreeValue_root_sub_le tree hlam hLf hLL hLg hf hL hg ht.le hn hdt).trans ?_
  exact (mul_le_mul_of_nonneg_left hε_quad (mul_nonneg hK (Nat.cast_nonneg n_t))).trans_eq
    (by calc slUniformLipBound L_f L_L L_g t₀ T * (n_t : ℝ) * (c * dt ^ 2)
        _ = slUniformLipBound L_f L_L L_g t₀ T * ((n_t : ℝ) * dt) * c * dt := by ring
        _ = slUniformLipBound L_f L_L L_g t₀ T * (T - t₀) * c * dt := by rw [hnt_dt])
end PrunedErrorBounds
end PrunedDP
end PrunedTree
/-! ### Section 4: Concrete Non-Degenerate Planar Witnesses -/
/-- Three-element planar discrete control family on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def witnessCtrl2D : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => 0
  | 1 => (1 / 4 : ℝ) • EuclideanSpace.single 0 1
  | 2 => (2 : ℝ) • EuclideanSpace.single 1 1

/-- Planar linear-damping controlled vector field `f(x, a, t) = -x + a`. -/
def witnessDyn2D (x a : EuclideanSpace ℝ (Fin 2)) (_t : ℝ) : EuclideanSpace ℝ (Fin 2) := -x + a

/-- Concrete `M = 3`, `n_t = 2` greedily pruned Euler tree on `EuclideanSpace ℝ (Fin 2)` with
`t₀ = 0`, `T = 2`, `dt = 1`, and threshold `ε_T = 1 / 2`. -/
noncomputable def witnessPrunedTree2D :
    PrunedEulerTree witnessDyn2D witnessCtrl2D 0 0 (uniformTimeStep 0 2 2) 2 (1 / 2) :=
  buildGreedyPrunedTree witnessDyn2D witnessCtrl2D 0 0 (uniformTimeStep 0 2 2) 2 (by norm_num)

private lemma norm_euclidean_single_one (i : Fin 2) :
    ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1 := by simp

/-- `witnessPrunedTree2D` achieves strict geometric node compression (`1 < pruningRatio`). -/
theorem one_lt_pruningRatio_witnessPrunedTree2D :
    1 < pruningRatio 3 2 witnessPrunedTree2D.totalNodes := by
  have hc1 : (greedyLevelNodes witnessDyn2D witnessCtrl2D 0 0 (uniformTimeStep 0 2 2)
      (1 / 2) 1).length = 2 := by
    have hdt : uniformTimeStep 0 2 2 = 1 := by rw [uniformTimeStep_def]; norm_num
    rw [hdt]; have hfr : List.finRange 3 = [0, 1, 2] := rfl
    simp only [greedyLevelNodes, hfr, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.map_cons, List.map_nil, eulerStep, witnessDyn2D, witnessCtrl2D, neg_zero, zero_add,
      one_smul, greedyPruneList, List.foldl_cons, List.foldl_nil]
    have h0 : greedyInsert (1 / 2) [] (0 : EuclideanSpace ℝ (Fin 2)) = [0] := by
      unfold greedyInsert; simp
    have h1 : greedyInsert (1 / 2) [(0 : EuclideanSpace ℝ (Fin 2))]
        ((1 / 4 : ℝ) • EuclideanSpace.single 0 1) = [0] := by
      unfold greedyInsert; split_ifs with h; · rfl
      exfalso; apply h; refine ⟨0, Nat.zero_lt_one, ?_⟩
      simp only [List.getElem_cons_zero, zero_sub, norm_neg, norm_smul,
        norm_euclidean_single_one, mul_one, Real.norm_eq_abs]; norm_num
    have h2 : greedyInsert (1 / 2) [(0 : EuclideanSpace ℝ (Fin 2))]
        ((2 : ℝ) • EuclideanSpace.single 1 1) = [0, (2 : ℝ) • EuclideanSpace.single 1 1] := by
      unfold greedyInsert; split_ifs with h
      · exfalso; obtain ⟨k, hk, hle⟩ := h; obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
        simp only [List.getElem_cons_zero, zero_sub, norm_neg, norm_smul,
          norm_euclidean_single_one, mul_one, Real.norm_eq_abs] at hle; norm_num at hle
      · rfl
    rw [h0, h1, h2]; rfl
  refine one_lt_pruningRatio (one_le_totalNodes _) ?_
  have h := foldl_greedyInsert_length_le (1 / 2) ((greedyLevelNodes witnessDyn2D witnessCtrl2D 0 0
    (uniformTimeStep 0 2 2) (1 / 2) 1).flatMap fun z ↦ (List.finRange 3).map fun j ↦
      eulerStep witnessDyn2D (uniformTimeStep 0 2 2) z (witnessCtrl2D j)
        (uniformGridTime 0 (uniformTimeStep 0 2 2) 1)) []
  simp only [List.length_nil, zero_add, List.length_flatMap, List.map_const', List.length_map,
    List.length_finRange, List.sum_replicate, smul_eq_mul] at h
  have h2 : witnessPrunedTree2D.cardLevel 2 ≤ 6 := h.trans (by omega)
  have hc1' : witnessPrunedTree2D.cardLevel 1 = 2 := hc1
  have htot : witnessPrunedTree2D.totalNodes = witnessPrunedTree2D.cardLevel 0 +
      witnessPrunedTree2D.cardLevel 1 + witnessPrunedTree2D.cardLevel 2 := by
    simp [PrunedEulerTree.totalNodes, Finset.sum_range_succ]
  have hfull : fullTreeCard 3 2 = 13 := by decide
  rw [htot, witnessPrunedTree2D.cardLevel_zero, hc1', hfull]; omega

/-- Planar sharpness witness tree with linear threshold `ε_T = c * dt`, accumulating `c * dt`
drift per step across `n_t` steps under zero dynamics. -/
noncomputable def linearThresholdWitnessTree (T c : ℝ) (n_t : ℕ) (hT : 0 ≤ T) (hc : 0 ≤ c) :
    PrunedEulerTree (fun _x _a _t ↦ (0 : EuclideanSpace ℝ (Fin 2))) witnessCtrl2D 0 0
      (uniformTimeStep 0 T n_t) n_t (c * uniformTimeStep 0 T n_t) where
  cardLevel _ := 1; one_le_cardLevel _ := le_rfl; cardLevel_zero := rfl; childIdx _ _ _ := 0
  nodeAt n _ := ((n : ℝ) * (c * uniformTimeStep 0 T n_t)) • EuclideanSpace.single 0 1
  nodeAt_root _ := by simp
  norm_nodeAt_childIdx_sub_le {n} _ _ j := by
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let dt := uniformTimeStep 0 T n_t
    have hcd : 0 ≤ c * dt := mul_nonneg hc (uniformTimeStep_nonneg hT n_t)
    have hdiff : (((n + 1 : ℕ) : ℝ) * (c * dt)) • e₀ - eulerStep
        (fun _ _ _ ↦ (0 : EuclideanSpace ℝ (Fin 2))) dt (((n : ℝ) * (c * dt)) • e₀)
        (witnessCtrl2D j) (uniformGridTime 0 dt n) = (c * dt) • e₀ := by
      simp only [eulerStep, smul_zero, add_zero, Nat.cast_add, Nat.cast_one, ← sub_smul]
      congr 1; ring
    rw [hdiff, norm_smul, norm_euclidean_single_one, mul_one, Real.norm_of_nonneg hcd]

/-- Sharpness dichotomy: over the same `1`-Lipschitz planar problem on `[0, T]` (`1 ≤ n_t`),
linear threshold `ε_T = c * dt` can incur constant error `c * T > 0`, whereas every quadratic
threshold `ε_T ≤ c * dt ^ 2` achieves `O(dt)` error `≤ T * c * dt`. -/
theorem quadratic_vs_linear_threshold_sharpness {T c : ℝ} {n_t : ℕ}
    (hT : 0 < T) (hc : 0 < c) (hn : 1 ≤ n_t) :
    let dt := uniformTimeStep 0 T n_t; let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ z 0
    (|prunedTreeValue (fun _ _ _ ↦ 0) g 0 (linearThresholdWitnessTree T c n_t hT.le hc.le) 0 0 -
        slBellmanValue (fun _ _ _ ↦ (0 : EuclideanSpace ℝ (Fin 2))) (fun _ _ _ ↦ 0) g
          witnessCtrl2D 0 0 dt n_t 0 0| = c * T) ∧
    ∀ {ε_T : ℝ}, ε_T ≤ c * dt ^ 2 → ∀ (tree : PrunedEulerTree
      (fun _ _ _ ↦ (0 : EuclideanSpace ℝ (Fin 2))) witnessCtrl2D 0 0 dt n_t ε_T),
      |prunedTreeValue (fun _ _ _ ↦ 0) g 0 tree 0 0 - slBellmanValue
        (fun _ _ _ ↦ (0 : EuclideanSpace ℝ (Fin 2))) (fun _ _ _ ↦ 0) g witnessCtrl2D 0 0 dt n_t
        0 0| ≤ T * c * dt := by
  intro dt g; let tree₀ := linearThresholdWitnessTree T c n_t hT.le hc.le
  refine ⟨?_, fun hε tree ↦ ?_⟩
  · have hsl : ∀ k ≤ n_t, ∀ z : EuclideanSpace ℝ (Fin 2), slBellmanValue
        (fun _ _ _ ↦ (0 : EuclideanSpace ℝ (Fin 2))) (fun _ _ _ ↦ 0) g witnessCtrl2D 0 0 dt n_t k
        z = z 0 := by
      intro k hk; apply nat_backward_induction hk (fun z ↦ by simp [g])
      intro m hlt ih z; rw [slBellmanValue_of_lt hlt, slBellmanStep_def]; simp [eulerStep, ih]
    have hpr : ∀ k ≤ n_t, ∀ i : Fin (tree₀.cardLevel k),
        prunedTreeValue (fun _ _ _ ↦ 0) g 0 tree₀ k i = c * T := by
      intro k hk; apply nat_backward_induction hk
      · intro i; rw [prunedTreeValue_self]
        have hval : g (tree₀.nodeAt n_t i) = (n_t : ℝ) * (c * dt) := by
          simp [g, tree₀, linearThresholdWitnessTree, dt]
        rw [hval, show (n_t : ℝ) * (c * dt) = c * ((n_t : ℝ) * dt) by ring,
          mul_uniformTimeStep_cancel 0 T hn, sub_zero]
      · intro m hlt ih i; rw [prunedTreeValue_of_lt _ _ _ _ hlt]; simp [ih]
    rw [hpr 0 (Nat.zero_le n_t) 0, hsl 0 (Nat.zero_le n_t) 0]; simp [abs_of_pos (mul_pos hc hT)]
  · have hg : ∀ x₁ x₂ : EuclideanSpace ℝ (Fin 2), |g x₁ - g x₂| ≤ 1 * ‖x₁ - x₂‖ :=
      fun x₁ x₂ ↦ by simpa [g] using PiLp.norm_apply_le (x₁ - x₂) 0
    have h := abs_prunedTreeValue_root_sub_le_linear_dt
      (L := fun _ _ _ ↦ (0 : ℝ)) (L_f := 0) (L_L := 0) (L_g := 1) tree le_rfl le_rfl le_rfl
      zero_le_one (fun _ _ _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp) hg hT hn rfl hε
    have hK : slUniformLipBound 0 0 1 0 T = 1 := by simp [slUniformLipBound]
    simpa [hK] using h
end OptimalControl
