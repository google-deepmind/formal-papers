/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.StochasticApproximation.StepSize

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Monotone Approximate Dynamic Programming Projection and Adaptive Stepsize Schedules

Pointwise monotonicity projection operator $\Pi_M(V, s_0, z)$ on partially ordered state spaces
(Jiang and Powell, 2015), non-expansiveness and $\ell_p$ best-approximation optimality, harmonic
and George–Powell Search-Then-Converge (STC) stepsize schedules, and exact Robbins–Monro
characterizations via `ProbabilityTheory.IsRobbinsMonroStepSize`, all verified under standard Lean
axioms.

## Main definitions

- `ProbabilityTheory.monotoneProj`: Jiang–Powell pointwise monotonicity projection operator
  $\Pi_M(V, s_0, z)$ on any partially ordered type `(S, ≤)`.
- `ProbabilityTheory.IsMonotoneProjTargetSet`: constraint set
  $\mathcal{K}(s_0, z) = \{W : S \to \mathbb{R} \mid \mathrm{Monotone}\,W \land W(s_0) = z\}$.
- `ProbabilityTheory.harmonicStepSize`: harmonic stepsize schedule $w / (w + n - 1)$.
- `ProbabilityTheory.stcStepSize`: George–Powell Search-Then-Converge (STC) stepsize schedule.

## Main results

- `ProbabilityTheory.monotoneProj_self`, `ProbabilityTheory.monotoneProj_idem`,
  `ProbabilityTheory.monotoneProj_eq_self_of_monotone`,
  `ProbabilityTheory.monotone_monotoneProj`: point evaluation, idempotence, fixed-point property on
  monotone functions, and exact preservation of partial-order monotonicity.
- `ProbabilityTheory.abs_monotoneProj_sub_le`,
  `ProbabilityTheory.abs_monotoneProj_sub_smoothed_le`,
  `ProbabilityTheory.norm_monotoneProj_sub_le`: pointwise, smoothed-update, and supremum-norm
  non-expansiveness toward any monotone target $V^*$.
- `ProbabilityTheory.abs_monotoneProj_sub_self_le`,
  `ProbabilityTheory.sum_rpow_abs_monotoneProj_sub_le`,
  `ProbabilityTheory.iterated_monotoneProj_error_le`: pointwise and $\ell_p$ best-approximation
  optimality over $\mathcal{K}(s_0, z)$ and iterated Monotone-ADP stability bounds.
- `ProbabilityTheory.exists_not_nonexpansive_monotoneProj_nonmonotone_target`: `Fin 2` sharpness
  counterexample showing monotonicity of the target $V^*$ is necessary for non-expansiveness.
- `ProbabilityTheory.isRobbinsMonroStepSize_harmonicStepSize`,
  `ProbabilityTheory.tsum_harmonicStepSize_sq_le`,
  `ProbabilityTheory.stcStepSize_power_bounds`,
  `ProbabilityTheory.isRobbinsMonroStepSize_stcStepSize_iff`,
  `ProbabilityTheory.tsum_stcStepSize_sq_le`: monotonicity, power-law envelopes, exact
  Robbins–Monro characterizations, and quantitative $\ell_2$ bounds for harmonic and STC schedules.

## Implementation notes

The stepsize definitions `harmonicStepSize` and `stcStepSize` are totalized at `n = 0` (returning
`1` for `w ≠ 0` and `α₀`, respectively); all monotonicity, envelope, and Robbins–Monro theorems
explicitly restrict to positive parameters and indices `n ≥ 1` (or shifted `k + 1`).

## References

- D. R. Jiang and W. B. Powell, *An Approximate Dynamic Programming Algorithm for Monotone Value
  Functions*, Operations Research 63(6) (2015), 1489–1511, doi:10.1287/opre.2015.1425.
- A. P. George and W. B. Powell, *Adaptive stepsizes for recursive estimation with applications in
  approximate dynamic programming*, Machine Learning 65(1) (2006), 167–198,
  doi:10.1007/s10994-006-8365-9.
- M. L. Puterman, *Markov Decision Processes: Discrete Stochastic Dynamic Programming*,
  John Wiley & Sons, 1994, doi:10.1002/9780470316887.
- D. M. Topkis, *Minimizing a Submodular Function on a Lattice*, Operations Research 26(2) (1978),
  305–321, doi:10.1287/opre.26.2.305.
- R. E. Bellman and S. E. Dreyfus, *Applied Dynamic Programming*, Princeton University Press, 1962,
  doi:10.1515/9781400874651.
* Amin Asadi, Sarah Nurre Pinkley, *A Monotone Approximate Dynamic Programming Approach for the
  Stochastic Scheduling, Allocation, and Inventory Replenishment Problem: Applications to Drone
  and Electric Vehicle Battery Swap Stations*, arXiv:2105.07026 (2021) (source licensed under CC
  BY 4.0).

## Tags

Markov decision process, approximate dynamic programming, monotone projection, stepsize schedule,
Robbins–Monro, Search-Then-Converge
-/

public section

noncomputable section

open scoped BigOperators

namespace ProbabilityTheory

/-! ### Jiang–Powell Monotonicity Projection Operator -/

section MonotoneProjection

variable {S : Type*}

/-- Jiang–Powell pointwise monotonicity projection operator $\Pi_M(V, s_0, z)$ on a partially
ordered space $(S, \le)$. -/
@[expose] def monotoneProj [PartialOrder S] (V : S → ℝ) (s₀ : S) (z : ℝ) (s : S) : ℝ :=
  have := Classical.propDecidable
  if s = s₀ then z
  else if s₀ ≤ s then max z (V s)
  else if s ≤ s₀ then min z (V s)
  else V s

/-- Definitional unfolding of `ProbabilityTheory.monotoneProj`. -/
lemma monotoneProj_def [PartialOrder S] (V : S → ℝ) (s₀ : S) (z : ℝ) (s : S) :
    monotoneProj V s₀ z s =
      have := Classical.propDecidable
      if s = s₀ then z
      else if s₀ ≤ s then max z (V s)
      else if s ≤ s₀ then min z (V s)
      else V s := rfl

/-- Evaluating `monotoneProj V s₀ z` at `s₀` yields `z`. -/
@[simp, grind =]
lemma monotoneProj_self [PartialOrder S] (V : S → ℝ) (s₀ : S) (z : ℝ) :
    monotoneProj V s₀ z s₀ = z := by
  classical
  simp [monotoneProj]

/-- Evaluating `monotoneProj V s₀ z` at `s` strictly above `s₀` yields `max z (V s)`. -/
lemma monotoneProj_of_lt [PartialOrder S] (V : S → ℝ) {s₀ s : S} (h : s₀ < s) (z : ℝ) :
    monotoneProj V s₀ z s = max z (V s) := by
  classical
  simp [monotoneProj, ne_of_gt h, le_of_lt h]

/-- Evaluating `monotoneProj V s₀ z` at `s` strictly below `s₀` yields `min z (V s)`. -/
lemma monotoneProj_lt_of [PartialOrder S] (V : S → ℝ) {s₀ s : S} (h : s < s₀) (z : ℝ) :
    monotoneProj V s₀ z s = min z (V s) := by
  classical
  simp [monotoneProj, ne_of_lt h, not_le_of_gt h, le_of_lt h]

/-- Evaluating `monotoneProj V s₀ z` at `s` incomparable with `s₀` leaves `V s` unchanged. -/
lemma monotoneProj_of_incomp [PartialOrder S] (V : S → ℝ) {s₀ s : S}
    (hne : s ≠ s₀) (h1 : ¬ s₀ ≤ s) (h2 : ¬ s ≤ s₀) (z : ℝ) :
    monotoneProj V s₀ z s = V s := by
  classical
  simp [monotoneProj, hne, h1, h2]

/-- Idempotence of the monotonicity projection operator:
$\Pi_M(\Pi_M(V, s_0, z), s_0, z) = \Pi_M(V, s_0, z)$. -/
@[simp]
lemma monotoneProj_idem [PartialOrder S] (V : S → ℝ) (s₀ : S) (z : ℝ) :
    monotoneProj (monotoneProj V s₀ z) s₀ z = monotoneProj V s₀ z := by
  ext s
  by_cases heq : s = s₀
  · subst heq; simp
  · by_cases hup : s₀ ≤ s
    · have hlt : s₀ < s := lt_of_le_of_ne hup (Ne.symm heq)
      simp [monotoneProj_of_lt _ hlt]
    · by_cases hlo : s ≤ s₀
      · have hlt : s < s₀ := lt_of_le_of_ne hlo heq
        simp [monotoneProj_lt_of _ hlt]
      · simp [monotoneProj_of_incomp _ heq hup hlo]

/-- Any monotone non-decreasing function $V$ is fixed by `monotoneProj V s₀ (V s₀)`. -/
lemma monotoneProj_eq_self_of_monotone [PartialOrder S] {V : S → ℝ} (hV : Monotone V)
    (s₀ : S) : monotoneProj V s₀ (V s₀) = V := by
  ext s
  by_cases heq : s = s₀
  · subst heq; simp
  · by_cases hup : s₀ ≤ s
    · have hlt : s₀ < s := lt_of_le_of_ne hup (Ne.symm heq)
      rw [monotoneProj_of_lt V hlt, max_eq_right (hV hup)]
    · by_cases hlo : s ≤ s₀
      · have hlt : s < s₀ := lt_of_le_of_ne hlo heq
        rw [monotoneProj_lt_of V hlt, min_eq_right (hV hlo)]
      · rw [monotoneProj_of_incomp V heq hup hlo]

/-- Exact preservation of partial-order monotonicity by `monotoneProj`:
$\mathrm{Monotone}\,V \implies \mathrm{Monotone}\,\Pi_M(V, s_0, z)$. -/
theorem monotone_monotoneProj [PartialOrder S] {V : S → ℝ} (hV : Monotone V)
    (s₀ : S) (z : ℝ) : Monotone (monotoneProj V s₀ z) := by
  intro s₁ s₂ h12
  by_cases h1eq : s₁ = s₀
  · subst h1eq
    by_cases h2eq : s₂ = s₁
    · subst h2eq; rfl
    · have hlt : s₁ < s₂ := lt_of_le_of_ne h12 (Ne.symm h2eq)
      rw [monotoneProj_self, monotoneProj_of_lt V hlt]
      exact le_max_left _ _
  · by_cases h1up : s₀ ≤ s₁
    · have h1lt : s₀ < s₁ := lt_of_le_of_ne h1up (Ne.symm h1eq)
      have h2lt : s₀ < s₂ := lt_of_lt_of_le h1lt h12
      rw [monotoneProj_of_lt V h1lt, monotoneProj_of_lt V h2lt]
      exact max_le_max le_rfl (hV h12)
    · by_cases h1lo : s₁ ≤ s₀
      · have h1lt : s₁ < s₀ := lt_of_le_of_ne h1lo h1eq
        rw [monotoneProj_lt_of V h1lt]
        by_cases h2eq : s₂ = s₀
        · subst h2eq
          rw [monotoneProj_self]
          exact min_le_left _ _
        · by_cases h2up : s₀ ≤ s₂
          · have h2lt : s₀ < s₂ := lt_of_le_of_ne h2up (Ne.symm h2eq)
            rw [monotoneProj_of_lt V h2lt]
            exact (min_le_left _ _).trans (le_max_left _ _)
          · by_cases h2lo : s₂ ≤ s₀
            · have h2lt : s₂ < s₀ := lt_of_le_of_ne h2lo h2eq
              rw [monotoneProj_lt_of V h2lt]
              exact min_le_min le_rfl (hV h12)
            · rw [monotoneProj_of_incomp V h2eq h2up h2lo]
              exact (min_le_right _ _).trans (hV h12)
      · rw [monotoneProj_of_incomp V h1eq h1up h1lo]
        by_cases h2eq : s₂ = s₀
        · exact False.elim (h1lo (h12.trans_eq h2eq))
        · by_cases h2up : s₀ ≤ s₂
          · have h2lt : s₀ < s₂ := lt_of_le_of_ne h2up (Ne.symm h2eq)
            rw [monotoneProj_of_lt V h2lt]
            exact (hV h12).trans (le_max_right _ _)
          · have h2lo : ¬ s₂ ≤ s₀ := fun h ↦ h1lo (h12.trans h)
            rw [monotoneProj_of_incomp V h2eq h2up h2lo]
            exact hV h12

/-- Pointwise error non-expansiveness toward any monotone target $V^*$ on a partial order:
$|\Pi_M(V, s_0, z)(s) - V^*(s)| \le \max(|V(s) - V^*(s)|, |z - V^*(s_0)|)$. -/
theorem abs_monotoneProj_sub_le [PartialOrder S] (V : S → ℝ) {VStar : S → ℝ}
    (hStar : Monotone VStar) (s₀ : S) (z : ℝ) (s : S) :
    |monotoneProj V s₀ z s - VStar s| ≤ max |V s - VStar s| |z - VStar s₀| := by
  by_cases heq : s = s₀
  · subst heq
    rw [monotoneProj_self]
    exact le_max_right _ _
  · by_cases hup : s₀ ≤ s
    · have hlt : s₀ < s := lt_of_le_of_ne hup (Ne.symm heq)
      rw [monotoneProj_of_lt V hlt]
      have hVst : VStar s₀ ≤ VStar s := hStar hup
      have h1 : z - VStar s ≤ max |V s - VStar s| |z - VStar s₀| :=
        (sub_le_sub_left hVst z).trans ((le_abs_self _).trans (le_max_right _ _))
      have h2 : V s - VStar s ≤ max |V s - VStar s| |z - VStar s₀| :=
        (le_abs_self _).trans (le_max_left _ _)
      have h3 : -(max |V s - VStar s| |z - VStar s₀|) ≤ V s - VStar s := by
        linarith [neg_le_abs (V s - VStar s), le_max_left |V s - VStar s| |z - VStar s₀|]
      have hmax_sub : max z (V s) - VStar s = max (z - VStar s) (V s - VStar s) := by
        simp only [sub_eq_add_neg, max_add_add_right]
      rw [hmax_sub]
      exact abs_le.mpr ⟨h3.trans (le_max_right _ _), max_le h1 h2⟩
    · by_cases hlo : s ≤ s₀
      · have hlt : s < s₀ := lt_of_le_of_ne hlo heq
        rw [monotoneProj_lt_of V hlt]
        have hVst : VStar s ≤ VStar s₀ := hStar hlo
        have h1 : -(max |V s - VStar s| |z - VStar s₀|) ≤ z - VStar s := by
          linarith [neg_le_abs (z - VStar s₀),
            le_max_right |V s - VStar s| |z - VStar s₀|]
        have h2 : -(max |V s - VStar s| |z - VStar s₀|) ≤ V s - VStar s := by
          linarith [neg_le_abs (V s - VStar s), le_max_left |V s - VStar s| |z - VStar s₀|]
        have h3 : V s - VStar s ≤ max |V s - VStar s| |z - VStar s₀| :=
          (le_abs_self _).trans (le_max_left _ _)
        have hmin_sub : min z (V s) - VStar s = min (z - VStar s) (V s - VStar s) := by
          simp only [sub_eq_add_neg, min_add_add_right]
        rw [hmin_sub]
        exact abs_le.mpr ⟨le_min h1 h2, (min_le_right _ _).trans h3⟩
      · rw [monotoneProj_of_incomp V heq hup hlo]
        exact le_max_left _ _

private lemma abs_convex_comb_sub_le {α x y target : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    |(1 - α) * x + α * y - target| ≤ (1 - α) * |x - target| + α * |y - target| := by
  have hsplit : (1 - α) * x + α * y - target = (1 - α) * (x - target) + α * (y - target) := by
    ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hα0]

/-- Smoothed update pointwise non-expansiveness: for $z = (1 - \alpha) V(s_0) + \alpha \hat{v}$
with $\alpha \in [0, 1]$,
$|\Pi_M(V, s_0, z)(s) - V^*(s)| \le \max(|V(s) - V^*(s)|, (1 - \alpha)|V(s_0) - V^*(s_0)| +
\alpha|\hat{v} - V^*(s_0)|)$. -/
theorem abs_monotoneProj_sub_smoothed_le [PartialOrder S] (V : S → ℝ) {VStar : S → ℝ}
    (hStar : Monotone VStar) (s₀ : S) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (vHat : ℝ) (s : S) :
    |monotoneProj V s₀ ((1 - α) * V s₀ + α * vHat) s - VStar s| ≤
      max |V s - VStar s| ((1 - α) * |V s₀ - VStar s₀| + α * |vHat - VStar s₀|) :=
  (abs_monotoneProj_sub_le V hStar s₀ _ s).trans
    (max_le_max le_rfl (abs_convex_comb_sub_le hα0 hα1))

/-- Supremum-norm non-expansiveness on a finite partial order:
$\|\Pi_M(V, s_0, z) - V^*\|_\infty \le \max(\|V - V^*\|_\infty, |z - V^*(s_0)|)$. -/
theorem norm_monotoneProj_sub_le [PartialOrder S] [Fintype S] (V : S → ℝ) {VStar : S → ℝ}
    (hStar : Monotone VStar) (s₀ : S) (z : ℝ) :
    ‖monotoneProj V s₀ z - VStar‖ ≤ max ‖V - VStar‖ |z - VStar s₀| := by
  refine (pi_norm_le_iff_of_nonneg (le_max_of_le_right (abs_nonneg _))).mpr fun s ↦ ?_
  rw [Pi.sub_apply, Real.norm_eq_abs]
  refine (abs_monotoneProj_sub_le V hStar s₀ z s).trans (max_le_max ?_ le_rfl)
  simpa [Real.norm_eq_abs] using norm_le_pi_norm (V - VStar) s

/-- Constraint set $\mathcal{K}(s_0, z) = \{W : S \to \mathbb{R} \mid \mathrm{Monotone}\,W \land
W(s_0) = z\}$ for the Jiang–Powell projection optimality characterization. -/
@[expose] def IsMonotoneProjTargetSet [PartialOrder S] (s₀ : S) (z : ℝ) (W : S → ℝ) : Prop :=
  Monotone W ∧ W s₀ = z

/-- Definitional unfolding of `ProbabilityTheory.IsMonotoneProjTargetSet`. -/
lemma isMonotoneProjTargetSet_def [PartialOrder S] (s₀ : S) (z : ℝ) (W : S → ℝ) :
    IsMonotoneProjTargetSet s₀ z W = (Monotone W ∧ W s₀ = z) := rfl

/-- Characterization of `ProbabilityTheory.IsMonotoneProjTargetSet`. -/
@[simp, grind =]
lemma isMonotoneProjTargetSet_iff [PartialOrder S] {s₀ : S} {z : ℝ} {W : S → ℝ} :
    IsMonotoneProjTargetSet s₀ z W ↔ Monotone W ∧ W s₀ = z := Iff.rfl

/-- `monotoneProj V s₀ z` belongs to $\mathcal{K}(s_0, z)$ whenever `V` is monotone. -/
lemma isMonotoneProjTargetSet_monotoneProj [PartialOrder S] {V : S → ℝ} (hV : Monotone V)
    (s₀ : S) (z : ℝ) : IsMonotoneProjTargetSet s₀ z (monotoneProj V s₀ z) :=
  ⟨monotone_monotoneProj hV s₀ z, monotoneProj_self V s₀ z⟩

/-- Pointwise best-approximation optimality of `monotoneProj`: for any `V : S → ℝ` and every
`W ∈ K(s₀, z)`, $|\Pi_M(V, s_0, z)(s) - V(s)| \le |W(s) - V(s)|$. -/
theorem abs_monotoneProj_sub_self_le [PartialOrder S] (V : S → ℝ) {s₀ : S} {z : ℝ}
    {W : S → ℝ} (hW : IsMonotoneProjTargetSet s₀ z W) (s : S) :
    |monotoneProj V s₀ z s - V s| ≤ |W s - V s| := by
  by_cases heq : s = s₀
  · subst heq; rw [monotoneProj_self, hW.2]
  · by_cases hup : s₀ ≤ s
    · have hlt : s₀ < s := lt_of_le_of_ne hup (Ne.symm heq)
      rw [monotoneProj_of_lt V hlt]
      by_cases hVle : V s ≤ z
      · rw [max_eq_left hVle]
        have hzW : z ≤ W s := hW.2 ▸ hW.1 hup
        rw [abs_of_nonneg (sub_nonneg.mpr hVle), abs_of_nonneg (sub_nonneg.mpr (hVle.trans hzW))]
        linarith
      · rw [max_eq_right (le_of_not_ge hVle), sub_self, abs_zero]
        exact abs_nonneg _
    · by_cases hlo : s ≤ s₀
      · have hlt : s < s₀ := lt_of_le_of_ne hlo heq
        rw [monotoneProj_lt_of V hlt]
        by_cases hzle : z ≤ V s
        · rw [min_eq_left hzle]
          have hWz : W s ≤ z := hW.2 ▸ hW.1 hlo
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hzle), abs_sub_comm,
            abs_of_nonneg (sub_nonneg.mpr (hWz.trans hzle))]
          linarith
        · rw [min_eq_right (le_of_not_ge hzle), sub_self, abs_zero]
          exact abs_nonneg _
      · rw [monotoneProj_of_incomp V heq hup hlo, sub_self, abs_zero]
        exact abs_nonneg _

/-- Power-$p$ best-approximation optimality on a finite partial order: for $p \ge 0$ and
$W \in \mathcal{K}(s_0, z)$, $\sum_{s \in S} |\Pi_M(V, s_0, z)(s) - V(s)|^p \le
\sum_{s \in S} |W(s) - V(s)|^p$. -/
theorem sum_rpow_abs_monotoneProj_sub_le [PartialOrder S] [Fintype S] (V : S → ℝ) {s₀ : S}
    {z : ℝ} {W : S → ℝ} (hW : IsMonotoneProjTargetSet s₀ z W) {p : ℝ} (hp : 0 ≤ p) :
    ∑ s : S, |monotoneProj V s₀ z s - V s| ^ p ≤ ∑ s : S, |W s - V s| ^ p :=
  Finset.sum_le_sum fun s _ ↦
    Real.rpow_le_rpow (abs_nonneg _) (abs_monotoneProj_sub_self_le V hW s) hp

/-- Iterated Monotone-ADP stability bound: starting from a monotone $V^{(0)}$, every iterate
$V^{(k+1)} = \Pi_M(V^{(k)}, s_k, (1 - \alpha_k) V^{(k)}(s_k) + \alpha_k \hat{v}_k)$ with
$\alpha_k \in [0, 1]$, $\eta_k \ge 0$, and $|\hat{v}_k - V^*(s_k)| \le \|V^{(k)} - V^*\|_\infty +
\eta_k$ remains monotone and satisfies $\|V^{(k+1)} - V^*\|_\infty \le \|V^{(k)} - V^*\|_\infty +
\alpha_k \eta_k$. -/
theorem iterated_monotoneProj_error_le [PartialOrder S] [Fintype S]
    (seq : ℕ → S) (α : ℕ → ℝ) (vHat η : ℕ → ℝ) (V₀ VStar : S → ℝ)
    (hV₀ : Monotone V₀) (hStar : Monotone VStar)
    (hα : ∀ k, 0 ≤ α k ∧ α k ≤ 1) (hη : ∀ k, 0 ≤ η k)
    (V : ℕ → S → ℝ) (hV_zero : V 0 = V₀)
    (hV_succ : ∀ k, V (k + 1) =
      monotoneProj (V k) (seq k) ((1 - α k) * V k (seq k) + α k * vHat k))
    (hObs : ∀ k, |vHat k - VStar (seq k)| ≤ ‖V k - VStar‖ + η k) :
    (∀ k, Monotone (V k)) ∧
      ∀ k, ‖V (k + 1) - VStar‖ ≤ ‖V k - VStar‖ + α k * η k := by
  have hmono : ∀ k, Monotone (V k) := fun k ↦ by
    induction k with
    | zero => rw [hV_zero]; exact hV₀
    | succ k ih => rw [hV_succ k]; exact monotone_monotoneProj ih _ _
  refine ⟨hmono, fun k ↦ ?_⟩
  rw [hV_succ k]
  refine (norm_monotoneProj_sub_le (V k) hStar (seq k) _).trans (max_le ?_ ?_)
  · exact le_add_of_nonneg_right (mul_nonneg (hα k).1 (hη k))
  · have hpt : |V k (seq k) - VStar (seq k)| ≤ ‖V k - VStar‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (V k - VStar) (seq k)
    calc
      |(1 - α k) * V k (seq k) + α k * vHat k - VStar (seq k)|
        ≤ (1 - α k) * |V k (seq k) - VStar (seq k)| + α k * |vHat k - VStar (seq k)| :=
          abs_convex_comb_sub_le (hα k).1 (hα k).2
      _ ≤ (1 - α k) * ‖V k - VStar‖ + α k * (‖V k - VStar‖ + η k) := by
          gcongr
          · linarith [(hα k).2]
          · exact (hα k).1
          · exact hObs k
      _ = ‖V k - VStar‖ + α k * η k := by ring

end MonotoneProjection

/-! ### Sharpness Witness for Non-Monotone Target -/

section NonMonotoneTargetWitness

/-- Sharpness witness on `Fin 2`: when the target $V^*$ fails to be monotone non-decreasing,
`monotoneProj` can violate pointwise non-expansiveness $|\Pi_M(V, s_0, z)(s) - V^*(s)| \le
\max(|V(s) - V^*(s)|, |z - V^*(s_0)|)$. -/
theorem exists_not_nonexpansive_monotoneProj_nonmonotone_target :
    ∃ (V VStar : Fin 2 → ℝ) (s₀ s : Fin 2) (z : ℝ),
      ¬ Monotone VStar ∧
      max |V s - VStar s| |z - VStar s₀| < |monotoneProj V s₀ z s - VStar s| := by
  let VStar : Fin 2 → ℝ := fun s ↦ if s = 0 then 1 else 0
  refine ⟨VStar, VStar, 0, 1, 1, fun hmono ↦ ?_, ?_⟩
  · have h := hmono (by decide : (0 : Fin 2) ≤ 1)
    simp only [VStar, ↓reduceIte, Fin.isValue, Fin.reduceEq] at h
    norm_num at h
  · have hlt : (0 : Fin 2) < 1 := by decide
    rw [monotoneProj_of_lt VStar hlt 1]
    simp [VStar]

end NonMonotoneTargetWitness

/-! ### Harmonic and Search-Then-Converge (STC) Stepsize Schedules -/

section StepsizeSchedules

/-- Harmonic stepsize schedule $\alpha_n^{\mathrm{harm}}(w) = w / (w + n - 1)$ for $n \ge 1$
(evaluating safely to $1$ at $n = 0$). -/
@[expose] def harmonicStepSize (w : ℝ) (n : ℕ) : ℝ :=
  w / (w + ((n - 1 : ℕ) : ℝ))

/-- Definitional unfolding of `ProbabilityTheory.harmonicStepSize`. -/
lemma harmonicStepSize_def (w : ℝ) (n : ℕ) :
    harmonicStepSize w n = w / (w + ((n - 1 : ℕ) : ℝ)) := rfl

/-- At $n = 1$, the harmonic stepsize equals $1$ whenever $w \ne 0$. -/
@[simp, grind =]
lemma harmonicStepSize_one {w : ℝ} (hw : w ≠ 0) :
    harmonicStepSize w 1 = 1 := by
  simp [harmonicStepSize, div_self hw]

/-- Shifted harmonic stepsize equals `polyStepSize w w 1`. -/
lemma harmonicStepSize_succ_eq_polyStepSize (w : ℝ) (k : ℕ) :
    harmonicStepSize w (k + 1) = polyStepSize w w 1 k := by
  simp only [harmonicStepSize, polyStepSize_apply, Nat.add_sub_cancel, Real.rpow_one]
  ring_nf

/-- Positivity and upper bound $0 < \alpha_n^{\mathrm{harm}}(w) \le 1$ for $w > 0$. -/
lemma harmonicStepSize_pos_and_le_one {w : ℝ} (hw : 0 < w) (n : ℕ) :
    0 < harmonicStepSize w n ∧ harmonicStepSize w n ≤ 1 := by
  have hden : 0 < w + ((n - 1 : ℕ) : ℝ) := by positivity
  refine ⟨div_pos hw hden, (div_le_one hden).mpr ?_⟩
  linarith [Nat.cast_nonneg (α := ℝ) (n - 1)]

/-- Strict decrease of the harmonic stepsize for $n \ge 1$ and $w > 0$. -/
theorem harmonicStepSize_strictAnti {w : ℝ} (hw : 0 < w) {m n : ℕ} (hm : 1 ≤ m)
    (hmn : m < n) : harmonicStepSize w n < harmonicStepSize w m := by
  have h1 : 0 < w + ((m - 1 : ℕ) : ℝ) := by positivity
  have hlt : ((m - 1 : ℕ) : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_lt.mpr (by omega)
  exact div_lt_div_of_pos_left hw h1 (by linarith)

/-- Lower bound $\min(1, w) / n \le \alpha_n^{\mathrm{harm}}(w)$ for $n \ge 1$ and $w > 0$. -/
theorem min_one_div_le_harmonicStepSize {w : ℝ} (hw : 0 < w) {n : ℕ} (hn : 1 ≤ n) :
    min 1 w / (n : ℝ) ≤ harmonicStepSize w n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hden_pos : 0 < w + ((n - 1 : ℕ) : ℝ) := by positivity
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  have hbound : w + ((n - 1 : ℕ) : ℝ) ≤ max 1 w * (n : ℝ) := by
    rw [hcast]
    rcases le_total 1 w with hw1 | hw1
    · rw [max_eq_right hw1]
      nlinarith [(Nat.one_le_cast (α := ℝ)).mpr hn]
    · rw [max_eq_left hw1]
      linarith
  rw [harmonicStepSize_def, div_le_div_iff₀ hn_pos hden_pos]
  calc
    min 1 w * (w + ((n - 1 : ℕ) : ℝ)) ≤ min 1 w * (max 1 w * (n : ℝ)) := by gcongr
    _ = (min 1 w * max 1 w) * (n : ℝ) := by ring
    _ = (1 * w) * (n : ℝ) := by rw [min_mul_max]
    _ = w * (n : ℝ) := by ring

/-- The harmonic stepsize satisfies `IsRobbinsMonroStepSize` for every $w > 0$. -/
theorem isRobbinsMonroStepSize_harmonicStepSize {w : ℝ} (hw : 0 < w) :
    IsRobbinsMonroStepSize (fun k ↦ harmonicStepSize w (k + 1)) := by
  have heq : (fun k ↦ harmonicStepSize w (k + 1)) = polyStepSize w w 1 :=
    funext (harmonicStepSize_succ_eq_polyStepSize w)
  rw [heq]
  exact isRobbinsMonroStepSize_polyStepSize_one hw hw

/-- Quantitative $\ell_2$ sum bound for the harmonic stepsize:
$\sum_{k=0}^\infty (\alpha_{k+1}^{\mathrm{harm}}(w))^2 \le 1 + w$. -/
theorem tsum_harmonicStepSize_sq_le {w : ℝ} (hw : 0 < w) :
    ∑' k : ℕ, (harmonicStepSize w (k + 1)) ^ 2 ≤ 1 + w := by
  have hsumm := (isRobbinsMonroStepSize_harmonicStepSize hw).summable_sq
  refine hsumm.tsum_le_of_sum_le fun s ↦ ?_
  obtain ⟨M, hM⟩ := s.exists_nat_subset_range
  have hmono : ∑ k ∈ s, (harmonicStepSize w (k + 1)) ^ 2 ≤
      ∑ k ∈ Finset.range M, (harmonicStepSize w (k + 1)) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hM fun _ _ _ ↦ sq_nonneg _
  refine hmono.trans ?_
  cases M with
  | zero => simp only [Finset.range_zero, Finset.sum_empty]; positivity
  | succ m =>
    have htele : ∀ j : ℕ, (harmonicStepSize w (j + 2)) ^ 2 ≤
        w ^ 2 * (1 / (w + j) - 1 / (w + j + 1)) := fun j ↦ by
      have hj0 : 0 < w + j := by positivity
      have hj1 : 0 < w + j + 1 := by positivity
      rw [harmonicStepSize_succ_eq_polyStepSize, polyStepSize_apply, Nat.cast_succ, Real.rpow_one,
        div_pow]
      have hid : 1 / (w + j) - 1 / (w + j + 1) = 1 / ((w + j) * (w + j + 1)) := by
        field_simp; ring
      rw [hid, mul_one_div]
      refine div_le_div_of_nonneg_left (sq_nonneg w) (mul_pos hj0 hj1) ?_
      nlinarith
    have hsum_tele : ∑ j ∈ Finset.range m, (harmonicStepSize w (j + 2)) ^ 2 ≤ w := by
      calc
        ∑ j ∈ Finset.range m, (harmonicStepSize w (j + 2)) ^ 2
          ≤ ∑ j ∈ Finset.range m, w ^ 2 * (1 / (w + j) - 1 / (w + j + 1)) :=
            Finset.sum_le_sum fun j _ ↦ htele j
        _ = w ^ 2 * ∑ j ∈ Finset.range m, (1 / (w + (j : ℝ)) - 1 / (w + ((j + 1 : ℕ) : ℝ))) := by
            rw [← Finset.mul_sum]
            refine congr_arg (w ^ 2 * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
            simp [Nat.cast_succ, add_assoc]
        _ = w ^ 2 * (1 / w - 1 / (w + (m : ℝ))) := by
            rw [Finset.sum_range_sub' (fun j : ℕ ↦ 1 / (w + (j : ℝ))) m]
            simp
        _ ≤ w ^ 2 * (1 / w) := by
            refine mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (sq_nonneg w)
        _ = w := by field_simp
    rw [Finset.sum_range_succ']
    have h0 : (harmonicStepSize w 1) ^ 2 = 1 := by simp [harmonicStepSize_one hw.ne']
    linarith

/-- George–Powell Search-Then-Converge (STC) stepsize schedule:
$\alpha_n^{\mathrm{STC}}(\alpha_0, \mu_1, \mu_2, \zeta) =
\alpha_0 \frac{\mu_2 / n + \mu_1}{\mu_2 / n + \mu_1 + n^\zeta - 1}$ for $n \ge 1$. -/
@[expose] def stcStepSize (α₀ μ₁ μ₂ ζ : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then α₀
  else α₀ * (μ₂ / (n : ℝ) + μ₁) / (μ₂ / (n : ℝ) + μ₁ + (n : ℝ) ^ ζ - 1)

/-- Definitional unfolding of `ProbabilityTheory.stcStepSize`. -/
lemma stcStepSize_def (α₀ μ₁ μ₂ ζ : ℝ) (n : ℕ) :
    stcStepSize α₀ μ₁ μ₂ ζ n =
      if n = 0 then α₀
      else α₀ * (μ₂ / (n : ℝ) + μ₁) / (μ₂ / (n : ℝ) + μ₁ + (n : ℝ) ^ ζ - 1) := rfl

/-- At $n = 1$, the STC stepsize equals $\alpha_0$ whenever $\mu_1 + \mu_2 \ne 0$. -/
@[simp, grind =]
lemma stcStepSize_one {α₀ μ₁ μ₂ : ℝ} (hμ : μ₂ + μ₁ ≠ 0) (ζ : ℝ) :
    stcStepSize α₀ μ₁ μ₂ ζ 1 = α₀ := by
  simp only [stcStepSize, one_ne_zero, ↓reduceIte, Nat.cast_one, div_one, Real.one_rpow,
    add_sub_cancel_right]
  field_simp

/-- Positivity and upper bound $0 < \alpha_n^{\mathrm{STC}} \le \alpha_0$ for $\alpha_0 > 0$,
$\mu_1 > 0$, $\mu_2 \ge 0$, $\zeta \ge 0$, and $n \ge 1$. -/
lemma stcStepSize_pos_and_le {α₀ μ₁ μ₂ ζ : ℝ} (hα : 0 < α₀) (hμ₁ : 0 < μ₁)
    (hμ₂ : 0 ≤ μ₂) (hζ : 0 ≤ ζ) {n : ℕ} (hn : 1 ≤ n) :
    0 < stcStepSize α₀ μ₁ μ₂ ζ n ∧ stcStepSize α₀ μ₁ μ₂ ζ n ≤ α₀ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ ζ := Real.one_le_rpow (Nat.one_le_cast.mpr hn) hζ
  have hnum : 0 < μ₂ / (n : ℝ) + μ₁ := add_pos_of_nonneg_of_pos (div_nonneg hμ₂ hn_pos.le) hμ₁
  have hden : 0 < μ₂ / (n : ℝ) + μ₁ + (n : ℝ) ^ ζ - 1 := by linarith
  simp only [stcStepSize_def, show n ≠ 0 by omega, ↓reduceIte]
  refine ⟨div_pos (mul_pos hα hnum) hden, (div_le_iff₀ hden).mpr ?_⟩
  nlinarith

/-- Strict decrease of the STC stepsize for $n \ge 1$, $\alpha_0 > 0$, $\mu_1 > 0$, $\mu_2 \ge 0$,
and $\zeta > 0$. -/
theorem stcStepSize_strictAnti {α₀ μ₁ μ₂ ζ : ℝ} (hα : 0 < α₀) (hμ₁ : 0 < μ₁)
    (hμ₂ : 0 ≤ μ₂) (hζ : 0 < ζ) {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    stcStepSize α₀ μ₁ μ₂ ζ n < stcStepSize α₀ μ₁ μ₂ ζ m := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (hm.trans hmn.le)
  have hm_lt : (m : ℝ) < n := Nat.cast_lt.mpr hmn
  have hm_num : 0 < μ₂ / (m : ℝ) + μ₁ := add_pos_of_nonneg_of_pos (div_nonneg hμ₂ hm_pos.le) hμ₁
  have hn_num : 0 < μ₂ / (n : ℝ) + μ₁ := add_pos_of_nonneg_of_pos (div_nonneg hμ₂ hn_pos.le) hμ₁
  have hnum_le : μ₂ / (n : ℝ) + μ₁ ≤ μ₂ / (m : ℝ) + μ₁ := by gcongr
  have hrpow_lt : (m : ℝ) ^ ζ < (n : ℝ) ^ ζ := Real.rpow_lt_rpow hm_pos.le hm_lt hζ
  have hm_rpow_ge1 : (1 : ℝ) ≤ (m : ℝ) ^ ζ := Real.one_le_rpow (Nat.one_le_cast.mpr hm) hζ.le
  have hm_den : 0 < μ₂ / (m : ℝ) + μ₁ + (m : ℝ) ^ ζ - 1 := by linarith
  have hn_den : 0 < μ₂ / (n : ℝ) + μ₁ + (n : ℝ) ^ ζ - 1 := by linarith
  simp only [stcStepSize_def, show n ≠ 0 by omega, show m ≠ 0 by omega, ↓reduceIte]
  rw [div_lt_div_iff₀ hn_den hm_den]
  have hcross : (μ₂ / (n : ℝ) + μ₁) * ((m : ℝ) ^ ζ - 1) <
      (μ₂ / (m : ℝ) + μ₁) * ((n : ℝ) ^ ζ - 1) := by
    calc
      (μ₂ / (n : ℝ) + μ₁) * ((m : ℝ) ^ ζ - 1)
        ≤ (μ₂ / (m : ℝ) + μ₁) * ((m : ℝ) ^ ζ - 1) :=
          mul_le_mul_of_nonneg_right hnum_le (sub_nonneg.mpr hm_rpow_ge1)
      _ < (μ₂ / (m : ℝ) + μ₁) * ((n : ℝ) ^ ζ - 1) :=
          mul_lt_mul_of_pos_left (by linarith) hm_num
  nlinarith

/-- Two-sided power-law envelope for the STC stepsize ($n \ge 1$):
$\frac{\alpha_0 \mu_1}{\max(\mu_1 + \mu_2, 1)} n^{-\zeta} \le \alpha_n^{\mathrm{STC}} \le
\frac{\alpha_0 (\mu_1 + \mu_2)}{\min(\mu_1, 1)} n^{-\zeta}$. -/
theorem stcStepSize_power_bounds {α₀ μ₁ μ₂ ζ : ℝ} (hα : 0 < α₀) (hμ₁ : 0 < μ₁)
    (hμ₂ : 0 ≤ μ₂) (hζ : 0 ≤ ζ) {n : ℕ} (hn : 1 ≤ n) :
    α₀ * μ₁ / max (μ₁ + μ₂) 1 * (n : ℝ) ^ (-ζ) ≤ stcStepSize α₀ μ₁ μ₂ ζ n ∧
      stcStepSize α₀ μ₁ μ₂ ζ n ≤
        α₀ * (μ₁ + μ₂) / min μ₁ 1 * (n : ℝ) ^ (-ζ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnrpow_pos : 0 < (n : ℝ) ^ ζ := Real.rpow_pos_of_pos hn_pos ζ
  have hnrpow_ge1 : 1 ≤ (n : ℝ) ^ ζ := Real.one_le_rpow (Nat.one_le_cast.mpr hn) hζ
  have hnum_lo : μ₁ ≤ μ₂ / (n : ℝ) + μ₁ := le_add_of_nonneg_left (div_nonneg hμ₂ hn_pos.le)
  have hnum_hi : μ₂ / (n : ℝ) + μ₁ ≤ μ₁ + μ₂ := by
    have hd : μ₂ / (n : ℝ) ≤ μ₂ := div_le_self hμ₂ (Nat.one_le_cast.mpr hn)
    linarith
  have hc1_pos : 0 < min μ₁ 1 := lt_min hμ₁ zero_lt_one
  have hc2_ge1 : 1 ≤ max (μ₁ + μ₂) 1 := le_max_right _ _
  have hden_lo : min μ₁ 1 * (n : ℝ) ^ ζ ≤ μ₂ / (n : ℝ) + μ₁ + (n : ℝ) ^ ζ - 1 := by
    have hrem : 0 ≤ (1 - min μ₁ 1) * ((n : ℝ) ^ ζ - 1) :=
      mul_nonneg (sub_nonneg.mpr (min_le_right _ _)) (sub_nonneg.mpr hnrpow_ge1)
    nlinarith [div_nonneg hμ₂ hn_pos.le, hrem, min_le_left μ₁ 1]
  have hden_hi : μ₂ / (n : ℝ) + μ₁ + (n : ℝ) ^ ζ - 1 ≤ max (μ₁ + μ₂) 1 * (n : ℝ) ^ ζ := by
    have hrem : 0 ≤ (max (μ₁ + μ₂) 1 - 1) * ((n : ℝ) ^ ζ - 1) :=
      mul_nonneg (sub_nonneg.mpr hc2_ge1) (sub_nonneg.mpr hnrpow_ge1)
    nlinarith [le_max_left (μ₁ + μ₂) 1, hrem]
  have hden_pos : 0 < μ₂ / (n : ℝ) + μ₁ + (n : ℝ) ^ ζ - 1 :=
    lt_of_lt_of_le (mul_pos hc1_pos hnrpow_pos) hden_lo
  simp only [stcStepSize_def, show n ≠ 0 by omega, ↓reduceIte, Real.rpow_neg hn_pos.le]
  constructor
  · rw [← div_eq_mul_inv, div_div,
      div_le_div_iff₀ (mul_pos (lt_of_lt_of_le zero_lt_one hc2_ge1) hnrpow_pos) hden_pos]
    calc
      α₀ * μ₁ * (μ₂ / (n : ℝ) + μ₁ + (n : ℝ) ^ ζ - 1)
        ≤ α₀ * μ₁ * (max (μ₁ + μ₂) 1 * (n : ℝ) ^ ζ) := by gcongr
      _ ≤ α₀ * (μ₂ / (n : ℝ) + μ₁) * (max (μ₁ + μ₂) 1 * (n : ℝ) ^ ζ) := by gcongr
  · rw [← div_eq_mul_inv, div_div, div_le_div_iff₀ hden_pos (mul_pos hc1_pos hnrpow_pos)]
    calc
      α₀ * (μ₂ / (n : ℝ) + μ₁) * (min μ₁ 1 * (n : ℝ) ^ ζ)
        ≤ α₀ * (μ₁ + μ₂) * (min μ₁ 1 * (n : ℝ) ^ ζ) := by gcongr
      _ ≤ α₀ * (μ₁ + μ₂) * (μ₂ / (n : ℝ) + μ₁ + (n : ℝ) ^ ζ - 1) := by gcongr

/-- Exact Robbins–Monro characterization of the Search-Then-Converge (STC) stepsize schedule:
for $\alpha_0 > 0$, $\mu_1 > 0$, $\mu_2 \ge 0$, and $\zeta > 0$, `stcStepSize` satisfies
`IsRobbinsMonroStepSize` if and only if $1 / 2 < \zeta \le 1$. -/
theorem isRobbinsMonroStepSize_stcStepSize_iff {α₀ μ₁ μ₂ ζ : ℝ} (hα : 0 < α₀)
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 ≤ μ₂) (hζ : 0 < ζ) :
    IsRobbinsMonroStepSize (fun k ↦ stcStepSize α₀ μ₁ μ₂ ζ (k + 1)) ↔
      1 / 2 < ζ ∧ ζ ≤ 1 := by
  let c₁ := α₀ * μ₁ / max (μ₁ + μ₂) 1
  let c₂ := α₀ * (μ₁ + μ₂) / min μ₁ 1
  have hc1 : 0 < c₁ := by positivity
  have hc2 : 0 < c₂ := by have := lt_min hμ₁ zero_lt_one; positivity
  have hpoly : ∀ (c : ℝ) (p : ℝ) (k : ℕ), c * ((k : ℝ) + 1) ^ (-p) = polyStepSize c 1 p k := by
    intro c p k
    rw [polyStepSize_apply, Real.rpow_neg (by positivity), ← div_eq_mul_inv]
  have hbound : ∀ k : ℕ, polyStepSize c₁ 1 ζ k ≤ stcStepSize α₀ μ₁ μ₂ ζ (k + 1) ∧
      stcStepSize α₀ μ₁ μ₂ ζ (k + 1) ≤ polyStepSize c₂ 1 ζ k := fun k ↦ by
    have hb := stcStepSize_power_bounds hα hμ₁ hμ₂ hζ.le (n := k + 1) (by omega)
    simpa [c₁, c₂, hpoly, Nat.cast_succ] using hb
  have hsq : ∀ k : ℕ, (polyStepSize c₁ 1 ζ k) ^ 2 ≤ (stcStepSize α₀ μ₁ μ₂ ζ (k + 1)) ^ 2 ∧
      (stcStepSize α₀ μ₁ μ₂ ζ (k + 1)) ^ 2 ≤ (polyStepSize c₂ 1 ζ k) ^ 2 := fun k ↦
    ⟨sq_le_sq' (by linarith [(polyStepSize_pos (p := ζ) hc1 zero_lt_one k),
        (stcStepSize_pos_and_le hα hμ₁ hμ₂ hζ.le (n := k + 1) (by omega)).1]) (hbound k).1,
     sq_le_sq' (by linarith [(stcStepSize_pos_and_le hα hμ₁ hμ₂ hζ.le (n := k + 1)
       (by omega)).1, (hbound k).2]) (hbound k).2⟩
  have hsq_eq : ∀ c : ℝ, (fun k ↦ (polyStepSize c 1 ζ k) ^ 2) = polyStepSize (c ^ 2) 1 (2 * ζ) :=
    fun c ↦ funext fun k ↦ by
      rw [polyStepSize_apply, polyStepSize_apply, div_pow, mul_comm 2 ζ,
        Real.rpow_mul (by positivity) ζ 2, Real.rpow_two]
  rw [isRobbinsMonroStepSize_iff]
  constructor
  · rintro ⟨_, hns, hsum_sq⟩
    refine ⟨?_, ?_⟩
    · have hsum_c1 : Summable (polyStepSize (c₁ ^ 2) 1 (2 * ζ)) := by
        rw [← hsq_eq c₁]
        exact Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ (hsq k).1) hsum_sq
      rw [summable_polyStepSize_iff (sq_pos_of_pos hc1) zero_lt_one] at hsum_c1
      linarith
    · by_contra hgt
      have hsum_c2 : Summable (polyStepSize c₂ 1 ζ) :=
        (summable_polyStepSize_iff hc2 zero_lt_one).mpr (not_le.mp hgt)
      exact hns (Summable.of_nonneg_of_le
        (fun k ↦ (stcStepSize_pos_and_le hα hμ₁ hμ₂ hζ.le (n := k + 1) (by omega)).1.le)
        (fun k ↦ (hbound k).2) hsum_c2)
  · rintro ⟨hgt, hle⟩
    refine ⟨fun k ↦ (stcStepSize_pos_and_le hα hμ₁ hμ₂ hζ.le (n := k + 1) (by omega)).1.le,
      ?_, ?_⟩
    · intro hsum
      have hsum_c1 : Summable (polyStepSize c₁ 1 ζ) :=
        Summable.of_nonneg_of_le (fun k ↦ (polyStepSize_pos (p := ζ) hc1 zero_lt_one k).le)
          (fun k ↦ (hbound k).1) hsum
      rw [summable_polyStepSize_iff hc1 zero_lt_one] at hsum_c1
      linarith
    · have hsum_c2 : Summable (polyStepSize (c₂ ^ 2) 1 (2 * ζ)) :=
        (summable_polyStepSize_iff (sq_pos_of_pos hc2) zero_lt_one).mpr (by linarith)
      rw [← hsq_eq c₂] at hsum_c2
      exact Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ (hsq k).2) hsum_c2

/-- Quantitative $\ell_2$ sum bound for the STC stepsize when $\zeta > 1/2$:
$\sum_{k=0}^\infty (\alpha_{k+1}^{\mathrm{STC}})^2 \le
\left(\frac{\alpha_0(\mu_1 + \mu_2)}{\min(\mu_1, 1)}\right)^2 \frac{2\zeta}{2\zeta - 1}$. -/
theorem tsum_stcStepSize_sq_le {α₀ μ₁ μ₂ ζ : ℝ} (hα : 0 < α₀) (hμ₁ : 0 < μ₁)
    (hμ₂ : 0 ≤ μ₂) (hζ : 1 / 2 < ζ) :
    ∑' k : ℕ, (stcStepSize α₀ μ₁ μ₂ ζ (k + 1)) ^ 2 ≤
      (α₀ * (μ₁ + μ₂) / min μ₁ 1) ^ 2 * (2 * ζ / (2 * ζ - 1)) := by
  let c₂ := α₀ * (μ₁ + μ₂) / min μ₁ 1
  have h2ζ : 1 < 2 * ζ := by linarith
  -- Step 1: Dominate squared STC terms pointwise by `c₂ ^ 2 * (k + 1) ^ (-(2 * ζ))`.
  have hsq_le : ∀ k : ℕ, (stcStepSize α₀ μ₁ μ₂ ζ (k + 1)) ^ 2 ≤
      c₂ ^ 2 * ((k : ℝ) + 1) ^ (-(2 * ζ)) := fun k ↦ by
    have hb := (stcStepSize_power_bounds (ζ := ζ) hα hμ₁ hμ₂ (by linarith)
      (n := k + 1) (by omega)).2
    have hnn : 0 ≤ stcStepSize α₀ μ₁ μ₂ ζ (k + 1) :=
      (stcStepSize_pos_and_le hα hμ₁ hμ₂ (by linarith) (n := k + 1) (by omega)).1.le
    calc
      (stcStepSize α₀ μ₁ μ₂ ζ (k + 1)) ^ 2
        ≤ (c₂ * ((k : ℝ) + 1) ^ (-ζ)) ^ 2 := by
          simpa [c₂, Nat.cast_succ] using sq_le_sq' (by linarith) hb
      _ = c₂ ^ 2 * ((k : ℝ) + 1) ^ (-(2 * ζ)) := by
          rw [mul_pow, ← Real.rpow_natCast (((k : ℝ) + 1) ^ (-ζ)) 2,
            ← Real.rpow_mul (by positivity)]
          ring_nf
  have hsumm_p : Summable (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-(2 * ζ))) := by
    have h := (summable_polyStepSize_iff zero_lt_one zero_lt_one).mpr h2ζ
    refine h.congr fun k ↦ ?_
    rw [polyStepSize_apply, one_div, Real.rpow_neg (by positivity)]
  have hsumm_stc : Summable (fun k : ℕ ↦ (stcStepSize α₀ μ₁ μ₂ ζ (k + 1)) ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hsq_le (hsumm_p.mul_left (c₂ ^ 2))
  -- Step 2: Bound the `p`-series `∑' (k + 1) ^ (-(2 * ζ))` by integral comparison.
  have htsum_bound : ∑' k : ℕ, ((k : ℝ) + 1) ^ (-(2 * ζ)) ≤ 2 * ζ / (2 * ζ - 1) := by
    refine hsumm_p.tsum_le_of_sum_le fun s ↦ ?_
    obtain ⟨M, hM⟩ := s.exists_nat_subset_range
    have hmono : ∑ k ∈ s, ((k : ℝ) + 1) ^ (-(2 * ζ)) ≤
        ∑ k ∈ Finset.range M, ((k : ℝ) + 1) ^ (-(2 * ζ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hM fun _ _ _ ↦ by positivity
    refine hmono.trans ?_
    cases M with
    | zero => simp only [Finset.range_zero, Finset.sum_empty]; positivity
    | succ m =>
      have hint_cont : ∀ j : ℕ, IntervalIntegrable (fun x : ℝ ↦ x ^ (-(2 * ζ)))
          MeasureTheory.volume ((j : ℝ) + 1) ((j : ℝ) + 2) := fun j ↦ by
        refine ContinuousOn.intervalIntegrable ?_
        refine continuousOn_id.rpow_const fun x hx ↦ Or.inl ?_
        dsimp
        rw [Set.uIcc_of_le (by linarith : (j : ℝ) + 1 ≤ (j : ℝ) + 2)] at hx
        linarith [hx.1, Nat.cast_nonneg (α := ℝ) j]
      have hint_term : ∀ j : ℕ, ((j : ℝ) + 2) ^ (-(2 * ζ)) ≤
          ∫ x in ((j : ℝ) + 1)..((j : ℝ) + 2), x ^ (-(2 * ζ)) := fun j ↦ by
        have hle := intervalIntegral.integral_mono_on (by linarith : (j : ℝ) + 1 ≤ (j : ℝ) + 2)
          intervalIntegrable_const (hint_cont j) fun x hx ↦ by
            have hx0 : 0 < x := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) j]
            exact Real.rpow_le_rpow_of_nonpos hx0 hx.2 (by linarith)
        rw [intervalIntegral.integral_const, show ((j : ℝ) + 2) - ((j : ℝ) + 1) = 1 by ring,
          one_smul] at hle
        exact hle
      have hint_sum : ∑ j ∈ Finset.range m, ((j : ℝ) + 2) ^ (-(2 * ζ)) ≤
          ∫ x in (1 : ℝ)..((m : ℝ) + 1), x ^ (-(2 * ζ)) := by
        have hadj : ∑ j ∈ Finset.range m,
            ∫ x in ((j : ℝ) + 1)..((j : ℝ) + 2), x ^ (-(2 * ζ)) =
            ∫ x in (1 : ℝ)..((m : ℝ) + 1), x ^ (-(2 * ζ)) := by
          have h := intervalIntegral.sum_integral_adjacent_intervals (n := m)
            (a := fun j : ℕ ↦ (j : ℝ) + 1)
            (f := fun x : ℝ ↦ x ^ (-(2 * ζ))) (μ := MeasureTheory.volume) fun j _ ↦ by
              simpa [Nat.cast_succ, add_assoc, one_add_one_eq_two] using hint_cont j
          simpa [Nat.cast_succ, add_assoc, one_add_one_eq_two] using h
        rw [← hadj]
        exact Finset.sum_le_sum fun j _ ↦ hint_term j
      have heval : ∫ x in (1 : ℝ)..((m : ℝ) + 1), x ^ (-(2 * ζ)) =
          (((m : ℝ) + 1) ^ (1 - 2 * ζ) - 1) / (1 - 2 * ζ) := by
        rw [integral_rpow (Or.inr ⟨by linarith, Set.notMem_uIcc_of_lt zero_lt_one (by positivity)⟩),
          Real.one_rpow, show -(2 * ζ) + 1 = 1 - 2 * ζ by ring]
      have hpow_nonneg : ((m : ℝ) + 1) ^ (1 - 2 * ζ) ≥ 0 := by positivity
      have heval_le : (((m : ℝ) + 1) ^ (1 - 2 * ζ) - 1) / (1 - 2 * ζ) ≤
          1 / (2 * ζ - 1) := by
        have hden_pos : 0 < 2 * ζ - 1 := by linarith
        have hden1_ne : (1 - 2 * ζ : ℝ) ≠ 0 := by linarith
        rw [show (((m : ℝ) + 1) ^ (1 - 2 * ζ) - 1) / (1 - 2 * ζ) =
            (1 - ((m : ℝ) + 1) ^ (1 - 2 * ζ)) / (2 * ζ - 1) by
          field_simp; ring]
        exact div_le_div_of_nonneg_right (by linarith) hden_pos.le
      rw [Finset.sum_range_succ']
      have h0 : (((0 : ℕ) : ℝ) + 1) ^ (-(2 * ζ)) = 1 := by simp
      have hsum_shift : ∑ j ∈ Finset.range m, (((j + 1 : ℕ) : ℝ) + 1) ^ (-(2 * ζ)) =
          ∑ j ∈ Finset.range m, ((j : ℝ) + 2) ^ (-(2 * ζ)) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        push_cast
        ring_nf
      rw [h0, hsum_shift]
      have hfin : 1 + 1 / (2 * ζ - 1) = 2 * ζ / (2 * ζ - 1) := by field_simp; ring
      linarith [hint_sum, heval, heval_le]
  -- Step 3: Conclude by pulling out `c₂ ^ 2`.
  calc
    ∑' k : ℕ, (stcStepSize α₀ μ₁ μ₂ ζ (k + 1)) ^ 2
      ≤ ∑' k : ℕ, c₂ ^ 2 * ((k : ℝ) + 1) ^ (-(2 * ζ)) :=
        hsumm_stc.tsum_le_tsum hsq_le (hsumm_p.mul_left (c₂ ^ 2))
    _ = c₂ ^ 2 * ∑' k : ℕ, ((k : ℝ) + 1) ^ (-(2 * ζ)) := tsum_mul_left
    _ ≤ c₂ ^ 2 * (2 * ζ / (2 * ζ - 1)) := mul_le_mul_of_nonneg_left htsum_bound (sq_nonneg _)

end StepsizeSchedules

end ProbabilityTheory

end
end
