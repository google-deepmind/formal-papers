module

public import PaperLib.Probability.Decision.OnlineRegret.Hedge
public import Mathlib.Data.Matrix.Mul

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi

/-!
# Swap Regret and Causal Full-Information Trajectories

This module develops swap (internal-transformation) regret for sequential prediction with expert
advice, structural comparisons with external regret, and causal full-information trajectory laws
and linear swap regret on finite action sets. All results are proved under standard Lean axioms.

## Main definitions

- `ProbabilityTheory.cumSwappedLoss`, `ProbabilityTheory.swapRegretFor`,
  `ProbabilityTheory.swapRegret`: cumulative swapped loss, swap regret against a fixed action
  transformation $\varphi : E \to E$, and worst-case swap regret over a finite expert set $E$.
- `ProbabilityTheory.causalTrajectoryPMF`, `ProbabilityTheory.fullInfoTrajectoryPMF`,
  `ProbabilityTheory.fullInfoSwapRegretFor`, `ProbabilityTheory.fullInfoSwapRegret`: sequential
  trajectory distributions and expected linear swap regret for causal full-information learners
  over finite action sets $A \subseteq \mathbb{R}^d$.

## Main results

- `ProbabilityTheory.swapRegret_nonneg`, `ProbabilityTheory.externalRegret_le_swapRegret`,
  `ProbabilityTheory.swapRegret_const_eq_externalRegret`, `ProbabilityTheory.swapRegret_add_le`,
  `ProbabilityTheory.exists_externalRegret_lt_swapRegret`: nonnegativity, dominance over external
  regret, collapse to external regret for time-invariant policies, epoch subadditivity, and strict
  separation between external and swap regret on $[0, 1]$-bounded losses.
- `ProbabilityTheory.causalTrajectoryPMF_apply`, `ProbabilityTheory.fullInfoTrajectoryPMF_apply`,
  `ProbabilityTheory.fullInfoSwapRegret_nonneg`: chain-rule factorization of causal trajectory
  distributions and nonnegativity of full-information swap regret.

## References

- Avrim Blum and Yishay Mansour, *From External to Internal Regret*, Journal of Machine Learning
  Research 8 (2007), 1307–1324, DOI `10.5555/1314498.1314543`.
- Sébastien Bubeck and Nicolò Cesa-Bianchi, *Regret Analysis of Stochastic and Nonstochastic
  Multi-armed Bandit Problems*, Foundations and Trends in Machine Learning 5(1) (2012), 1–122,
  DOI `10.1561/2200000024`.
- Stéphane Boucheron, Gábor Lugosi, and Pascal Massart, *Concentration Inequalities*, Oxford
  University Press (2013), DOI `10.1093/acprof:oso/9780199535255.001.0001`.
- Jerzy Filar and Koos Vrieze, *Competitive Markov Decision Processes*, Springer (1996),
  DOI `10.1007/978-1-4612-4054-9`.
* Andreas Kontogiannis, Vasilis Pollatos, Panayotis Mertikopoulos, Ioannis Panageas, *Efficient
  Swap Regret Minimization in Combinatorial Bandits*, arXiv:2602.02087 (2026) (source licensed
  under CC BY 4.0).
-/

public section

open scoped BigOperators ENNReal

namespace ProbabilityTheory

private lemma pmf_sum_toReal_eq_one {α : Type*} [Fintype α] (p : PMF α) :
    ∑ a : α, (p a).toReal = 1 := by
  have hsum : ∑ a : α, p a = 1 := by
    simpa only [tsum_fintype] using p.tsum_coe
  rw [← ENNReal.toReal_sum (fun a _ ↦ p.apply_ne_top a), hsum, ENNReal.toReal_one]

/-! ### Swap Regret for Sequential Expert Prediction -/

section SwapRegret

variable {E : Type*}

/-- Cumulative expected loss $\sum_{t = 0}^{T - 1} \sum_{e \in E} p_t(e)\,\ell_t(\varphi(e))$
incurred when modifying learner distributions $p_t : \mathrm{PMF}\,E$ by an action transformation
$\varphi : E \to E$ over horizon $T \in \mathbb{N}$. -/
noncomputable def cumSwappedLoss [Fintype E] (ℓ : ℕ → E → ℝ) (p : ℕ → PMF E) (T : ℕ)
    (φ : E → E) : ℝ :=
  ∑ t ∈ Finset.range T, ∑ e : E, (p t e).toReal * ℓ t (φ e)

/-- Definitional unfolding of `ProbabilityTheory.cumSwappedLoss`. -/
lemma cumSwappedLoss_def [Fintype E] (ℓ : ℕ → E → ℝ) (p : ℕ → PMF E) (T : ℕ) (φ : E → E) :
    cumSwappedLoss ℓ p T φ = ∑ t ∈ Finset.range T, ∑ e : E, (p t e).toReal * ℓ t (φ e) := by
  rfl

/-- Over horizon $0$, cumulative swapped loss vanishes for every transformation $\varphi$. -/
@[simp, grind =]
lemma cumSwappedLoss_zero [Fintype E] (ℓ : ℕ → E → ℝ) (p : ℕ → PMF E) (φ : E → E) :
    cumSwappedLoss ℓ p 0 φ = 0 := by
  simp [cumSwappedLoss_def]

/-- One-step recursion for `ProbabilityTheory.cumSwappedLoss`. -/
@[simp, grind =]
lemma cumSwappedLoss_succ [Fintype E] (ℓ : ℕ → E → ℝ) (p : ℕ → PMF E) (T : ℕ) (φ : E → E) :
    cumSwappedLoss ℓ p (T + 1) φ =
      cumSwappedLoss ℓ p T φ + ∑ e : E, (p T e).toReal * ℓ T (φ e) := by
  rw [cumSwappedLoss_def, Finset.sum_range_succ, cumSwappedLoss_def]

/-- Under the identity transformation $\mathrm{id}$, cumulative swapped loss equals cumulative
learner loss. -/
@[simp, grind =]
lemma cumSwappedLoss_id [Fintype E] (ℓ : ℕ → E → ℝ) (p : ℕ → PMF E) (T : ℕ) :
    cumSwappedLoss ℓ p T id = cumLearnerLoss ℓ p T := by
  rw [cumSwappedLoss_def, cumLearnerLoss_def]
  rfl

/-- Under a constant transformation `fun _ ↦ e₀`, cumulative swapped loss equals the cumulative
loss `cumExpertLoss ℓ T e₀` of expert `e₀`. -/
@[simp]
lemma cumSwappedLoss_const [Fintype E] (ℓ : ℕ → E → ℝ) (p : ℕ → PMF E) (T : ℕ) (e₀ : E) :
    cumSwappedLoss ℓ p T (fun _ ↦ e₀) = cumExpertLoss ℓ T e₀ := by
  rw [cumSwappedLoss_def, cumExpertLoss_def]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← Finset.sum_mul, pmf_sum_toReal_eq_one (p t), one_mul]

/-- Cumulative swapped loss of a time-invariant policy `fun _ ↦ q` decomposes as the `q`-weighted
expectation of `cumExpertLoss ℓ T (φ e)`. -/
lemma cumSwappedLoss_const_policy [Fintype E] (ℓ : ℕ → E → ℝ) (q : PMF E) (T : ℕ) (φ : E → E) :
    cumSwappedLoss ℓ (fun _ ↦ q) T φ = ∑ e : E, (q e).toReal * cumExpertLoss ℓ T (φ e) := by
  rw [cumSwappedLoss_def, Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ ↦ by rw [← Finset.mul_sum, cumExpertLoss_def]

/-- Horizon-addition decomposition for `ProbabilityTheory.cumSwappedLoss`. -/
lemma cumSwappedLoss_add [Fintype E] (ℓ : ℕ → E → ℝ) (p : ℕ → PMF E) (T₁ T₂ : ℕ) (φ : E → E) :
    cumSwappedLoss ℓ p (T₁ + T₂) φ =
      cumSwappedLoss ℓ p T₁ φ +
        cumSwappedLoss (fun t ↦ ℓ (T₁ + t)) (fun t ↦ p (T₁ + t)) T₂ φ := by
  rw [cumSwappedLoss_def, Finset.sum_range_add, cumSwappedLoss_def, cumSwappedLoss_def]

/-- Excess cumulative learner loss relative to applying a fixed action transformation
$\varphi : E \to E$ over horizon $T \in \mathbb{N}$. -/
noncomputable def swapRegretFor [Fintype E] (ℓ : ℕ → E → ℝ) (p : ℕ → PMF E) (T : ℕ)
    (φ : E → E) : ℝ :=
  cumLearnerLoss ℓ p T - cumSwappedLoss ℓ p T φ

/-- Definitional unfolding of `ProbabilityTheory.swapRegretFor`. -/
lemma swapRegretFor_def [Fintype E] (ℓ : ℕ → E → ℝ) (p : ℕ → PMF E) (T : ℕ) (φ : E → E) :
    swapRegretFor ℓ p T φ = cumLearnerLoss ℓ p T - cumSwappedLoss ℓ p T φ := by
  rfl

/-- Sum-of-differences representation of `ProbabilityTheory.swapRegretFor`. -/
lemma swapRegretFor_eq_sum [Fintype E] (ℓ : ℕ → E → ℝ) (p : ℕ → PMF E) (T : ℕ) (φ : E → E) :
    swapRegretFor ℓ p T φ =
      ∑ t ∈ Finset.range T, ∑ e : E, (p t e).toReal * (ℓ t e - ℓ t (φ e)) := by
  rw [swapRegretFor_def, cumLearnerLoss_def, cumSwappedLoss_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun e _ ↦ (mul_sub _ _ _).symm

/-- Over horizon $0$, swap regret relative to any transformation vanishes. -/
@[simp, grind =]
lemma swapRegretFor_zero [Fintype E] (ℓ : ℕ → E → ℝ) (p : ℕ → PMF E) (φ : E → E) :
    swapRegretFor ℓ p 0 φ = 0 := by
  simp [swapRegretFor_def]

/-- Swap regret relative to the identity transformation $\mathrm{id}$ vanishes. -/
@[simp, grind =]
lemma swapRegretFor_id [Fintype E] (ℓ : ℕ → E → ℝ) (p : ℕ → PMF E) (T : ℕ) :
    swapRegretFor ℓ p T id = 0 := by
  simp [swapRegretFor_def]

/-- Swap regret relative to a constant transformation `fun _ ↦ e₀` equals the excess cumulative
learner loss relative to expert `e₀`. -/
lemma swapRegretFor_const [Fintype E] (ℓ : ℕ → E → ℝ) (p : ℕ → PMF E) (T : ℕ) (e₀ : E) :
    swapRegretFor ℓ p T (fun _ ↦ e₀) = cumLearnerLoss ℓ p T - cumExpertLoss ℓ T e₀ := by
  rw [swapRegretFor_def, cumSwappedLoss_const]

/-- Horizon-addition identity for `ProbabilityTheory.swapRegretFor`. -/
lemma swapRegretFor_add [Fintype E] (ℓ : ℕ → E → ℝ) (p : ℕ → PMF E) (T₁ T₂ : ℕ) (φ : E → E) :
    swapRegretFor ℓ p (T₁ + T₂) φ =
      swapRegretFor ℓ p T₁ φ +
        swapRegretFor (fun t ↦ ℓ (T₁ + t)) (fun t ↦ p (T₁ + t)) T₂ φ := by
  have hL :
      cumLearnerLoss ℓ p (T₁ + T₂) =
        cumLearnerLoss ℓ p T₁ +
          cumLearnerLoss (fun t ↦ ℓ (T₁ + t)) (fun t ↦ p (T₁ + t)) T₂ := by
    rw [cumLearnerLoss_def, Finset.sum_range_add, cumLearnerLoss_def, cumLearnerLoss_def]
  rw [swapRegretFor_def, swapRegretFor_def, swapRegretFor_def, hL, cumSwappedLoss_add]
  ring

/-- Worst-case swap regret $\max_{\varphi : E \to E} (\widehat{L}_T - L_T^{\mathrm{swap}}(\varphi))$
of learner distributions $p : \mathbb{N} \to \mathrm{PMF}\,E$ over horizon $T \in \mathbb{N}$. -/
noncomputable def swapRegret [Fintype E] [Nonempty E] (ℓ : ℕ → E → ℝ) (p : ℕ → PMF E)
    (T : ℕ) : ℝ := by
  classical
  exact Finset.univ.sup' Finset.univ_nonempty (swapRegretFor ℓ p T)

/-- Swap regret dominates `swapRegretFor ℓ p T φ` for every transformation `φ : E → E`. -/
lemma swapRegretFor_le_swapRegret [Fintype E] [Nonempty E] (ℓ : ℕ → E → ℝ) (p : ℕ → PMF E)
    (T : ℕ) (φ : E → E) :
    swapRegretFor ℓ p T φ ≤ swapRegret ℓ p T := by
  classical
  change swapRegretFor ℓ p T φ ≤ Finset.univ.sup' Finset.univ_nonempty (swapRegretFor ℓ p T)
  exact Finset.le_sup' (swapRegretFor ℓ p T) (Finset.mem_univ φ)

/-- Some transformation `φ : E → E` attains the exact swap regret `swapRegret ℓ p T`. -/
lemma exists_swap_swapRegret_eq [Fintype E] [Nonempty E] (ℓ : ℕ → E → ℝ) (p : ℕ → PMF E)
    (T : ℕ) :
    ∃ φ : E → E, swapRegret ℓ p T = swapRegretFor ℓ p T φ := by
  classical
  obtain ⟨φ, _, hφ⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (swapRegretFor ℓ p T)
  exact ⟨φ, hφ⟩

/-- Universal upper-bound characterization of `ProbabilityTheory.swapRegret`. -/
lemma swapRegret_le_iff [Fintype E] [Nonempty E] {ℓ : ℕ → E → ℝ} {p : ℕ → PMF E}
    {T : ℕ} {B : ℝ} :
    swapRegret ℓ p T ≤ B ↔ ∀ φ : E → E, swapRegretFor ℓ p T φ ≤ B := by
  refine ⟨fun h φ ↦ (swapRegretFor_le_swapRegret ℓ p T φ).trans h, fun h ↦ ?_⟩
  obtain ⟨φ, hφ⟩ := exists_swap_swapRegret_eq ℓ p T
  exact hφ ▸ h φ

/-- Explicit `Finset.sup'` representation of `ProbabilityTheory.swapRegret`. -/
lemma swapRegret_def [Fintype E] [Nonempty E] [DecidableEq E] (ℓ : ℕ → E → ℝ) (p : ℕ → PMF E)
    (T : ℕ) :
    swapRegret ℓ p T = Finset.univ.sup' Finset.univ_nonempty (swapRegretFor ℓ p T) := by
  apply le_antisymm
  · exact swapRegret_le_iff.mpr fun φ ↦
      Finset.le_sup' (swapRegretFor ℓ p T) (Finset.mem_univ φ)
  · exact (Finset.sup'_le_iff _ _).mpr fun φ _ ↦ swapRegretFor_le_swapRegret ℓ p T φ

/-- Over horizon $0$, swap regret vanishes. -/
@[simp, grind =]
lemma swapRegret_zero [Fintype E] [Nonempty E] (ℓ : ℕ → E → ℝ) (p : ℕ → PMF E) :
    swapRegret ℓ p 0 = 0 := by
  apply le_antisymm
  · exact swapRegret_le_iff.mpr fun φ ↦ by simp
  · simpa only [swapRegretFor_zero] using swapRegretFor_le_swapRegret ℓ p 0 id

/-- Swap regret is always nonnegative, witnessed by the identity transformation $\mathrm{id}$. -/
theorem swapRegret_nonneg [Fintype E] [Nonempty E] (ℓ : ℕ → E → ℝ) (p : ℕ → PMF E) (T : ℕ) :
    0 ≤ swapRegret ℓ p T := by
  simpa only [swapRegretFor_id] using swapRegretFor_le_swapRegret ℓ p T id

/-- Swap regret dominates external regret, witnessed by constant transformations `fun _ ↦ e₀`. -/
theorem externalRegret_le_swapRegret [Fintype E] [Nonempty E] (ℓ : ℕ → E → ℝ) (p : ℕ → PMF E)
    (T : ℕ) :
    externalRegret ℓ p T ≤ swapRegret ℓ p T := by
  rw [externalRegret_le_iff]
  intro e₀
  rw [← swapRegretFor_const]
  exact swapRegretFor_le_swapRegret ℓ p T (fun _ ↦ e₀)

/-- For any time-invariant policy `fun _ ↦ q`, swap regret coincides with external regret. -/
theorem swapRegret_const_eq_externalRegret [Fintype E] [Nonempty E] (ℓ : ℕ → E → ℝ) (q : PMF E)
    (T : ℕ) :
    swapRegret ℓ (fun _ ↦ q) T = externalRegret ℓ (fun _ ↦ q) T := by
  apply le_antisymm _ (externalRegret_le_swapRegret ℓ (fun _ ↦ q) T)
  rw [swapRegret_le_iff]
  intro φ
  rw [swapRegretFor_def, externalRegret_def, cumSwappedLoss_const_policy]
  apply sub_le_sub_left
  set m := Finset.univ.inf' Finset.univ_nonempty (cumExpertLoss ℓ T)
  calc
    m = ∑ e : E, (q e).toReal * m := by rw [← Finset.sum_mul, pmf_sum_toReal_eq_one q, one_mul]
    _ ≤ ∑ e : E, (q e).toReal * cumExpertLoss ℓ T (φ e) :=
      Finset.sum_le_sum fun e _ ↦
        mul_le_mul_of_nonneg_left (Finset.inf'_le _ (Finset.mem_univ (φ e))) ENNReal.toReal_nonneg

/-- Epoch subadditivity of swap regret across concatenated horizons $T_1 + T_2$. -/
theorem swapRegret_add_le [Fintype E] [Nonempty E] (ℓ : ℕ → E → ℝ) (p : ℕ → PMF E)
    (T₁ T₂ : ℕ) :
    swapRegret ℓ p (T₁ + T₂) ≤
      swapRegret ℓ p T₁ + swapRegret (fun t ↦ ℓ (T₁ + t)) (fun t ↦ p (T₁ + t)) T₂ := by
  rw [swapRegret_le_iff]
  intro φ
  rw [swapRegretFor_add]
  exact add_le_add (swapRegretFor_le_swapRegret ℓ p T₁ φ)
    (swapRegretFor_le_swapRegret (fun t ↦ ℓ (T₁ + t)) (fun t ↦ p (T₁ + t)) T₂ φ)

/-- Strict separation between external regret and swap regret on two experts over horizon $2$ with
$[0, 1]$-valued losses: there exist $\ell : \mathbb{N} \to \mathrm{Fin}\,2 \to \mathbb{R}$ and
$p : \mathbb{N} \to \mathrm{PMF}(\mathrm{Fin}\,2)$ such that $\ell_t(e) \in [0, 1]$ everywhere,
external regret equals $1$, and swap regret equals $2$. -/
theorem exists_externalRegret_lt_swapRegret :
    ∃ (ℓ : ℕ → Fin 2 → ℝ) (p : ℕ → PMF (Fin 2)),
      (∀ t e, ℓ t e ∈ Set.Icc (0 : ℝ) 1) ∧
        externalRegret ℓ p 2 = 1 ∧ swapRegret ℓ p 2 = 2 := by
  let ℓ : ℕ → Fin 2 → ℝ := fun t e ↦
    if t = 0 then (if e = 0 then 1 else 0)
    else if t = 1 then (if e = 1 then 1 else 0)
    else 0
  let p : ℕ → PMF (Fin 2) := fun t ↦ if t = 0 then PMF.pure 0 else PMF.pure 1
  have hL : cumLearnerLoss ℓ p 2 = 2 := by
    rw [cumLearnerLoss_succ, cumLearnerLoss_succ, cumLearnerLoss_zero, Fin.sum_univ_two,
      Fin.sum_univ_two]
    norm_num [ℓ, p, PMF.pure_apply]
  refine ⟨ℓ, p, ?_, ?_, ?_⟩
  · intro t e
    dsimp only [ℓ]
    split_ifs <;> simp
  · have hE0 : cumExpertLoss ℓ 2 0 = 1 := by
      rw [cumExpertLoss_succ, cumExpertLoss_succ, cumExpertLoss_zero]
      simp [ℓ]
    have hE1 : cumExpertLoss ℓ 2 1 = 1 := by
      rw [cumExpertLoss_succ, cumExpertLoss_succ, cumExpertLoss_zero]
      simp [ℓ]
    apply le_antisymm
    · rw [externalRegret_le_iff]
      intro e
      fin_cases e
      · change cumLearnerLoss ℓ p 2 - cumExpertLoss ℓ 2 0 ≤ 1
        linarith
      · change cumLearnerLoss ℓ p 2 - cumExpertLoss ℓ 2 1 ≤ 1
        linarith
    · have h0 := sub_cumExpertLoss_le_externalRegret ℓ p 2 0
      linarith
  · apply le_antisymm
    · rw [swapRegret_le_iff]
      intro φ
      rw [swapRegretFor_def, hL]
      have hnonneg : 0 ≤ cumSwappedLoss ℓ p 2 φ := by
        rw [cumSwappedLoss_def]
        refine Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun e _ ↦ mul_nonneg
          ENNReal.toReal_nonneg ?_
        dsimp only [ℓ]
        split_ifs <;> norm_num
      linarith
    · let φ₀ : Fin 2 → Fin 2 := fun e ↦ if e = 0 then 1 else 0
      have hswap : cumSwappedLoss ℓ p 2 φ₀ = 0 := by
        rw [cumSwappedLoss_succ, cumSwappedLoss_succ, cumSwappedLoss_zero]
        simp [ℓ, p, φ₀]
      have hle := swapRegretFor_le_swapRegret ℓ p 2 φ₀
      rw [swapRegretFor_def, hL, hswap] at hle
      linarith

end SwapRegret

/-! ### Causal Full-Information Trajectories and Linear Swap Regret -/

section CausalFullInfoSwapRegret

/-- Joint trajectory law on $\mathrm{Fin}\,T \to \alpha$ generated sequentially from causal one-step
transition kernels `step : (t : Fin T) → (Fin t → α) → PMF α`. -/
noncomputable def causalTrajectoryPMF {α : Type*} :
    ∀ {T : ℕ}, ((t : Fin T) → (Fin t → α) → PMF α) → PMF (Fin T → α)
  | 0, _ => PMF.pure Fin.elim0
  | _ + 1, step =>
    (step 0 Fin.elim0).bind fun a₀ ↦
      (causalTrajectoryPMF fun t hist ↦ step t.succ (Fin.cons a₀ hist)).map (Fin.cons a₀)

/-- Over horizon $0$, `causalTrajectoryPMF` is the point mass at `Fin.elim0`. -/
@[simp, grind =]
lemma causalTrajectoryPMF_zero {α : Type*} (step : (t : Fin 0) → (Fin t → α) → PMF α) :
    causalTrajectoryPMF step = PMF.pure Fin.elim0 := by
  rfl

/-- Recursive unfolding of `ProbabilityTheory.causalTrajectoryPMF` on `T + 1` steps. -/
lemma causalTrajectoryPMF_succ {α : Type*} {T : ℕ}
    (step : (t : Fin (T + 1)) → (Fin t → α) → PMF α) :
    causalTrajectoryPMF step =
      (step 0 Fin.elim0).bind fun a₀ ↦
        (causalTrajectoryPMF fun t hist ↦ step t.succ (Fin.cons a₀ hist)).map (Fin.cons a₀) := by
  rfl

/-- Chain-rule factorization of `ProbabilityTheory.causalTrajectoryPMF`: the probability assigned to
any trajectory $\omega : \mathrm{Fin}\,T \to \alpha$ equals the product of the conditional one-step
probabilities given the strict prefixes $\omega_{< t}$. -/
theorem causalTrajectoryPMF_apply {α : Type*} {T : ℕ}
    (step : (t : Fin T) → (Fin t → α) → PMF α) (ω : Fin T → α) :
    causalTrajectoryPMF step ω =
      ∏ t : Fin T, step t (fun s : Fin t ↦ ω ⟨s.val, lt_trans s.isLt t.isLt⟩) (ω t) := by
  classical
  induction T with
  | zero =>
    have hω : ω = Fin.elim0 := funext fun i ↦ i.elim0
    simp [causalTrajectoryPMF_zero, hω]
  | succ T ih =>
    rw [causalTrajectoryPMF_succ, PMF.bind_apply, Fin.prod_univ_succ]
    have houter :
        (∑' a₀ : α,
          step 0 Fin.elim0 a₀ *
            ((causalTrajectoryPMF fun t hist ↦ step t.succ (Fin.cons a₀ hist)).map
              (Fin.cons a₀)) ω) =
          step 0 Fin.elim0 (ω 0) *
            ((causalTrajectoryPMF fun t hist ↦ step t.succ (Fin.cons (ω 0) hist)).map
              (Fin.cons (ω 0))) ω := by
      refine tsum_eq_single (ω 0) fun a₀ ha₀ ↦ ?_
      have hmap :
          ((causalTrajectoryPMF fun t hist ↦ step t.succ (Fin.cons a₀ hist)).map
            (Fin.cons a₀)) ω = 0 := by
        rw [PMF.map_apply, tsum_eq_zero_iff]
        intro hist
        have hne : ω ≠ Fin.cons a₀ hist := by
          intro hEq
          exact ha₀ (by simpa using (congr_fun hEq 0).symm)
        simp [hne]
      rw [hmap, mul_zero]
    rw [houter]
    have hinner :
        ((causalTrajectoryPMF fun t hist ↦ step t.succ (Fin.cons (ω 0) hist)).map
          (Fin.cons (ω 0))) ω =
          (causalTrajectoryPMF fun t hist ↦ step t.succ (Fin.cons (ω 0) hist)) (Fin.tail ω) := by
      rw [PMF.map_apply]
      refine (tsum_eq_single (Fin.tail ω) fun hist hhist ↦ ?_).trans ?_
      · have hne : ω ≠ Fin.cons (ω 0) hist := by
          intro hEq
          apply hhist
          have htail := congr_arg Fin.tail hEq
          simpa using htail.symm
        simp [hne]
      · simp [Fin.cons_self_tail]
    rw [hinner, ih]
    congr 1
    · congr 2
      funext s
      exact Fin.elim0 s
    · refine Finset.prod_congr rfl fun t _ ↦ ?_
      congr 2
      funext k
      refine Fin.cases ?_ ?_ k
      · rfl
      · intro s
        rfl

/-- Trajectory distribution on $\mathrm{Fin}\,T \to A$ induced by a causal full-information online
learner `alg` interacting sequentially with deterministic reward vectors
`R : Fin T → Fin d → ℝ`. -/
noncomputable def fullInfoTrajectoryPMF {d T : ℕ} {A : Finset (Fin d → ℝ)}
    (alg : (t : Fin T) → (Fin t → A) → (Fin t → Fin d → ℝ) → PMF A)
    (R : Fin T → Fin d → ℝ) : PMF (Fin T → A) :=
  causalTrajectoryPMF fun t histA ↦ alg t histA fun s : Fin t ↦ R ⟨s.val, lt_trans s.isLt t.isLt⟩

/-- Definitional unfolding of `ProbabilityTheory.fullInfoTrajectoryPMF`. -/
lemma fullInfoTrajectoryPMF_def {d T : ℕ} {A : Finset (Fin d → ℝ)}
    (alg : (t : Fin T) → (Fin t → A) → (Fin t → Fin d → ℝ) → PMF A)
    (R : Fin T → Fin d → ℝ) :
    fullInfoTrajectoryPMF alg R =
      causalTrajectoryPMF fun t histA ↦
        alg t histA fun s : Fin t ↦ R ⟨s.val, lt_trans s.isLt t.isLt⟩ := by
  rfl

/-- Chain-rule probability of a full-information action trajectory $\omega : \mathrm{Fin}\,T \to A$
against reward sequence $R$. -/
@[simp]
theorem fullInfoTrajectoryPMF_apply {d T : ℕ} {A : Finset (Fin d → ℝ)}
    (alg : (t : Fin T) → (Fin t → A) → (Fin t → Fin d → ℝ) → PMF A)
    (R : Fin T → Fin d → ℝ) (ω : Fin T → A) :
    fullInfoTrajectoryPMF alg R ω =
      ∏ t : Fin T,
        alg t (fun s : Fin t ↦ ω ⟨s.val, lt_trans s.isLt t.isLt⟩)
          (fun s : Fin t ↦ R ⟨s.val, lt_trans s.isLt t.isLt⟩) (ω t) :=
  causalTrajectoryPMF_apply _ ω

/-- Expected cumulative reward gain under action transformation $\varphi : A \to A$ for a causal
full-information learner `alg` facing reward sequence `R : Fin T → Fin d → ℝ`. -/
noncomputable def fullInfoSwapRegretFor {d T : ℕ} {A : Finset (Fin d → ℝ)}
    (alg : (t : Fin T) → (Fin t → A) → (Fin t → Fin d → ℝ) → PMF A)
    (R : Fin T → Fin d → ℝ) (φ : A → A) : ℝ :=
  ∑ ω : Fin T → A, (fullInfoTrajectoryPMF alg R ω).toReal *
    ∑ t : Fin T, (dotProduct (R t) (φ (ω t)).val - dotProduct (R t) (ω t).val)

/-- Definitional unfolding of `ProbabilityTheory.fullInfoSwapRegretFor`. -/
lemma fullInfoSwapRegretFor_def {d T : ℕ} {A : Finset (Fin d → ℝ)}
    (alg : (t : Fin T) → (Fin t → A) → (Fin t → Fin d → ℝ) → PMF A)
    (R : Fin T → Fin d → ℝ) (φ : A → A) :
    fullInfoSwapRegretFor alg R φ =
      ∑ ω : Fin T → A, (fullInfoTrajectoryPMF alg R ω).toReal *
        ∑ t : Fin T, (dotProduct (R t) (φ (ω t)).val - dotProduct (R t) (ω t).val) := by
  rfl

/-- Expected swap regret of `alg` against the identity transformation $\mathrm{id}$ vanishes. -/
@[simp, grind =]
lemma fullInfoSwapRegretFor_id {d T : ℕ} {A : Finset (Fin d → ℝ)}
    (alg : (t : Fin T) → (Fin t → A) → (Fin t → Fin d → ℝ) → PMF A)
    (R : Fin T → Fin d → ℝ) :
    fullInfoSwapRegretFor alg R id = 0 := by
  simp [fullInfoSwapRegretFor_def]

/-- Expected swap regret $\max_{\varphi : A \to A} \mathbb{E}_{\omega}[\sum_{t < T}
(\langle R_t, \varphi(\omega_t)\rangle - \langle R_t, \omega_t\rangle)]$ of a causal
full-information learner `alg` on a nonempty finite action set $A \subseteq \mathbb{R}^d$. -/
noncomputable def fullInfoSwapRegret {d T : ℕ} {A : Finset (Fin d → ℝ)} (hA : A.Nonempty)
    (alg : (t : Fin T) → (Fin t → A) → (Fin t → Fin d → ℝ) → PMF A)
    (R : Fin T → Fin d → ℝ) : ℝ := by
  classical
  have : Nonempty A := hA.to_subtype
  exact Finset.univ.sup' Finset.univ_nonempty (fullInfoSwapRegretFor alg R)

/-- `fullInfoSwapRegret` dominates `fullInfoSwapRegretFor alg R φ` for every $\varphi : A \to A$. -/
lemma fullInfoSwapRegretFor_le_fullInfoSwapRegret {d T : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : A.Nonempty) (alg : (t : Fin T) → (Fin t → A) → (Fin t → Fin d → ℝ) → PMF A)
    (R : Fin T → Fin d → ℝ) (φ : A → A) :
    fullInfoSwapRegretFor alg R φ ≤ fullInfoSwapRegret hA alg R := by
  classical
  have : Nonempty A := hA.to_subtype
  change fullInfoSwapRegretFor alg R φ ≤
    Finset.univ.sup' Finset.univ_nonempty (fullInfoSwapRegretFor alg R)
  exact Finset.le_sup' (fullInfoSwapRegretFor alg R) (Finset.mem_univ φ)

/-- Some transformation $\varphi : A \to A$ attains `fullInfoSwapRegret hA alg R`. -/
lemma exists_swap_fullInfoSwapRegret_eq {d T : ℕ} {A : Finset (Fin d → ℝ)} (hA : A.Nonempty)
    (alg : (t : Fin T) → (Fin t → A) → (Fin t → Fin d → ℝ) → PMF A)
    (R : Fin T → Fin d → ℝ) :
    ∃ φ : A → A, fullInfoSwapRegret hA alg R = fullInfoSwapRegretFor alg R φ := by
  classical
  have : Nonempty A := hA.to_subtype
  obtain ⟨φ, _, hφ⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fullInfoSwapRegretFor alg R)
  exact ⟨φ, hφ⟩

/-- Universal upper-bound characterization of `ProbabilityTheory.fullInfoSwapRegret`. -/
lemma fullInfoSwapRegret_le_iff {d T : ℕ} {A : Finset (Fin d → ℝ)} (hA : A.Nonempty)
    {alg : (t : Fin T) → (Fin t → A) → (Fin t → Fin d → ℝ) → PMF A}
    {R : Fin T → Fin d → ℝ} {B : ℝ} :
    fullInfoSwapRegret hA alg R ≤ B ↔ ∀ φ : A → A, fullInfoSwapRegretFor alg R φ ≤ B := by
  refine ⟨fun h φ ↦ (fullInfoSwapRegretFor_le_fullInfoSwapRegret hA alg R φ).trans h, fun h ↦ ?_⟩
  obtain ⟨φ, hφ⟩ := exists_swap_fullInfoSwapRegret_eq hA alg R
  exact hφ ▸ h φ

/-- Explicit `Finset.sup'` representation of `ProbabilityTheory.fullInfoSwapRegret`. -/
lemma fullInfoSwapRegret_def {d T : ℕ} {A : Finset (Fin d → ℝ)} [DecidableEq A]
    (hA : A.Nonempty) (alg : (t : Fin T) → (Fin t → A) → (Fin t → Fin d → ℝ) → PMF A)
    (R : Fin T → Fin d → ℝ) :
    fullInfoSwapRegret hA alg R =
      have : Nonempty (A → A) := ⟨id⟩
      Finset.univ.sup' Finset.univ_nonempty (fullInfoSwapRegretFor alg R) := by
  have : Nonempty (A → A) := ⟨id⟩
  apply le_antisymm
  · exact (fullInfoSwapRegret_le_iff hA).mpr fun φ ↦
      Finset.le_sup' (fullInfoSwapRegretFor alg R) (Finset.mem_univ φ)
  · exact (Finset.sup'_le_iff _ _).mpr fun φ _ ↦
      fullInfoSwapRegretFor_le_fullInfoSwapRegret hA alg R φ

/-- Full-information swap regret is always nonnegative. -/
theorem fullInfoSwapRegret_nonneg {d T : ℕ} {A : Finset (Fin d → ℝ)} (hA : A.Nonempty)
    (alg : (t : Fin T) → (Fin t → A) → (Fin t → Fin d → ℝ) → PMF A)
    (R : Fin T → Fin d → ℝ) :
    0 ≤ fullInfoSwapRegret hA alg R := by
  simpa only [fullInfoSwapRegretFor_id] using
    fullInfoSwapRegretFor_le_fullInfoSwapRegret hA alg R id

end CausalFullInfoSwapRegret

end ProbabilityTheory
