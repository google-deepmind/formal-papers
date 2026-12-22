module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Finite-Horizon Markov Decision Processes: Prefix Laws, Bellman Optimality, and Markov Reduction

Foundations for finite-horizon Markov decision processes on discrete state and action spaces
directly over `PMF`:

1. **History-dependent and Markov policies**: `PaperLib.ProbabilityTheory.HistoryPolicy`,
   `PaperLib.ProbabilityTheory.MarkovPolicy`, and
   `PaperLib.ProbabilityTheory.MarkovPolicy.toHistoryPolicy`.
2. **Induced prefix and path distributions**: recursive stage-$t$ trajectory prefix law
   `PaperLib.ProbabilityTheory.mdpPrefixPMF`, path law `PaperLib.ProbabilityTheory.mdpPathPMF` over
   `Fin T → S`, prefix-projection consistency (`PaperLib.ProbabilityTheory.map_init_mdpPrefixPMF`,
   `PaperLib.ProbabilityTheory.map_last_mdpPrefixPMF_zero`,
   `PaperLib.ProbabilityTheory.map_castLE_mdpPathPMF`), and single-step `Fin.snoc` factorization
   (`PaperLib.ProbabilityTheory.mdpPrefixPMF_snoc`,
   `PaperLib.ProbabilityTheory.mdpPrefixPMF_toReal_snoc`).
3. **Finite-horizon expected cost and backward Bellman optimality**: stage and total costs
   (`PaperLib.ProbabilityTheory.fhStageCost`, `PaperLib.ProbabilityTheory.fhTotalCost`,
   `PaperLib.ProbabilityTheory.fhTotalCost_eq_path_sum`), backward dynamic programming value
   `PaperLib.ProbabilityTheory.fhBellmanValue`, greedy Markov policies
   (`PaperLib.ProbabilityTheory.IsFiniteHorizonGreedy`,
   `PaperLib.ProbabilityTheory.fhGreedyPolicy`), the verification inequality
   `PaperLib.ProbabilityTheory.fhBellmanValue_le_fhTotalCost`, and exact optimality of greedy
   Markov policies over all history-dependent policies
   (`PaperLib.ProbabilityTheory.fhTotalCost_eq_of_isFiniteHorizonGreedy`,
   `PaperLib.ProbabilityTheory.fhTotalCost_le_of_isFiniteHorizonGreedy`).
4. **Conditional transition characterization and Markov reduction**: identification of consistent
   prefix-law families obeying the one-step conditional transition law on nonzero-probability
   prefixes with `mdpPrefixPMF` (`PaperLib.ProbabilityTheory.mdpPrefixPMF_eq_of_cond`,
   `PaperLib.ProbabilityTheory.mdpPrefixPMF_eq_iff_cond`,
   `PaperLib.ProbabilityTheory.fhTotalCost_eq_of_cond_cost`), plus positive greedy-optimality and
   strictly suboptimal policy witnesses on `Fin 2`.

## Main declarations

- `PaperLib.ProbabilityTheory.HistoryPolicy`, `PaperLib.ProbabilityTheory.MarkovPolicy`,
  `PaperLib.ProbabilityTheory.MarkovPolicy.toHistoryPolicy`: history-dependent and Markov policies.
- `PaperLib.ProbabilityTheory.mdpPrefixPMF`, `PaperLib.ProbabilityTheory.mdpPathPMF`,
  `PaperLib.ProbabilityTheory.map_init_mdpPrefixPMF`,
  `PaperLib.ProbabilityTheory.map_last_mdpPrefixPMF_zero`,
  `PaperLib.ProbabilityTheory.mdpPrefixPMF_toReal_snoc`,
  `PaperLib.ProbabilityTheory.map_castLE_mdpPathPMF`: induced prefix and trajectory probability
  mass functions.
- `PaperLib.ProbabilityTheory.fhStageCost`, `PaperLib.ProbabilityTheory.fhTotalCost`,
  `PaperLib.ProbabilityTheory.fhTotalCost_eq_path_sum`: stagewise and total expected
  finite-horizon costs.
- `PaperLib.ProbabilityTheory.fhBellmanValue`, `PaperLib.ProbabilityTheory.IsFiniteHorizonGreedy`,
  `PaperLib.ProbabilityTheory.fhGreedyPolicy`,
  `PaperLib.ProbabilityTheory.fhBellmanValue_le_fhTotalCost`,
  `PaperLib.ProbabilityTheory.fhTotalCost_eq_of_isFiniteHorizonGreedy`,
  `PaperLib.ProbabilityTheory.fhTotalCost_le_of_isFiniteHorizonGreedy`: backward Bellman values,
  greedy Markov policies, and optimality over all history-dependent policies.
- `PaperLib.ProbabilityTheory.mdpPrefixPMF_eq_of_cond`,
  `PaperLib.ProbabilityTheory.mdpPrefixPMF_eq_iff_cond`,
  `PaperLib.ProbabilityTheory.fhTotalCost_eq_of_cond_cost`: conditional characterization of
  `mdpPrefixPMF` and total-cost equivalence for Markov reduction.
- `PaperLib.ProbabilityTheory.exists_isFiniteHorizonGreedy_fin_two`,
  `PaperLib.ProbabilityTheory.exists_suboptimal_historyPolicy_fin_two`: `Fin 2` witnesses.

## References

* Jalal Arabneydi, Aditya Mahajan, *Team Optimal Control of Coupled Major-Minor Subsystems with
  Mean-Field Sharing*, arXiv:2012.02401 (2020) (source licensed under CC BY 4.0).
-/

public section
open scoped BigOperators ENNReal

open ProbabilityTheory

namespace PaperLib.ProbabilityTheory

/-! ### History-Dependent and Markov Policies -/

section Policies

/-- History-dependent deterministic policy over horizon $T$: at stage $t$, maps the state
history $h \in S^{t + 1}$ to an action in $A$. -/
abbrev HistoryPolicy (S A : Type*) (T : ℕ) : Type _ :=
  (t : Fin T) → (Fin (t.val + 1) → S) → A

/-- Markov deterministic policy over horizon $T$: at stage $t$, maps the current state $s \in S$
to an action in $A$. -/
abbrev MarkovPolicy (S A : Type*) (T : ℕ) : Type _ :=
  Fin T → S → A

/-- View a Markov policy $\pi$ as a history-dependent policy evaluating $\pi_t$ at the current
state $h(\mathrm{last}(t))$. -/
def MarkovPolicy.toHistoryPolicy {S A : Type*} {T : ℕ} (π : MarkovPolicy S A T) :
    HistoryPolicy S A T :=
  fun t h ↦ π t (h (Fin.last t.val))

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.MarkovPolicy.toHistoryPolicy`. -/
lemma MarkovPolicy.toHistoryPolicy_def {S A : Type*} {T : ℕ} (π : MarkovPolicy S A T) :
    π.toHistoryPolicy = fun t h ↦ π t (h (Fin.last t.val)) := by rfl

/-- Evaluation formula for `PaperLib.ProbabilityTheory.MarkovPolicy.toHistoryPolicy`. -/
@[simp, grind =]
lemma MarkovPolicy.toHistoryPolicy_apply {S A : Type*} {T : ℕ} (π : MarkovPolicy S A T)
    (t : Fin T) (h : Fin (t.val + 1) → S) :
    π.toHistoryPolicy t h = π t (h (Fin.last t.val)) := by rfl

end Policies

noncomputable section

/-! ### Prefix and Trajectory Distributions -/

section PrefixAndPathPMF

variable {S A : Type*} {T : ℕ} (μ₀ : PMF S) (P : Fin T → S → A → PMF S)
  (ψ : HistoryPolicy S A T)

/-- Probability mass function on state prefixes $S^{t + 1}$ at stage $t < T$ induced by initial
distribution $\mu_0$, controlled kernel $P$, and history-dependent policy $\psi$. -/
def mdpPrefixPMF (t : Fin T) : PMF (Fin (t.val + 1) → S) :=
  Nat.rec
    (motive := fun n ↦ n < T → PMF (Fin (n + 1) → S))
    (fun _ ↦ μ₀.map (fun s₀ _ ↦ s₀))
    (fun k ih hk ↦
      let hk0 : k < T := Nat.lt_of_succ_lt hk
      (ih hk0).bind fun h ↦
        (P ⟨k, hk0⟩ (h (Fin.last k)) (ψ ⟨k, hk0⟩ h)).map (Fin.snoc h))
    t.val t.isLt

/-- Base formula for `mdpPrefixPMF` at stage $0$. -/
lemma mdpPrefixPMF_zero [NeZero T] :
    mdpPrefixPMF μ₀ P ψ 0 = μ₀.map (fun s₀ _ ↦ s₀) := by rfl

/-- Base formula for `mdpPrefixPMF` at `⟨0, h0⟩` without `[NeZero T]`. -/
lemma mdpPrefixPMF_mk_zero (h0 : 0 < T) :
    mdpPrefixPMF μ₀ P ψ ⟨0, h0⟩ = μ₀.map (fun s₀ _ ↦ s₀) := by rfl

/-- One-step recursive formula for `mdpPrefixPMF` at stage $k + 1 < T$. -/
lemma mdpPrefixPMF_succ {k : ℕ} (hk : k + 1 < T) :
    mdpPrefixPMF μ₀ P ψ ⟨k + 1, hk⟩ =
      (mdpPrefixPMF μ₀ P ψ ⟨k, Nat.lt_of_succ_lt hk⟩).bind fun h ↦
        (P ⟨k, Nat.lt_of_succ_lt hk⟩ (h (Fin.last k))
          (ψ ⟨k, Nat.lt_of_succ_lt hk⟩ h)).map (Fin.snoc h) := by rfl

/-- Projecting `mdpPrefixPMF` at stage $k + 1$ onto its first $k + 1$ coordinates via `Fin.init`
recovers `mdpPrefixPMF` at stage $k$. -/
@[simp]
lemma map_init_mdpPrefixPMF {k : ℕ} (hk : k + 1 < T) :
    (mdpPrefixPMF μ₀ P ψ ⟨k + 1, hk⟩).map Fin.init =
      mdpPrefixPMF μ₀ P ψ ⟨k, Nat.lt_of_succ_lt hk⟩ := by
  rw [mdpPrefixPMF_succ, PMF.map_bind]
  refine (congr_arg _ (funext fun h ↦ ?_)).trans (PMF.bind_pure _)
  rw [PMF.map_comp]
  have hconst : Fin.init ∘ Fin.snoc (α := fun _ ↦ S) h = Function.const S h :=
    funext fun s' ↦ by simp
  rw [hconst, PMF.map_const]

/-- Projecting `mdpPrefixPMF` at stage $0$ onto its initial coordinate recovers $\mu_0$. -/
lemma map_last_mdpPrefixPMF_zero [NeZero T] :
    (mdpPrefixPMF μ₀ P ψ 0).map (fun h ↦ h (Fin.last 0)) = μ₀ := by
  rw [mdpPrefixPMF_zero, PMF.map_comp]; exact PMF.map_id μ₀

/-- Exact `ENNReal` transition factorization of `mdpPrefixPMF` along `Fin.snoc h s'`. -/
lemma mdpPrefixPMF_snoc {k : ℕ} (hk : k + 1 < T) (h : Fin (k + 1) → S) (s' : S) :
    mdpPrefixPMF μ₀ P ψ ⟨k + 1, hk⟩ (Fin.snoc h s') =
      mdpPrefixPMF μ₀ P ψ ⟨k, Nat.lt_of_succ_lt hk⟩ h *
        P ⟨k, Nat.lt_of_succ_lt hk⟩ (h (Fin.last k)) (ψ ⟨k, Nat.lt_of_succ_lt hk⟩ h) s' := by
  classical
  rw [mdpPrefixPMF_succ, PMF.bind_apply, tsum_eq_single h]
  · rw [PMF.map_apply, tsum_eq_single s']
    · simp
    · intro b hb; simp [Fin.snoc_inj, Ne.symm hb]
  · intro h' hh
    rw [PMF.map_apply, mul_eq_zero]
    right
    exact tsum_eq_zero_iff.mpr fun y ↦
      ite_eq_right fun heq ↦ (hh (Fin.snoc_inj.mp heq).1.symm).elim

/-- Exact real-valued transition factorization of `mdpPrefixPMF` along `Fin.snoc h s'`. -/
lemma mdpPrefixPMF_toReal_snoc {k : ℕ} (hk : k + 1 < T) (h : Fin (k + 1) → S) (s' : S) :
    (mdpPrefixPMF μ₀ P ψ ⟨k + 1, hk⟩ (Fin.snoc h s')).toReal =
      (mdpPrefixPMF μ₀ P ψ ⟨k, Nat.lt_of_succ_lt hk⟩ h).toReal *
        (P ⟨k, Nat.lt_of_succ_lt hk⟩ (h (Fin.last k))
          (ψ ⟨k, Nat.lt_of_succ_lt hk⟩ h) s').toReal := by
  rw [mdpPrefixPMF_snoc, ENNReal.toReal_mul]

/-- Full trajectory probability mass function on `Fin T → S` for a nonzero horizon `T`. -/
def mdpPathPMF [NeZero T] : PMF (Fin T → S) :=
  (mdpPrefixPMF μ₀ P ψ ⟨T - 1, Nat.sub_lt (NeZero.pos T) Nat.one_pos⟩).map
    fun h i ↦ h (i.cast (Nat.sub_add_cancel (NeZero.pos T)).symm)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.mdpPathPMF`. -/
lemma mdpPathPMF_def [NeZero T] :
    mdpPathPMF μ₀ P ψ =
      (mdpPrefixPMF μ₀ P ψ ⟨T - 1, Nat.sub_lt (NeZero.pos T) Nat.one_pos⟩).map
        fun h i ↦ h (i.cast (Nat.sub_add_cancel (NeZero.pos T)).symm) := by rfl

private lemma map_castLE_mdpPrefixPMF :
    ∀ {k m : ℕ} (hmk : m ≤ k) (hk : k < T),
      (mdpPrefixPMF μ₀ P ψ ⟨k, hk⟩).map
        (fun x (i : Fin (m + 1)) ↦ x (Fin.castLE (Nat.succ_le_succ hmk) i)) =
        mdpPrefixPMF μ₀ P ψ ⟨m, lt_of_le_of_lt hmk hk⟩
  | 0, m, hmk, hk => by
    obtain rfl : m = 0 := Nat.le_zero.mp hmk
    have hid : (fun (x : Fin 1 → S) (i : Fin 1) ↦
        x (Fin.castLE (Nat.succ_le_succ hmk) i)) = id :=
      funext fun x ↦ funext fun i ↦ congr_arg x (Fin.ext rfl)
    rw [hid, PMF.map_id]
  | k + 1, m, hmk, hk => by
    rcases eq_or_lt_of_le hmk with rfl | hlt
    · have hid : (fun (x : Fin (k + 2) → S) (i : Fin (k + 2)) ↦
          x (Fin.castLE (Nat.succ_le_succ hmk) i)) = id :=
        funext fun x ↦ funext fun i ↦ congr_arg x (Fin.ext rfl)
      rw [hid, PMF.map_id]
    · have hmk' : m ≤ k := Nat.lt_succ_iff.mp hlt
      have hstep : (fun (x : Fin (k + 2) → S) (i : Fin (m + 1)) ↦
          x (Fin.castLE (Nat.succ_le_succ hmk) i)) =
          (fun (y : Fin (k + 1) → S) (i : Fin (m + 1)) ↦
            y (Fin.castLE (Nat.succ_le_succ hmk') i)) ∘ Fin.init := by
        funext x i; exact congr_arg x (Fin.ext rfl)
      rw [hstep, ← PMF.map_comp, map_init_mdpPrefixPMF μ₀ P ψ hk]
      exact map_castLE_mdpPrefixPMF hmk' (Nat.lt_of_succ_lt hk)

/-- Projecting `mdpPathPMF` onto the first $t + 1$ coordinates via `Fin.castLE` recovers
`mdpPrefixPMF` at stage $t$. -/
lemma map_castLE_mdpPathPMF [NeZero T] (t : Fin T) :
    (mdpPathPMF μ₀ P ψ).map (fun x (i : Fin (t.val + 1)) ↦ x (Fin.castLE t.isLt i)) =
      mdpPrefixPMF μ₀ P ψ t := by
  have hle : t.val ≤ T - 1 := Nat.le_pred_of_lt t.isLt
  have hcomp :
      (fun (x : Fin T → S) (i : Fin (t.val + 1)) ↦ x (Fin.castLE t.isLt i)) ∘
        (fun (h : Fin (T - 1 + 1) → S) (j : Fin T) ↦
          h (j.cast (Nat.sub_add_cancel (NeZero.pos T)).symm)) =
        fun h i ↦ h (Fin.castLE (Nat.succ_le_succ hle) i) := by
    funext h i; exact congr_arg h (Fin.ext rfl)
  rw [mdpPathPMF_def, PMF.map_comp, hcomp]
  exact map_castLE_mdpPrefixPMF μ₀ P ψ hle (Nat.sub_lt (NeZero.pos T) Nat.one_pos)

end PrefixAndPathPMF

/-! ### Stage Cost, Total Cost, and Path-Space Representation -/

section CostDefinitions

variable {S A : Type*} [Fintype S] {T : ℕ} (μ₀ : PMF S) (P : Fin T → S → A → PMF S)
  (c : Fin T → S → A → ℝ) (ψ : HistoryPolicy S A T)

/-- Expected stage-$t$ cost under initial distribution $\mu_0$, kernel $P$, and history policy
$\psi$. -/
def fhStageCost (t : Fin T) : ℝ :=
  ∑ h : Fin (t.val + 1) → S, (mdpPrefixPMF μ₀ P ψ t h).toReal * c t (h (Fin.last t.val)) (ψ t h)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.fhStageCost`. -/
lemma fhStageCost_def (t : Fin T) :
    fhStageCost μ₀ P c ψ t =
      ∑ h : Fin (t.val + 1) → S,
        (mdpPrefixPMF μ₀ P ψ t h).toReal * c t (h (Fin.last t.val)) (ψ t h) := by
  rfl

/-- Total expected finite-horizon cost $\sum_{t=0}^{T-1} \mathbb{E}[c_t(X_t, \psi_t(H_t))]$. -/
def fhTotalCost : ℝ := ∑ t : Fin T, fhStageCost μ₀ P c ψ t

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.fhTotalCost`. -/
lemma fhTotalCost_def : fhTotalCost μ₀ P c ψ = ∑ t : Fin T, fhStageCost μ₀ P c ψ t := by rfl

private lemma fhTotalCost_eq_sum_range :
    fhTotalCost μ₀ P c ψ =
      ∑ k ∈ Finset.range T, if hk : k < T then fhStageCost μ₀ P c ψ ⟨k, hk⟩ else 0 := by
  rw [fhTotalCost_def, Finset.sum_range]
  exact Finset.sum_congr rfl fun t _ ↦ by simp [t.isLt]

/-- Pathwise expectation identity expressing `fhTotalCost` as the expectation of the cumulative
trajectory cost under `mdpPathPMF`. -/
theorem fhTotalCost_eq_path_sum [NeZero T] :
    fhTotalCost μ₀ P c ψ =
      ∑ x : Fin T → S, (mdpPathPMF μ₀ P ψ x).toReal *
        ∑ t : Fin T, c t (x t) (ψ t fun i ↦ x (Fin.castLE t.isLt i)) := by
  classical
  have hstage : ∀ t : Fin T,
      fhStageCost μ₀ P c ψ t =
        ∑ x : Fin T → S, (mdpPathPMF μ₀ P ψ x).toReal *
          c t (x t) (ψ t fun i ↦ x (Fin.castLE t.isLt i)) := fun t ↦ by
    let proj : (Fin T → S) → (Fin (t.val + 1) → S) := fun x i ↦ x (Fin.castLE t.isLt i)
    have hproj_last : ∀ x : Fin T → S, proj x (Fin.last t.val) = x t :=
      fun x ↦ congr_arg x (Fin.ext rfl)
    have hm : ∀ h : Fin (t.val + 1) → S,
        (mdpPrefixPMF μ₀ P ψ t h).toReal =
          ∑ x : Fin T → S, if h = proj x then (mdpPathPMF μ₀ P ψ x).toReal else 0 := fun h ↦ by
      rw [← map_castLE_mdpPathPMF μ₀ P ψ t, PMF.map_apply, tsum_fintype,
        ENNReal.toReal_sum (fun x _ ↦ by
          split_ifs
          · exact (mdpPathPMF μ₀ P ψ).apply_ne_top x
          · exact ENNReal.zero_ne_top)]
      refine Finset.sum_congr rfl fun x _ ↦ ?_; split_ifs <;> simp
    rw [fhStageCost_def]; simp_rw [hm, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hite : ∀ h : Fin (t.val + 1) → S,
        (if h = proj x then (mdpPathPMF μ₀ P ψ x).toReal else 0) *
          c t (h (Fin.last t.val)) (ψ t h) =
          if h = proj x then
            (mdpPathPMF μ₀ P ψ x).toReal * c t (h (Fin.last t.val)) (ψ t h)
          else 0 := fun h ↦ by split_ifs <;> ring
    simp_rw [hite]
    rw [Finset.sum_ite_eq' Finset.univ (proj x)
      (fun h ↦ (mdpPathPMF μ₀ P ψ x).toReal * c t (h (Fin.last t.val)) (ψ t h))]
    simp [proj, hproj_last x]
  rw [fhTotalCost_def]; simp_rw [hstage]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm

end CostDefinitions

/-! ### Backward Bellman Value, Greedy Policies, and Optimality -/

section BellmanValue

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] {T : ℕ}
  (P : Fin T → S → A → PMF S) (c : Fin T → S → A → ℝ)

/-- Optimal finite-horizon Bellman value function $V_t(s)$ defined by backward dynamic
programming from $V_T \equiv 0$. -/
def fhBellmanValue : Fin (T + 1) → S → ℝ :=
  Fin.reverseInduction (fun _ ↦ 0) fun t v s ↦
    Finset.univ.inf' Finset.univ_nonempty fun a ↦
      c t s a + ∑ s' : S, (P t s a s').toReal * v s'

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.fhBellmanValue`. -/
lemma fhBellmanValue_def : fhBellmanValue P c =
    Fin.reverseInduction (fun _ ↦ 0) fun t v s ↦ Finset.univ.inf' Finset.univ_nonempty fun a ↦
      c t s a + ∑ s' : S, (P t s a s').toReal * v s' := by rfl

/-- Terminal Bellman value $V_T(s) = 0$ at `Fin.last T`. -/
@[simp, grind =]
lemma fhBellmanValue_last (s : S) : fhBellmanValue P c (Fin.last T) s = 0 := by
  simp [fhBellmanValue]

/-- Backward dynamic programming recursion at stage `t.castSucc` ($t < T$). -/
lemma fhBellmanValue_castSucc (t : Fin T) (s : S) :
    fhBellmanValue P c t.castSucc s = Finset.univ.inf' Finset.univ_nonempty fun a ↦
      c t s a + ∑ s' : S, (P t s a s').toReal * fhBellmanValue P c t.succ s' := by
  simp [fhBellmanValue]

/-- Bellman inequality: every action $a \in A$ has value-to-go at least `fhBellmanValue`. -/
lemma fhBellmanValue_le (t : Fin T) (s : S) (a : A) :
    fhBellmanValue P c t.castSucc s ≤
      c t s a + ∑ s' : S, (P t s a s').toReal * fhBellmanValue P c t.succ s' := by
  rw [fhBellmanValue_castSucc]; exact Finset.inf'_le _ (Finset.mem_univ a)

/-- A Markov policy $\pi$ is finite-horizon greedy if $\pi_t(s)$ attains the Bellman minimum
at every stage $t < T$ and state $s \in S$. -/
def IsFiniteHorizonGreedy (π : MarkovPolicy S A T) : Prop :=
  ∀ (t : Fin T) (s : S),
    c t s (π t s) + ∑ s' : S, (P t s (π t s) s').toReal * fhBellmanValue P c t.succ s' =
      fhBellmanValue P c t.castSucc s

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsFiniteHorizonGreedy`. -/
lemma isFiniteHorizonGreedy_def (π : MarkovPolicy S A T) :
    IsFiniteHorizonGreedy P c π =
      (∀ (t : Fin T) (s : S),
        c t s (π t s) + ∑ s' : S, (P t s (π t s) s').toReal * fhBellmanValue P c t.succ s' =
          fhBellmanValue P c t.castSucc s) := by rfl

/-- Pointwise optimality characterization of `PaperLib.ProbabilityTheory.IsFiniteHorizonGreedy`. -/
@[grind =]
lemma isFiniteHorizonGreedy_iff {π : MarkovPolicy S A T} :
    IsFiniteHorizonGreedy P c π ↔
      ∀ (t : Fin T) (s : S),
        c t s (π t s) + ∑ s' : S, (P t s (π t s) s').toReal * fhBellmanValue P c t.succ s' =
          fhBellmanValue P c t.castSucc s := by rfl

/-- Equivalent action-comparison characterization of
`PaperLib.ProbabilityTheory.IsFiniteHorizonGreedy`. -/
lemma isFiniteHorizonGreedy_iff_forall {π : MarkovPolicy S A T} :
    IsFiniteHorizonGreedy P c π ↔
      ∀ (t : Fin T) (s : S) (a : A),
        c t s (π t s) + ∑ s' : S, (P t s (π t s) s').toReal * fhBellmanValue P c t.succ s' ≤
          c t s a + ∑ s' : S, (P t s a s').toReal * fhBellmanValue P c t.succ s' := by
  refine ⟨fun h t s a ↦ (h t s).le.trans (fhBellmanValue_le P c t s a), fun h t s ↦ ?_⟩
  refine le_antisymm ?_ (fhBellmanValue_le P c t s (π t s))
  rw [fhBellmanValue_castSucc]
  exact Finset.le_inf' Finset.univ_nonempty _ fun a _ ↦ h t s a

/-- Canonical Markov greedy policy selecting a Bellman-optimal action at each stage $t$ and state
$s$. -/
def fhGreedyPolicy : MarkovPolicy S A T :=
  fun t s ↦
    (Finset.exists_mem_eq_inf' Finset.univ_nonempty fun a : A ↦
      c t s a + ∑ s' : S, (P t s a s').toReal * fhBellmanValue P c t.succ s').choose

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.fhGreedyPolicy`. -/
lemma fhGreedyPolicy_def :
    fhGreedyPolicy P c = fun t s ↦
      (Finset.exists_mem_eq_inf' Finset.univ_nonempty fun a : A ↦
        c t s a + ∑ s' : S, (P t s a s').toReal * fhBellmanValue P c t.succ s').choose := by rfl

/-- `fhGreedyPolicy P c` is finite-horizon greedy. -/
theorem isFiniteHorizonGreedy_fhGreedyPolicy :
    IsFiniteHorizonGreedy P c (fhGreedyPolicy P c) := fun t s ↦ by
  rw [fhBellmanValue_castSucc]
  exact ((Finset.exists_mem_eq_inf' Finset.univ_nonempty fun a : A ↦
    c t s a + ∑ s' : S, (P t s a s').toReal * fhBellmanValue P c t.succ s').choose_spec).2.symm

/-- Existence of a finite-horizon greedy Markov policy on any nonempty finite action space. -/
theorem exists_isFiniteHorizonGreedy :
    ∃ π : MarkovPolicy S A T, IsFiniteHorizonGreedy P c π :=
  ⟨fhGreedyPolicy P c, isFiniteHorizonGreedy_fhGreedyPolicy P c⟩

end BellmanValue

section BellmanOptimality

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] {T : ℕ}
  (μ₀ : PMF S) (P : Fin T → S → A → PMF S) (c : Fin T → S → A → ℝ)

private def stageBellmanExp (ψ : HistoryPolicy S A T) (k : ℕ) : ℝ :=
  if hk : k < T then
    ∑ h : Fin (k + 1) → S,
      (mdpPrefixPMF μ₀ P ψ ⟨k, hk⟩ h).toReal *
        fhBellmanValue P c ⟨k, Nat.lt_succ_of_lt hk⟩ (h (Fin.last k))
  else 0

private lemma stageBellmanExp_zero (ψ : HistoryPolicy S A T) :
    stageBellmanExp μ₀ P c ψ 0 = ∑ s : S, (μ₀ s).toReal * fhBellmanValue P c 0 s := by
  classical
  by_cases h0 : 0 < T
  · simp only [stageBellmanExp, h0, ↓reduceDIte]
    have hmass : ∀ h : Fin 1 → S, (mdpPrefixPMF μ₀ P ψ ⟨0, h0⟩ h).toReal = (μ₀ (h 0)).toReal :=
      fun h ↦ by
        rw [mdpPrefixPMF_mk_zero, PMF.map_apply, tsum_eq_single (h 0)]
        · have hconst : h = fun _ ↦ h 0 := funext fun i ↦ congr_arg h (Fin.fin_one_eq_zero i)
          simp [← hconst]
        · intro s₀ hs₀
          have hne : h ≠ fun _ ↦ s₀ := fun heq ↦ hs₀ (congr_fun heq 0).symm
          exact ite_eq_right fun heq ↦ (hne heq).elim
    have hcongr :
        ∑ h : Fin 1 → S,
          (mdpPrefixPMF μ₀ P ψ ⟨0, h0⟩ h).toReal *
            fhBellmanValue P c ⟨0, Nat.lt_succ_of_lt h0⟩ (h (Fin.last 0)) =
          ∑ h : Fin 1 → S, (μ₀ (h 0)).toReal * fhBellmanValue P c 0 (h 0) :=
      Finset.sum_congr rfl fun h _ ↦ by rw [hmass h]; rfl
    rw [hcongr]
    exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) S) _
      (fun s₀ ↦ (μ₀ s₀).toReal * fhBellmanValue P c 0 s₀) fun _ ↦ rfl
  · have hlast : (0 : Fin (T + 1)) = Fin.last T :=
      Fin.ext (by simp [Nat.eq_zero_of_not_pos h0])
    simp [stageBellmanExp, h0, hlast, fhBellmanValue_last]

private lemma stageBellmanExp_tail_eq (ψ : HistoryPolicy S A T) {k : ℕ} (hk : k < T) :
    ∑ h : Fin (k + 1) → S, ∑ s' : S,
        (mdpPrefixPMF μ₀ P ψ ⟨k, hk⟩ h).toReal *
          (P ⟨k, hk⟩ (h (Fin.last k)) (ψ ⟨k, hk⟩ h) s').toReal *
          fhBellmanValue P c ⟨k + 1, Nat.succ_lt_succ hk⟩ s' =
      stageBellmanExp μ₀ P c ψ (k + 1) := by
  by_cases hk1 : k + 1 < T
  · simp only [stageBellmanExp, hk1, ↓reduceDIte]
    let g : (Fin (k + 2) → S) → ℝ := fun h' ↦
      (mdpPrefixPMF μ₀ P ψ ⟨k + 1, hk1⟩ h').toReal *
        fhBellmanValue P c ⟨k + 1, Nat.lt_succ_of_lt hk1⟩ (h' (Fin.last (k + 1)))
    have hsnoc_sum :
        ∑ h' : Fin (k + 2) → S, g h' =
          ∑ h : Fin (k + 1) → S, ∑ s' : S,
            (mdpPrefixPMF μ₀ P ψ ⟨k + 1, hk1⟩ (Fin.snoc h s')).toReal *
              fhBellmanValue P c ⟨k + 1, Nat.succ_lt_succ hk⟩ s' := by
      have heq : ∑ h' : Fin (k + 2) → S, g h' =
          ∑ p : S × (Fin (k + 1) → S), g (Fin.snoc p.2 p.1) :=
        Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (k + 2) ↦ S)).symm g
          (fun p ↦ g (Fin.snoc p.2 p.1)) fun h' ↦ by simp
      rw [heq, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun s' _ ↦ ?_
      simp [g, Fin.snoc_last]
    change ∑ h, ∑ s', _ = ∑ h', g h'
    rw [hsnoc_sum]
    refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun s' _ ↦ ?_
    rw [mdpPrefixPMF_toReal_snoc μ₀ P ψ hk1 h s']
  · have hlast : (⟨k + 1, Nat.succ_lt_succ hk⟩ : Fin (T + 1)) = Fin.last T :=
      Fin.ext (by simp only [Fin.val_last]; omega)
    simp [stageBellmanExp, hk1, hlast]

private lemma stageCost_add_stageBellmanExp_succ (ψ : HistoryPolicy S A T) {k : ℕ} (hk : k < T) :
    fhStageCost μ₀ P c ψ ⟨k, hk⟩ + stageBellmanExp μ₀ P c ψ (k + 1) =
      ∑ h : Fin (k + 1) → S, (mdpPrefixPMF μ₀ P ψ ⟨k, hk⟩ h).toReal *
        (c ⟨k, hk⟩ (h (Fin.last k)) (ψ ⟨k, hk⟩ h) +
          ∑ s' : S, (P ⟨k, hk⟩ (h (Fin.last k)) (ψ ⟨k, hk⟩ h) s').toReal *
            fhBellmanValue P c (⟨k, hk⟩ : Fin T).succ s') := by
  have hk_succ : (⟨k + 1, Nat.succ_lt_succ hk⟩ : Fin (T + 1)) = (⟨k, hk⟩ : Fin T).succ := by rfl
  rw [← stageBellmanExp_tail_eq μ₀ P c ψ hk, fhStageCost_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [mul_add, Finset.mul_sum, ← hk_succ]
  congr 1; exact Finset.sum_congr rfl fun s' _ ↦ mul_assoc _ _ _

private lemma telescope_le {f g : ℕ → ℝ} {N : ℕ}
    (hf : ∀ k, k < N → f k ≤ g k + f (k + 1)) (hN : f N = 0) :
    f 0 ≤ ∑ k ∈ Finset.range N, g k := by
  have h : ∀ n ≤ N, f 0 ≤ (∑ k ∈ Finset.range n, g k) + f n := fun n hn ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      have hst := hf n hn; have ih' := ih (Nat.le_of_lt hn)
      rw [Finset.sum_range_succ]; linarith
  simpa [hN] using h N le_rfl

private lemma telescope_eq {f g : ℕ → ℝ} {N : ℕ}
    (hf : ∀ k, k < N → f k = g k + f (k + 1)) (hN : f N = 0) :
    f 0 = ∑ k ∈ Finset.range N, g k := by
  have h : ∀ n ≤ N, f 0 = (∑ k ∈ Finset.range n, g k) + f n := fun n hn ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      have hst := hf n hn; have ih' := ih (Nat.le_of_lt hn)
      rw [Finset.sum_range_succ]; linarith
  simpa [hN] using h N le_rfl

/-- Bellman verification lower bound: the initial expected Bellman value bounds the total expected
cost of any history-dependent policy $\psi$ from below. -/
theorem fhBellmanValue_le_fhTotalCost (ψ : HistoryPolicy S A T) :
    ∑ s : S, (μ₀ s).toReal * fhBellmanValue P c 0 s ≤ fhTotalCost μ₀ P c ψ := by
  have hle := telescope_le (N := T) (f := stageBellmanExp μ₀ P c ψ)
    (g := fun k ↦ if hk : k < T then fhStageCost μ₀ P c ψ ⟨k, hk⟩ else 0)
    (fun k hk ↦ by
      simp only [hk, ↓reduceDIte]
      have hst : stageBellmanExp μ₀ P c ψ k ≤
          fhStageCost μ₀ P c ψ ⟨k, hk⟩ + stageBellmanExp μ₀ P c ψ (k + 1) := by
        rw [stageCost_add_stageBellmanExp_succ]; simp only [stageBellmanExp, hk, ↓reduceDIte]
        exact Finset.sum_le_sum fun h _ ↦
          mul_le_mul_of_nonneg_left (fhBellmanValue_le P c ⟨k, hk⟩ (h (Fin.last k)) (ψ ⟨k, hk⟩ h))
            ENNReal.toReal_nonneg
      exact hst)
    (by simp [stageBellmanExp])
  rwa [stageBellmanExp_zero, ← fhTotalCost_eq_sum_range] at hle

/-- Exact value attainment: any finite-horizon greedy Markov policy $\pi$ achieves the initial
expected Bellman value. -/
theorem fhTotalCost_eq_of_isFiniteHorizonGreedy {π : MarkovPolicy S A T}
    (hπ : IsFiniteHorizonGreedy P c π) :
    fhTotalCost μ₀ P c π.toHistoryPolicy =
      ∑ s : S, (μ₀ s).toReal * fhBellmanValue P c 0 s := by
  have heq := telescope_eq (N := T) (f := stageBellmanExp μ₀ P c π.toHistoryPolicy)
    (g := fun k ↦ if hk : k < T then fhStageCost μ₀ P c π.toHistoryPolicy ⟨k, hk⟩ else 0)
    (fun k hk ↦ by
      simp only [hk, ↓reduceDIte]
      rw [stageCost_add_stageBellmanExp_succ]; simp only [stageBellmanExp, hk, ↓reduceDIte]
      have hk_cast : (⟨k, Nat.lt_succ_of_lt hk⟩ : Fin (T + 1)) = (⟨k, hk⟩ : Fin T).castSucc := rfl
      rw [hk_cast]
      refine Finset.sum_congr rfl fun h _ ↦ congr_arg _ ?_
      simpa only [MarkovPolicy.toHistoryPolicy_apply] using (hπ ⟨k, hk⟩ (h (Fin.last k))).symm)
    (by simp [stageBellmanExp])
  rw [stageBellmanExp_zero, ← fhTotalCost_eq_sum_range] at heq
  exact heq.symm

/-- Global optimality of finite-horizon greedy Markov policies over all history-dependent
policies. -/
theorem fhTotalCost_le_of_isFiniteHorizonGreedy {π : MarkovPolicy S A T}
    (hπ : IsFiniteHorizonGreedy P c π) (ψ : HistoryPolicy S A T) :
    fhTotalCost μ₀ P c π.toHistoryPolicy ≤ fhTotalCost μ₀ P c ψ :=
  (fhTotalCost_eq_of_isFiniteHorizonGreedy μ₀ P c hπ).trans_le
    (fhBellmanValue_le_fhTotalCost μ₀ P c ψ)

end BellmanOptimality

/-! ### Conditional Transition Characterization and Markov Reduction -/

section ConditionalReduction

/-- Characterization of `mdpPrefixPMF`: any process prefix family $\nu$ matching the initial
marginal $\mu_0$, satisfying `Fin.init` consistency, and obeying the one-step conditional
transition formula on nonzero-probability prefixes equals `mdpPrefixPMF μ₀ P ψ`. -/
theorem mdpPrefixPMF_eq_of_cond {S A : Type*} {T : ℕ} (μ₀ : PMF S)
    (P : Fin T → S → A → PMF S) (ψ : HistoryPolicy S A T)
    (ν : ∀ t : Fin T, PMF (Fin (t.val + 1) → S))
    (hinit0 : ∀ h0 : 0 < T, (ν ⟨0, h0⟩).map (fun h ↦ h (Fin.last 0)) = μ₀)
    (hinit : ∀ {k : ℕ} (hk : k + 1 < T),
      (ν ⟨k + 1, hk⟩).map Fin.init = ν ⟨k, Nat.lt_of_succ_lt hk⟩)
    (hcond : ∀ {k : ℕ} (hk : k + 1 < T) (h : Fin (k + 1) → S),
      ν ⟨k, Nat.lt_of_succ_lt hk⟩ h ≠ 0 → ∀ s' : S,
        ν ⟨k + 1, hk⟩ (Fin.snoc h s') =
          ν ⟨k, Nat.lt_of_succ_lt hk⟩ h *
            P ⟨k, Nat.lt_of_succ_lt hk⟩ (h (Fin.last k)) (ψ ⟨k, Nat.lt_of_succ_lt hk⟩ h) s') :
    ν = mdpPrefixPMF μ₀ P ψ := by
  have hstep : ∀ k : ℕ, ∀ hk : k < T, ν ⟨k, hk⟩ = mdpPrefixPMF μ₀ P ψ ⟨k, hk⟩ := fun k ↦ by
    induction k with
    | zero =>
      intro h0
      have hre : (fun s₀ (_ : Fin 1) ↦ s₀) ∘ (fun h : Fin 1 → S ↦ h (Fin.last 0)) = id :=
        funext fun h ↦ funext fun i ↦ congr_arg h (Fin.fin_one_eq_zero i).symm
      rw [mdpPrefixPMF_mk_zero μ₀ P ψ h0, ← hinit0 h0, PMF.map_comp, hre, PMF.map_id]
    | succ k ih =>
      intro hk
      have hk0 : k < T := Nat.lt_of_succ_lt hk
      have hprev := ih hk0
      ext x
      rw [← Fin.snoc_init_self x]
      set h := Fin.init x
      set s' := x (Fin.last (k + 1))
      by_cases hzero : ν ⟨k, hk0⟩ h = 0
      · have hmdp_zero : mdpPrefixPMF μ₀ P ψ ⟨k, hk0⟩ h = 0 := by rw [← hprev, hzero]
        have hle : ν ⟨k + 1, hk⟩ (Fin.snoc h s') ≤ ((ν ⟨k + 1, hk⟩).map Fin.init) h := by
          classical
          rw [PMF.map_apply]
          convert le_tsum (fun y ↦ if h = Fin.init y then ν ⟨k + 1, hk⟩ y else 0)
            (Fin.snoc (α := fun _ ↦ S) h s')
          simp [Fin.init_snoc]
        rw [hinit hk, hzero] at hle
        rw [nonpos_iff_eq_zero.mp hle, mdpPrefixPMF_snoc μ₀ P ψ hk h s', hmdp_zero, zero_mul]
      · rw [hcond hk h hzero s', mdpPrefixPMF_snoc μ₀ P ψ hk h s', hprev]
  exact funext fun t ↦ hstep t.val t.isLt

/-- Exact equivalence characterization of `mdpPrefixPMF` via initial marginal, `Fin.init`
consistency, and the one-step conditional transition formula on nonzero-probability prefixes. -/
theorem mdpPrefixPMF_eq_iff_cond {S A : Type*} {T : ℕ} (μ₀ : PMF S)
    (P : Fin T → S → A → PMF S) (ψ : HistoryPolicy S A T)
    (ν : ∀ t : Fin T, PMF (Fin (t.val + 1) → S)) :
    ν = mdpPrefixPMF μ₀ P ψ ↔
      (∀ h0 : 0 < T, (ν ⟨0, h0⟩).map (fun h ↦ h (Fin.last 0)) = μ₀) ∧
        (∀ {k : ℕ} (hk : k + 1 < T),
          (ν ⟨k + 1, hk⟩).map Fin.init = ν ⟨k, Nat.lt_of_succ_lt hk⟩) ∧
        (∀ {k : ℕ} (hk : k + 1 < T) (h : Fin (k + 1) → S),
          ν ⟨k, Nat.lt_of_succ_lt hk⟩ h ≠ 0 → ∀ s' : S,
            ν ⟨k + 1, hk⟩ (Fin.snoc h s') =
              ν ⟨k, Nat.lt_of_succ_lt hk⟩ h *
                P ⟨k, Nat.lt_of_succ_lt hk⟩ (h (Fin.last k))
                  (ψ ⟨k, Nat.lt_of_succ_lt hk⟩ h) s') := by
  refine ⟨?_, fun ⟨h0, hinit, hcond⟩ ↦ mdpPrefixPMF_eq_of_cond μ₀ P ψ ν h0 hinit hcond⟩
  rintro rfl
  refine ⟨fun h0 ↦ ?_, fun hk ↦ map_init_mdpPrefixPMF μ₀ P ψ hk,
    fun hk h _ s' ↦ mdpPrefixPMF_snoc μ₀ P ψ hk h s'⟩
  have : NeZero T := ⟨Nat.ne_zero_of_lt h0⟩
  exact map_last_mdpPrefixPMF_zero μ₀ P ψ

/-- Total-cost Markov reduction theorem: if a prefix-law family $\nu$ satisfies the initial
marginal, `Fin.init` consistency, and conditional transition conditions of
`mdpPrefixPMF_eq_of_cond`, and `stageCost t` equals the $\nu_t$-expected cost at every stage $t$,
then `∑ t : Fin T, stageCost t = fhTotalCost μ₀ P c ψ`. -/
theorem fhTotalCost_eq_of_cond_cost {S A : Type*} [Fintype S] {T : ℕ} (μ₀ : PMF S)
    (P : Fin T → S → A → PMF S) (c : Fin T → S → A → ℝ) (ψ : HistoryPolicy S A T)
    (ν : ∀ t : Fin T, PMF (Fin (t.val + 1) → S)) (stageCost : Fin T → ℝ)
    (hinit0 : ∀ h0 : 0 < T, (ν ⟨0, h0⟩).map (fun h ↦ h (Fin.last 0)) = μ₀)
    (hinit : ∀ {k : ℕ} (hk : k + 1 < T),
      (ν ⟨k + 1, hk⟩).map Fin.init = ν ⟨k, Nat.lt_of_succ_lt hk⟩)
    (hcond : ∀ {k : ℕ} (hk : k + 1 < T) (h : Fin (k + 1) → S),
      ν ⟨k, Nat.lt_of_succ_lt hk⟩ h ≠ 0 → ∀ s' : S,
        ν ⟨k + 1, hk⟩ (Fin.snoc h s') =
          ν ⟨k, Nat.lt_of_succ_lt hk⟩ h *
            P ⟨k, Nat.lt_of_succ_lt hk⟩ (h (Fin.last k)) (ψ ⟨k, Nat.lt_of_succ_lt hk⟩ h) s')
    (hcost : ∀ t : Fin T,
      stageCost t =
        ∑ h : Fin (t.val + 1) → S, (ν t h).toReal * c t (h (Fin.last t.val)) (ψ t h)) :
    ∑ t : Fin T, stageCost t = fhTotalCost μ₀ P c ψ := by
  have hν : ν = mdpPrefixPMF μ₀ P ψ := mdpPrefixPMF_eq_of_cond μ₀ P ψ ν hinit0 hinit hcond
  rw [fhTotalCost_def]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [hcost t, hν, fhStageCost_def]

end ConditionalReduction

/-! ### Nontrivial `Fin 2` Witnesses -/

section FinTwoWitnesses

private def witnessMu0 : PMF (Fin 2) := PMF.pure 0

private def witnessKernel : Fin 2 → Fin 2 → Fin 2 → PMF (Fin 2) :=
  fun _ _ a ↦ PMF.pure a

private def witnessCost : Fin 2 → Fin 2 → Fin 2 → ℝ :=
  fun t s a ↦
    if t = 0 then (if a = 0 then 0 else 1)
    else (if s = 0 then (if a = 0 then 3 else 2) else (if a = 0 then 0 else 2))

private def witnessGreedyPolicy : MarkovPolicy (Fin 2) (Fin 2) 2 :=
  fun t s ↦ if t = 0 then 1 else (if s = 0 then 1 else 0)

private lemma inf'_fin2 (f : Fin 2 → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty f = min (f 0) (f 1) := by
  refine le_antisymm
    (le_min (Finset.inf'_le f (Finset.mem_univ 0)) (Finset.inf'_le f (Finset.mem_univ 1)))
    (Finset.le_inf' Finset.univ_nonempty f fun a _ ↦ ?_)
  fin_cases a <;> [exact min_le_left _ _; exact min_le_right _ _]

private lemma witnessBellman_one (s : Fin 2) :
    fhBellmanValue witnessKernel witnessCost 1 s = if s = 0 then 2 else 0 := by
  have h1 : (1 : Fin 2).castSucc = (1 : Fin 3) := by rfl
  have h2 : (1 : Fin 2).succ = Fin.last 2 := by rfl
  rw [← h1, fhBellmanValue_castSucc, h2]
  simp only [fhBellmanValue_last, mul_zero, Finset.sum_const_zero, add_zero, inf'_fin2]
  fin_cases s <;> simp [witnessCost]; norm_num

private lemma witnessBellman_zero (s : Fin 2) :
    fhBellmanValue witnessKernel witnessCost 0 s = 1 := by
  have h0 : (0 : Fin 2).castSucc = (0 : Fin 3) := by rfl
  have h1 : (0 : Fin 2).succ = (1 : Fin 3) := by rfl
  rw [← h0, fhBellmanValue_castSucc, h1]
  simp_rw [witnessBellman_one, witnessKernel, PMF.pure_apply, apply_ite ENNReal.toReal]
  rw [inf'_fin2]; fin_cases s <;> simp [witnessCost]

private lemma sum_toReal_pure_mul {α : Type*} [Fintype α] (x : α) (f : α → ℝ) :
    ∑ y : α, ((PMF.pure x) y).toReal * f y = f x := by
  classical
  rw [Finset.sum_eq_single x]
  · simp [PMF.pure_apply]
  · intro y _ hy; simp [PMF.pure_apply, hy]
  · simp

private lemma witnessGreedy_isGreedy :
    IsFiniteHorizonGreedy witnessKernel witnessCost witnessGreedyPolicy := by
  rw [isFiniteHorizonGreedy_iff]; intro t s
  fin_cases t
  · change witnessCost 0 s (witnessGreedyPolicy 0 s) +
        ∑ s' : Fin 2, (witnessKernel 0 s (witnessGreedyPolicy 0 s) s').toReal *
          fhBellmanValue witnessKernel witnessCost 1 s' =
        fhBellmanValue witnessKernel witnessCost 0 s
    simp only [witnessBellman_one, witnessBellman_zero]
    simp [witnessGreedyPolicy, witnessCost, witnessKernel]
  · change witnessCost 1 s (witnessGreedyPolicy 1 s) +
        ∑ s' : Fin 2, (witnessKernel 1 s (witnessGreedyPolicy 1 s) s').toReal *
          fhBellmanValue witnessKernel witnessCost (Fin.last 2) s' =
        fhBellmanValue witnessKernel witnessCost 1 s
    simp only [fhBellmanValue_last, mul_zero, Finset.sum_const_zero, add_zero, witnessBellman_one]
    fin_cases s <;> simp [witnessGreedyPolicy, witnessCost]

private lemma witnessGreedy_totalCost :
    fhTotalCost witnessMu0 witnessKernel witnessCost witnessGreedyPolicy.toHistoryPolicy = 1 := by
  rw [fhTotalCost_eq_of_isFiniteHorizonGreedy witnessMu0 witnessKernel witnessCost
    witnessGreedy_isGreedy]
  simp_rw [witnessBellman_zero, witnessMu0]; exact sum_toReal_pure_mul 0 (fun _ ↦ 1)

/-- Positive nontrivial `Fin 2` witness: a two-stage, two-state, two-action MDP where the greedy
Markov policy takes a non-myopic action at stage $0$ (`cost = 1` vs myopic `0`) to reach the lower
stage-$1$ cost state, attaining the Bellman optimal value `1`. -/
theorem exists_isFiniteHorizonGreedy_fin_two :
    ∃ (μ₀ : PMF (Fin 2)) (P : Fin 2 → Fin 2 → Fin 2 → PMF (Fin 2))
      (c : Fin 2 → Fin 2 → Fin 2 → ℝ) (π : MarkovPolicy (Fin 2) (Fin 2) 2),
      IsFiniteHorizonGreedy P c π ∧
        fhTotalCost μ₀ P c π.toHistoryPolicy =
          ∑ s : Fin 2, (μ₀ s).toReal * fhBellmanValue P c 0 s ∧
        fhTotalCost μ₀ P c π.toHistoryPolicy = 1 :=
  ⟨witnessMu0, witnessKernel, witnessCost, witnessGreedyPolicy, witnessGreedy_isGreedy,
    fhTotalCost_eq_of_isFiniteHorizonGreedy witnessMu0 witnessKernel witnessCost
      witnessGreedy_isGreedy,
    witnessGreedy_totalCost⟩

/-- Negative/suboptimal `Fin 2` witness: on the same two-stage MDP, a non-greedy policy incurs
strictly greater total cost than the greedy Markov policy (`1 < 2`). -/
theorem exists_suboptimal_historyPolicy_fin_two :
    ∃ (μ₀ : PMF (Fin 2)) (P : Fin 2 → Fin 2 → Fin 2 → PMF (Fin 2))
      (c : Fin 2 → Fin 2 → Fin 2 → ℝ) (π π' : MarkovPolicy (Fin 2) (Fin 2) 2)
      (ψ : HistoryPolicy (Fin 2) (Fin 2) 2),
      IsFiniteHorizonGreedy P c π ∧ ¬ IsFiniteHorizonGreedy P c π' ∧
        fhTotalCost μ₀ P c π.toHistoryPolicy < fhTotalCost μ₀ P c ψ := by
  let πsub : MarkovPolicy (Fin 2) (Fin 2) 2 :=
    fun t s ↦ if t = 0 then 0 else (if s = 0 then 1 else 0)
  let ψsub : HistoryPolicy (Fin 2) (Fin 2) 2 := πsub.toHistoryPolicy
  have hnot : ¬ IsFiniteHorizonGreedy witnessKernel witnessCost πsub := by
    rw [isFiniteHorizonGreedy_iff]; push Not; refine ⟨0, 0, ?_⟩
    change witnessCost 0 0 (πsub 0 0) +
        ∑ s' : Fin 2, (witnessKernel 0 0 (πsub 0 0) s').toReal *
          fhBellmanValue witnessKernel witnessCost 1 s' ≠
        fhBellmanValue witnessKernel witnessCost 0 0
    simp_rw [witnessBellman_one, witnessBellman_zero]; simp [πsub, witnessCost, witnessKernel]
  have hsub : fhTotalCost witnessMu0 witnessKernel witnessCost ψsub = 2 := by
    have h0 : mdpPrefixPMF witnessMu0 witnessKernel ψsub 0 = PMF.pure (fun _ ↦ 0) := by
      rw [mdpPrefixPMF_zero, witnessMu0, PMF.pure_map]
    have h1 : mdpPrefixPMF witnessMu0 witnessKernel ψsub 1 =
        PMF.pure (Fin.snoc (fun _ : Fin 1 ↦ (0 : Fin 2)) (0 : Fin 2)) := by
      have hsucc := mdpPrefixPMF_succ witnessMu0 witnessKernel ψsub (k := 0) (by decide)
      change mdpPrefixPMF witnessMu0 witnessKernel ψsub 1 = _ at hsucc
      rw [hsucc]; change (mdpPrefixPMF witnessMu0 witnessKernel ψsub 0).bind _ = _
      rw [h0, PMF.pure_bind]; simp [witnessKernel, ψsub, πsub, PMF.pure_map]
    have hlast :
        Fin.snoc (α := fun _ ↦ Fin 2) (fun _ : Fin 1 ↦ (0 : Fin 2)) (0 : Fin 2) 1 =
          (0 : Fin 2) := by
      rw [show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]
    rw [fhTotalCost_def, Fin.sum_univ_two, fhStageCost_def, fhStageCost_def, h0, h1,
      sum_toReal_pure_mul, sum_toReal_pure_mul]
    simp [ψsub, πsub, witnessCost, hlast]
  refine ⟨witnessMu0, witnessKernel, witnessCost, witnessGreedyPolicy, πsub, ψsub,
    witnessGreedy_isGreedy, hnot, ?_⟩
  linarith [witnessGreedy_totalCost]

end FinTwoWitnesses

end

end PaperLib.ProbabilityTheory

end
