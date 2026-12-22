module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Finite-Horizon MDPs: History Policies, Trajectory Laws, and Simulation Bounds

History-dependent policy foundations, trajectory-level simulation bounds, and Bellman optimality
for time-inhomogeneous finite-horizon Markov decision processes on canonical `Mathlib` probability
mass functions (`PMF`):

1. **Transitions, histories, and policy hierarchy**: `FhTransition`, `fhHybridTransition`,
   `FhHistory`, `FhHistoryPolicy`, `FhMarkovPolicy`, `FhDetMarkovPolicy`, and embeddings.
2. **Prefix laws, trajectories, and visitations**: `fhPrefixPMF`, `fhTrajPMF`,
   `fhVisitationPMF`, `fhStateVisitationPMF`, and expected trajectory return `fhTrajValue`.
3. **Simulation / model-mismatch bounds**: `abs_fhTrajValue_sub_le_sum_l1`,
   `fhTrajValue_sub_le_sum_l1`, and nonnegative-reward variants via hybrid model telescoping.
4. **Additive rewards, performance difference, and Bellman optimality**: `fhAdditiveReward`,
   `fhMarkovV`, `fhMarkovQ`, `fhTrajValue_additive_eq`,
   `fhTrajValue_additive_sub_eq_sum_advantage`, `fhOptV`, `fhOptPolicy`,
   `fhTrajValue_additive_le_fhOptV`, and `fhTrajValue_sub_le_sum_reach_subopt`.

## References

* Wenhao Zhan, Masatoshi Uehara, Nathan Kallus, Jason D. Lee, Wen Sun, *Provable Offline
  Preference-Based Reinforcement Learning*, arXiv:2305.14816 (2023) (source licensed under CC0
  1.0).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal

private lemma PMF.sum_toReal_eq_one {α : Type*} [Fintype α] (p : PMF α) :
    ∑ a : α, (p a).toReal = 1 := by
  have h := p.tsum_coe
  rw [tsum_fintype] at h
  rw [← ENNReal.toReal_sum fun a _ ↦ PMF.apply_ne_top p a, h, ENNReal.toReal_one]

namespace ProbabilityTheory

universe u v

private lemma nat_le_backward_ind {P : ℕ → Prop} (H : ℕ) (hH : P H)
    (hstep : ∀ t < H, P (t + 1) → P t) {t : ℕ} (ht : t ≤ H) : P t := by
  suffices h : ∀ d m : ℕ, m ≤ H → H - m = d → P m from h (H - t) t ht rfl
  intro d; induction d with
  | zero =>
    intro m hm h0
    have hmH : m = H := by omega
    subst hmH
    exact hH
  | succ d ih => intro m hm hd; exact hstep m (by omega) (ih (m + 1) (by omega) (by omega))

/-! ### 1. Time-Inhomogeneous Transitions, Histories, and Policy Hierarchy -/

section TransitionAndHistories

variable {S : Type u} {A : Type v}

/-- Time-inhomogeneous finite-horizon Markov transition model `(init, step)`. -/
@[ext]
structure FhTransition (S : Type u) (A : Type v) where
  /-- Initial state probability mass function at stage $0$. -/
  init : PMF S
  /-- Stage-$t$ transition probability mass function given state $s$ and action $a$. -/
  step : ℕ → S → A → PMF S

/-- Hybrid transition matching `P` on `init` (when `0 < t`) and stages `k + 1 < t`, else `P'`. -/
def fhHybridTransition (P P' : FhTransition S A) (t : ℕ) : FhTransition S A where
  init := if 0 < t then P.init else P'.init
  step k := if k + 1 < t then P.step k else P'.step k

/-- Definitional unfolding of `ProbabilityTheory.fhHybridTransition`. -/
lemma fhHybridTransition_def (P P' : FhTransition S A) (t : ℕ) :
    fhHybridTransition P P' t = ⟨if 0 < t then P.init else P'.init,
      fun k ↦ if k + 1 < t then P.step k else P'.step k⟩ := by rw [fhHybridTransition]

/-- Initial distribution of `ProbabilityTheory.fhHybridTransition`. -/
@[simp] lemma fhHybridTransition_init (P P' : FhTransition S A) (t : ℕ) :
    (fhHybridTransition P P' t).init = if 0 < t then P.init else P'.init := by
  rw [fhHybridTransition_def]

/-- Stage-$k$ transition kernel of `ProbabilityTheory.fhHybridTransition`. -/
@[simp] lemma fhHybridTransition_step (P P' : FhTransition S A) (t k : ℕ) :
    (fhHybridTransition P P' t).step k = if k + 1 < t then P.step k else P'.step k := by
  rw [fhHybridTransition_def]

/-- At cut stage `0`, `fhHybridTransition P P' 0` equals `P'`. -/
@[simp] lemma fhHybridTransition_zero (P P' : FhTransition S A) :
    fhHybridTransition P P' 0 = P' := by ext <;> simp

/-- For `0 < t`, the initial distribution of `fhHybridTransition P P' t` agrees with `P.init`. -/
lemma fhHybridTransition_init_pos (P P' : FhTransition S A) {t : ℕ} (ht : 0 < t) :
    (fhHybridTransition P P' t).init = P.init := by simp [ht]

/-- For `k + 1 < t`, stage `k` of `fhHybridTransition P P' t` agrees with `P.step k`. -/
lemma fhHybridTransition_step_lt (P P' : FhTransition S A) {t k : ℕ} (hk : k + 1 < t) :
    (fhHybridTransition P P' t).step k = P.step k := by simp [hk]

/-- For `t ≤ k + 1`, stage `k` of `fhHybridTransition P P' t` agrees with `P'.step k`. -/
lemma fhHybridTransition_step_le (P P' : FhTransition S A) {t k : ℕ} (hk : t ≤ k + 1) :
    (fhHybridTransition P P' t).step k = P'.step k := by simp [not_lt.mpr hk]

/-- Finite-horizon $t$-step history: prefix `(Fin t → S × A)` paired with current state. -/
abbrev FhHistory (S : Type u) (A : Type v) (t : ℕ) : Type (max u v) := (Fin t → S × A) × S

/-- Current (terminal) state of a stage-$t$ history `h : FhHistory S A t`. -/
def FhHistory.lastState {t : ℕ} (h : FhHistory S A t) : S := h.2

/-- Definitional unfolding of `ProbabilityTheory.FhHistory.lastState`. -/
lemma FhHistory.lastState_def {t : ℕ} : (@FhHistory.lastState S A t) = Prod.snd := by
  funext h; rw [FhHistory.lastState]

/-- Pointwise evaluation of `ProbabilityTheory.FhHistory.lastState`. -/
@[simp] lemma FhHistory.lastState_apply {t : ℕ} (h : FhHistory S A t) : h.lastState = h.2 := by
  rw [FhHistory.lastState]

/-- Initial stage-$0$ history constructed from initial state `s₀ : S`. -/
def FhHistory.init (s₀ : S) : FhHistory S A 0 := (Fin.elim0, s₀)

/-- Definitional unfolding of `ProbabilityTheory.FhHistory.init`. -/
lemma FhHistory.init_def : (@FhHistory.init S A) = fun s₀ ↦ (Fin.elim0, s₀) := by
  funext s₀; rw [FhHistory.init]

/-- Pointwise evaluation of `ProbabilityTheory.FhHistory.init`. -/
@[simp] lemma FhHistory.init_apply (s₀ : S) :
    (FhHistory.init s₀ : FhHistory S A 0) = (Fin.elim0, s₀) := by rw [FhHistory.init]

/-- One-step extension of a stage-$t$ history `h` by action `a` and next state `s'`. -/
def FhHistory.snoc {t : ℕ} (h : FhHistory S A t) (a : A) (s' : S) : FhHistory S A (t + 1) :=
  (Fin.snoc h.1 (h.2, a), s')

/-- Definitional unfolding of `ProbabilityTheory.FhHistory.snoc`. -/
lemma FhHistory.snoc_def {t : ℕ} :
    (@FhHistory.snoc S A t) = fun h a s' ↦ (Fin.snoc h.1 (h.2, a), s') := by
  funext h a s'; rw [FhHistory.snoc]

/-- Pointwise evaluation of `ProbabilityTheory.FhHistory.snoc`. -/
@[simp] lemma FhHistory.snoc_apply {t : ℕ} (h : FhHistory S A t) (a : A) (s' : S) :
    h.snoc a s' = (Fin.snoc h.1 (h.2, a), s') := by rw [FhHistory.snoc]

/-- History-dependent randomized policy mapping each stage $t$ and history to `PMF A`. -/
abbrev FhHistoryPolicy (S : Type u) (A : Type v) : Type (max u v) :=
  ∀ t : ℕ, FhHistory S A t → PMF A

/-- Nonstationary Markov randomized policy mapping stage $t$ and state $s$ to `PMF A`. -/
abbrev FhMarkovPolicy (S : Type u) (A : Type v) : Type (max u v) := ℕ → S → PMF A

/-- Nonstationary deterministic Markov policy mapping stage $t$ and state $s$ to `A`. -/
abbrev FhDetMarkovPolicy (S : Type u) (A : Type v) : Type (max u v) := ℕ → S → A

/-- Canonical embedding of a nonstationary Markov policy into `FhHistoryPolicy`. -/
def FhMarkovPolicy.toHistoryPolicy (π : FhMarkovPolicy S A) : FhHistoryPolicy S A :=
  fun t h ↦ π t h.2

/-- Definitional unfolding of `ProbabilityTheory.FhMarkovPolicy.toHistoryPolicy`. -/
lemma FhMarkovPolicy.toHistoryPolicy_def (π : FhMarkovPolicy S A) :
    π.toHistoryPolicy = fun t h ↦ π t h.2 := by funext t h; rw [FhMarkovPolicy.toHistoryPolicy]

/-- Pointwise evaluation of `ProbabilityTheory.FhMarkovPolicy.toHistoryPolicy`. -/
@[simp] lemma FhMarkovPolicy.toHistoryPolicy_apply (π : FhMarkovPolicy S A) (t : ℕ)
    (h : FhHistory S A t) : π.toHistoryPolicy t h = π t h.2 := by
  rw [FhMarkovPolicy.toHistoryPolicy]

/-- Canonical embedding of a deterministic Markov policy into `FhMarkovPolicy`. -/
def FhDetMarkovPolicy.toMarkovPolicy (π : FhDetMarkovPolicy S A) : FhMarkovPolicy S A :=
  fun t s ↦ PMF.pure (π t s)

/-- Definitional unfolding of `ProbabilityTheory.FhDetMarkovPolicy.toMarkovPolicy`. -/
lemma FhDetMarkovPolicy.toMarkovPolicy_def (π : FhDetMarkovPolicy S A) :
    π.toMarkovPolicy = fun t s ↦ PMF.pure (π t s) := by
  funext t s; rw [FhDetMarkovPolicy.toMarkovPolicy]

/-- Pointwise evaluation of `ProbabilityTheory.FhDetMarkovPolicy.toMarkovPolicy`. -/
@[simp] lemma FhDetMarkovPolicy.toMarkovPolicy_apply (π : FhDetMarkovPolicy S A) (t : ℕ)
    (s : S) : π.toMarkovPolicy t s = PMF.pure (π t s) := by rw [FhDetMarkovPolicy.toMarkovPolicy]

/-- Canonical embedding of a deterministic Markov policy into `FhHistoryPolicy`. -/
def FhDetMarkovPolicy.toHistoryPolicy (π : FhDetMarkovPolicy S A) : FhHistoryPolicy S A :=
  π.toMarkovPolicy.toHistoryPolicy

/-- Definitional unfolding of `ProbabilityTheory.FhDetMarkovPolicy.toHistoryPolicy`. -/
lemma FhDetMarkovPolicy.toHistoryPolicy_def (π : FhDetMarkovPolicy S A) :
    π.toHistoryPolicy = π.toMarkovPolicy.toHistoryPolicy := by
  funext t h; rw [FhDetMarkovPolicy.toHistoryPolicy]

/-- Pointwise evaluation of `ProbabilityTheory.FhDetMarkovPolicy.toHistoryPolicy`. -/
@[simp] lemma FhDetMarkovPolicy.toHistoryPolicy_apply (π : FhDetMarkovPolicy S A) (t : ℕ)
    (h : FhHistory S A t) : π.toHistoryPolicy t h = PMF.pure (π t h.2) := by
  rw [FhDetMarkovPolicy.toHistoryPolicy, FhMarkovPolicy.toHistoryPolicy_apply,
    FhDetMarkovPolicy.toMarkovPolicy_apply]

end TransitionAndHistories

/-! ### 2. Prefix Laws, Trajectory PMFs, Expectations, and Visitations -/

section TrajectoryAndVisitation

section PrefixAndVisitation

variable {S : Type u} {A : Type v}

/-- Stage-$t$ prefix history distribution induced by `P` and history policy `π`. -/
def fhPrefixPMF (P : FhTransition S A) (π : FhHistoryPolicy S A) :
    (t : ℕ) → PMF (FhHistory S A t)
  | 0 => P.init.map (fun s₀ ↦ (Fin.elim0, s₀))
  | t + 1 => (fhPrefixPMF P π t).bind fun h ↦
      (π t h).bind fun a ↦ (P.step t h.2 a).map fun s' ↦ (Fin.snoc h.1 (h.2, a), s')

/-- Stage-$0$ prefix distribution pushes `P.init` onto initial histories `(Fin.elim0, s₀)`. -/
@[simp] lemma fhPrefixPMF_zero (P : FhTransition S A) (π : FhHistoryPolicy S A) :
    fhPrefixPMF P π 0 = P.init.map (fun s₀ ↦ (Fin.elim0, s₀)) := by rw [fhPrefixPMF]

/-- One-step recursion for `ProbabilityTheory.fhPrefixPMF`. -/
@[simp] lemma fhPrefixPMF_succ (P : FhTransition S A) (π : FhHistoryPolicy S A) (t : ℕ) :
    fhPrefixPMF P π (t + 1) = (fhPrefixPMF P π t).bind fun h ↦
      (π t h).bind fun a ↦ (P.step t h.2 a).map fun s' ↦ (Fin.snoc h.1 (h.2, a), s') := by
  rw [fhPrefixPMF]

/-- Marginalizing `fhPrefixPMF P π 0` onto the state coordinate recovers `P.init`. -/
lemma fhPrefixPMF_zero_map_snd (P : FhTransition S A) (π : FhHistoryPolicy S A) :
    (fhPrefixPMF P π 0).map Prod.snd = P.init := by
  rw [fhPrefixPMF_zero, PMF.map_comp]; exact PMF.map_id P.init

/-- Full $H$-step trajectory distribution in `PMF (Fin H → S × A)` generated by `P` and `π`. -/
def fhTrajPMF : (H : ℕ) → FhTransition S A → FhHistoryPolicy S A → PMF (Fin H → S × A)
  | 0, _, _ => PMF.pure Fin.elim0
  | k + 1, P, π => (fhPrefixPMF P π k).bind fun h ↦ (π k h).map fun a ↦ Fin.snoc h.1 (h.2, a)

/-- Horizon-$0$ trajectory distribution is the Dirac mass at `Fin.elim0`. -/
@[simp] lemma fhTrajPMF_zero (P : FhTransition S A) (π : FhHistoryPolicy S A) :
    fhTrajPMF 0 P π = PMF.pure Fin.elim0 := by rw [fhTrajPMF]

/-- Horizon-$(k + 1)$ trajectory distribution appends the stage-$k$ action to `fhPrefixPMF`. -/
@[simp] lemma fhTrajPMF_succ (k : ℕ) (P : FhTransition S A) (π : FhHistoryPolicy S A) :
    fhTrajPMF (k + 1) P π =
      (fhPrefixPMF P π k).bind fun h ↦ (π k h).map fun a ↦ Fin.snoc h.1 (h.2, a) := by
  rw [fhTrajPMF]

private def fhTailTrajPMF (H : ℕ) (P : FhTransition S A) (π : FhHistoryPolicy S A)
    (t : ℕ) (h : FhHistory S A t) : PMF (Fin H → S × A) :=
  if _ : t < H then (π t h).bind fun a ↦ (P.step t h.2 a).bind fun s' ↦
    fhTailTrajPMF H P π (t + 1) (h.snoc a s')
  else PMF.pure (fun i : Fin H ↦ h.1 ⟨i.val, by omega⟩)
termination_by H - t

private lemma fhTailTrajPMF_of_le (H : ℕ) (P : FhTransition S A) (π : FhHistoryPolicy S A)
    {t : ℕ} (ht : H ≤ t) (h : FhHistory S A t) :
    fhTailTrajPMF H P π t h = PMF.pure (fun i : Fin H ↦ h.1 ⟨i.val, by omega⟩) := by
  rw [fhTailTrajPMF]; simp [not_lt.mpr ht]

private lemma fhTailTrajPMF_lt (H : ℕ) (P : FhTransition S A) (π : FhHistoryPolicy S A)
    {t : ℕ} (ht : t < H) (h : FhHistory S A t) :
    fhTailTrajPMF H P π t h = (π t h).bind fun a ↦ (P.step t h.2 a).bind fun s' ↦
      fhTailTrajPMF H P π (t + 1) (h.snoc a s') := by
  conv_lhs => rw [fhTailTrajPMF]
  simp [ht]

private lemma fhPrefixPMF_bind_fhTailTrajPMF_eq (H : ℕ) (P : FhTransition S A)
    (π : FhHistoryPolicy S A) {t : ℕ} (ht : t ≤ H) :
    (fhPrefixPMF P π t).bind (fhTailTrajPMF H P π t) = fhTrajPMF H P π := by
  refine nat_le_backward_ind
    (P := fun m ↦ (fhPrefixPMF P π m).bind (fhTailTrajPMF H P π m) = fhTrajPMF H P π)
    H ?_ (fun m hm ih ↦ ?_) ht
  · cases H with
    | zero =>
      rw [fhTrajPMF_zero, fhPrefixPMF_zero, PMF.bind_map]
      have htail : fhTailTrajPMF 0 P π 0 ∘ (fun s₀ ↦ (Fin.elim0, s₀)) =
          fun _ ↦ PMF.pure (Fin.elim0 : Fin 0 → S × A) := by
        funext s₀; change fhTailTrajPMF 0 P π 0 (Fin.elim0, s₀) = PMF.pure Fin.elim0
        rw [fhTailTrajPMF_of_le 0 P π le_rfl]
      rw [htail]; exact PMF.bind_const _ _
    | succ k =>
      have hfst : (fhPrefixPMF P π (k + 1)).map Prod.fst = fhTrajPMF (k + 1) P π := by
        rw [fhPrefixPMF_succ, fhTrajPMF_succ, PMF.map_bind]
        refine congrArg (PMF.bind (fhPrefixPMF P π k)) (funext fun h ↦ ?_)
        rw [PMF.map_bind]; exact congrArg (PMF.bind (π k h)) (funext fun a ↦
          by rw [PMF.map_comp]; exact PMF.map_const _ _)
      have htail : fhTailTrajPMF (k + 1) P π (k + 1) = fun h ↦ PMF.pure h.1 := by
        funext h; rw [fhTailTrajPMF_of_le (k + 1) P π le_rfl]
      rw [← hfst, htail]; rfl
  · rw [← ih, fhPrefixPMF_succ, PMF.bind_bind]
    refine congrArg (PMF.bind (fhPrefixPMF P π m)) (funext fun h ↦ ?_)
    rw [fhTailTrajPMF_lt H P π hm h, PMF.bind_bind]
    exact congrArg (PMF.bind (π m h)) (funext fun a ↦ by rw [PMF.bind_map]; rfl)

private lemma fhTrajPMF_eq_init_bind_fhTailTrajPMF (H : ℕ) (P : FhTransition S A)
    (π : FhHistoryPolicy S A) :
    fhTrajPMF H P π = P.init.bind fun s₀ ↦ fhTailTrajPMF H P π 0 (FhHistory.init s₀) := by
  rw [← fhPrefixPMF_bind_fhTailTrajPMF_eq H P π (Nat.zero_le H), fhPrefixPMF_zero, PMF.bind_map]
  rfl

private lemma fhTailTrajPMF_coord_of_lt (H : ℕ) (P : FhTransition S A) (π : FhHistoryPolicy S A) :
    ∀ {t : ℕ}, t ≤ H → ∀ (h : FhHistory S A t) (τ : Fin H → S × A),
      τ ∈ (fhTailTrajPMF H P π t h).support → ∀ (i : Fin H) (hi : i.val < t),
        τ i = h.1 ⟨i.val, hi⟩ := by
  intro t ht
  refine nat_le_backward_ind (P := fun m ↦ ∀ (h : FhHistory S A m) (τ : Fin H → S × A),
      τ ∈ (fhTailTrajPMF H P π m h).support → ∀ (i : Fin H) (hi : i.val < m),
        τ i = h.1 ⟨i.val, hi⟩) H ?_ (fun m hm ih h τ hτ i hi ↦ ?_) ht
  · intro h τ hτ i hi
    rw [fhTailTrajPMF_of_le H P π le_rfl h, PMF.mem_support_iff] at hτ
    have hτ' : τ = fun j : Fin H ↦ h.1 ⟨j.val, by omega⟩ := by
      by_contra hne; exact hτ (PMF.pure_apply_of_ne _ _ hne)
    subst hτ'; rfl
  · rw [fhTailTrajPMF_lt H P π hm h] at hτ
    rcases (PMF.mem_support_bind_iff _ _ _).mp hτ with ⟨a, _, ha⟩
    rcases (PMF.mem_support_bind_iff _ _ _).mp ha with ⟨s', _, hs'⟩
    rw [ih (h.snoc a s') τ hs' i (by omega), FhHistory.snoc_apply]
    change (Fin.snoc h.1 (h.2, a) : Fin (m + 1) → S × A) (Fin.castSucc ⟨i.val, hi⟩) = _
    rw [Fin.snoc_castSucc]

private lemma fhTailTrajPMF_snoc_coord (H : ℕ) (P : FhTransition S A)
    (π : FhHistoryPolicy S A) {t : ℕ} (ht : t < H) (h : FhHistory S A t) (a : A) (s' : S)
    {τ : Fin H → S × A} (hτ : τ ∈ (fhTailTrajPMF H P π (t + 1) (h.snoc a s')).support) :
    τ ⟨t, ht⟩ = (h.2, a) := by
  rw [fhTailTrajPMF_coord_of_lt H P π ht (h.snoc a s') τ hτ ⟨t, ht⟩ (Nat.lt_succ_self t),
    FhHistory.snoc_apply]
  change (Fin.snoc h.1 (h.2, a) : Fin (t + 1) → S × A) (Fin.last t) = (h.2, a)
  rw [Fin.snoc_last]

/-- State-action visitation distribution at stage `h : Fin H` under `P` and `π`. -/
def fhVisitationPMF (H : ℕ) (P : FhTransition S A) (π : FhHistoryPolicy S A)
    (h : Fin H) : PMF (S × A) := (fhTrajPMF H P π).map (fun τ ↦ τ h)

/-- Definitional unfolding of `ProbabilityTheory.fhVisitationPMF`. -/
lemma fhVisitationPMF_def (H : ℕ) (P : FhTransition S A) (π : FhHistoryPolicy S A)
    (h : Fin H) : fhVisitationPMF H P π h = (fhTrajPMF H P π).map (fun τ ↦ τ h) := by
  rw [fhVisitationPMF]

/-- Prefix characterization of `ProbabilityTheory.fhVisitationPMF`. -/
lemma fhVisitationPMF_eq_bind_prefix (H : ℕ) (P : FhTransition S A) (π : FhHistoryPolicy S A)
    (h : Fin H) :
    fhVisitationPMF H P π h =
      (fhPrefixPMF P π h.val).bind fun hist ↦ (π h.val hist).map fun a ↦ (hist.2, a) := by
  classical
  rw [fhVisitationPMF_def, ← fhPrefixPMF_bind_fhTailTrajPMF_eq H P π (Nat.le_of_lt h.isLt),
    PMF.map_bind]
  refine congrArg (PMF.bind (fhPrefixPMF P π h.val)) (funext fun hist ↦ ?_)
  rw [fhTailTrajPMF_lt H P π h.isLt hist, PMF.map_bind]
  refine congrArg (PMF.bind (π h.val hist)) (funext fun a ↦ ?_); rw [PMF.map_bind]
  have hinner : ∀ s' : S,
      (fhTailTrajPMF H P π (h.val + 1) (hist.snoc a s')).map (fun τ ↦ τ h) =
        PMF.pure (hist.2, a) := fun s' ↦ by
    ext x; rw [PMF.map_apply]
    trans (∑' τ, if x = (hist.2, a) then
        fhTailTrajPMF H P π (h.val + 1) (hist.snoc a s') τ else 0)
    · refine tsum_congr fun τ ↦ ?_
      by_cases hmem : τ ∈ (fhTailTrajPMF H P π (h.val + 1) (hist.snoc a s')).support
      · rw [fhTailTrajPMF_snoc_coord H P π h.isLt hist a s' hmem]; split_ifs <;> rfl
      · rw [PMF.mem_support_iff, not_not] at hmem; simp only [hmem, ite_self]
    · by_cases hx : x = (hist.2, a)
      · subst hx; simp
      · simp [hx]
  simp_rw [hinner, PMF.bind_const]; rfl

/-- State visitation distribution at stage `h : Fin H` under `P` and `π`. -/
def fhStateVisitationPMF (H : ℕ) (P : FhTransition S A) (π : FhHistoryPolicy S A)
    (h : Fin H) : PMF S := (fhTrajPMF H P π).map (fun τ ↦ (τ h).1)

/-- Definitional unfolding of `ProbabilityTheory.fhStateVisitationPMF`. -/
lemma fhStateVisitationPMF_def (H : ℕ) (P : FhTransition S A) (π : FhHistoryPolicy S A)
    (h : Fin H) : fhStateVisitationPMF H P π h = (fhTrajPMF H P π).map (fun τ ↦ (τ h).1) := by
  rw [fhStateVisitationPMF]

/-- State visitation is the first marginal of the state-action visitation distribution. -/
lemma fhStateVisitationPMF_eq_map_fst (H : ℕ) (P : FhTransition S A)
    (π : FhHistoryPolicy S A) (h : Fin H) :
    fhStateVisitationPMF H P π h = (fhVisitationPMF H P π h).map Prod.fst := by
  rw [fhStateVisitationPMF_def, fhVisitationPMF_def, PMF.map_comp]; rfl

/-- State visitation at stage `h` equals the terminal-state marginal of `fhPrefixPMF P π h.1`. -/
lemma fhStateVisitationPMF_eq_prefix_map_snd (H : ℕ) (P : FhTransition S A)
    (π : FhHistoryPolicy S A) (h : Fin H) :
    fhStateVisitationPMF H P π h = (fhPrefixPMF P π h.val).map Prod.snd := by
  rw [fhStateVisitationPMF_eq_map_fst, fhVisitationPMF_eq_bind_prefix, PMF.map_bind]
  have hconst : (fun hist : FhHistory S A h.val ↦
      ((π h.val hist).map fun a ↦ (hist.2, a)).map Prod.fst) = fun hist ↦ PMF.pure hist.2 := by
    funext hist; rw [PMF.map_comp]; exact PMF.map_const _ _
  rw [hconst]; rfl

/-- At stage `0`, state visitation equals the initial distribution `P.init`. -/
@[simp] lemma fhStateVisitationPMF_zero {H : ℕ} (P : FhTransition S A) (π : FhHistoryPolicy S A)
    (hH : 0 < H) : fhStateVisitationPMF H P π ⟨0, hH⟩ = P.init := by
  rw [fhStateVisitationPMF_eq_prefix_map_snd, fhPrefixPMF_zero_map_snd]

/-- One-step identity linking `fhStateVisitationPMF` at `t + 1` to `fhVisitationPMF` at `t`. -/
lemma fhStateVisitationPMF_succ {H : ℕ} (P : FhTransition S A) (π : FhHistoryPolicy S A)
    {t : ℕ} (ht : t + 1 < H) :
    fhStateVisitationPMF H P π ⟨t + 1, ht⟩ =
      (fhVisitationPMF H P π ⟨t, by omega⟩).bind fun sa ↦ P.step t sa.1 sa.2 := by
  rw [fhStateVisitationPMF_eq_prefix_map_snd, fhPrefixPMF_succ, PMF.map_bind,
    fhVisitationPMF_eq_bind_prefix, PMF.bind_bind]
  refine congrArg (PMF.bind (fhPrefixPMF P π t)) (funext fun hist ↦ ?_)
  rw [PMF.map_bind, PMF.bind_map]
  exact congrArg (PMF.bind (π t hist)) (funext fun a ↦
    by rw [PMF.map_comp]; exact PMF.map_id (P.step t hist.2 a))

/-- For Markov `π`, state-action visitation factors into state visitation followed by `π h.1`. -/
lemma fhVisitationPMF_markov (H : ℕ) (P : FhTransition S A) (π : FhMarkovPolicy S A)
    (h : Fin H) :
    fhVisitationPMF H P π.toHistoryPolicy h =
      (fhStateVisitationPMF H P π.toHistoryPolicy h).bind fun s ↦ (π h.val s).map (Prod.mk s) := by
  rw [fhVisitationPMF_eq_bind_prefix, fhStateVisitationPMF_eq_prefix_map_snd, PMF.bind_map]; rfl

/-- Real-valued point mass of state-action visitation under a deterministic Markov policy. -/
lemma fhVisitationPMF_det_toReal [DecidableEq A] (H : ℕ) (P : FhTransition S A)
    (π : FhDetMarkovPolicy S A) (h : Fin H) (s : S) (a : A) :
    (fhVisitationPMF H P π.toHistoryPolicy h (s, a)).toReal =
      if a = π h.val s then (fhStateVisitationPMF H P π.toHistoryPolicy h s).toReal else 0 := by
  classical
  have hvis : fhVisitationPMF H P π.toHistoryPolicy h =
      (fhStateVisitationPMF H P π.toHistoryPolicy h).bind fun s' ↦ PMF.pure (s', π h.val s') := by
    rw [FhDetMarkovPolicy.toHistoryPolicy_def, fhVisitationPMF_markov]
    exact congrArg (PMF.bind (fhStateVisitationPMF H P π.toHistoryPolicy h)) (funext fun s' ↦
      by rw [FhDetMarkovPolicy.toMarkovPolicy_apply, PMF.pure_map])
  rw [hvis, PMF.bind_apply, tsum_eq_single s]
  · simp only [PMF.pure_apply, Prod.mk.injEq, true_and]; split_ifs <;> simp
  · intro s' hs'
    have hne : (s, a) ≠ (s', π h.val s') := fun hp ↦ hs' (congrArg Prod.fst hp).symm
    simp [PMF.pure_apply_of_ne _ _ hne]

end PrefixAndVisitation

section TrajValueSection

variable {S : Type u} {A : Type v} [Fintype S] [Fintype A]

/-- Expected trajectory reward under transition model `P` and history-dependent policy `π`. -/
def fhTrajValue (H : ℕ) (r : (Fin H → S × A) → ℝ) (P : FhTransition S A)
    (π : FhHistoryPolicy S A) : ℝ :=
  ∑ τ : Fin H → S × A, (fhTrajPMF H P π τ).toReal * r τ

/-- Definitional unfolding of `ProbabilityTheory.fhTrajValue`. -/
lemma fhTrajValue_def (H : ℕ) (r : (Fin H → S × A) → ℝ) (P : FhTransition S A)
    (π : FhHistoryPolicy S A) :
    fhTrajValue H r P π = ∑ τ : Fin H → S × A, (fhTrajPMF H P π τ).toReal * r τ := by
  rw [fhTrajValue]

/-- Horizon-$0$ trajectory value reduces to `r Fin.elim0`. -/
@[simp] lemma fhTrajValue_zero (r : (Fin 0 → S × A) → ℝ) (P : FhTransition S A)
    (π : FhHistoryPolicy S A) : fhTrajValue 0 r P π = r Fin.elim0 := by
  classical
  rw [fhTrajValue_def, fhTrajPMF_zero, Fintype.sum_unique]
  have hdef : (default : Fin 0 → S × A) = Fin.elim0 := Subsingleton.elim _ _
  rw [hdef, PMF.pure_apply_self, ENNReal.toReal_one, one_mul]

/-- Linearity of `ProbabilityTheory.fhTrajValue` under reward differences. -/
lemma fhTrajValue_sub (H : ℕ) (r₁ r₂ : (Fin H → S × A) → ℝ) (P : FhTransition S A)
    (π : FhHistoryPolicy S A) :
    fhTrajValue H r₁ P π - fhTrajValue H r₂ P π =
      fhTrajValue H (fun τ ↦ r₁ τ - r₂ τ) P π := by
  simp only [fhTrajValue_def, ← Finset.sum_sub_distrib, ← mul_sub]

/-- Expectation of a constant trajectory reward `c` equals `c`. -/
@[simp] lemma fhTrajValue_const (H : ℕ) (c : ℝ) (P : FhTransition S A)
    (π : FhHistoryPolicy S A) : fhTrajValue H (fun _ ↦ c) P π = c := by
  rw [fhTrajValue_def, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

/-- Monotonicity of `ProbabilityTheory.fhTrajValue` in the trajectory reward function. -/
lemma fhTrajValue_mono (H : ℕ) {r₁ r₂ : (Fin H → S × A) → ℝ} (hle : ∀ τ, r₁ τ ≤ r₂ τ)
    (P : FhTransition S A) (π : FhHistoryPolicy S A) :
    fhTrajValue H r₁ P π ≤ fhTrajValue H r₂ P π := by
  rw [fhTrajValue_def, fhTrajValue_def]
  exact Finset.sum_le_sum fun τ _ ↦ mul_le_mul_of_nonneg_left (hle τ) ENNReal.toReal_nonneg

/-- Nonnegativity of `ProbabilityTheory.fhTrajValue` for nonnegative trajectory rewards. -/
lemma fhTrajValue_nonneg (H : ℕ) {r : (Fin H → S × A) → ℝ} (hr : ∀ τ, 0 ≤ r τ)
    (P : FhTransition S A) (π : FhHistoryPolicy S A) : 0 ≤ fhTrajValue H r P π := by
  rw [fhTrajValue_def]; exact Finset.sum_nonneg fun τ _ ↦ mul_nonneg ENNReal.toReal_nonneg (hr τ)

/-- Upper bound on `ProbabilityTheory.fhTrajValue` from a uniform reward upper bound `M`. -/
lemma fhTrajValue_le_const (H : ℕ) {r : (Fin H → S × A) → ℝ} {M : ℝ} (hr : ∀ τ, r τ ≤ M)
    (P : FhTransition S A) (π : FhHistoryPolicy S A) : fhTrajValue H r P π ≤ M :=
  (fhTrajValue_mono H hr P π).trans_eq (fhTrajValue_const H M P π)

/-- Absolute bound on `ProbabilityTheory.fhTrajValue` from `∀ τ, |r τ| ≤ M`. -/
lemma fhTrajValue_abs_le (H : ℕ) {r : (Fin H → S × A) → ℝ} {M : ℝ} (hr : ∀ τ, |r τ| ≤ M)
    (P : FhTransition S A) (π : FhHistoryPolicy S A) : |fhTrajValue H r P π| ≤ M := by
  rw [fhTrajValue_def]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    ∑ τ : Fin H → S × A, |(fhTrajPMF H P π τ).toReal * r τ|
      = ∑ τ : Fin H → S × A, (fhTrajPMF H P π τ).toReal * |r τ| :=
        Finset.sum_congr rfl fun τ _ ↦ by rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ ≤ ∑ τ : Fin H → S × A, (fhTrajPMF H P π τ).toReal * M :=
        Finset.sum_le_sum fun τ _ ↦ mul_le_mul_of_nonneg_left (hr τ) ENNReal.toReal_nonneg
    _ = M := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

end TrajValueSection

end TrajectoryAndVisitation

/-! ### 3. Simulation and Model-Mismatch Lemma -/

section SimulationLemma

private lemma pmf_bind_toReal_apply {α : Type u} {β : Type v} [Fintype α] (p : PMF α)
    (f : α → PMF β) (b : β) : (p.bind f b).toReal = ∑ a : α, (p a).toReal * (f a b).toReal := by
  rw [PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun a _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  exact Finset.sum_congr rfl fun a _ ↦ ENNReal.toReal_mul

private lemma sum_pmf_bind_mul {α : Type u} {β : Type v} [Fintype α] [Fintype β] (p : PMF α)
    (f : α → PMF β) (g : β → ℝ) :
    ∑ b : β, (p.bind f b).toReal * g b =
      ∑ a : α, (p a).toReal * ∑ b : β, (f a b).toReal * g b := by
  simp_rw [pmf_bind_toReal_apply, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ mul_assoc _ _ _

private lemma sum_pmf_map_mul {α : Type u} {β : Type v} [Fintype α] [Fintype β] (p : PMF α)
    (f : α → β) (g : β → ℝ) :
    ∑ b : β, (p.map f b).toReal * g b = ∑ a : α, (p a).toReal * g (f a) := by
  classical
  change ∑ b : β, (p.bind (PMF.pure ∘ f) b).toReal * g b = _
  rw [sum_pmf_bind_mul]; refine Finset.sum_congr rfl fun a _ ↦ congrArg _ ?_
  rw [Finset.sum_eq_single (f a)]
  · simp
  · intro b _ hb; simp [PMF.pure_apply_of_ne _ _ hb]
  · intro hm; exact absurd (Finset.mem_univ (f a)) hm

private lemma abs_sum_pmf_sub_mul_le {α : Type u} [Fintype α] (p q : PMF α) {f : α → ℝ}
    {M : ℝ} (hf : ∀ a, |f a| ≤ M) :
    |∑ a : α, ((p a).toReal - (q a).toReal) * f a| ≤
      M * ∑ a : α, |(p a).toReal - (q a).toReal| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    ∑ a : α, |((p a).toReal - (q a).toReal) * f a|
      = ∑ a : α, |(p a).toReal - (q a).toReal| * |f a| :=
        Finset.sum_congr rfl fun a _ ↦ abs_mul _ _
    _ ≤ ∑ a : α, |(p a).toReal - (q a).toReal| * M :=
        Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hf a) (abs_nonneg _)
    _ = M * ∑ a : α, |(p a).toReal - (q a).toReal| := by rw [← Finset.sum_mul, mul_comm]

private lemma abs_sum_pmf_mul_le {α : Type u} [Fintype α] (p : PMF α) {f : α → ℝ} {M : ℝ}
    (hf : ∀ a, |f a| ≤ M) : |∑ a : α, (p a).toReal * f a| ≤ M := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    ∑ a : α, |(p a).toReal * f a| = ∑ a : α, (p a).toReal * |f a| :=
        Finset.sum_congr rfl fun a _ ↦ by rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ ≤ ∑ a : α, (p a).toReal * M :=
        Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hf a) ENNReal.toReal_nonneg
    _ = M := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

variable {S : Type u} {A : Type v}

private lemma fhPrefixPMF_hybrid_eq_left (P P' : FhTransition S A) (π : FhHistoryPolicy S A) :
    ∀ {t k : ℕ}, k < t → fhPrefixPMF (fhHybridTransition P P' t) π k = fhPrefixPMF P π k := by
  intro t k hk; induction k with
  | zero => rw [fhPrefixPMF_zero, fhPrefixPMF_zero, fhHybridTransition_init_pos P P' hk]
  | succ k ih =>
    rw [fhPrefixPMF_succ, fhPrefixPMF_succ, ih (by omega)]
    refine congrArg (PMF.bind (fhPrefixPMF P π k)) (funext fun h ↦ ?_)
    exact congrArg (PMF.bind (π k h)) (funext fun a ↦ by rw [fhHybridTransition_step_lt P P' hk])

private lemma fhTailTrajPMF_hybrid_eq_right (H : ℕ) (P P' : FhTransition S A)
    (π : FhHistoryPolicy S A) {t m : ℕ} (hm : m ≤ H) (htm : t ≤ m + 1)
    (h : FhHistory S A m) :
    fhTailTrajPMF H (fhHybridTransition P P' t) π m h = fhTailTrajPMF H P' π m h := by
  refine nat_le_backward_ind (P := fun k ↦ ∀ (_ : t ≤ k + 1) (h : FhHistory S A k),
      fhTailTrajPMF H (fhHybridTransition P P' t) π k h = fhTailTrajPMF H P' π k h) H
    (fun _ h0 ↦ by rw [fhTailTrajPMF_of_le H _ π le_rfl, fhTailTrajPMF_of_le H _ π le_rfl])
    (fun m hm ih htm h ↦ by
      rw [fhTailTrajPMF_lt H _ π hm, fhTailTrajPMF_lt H _ π hm]
      refine congrArg (PMF.bind (π m h)) (funext fun a ↦ ?_)
      rw [fhHybridTransition_step_le P P' htm]
      exact congrArg (PMF.bind (P'.step m h.2 a)) (funext fun s' ↦
        ih (by omega) (h.snoc a s'))) hm htm h

variable [Fintype S] [Fintype A]

private lemma abs_fhTrajValue_hybrid_zero_sub_le (H : ℕ) (r : (Fin H → S × A) → ℝ)
    (P P' : FhTransition S A) (π : FhHistoryPolicy S A) {M : ℝ} (hr : ∀ τ, |r τ| ≤ M) :
    |fhTrajValue H r (fhHybridTransition P P' 1) π -
        fhTrajValue H r (fhHybridTransition P P' 0) π| ≤
      M * ∑ s : S, |(P.init s).toReal - (P'.init s).toReal| := by
  let Q₀ : S → PMF (Fin H → S × A) := fun s ↦ fhTailTrajPMF H P' π 0 (FhHistory.init s)
  have h1 : fhTrajPMF H (fhHybridTransition P P' 1) π = P.init.bind Q₀ := by
    rw [fhTrajPMF_eq_init_bind_fhTailTrajPMF, fhHybridTransition_init_pos P P' (by omega)]
    exact congrArg (PMF.bind P.init) (funext fun s ↦
      fhTailTrajPMF_hybrid_eq_right H P P' π (Nat.zero_le H) (by omega) (FhHistory.init s))
  have hdiff : fhTrajValue H r (fhHybridTransition P P' 1) π -
      fhTrajValue H r (fhHybridTransition P P' 0) π =
      ∑ s : S, ((P.init s).toReal - (P'.init s).toReal) *
        ∑ τ : Fin H → S × A, (Q₀ s τ).toReal * r τ := by
    rw [fhTrajValue_def, fhTrajValue_def, h1, fhHybridTransition_zero,
      fhTrajPMF_eq_init_bind_fhTailTrajPMF, sum_pmf_bind_mul, sum_pmf_bind_mul,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ (sub_mul _ _ _).symm
  rw [hdiff]; exact abs_sum_pmf_sub_mul_le P.init P'.init fun s ↦ abs_sum_pmf_mul_le (Q₀ s) hr

private lemma abs_fhTrajValue_hybrid_succ_sub_le (H : ℕ) (r : (Fin H → S × A) → ℝ)
    (P P' : FhTransition S A) (π : FhHistoryPolicy S A) {M : ℝ} (hr : ∀ τ, |r τ| ≤ M)
    {k : ℕ} (hk : k + 1 < H) :
    |fhTrajValue H r (fhHybridTransition P P' (k + 2)) π -
        fhTrajValue H r (fhHybridTransition P P' (k + 1)) π| ≤
      M * ∑ sa : S × A, (fhVisitationPMF H P π ⟨k, by omega⟩ sa).toReal *
        ∑ s' : S, |(P.step k sa.1 sa.2 s').toReal - (P'.step k sa.1 sa.2 s').toReal| := by
  let F : FhHistory S A k → A → S → ℝ := fun hist a s' ↦
    ∑ τ : Fin H → S × A, (fhTailTrajPMF H P' π (k + 1) (hist.snoc a s') τ).toReal * r τ
  have hexp : ∀ (t : ℕ), k < t → t ≤ k + 2 →
      fhTrajValue H r (fhHybridTransition P P' t) π =
        ∑ hist : FhHistory S A k, (fhPrefixPMF P π k hist).toReal *
          ∑ a : A, (π k hist a).toReal *
            ∑ s' : S, ((fhHybridTransition P P' t).step k hist.2 a s').toReal * F hist a s' := by
    intro t hkt htk
    have htraj : fhTrajPMF H (fhHybridTransition P P' t) π =
        (fhPrefixPMF P π k).bind fun hist ↦ (π k hist).bind fun a ↦
          ((fhHybridTransition P P' t).step k hist.2 a).bind fun s' ↦
            fhTailTrajPMF H P' π (k + 1) (hist.snoc a s') := by
      rw [← fhPrefixPMF_bind_fhTailTrajPMF_eq H (fhHybridTransition P P' t) π
          (t := k) (Nat.le_of_lt (by omega)),
        fhPrefixPMF_hybrid_eq_left P P' π hkt]
      refine congrArg (PMF.bind (fhPrefixPMF P π k)) (funext fun hist ↦ ?_)
      rw [fhTailTrajPMF_lt H _ π (by omega)]
      refine congrArg (PMF.bind (π k hist)) (funext fun a ↦ ?_)
      exact congrArg (PMF.bind ((fhHybridTransition P P' t).step k hist.2 a)) (funext fun s' ↦
        fhTailTrajPMF_hybrid_eq_right H P P' π (t := t) (m := k + 1)
          (Nat.le_of_lt hk) htk (hist.snoc a s'))
    rw [fhTrajValue_def, htraj, sum_pmf_bind_mul]
    refine Finset.sum_congr rfl fun hist _ ↦ congrArg _ ?_
    rw [sum_pmf_bind_mul]
    exact Finset.sum_congr rfl fun a _ ↦ congrArg _ (sum_pmf_bind_mul _ _ _)
  have hdiff : fhTrajValue H r (fhHybridTransition P P' (k + 2)) π -
      fhTrajValue H r (fhHybridTransition P P' (k + 1)) π =
      ∑ hist : FhHistory S A k, (fhPrefixPMF P π k hist).toReal *
        ∑ a : A, (π k hist a).toReal *
          ∑ s' : S, ((P.step k hist.2 a s').toReal - (P'.step k hist.2 a s').toReal) *
            F hist a s' := by
    rw [hexp (k + 2) (by omega) (by omega), hexp (k + 1) (by omega) (by omega),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun hist _ ↦ ?_; rw [← mul_sub, ← Finset.sum_sub_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun a _ ↦ ?_)
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun s' _ ↦ by
      rw [fhHybridTransition_step_lt P P' (by omega), fhHybridTransition_step_le P P' le_rfl,
        sub_mul])
  have hvis : ∑ hist : FhHistory S A k, (fhPrefixPMF P π k hist).toReal *
      ∑ a : A, (π k hist a).toReal *
        ∑ s' : S, |(P.step k hist.2 a s').toReal - (P'.step k hist.2 a s').toReal| =
      ∑ sa : S × A, (fhVisitationPMF H P π ⟨k, by omega⟩ sa).toReal *
        ∑ s' : S, |(P.step k sa.1 sa.2 s').toReal - (P'.step k sa.1 sa.2 s').toReal| := by
    rw [fhVisitationPMF_eq_bind_prefix, sum_pmf_bind_mul]
    exact Finset.sum_congr rfl fun hist _ ↦ congrArg _ (sum_pmf_map_mul (π k hist)
      (fun a ↦ (hist.2, a)) (fun sa ↦ ∑ s' : S, |(P.step k sa.1 sa.2 s').toReal -
        (P'.step k sa.1 sa.2 s').toReal|)).symm
  rw [hdiff, ← hvis]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    ∑ hist : FhHistory S A k, |(fhPrefixPMF P π k hist).toReal *
        ∑ a : A, (π k hist a).toReal *
          ∑ s' : S, ((P.step k hist.2 a s').toReal - (P'.step k hist.2 a s').toReal) *
            F hist a s'|
      ≤ ∑ hist : FhHistory S A k, (fhPrefixPMF P π k hist).toReal *
          ∑ a : A, (π k hist a).toReal *
            (M * ∑ s' : S, |(P.step k hist.2 a s').toReal -
              (P'.step k hist.2 a s').toReal|) := by
        refine Finset.sum_le_sum fun hist _ ↦ ?_
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
          ENNReal.toReal_nonneg
        refine Finset.sum_le_sum fun a _ ↦ ?_
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        exact mul_le_mul_of_nonneg_left (abs_sum_pmf_sub_mul_le (P.step k hist.2 a)
          (P'.step k hist.2 a) fun s' ↦ abs_sum_pmf_mul_le _ hr) ENNReal.toReal_nonneg
    _ = M * ∑ hist : FhHistory S A k, (fhPrefixPMF P π k hist).toReal *
          ∑ a : A, (π k hist a).toReal *
            ∑ s' : S, |(P.step k hist.2 a s').toReal - (P'.step k hist.2 a s').toReal| := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun hist _ ↦ ?_
        rw [mul_left_comm]; refine congrArg ((fhPrefixPMF P π k hist).toReal * ·) ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by ring

/-- **Trajectory simulation / model-mismatch lemma** for bounded trajectory rewards
(`∀ τ, |r τ| ≤ M`): bounds the expected return difference by `M` times the initial and
visitation-weighted one-step $\ell_1$ transition errors. -/
theorem abs_fhTrajValue_sub_le_sum_l1 (H : ℕ) (P P' : FhTransition S A)
    (π : FhHistoryPolicy S A) (r : (Fin H → S × A) → ℝ) (M : ℝ) (hr : ∀ τ, |r τ| ≤ M) :
    |fhTrajValue H r P π - fhTrajValue H r P' π| ≤
      M * ((if 0 < H then ∑ s : S, |(P.init s).toReal - (P'.init s).toReal| else 0) +
        ∑ k : Fin (H - 1), ∑ sa : S × A, (fhVisitationPMF H P π ⟨k.val, by omega⟩ sa).toReal *
          ∑ s' : S, |(P.step k.val sa.1 sa.2 s').toReal -
            (P'.step k.val sa.1 sa.2 s').toReal|) := by
  cases H with
  | zero => simp [fhTrajValue_zero]
  | succ m =>
    have htop : fhTrajPMF (m + 1) (fhHybridTransition P P' (m + 1)) π =
        fhTrajPMF (m + 1) P π := by
      rw [fhTrajPMF_succ, fhTrajPMF_succ, fhPrefixPMF_hybrid_eq_left P P' π (Nat.lt_succ_self m)]
    have htele : fhTrajValue (m + 1) r P π - fhTrajValue (m + 1) r P' π =
        ∑ t ∈ Finset.range (m + 1),
          (fhTrajValue (m + 1) r (fhHybridTransition P P' (t + 1)) π -
            fhTrajValue (m + 1) r (fhHybridTransition P P' t) π) := by
      rw [Finset.sum_range_sub (fun t ↦ fhTrajValue (m + 1) r (fhHybridTransition P P' t) π),
        fhHybridTransition_zero]; simp only [fhTrajValue_def, htop]
    have hsplit : ∑ t ∈ Finset.range (m + 1),
        |fhTrajValue (m + 1) r (fhHybridTransition P P' (t + 1)) π -
          fhTrajValue (m + 1) r (fhHybridTransition P P' t) π| =
        |fhTrajValue (m + 1) r (fhHybridTransition P P' 1) π -
          fhTrajValue (m + 1) r (fhHybridTransition P P' 0) π| +
        ∑ k : Fin m,
          |fhTrajValue (m + 1) r (fhHybridTransition P P' (k.val + 2)) π -
            fhTrajValue (m + 1) r (fhHybridTransition P P' (k.val + 1)) π| := by
      rw [Finset.sum_range_succ', Fin.sum_univ_eq_sum_range
        (fun k ↦ |fhTrajValue (m + 1) r (fhHybridTransition P P' (k + 2)) π -
          fhTrajValue (m + 1) r (fhHybridTransition P P' (k + 1)) π|) m]; ring
    have hstep : ∑ k : Fin m,
        |fhTrajValue (m + 1) r (fhHybridTransition P P' (k.val + 2)) π -
          fhTrajValue (m + 1) r (fhHybridTransition P P' (k.val + 1)) π| ≤
        M * ∑ k : Fin m, ∑ sa : S × A,
          (fhVisitationPMF (m + 1) P π ⟨k.val, by omega⟩ sa).toReal *
            ∑ s' : S, |(P.step k.val sa.1 sa.2 s').toReal -
              (P'.step k.val sa.1 sa.2 s').toReal| := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ ↦
        abs_fhTrajValue_hybrid_succ_sub_le (m + 1) r P P' π hr (by omega)
    simp only [Nat.succ_pos', ↓reduceIte]; rw [htele, mul_add]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (hsplit.le.trans (add_le_add
      (abs_fhTrajValue_hybrid_zero_sub_le (m + 1) r P P' π hr) hstep))

/-- One-sided simulation bound for bounded trajectory rewards `∀ τ, |r τ| ≤ M`. -/
theorem fhTrajValue_sub_le_sum_l1 (H : ℕ) (P P' : FhTransition S A) (π : FhHistoryPolicy S A)
    (r : (Fin H → S × A) → ℝ) (M : ℝ) (hr : ∀ τ, |r τ| ≤ M) :
    fhTrajValue H r P π - fhTrajValue H r P' π ≤
      M * ((if 0 < H then ∑ s : S, |(P.init s).toReal - (P'.init s).toReal| else 0) +
        ∑ k : Fin (H - 1), ∑ sa : S × A, (fhVisitationPMF H P π ⟨k.val, by omega⟩ sa).toReal *
          ∑ s' : S, |(P.step k.val sa.1 sa.2 s').toReal - (P'.step k.val sa.1 sa.2 s').toReal|) :=
  (le_abs_self _).trans (abs_fhTrajValue_sub_le_sum_l1 H P P' π r M hr)

/-- Sharpened simulation bound for `0 ≤ r τ ≤ M` improving the leading factor to `M / 2`. -/
theorem abs_fhTrajValue_sub_le_half_sum_l1 (H : ℕ) (P P' : FhTransition S A)
    (π : FhHistoryPolicy S A) (r : (Fin H → S × A) → ℝ) (M : ℝ)
    (hr : ∀ τ, 0 ≤ r τ ∧ r τ ≤ M) :
    |fhTrajValue H r P π - fhTrajValue H r P' π| ≤
      (M / 2) * ((if 0 < H then ∑ s : S, |(P.init s).toReal - (P'.init s).toReal| else 0) +
        ∑ k : Fin (H - 1), ∑ sa : S × A, (fhVisitationPMF H P π ⟨k.val, by omega⟩ sa).toReal *
          ∑ s' : S, |(P.step k.val sa.1 sa.2 s').toReal -
            (P'.step k.val sa.1 sa.2 s').toReal|) := by
  have hshift : fhTrajValue H r P π - fhTrajValue H r P' π =
      fhTrajValue H (fun τ ↦ r τ - M / 2) P π - fhTrajValue H (fun τ ↦ r τ - M / 2) P' π := by
    rw [← fhTrajValue_sub, ← fhTrajValue_sub, fhTrajValue_const, fhTrajValue_const]; ring
  rw [hshift]; exact abs_fhTrajValue_sub_le_sum_l1 H P P' π (fun τ ↦ r τ - M / 2) (M / 2)
    fun τ ↦ abs_le.mpr ⟨by linarith [(hr τ).1], by linarith [(hr τ).2]⟩

/-- Simulation bound for nonnegative bounded trajectory rewards `0 ≤ r τ ≤ M` with factor `M`. -/
theorem abs_fhTrajValue_sub_le_sum_l1_of_nonneg (H : ℕ) (P P' : FhTransition S A)
    (π : FhHistoryPolicy S A) (r : (Fin H → S × A) → ℝ) (M : ℝ)
    (hr : ∀ τ, 0 ≤ r τ ∧ r τ ≤ M) :
    |fhTrajValue H r P π - fhTrajValue H r P' π| ≤
      M * ((if 0 < H then ∑ s : S, |(P.init s).toReal - (P'.init s).toReal| else 0) +
        ∑ k : Fin (H - 1), ∑ sa : S × A, (fhVisitationPMF H P π ⟨k.val, by omega⟩ sa).toReal *
          ∑ s' : S, |(P.step k.val sa.1 sa.2 s').toReal -
            (P'.step k.val sa.1 sa.2 s').toReal|) := by
  obtain ⟨τ₀, _⟩ := (fhTrajPMF H P π).support_nonempty
  have hnonneg : 0 ≤
      ((if 0 < H then ∑ s : S, |(P.init s).toReal - (P'.init s).toReal| else 0) +
        ∑ k : Fin (H - 1), ∑ sa : S × A, (fhVisitationPMF H P π ⟨k.val, by omega⟩ sa).toReal *
          ∑ s' : S, |(P.step k.val sa.1 sa.2 s').toReal - (P'.step k.val sa.1 sa.2 s').toReal|) :=
    add_nonneg (by split_ifs <;> positivity) (Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg
      fun sa _ ↦ mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun s' _ ↦ abs_nonneg _))
  exact (abs_fhTrajValue_sub_le_half_sum_l1 H P P' π r M hr).trans
    (mul_le_mul_of_nonneg_right (by linarith [(hr τ₀).1.trans (hr τ₀).2]) hnonneg)

/-- One-sided simulation bound for nonnegative bounded trajectory rewards `0 ≤ r τ ≤ M`. -/
theorem fhTrajValue_sub_le_sum_l1_of_nonneg (H : ℕ) (P P' : FhTransition S A)
    (π : FhHistoryPolicy S A) (r : (Fin H → S × A) → ℝ) (M : ℝ)
    (hr : ∀ τ, 0 ≤ r τ ∧ r τ ≤ M) :
    fhTrajValue H r P π - fhTrajValue H r P' π ≤
      M * ((if 0 < H then ∑ s : S, |(P.init s).toReal - (P'.init s).toReal| else 0) +
        ∑ k : Fin (H - 1), ∑ sa : S × A, (fhVisitationPMF H P π ⟨k.val, by omega⟩ sa).toReal *
          ∑ s' : S, |(P.step k.val sa.1 sa.2 s').toReal - (P'.step k.val sa.1 sa.2 s').toReal|) :=
  (le_abs_self _).trans (abs_fhTrajValue_sub_le_sum_l1_of_nonneg H P P' π r M hr)

end SimulationLemma

/-! ### 4. Additive Rewards, Performance Difference, and Bellman Optimality -/

section AdditiveAndOptimality

section AdditiveRewardDefs

variable {S : Type u} {A : Type v}

/-- Cumulative additive stagewise trajectory reward $\sum_{h=0}^{H-1} r_h(s_h, a_h)$. -/
def fhAdditiveReward (H : ℕ) (r : ℕ → S → A → ℝ) (τ : Fin H → S × A) : ℝ :=
  ∑ h : Fin H, r h.val (τ h).1 (τ h).2

/-- Definitional unfolding of `ProbabilityTheory.fhAdditiveReward`. -/
lemma fhAdditiveReward_def (H : ℕ) (r : ℕ → S → A → ℝ) :
    fhAdditiveReward H r = fun τ ↦ ∑ h : Fin H, r h.val (τ h).1 (τ h).2 := by
  funext τ; rw [fhAdditiveReward]

/-- Pointwise evaluation of `ProbabilityTheory.fhAdditiveReward`. -/
@[simp] lemma fhAdditiveReward_apply (H : ℕ) (r : ℕ → S → A → ℝ) (τ : Fin H → S × A) :
    fhAdditiveReward H r τ = ∑ h : Fin H, r h.val (τ h).1 (τ h).2 := by rw [fhAdditiveReward]

/-- Horizon-$0$ additive reward vanishes identically. -/
lemma fhAdditiveReward_zero (r : ℕ → S → A → ℝ) (τ : Fin 0 → S × A) :
    fhAdditiveReward 0 r τ = 0 := by simp

private def fhTailReward (H t : ℕ) (r : ℕ → S → A → ℝ) (τ : Fin H → S × A) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin H ↦ t ≤ i.val), r i.val (τ i).1 (τ i).2

private lemma fhTailReward_of_le {H t : ℕ} (ht : H ≤ t) (r : ℕ → S → A → ℝ)
    (τ : Fin H → S × A) : fhTailReward H t r τ = 0 := by
  rw [fhTailReward,
    Finset.filter_eq_empty_iff.mpr fun i _ ↦ not_le.mpr (lt_of_lt_of_le i.isLt ht),
    Finset.sum_empty]

private lemma fhTailReward_zero (H : ℕ) (r : ℕ → S → A → ℝ) (τ : Fin H → S × A) :
    fhTailReward H 0 r τ = fhAdditiveReward H r τ := by
  rw [fhTailReward, fhAdditiveReward_apply]; simp

private lemma fhTailReward_lt {H t : ℕ} (ht : t < H) (r : ℕ → S → A → ℝ)
    (τ : Fin H → S × A) :
    fhTailReward H t r τ = r t (τ ⟨t, ht⟩).1 (τ ⟨t, ht⟩).2 + fhTailReward H (t + 1) r τ := by
  rw [fhTailReward, fhTailReward]
  have hpart : Finset.univ.filter (fun i : Fin H ↦ t ≤ i.val) =
      insert ⟨t, ht⟩ (Finset.univ.filter (fun i : Fin H ↦ t + 1 ≤ i.val)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hpart, Finset.sum_insert (by simp)]

private lemma fhPrefixPMF_det_congr (P : FhTransition S A) (π₁ π₂ : FhDetMarkovPolicy S A) :
    ∀ (t : ℕ) (h : FhHistory S A t),
      (∀ i : Fin t, π₁ i.val (h.1 i).1 = π₂ i.val (h.1 i).1) →
      fhPrefixPMF P π₁.toHistoryPolicy t h = fhPrefixPMF P π₂.toHistoryPolicy t h := by
  intro t; induction t with
  | zero => intro h _; simp
  | succ t ih =>
    intro h' hagree
    classical
    rw [fhPrefixPMF_succ, fhPrefixPMF_succ, PMF.bind_apply, PMF.bind_apply]
    refine tsum_congr fun h ↦ ?_
    by_cases hfit : (∀ i : Fin t, h.1 i = h'.1 i.castSucc) ∧ h.2 = (h'.1 (Fin.last t)).1
    · have hpre := ih h fun i ↦ by simpa [hfit.1 i] using hagree i.castSucc
      have hact : π₁ t h.2 = π₂ t h.2 := by simpa [hfit.2] using hagree (Fin.last t)
      simp only [FhDetMarkovPolicy.toHistoryPolicy_apply, hpre, hact]
    · have hzero : ∀ π : FhDetMarkovPolicy S A,
          ((π.toHistoryPolicy t h).bind fun a ↦
            (P.step t h.2 a).map fun s' ↦ (Fin.snoc h.1 (h.2, a), s')) h' = 0 := by
        intro π; rw [FhDetMarkovPolicy.toHistoryPolicy_apply, PMF.pure_bind, PMF.map_apply,
          tsum_eq_zero_iff]
        intro s'; split_ifs with heq
        · exfalso; refine hfit ⟨fun i ↦ ?_, ?_⟩
          · have := congrArg (fun p : FhHistory S A (t + 1) ↦ p.1 i.castSucc) heq
            simpa [Fin.snoc_castSucc] using this.symm
          · have := congrArg (fun p : FhHistory S A (t + 1) ↦ (p.1 (Fin.last t)).1) heq
            simpa [Fin.snoc_last] using this.symm
        · rfl
      rw [hzero π₁, hzero π₂, mul_zero, mul_zero]

private lemma fhTrajPMF_det_congr (H : ℕ) (P : FhTransition S A)
    (π₁ π₂ : FhDetMarkovPolicy S A) (τ : Fin H → S × A)
    (hagree : ∀ h : Fin H, π₁ h.val (τ h).1 = π₂ h.val (τ h).1) :
    fhTrajPMF H P π₁.toHistoryPolicy τ = fhTrajPMF H P π₂.toHistoryPolicy τ := by
  cases H with
  | zero => simp
  | succ k =>
    classical
    rw [fhTrajPMF_succ, fhTrajPMF_succ, PMF.bind_apply, PMF.bind_apply]
    refine tsum_congr fun h ↦ ?_
    by_cases hfit : (∀ i : Fin k, h.1 i = τ i.castSucc) ∧ h.2 = (τ (Fin.last k)).1
    · have hpre := fhPrefixPMF_det_congr P π₁ π₂ k h fun i ↦ by
        simpa [hfit.1 i] using hagree i.castSucc
      have hact : π₁ k h.2 = π₂ k h.2 := by simpa [hfit.2] using hagree (Fin.last k)
      simp only [FhDetMarkovPolicy.toHistoryPolicy_apply, hpre, hact]
    · have hzero : ∀ π : FhDetMarkovPolicy S A,
          ((π.toHistoryPolicy k h).map fun a ↦ Fin.snoc h.1 (h.2, a)) τ = 0 := by
        intro π; rw [FhDetMarkovPolicy.toHistoryPolicy_apply, PMF.pure_map, PMF.pure_apply_of_ne]
        intro heq; refine hfit ⟨fun i ↦ ?_, ?_⟩
        · have := congrArg (fun f : Fin (k + 1) → S × A ↦ f i.castSucc) heq
          simpa [Fin.snoc_castSucc] using this.symm
        · have := congrArg (fun f : Fin (k + 1) → S × A ↦ (f (Fin.last k)).1) heq
          simpa [Fin.snoc_last] using this.symm
      rw [hzero π₁, hzero π₂, mul_zero, mul_zero]

private lemma fhTrajPMF_toReal_le_stateVisitation (H : ℕ) (P : FhTransition S A)
    (π : FhHistoryPolicy S A) (τ : Fin H → S × A) (h : Fin H) :
    (fhTrajPMF H P π τ).toReal ≤ (fhStateVisitationPMF H P π h (τ h).1).toReal := by
  classical
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [fhStateVisitationPMF_def, PMF.map_apply]
  exact (le_tsum (fun τ' : Fin H → S × A ↦
    if (τ h).1 = (τ' h).1 then fhTrajPMF H P π τ' else 0) τ).trans_eq' (by simp)

end AdditiveRewardDefs

section MarkovBellmanSection

variable {S : Type u} {A : Type v} [Fintype S] [Fintype A]

private lemma sum_det_policy_mul (a₀ : A) (f : A → ℝ) :
    ∑ a : A, (PMF.pure a₀ a).toReal * f a = f a₀ := by
  classical
  rw [Finset.sum_eq_single a₀]
  · simp
  · intro a _ ha; simp [PMF.pure_apply_of_ne _ _ ha]
  · intro hm; exact absurd (Finset.mem_univ a₀) hm

private lemma sum_fhTailTrajPMF_snoc_tailReward (H : ℕ) (P : FhTransition S A)
    (r : ℕ → S → A → ℝ) (π : FhHistoryPolicy S A) {t : ℕ} (ht : t < H)
    (h : FhHistory S A t) (a : A) (s' : S) :
    ∑ τ : Fin H → S × A,
      (fhTailTrajPMF H P π (t + 1) (h.snoc a s') τ).toReal * fhTailReward H t r τ =
    r t h.2 a + ∑ τ : Fin H → S × A,
      (fhTailTrajPMF H P π (t + 1) (h.snoc a s') τ).toReal * fhTailReward H (t + 1) r τ := by
  have hcongr : ∑ τ : Fin H → S × A,
      (fhTailTrajPMF H P π (t + 1) (h.snoc a s') τ).toReal * fhTailReward H t r τ =
      ∑ τ : Fin H → S × A, (fhTailTrajPMF H P π (t + 1) (h.snoc a s') τ).toReal *
        (r t h.2 a + fhTailReward H (t + 1) r τ) := by
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    by_cases hmem : τ ∈ (fhTailTrajPMF H P π (t + 1) (h.snoc a s')).support
    · rw [fhTailReward_lt ht, fhTailTrajPMF_snoc_coord H P π ht h a s' hmem]
    · rw [PMF.mem_support_iff, not_not] at hmem
      have h0 : (fhTailTrajPMF H P π (t + 1) (h.snoc a s') τ).toReal = 0 := by
        rw [FhHistory.snoc_apply] at hmem ⊢; simp [hmem]
      rw [h0, zero_mul, zero_mul]
  rw [hcongr]
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

/-- Time-inhomogeneous Markov state-value function $V_h^\pi(s)$ for horizon `H`. -/
def fhMarkovV (H : ℕ) (P : FhTransition S A) (r : ℕ → S → A → ℝ) (π : FhMarkovPolicy S A)
    (h : ℕ) (s : S) : ℝ :=
  if h < H then ∑ a : A, (π h s a).toReal * (r h s a +
    ∑ s' : S, (P.step h s a s').toReal * fhMarkovV H P r π (h + 1) s') else 0
termination_by H - h

/-- At or past horizon `H`, `ProbabilityTheory.fhMarkovV` vanishes. -/
@[simp] lemma fhMarkovV_of_le (H : ℕ) (P : FhTransition S A) (r : ℕ → S → A → ℝ)
    (π : FhMarkovPolicy S A) {h : ℕ} (hh : H ≤ h) (s : S) :
    fhMarkovV H P r π h s = 0 := by rw [fhMarkovV]; simp [not_lt.mpr hh]

/-- One-step Bellman recursion for `ProbabilityTheory.fhMarkovV` when `h < H`. -/
lemma fhMarkovV_step (H : ℕ) (P : FhTransition S A) (r : ℕ → S → A → ℝ)
    (π : FhMarkovPolicy S A) {h : ℕ} (hh : h < H) (s : S) :
    fhMarkovV H P r π h s = ∑ a : A, (π h s a).toReal * (r h s a +
      ∑ s' : S, (P.step h s a s').toReal * fhMarkovV H P r π (h + 1) s') := by
  conv_lhs => rw [fhMarkovV]
  simp [hh]

/-- Time-inhomogeneous Markov action-value function $Q_h^\pi(s, a)$. -/
def fhMarkovQ (H : ℕ) (P : FhTransition S A) (r : ℕ → S → A → ℝ) (π : FhMarkovPolicy S A)
    (h : ℕ) (s : S) (a : A) : ℝ :=
  r h s a + ∑ s' : S, (P.step h s a s').toReal * fhMarkovV H P r π (h + 1) s'

/-- Definitional unfolding of `ProbabilityTheory.fhMarkovQ`. -/
lemma fhMarkovQ_def (H : ℕ) (P : FhTransition S A) (r : ℕ → S → A → ℝ)
    (π : FhMarkovPolicy S A) :
    fhMarkovQ H P r π = fun h s a ↦
      r h s a + ∑ s' : S, (P.step h s a s').toReal * fhMarkovV H P r π (h + 1) s' := by
  funext h s a; rw [fhMarkovQ]

/-- Pointwise Bellman expansion of `ProbabilityTheory.fhMarkovQ`. -/
lemma fhMarkovQ_eq (H : ℕ) (P : FhTransition S A) (r : ℕ → S → A → ℝ)
    (π : FhMarkovPolicy S A) (h : ℕ) (s : S) (a : A) :
    fhMarkovQ H P r π h s a =
      r h s a + ∑ s' : S, (P.step h s a s').toReal * fhMarkovV H P r π (h + 1) s' := by
  rw [fhMarkovQ]

/-- Expectation identity relating `fhMarkovV` and `fhMarkovQ` for `h < H`. -/
lemma fhMarkovV_eq_sum_fhMarkovQ (H : ℕ) (P : FhTransition S A) (r : ℕ → S → A → ℝ)
    (π : FhMarkovPolicy S A) {h : ℕ} (hh : h < H) (s : S) :
    fhMarkovV H P r π h s = ∑ a : A, (π h s a).toReal * fhMarkovQ H P r π h s a := by
  rw [fhMarkovV_step H P r π hh]; simp_rw [fhMarkovQ_eq]

private lemma sum_fhTailTrajPMF_tailReward_markov (H : ℕ) (P : FhTransition S A)
    (r : ℕ → S → A → ℝ) (π : FhMarkovPolicy S A) {t : ℕ} (ht : t ≤ H) (h : FhHistory S A t) :
    ∑ τ : Fin H → S × A, (fhTailTrajPMF H P π.toHistoryPolicy t h τ).toReal *
        fhTailReward H t r τ = fhMarkovV H P r π t h.2 := by
  refine nat_le_backward_ind (P := fun m ↦ ∀ h : FhHistory S A m,
      ∑ τ : Fin H → S × A, (fhTailTrajPMF H P π.toHistoryPolicy m h τ).toReal *
        fhTailReward H m r τ = fhMarkovV H P r π m h.2) H
    (fun h ↦ by simp_rw [fhTailReward_of_le (H := H) (t := H) le_rfl, mul_zero,
      Finset.sum_const_zero]; rw [fhMarkovV_of_le H P r π le_rfl])
    (fun m hm ih h ↦ by
      rw [fhTailTrajPMF_lt H P π.toHistoryPolicy hm h, sum_pmf_bind_mul,
        fhMarkovV_step H P r π hm, FhMarkovPolicy.toHistoryPolicy_apply]
      refine Finset.sum_congr rfl fun a _ ↦ congrArg _ ?_; rw [sum_pmf_bind_mul]
      have hinner : ∀ s' : S, ∑ τ : Fin H → S × A, (fhTailTrajPMF H P π.toHistoryPolicy (m + 1)
          (h.snoc a s') τ).toReal * fhTailReward H m r τ =
          r m h.2 a + fhMarkovV H P r π (m + 1) s' := fun s' ↦ by
        rw [sum_fhTailTrajPMF_snoc_tailReward H P r π.toHistoryPolicy hm h a s',
          ih (h.snoc a s'), FhHistory.snoc_apply]
      simp_rw [hinner, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, PMF.sum_toReal_eq_one,
        one_mul]) ht h

/-- Exact equivalence between trajectory-level additive expectation and backward Markov value. -/
theorem fhTrajValue_additive_eq (H : ℕ) (P : FhTransition S A) (r : ℕ → S → A → ℝ)
    (π : FhMarkovPolicy S A) :
    fhTrajValue H (fhAdditiveReward H r) P π.toHistoryPolicy =
      ∑ s : S, (P.init s).toReal * fhMarkovV H P r π 0 s := by
  rw [fhTrajValue_def, fhTrajPMF_eq_init_bind_fhTailTrajPMF, sum_pmf_bind_mul]
  refine Finset.sum_congr rfl fun s₀ _ ↦ congrArg _ ?_; simp_rw [← fhTailReward_zero H r]
  exact sum_fhTailTrajPMF_tailReward_markov H P r π (Nat.zero_le H) (FhHistory.init s₀)

/-- **Finite-horizon performance difference lemma** for nonstationary Markov policies. -/
theorem fhTrajValue_additive_sub_eq_sum_advantage (H : ℕ) (P : FhTransition S A)
    (r : ℕ → S → A → ℝ) (π π' : FhMarkovPolicy S A) :
    fhTrajValue H (fhAdditiveReward H r) P π.toHistoryPolicy -
        fhTrajValue H (fhAdditiveReward H r) P π'.toHistoryPolicy =
      ∑ h : Fin H, ∑ s : S, (fhStateVisitationPMF H P π'.toHistoryPolicy h s).toReal *
        ∑ a : A, ((π h.val s a).toReal - (π' h.val s a).toReal) * fhMarkovQ H P r π h.val s a := by
  cases H with
  | zero => simp
  | succ m =>
    let Φ : ℕ → ℝ := fun t ↦
      ∑ s : S, ((fhPrefixPMF P π'.toHistoryPolicy t).map Prod.snd s).toReal *
        (fhMarkovV (m + 1) P r π t s - fhMarkovV (m + 1) P r π' t s)
    have hstep : ∀ t (ht : t < m + 1), Φ t - Φ (t + 1) =
        ∑ s : S, (fhStateVisitationPMF (m + 1) P π'.toHistoryPolicy ⟨t, ht⟩ s).toReal *
          ∑ a : A, ((π t s a).toReal - (π' t s a).toReal) * fhMarkovQ (m + 1) P r π t s a := by
      intro t ht
      have hpref : (fhPrefixPMF P π'.toHistoryPolicy (t + 1)).map Prod.snd =
          ((fhPrefixPMF P π'.toHistoryPolicy t).map Prod.snd).bind fun s ↦
            (π' t s).bind fun a ↦ P.step t s a := by
        rw [fhPrefixPMF_succ, PMF.map_bind, PMF.bind_map]
        refine congrArg (PMF.bind (fhPrefixPMF P π'.toHistoryPolicy t)) (funext fun h ↦ ?_)
        rw [FhMarkovPolicy.toHistoryPolicy_apply, PMF.map_bind]
        exact congrArg (PMF.bind (π' t h.2)) (funext fun a ↦
          by rw [PMF.map_comp]; exact PMF.map_id (P.step t h.2 a))
      have hsucc : Φ (t + 1) = ∑ s : S,
          ((fhPrefixPMF P π'.toHistoryPolicy t).map Prod.snd s).toReal * ∑ a : A,
            (π' t s a).toReal *
              (fhMarkovQ (m + 1) P r π t s a - fhMarkovQ (m + 1) P r π' t s a) := by
        dsimp only [Φ]; rw [hpref, sum_pmf_bind_mul]
        refine Finset.sum_congr rfl fun s _ ↦ congrArg _ ?_; rw [sum_pmf_bind_mul]
        exact Finset.sum_congr rfl fun a _ ↦ congrArg _ (by
          rw [fhMarkovQ_eq, fhMarkovQ_eq, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun s' _ ↦ mul_sub _ _ _)
      dsimp only [Φ] at hsucc ⊢
      rw [hsucc, ← Finset.sum_sub_distrib, ← fhStateVisitationPMF_eq_prefix_map_snd (m + 1) P
        π'.toHistoryPolicy ⟨t, ht⟩]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← mul_sub, fhMarkovV_eq_sum_fhMarkovQ _ _ _ _ ht,
        fhMarkovV_eq_sum_fhMarkovQ _ _ _ _ ht, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact congrArg _ (Finset.sum_congr rfl fun a _ ↦ by ring)
    have h0 : Φ 0 = fhTrajValue (m + 1) (fhAdditiveReward (m + 1) r) P π.toHistoryPolicy -
        fhTrajValue (m + 1) (fhAdditiveReward (m + 1) r) P π'.toHistoryPolicy := by
      dsimp only [Φ]; rw [fhPrefixPMF_zero_map_snd, fhTrajValue_additive_eq,
        fhTrajValue_additive_eq, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ ↦ mul_sub _ _ _
    have hm1 : Φ (m + 1) = 0 := by
      dsimp only [Φ]
      simp_rw [fhMarkovV_of_le (m + 1) P r _ le_rfl, sub_self, mul_zero, Finset.sum_const_zero]
    rw [← h0, ← sub_zero (Φ 0), ← hm1, (Finset.sum_range_sub' Φ (m + 1)).symm,
      ← Fin.sum_univ_eq_sum_range _ (m + 1)]
    exact Finset.sum_congr rfl fun h _ ↦ hstep h.val h.isLt

/-- Performance difference identity when `π'` is a deterministic Markov policy. -/
theorem fhTrajValue_additive_sub_det_eq (H : ℕ) (P : FhTransition S A) (r : ℕ → S → A → ℝ)
    (π : FhMarkovPolicy S A) (π' : FhDetMarkovPolicy S A) :
    fhTrajValue H (fhAdditiveReward H r) P π.toHistoryPolicy -
        fhTrajValue H (fhAdditiveReward H r) P π'.toHistoryPolicy =
      ∑ h : Fin H, ∑ s : S, (fhStateVisitationPMF H P π'.toHistoryPolicy h s).toReal *
        (fhMarkovV H P r π h.val s - fhMarkovQ H P r π h.val s (π' h.val s)) := by
  rw [FhDetMarkovPolicy.toHistoryPolicy_def, fhTrajValue_additive_sub_eq_sum_advantage]
  refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun s _ ↦ congrArg _ ?_
  simp_rw [sub_mul, Finset.sum_sub_distrib, FhDetMarkovPolicy.toMarkovPolicy_apply,
    sum_det_policy_mul, fhMarkovV_eq_sum_fhMarkovQ H P r π h.isLt s]

/-- Performance difference identity when both policies are deterministic Markov policies. -/
theorem fhTrajValue_additive_sub_det_det_eq (H : ℕ) (P : FhTransition S A)
    (r : ℕ → S → A → ℝ) (π π' : FhDetMarkovPolicy S A) :
    fhTrajValue H (fhAdditiveReward H r) P π.toHistoryPolicy -
        fhTrajValue H (fhAdditiveReward H r) P π'.toHistoryPolicy =
      ∑ h : Fin H, ∑ s : S, (fhStateVisitationPMF H P π'.toHistoryPolicy h s).toReal *
        (fhMarkovQ H P r π.toMarkovPolicy h.val s (π h.val s) -
          fhMarkovQ H P r π.toMarkovPolicy h.val s (π' h.val s)) := by
  rw [FhDetMarkovPolicy.toHistoryPolicy_def, fhTrajValue_additive_sub_det_eq]
  refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun s _ ↦ congrArg _ ?_
  simp_rw [fhMarkovV_eq_sum_fhMarkovQ H P r π.toMarkovPolicy h.isLt s,
    FhDetMarkovPolicy.toMarkovPolicy_apply, sum_det_policy_mul]

section OptimalBellmanSection

variable [Nonempty A]

/-- Optimal finite-horizon state-value function $V_h^*(s)$ via backward dynamic programming. -/
def fhOptV (H : ℕ) (P : FhTransition S A) (r : ℕ → S → A → ℝ) (h : ℕ) (s : S) : ℝ :=
  if h < H then Finset.univ.sup' Finset.univ_nonempty fun a : A ↦
    r h s a + ∑ s' : S, (P.step h s a s').toReal * fhOptV H P r (h + 1) s' else 0
termination_by H - h

/-- At or past horizon `H`, `ProbabilityTheory.fhOptV` vanishes. -/
@[simp] lemma fhOptV_of_le (H : ℕ) (P : FhTransition S A) (r : ℕ → S → A → ℝ) {h : ℕ}
    (hh : H ≤ h) (s : S) : fhOptV H P r h s = 0 := by rw [fhOptV]; simp [not_lt.mpr hh]

/-- Optimal finite-horizon action-value function $Q_h^*(s, a)$. -/
def fhOptQ (H : ℕ) (P : FhTransition S A) (r : ℕ → S → A → ℝ) (h : ℕ) (s : S) (a : A) : ℝ :=
  r h s a + ∑ s' : S, (P.step h s a s').toReal * fhOptV H P r (h + 1) s'

/-- Definitional unfolding of `ProbabilityTheory.fhOptQ`. -/
lemma fhOptQ_def (H : ℕ) (P : FhTransition S A) (r : ℕ → S → A → ℝ) :
    fhOptQ H P r = fun h s a ↦
      r h s a + ∑ s' : S, (P.step h s a s').toReal * fhOptV H P r (h + 1) s' := by
  funext h s a; rw [fhOptQ]

/-- Pointwise expansion of `ProbabilityTheory.fhOptQ`. -/
lemma fhOptQ_eq (H : ℕ) (P : FhTransition S A) (r : ℕ → S → A → ℝ) (h : ℕ) (s : S)
    (a : A) :
    fhOptQ H P r h s a =
      r h s a + ∑ s' : S, (P.step h s a s').toReal * fhOptV H P r (h + 1) s' := by rw [fhOptQ]

/-- Bellman optimality equation `V_h^*(s) = max_a Q_h^*(s, a)` for `h < H`. -/
lemma fhOptV_step (H : ℕ) (P : FhTransition S A) (r : ℕ → S → A → ℝ) {h : ℕ}
    (hh : h < H) (s : S) :
    fhOptV H P r h s = Finset.univ.sup' Finset.univ_nonempty fun a : A ↦ fhOptQ H P r h s a := by
  conv_lhs => rw [fhOptV]
  simp only [hh, ↓reduceIte]; simp_rw [fhOptQ_eq]

/-- Every action satisfies `fhOptQ H P r h s a ≤ fhOptV H P r h s` for `h < H`. -/
lemma fhOptQ_le_fhOptV (H : ℕ) (P : FhTransition S A) (r : ℕ → S → A → ℝ) {h : ℕ}
    (hh : h < H) (s : S) (a : A) : fhOptQ H P r h s a ≤ fhOptV H P r h s := by
  rw [fhOptV_step H P r hh]
  exact Finset.le_sup' (fun b : A ↦ fhOptQ H P r h s b) (Finset.mem_univ a)

/-- Optimal advantage function $A_h^*(s, a) = Q_h^*(s, a) - V_h^*(s)$. -/
def fhOptAdv (H : ℕ) (P : FhTransition S A) (r : ℕ → S → A → ℝ) (h : ℕ) (s : S)
    (a : A) : ℝ := fhOptQ H P r h s a - fhOptV H P r h s

/-- Definitional unfolding of `ProbabilityTheory.fhOptAdv`. -/
lemma fhOptAdv_def (H : ℕ) (P : FhTransition S A) (r : ℕ → S → A → ℝ) :
    fhOptAdv H P r = fun h s a ↦ fhOptQ H P r h s a - fhOptV H P r h s := by
  funext h s a; rw [fhOptAdv]

/-- Pointwise evaluation of `ProbabilityTheory.fhOptAdv`. -/
@[simp] lemma fhOptAdv_apply (H : ℕ) (P : FhTransition S A) (r : ℕ → S → A → ℝ) (h : ℕ)
    (s : S) (a : A) : fhOptAdv H P r h s a = fhOptQ H P r h s a - fhOptV H P r h s := by
  rw [fhOptAdv]

/-- Optimal advantage is nonpositive for all stages `h < H`. -/
lemma fhOptAdv_nonpos (H : ℕ) (P : FhTransition S A) (r : ℕ → S → A → ℝ) {h : ℕ}
    (hh : h < H) (s : S) (a : A) : fhOptAdv H P r h s a ≤ 0 := by
  rw [fhOptAdv_apply]; exact sub_nonpos.mpr (fhOptQ_le_fhOptV H P r hh s a)

/-- Deterministic greedy optimal policy choosing an action maximizing `fhOptQ` at `(h, s)`. -/
def fhOptPolicy (H : ℕ) (P : FhTransition S A) (r : ℕ → S → A → ℝ) : FhDetMarkovPolicy S A :=
  fun h s ↦ Classical.choose
    (Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := A)) (fun a : A ↦ fhOptQ H P r h s a))

/-- At every stage `h < H`, `fhOptPolicy` attains `fhOptV` in `fhOptQ`. -/
lemma fhOptQ_fhOptPolicy_eq_fhOptV (H : ℕ) (P : FhTransition S A) (r : ℕ → S → A → ℝ)
    {h : ℕ} (hh : h < H) (s : S) :
    fhOptQ H P r h s (fhOptPolicy H P r h s) = fhOptV H P r h s := by
  rw [fhOptPolicy, fhOptV_step H P r hh]
  exact (Classical.choose_spec
    (Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := A))
      (fun a : A ↦ fhOptQ H P r h s a))).2.symm

/-- `fhOptPolicy` achieves zero optimal advantage at all stages `h < H`. -/
lemma fhOptAdv_fhOptPolicy_eq_zero (H : ℕ) (P : FhTransition S A) (r : ℕ → S → A → ℝ)
    {h : ℕ} (hh : h < H) (s : S) :
    fhOptAdv H P r h s (fhOptPolicy H P r h s) = 0 := by
  rw [fhOptAdv_apply, fhOptQ_fhOptPolicy_eq_fhOptV H P r hh s, sub_self]

/-- Every Markov policy satisfies `fhMarkovV H P r π h s ≤ fhOptV H P r h s`. -/
theorem fhMarkovV_le_fhOptV (H : ℕ) (P : FhTransition S A) (r : ℕ → S → A → ℝ)
    (π : FhMarkovPolicy S A) : ∀ h s, fhMarkovV H P r π h s ≤ fhOptV H P r h s := by
  intro h s; by_cases hh : h < H
  · refine nat_le_backward_ind (P := fun m ↦ ∀ s', fhMarkovV H P r π m s' ≤ fhOptV H P r m s')
      H (fun s' ↦ by simp) (fun m hm ih s' ↦ ?_) (Nat.le_of_lt hh) s
    rw [fhMarkovV_eq_sum_fhMarkovQ H P r π hm]
    have hq : ∀ a : A, fhMarkovQ H P r π m s' a ≤ fhOptQ H P r m s' a := fun a ↦ by
      rw [fhMarkovQ_eq, fhOptQ_eq]
      exact add_le_add_right
        (Finset.sum_le_sum fun s'' _ ↦ mul_le_mul_of_nonneg_left (ih s'') ENNReal.toReal_nonneg) _
    calc
      ∑ a : A, (π m s' a).toReal * fhMarkovQ H P r π m s' a
        ≤ ∑ a : A, (π m s' a).toReal * fhOptV H P r m s' := Finset.sum_le_sum fun a _ ↦
          mul_le_mul_of_nonneg_left ((hq a).trans (fhOptQ_le_fhOptV H P r hm s' a))
            ENNReal.toReal_nonneg
      _ = fhOptV H P r m s' := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  · simp [not_lt.mp hh]

/-- Deterministic Markov `π` attains `fhOptV` iff `fhOptQ H P r h s (π h s) = fhOptV H P r h s`
for all `h < H` and `s`. -/
theorem fhMarkovV_eq_fhOptV_iff_fhOptQ_eq (H : ℕ) (P : FhTransition S A)
    (r : ℕ → S → A → ℝ) (π : FhDetMarkovPolicy S A) :
    (∀ h s, fhMarkovV H P r π.toMarkovPolicy h s = fhOptV H P r h s) ↔
      (∀ h < H, ∀ s, fhOptQ H P r h s (π h s) = fhOptV H P r h s) := by
  constructor
  · intro hOpt h hh s
    rw [← hOpt h s, fhMarkovV_eq_sum_fhMarkovQ H P r π.toMarkovPolicy hh s]
    simp_rw [FhDetMarkovPolicy.toMarkovPolicy_apply, sum_det_policy_mul, fhMarkovQ_eq, fhOptQ_eq]
    congr 1; exact Finset.sum_congr rfl fun s' _ ↦ by rw [hOpt (h + 1) s']
  · intro hMax h s; by_cases hh : h < H
    · refine nat_le_backward_ind (P := fun m ↦ ∀ s',
          fhMarkovV H P r π.toMarkovPolicy m s' = fhOptV H P r m s')
        H (fun s' ↦ by simp) (fun m hm ih s' ↦ ?_) (Nat.le_of_lt hh) s
      rw [fhMarkovV_eq_sum_fhMarkovQ H P r π.toMarkovPolicy hm s']
      simp_rw [FhDetMarkovPolicy.toMarkovPolicy_apply, sum_det_policy_mul, fhMarkovQ_eq, ih,
        ← fhOptQ_eq, hMax m hm s']
    · simp [not_lt.mp hh]

/-- The greedy deterministic policy `fhOptPolicy` attains `fhOptV` at every stage and state. -/
theorem fhMarkovV_fhOptPolicy_eq (H : ℕ) (P : FhTransition S A) (r : ℕ → S → A → ℝ)
    (h : ℕ) (s : S) :
    fhMarkovV H P r (fhOptPolicy H P r).toMarkovPolicy h s = fhOptV H P r h s :=
  (fhMarkovV_eq_fhOptV_iff_fhOptQ_eq H P r (fhOptPolicy H P r)).mpr
    (fun _ hh s' ↦ fhOptQ_fhOptPolicy_eq_fhOptV H P r hh s') h s

private lemma sum_fhTailTrajPMF_tailReward_le_fhOptV (H : ℕ) (P : FhTransition S A)
    (r : ℕ → S → A → ℝ) (π : FhHistoryPolicy S A) {t : ℕ} (ht : t ≤ H) (h : FhHistory S A t) :
    ∑ τ : Fin H → S × A, (fhTailTrajPMF H P π t h τ).toReal * fhTailReward H t r τ ≤
      fhOptV H P r t h.2 := by
  refine nat_le_backward_ind (P := fun m ↦ ∀ h : FhHistory S A m,
      ∑ τ : Fin H → S × A, (fhTailTrajPMF H P π m h τ).toReal * fhTailReward H m r τ ≤
        fhOptV H P r m h.2) H
    (fun h ↦ by simp_rw [fhTailReward_of_le (H := H) (t := H) le_rfl, mul_zero,
      Finset.sum_const_zero]; rw [fhOptV_of_le H P r le_rfl])
    (fun m hm ih h ↦ by
      rw [fhTailTrajPMF_lt H P π hm h, sum_pmf_bind_mul]
      have houter : ∀ a : A, ∑ s' : S, (P.step m h.2 a s').toReal * ∑ τ : Fin H → S × A,
          (fhTailTrajPMF H P π (m + 1) (h.snoc a s') τ).toReal * fhTailReward H m r τ ≤
          fhOptQ H P r m h.2 a := fun a ↦ by
        rw [fhOptQ_eq]
        calc
          ∑ s' : S, (P.step m h.2 a s').toReal * _
            ≤ ∑ s' : S, (P.step m h.2 a s').toReal * (r m h.2 a + fhOptV H P r (m + 1) s') :=
              Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left
                (by rw [sum_fhTailTrajPMF_snoc_tailReward H P r π hm h a s']
                    exact add_le_add_right (ih (h.snoc a s')) _) ENNReal.toReal_nonneg
          _ = r m h.2 a + ∑ s' : S, (P.step m h.2 a s').toReal * fhOptV H P r (m + 1) s' := by
              simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, PMF.sum_toReal_eq_one,
                one_mul]
      calc
        ∑ a : A, (π m h a).toReal * ∑ b : Fin H → S × A, ((P.step m h.2 a).bind
            (fun s' ↦ fhTailTrajPMF H P π (m + 1) (h.snoc a s')) b).toReal * fhTailReward H m r b
          = ∑ a : A, (π m h a).toReal * ∑ s' : S, (P.step m h.2 a s').toReal *
              ∑ τ : Fin H → S × A, (fhTailTrajPMF H P π (m + 1) (h.snoc a s') τ).toReal *
                fhTailReward H m r τ :=
            Finset.sum_congr rfl fun a _ ↦ congrArg _ (sum_pmf_bind_mul _ _ _)
        _ ≤ ∑ a : A, (π m h a).toReal * fhOptV H P r m h.2 :=
            Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
              ((houter a).trans (fhOptQ_le_fhOptV H P r hm h.2 a)) ENNReal.toReal_nonneg
        _ = fhOptV H P r m h.2 := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]) ht h

/-- **Bellman optimality over all history-dependent policies**: no history-dependent randomized
policy can exceed the optimal backward-induction Markov value. -/
theorem fhTrajValue_additive_le_fhOptV (H : ℕ) (P : FhTransition S A) (r : ℕ → S → A → ℝ)
    (π : FhHistoryPolicy S A) :
    fhTrajValue H (fhAdditiveReward H r) P π ≤
      ∑ s : S, (P.init s).toReal * fhOptV H P r 0 s := by
  rw [fhTrajValue_def, fhTrajPMF_eq_init_bind_fhTailTrajPMF, sum_pmf_bind_mul]
  refine Finset.sum_le_sum fun s₀ _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  simp_rw [← fhTailReward_zero H r]
  exact sum_fhTailTrajPMF_tailReward_le_fhOptV H P r π (Nat.zero_le H) (FhHistory.init s₀)

/-- The deterministic Markov policy `fhOptPolicy` maximizes `fhTrajValue` over all
history-dependent randomized policies. -/
theorem fhTrajValue_additive_le_fhOptPolicy (H : ℕ) (P : FhTransition S A)
    (r : ℕ → S → A → ℝ) (π : FhHistoryPolicy S A) :
    fhTrajValue H (fhAdditiveReward H r) P π ≤
      fhTrajValue H (fhAdditiveReward H r) P (fhOptPolicy H P r).toHistoryPolicy := by
  refine (fhTrajValue_additive_le_fhOptV H P r π).trans_eq ?_
  rw [FhDetMarkovPolicy.toHistoryPolicy_def, fhTrajValue_additive_eq]
  exact Finset.sum_congr rfl fun s _ ↦ congrArg _ (fhMarkovV_fhOptPolicy_eq H P r 0 s).symm

/-- **Unique-optimal trajectory telescoping suboptimality bound**: if deterministic `πStar`
attains `fhOptV`, is uniquely optimal at reachable states under `πStar`, and cumulative rewards
lie in `[0, rMax]`, then `V^{π*} - V^{\hat{π}}` is bounded by `rMax` times the expected reachable
suboptimal action frequency under `πStar`. -/
theorem fhTrajValue_sub_le_sum_reach_subopt (H : ℕ) (P : FhTransition S A)
    (r : ℕ → S → A → ℝ) (πStar πHat : FhDetMarkovPolicy S A) (rMax : ℝ)
    (hOpt : ∀ h s, fhMarkovV H P r πStar.toMarkovPolicy h s = fhOptV H P r h s)
    (hUniq : ∀ h : Fin H, ∀ s : S,
      0 < (fhStateVisitationPMF H P πStar.toHistoryPolicy h s).toReal →
      ∀ a ≠ πStar h.val s, fhOptQ H P r h.val s a < fhOptV H P r h.val s)
    (hr : ∀ τ : Fin H → S × A,
      0 ≤ fhAdditiveReward H r τ ∧ fhAdditiveReward H r τ ≤ rMax) :
    fhTrajValue H (fhAdditiveReward H r) P πStar.toHistoryPolicy -
        fhTrajValue H (fhAdditiveReward H r) P πHat.toHistoryPolicy ≤
      rMax * ∑ h : Fin H, ∑ s : S,
        (fhStateVisitationPMF H P πStar.toHistoryPolicy h s).toReal *
          (if fhOptQ H P r h.val s (πHat h.val s) < fhOptQ H P r h.val s (πStar h.val s)
            then 1 else 0) := by
  classical
  have hMax := (fhMarkovV_eq_fhOptV_iff_fhOptQ_eq H P r πStar).mp hOpt
  obtain ⟨τ₀, _⟩ := (fhTrajPMF H P πStar.toHistoryPolicy).support_nonempty
  have hrMax : 0 ≤ rMax := (hr τ₀).1.trans (hr τ₀).2
  let ind : Fin H → S → ℝ := fun h s ↦
    if fhOptQ H P r h.val s (πHat h.val s) < fhOptQ H P r h.val s (πStar h.val s) then 1 else 0
  let Good : Finset (Fin H → S × A) :=
    Finset.univ.filter fun τ ↦ ∀ h : Fin H, πHat h.val (τ h).1 = πStar h.val (τ h).1
  have hgood_le : ∑ τ ∈ Good,
      (fhTrajPMF H P πStar.toHistoryPolicy τ).toReal * fhAdditiveReward H r τ ≤
      fhTrajValue H (fhAdditiveReward H r) P πHat.toHistoryPolicy := by
    calc
      ∑ τ ∈ Good, (fhTrajPMF H P πStar.toHistoryPolicy τ).toReal * fhAdditiveReward H r τ
        = ∑ τ ∈ Good, (fhTrajPMF H P πHat.toHistoryPolicy τ).toReal * fhAdditiveReward H r τ :=
          Finset.sum_congr rfl fun τ hτ ↦ by
            rw [fhTrajPMF_det_congr H P πStar πHat τ fun h ↦ ((Finset.mem_filter.mp hτ).2 h).symm]
      _ ≤ fhTrajValue H (fhAdditiveReward H r) P πHat.toHistoryPolicy :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun τ _ _ ↦
            mul_nonneg ENNReal.toReal_nonneg (hr τ).1
  have hbad_pt : ∀ τ ∉ Good, (fhTrajPMF H P πStar.toHistoryPolicy τ).toReal *
      fhAdditiveReward H r τ ≤ rMax * ((fhTrajPMF H P πStar.toHistoryPolicy τ).toReal *
        ∑ h : Fin H, ind h (τ h).1) := by
    intro τ hτ
    have hnot : ¬ ∀ h : Fin H, πHat h.val (τ h).1 = πStar h.val (τ h).1 :=
      fun hall ↦ hτ (Finset.mem_filter.mpr ⟨Finset.mem_univ τ, hall⟩)
    push Not at hnot; rcases hnot with ⟨h₀, hne⟩
    by_cases hp : (fhTrajPMF H P πStar.toHistoryPolicy τ).toReal = 0
    · simp [hp]
    · have hvis : 0 < (fhStateVisitationPMF H P πStar.toHistoryPolicy h₀ (τ h₀).1).toReal :=
        (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hp)).trans_le
          (fhTrajPMF_toReal_le_stateVisitation H P πStar.toHistoryPolicy τ h₀)
      have hlt : fhOptQ H P r h₀.val (τ h₀).1 (πHat h₀.val (τ h₀).1) <
          fhOptQ H P r h₀.val (τ h₀).1 (πStar h₀.val (τ h₀).1) := by
        rw [hMax h₀.val h₀.isLt (τ h₀).1]
        exact hUniq h₀ (τ h₀).1 hvis (πHat h₀.val (τ h₀).1) hne
      have h1 : ind h₀ (τ h₀).1 = 1 := ite_eq_left_iff.mpr fun h ↦ absurd hlt h
      have hnonneg : ∀ h : Fin H, 0 ≤ ind h (τ h).1 := fun h ↦ by
        dsimp only [ind]
        split_ifs <;> norm_num
      have hone : (1 : ℝ) ≤ ∑ h : Fin H, ind h (τ h).1 :=
        h1.symm.trans_le (Finset.single_le_sum (fun h _ ↦ hnonneg h) (Finset.mem_univ h₀))
      calc
        (fhTrajPMF H P πStar.toHistoryPolicy τ).toReal * fhAdditiveReward H r τ
          ≤ rMax * ((fhTrajPMF H P πStar.toHistoryPolicy τ).toReal * 1) := by
            rw [mul_one, mul_comm rMax]
            exact mul_le_mul_of_nonneg_left (hr τ).2 ENNReal.toReal_nonneg
        _ ≤ rMax * ((fhTrajPMF H P πStar.toHistoryPolicy τ).toReal *
              ∑ h : Fin H, ind h (τ h).1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hone ENNReal.toReal_nonneg) hrMax
  have hbad_sum : ∑ τ ∈ Finset.univ \ Good,
      (fhTrajPMF H P πStar.toHistoryPolicy τ).toReal * fhAdditiveReward H r τ ≤
      rMax * ∑ h : Fin H, ∑ s : S,
        (fhStateVisitationPMF H P πStar.toHistoryPolicy h s).toReal * ind h s := by
    calc
      ∑ τ ∈ Finset.univ \ Good,
          (fhTrajPMF H P πStar.toHistoryPolicy τ).toReal * fhAdditiveReward H r τ
        ≤ ∑ τ : Fin H → S × A, rMax * ((fhTrajPMF H P πStar.toHistoryPolicy τ).toReal *
            ∑ h : Fin H, ind h (τ h).1) :=
          (Finset.sum_le_sum fun τ hτ ↦ hbad_pt τ (Finset.mem_sdiff.mp hτ).2).trans
            (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun τ _ _ ↦
              mul_nonneg hrMax (mul_nonneg ENNReal.toReal_nonneg
                (Finset.sum_nonneg fun h _ ↦ by dsimp only [ind]; split_ifs <;> norm_num)))
      _ = rMax * ∑ h : Fin H, ∑ s : S,
            (fhStateVisitationPMF H P πStar.toHistoryPolicy h s).toReal * ind h s := by
          rw [← Finset.mul_sum]; refine congrArg (rMax * ·) ?_
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun h _ ↦ ?_
          rw [fhStateVisitationPMF_def]
          exact (sum_pmf_map_mul (fhTrajPMF H P πStar.toHistoryPolicy) (fun τ ↦ (τ h).1)
            (ind h)).symm
  have hsub : Good ⊆ Finset.univ := Finset.subset_univ Good
  have hsplit : fhTrajValue H (fhAdditiveReward H r) P πStar.toHistoryPolicy =
      ∑ τ ∈ Good, (fhTrajPMF H P πStar.toHistoryPolicy τ).toReal * fhAdditiveReward H r τ +
      ∑ τ ∈ Finset.univ \ Good,
        (fhTrajPMF H P πStar.toHistoryPolicy τ).toReal * fhAdditiveReward H r τ := by
    rw [fhTrajValue_def, ← Finset.sum_sdiff hsub, add_comm]
  change _ ≤ rMax * ∑ h : Fin H, ∑ s : S,
    (fhStateVisitationPMF H P πStar.toHistoryPolicy h s).toReal * ind h s
  linarith

end OptimalBellmanSection

end MarkovBellmanSection

end AdditiveAndOptimality

/-! ### 5. Non-Vacuity Witness on `Fin 2` -/

section NonVacuityWitness

/-- Concrete `Fin 2` witness showing strict suboptimality gap, unique reachable optimality,
Bellman attainment, and nontrivial simulation discrepancy under transition perturbation. -/
theorem exists_nontrivial_fhMDP_history_witness :
    ∃ (P P' : FhTransition (Fin 2) (Fin 2)) (r : ℕ → Fin 2 → Fin 2 → ℝ)
      (πStar πHat : FhDetMarkovPolicy (Fin 2) (Fin 2)),
      (∀ h s, fhMarkovV 2 P r πStar.toMarkovPolicy h s = fhOptV 2 P r h s) ∧
      (∀ h : Fin 2, ∀ s : Fin 2,
        0 < (fhStateVisitationPMF 2 P πStar.toHistoryPolicy h s).toReal →
        ∀ a ≠ πStar h.val s, fhOptQ 2 P r h.val s a < fhOptV 2 P r h.val s) ∧
      (∀ τ : Fin 2 → Fin 2 × Fin 2,
        0 ≤ fhAdditiveReward 2 r τ ∧ fhAdditiveReward 2 r τ ≤ 3) ∧
      fhTrajValue 2 (fhAdditiveReward 2 r) P πStar.toHistoryPolicy = 3 ∧
      fhTrajValue 2 (fhAdditiveReward 2 r) P πHat.toHistoryPolicy = 1 ∧
      fhTrajValue 2 (fhAdditiveReward 2 r) P' πStar.toHistoryPolicy = 1 ∧
      0 < fhTrajValue 2 (fhAdditiveReward 2 r) P πStar.toHistoryPolicy -
        fhTrajValue 2 (fhAdditiveReward 2 r) P πHat.toHistoryPolicy := by
  classical
  let P : FhTransition (Fin 2) (Fin 2) := { init := PMF.pure 0, step := fun _ _ a ↦ PMF.pure a }
  let P' : FhTransition (Fin 2) (Fin 2) := { init := PMF.pure 0, step := fun _ _ _ ↦ PMF.pure 0 }
  let r : ℕ → Fin 2 → Fin 2 → ℝ := fun t s a ↦
    if t = 0 then (if a = 1 then 1 else 0)
    else if t = 1 then (if s = 1 ∧ a = 1 then 2 else 0) else 0
  let πStar : FhDetMarkovPolicy (Fin 2) (Fin 2) := fun _ _ ↦ 1
  let πHat : FhDetMarkovPolicy (Fin 2) (Fin 2) := fun t _ ↦ if t = 0 then 1 else 0
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> simp
  have hsup2 : ∀ f : Fin 2 → ℝ, Finset.univ.sup' Finset.univ_nonempty f = max (f 0) (f 1) :=
    fun f ↦ le_antisymm (Finset.sup'_le _ _ fun a _ ↦ by
      rcases hfin2 a with rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _)
      (max_le (Finset.le_sup' f (Finset.mem_univ 0)) (Finset.le_sup' f (Finset.mem_univ 1)))
  have hq1_0 : ∀ a : Fin 2, fhOptQ 2 P r 1 0 a = 0 := fun a ↦ by
    rw [fhOptQ_eq]; fin_cases a <;> simp [P, r]
  have hq1_1_0 : fhOptQ 2 P r 1 1 0 = 0 := by rw [fhOptQ_eq]; simp [P, r]
  have hq1_1_1 : fhOptQ 2 P r 1 1 1 = 2 := by rw [fhOptQ_eq]; simp [P, r]
  have hv1_0 : fhOptV 2 P r 1 0 = 0 := by
    rw [fhOptV_step 2 P r (by decide), hsup2, hq1_0 0, hq1_0 1, max_self]
  have hv1_1 : fhOptV 2 P r 1 1 = 2 := by
    rw [fhOptV_step 2 P r (by decide), hsup2, hq1_1_0, hq1_1_1]; norm_num
  have hq0 : ∀ s : Fin 2, fhOptQ 2 P r 0 s 0 = 0 ∧ fhOptQ 2 P r 0 s 1 = 3 := fun s ↦ by
    constructor <;> rw [fhOptQ_eq]
    · simp [P, r, hv1_0]
    · simp [P, r, Fin.sum_univ_two, hv1_1]; norm_num
  have hv0 : ∀ s : Fin 2, fhOptV 2 P r 0 s = 3 := fun s ↦ by
    rw [fhOptV_step 2 P r (by decide), hsup2, (hq0 s).1, (hq0 s).2]; norm_num
  have hOpt : ∀ h s, fhMarkovV 2 P r πStar.toMarkovPolicy h s = fhOptV 2 P r h s :=
    (fhMarkovV_eq_fhOptV_iff_fhOptQ_eq 2 P r πStar).mpr fun h hh s ↦ by
      have hh01 : h = 0 ∨ h = 1 := by omega
      rcases hh01 with rfl | rfl
      · simp [πStar, (hq0 s).2, hv0 s]
      · rcases hfin2 s with rfl | rfl <;> simp [πStar, hq1_0, hv1_0, hq1_1_1, hv1_1]
  have hvis1 : fhStateVisitationPMF 2 P πStar.toHistoryPolicy 1 = PMF.pure 1 := by
    have hv0_vis : fhVisitationPMF 2 P πStar.toHistoryPolicy ⟨0, by decide⟩ =
        PMF.pure (0, 1) := by
      rw [FhDetMarkovPolicy.toHistoryPolicy_def, fhVisitationPMF_markov,
        fhStateVisitationPMF_zero P _ (by decide)]; simp [P, πStar, PMF.pure_map]
    change fhStateVisitationPMF 2 P πStar.toHistoryPolicy ⟨1, by decide⟩ = PMF.pure 1
    rw [fhStateVisitationPMF_succ P πStar.toHistoryPolicy (by decide), hv0_vis, PMF.pure_bind]
  have hUniq : ∀ h : Fin 2, ∀ s : Fin 2,
      0 < (fhStateVisitationPMF 2 P πStar.toHistoryPolicy h s).toReal →
      ∀ a ≠ πStar h.val s, fhOptQ 2 P r h.val s a < fhOptV 2 P r h.val s := by
    intro h s hpos a ha; rcases hfin2 h with rfl | rfl
    · rcases hfin2 a with rfl | rfl
      · simp [(hq0 s).1, hv0 s]
      · exact absurd rfl ha
    · rcases hfin2 s with rfl | rfl
      · simp [hvis1] at hpos
      · rcases hfin2 a with rfl | rfl
        · simp [hq1_1_0, hv1_1]
        · exact absurd rfl ha
  have hr_bnd : ∀ τ : Fin 2 → Fin 2 × Fin 2,
      0 ≤ fhAdditiveReward 2 r τ ∧ fhAdditiveReward 2 r τ ≤ 3 := fun τ ↦ by
    simp only [fhAdditiveReward_apply, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, r]
    split_ifs <;> norm_num
  have hval_star : fhTrajValue 2 (fhAdditiveReward 2 r) P πStar.toHistoryPolicy = 3 := by
    rw [FhDetMarkovPolicy.toHistoryPolicy_def, fhTrajValue_additive_eq]; simp [P, hOpt 0, hv0 0]
  have hval_hat : fhTrajValue 2 (fhAdditiveReward 2 r) P πHat.toHistoryPolicy = 1 := by
    rw [FhDetMarkovPolicy.toHistoryPolicy_def, fhTrajValue_additive_eq]
    have hm1 : fhMarkovV 2 P r πHat.toMarkovPolicy 1 1 = 0 := by
      rw [fhMarkovV_eq_sum_fhMarkovQ 2 P r _ (by decide)]; simp [πHat, fhMarkovQ_eq, r]
    have hm0 : fhMarkovV 2 P r πHat.toMarkovPolicy 0 0 = 1 := by
      rw [fhMarkovV_eq_sum_fhMarkovQ 2 P r _ (by decide)]; simp [πHat, fhMarkovQ_eq, P, r, hm1]
    simp [P, hm0]
  have hval_p' : fhTrajValue 2 (fhAdditiveReward 2 r) P' πStar.toHistoryPolicy = 1 := by
    rw [FhDetMarkovPolicy.toHistoryPolicy_def, fhTrajValue_additive_eq]
    have hm1 : fhMarkovV 2 P' r πStar.toMarkovPolicy 1 0 = 0 := by
      rw [fhMarkovV_eq_sum_fhMarkovQ 2 P' r _ (by decide)]; simp [πStar, fhMarkovQ_eq, r]
    have hm0 : fhMarkovV 2 P' r πStar.toMarkovPolicy 0 0 = 1 := by
      rw [fhMarkovV_eq_sum_fhMarkovQ 2 P' r _ (by decide)]; simp [πStar, fhMarkovQ_eq, P', r, hm1]
    simp [P', hm0]
  exact ⟨P, P', r, πStar, πHat, hOpt, hUniq, hr_bnd, hval_star, hval_hat, hval_p', by linarith⟩

end NonVacuityWitness

end ProbabilityTheory

end
end
