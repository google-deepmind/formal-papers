module

public import PaperLib.Probability.Decision.RobustMDP.Bellman

/-!
# Finite-State Robust MDPs: History-Dependent Policies and Transition Adversaries

History-dependent policies (`IsHistPolicy`, `histPolicySet`, `stationaryHistPolicy`),
history-dependent transition adversaries (`IsHistAdversary`, `histAdversarySet`,
`stationaryHistAdversary`), finite-horizon trajectory laws (`rmdpTrajLaw`, `rmdpTrajStepLaw`),
stage expectations (`rmdpStageExp`), guarded discounted history-dependent values
(`rmdpHistValue`), finite-horizon telescoping (`sum_range_rmdpStageExp_bellman`), stationary MDP
optimality (`rmdpHistValue_stationary`, `rmdpHistValue_stationary_le_rmdpNominalOptValue`,
`sSup_histPolicySet_stationary_eq_sum_mul_rmdpNominalOptValue`), and equivalence between stationary
and history-dependent adversaries (`rmdpSValue_le_rmdpHistValue`,
`sInf_histAdversarySet_sRectExt_eq`, `sInf_histAdversarySet_eq_sInf_stationary`,
`sSup_hist_collapse_of_le_sOptValue`).

## Main declarations

* `ProbabilityTheory.IsHistPolicy`, `ProbabilityTheory.histPolicySet`,
  `ProbabilityTheory.stationaryHistPolicy`, `ProbabilityTheory.IsHistAdversary`,
  `ProbabilityTheory.histAdversarySet`, `ProbabilityTheory.stationaryHistAdversary`.
* `ProbabilityTheory.rmdpTrajLaw`, `ProbabilityTheory.rmdpTrajStepLaw`,
  `ProbabilityTheory.rmdpStageExp`, `ProbabilityTheory.rmdpHistValue`.
* `ProbabilityTheory.sum_range_rmdpStageExp_bellman`, `ProbabilityTheory.rmdpHistValue_stationary`,
  `ProbabilityTheory.rmdpHistValue_stationary_le_rmdpNominalOptValue`,
  `ProbabilityTheory.sSup_histPolicySet_stationary_eq_sum_mul_rmdpNominalOptValue`.
* `ProbabilityTheory.rmdpSValue_le_rmdpHistValue`,
  `ProbabilityTheory.sInf_histAdversarySet_sRectExt_eq`,
  `ProbabilityTheory.sInf_histAdversarySet_eq_sInf_stationary`,
  `ProbabilityTheory.sSup_hist_collapse_of_le_sOptValue`.

## References

* Julien Grand-Clément, Nian Si, Shengbo Wang, *Dynamic Programming-Compatible Uncertainty Sets
  in Robust Markov Decision Processes*, arXiv:2411.08435 (2024) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open scoped BigOperators Topology
open Finset

namespace ProbabilityTheory

/-! ### 1. History-Dependent Policies and Adversaries -/

section HistPoliciesAndAdversaries
variable {S A : Type*}

/-- A history-dependent policy `π` assigns a probability distribution on finite `A` to every
finite state-action history `(Fin t → S × A) × S` at each stage `t : ℕ`. -/
def IsHistPolicy [Fintype A] (π : ∀ t : ℕ, (Fin t → S × A) × S → A → ℝ) : Prop :=
  ∀ t h, IsProbDist (π t h)

@[simp, grind =] lemma isHistPolicy_iff [Fintype A]
    {π : ∀ t : ℕ, (Fin t → S × A) × S → A → ℝ} :
    IsHistPolicy π ↔ ∀ t h, IsProbDist (π t h) := Iff.rfl

/-- The set `Π_H` of all history-dependent randomized policies on `S` and finite `A`. -/
def histPolicySet (S A : Type*) [Fintype A] :
    Set (∀ t : ℕ, (Fin t → S × A) × S → A → ℝ) := {π | IsHistPolicy π}

lemma histPolicySet_def (S A : Type*) [Fintype A] :
    histPolicySet S A = {π | IsHistPolicy π} := rfl

@[simp, grind =] lemma mem_histPolicySet_iff [Fintype A]
    {π : ∀ t : ℕ, (Fin t → S × A) × S → A → ℝ} :
    π ∈ histPolicySet S A ↔ IsHistPolicy π := Iff.rfl

lemma IsHistPolicy.nonneg [Fintype A] {π : ∀ t : ℕ, (Fin t → S × A) × S → A → ℝ}
    (hπ : IsHistPolicy π) (t : ℕ) (h : (Fin t → S × A) × S) (a : A) : 0 ≤ π t h a :=
  (hπ t h).nonneg a

lemma IsHistPolicy.sum_eq_one [Fintype A] {π : ∀ t : ℕ, (Fin t → S × A) × S → A → ℝ}
    (hπ : IsHistPolicy π) (t : ℕ) (h : (Fin t → S × A) × S) : ∑ a, π t h a = 1 :=
  (hπ t h).sum_eq_one

lemma IsHistPolicy.le_one [Fintype A] {π : ∀ t : ℕ, (Fin t → S × A) × S → A → ℝ}
    (hπ : IsHistPolicy π) (t : ℕ) (h : (Fin t → S × A) × S) (a : A) : π t h a ≤ 1 :=
  (hπ t h).le_one a

lemma IsHistPolicy.mem_Icc [Fintype A] {π : ∀ t : ℕ, (Fin t → S × A) × S → A → ℝ}
    (hπ : IsHistPolicy π) (t : ℕ) (h : (Fin t → S × A) × S) (a : A) :
    π t h a ∈ Set.Icc 0 1 := (hπ t h).mem_Icc a

lemma IsHistPolicy.nonempty_action [Fintype A] {π : ∀ t : ℕ, (Fin t → S × A) × S → A → ℝ}
    (hπ : IsHistPolicy π) [Nonempty S] : Nonempty A :=
  let ⟨s⟩ := ‹Nonempty S›; (hπ 0 (Fin.elim0, s)).nonempty

/-- Canonical embedding of a stationary policy `π : S → A → ℝ` into history-dependent
policies depending only on the current state `h.2`. -/
def stationaryHistPolicy (π : S → A → ℝ) :
    ∀ t : ℕ, (Fin t → S × A) × S → A → ℝ := fun _ h ↦ π h.2

lemma stationaryHistPolicy_def (π : S → A → ℝ) :
    stationaryHistPolicy π = fun _ h ↦ π h.2 := rfl

@[simp, grind =] lemma stationaryHistPolicy_apply (π : S → A → ℝ) (t : ℕ)
    (h : (Fin t → S × A) × S) (a : A) : stationaryHistPolicy π t h a = π h.2 a := rfl

/-- Every stationary policy embeds into a valid history-dependent policy. -/
theorem isHistPolicy_stationaryHistPolicy [Fintype A] {π : S → A → ℝ}
    (hπ : IsStationaryPolicy π) : IsHistPolicy (stationaryHistPolicy π) := fun _ h ↦ hπ h.2

lemma isHistPolicy_stationaryHistPolicy_iff [Fintype A] {π : S → A → ℝ} :
    IsHistPolicy (stationaryHistPolicy π) ↔ IsStationaryPolicy π :=
  ⟨fun h s ↦ h 0 (Fin.elim0, s), isHistPolicy_stationaryHistPolicy⟩

/-- The canonical embedding `stationaryHistPolicy` is injective. -/
theorem stationaryHistPolicy_injective :
    Function.Injective (stationaryHistPolicy : (S → A → ℝ) → _) := by
  intro π₁ π₂ h; ext s a
  exact congr_fun (congr_fun (congr_fun h 0) (Fin.elim0, s)) a

/-- On nonempty finite `A`, `histPolicySet S A` is nonempty. -/
theorem nonempty_histPolicySet (S A : Type*) [Fintype A] [Nonempty A] :
    (histPolicySet S A).Nonempty :=
  ⟨stationaryHistPolicy uniformStationaryPolicy,
    isHistPolicy_stationaryHistPolicy (isStationaryPolicy_uniformStationaryPolicy S A)⟩

/-- Positive witness on `Fin 2`: there exists a history-dependent policy on `Fin 2`. -/
theorem exists_isHistPolicy_fin_two :
    ∃ π : ∀ t : ℕ, (Fin t → Fin 2 × Fin 2) × Fin 2 → Fin 2 → ℝ, IsHistPolicy π :=
  ⟨stationaryHistPolicy uniformStationaryPolicy,
    isHistPolicy_stationaryHistPolicy (isStationaryPolicy_uniformStationaryPolicy (Fin 2) (Fin 2))⟩

/-- Negative witness on `Fin 2`: the zero map is not a history-dependent policy. -/
theorem exists_not_isHistPolicy_fin_two :
    ∃ π : ∀ t : ℕ, (Fin t → Fin 2 × Fin 2) × Fin 2 → Fin 2 → ℝ, ¬ IsHistPolicy π :=
  ⟨0, fun h ↦ not_isProbDist_zero (h 0 (Fin.elim0, 0))⟩

/-- A `Ps`-constrained history-dependent transition adversary selects a kernel `P t hbar ∈ Ps`
at every stage `t : ℕ` and past state-action prefix `hbar : Fin t → S × A`. -/
def IsHistAdversary (Ps : Set (S → A → S → ℝ))
    (P : ∀ t : ℕ, (Fin t → S × A) → S → A → S → ℝ) : Prop := ∀ t hbar, P t hbar ∈ Ps

@[simp, grind =] lemma isHistAdversary_iff {Ps : Set (S → A → S → ℝ)}
    {P : ∀ t : ℕ, (Fin t → S × A) → S → A → S → ℝ} :
    IsHistAdversary Ps P ↔ ∀ t hbar, P t hbar ∈ Ps := Iff.rfl

lemma IsHistAdversary.subset {Ps Qs : Set (S → A → S → ℝ)}
    {P : ∀ t : ℕ, (Fin t → S × A) → S → A → S → ℝ}
    (hP : IsHistAdversary Ps P) (hsub : Ps ⊆ Qs) : IsHistAdversary Qs P :=
  fun t hbar ↦ hsub (hP t hbar)

/-- The set `P_H` of all `Ps`-constrained history-dependent transition adversaries. -/
def histAdversarySet (Ps : Set (S → A → S → ℝ)) :
    Set (∀ t : ℕ, (Fin t → S × A) → S → A → S → ℝ) := {P | IsHistAdversary Ps P}

lemma histAdversarySet_def (Ps : Set (S → A → S → ℝ)) :
    histAdversarySet Ps = {P | IsHistAdversary Ps P} := rfl

@[simp, grind =] lemma mem_histAdversarySet_iff {Ps : Set (S → A → S → ℝ)}
    {P : ∀ t : ℕ, (Fin t → S × A) → S → A → S → ℝ} :
    P ∈ histAdversarySet Ps ↔ IsHistAdversary Ps P := Iff.rfl

lemma histAdversarySet_mono {Ps Qs : Set (S → A → S → ℝ)} (hsub : Ps ⊆ Qs) :
    histAdversarySet Ps ⊆ histAdversarySet Qs := fun _ hP ↦ hP.subset hsub

/-- Canonical embedding of a stationary transition kernel `P` as a constant adversary. -/
def stationaryHistAdversary (P : S → A → S → ℝ) :
    ∀ t : ℕ, (Fin t → S × A) → S → A → S → ℝ := fun _ _ ↦ P

lemma stationaryHistAdversary_def (P : S → A → S → ℝ) :
    stationaryHistAdversary P = fun _ _ ↦ P := rfl

@[simp, grind =] lemma stationaryHistAdversary_apply (P : S → A → S → ℝ) (t : ℕ)
    (hbar : Fin t → S × A) (s : S) (a : A) (s' : S) :
    stationaryHistAdversary P t hbar s a s' = P s a s' := rfl

/-- Every stationary kernel in `Ps` embeds into a `Ps`-constrained history adversary. -/
theorem isHistAdversary_stationaryHistAdversary {Ps : Set (S → A → S → ℝ)} {P : S → A → S → ℝ}
    (hP : P ∈ Ps) : IsHistAdversary Ps (stationaryHistAdversary P) := fun _ _ ↦ hP

lemma isHistAdversary_stationaryHistAdversary_iff {Ps : Set (S → A → S → ℝ)}
    {P : S → A → S → ℝ} : IsHistAdversary Ps (stationaryHistAdversary P) ↔ P ∈ Ps :=
  ⟨fun h ↦ h 0 Fin.elim0, isHistAdversary_stationaryHistAdversary⟩

/-- The canonical embedding `stationaryHistAdversary` is injective. -/
theorem stationaryHistAdversary_injective :
    Function.Injective (stationaryHistAdversary : (S → A → S → ℝ) → _) := by
  intro P₁ P₂ h; exact congr_fun (congr_fun h 0) Fin.elim0

/-- Whenever `Ps` is nonempty, `histAdversarySet Ps` is nonempty. -/
theorem nonempty_histAdversarySet {Ps : Set (S → A → S → ℝ)} (hPs : Ps.Nonempty) :
    (histAdversarySet Ps).Nonempty :=
  let ⟨P, hP⟩ := hPs; ⟨stationaryHistAdversary P, isHistAdversary_stationaryHistAdversary hP⟩

/-- Positive witness on `Fin 2`: `mdpKernelSet (Fin 2) (Fin 2)` admits a history adversary. -/
theorem exists_isHistAdversary_fin_two :
    ∃ P : ∀ t : ℕ, (Fin t → Fin 2 × Fin 2) → Fin 2 → Fin 2 → Fin 2 → ℝ,
      IsHistAdversary (mdpKernelSet (Fin 2) (Fin 2)) P :=
  let ⟨P, hP⟩ := nonempty_mdpKernelSet (Fin 2) (Fin 2)
  ⟨stationaryHistAdversary P, isHistAdversary_stationaryHistAdversary hP⟩

/-- Negative witness on `Fin 2`: the zero map is not an MDP-constrained history adversary. -/
theorem exists_not_isHistAdversary_fin_two :
    ∃ P : ∀ t : ℕ, (Fin t → Fin 2 × Fin 2) → Fin 2 → Fin 2 → Fin 2 → ℝ,
      ¬ IsHistAdversary (mdpKernelSet (Fin 2) (Fin 2)) P :=
  ⟨0, fun h ↦ by
    have hsum := (mem_mdpKernelSet_iff.mp (h 0 Fin.elim0)).sum_eq_one 0 0; simp at hsum⟩
end HistPoliciesAndAdversaries

/-! ### 2. Trajectory Laws, Stage Expectations, and Guarded History-Dependent Value -/

section TrajectoryLaws
variable {S A : Type*}

/-- Finite-horizon trajectory probability law `ν_t^{π, P}(h_t ∣ s)` on `(Fin t → S × A) × S`,
defined recursively from initial state `s`. -/
noncomputable def rmdpTrajLaw (π : ∀ t : ℕ, (Fin t → S × A) × S → A → ℝ)
    (P : ∀ t : ℕ, (Fin t → S × A) → S → A → S → ℝ) (s : S) :
    ∀ t : ℕ, (Fin t → S × A) × S → ℝ
  | 0 => fun h ↦ by classical exact if h.2 = s then 1 else 0
  | t + 1 => fun h ↦
      rmdpTrajLaw π P s t (Fin.init h.1, (h.1 (Fin.last t)).1) *
        π t (Fin.init h.1, (h.1 (Fin.last t)).1) (h.1 (Fin.last t)).2 *
        P t (Fin.init h.1) (h.1 (Fin.last t)).1 (h.1 (Fin.last t)).2 h.2

lemma rmdpTrajLaw_zero_def (π : ∀ t : ℕ, (Fin t → S × A) × S → A → ℝ)
    (P : ∀ t : ℕ, (Fin t → S × A) → S → A → S → ℝ) (s : S) (h : (Fin 0 → S × A) × S) :
    rmdpTrajLaw π P s 0 h = by classical exact if h.2 = s then 1 else 0 := rfl

@[simp, grind =] lemma rmdpTrajLaw_zero [DecidableEq S]
    (π : ∀ t : ℕ, (Fin t → S × A) × S → A → ℝ)
    (P : ∀ t : ℕ, (Fin t → S × A) → S → A → S → ℝ) (s : S) (h : (Fin 0 → S × A) × S) :
    rmdpTrajLaw π P s 0 h = if h.2 = s then 1 else 0 := by
  by_cases heq : h.2 = s <;> simp [rmdpTrajLaw_zero_def, heq]

lemma rmdpTrajLaw_zero_self (π : ∀ t : ℕ, (Fin t → S × A) × S → A → ℝ)
    (P : ∀ t : ℕ, (Fin t → S × A) → S → A → S → ℝ) (s : S) (hbar : Fin 0 → S × A) :
    rmdpTrajLaw π P s 0 (hbar, s) = 1 := by rw [rmdpTrajLaw_zero_def]; classical simp

lemma rmdpTrajLaw_zero_of_ne (π : ∀ t : ℕ, (Fin t → S × A) × S → A → ℝ)
    (P : ∀ t : ℕ, (Fin t → S × A) → S → A → S → ℝ) {s s' : S} (hne : s' ≠ s)
    (hbar : Fin 0 → S × A) : rmdpTrajLaw π P s 0 (hbar, s') = 0 := by
  rw [rmdpTrajLaw_zero_def]; classical simp [hne]

@[simp, grind =] lemma rmdpTrajLaw_succ (π : ∀ t : ℕ, (Fin t → S × A) × S → A → ℝ)
    (P : ∀ t : ℕ, (Fin t → S × A) → S → A → S → ℝ) (s : S) (t : ℕ)
    (h : (Fin (t + 1) → S × A) × S) :
    rmdpTrajLaw π P s (t + 1) h =
      rmdpTrajLaw π P s t (Fin.init h.1, (h.1 (Fin.last t)).1) *
        π t (Fin.init h.1, (h.1 (Fin.last t)).1) (h.1 (Fin.last t)).2 *
        P t (Fin.init h.1) (h.1 (Fin.last t)).1 (h.1 (Fin.last t)).2 h.2 := rfl

/-- One-step augmented trajectory law `ν̄_t^{π, P}(h_t, a_t, s_{t+1} ∣ s)` on
`((Fin t → S × A) × S) × A × S`. -/
noncomputable def rmdpTrajStepLaw (π : ∀ t : ℕ, (Fin t → S × A) × S → A → ℝ)
    (P : ∀ t : ℕ, (Fin t → S × A) → S → A → S → ℝ) (s : S) (t : ℕ)
    (h : (Fin t → S × A) × S) (a : A) (s' : S) : ℝ :=
  rmdpTrajLaw π P s t h * π t h a * P t h.1 h.2 a s'

lemma rmdpTrajStepLaw_def (π : ∀ t : ℕ, (Fin t → S × A) × S → A → ℝ)
    (P : ∀ t : ℕ, (Fin t → S × A) → S → A → S → ℝ) (s : S) (t : ℕ)
    (h : (Fin t → S × A) × S) (a : A) (s' : S) :
    rmdpTrajStepLaw π P s t h a s' = rmdpTrajLaw π P s t h * π t h a * P t h.1 h.2 a s' := rfl

@[simp, grind =] lemma rmdpTrajStepLaw_apply (π : ∀ t : ℕ, (Fin t → S × A) × S → A → ℝ)
    (P : ∀ t : ℕ, (Fin t → S × A) → S → A → S → ℝ) (s : S) (t : ℕ)
    (h : (Fin t → S × A) × S) (a : A) (s' : S) :
    rmdpTrajStepLaw π P s t h a s' = rmdpTrajLaw π P s t h * π t h a * P t h.1 h.2 a s' := rfl

lemma rmdpTrajLaw_snoc (π : ∀ t : ℕ, (Fin t → S × A) × S → A → ℝ)
    (P : ∀ t : ℕ, (Fin t → S × A) → S → A → S → ℝ) (s : S) (t : ℕ)
    (h : (Fin t → S × A) × S) (a : A) (s' : S) :
    rmdpTrajLaw π P s (t + 1) (Fin.snoc h.1 (h.2, a), s') =
      rmdpTrajStepLaw π P s t h a s' := by
  rw [rmdpTrajLaw_succ, rmdpTrajStepLaw_apply]; dsimp only; rw [Fin.init_snoc, Fin.snoc_last]

private def histSuccEquiv (S A : Type*) (t : ℕ) :
    ((Fin (t + 1) → S × A) × S) ≃ ((Fin t → S × A) × S) × A × S where
  toFun h := ((Fin.init h.1, (h.1 (Fin.last t)).1), (h.1 (Fin.last t)).2, h.2)
  invFun x := (Fin.snoc x.1.1 (x.1.2, x.2.1), x.2.2)
  left_inv h := Prod.ext (Fin.snoc_init_self h.1) rfl
  right_inv x := by rcases x with ⟨⟨hbar, s⟩, a, s'⟩; simp [Fin.init_snoc, Fin.snoc_last]

private lemma sum_histSucc [Fintype S] [Fintype A] (t : ℕ) (F : (Fin (t + 1) → S × A) × S → ℝ) :
    ∑ h : (Fin (t + 1) → S × A) × S, F h =
      ∑ h : (Fin t → S × A) × S, ∑ a : A, ∑ s' : S, F (Fin.snoc h.1 (h.2, a), s') := by
  rw [← Equiv.sum_comp (histSuccEquiv S A t).symm, Fintype.sum_prod_type]
  exact sum_congr rfl fun h _ ↦ by rw [Fintype.sum_prod_type]; rfl

private lemma abs_sum_probDist_mul_le {X : Type*} [Fintype X] {p f : X → ℝ}
    (hp : IsProbDist p) {C : ℝ} (hf : ∀ x, |f x| ≤ C) : |∑ x, p x * f x| ≤ C := by
  calc |∑ x, p x * f x| ≤ ∑ x, |p x * f x| := abs_sum_le_sum_abs _ _
    _ = ∑ x, p x * |f x| := sum_congr rfl fun x _ ↦ by rw [abs_mul, abs_of_nonneg (hp.nonneg x)]
    _ ≤ ∑ x, p x * C := sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hf x) (hp.nonneg x)
    _ = C := by rw [← sum_mul, hp.sum_eq_one, one_mul]

lemma rmdpTrajLaw_nonneg [Fintype S] [Fintype A]
    {π : ∀ t : ℕ, (Fin t → S × A) × S → A → ℝ} (hπ : IsHistPolicy π)
    {P : ∀ t : ℕ, (Fin t → S × A) → S → A → S → ℝ}
    (hP : ∀ t hbar, IsMDPTransitionKernel (P t hbar)) (s : S) (t : ℕ)
    (h : (Fin t → S × A) × S) : 0 ≤ rmdpTrajLaw π P s t h := by
  induction t with
  | zero => rw [rmdpTrajLaw_zero_def]; split_ifs <;> norm_num
  | succ t ih =>
    rw [rmdpTrajLaw_succ]
    exact mul_nonneg (mul_nonneg (ih _) (hπ.nonneg t _ _)) ((hP t _).nonneg _ _ _)

lemma rmdpTrajStepLaw_nonneg [Fintype S] [Fintype A]
    {π : ∀ t : ℕ, (Fin t → S × A) × S → A → ℝ} (hπ : IsHistPolicy π)
    {P : ∀ t : ℕ, (Fin t → S × A) → S → A → S → ℝ}
    (hP : ∀ t hbar, IsMDPTransitionKernel (P t hbar)) (s : S) (t : ℕ)
    (h : (Fin t → S × A) × S) (a : A) (s' : S) : 0 ≤ rmdpTrajStepLaw π P s t h a s' := by
  rw [rmdpTrajStepLaw_apply]
  exact mul_nonneg (mul_nonneg (rmdpTrajLaw_nonneg hπ hP s t h) (hπ.nonneg t h a))
    ((hP t h.1).nonneg h.2 a s')

lemma sum_rmdpTrajStepLaw_eq [Fintype S] [Fintype A]
    {π : ∀ t : ℕ, (Fin t → S × A) × S → A → ℝ} (hπ : IsHistPolicy π)
    {P : ∀ t : ℕ, (Fin t → S × A) → S → A → S → ℝ}
    (hP : ∀ t hbar, IsMDPTransitionKernel (P t hbar)) (s : S) (t : ℕ)
    (h : (Fin t → S × A) × S) :
    ∑ a, ∑ s', rmdpTrajStepLaw π P s t h a s' = rmdpTrajLaw π P s t h := by
  simp_rw [rmdpTrajStepLaw_apply, ← Finset.mul_sum, (hP t h.1).sum_eq_one h.2, mul_one,
    ← Finset.mul_sum, hπ.sum_eq_one t h, mul_one]

/-- At every stage `t`, `rmdpTrajLaw π P s t` is a probability distribution on histories. -/
theorem isProbDist_rmdpTrajLaw [Fintype S] [Fintype A]
    {π : ∀ t : ℕ, (Fin t → S × A) × S → A → ℝ} (hπ : IsHistPolicy π)
    {P : ∀ t : ℕ, (Fin t → S × A) → S → A → S → ℝ}
    (hP : ∀ t hbar, IsMDPTransitionKernel (P t hbar)) (s : S) (t : ℕ) :
    IsProbDist (rmdpTrajLaw π P s t) := by
  classical
  rw [isProbDist_iff]; refine ⟨rmdpTrajLaw_nonneg hπ hP s t, ?_⟩
  induction t with
  | zero => rw [Fintype.sum_prod_type]; simp [rmdpTrajLaw_zero]
  | succ t ih => rw [sum_histSucc]; simp_rw [rmdpTrajLaw_snoc, sum_rmdpTrajStepLaw_eq hπ hP s t, ih]

/-- At every stage `t`, `rmdpTrajStepLaw π P s t` is a probability distribution on
`((Fin t → S × A) × S) × A × S`. -/
theorem isProbDist_rmdpTrajStepLaw [Fintype S] [Fintype A]
    {π : ∀ t : ℕ, (Fin t → S × A) × S → A → ℝ} (hπ : IsHistPolicy π)
    {P : ∀ t : ℕ, (Fin t → S × A) → S → A → S → ℝ}
    (hP : ∀ t hbar, IsMDPTransitionKernel (P t hbar)) (s : S) (t : ℕ) :
    IsProbDist (fun x : ((Fin t → S × A) × S) × A × S ↦
      rmdpTrajStepLaw π P s t x.1 x.2.1 x.2.2) := by
  rw [isProbDist_iff]; refine ⟨fun x ↦ rmdpTrajStepLaw_nonneg hπ hP s t x.1 x.2.1 x.2.2, ?_⟩
  rw [Fintype.sum_prod_type]
  have hrow : ∀ h : (Fin t → S × A) × S,
      ∑ x : A × S, rmdpTrajStepLaw π P s t h x.1 x.2 = rmdpTrajLaw π P s t h := fun h ↦ by
    rw [Fintype.sum_prod_type]; exact sum_rmdpTrajStepLaw_eq hπ hP s t h
  simp_rw [hrow]; exact (isProbDist_rmdpTrajLaw hπ hP s t).sum_eq_one

/-- Current-history marginal identity for expectations against `rmdpTrajStepLaw`. -/
theorem sum_rmdpTrajStepLaw_mul_cur [Fintype S] [Fintype A]
    {π : ∀ t : ℕ, (Fin t → S × A) × S → A → ℝ} (hπ : IsHistPolicy π)
    {P : ∀ t : ℕ, (Fin t → S × A) → S → A → S → ℝ}
    (hP : ∀ t hbar, IsMDPTransitionKernel (P t hbar)) (s : S) (t : ℕ)
    (f : (Fin t → S × A) × S → ℝ) :
    ∑ h, ∑ a, ∑ s', rmdpTrajStepLaw π P s t h a s' * f h =
      ∑ h, rmdpTrajLaw π P s t h * f h := by
  refine sum_congr rfl fun h _ ↦ ?_; simp_rw [← sum_mul, sum_rmdpTrajStepLaw_eq hπ hP s t]

/-- Next-history marginal identity relating `rmdpTrajLaw` at stage `t + 1` and
`rmdpTrajStepLaw` at stage `t`. -/
theorem sum_rmdpTrajStepLaw_mul_next [Fintype S] [Fintype A]
    (π : ∀ t : ℕ, (Fin t → S × A) × S → A → ℝ)
    (P : ∀ t : ℕ, (Fin t → S × A) → S → A → S → ℝ) (s : S) (t : ℕ)
    (f : (Fin (t + 1) → S × A) × S → ℝ) :
    ∑ h : (Fin (t + 1) → S × A) × S, rmdpTrajLaw π P s (t + 1) h * f h =
      ∑ h, ∑ a, ∑ s', rmdpTrajStepLaw π P s t h a s' * f (Fin.snoc h.1 (h.2, a), s') := by
  rw [sum_histSucc]; simp_rw [rmdpTrajLaw_snoc]

/-- State-only next-state marginal identity for `rmdpTrajLaw` at stage `t + 1`. -/
theorem sum_rmdpTrajLaw_succ_mul_state [Fintype S] [Fintype A]
    (π : ∀ t : ℕ, (Fin t → S × A) × S → A → ℝ)
    (P : ∀ t : ℕ, (Fin t → S × A) → S → A → S → ℝ) (s : S) (t : ℕ) (w : S → ℝ) :
    ∑ h : (Fin (t + 1) → S × A) × S, rmdpTrajLaw π P s (t + 1) h * w h.2 =
      ∑ h, ∑ a, ∑ s', rmdpTrajStepLaw π P s t h a s' * w s' :=
  sum_rmdpTrajStepLaw_mul_next π P s t (fun h ↦ w h.2)

/-- Stage expectation `E^{π, P}[g(h_t, a_t, s_{t+1}) ∣ s_0 = s]`. -/
noncomputable def rmdpStageExp [Fintype S] [Fintype A]
    (g : ∀ {t : ℕ}, (Fin t → S × A) × S → A → S → ℝ)
    (π : ∀ t : ℕ, (Fin t → S × A) × S → A → ℝ)
    (P : ∀ t : ℕ, (Fin t → S × A) → S → A → S → ℝ) (s : S) (t : ℕ) : ℝ :=
  ∑ h, ∑ a, ∑ s', rmdpTrajStepLaw π P s t h a s' * g h a s'

lemma rmdpStageExp_def [Fintype S] [Fintype A]
    (g : ∀ {t : ℕ}, (Fin t → S × A) × S → A → S → ℝ)
    (π : ∀ t : ℕ, (Fin t → S × A) × S → A → ℝ)
    (P : ∀ t : ℕ, (Fin t → S × A) → S → A → S → ℝ) (s : S) (t : ℕ) :
    rmdpStageExp g π P s t =
      ∑ h, ∑ a, ∑ s', rmdpTrajStepLaw π P s t h a s' * g h a s' := rfl

@[simp, grind =] lemma rmdpStageExp_apply [Fintype S] [Fintype A]
    (g : ∀ {t : ℕ}, (Fin t → S × A) × S → A → S → ℝ)
    (π : ∀ t : ℕ, (Fin t → S × A) × S → A → ℝ)
    (P : ∀ t : ℕ, (Fin t → S × A) → S → A → S → ℝ) (s : S) (t : ℕ) :
    rmdpStageExp g π P s t =
      ∑ h, ∑ a, ∑ s', rmdpTrajStepLaw π P s t h a s' * g h a s' := rfl

/-- Uniform magnitude bound on `rmdpStageExp` when `|g|` is bounded by `C` at stage `t`. -/
theorem abs_rmdpStageExp_le [Fintype S] [Fintype A]
    {g : ∀ {t : ℕ}, (Fin t → S × A) × S → A → S → ℝ}
    {π : ∀ t : ℕ, (Fin t → S × A) × S → A → ℝ} (hπ : IsHistPolicy π)
    {P : ∀ t : ℕ, (Fin t → S × A) → S → A → S → ℝ}
    (hP : ∀ t hbar, IsMDPTransitionKernel (P t hbar)) (s : S) (t : ℕ)
    {C : ℝ} (hg : ∀ h a s', |g (t := t) h a s'| ≤ C) : |rmdpStageExp g π P s t| ≤ C := by
  rw [rmdpStageExp_apply]
  have hsum : ∑ h, ∑ a, ∑ s', rmdpTrajStepLaw π P s t h a s' * g (t := t) h a s' =
      ∑ x : ((Fin t → S × A) × S) × A × S,
        rmdpTrajStepLaw π P s t x.1 x.2.1 x.2.2 * g (t := t) x.1 x.2.1 x.2.2 := by
    symm
    rw [Fintype.sum_prod_type (f := fun x : ((Fin t → S × A) × S) × A × S ↦
      rmdpTrajStepLaw π P s t x.1 x.2.1 x.2.2 * g (t := t) x.1 x.2.1 x.2.2)]
    exact sum_congr rfl fun h _ ↦ Fintype.sum_prod_type fun y : A × S ↦
      rmdpTrajStepLaw π P s t h y.1 y.2 * g (t := t) h y.1 y.2
  rw [hsum]
  exact abs_sum_probDist_mul_le (isProbDist_rmdpTrajStepLaw hπ hP s t) fun x ↦ hg x.1 x.2.1 x.2.2

/-- Absolute summability of the discounted reward series defining `rmdpHistValue`. -/
theorem summable_rmdpHistSeries [Fintype S] [Fintype A] (r : S → A → S → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π : ∀ t : ℕ, (Fin t → S × A) × S → A → ℝ}
    (hπ : IsHistPolicy π) {P : ∀ t : ℕ, (Fin t → S × A) → S → A → S → ℝ}
    (hP : ∀ t hbar, IsMDPTransitionKernel (P t hbar)) (s : S) :
    Summable (fun t : ℕ ↦ γ ^ t * rmdpStageExp (fun h a s' ↦ r h.2 a s') π P s t) := by
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hγ₀ hγ₁).mul_right ‖r‖)
    fun t ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ t)]
  refine mul_le_mul_of_nonneg_left (abs_rmdpStageExp_le hπ hP s t fun h a s' ↦ ?_)
    (pow_nonneg hγ₀ t)
  exact Real.norm_eq_abs (r h.2 a s') ▸
    (norm_le_pi_norm (r h.2 a) s').trans ((norm_le_pi_norm (r h.2) a).trans (norm_le_pi_norm r h.2))

/-- Guarded infinite-horizon discounted value function `v^{π, P}` for history-dependent
policies and adversaries, returning `0` outside the valid regime. -/
noncomputable def rmdpHistValue [Fintype S] [Fintype A] (r : S → A → S → ℝ) (γ : ℝ)
    (π : ∀ t : ℕ, (Fin t → S × A) × S → A → ℝ)
    (P : ∀ t : ℕ, (Fin t → S × A) → S → A → S → ℝ) (s : S) : ℝ := by
  classical
  exact if h : IsHistPolicy π ∧ (∀ t hbar, IsMDPTransitionKernel (P t hbar)) ∧ 0 ≤ γ ∧ γ < 1
  then ∑' t : ℕ, γ ^ t * rmdpStageExp (fun h a s' ↦ r h.2 a s') π P s t else 0

lemma rmdpHistValue_of_not [Fintype S] [Fintype A] (r : S → A → S → ℝ) (γ : ℝ)
    (π : ∀ t : ℕ, (Fin t → S × A) × S → A → ℝ)
    (P : ∀ t : ℕ, (Fin t → S × A) → S → A → S → ℝ)
    (h : ¬ (IsHistPolicy π ∧ (∀ t hbar, IsMDPTransitionKernel (P t hbar)) ∧ 0 ≤ γ ∧ γ < 1)) :
    rmdpHistValue r γ π P = 0 := funext fun _ ↦ dite_eq_right h

/-- Within the valid regime, `rmdpHistValue` equals the discounted series of stage
expectations. -/
theorem rmdpHistValue_eq_tsum [Fintype S] [Fintype A] (r : S → A → S → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π : ∀ t : ℕ, (Fin t → S × A) × S → A → ℝ}
    (hπ : IsHistPolicy π) {P : ∀ t : ℕ, (Fin t → S × A) → S → A → S → ℝ}
    (hP : ∀ t hbar, IsMDPTransitionKernel (P t hbar)) (s : S) :
    rmdpHistValue r γ π P s =
      ∑' t : ℕ, γ ^ t * rmdpStageExp (fun h a s' ↦ r h.2 a s') π P s t :=
  dite_eq_left ⟨hπ, hP, hγ₀, hγ₁⟩

/-- Finite-horizon partial sums converge to `rmdpHistValue r γ π P s`. -/
theorem tendsto_sum_range_rmdpHistValue [Fintype S] [Fintype A] (r : S → A → S → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π : ∀ t : ℕ, (Fin t → S × A) × S → A → ℝ}
    (hπ : IsHistPolicy π) {P : ∀ t : ℕ, (Fin t → S × A) → S → A → S → ℝ}
    (hP : ∀ t hbar, IsMDPTransitionKernel (P t hbar)) (s : S) :
    Filter.Tendsto
      (fun N : ℕ ↦ ∑ t ∈ range N, γ ^ t * rmdpStageExp (fun h a s' ↦ r h.2 a s') π P s t)
      Filter.atTop (𝓝 (rmdpHistValue r γ π P s)) := by
  rw [rmdpHistValue_eq_tsum r hγ₀ hγ₁ hπ hP s]
  exact (summable_rmdpHistSeries r hγ₀ hγ₁ hπ hP s).hasSum.tendsto_sum_nat

/-- Uniform supremum-norm bound `‖v^{π, P}‖ ≤ ‖r‖ / (1 - γ)`. -/
theorem norm_rmdpHistValue_le [Fintype S] [Fintype A] (r : S → A → S → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π : ∀ t : ℕ, (Fin t → S × A) × S → A → ℝ}
    (hπ : IsHistPolicy π) {P : ∀ t : ℕ, (Fin t → S × A) → S → A → S → ℝ}
    (hP : ∀ t hbar, IsMDPTransitionKernel (P t hbar)) :
    ‖rmdpHistValue r γ π P‖ ≤ ‖r‖ / (1 - γ) := by
  refine (pi_norm_le_iff_of_nonneg (div_nonneg (norm_nonneg r) (sub_nonneg.mpr hγ₁.le))).mpr
    fun s ↦ ?_
  rw [Real.norm_eq_abs, rmdpHistValue_eq_tsum r hγ₀ hγ₁ hπ hP s]
  have hsum := summable_rmdpHistSeries r hγ₀ hγ₁ hπ hP s
  have hbd : ∀ t : ℕ, ‖γ ^ t * rmdpStageExp (fun h a s' ↦ r h.2 a s') π P s t‖ ≤
      γ ^ t * ‖r‖ := fun t ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ t)]
    exact mul_le_mul_of_nonneg_left (abs_rmdpStageExp_le hπ hP s t fun h a s' ↦
      Real.norm_eq_abs (r h.2 a s') ▸ (norm_le_pi_norm (r h.2 a) s').trans
        ((norm_le_pi_norm (r h.2) a).trans (norm_le_pi_norm r h.2))) (pow_nonneg hγ₀ t)
  calc |∑' t : ℕ, γ ^ t * rmdpStageExp (fun h a s' ↦ r h.2 a s') π P s t|
    _ ≤ ∑' t : ℕ, ‖γ ^ t * rmdpStageExp (fun h a s' ↦ r h.2 a s') π P s t‖ :=
        norm_tsum_le_tsum_norm hsum.norm
    _ ≤ ∑' t : ℕ, γ ^ t * ‖r‖ :=
        hsum.norm.tsum_le_tsum hbd ((summable_geometric_of_lt_one hγ₀ hγ₁).mul_right ‖r‖)
    _ = ‖r‖ / (1 - γ) := by rw [tsum_mul_right, tsum_geometric_of_lt_one hγ₀ hγ₁, div_eq_inv_mul]

/-- Uniform bound on weighted history-dependent values `|∑ s, μ s * v^{π, P}(s)|`. -/
theorem abs_sum_mul_rmdpHistValue_le [Fintype S] [Fintype A] (r : S → A → S → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π : ∀ t : ℕ, (Fin t → S × A) × S → A → ℝ}
    (hπ : IsHistPolicy π) {P : ∀ t : ℕ, (Fin t → S × A) → S → A → S → ℝ}
    (hP : ∀ t hbar, IsMDPTransitionKernel (P t hbar)) (μ : S → ℝ) :
    |∑ s, μ s * rmdpHistValue r γ π P s| ≤ ∑ s, |μ s| * (‖r‖ / (1 - γ)) :=
  (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ ↦ by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _ ▸
      norm_le_pi_norm (rmdpHistValue r γ π P) s).trans
        (norm_rmdpHistValue_le r hγ₀ hγ₁ hπ hP)) (abs_nonneg _))

/-- Non-vacuity witness on `Fin 2` with nonzero `rmdpHistValue`. -/
theorem exists_nonzero_rmdpHistValue_fin_two :
    ∃ (r : Fin 2 → Fin 2 → Fin 2 → ℝ)
      (π : ∀ t : ℕ, (Fin t → Fin 2 × Fin 2) × Fin 2 → Fin 2 → ℝ)
      (P : ∀ t : ℕ, (Fin t → Fin 2 × Fin 2) → Fin 2 → Fin 2 → Fin 2 → ℝ),
      IsHistPolicy π ∧ (∀ t hbar, IsMDPTransitionKernel (P t hbar)) ∧
      rmdpHistValue r (1 / 2) π P ≠ 0 ∧ 1 ≤ rmdpHistValue r (1 / 2) π P 0 := by
  let r : Fin 2 → Fin 2 → Fin 2 → ℝ := fun s _ _ ↦ if s = 0 then 1 else 0
  let π := stationaryHistPolicy (uniformStationaryPolicy : Fin 2 → Fin 2 → ℝ)
  let P := stationaryHistAdversary (fun s _ s' : Fin 2 ↦ if s' = s then (1 : ℝ) else 0)
  have hπ : IsHistPolicy π :=
    isHistPolicy_stationaryHistPolicy (isStationaryPolicy_uniformStationaryPolicy (Fin 2) (Fin 2))
  have hP : ∀ t hbar, IsMDPTransitionKernel (P t hbar) := fun _ _ ↦
    isMDPTransitionKernel_iff_forall_isProbDist.mpr fun s _ ↦ isProbDist_ite_eq s
  have hterm_nonneg : ∀ t : ℕ,
      0 ≤ (1 / 2 : ℝ) ^ t * rmdpStageExp (fun h a s' ↦ r h.2 a s') π P 0 t := fun t ↦
    mul_nonneg (pow_nonneg (by norm_num) t) (by
      rw [rmdpStageExp_apply]
      exact sum_nonneg fun h _ ↦ sum_nonneg fun a _ ↦ sum_nonneg fun s' _ ↦
        mul_nonneg (rmdpTrajStepLaw_nonneg hπ hP 0 t h a s') (by dsimp [r]; split_ifs <;> norm_num))
  have ht0 : rmdpStageExp (fun h a s' ↦ r h.2 a s') π P 0 0 = 1 := by
    rw [rmdpStageExp_apply, Fintype.sum_prod_type]
    simp [π, P, r, rmdpTrajStepLaw_apply, rmdpTrajLaw_zero, uniformStationaryPolicy_apply]
  have hge : 1 ≤ rmdpHistValue r (1 / 2) π P 0 := by
    rw [rmdpHistValue_eq_tsum r (by norm_num) (by norm_num) hπ hP 0]
    have hle := (summable_rmdpHistSeries r (by norm_num) (by norm_num) hπ hP 0).le_tsum 0
      fun t _ ↦ hterm_nonneg t
    rw [pow_zero, one_mul, ht0] at hle; exact hle
  refine ⟨r, π, P, hπ, hP, fun hzero ↦ ?_, hge⟩
  have h00 := congr_fun hzero 0; simp only [Pi.zero_apply] at h00; linarith
end TrajectoryLaws

/-! ### 3. Telescoping and Stationary MDP Optimality -/

section TelescopingAndStationaryMDP
variable {S A : Type*} [Fintype S] [Fintype A]

private lemma sum_rmdpTrajLaw_zero_mul (π : ∀ t : ℕ, (Fin t → S × A) × S → A → ℝ)
    (P : ∀ t : ℕ, (Fin t → S × A) → S → A → S → ℝ) (s : S) (w : S → ℝ) :
    ∑ h : (Fin 0 → S × A) × S, rmdpTrajLaw π P s 0 h * w h.2 = w s := by
  classical rw [Fintype.sum_prod_type]; simp [rmdpTrajLaw_zero]

private lemma rmdpStageExp_eq_sum_trajLaw (g : ∀ {t : ℕ}, (Fin t → S × A) × S → A → S → ℝ)
    (π : ∀ t : ℕ, (Fin t → S × A) × S → A → ℝ)
    (P : ∀ t : ℕ, (Fin t → S × A) → S → A → S → ℝ) (s : S) (t : ℕ) :
    rmdpStageExp g π P s t =
      ∑ h, rmdpTrajLaw π P s t h * ∑ a, π t h a * ∑ s', P t h.1 h.2 a s' * g h a s' := by
  rw [rmdpStageExp_apply]; refine sum_congr rfl fun h _ ↦ ?_
  simp_rw [rmdpTrajStepLaw_apply, mul_assoc, ← Finset.mul_sum]

private lemma rmdpStageExp_bellman_sub_eq (r : S → A → S → ℝ) (γ : ℝ) (w : S → ℝ)
    {π : ∀ t : ℕ, (Fin t → S × A) × S → A → ℝ} (hπ : IsHistPolicy π)
    {P : ∀ t : ℕ, (Fin t → S × A) → S → A → S → ℝ}
    (hP : ∀ t hbar, IsMDPTransitionKernel (P t hbar)) (s : S) (t : ℕ) :
    rmdpStageExp (fun h a s' ↦ r h.2 a s' + γ * w s' - w h.2) π P s t =
      ∑ h, rmdpTrajLaw π P s t h *
        ((∑ a, π t h a * ∑ s', P t h.1 h.2 a s' * (r h.2 a s' + γ * w s')) - w h.2) := by
  rw [rmdpStageExp_eq_sum_trajLaw]; refine sum_congr rfl fun h _ ↦ congr_arg (_ * ·) ?_
  have hin : ∀ a, ∑ s', P t h.1 h.2 a s' * (r h.2 a s' + γ * w s' - w h.2) =
      (∑ s', P t h.1 h.2 a s' * (r h.2 a s' + γ * w s')) - w h.2 := fun a ↦ by
    simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, (hP t h.1).sum_eq_one h.2 a, one_mul]
  simp_rw [hin, mul_sub, sum_sub_distrib, ← sum_mul, hπ.sum_eq_one t h, one_mul]

/-- Finite-horizon telescoping identity linking one-step Bellman residuals and discounted
partial sums. -/
theorem sum_range_rmdpStageExp_bellman (r : S → A → S → ℝ) (γ : ℝ) (w : S → ℝ)
    {π : ∀ t : ℕ, (Fin t → S × A) × S → A → ℝ} (hπ : IsHistPolicy π)
    {P : ∀ t : ℕ, (Fin t → S × A) → S → A → S → ℝ}
    (hP : ∀ t hbar, IsMDPTransitionKernel (P t hbar)) (s : S) (N : ℕ) :
    ∑ t ∈ range N, γ ^ t *
        rmdpStageExp (fun h a s' ↦ r h.2 a s' + γ * w s' - w h.2) π P s t =
      (∑ t ∈ range N, γ ^ t * rmdpStageExp (fun h a s' ↦ r h.2 a s') π P s t) +
        γ ^ N * (∑ h : (Fin N → S × A) × S, rmdpTrajLaw π P s N h * w h.2) - w s := by
  have hstep : ∀ t : ℕ,
      γ ^ t * rmdpStageExp (fun h a s' ↦ r h.2 a s' + γ * w s' - w h.2) π P s t =
        γ ^ t * rmdpStageExp (fun h a s' ↦ r h.2 a s') π P s t +
          (γ ^ (t + 1) * (∑ h : (Fin (t + 1) → S × A) × S, rmdpTrajLaw π P s (t + 1) h * w h.2) -
            γ ^ t * (∑ h : (Fin t → S × A) × S, rmdpTrajLaw π P s t h * w h.2)) := fun t ↦ by
    have hpt : ∀ h a s', rmdpTrajStepLaw π P s t h a s' * (r h.2 a s' + γ * w s' - w h.2) =
        rmdpTrajStepLaw π P s t h a s' * r h.2 a s' + γ * (rmdpTrajStepLaw π P s t h a s' * w s') -
          rmdpTrajStepLaw π P s t h a s' * w h.2 := fun _ _ _ ↦ by ring
    have hsplit : rmdpStageExp (fun h a s' ↦ r h.2 a s' + γ * w s' - w h.2) π P s t =
        rmdpStageExp (fun h a s' ↦ r h.2 a s') π P s t +
          γ * (∑ h : (Fin (t + 1) → S × A) × S, rmdpTrajLaw π P s (t + 1) h * w h.2) -
          (∑ h : (Fin t → S × A) × S, rmdpTrajLaw π P s t h * w h.2) := by
      simp_rw [rmdpStageExp_apply, hpt, sum_sub_distrib, sum_add_distrib, ← mul_sum,
        sum_rmdpTrajLaw_succ_mul_state, sum_rmdpTrajStepLaw_mul_cur hπ hP]
    rw [hsplit, pow_succ']; ring
  simp_rw [hstep, sum_add_distrib, sum_range_sub (fun t ↦
    γ ^ t * ∑ h : (Fin t → S × A) × S, rmdpTrajLaw π P s t h * w h.2), pow_zero, one_mul,
    sum_rmdpTrajLaw_zero_mul]
  ring

private lemma rmdpHistValue_le_of_stageExp_nonpos (r : S → A → S → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π : ∀ t : ℕ, (Fin t → S × A) × S → A → ℝ}
    (hπ : IsHistPolicy π) {P : ∀ t : ℕ, (Fin t → S × A) → S → A → S → ℝ}
    (hP : ∀ t hbar, IsMDPTransitionKernel (P t hbar)) (w : S → ℝ) (s : S)
    (hle : ∀ t : ℕ, rmdpStageExp (fun h a s' ↦ r h.2 a s' + γ * w s' - w h.2) π P s t ≤ 0) :
    rmdpHistValue r γ π P s ≤ w s := by
  have hbound : ∀ N : ℕ,
      ∑ t ∈ range N, γ ^ t * rmdpStageExp (fun h a s' ↦ r h.2 a s') π P s t ≤
        w s + γ ^ N * ‖w‖ := fun N ↦ by
    have hnonpos : ∑ t ∈ range N, γ ^ t *
        rmdpStageExp (fun h a s' ↦ r h.2 a s' + γ * w s' - w h.2) π P s t ≤ 0 :=
      sum_nonpos fun t _ ↦ mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hγ₀ t) (hle t)
    rw [sum_range_rmdpStageExp_bellman r γ w hπ hP s N] at hnonpos
    have htail := (abs_le.mp (abs_sum_probDist_mul_le (isProbDist_rmdpTrajLaw hπ hP s N)
      fun h ↦ Real.norm_eq_abs (w h.2) ▸ norm_le_pi_norm w h.2)).1
    have hmul := mul_le_mul_of_nonneg_left htail (pow_nonneg hγ₀ N); linarith
  have htend : Filter.Tendsto (fun N : ℕ ↦ w s + γ ^ N * ‖w‖) Filter.atTop (𝓝 (w s)) := by
    simpa using tendsto_const_nhds.add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hγ₀ hγ₁).mul_const ‖w‖)
  exact le_of_tendsto_of_tendsto' (tendsto_sum_range_rmdpHistValue r hγ₀ hγ₁ hπ hP s) htend hbound

private lemma le_rmdpHistValue_of_stageExp_nonneg (r : S → A → S → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π : ∀ t : ℕ, (Fin t → S × A) × S → A → ℝ}
    (hπ : IsHistPolicy π) {P : ∀ t : ℕ, (Fin t → S × A) → S → A → S → ℝ}
    (hP : ∀ t hbar, IsMDPTransitionKernel (P t hbar)) (w : S → ℝ) (s : S)
    (hge : ∀ t : ℕ, 0 ≤ rmdpStageExp (fun h a s' ↦ r h.2 a s' + γ * w s' - w h.2) π P s t) :
    w s ≤ rmdpHistValue r γ π P s := by
  have hbound : ∀ N : ℕ, w s - γ ^ N * ‖w‖ ≤
      ∑ t ∈ range N, γ ^ t * rmdpStageExp (fun h a s' ↦ r h.2 a s') π P s t := fun N ↦ by
    have hnonneg : 0 ≤ ∑ t ∈ range N, γ ^ t *
        rmdpStageExp (fun h a s' ↦ r h.2 a s' + γ * w s' - w h.2) π P s t :=
      sum_nonneg fun t _ ↦ mul_nonneg (pow_nonneg hγ₀ t) (hge t)
    rw [sum_range_rmdpStageExp_bellman r γ w hπ hP s N] at hnonneg
    have htail := (abs_le.mp (abs_sum_probDist_mul_le (isProbDist_rmdpTrajLaw hπ hP s N)
      fun h ↦ Real.norm_eq_abs (w h.2) ▸ norm_le_pi_norm w h.2)).2
    have hmul := mul_le_mul_of_nonneg_left htail (pow_nonneg hγ₀ N); linarith
  have htend : Filter.Tendsto (fun N : ℕ ↦ w s - γ ^ N * ‖w‖) Filter.atTop (𝓝 (w s)) := by
    simpa using tendsto_const_nhds.sub
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hγ₀ hγ₁).mul_const ‖w‖)
  exact le_of_tendsto_of_tendsto' htend (tendsto_sum_range_rmdpHistValue r hγ₀ hγ₁ hπ hP s) hbound

/-- Stationary history-dependent policies and adversaries recover `rmdpNominalValue`. -/
theorem rmdpHistValue_stationary (r : S → A → S → ℝ) (γ : ℝ) (π : S → A → ℝ)
    (P : S → A → S → ℝ) :
    rmdpHistValue r γ (stationaryHistPolicy π) (stationaryHistAdversary P) =
      rmdpNominalValue r γ π P := by
  by_cases h : IsStationaryPolicy π ∧ IsMDPTransitionKernel P ∧ 0 ≤ γ ∧ γ < 1
  · obtain ⟨hπ, hP, hγ₀, hγ₁⟩ := h
    have hπH := isHistPolicy_stationaryHistPolicy hπ
    have hPH : ∀ t hbar, IsMDPTransitionKernel (stationaryHistAdversary P t hbar) := fun _ _ ↦ hP
    have hstage : ∀ s t, rmdpStageExp (fun h a s' ↦
        r h.2 a s' + γ * rmdpNominalValue r γ π P s' - rmdpNominalValue r γ π P h.2)
        (stationaryHistPolicy π) (stationaryHistAdversary P) s t = 0 := fun s t ↦ by
      rw [rmdpStageExp_bellman_sub_eq r γ _ hπH hPH s t]
      refine sum_eq_zero fun h _ ↦ mul_eq_zero_of_right _ ?_
      have hfix := congr_fun (rmdpNominalBellmanOp_rmdpNominalValue r hπ hP hγ₀ hγ₁) h.2
      rw [rmdpNominalBellmanOp_apply] at hfix
      simp only [stationaryHistPolicy_apply, stationaryHistAdversary_apply]; linarith
    ext s; exact le_antisymm
      (rmdpHistValue_le_of_stageExp_nonpos r hγ₀ hγ₁ hπH hPH _ s fun t ↦ (hstage s t).le)
      (le_rmdpHistValue_of_stageExp_nonneg r hγ₀ hγ₁ hπH hPH _ s fun t ↦ (hstage s t).ge)
  · have hnot : ¬ (IsHistPolicy (stationaryHistPolicy π) ∧
        (∀ t hbar, IsMDPTransitionKernel (stationaryHistAdversary P t hbar)) ∧
        0 ≤ γ ∧ γ < 1) := fun hH ↦
      h ⟨isHistPolicy_stationaryHistPolicy_iff.mp hH.1, hH.2.1 0 Fin.elim0, hH.2.2⟩
    rw [rmdpHistValue_of_not r γ _ _ hnot, rmdpNominalValue_of_not r γ π P h]

/-- In a fixed-kernel MDP, every history-dependent policy is dominated pointwise by
`rmdpNominalOptValue`. -/
theorem rmdpHistValue_stationary_le_rmdpNominalOptValue [Nonempty A] (r : S → A → S → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π : ∀ t : ℕ, (Fin t → S × A) × S → A → ℝ}
    (hπ : IsHistPolicy π) {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) :
    rmdpHistValue r γ π (stationaryHistAdversary P) ≤ rmdpNominalOptValue r γ P := by
  have hPH : ∀ t hbar, IsMDPTransitionKernel (stationaryHistAdversary P t hbar) := fun _ _ ↦ hP
  intro s; refine rmdpHistValue_le_of_stageExp_nonpos r hγ₀ hγ₁ hπ hPH _ s fun t ↦ ?_
  rw [rmdpStageExp_bellman_sub_eq r γ _ hπ hPH s t]
  refine sum_nonpos fun h _ ↦ mul_nonpos_of_nonneg_of_nonpos (rmdpTrajLaw_nonneg hπ hPH s t h) ?_
  have hopt := congr_fun (rmdpNominalOptBellmanOp_rmdpNominalOptValue r hP hγ₀ hγ₁) h.2
  rw [rmdpNominalOptBellmanOp_apply] at hopt
  have hle : ∑ a, π t h a * ∑ s', P h.2 a s' * (r h.2 a s' + γ * rmdpNominalOptValue r γ P s') ≤
      rmdpNominalOptValue r γ P h.2 := by
    calc ∑ a, π t h a * ∑ s', P h.2 a s' * (r h.2 a s' + γ * rmdpNominalOptValue r γ P s')
      _ ≤ ∑ a, π t h a * rmdpNominalOptValue r γ P h.2 := sum_le_sum fun a _ ↦
          mul_le_mul_of_nonneg_left (hopt ▸ le_sup' (f := fun b ↦
            ∑ s', P h.2 b s' * (r h.2 b s' + γ * rmdpNominalOptValue r γ P s')) (mem_univ a))
            (hπ.nonneg t h a)
      _ = rmdpNominalOptValue r γ P h.2 := by rw [← sum_mul, hπ.sum_eq_one t h, one_mul]
  simpa [stationaryHistAdversary_apply] using sub_nonpos.mpr hle

/-- Upper boundedness of weighted history-dependent values in a fixed-kernel MDP. -/
theorem bddAbove_image_sum_mul_rmdpHistValue_policy (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) (μ : S → ℝ) :
    BddAbove ((fun π ↦ ∑ s, μ s * rmdpHistValue r γ π (stationaryHistAdversary P) s) ''
      histPolicySet S A) :=
  ⟨∑ s, |μ s| * (‖r‖ / (1 - γ)), fun _ ⟨_, hπ, h⟩ ↦ h ▸ (abs_le.mp
    (abs_sum_mul_rmdpHistValue_le r hγ₀ hγ₁ (mem_histPolicySet_iff.mp hπ) (fun _ _ ↦ hP) μ)).2⟩

/-- Equivalence of `sup_{π ∈ Π_H} μ^⊤ v^{π, P}` with `μ^⊤ v^*_P`. -/
theorem sSup_histPolicySet_stationary_eq_sum_mul_rmdpNominalOptValue [Nonempty A]
    (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {μ : S → ℝ} (hμ : ∀ s, 0 ≤ μ s) :
    sSup ((fun π ↦ ∑ s, μ s * rmdpHistValue r γ π (stationaryHistAdversary P) s) ''
        histPolicySet S A) = ∑ s, μ s * rmdpNominalOptValue r γ P s := by
  obtain ⟨dstar, hdstar⟩ := exists_det_rmdpNominalValue_eq_rmdpNominalOptValue r hP hγ₀ hγ₁
  refine le_antisymm (csSup_le ((nonempty_histPolicySet S A).image _) fun _ ⟨_, hπ, h⟩ ↦ h ▸
      sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
        (rmdpHistValue_stationary_le_rmdpNominalOptValue r hγ₀ hγ₁
          (mem_histPolicySet_iff.mp hπ) hP s) (hμ s)) ?_
  have hval : ∑ s, μ s * rmdpNominalOptValue r γ P s =
      ∑ s, μ s * rmdpHistValue r γ (stationaryHistPolicy (detStationaryPolicy dstar))
        (stationaryHistAdversary P) s := by rw [rmdpHistValue_stationary, hdstar]
  rw [hval]; exact le_csSup (bddAbove_image_sum_mul_rmdpHistValue_policy r hγ₀ hγ₁ hP μ)
    ⟨stationaryHistPolicy (detStationaryPolicy dstar), mem_histPolicySet_iff.mpr
      (isHistPolicy_stationaryHistPolicy (isStationaryPolicy_detStationaryPolicy dstar)), rfl⟩

/-- Supremum of `μ^⊤ v^{π, P}` over stationary policies equals `μ^⊤ v^*_P`. -/
theorem sSup_stationaryPolicySet_eq_sum_mul_rmdpNominalOptValue [Nonempty A]
    (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {μ : S → ℝ} (hμ : ∀ s, 0 ≤ μ s) :
    sSup ((fun π ↦ ∑ s, μ s * rmdpNominalValue r γ π P s) '' stationaryPolicySet S A) =
      ∑ s, μ s * rmdpNominalOptValue r γ P s := by
  obtain ⟨dstar, hdstar⟩ := exists_det_rmdpNominalValue_eq_rmdpNominalOptValue r hP hγ₀ hγ₁
  refine le_antisymm (csSup_le ((nonempty_stationaryPolicySet S A).image _) fun _ ⟨_, hπ, h⟩ ↦
      h ▸ sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (rmdpNominalValue_le_rmdpNominalOptValue r
        (mem_stationaryPolicySet_iff.mp hπ) hP hγ₀ hγ₁ s) (hμ s)) ?_
  rw [← hdstar]; exact le_csSup ⟨∑ s, μ s * rmdpNominalOptValue r γ P s, fun _ ⟨_, hπ, h⟩ ↦
      h ▸ sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (rmdpNominalValue_le_rmdpNominalOptValue r
        (mem_stationaryPolicySet_iff.mp hπ) hP hγ₀ hγ₁ s) (hμ s)⟩
    ⟨detStationaryPolicy dstar, mem_stationaryPolicySet_iff.mpr
      (isStationaryPolicy_detStationaryPolicy dstar), rfl⟩

/-- Supremum of `μ^⊤ v^{d, P}` over deterministic stationary policies equals `μ^⊤ v^*_P`. -/
theorem sSup_det_eq_sum_mul_rmdpNominalOptValue [Nonempty A] (r : S → A → S → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {μ : S → ℝ} (hμ : ∀ s, 0 ≤ μ s) :
    sSup (Set.range fun d : S → A ↦
        ∑ s, μ s * rmdpNominalValue r γ (detStationaryPolicy d) P s) =
      ∑ s, μ s * rmdpNominalOptValue r γ P s := by
  obtain ⟨dstar, hdstar⟩ := exists_det_rmdpNominalValue_eq_rmdpNominalOptValue r hP hγ₀ hγ₁
  refine le_antisymm (csSup_le (Set.range_nonempty _) fun _ ⟨d, hd⟩ ↦ hd ▸
      sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (rmdpNominalValue_le_rmdpNominalOptValue r
        (isStationaryPolicy_detStationaryPolicy d) hP hγ₀ hγ₁ s) (hμ s)) ?_
  rw [← hdstar]; exact le_csSup ⟨∑ s, μ s * rmdpNominalOptValue r γ P s, fun _ ⟨d, hd⟩ ↦ hd ▸
      sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (rmdpNominalValue_le_rmdpNominalOptValue r
        (isStationaryPolicy_detStationaryPolicy d) hP hγ₀ hγ₁ s) (hμ s)⟩ ⟨dstar, rfl⟩

/-- Pointwise lower bound `u^π ≤ v^{π, P}` for stationary `π` and every history-dependent
adversary `P` in the `s`-rectangular extension. -/
theorem rmdpSValue_le_rmdpHistValue {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty)
    (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π : S → A → ℝ} (hπ : IsStationaryPolicy π)
    {P : ∀ t : ℕ, (Fin t → S × A) → S → A → S → ℝ} (hP : P ∈ histAdversarySet (sRectExt Ps)) :
    rmdpSValue Ps r γ π ≤ rmdpHistValue r γ (stationaryHistPolicy π) P := by
  have hπH := isHistPolicy_stationaryHistPolicy hπ
  have hPH : ∀ t hbar, IsMDPTransitionKernel (P t hbar) :=
    fun t hbar ↦ hPs.sRectExt (P t hbar) (mem_histAdversarySet_iff.mp hP t hbar)
  intro s; refine le_rmdpHistValue_of_stageExp_nonneg r hγ₀ hγ₁ hπH hPH _ s fun t ↦ ?_
  rw [rmdpStageExp_bellman_sub_eq r γ _ hπH hPH s t]
  refine sum_nonneg fun h _ ↦ mul_nonneg (rmdpTrajLaw_nonneg hπH hPH s t h) ?_
  obtain ⟨Q, hQ, hQs⟩ := mem_sMarginal_iff.mp
    (mem_sRectExt_iff.mp (mem_histAdversarySet_iff.mp hP t h.1) h.2)
  have hnom : ∑ a, stationaryHistPolicy π t h a * ∑ s', P t h.1 h.2 a s' *
      (r h.2 a s' + γ * rmdpSValue Ps r γ π s') =
      rmdpNominalBellmanOp r γ π Q (rmdpSValue Ps r γ π) h.2 := by
    rw [rmdpNominalBellmanOp_apply, ← hQs]; rfl
  rw [hnom, ← congr_fun (rmdpSBellmanOp_rmdpSValue hPs_ne hPs r hγ₀ hγ₁ hπ) h.2]
  exact sub_nonneg.mpr (rmdpSBellmanOp_le_nominal hPs r γ π _ hQ h.2)

/-- Lower boundedness of `{∑ s, μ s * v^{π, P}(s) : P ∈ histAdversarySet Qs}`. -/
theorem bddBelow_image_sum_mul_rmdpHistValue_adversary {Qs : Set (S → A → S → ℝ)}
    (hQs : IsMDPKernelSet Qs) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π : ∀ t : ℕ, (Fin t → S × A) × S → A → ℝ} (hπ : IsHistPolicy π) (μ : S → ℝ) :
    BddBelow ((fun P ↦ ∑ s, μ s * rmdpHistValue r γ π P s) '' histAdversarySet Qs) :=
  ⟨-(∑ s, |μ s| * (‖r‖ / (1 - γ))), fun _ ⟨_, hP, h⟩ ↦ h ▸ (abs_le.mp
    (abs_sum_mul_rmdpHistValue_le r hγ₀ hγ₁ hπ
      (fun t hbar ↦ hQs _ (mem_histAdversarySet_iff.mp hP t hbar)) μ)).1⟩

/-- Evaluation identity over `s`-rectangular history-dependent adversaries:
`inf_{P ∈ P̃_H} μ^⊤ v^{π, P} = μ^⊤ u^π`. -/
theorem sInf_histAdversarySet_sRectExt_eq {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty)
    (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π : S → A → ℝ} (hπ : IsStationaryPolicy π) {μ : S → ℝ} (hμ : IsProbDist μ) :
    sInf ((fun P ↦ ∑ s, μ s * rmdpHistValue r γ (stationaryHistPolicy π) P s) ''
        histAdversarySet (sRectExt Ps)) = ∑ s, μ s * rmdpSValue Ps r γ π s := by
  refine le_antisymm ?_ (le_csInf ((nonempty_histAdversarySet (nonempty_sRectExt hPs_ne)).image _)
    fun _ ⟨_, hP, h⟩ ↦ h ▸ sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
      (rmdpSValue_le_rmdpHistValue hPs_ne hPs r hγ₀ hγ₁ hπ hP s) (hμ.nonneg s))
  rw [sum_mul_rmdpSValue_eq_sInf_sRectExt hPs_ne hPs r hγ₀ hγ₁ hπ hμ]
  refine csInf_le_csInf (bddBelow_image_sum_mul_rmdpHistValue_adversary hPs.sRectExt r hγ₀ hγ₁
    (isHistPolicy_stationaryHistPolicy hπ) μ) ((nonempty_sRectExt hPs_ne).image _) ?_
  rintro _ ⟨P, hP, rfl⟩
  exact ⟨stationaryHistAdversary P,
    mem_histAdversarySet_iff.mpr (isHistAdversary_stationaryHistAdversary hP),
    by simp_rw [rmdpHistValue_stationary]⟩

/-- When `Ps` is compact, a stationary kernel in `sRectExt Ps` attains the worst-case value over
`histAdversarySet (sRectExt Ps)`. -/
theorem exists_stationary_eq_sInf_histAdversarySet_sRectExt_of_isCompact
    {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty) (hc : IsCompact Ps)
    (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π : S → A → ℝ} (hπ : IsStationaryPolicy π) {μ : S → ℝ} (hμ : IsProbDist μ) :
    ∃ P ∈ sRectExt Ps,
      ∑ s, μ s * rmdpHistValue r γ (stationaryHistPolicy π) (stationaryHistAdversary P) s =
        sInf ((fun Q ↦ ∑ s, μ s * rmdpHistValue r γ (stationaryHistPolicy π) Q s) ''
          histAdversarySet (sRectExt Ps)) := by
  obtain ⟨P, hP, hval⟩ := exists_eq_rmdpSValue_sRectExt_of_isCompact hPs_ne hc hPs r hγ₀ hγ₁ hπ
  refine ⟨P, hP, ?_⟩; rw [sInf_histAdversarySet_sRectExt_eq hPs_ne hPs r hγ₀ hγ₁ hπ hμ]
  simp_rw [rmdpHistValue_stationary, hval]
end TelescopingAndStationaryMDP

/-! ### 4. Equivalence of Stationary and History Adversaries -/

section AdversaryEquivalence
variable {S A : Type*} [Fintype S] [Fintype A]

/-- When a stationary policy `π` and initial distribution `μ` satisfy the stationary evaluation
identity, history-dependent adversaries yield the same worst-case value as stationary kernels
in `Ps`. -/
theorem sInf_histAdversarySet_eq_sInf_stationary {Ps : Set (S → A → S → ℝ)}
    (hPs_ne : Ps.Nonempty) (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) {π : S → A → ℝ} (hπ : IsStationaryPolicy π) {μ : S → ℝ} (hμ : IsProbDist μ)
    (hEval : sInf ((fun P ↦ ∑ s, μ s * rmdpNominalValue r γ π P s) '' Ps) =
      ∑ s, μ s * rmdpSValue Ps r γ π s) :
    sInf ((fun P ↦ ∑ s, μ s * rmdpHistValue r γ (stationaryHistPolicy π) P s) ''
        histAdversarySet Ps) =
      sInf ((fun P ↦ ∑ s, μ s * rmdpNominalValue r γ π P s) '' Ps) := by
  refine le_antisymm ?_ ?_
  · refine csInf_le_csInf (bddBelow_image_sum_mul_rmdpHistValue_adversary hPs r hγ₀ hγ₁
      (isHistPolicy_stationaryHistPolicy hπ) μ) (hPs_ne.image _) ?_
    rintro _ ⟨P, hP, rfl⟩
    exact ⟨stationaryHistAdversary P, mem_histAdversarySet_iff.mpr
      (isHistAdversary_stationaryHistAdversary hP), by simp_rw [rmdpHistValue_stationary]⟩
  · rw [hEval, ← sInf_histAdversarySet_sRectExt_eq hPs_ne hPs r hγ₀ hγ₁ hπ hμ]
    exact csInf_le_csInf (bddBelow_image_sum_mul_rmdpHistValue_adversary hPs.sRectExt r hγ₀ hγ₁
      (isHistPolicy_stationaryHistPolicy hπ) μ) ((nonempty_histAdversarySet hPs_ne).image _)
      (Set.image_mono (histAdversarySet_mono (subset_sRectExt Ps)))

/-- Under the stationary evaluation identity, the worst-case history-dependent adversary value
equals `∑ s, μ s * rmdpSValue Ps r γ π s`. -/
theorem sInf_histAdversarySet_eq_sum_mul_rmdpSValue {Ps : Set (S → A → S → ℝ)}
    (hPs_ne : Ps.Nonempty) (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) {π : S → A → ℝ} (hπ : IsStationaryPolicy π) {μ : S → ℝ} (hμ : IsProbDist μ)
    (hEval : sInf ((fun P ↦ ∑ s, μ s * rmdpNominalValue r γ π P s) '' Ps) =
      ∑ s, μ s * rmdpSValue Ps r γ π s) :
    sInf ((fun P ↦ ∑ s, μ s * rmdpHistValue r γ (stationaryHistPolicy π) P s) ''
        histAdversarySet Ps) = ∑ s, μ s * rmdpSValue Ps r γ π s :=
  (sInf_histAdversarySet_eq_sInf_stationary hPs_ne hPs r hγ₀ hγ₁ hπ hμ hEval).trans hEval

/-- Under compactness of `Ps` and the stationary evaluation identity, a stationary kernel in `Ps`
attains the worst-case value over `histAdversarySet Ps`. -/
theorem exists_eq_sInf_histAdversarySet_of_isCompact {Ps : Set (S → A → S → ℝ)}
    (hPs_ne : Ps.Nonempty) (hc : IsCompact Ps) (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π : S → A → ℝ} (hπ : IsStationaryPolicy π)
    {μ : S → ℝ} (hμ : IsProbDist μ)
    (hEval : sInf ((fun P ↦ ∑ s, μ s * rmdpNominalValue r γ π P s) '' Ps) =
      ∑ s, μ s * rmdpSValue Ps r γ π s) :
    ∃ P ∈ Ps,
      ∑ s, μ s * rmdpHistValue r γ (stationaryHistPolicy π) (stationaryHistAdversary P) s =
        sInf ((fun Q ↦ ∑ s, μ s * rmdpHistValue r γ (stationaryHistPolicy π) Q s) ''
          histAdversarySet Ps) := by
  obtain ⟨P, hP, hmin⟩ := hc.exists_isMinOn hPs_ne
    ((continuousOn_sum_mul_rmdpNominalValue r hπ hγ₀ hγ₁ μ).mono (isMDPKernelSet_iff_subset.mp hPs))
  refine ⟨P, hP, ?_⟩
  rw [sInf_histAdversarySet_eq_sInf_stationary hPs_ne hPs r hγ₀ hγ₁ hπ hμ hEval]
  simp_rw [rmdpHistValue_stationary]
  exact le_antisymm (le_csInf (hPs_ne.image _) fun _ ⟨Q, hQ, h⟩ ↦ h ▸ hmin hQ)
    (csInf_le (bddBelow_image_sum_mul_rmdpNominalValue hPs r hπ hγ₀ hγ₁ μ) ⟨P, hP, rfl⟩)

private lemma bddAbove_image_sInf_stationary_histPolicy {Ps : Set (S → A → S → ℝ)}
    (hPs_ne : Ps.Nonempty) (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (μ : S → ℝ) :
    BddAbove ((fun π ↦ sInf ((fun P ↦
        ∑ s, μ s * rmdpHistValue r γ π (stationaryHistAdversary P) s) '' Ps)) ''
      histPolicySet S A) := by
  obtain ⟨P₀, hP₀⟩ := hPs_ne
  refine ⟨∑ s, |μ s| * (‖r‖ / (1 - γ)), ?_⟩
  rintro _ ⟨π, hπ, rfl⟩
  have hbd : BddBelow ((fun P ↦ ∑ s, μ s * rmdpHistValue r γ π (stationaryHistAdversary P) s) ''
      Ps) := ⟨-(∑ s, |μ s| * (‖r‖ / (1 - γ))), fun _ ⟨P, hP, h⟩ ↦ h ▸ (abs_le.mp
    (abs_sum_mul_rmdpHistValue_le r hγ₀ hγ₁ (mem_histPolicySet_iff.mp hπ)
      (fun _ _ ↦ isMDPKernelSet_iff.mp hPs P hP) μ)).1⟩
  exact (csInf_le hbd ⟨P₀, hP₀, rfl⟩).trans (abs_le.mp (abs_sum_mul_rmdpHistValue_le r hγ₀ hγ₁
    (mem_histPolicySet_iff.mp hπ) (fun _ _ ↦ isMDPKernelSet_iff.mp hPs P₀ hP₀) μ)).2

private lemma bddAbove_image_sInf_histAdversary_histPolicy {Ps : Set (S → A → S → ℝ)}
    (hPs_ne : Ps.Nonempty) (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (μ : S → ℝ) :
    BddAbove ((fun π ↦ sInf ((fun P ↦ ∑ s, μ s * rmdpHistValue r γ π P s) ''
        histAdversarySet Ps)) '' histPolicySet S A) := by
  obtain ⟨P₀, hP₀⟩ := hPs_ne
  refine ⟨∑ s, |μ s| * (‖r‖ / (1 - γ)), ?_⟩
  rintro _ ⟨π, hπ, rfl⟩
  exact (csInf_le (bddBelow_image_sum_mul_rmdpHistValue_adversary hPs r hγ₀ hγ₁
      (mem_histPolicySet_iff.mp hπ) μ) ⟨stationaryHistAdversary P₀,
      mem_histAdversarySet_iff.mpr (isHistAdversary_stationaryHistAdversary hP₀), rfl⟩).trans
    (abs_le.mp (abs_sum_mul_rmdpHistValue_le r hγ₀ hγ₁ (mem_histPolicySet_iff.mp hπ)
      (fun _ _ ↦ isMDPKernelSet_iff.mp hPs P₀ hP₀) μ)).2

/-- Equality between stationary max--min values against history-dependent and stationary
adversaries under `hEval`. -/
theorem sSup_stationary_sInf_histAdversary_eq_sSup_stationary_sInf_stationary
    {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty) (hPs : IsMDPKernelSet Ps)
    (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {μ : S → ℝ} (hμ : IsProbDist μ)
    (hEval : ∀ π, IsStationaryPolicy π →
      sInf ((fun P ↦ ∑ s, μ s * rmdpNominalValue r γ π P s) '' Ps) =
        ∑ s, μ s * rmdpSValue Ps r γ π s) :
    sSup ((fun π ↦ sInf ((fun P ↦ ∑ s, μ s * rmdpHistValue r γ (stationaryHistPolicy π) P s) ''
          histAdversarySet Ps)) '' stationaryPolicySet S A) =
      sSup ((fun π ↦ sInf ((fun P ↦ ∑ s, μ s * rmdpNominalValue r γ π P s) '' Ps)) ''
        stationaryPolicySet S A) :=
  congr_arg sSup (Set.EqOn.image_eq fun π hπ ↦ sInf_histAdversarySet_eq_sInf_stationary hPs_ne hPs
    r hγ₀ hγ₁ (mem_stationaryPolicySet_iff.mp hπ) hμ (hEval π (mem_stationaryPolicySet_iff.mp hπ)))

/-- Enlarging from stationary policies to history-dependent policies can only increase the
worst-case value against history-dependent adversaries. -/
theorem sSup_stationary_le_sSup_hist_histAdversary [Nonempty A] {Ps : Set (S → A → S → ℝ)}
    (hPs_ne : Ps.Nonempty) (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (μ : S → ℝ) :
    sSup ((fun π ↦ sInf ((fun P ↦ ∑ s, μ s * rmdpHistValue r γ (stationaryHistPolicy π) P s) ''
          histAdversarySet Ps)) '' stationaryPolicySet S A) ≤
      sSup ((fun π ↦ sInf ((fun P ↦ ∑ s, μ s * rmdpHistValue r γ π P s) ''
          histAdversarySet Ps)) '' histPolicySet S A) := by
  refine csSup_le_csSup (bddAbove_image_sInf_histAdversary_histPolicy hPs_ne hPs r hγ₀ hγ₁ μ)
    ((nonempty_stationaryPolicySet S A).image _) ?_
  rintro _ ⟨π, hπ, rfl⟩
  exact ⟨stationaryHistPolicy π, mem_histPolicySet_iff.mpr
    (isHistPolicy_stationaryHistPolicy (mem_stationaryPolicySet_iff.mp hπ)), rfl⟩

/-- Restricting the adversary from history-dependent sequences to stationary kernels can only
increase the worst-case value for every history-dependent policy. -/
theorem sSup_hist_histAdversary_le_sSup_hist_stationary [Nonempty A] {Ps : Set (S → A → S → ℝ)}
    (hPs_ne : Ps.Nonempty) (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (μ : S → ℝ) :
    sSup ((fun π ↦ sInf ((fun P ↦ ∑ s, μ s * rmdpHistValue r γ π P s) ''
          histAdversarySet Ps)) '' histPolicySet S A) ≤
      sSup ((fun π ↦ sInf ((fun P ↦
          ∑ s, μ s * rmdpHistValue r γ π (stationaryHistAdversary P) s) '' Ps)) ''
        histPolicySet S A) := by
  refine csSup_le ((nonempty_histPolicySet S A).image _) ?_
  rintro _ ⟨π, hπ, rfl⟩
  have hle : sInf ((fun P ↦ ∑ s, μ s * rmdpHistValue r γ π P s) '' histAdversarySet Ps) ≤
      sInf ((fun P ↦ ∑ s, μ s * rmdpHistValue r γ π (stationaryHistAdversary P) s) '' Ps) := by
    refine csInf_le_csInf (bddBelow_image_sum_mul_rmdpHistValue_adversary hPs r hγ₀ hγ₁
        (mem_histPolicySet_iff.mp hπ) μ) (hPs_ne.image _) ?_
    rintro _ ⟨P, hP, rfl⟩
    exact ⟨stationaryHistAdversary P,
      mem_histAdversarySet_iff.mpr (isHistAdversary_stationaryHistAdversary hP), rfl⟩
  exact hle.trans (le_csSup (bddAbove_image_sInf_stationary_histPolicy hPs_ne hPs r hγ₀ hγ₁ μ)
    ⟨π, hπ, rfl⟩)

/-- Collapse of all four max--min quantities to `∑ s, μ s * rmdpSOptValue Ps r γ s` when the
history-dependent max--min value against stationary kernels is bounded by the stationary optimal
value. -/
theorem sSup_hist_collapse_of_le_sOptValue [Nonempty A] {Ps : Set (S → A → S → ℝ)}
    (hPs_ne : Ps.Nonempty) (hPs : IsMDPKernelSet Ps) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) {μ : S → ℝ} (hμ : IsProbDist μ)
    (hEval : ∀ π, IsStationaryPolicy π →
      sInf ((fun P ↦ ∑ s, μ s * rmdpNominalValue r γ π P s) '' Ps) =
        ∑ s, μ s * rmdpSValue Ps r γ π s)
    (hTop : sSup ((fun π ↦ sInf ((fun P ↦
        ∑ s, μ s * rmdpHistValue r γ π (stationaryHistAdversary P) s) '' Ps)) ''
      histPolicySet S A) ≤ ∑ s, μ s * rmdpSOptValue Ps r γ s) :
    sSup ((fun π ↦ sInf ((fun P ↦ ∑ s, μ s * rmdpNominalValue r γ π P s) '' Ps)) ''
        stationaryPolicySet S A) = ∑ s, μ s * rmdpSOptValue Ps r γ s ∧
      sSup ((fun π ↦ sInf ((fun P ↦ ∑ s, μ s * rmdpHistValue r γ (stationaryHistPolicy π) P s) ''
          histAdversarySet Ps)) '' stationaryPolicySet S A) = ∑ s, μ s * rmdpSOptValue Ps r γ s ∧
      sSup ((fun π ↦ sInf ((fun P ↦ ∑ s, μ s * rmdpHistValue r γ π P s) ''
          histAdversarySet Ps)) '' histPolicySet S A) = ∑ s, μ s * rmdpSOptValue Ps r γ s ∧
      sSup ((fun π ↦ sInf ((fun P ↦
          ∑ s, μ s * rmdpHistValue r γ π (stationaryHistAdversary P) s) '' Ps)) ''
        histPolicySet S A) = ∑ s, μ s * rmdpSOptValue Ps r γ s := by
  have h1 := sSup_sInf_eq_sum_mul_rmdpSOptValue hPs_ne hPs r hγ₀ hγ₁ hμ.nonneg hEval
  have h2 := (sSup_stationary_sInf_histAdversary_eq_sSup_stationary_sInf_stationary hPs_ne hPs
    r hγ₀ hγ₁ hμ hEval).trans h1
  have h23 := sSup_stationary_le_sSup_hist_histAdversary hPs_ne hPs r hγ₀ hγ₁ μ
  have h34 := sSup_hist_histAdversary_le_sSup_hist_stationary hPs_ne hPs r hγ₀ hγ₁ μ
  exact ⟨h1, h2, le_antisymm (h34.trans hTop) (h2.symm.trans_le h23),
    le_antisymm hTop ((h2.symm.trans_le h23).trans h34)⟩

end AdversaryEquivalence

end ProbabilityTheory
