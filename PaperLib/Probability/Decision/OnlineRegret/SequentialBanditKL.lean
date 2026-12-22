module

public import TauCeti.InformationTheory.KullbackLeibler.ChainRule

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Sequential Stochastic Bandits and KL Divergence Decomposition

Canonical measure-theoretic interaction model for finite-horizon sequential stochastic multi-armed
bandits on general measurable action and reward spaces, together with the Lattimore--Szepesvári
Kullback--Leibler divergence decomposition across bandit environments under a shared policy.

## Main declarations

- `ProbabilityTheory.SeqBanditHistory`, `ProbabilityTheory.banditHistoryPrefix`,
  `ProbabilityTheory.banditHistoryAction`, `ProbabilityTheory.banditHistoryReward`: recursive
  finite-horizon interaction history spaces $(A \times Y)^t$, prefix projections, and roundwise
  action and reward coordinate projections with measurability and prefix-compatibility APIs.
- `ProbabilityTheory.banditHistoryPullCount`, `ProbabilityTheory.sum_banditHistoryPullCount`,
  `ProbabilityTheory.banditHistoryPullCount_le`,
  `ProbabilityTheory.measurable_banditHistoryPullCount`: empirical arm pull counts $N_a(T)$ over
  $T$ interaction rounds, conservation $\sum_a N_a(T) = T$, and measurability.
- `ProbabilityTheory.seqBanditStepKernel`, `ProbabilityTheory.banditTrajMeasure`,
  `ProbabilityTheory.map_banditHistoryPrefix_banditTrajMeasure`: one-step policy--environment
  composition-product kernel, recursive finite-horizon trajectory law on $(A \times Y)^t$, and
  consistency under prefix projections.
- `ProbabilityTheory.klDiv_banditTrajMeasure_succ`,
  `ProbabilityTheory.klDiv_banditTrajMeasure_eq_sum_rounds`,
  `ProbabilityTheory.klDiv_banditTrajMeasure_eq_sum_lintegral`,
  `ProbabilityTheory.toReal_klDiv_banditTrajMeasure_eq_sum_integral`,
  `ProbabilityTheory.klDiv_banditTrajMeasure_le_mul`,
  `ProbabilityTheory.toReal_klDiv_banditTrajMeasure_le_mul`,
  `ProbabilityTheory.klDiv_banditTrajMeasure_const_dirac`: recursive, roundwise, pull-count, and
  uniform-bound forms of the sequential bandit relative-entropy identity, plus sharpness on
  constant deterministic policies.

; cf. T. Lattimore and C. Szepesvári, *Bandit Algorithms*, Cambridge
University Press, 2020, Chapter 4 and Lemma 15.1:
- `ProbabilityTheory.SeqBanditHistory`,
  `ProbabilityTheory.instUniqueBanditHistoryZero`,
  `ProbabilityTheory.instMeasurableSpaceBanditHistory`,
  `ProbabilityTheory.instCountableBanditHistory`,
  `ProbabilityTheory.instMeasurableSingletonClassBanditHistory`,
  `ProbabilityTheory.instCountablyGeneratedBanditHistory`,
  `ProbabilityTheory.instNonemptyBanditHistory`,
  `ProbabilityTheory.banditHistoryPrefix`, `ProbabilityTheory.banditHistoryAction`,
  `ProbabilityTheory.banditHistoryReward`.
- `ProbabilityTheory.banditHistoryPrefix_zero`,
  `ProbabilityTheory.banditHistoryPrefix_self`,
  `ProbabilityTheory.banditHistoryPrefix_succ_of_le`,
  `ProbabilityTheory.banditHistoryPrefix_succ_self`,
  `ProbabilityTheory.banditHistoryPrefix_trans`,
  `ProbabilityTheory.measurable_banditHistoryPrefix`,
  `ProbabilityTheory.banditHistoryAction_last`,
  `ProbabilityTheory.banditHistoryAction_castSucc`,
  `ProbabilityTheory.banditHistoryAction_prefix`,
  `ProbabilityTheory.measurable_banditHistoryAction`,
  `ProbabilityTheory.banditHistoryReward_last`,
  `ProbabilityTheory.banditHistoryReward_castSucc`,
  `ProbabilityTheory.banditHistoryReward_prefix`,
  `ProbabilityTheory.measurable_banditHistoryReward`.
- `ProbabilityTheory.banditHistoryPullCount`,
  `ProbabilityTheory.banditHistoryPullCount_def`.
- `ProbabilityTheory.banditHistoryPullCount_zero`,
  `ProbabilityTheory.banditHistoryPullCount_succ`,
  `ProbabilityTheory.banditHistoryPullCount_eq_sum_ite`,
  `ProbabilityTheory.sum_banditHistoryPullCount`,
  `ProbabilityTheory.banditHistoryPullCount_le`,
  `ProbabilityTheory.measurable_banditHistoryPullCount`,
  `ProbabilityTheory.integrable_banditHistoryPullCount`.
- `ProbabilityTheory.seqBanditStepKernel`,
  `ProbabilityTheory.seqBanditStepKernel_def`, `ProbabilityTheory.banditTrajMeasure`,
  `ProbabilityTheory.banditTrajMeasure_zero`, `ProbabilityTheory.banditTrajMeasure_succ`.
-
  `ProbabilityTheory.instIsSFiniteKernelSeqBanditStepKernel`,
  `ProbabilityTheory.instIsFiniteKernelSeqBanditStepKernel`,
  `ProbabilityTheory.instIsMarkovKernelSeqBanditStepKernel`,
  `ProbabilityTheory.seqBanditStepKernel_apply`,
  `ProbabilityTheory.instIsProbabilityMeasureBanditTrajMeasure`,
  `ProbabilityTheory.fst_banditTrajMeasure_succ`,
  `ProbabilityTheory.map_banditHistoryPrefix_banditTrajMeasure`.
- `ProbabilityTheory.klDiv_seqBanditStepKernel`,
  `ProbabilityTheory.klDiv_banditTrajMeasure_zero`,
  `ProbabilityTheory.klDiv_banditTrajMeasure_succ`,
  `ProbabilityTheory.klDiv_banditTrajMeasure_eq_sum_rounds`,
  `ProbabilityTheory.klDiv_banditTrajMeasure_eq_sum_lintegral`,
  `ProbabilityTheory.toReal_klDiv_banditTrajMeasure_eq_sum_integral`.
- `ProbabilityTheory.klDiv_banditTrajMeasure_le_mul`,
  `ProbabilityTheory.klDiv_banditTrajMeasure_ne_top`,
  `ProbabilityTheory.toReal_klDiv_banditTrajMeasure_le_mul`,
  `ProbabilityTheory.klDiv_banditTrajMeasure_const_dirac`.

## References

* Raghav Bongole, Tobias J. Oechtering, Mikael Skoglund, *Instantiating Bayesian CVaR lower
  bounds in Interactive Decision Making Problems*, arXiv:2604.12519 (2026) (source licensed
  under CC BY 4.0).
-/

public section

open MeasureTheory InformationTheory Set
open scoped BigOperators ENNReal NNReal

namespace ProbabilityTheory

universe u v

/-! ### Finite-Horizon Bandit Histories, Coordinate Projections, and Pull Counts -/

section History

/-- Finite-horizon sequential bandit interaction history space $(A \times Y)^t$ over action space
$A$ and reward space $Y$, defined recursively as `ULift Unit` at horizon $0$ and
`SeqBanditHistory A Y t × (A × Y)` at horizon $t + 1$. -/
abbrev SeqBanditHistory (A : Type u) (Y : Type v) : ℕ → Type (max u v) :=
  Nat.rec (ULift.{max u v, 0} Unit) (fun _ ih ↦ ih × (A × Y))

/-- Uniqueness of the empty bandit history at horizon $0$. -/
instance instUniqueBanditHistoryZero {A : Type u} {Y : Type v} :
    Unique (SeqBanditHistory A Y 0) where
  default := ⟨()⟩
  uniq := fun ⟨⟨⟩⟩ ↦ rfl

/-- Product measurable-space structure on `SeqBanditHistory A Y t`. -/
instance instMeasurableSpaceBanditHistory {A : Type u} {Y : Type v}
    [MeasurableSpace A] [MeasurableSpace Y] : ∀ t : ℕ, MeasurableSpace (SeqBanditHistory A Y t) :=
  Nat.rec inferInstance (fun _ ih ↦ @Prod.instMeasurableSpace _ _ ih inferInstance)

/-- Countability of `SeqBanditHistory A Y t` for countable action and reward spaces. -/
instance instCountableBanditHistory {A : Type u} {Y : Type v}
    [Countable A] [Countable Y] : ∀ t : ℕ, Countable (SeqBanditHistory A Y t)
  | 0 => inferInstanceAs (Countable (ULift Unit))
  | t + 1 => @instCountableProd _ _ (instCountableBanditHistory t) inferInstance

/-- Measurable singletons in `SeqBanditHistory A Y t` when `A` and `Y` have measurable
singletons. -/
instance instMeasurableSingletonClassBanditHistory {A : Type u} {Y : Type v}
    [MeasurableSpace A] [MeasurableSpace Y]
    [MeasurableSingletonClass A] [MeasurableSingletonClass Y] :
    ∀ t : ℕ, MeasurableSingletonClass (SeqBanditHistory A Y t)
  | 0 =>
    ⟨fun x ↦ by
      have hx : ({x} : Set (SeqBanditHistory A Y 0)) = Set.univ := by
        ext y
        simp [Subsingleton.elim y x]
      rw [hx]
      exact MeasurableSet.univ⟩
  | t + 1 =>
    have _ := instMeasurableSingletonClassBanditHistory (A := A) (Y := Y) t
    ⟨fun ⟨p, a, y⟩ ↦ by
      have hset : ({(p, (a, y))} : Set (SeqBanditHistory A Y t × (A × Y))) =
          {p} ×ˢ ({a} ×ˢ {y}) := by
        ext ⟨p', a', y'⟩
        simp [Prod.ext_iff]
      rw [hset]
      exact (measurableSet_singleton p).prod
        ((measurableSet_singleton a).prod (measurableSet_singleton y))⟩

/-- Countably generated measurable-space structure on `SeqBanditHistory A Y t` when `A` and `Y` are
countably generated. -/
instance instCountablyGeneratedBanditHistory {A : Type u} {Y : Type v}
    [MeasurableSpace A] [MeasurableSpace Y]
    [MeasurableSpace.CountablyGenerated A] [MeasurableSpace.CountablyGenerated Y] :
    ∀ t : ℕ, MeasurableSpace.CountablyGenerated (SeqBanditHistory A Y t)
  | 0 => inferInstanceAs (MeasurableSpace.CountablyGenerated (ULift Unit))
  | t + 1 =>
    @MeasurableSpace.instCountablyGeneratedProd _ _ _
      (instCountablyGeneratedBanditHistory t) _ inferInstance

/-- Nonemptiness of `SeqBanditHistory A Y t` when `A` and `Y` are nonempty. -/
instance instNonemptyBanditHistory {A : Type u} {Y : Type v}
    [Nonempty A] [Nonempty Y] : ∀ t : ℕ, Nonempty (SeqBanditHistory A Y t)
  | 0 => ⟨⟨()⟩⟩
  | t + 1 => @instNonemptyProd _ _ (instNonemptyBanditHistory t) inferInstance

/-- Prefix projection from a horizon-$T$ bandit history to its initial $t$-round prefix for
$t \le T$. -/
def banditHistoryPrefix {A : Type u} {Y : Type v} (t : ℕ) :
    ∀ {T : ℕ}, t ≤ T → SeqBanditHistory A Y T → SeqBanditHistory A Y t
  | T, hle, h =>
    if hEq : t = T then
      hEq ▸ h
    else
      match T, h with
      | 0, _ => absurd (Nat.le_zero.mp hle) hEq
      | _ + 1, h =>
        banditHistoryPrefix t (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hle hEq)) h.1

/-- Prefix projection to horizon $0$ yields the unique empty history. -/
@[simp, grind =]
theorem banditHistoryPrefix_zero {A : Type u} {Y : Type v} {T : ℕ} (hle : 0 ≤ T)
    (h : SeqBanditHistory A Y T) : banditHistoryPrefix 0 hle h = ⟨()⟩ :=
  Subsingleton.elim _ _

/-- Prefix projection at equal horizons $T \le T$ is the identity map. -/
@[simp, grind =]
theorem banditHistoryPrefix_self {A : Type u} {Y : Type v} {T : ℕ} (hle : T ≤ T)
    (h : SeqBanditHistory A Y T) : banditHistoryPrefix T hle h = h := by
  simp [banditHistoryPrefix]

/-- Prefix projection from $T + 1$ to $t \le T$ factors through dropping the final round. -/
@[simp, grind =]
theorem banditHistoryPrefix_succ_of_le {A : Type u} {Y : Type v} {t T : ℕ}
    (hle : t ≤ T + 1) (ht : t ≤ T) (h : SeqBanditHistory A Y (T + 1)) :
    banditHistoryPrefix t hle h = banditHistoryPrefix t ht h.1 := by
  have hne : t ≠ T + 1 := by omega
  conv_lhs => unfold banditHistoryPrefix
  simp [hne]

/-- Prefix projection from $T + 1$ to $T$ is the first coordinate projection. -/
theorem banditHistoryPrefix_succ_self {A : Type u} {Y : Type v} (T : ℕ) (hle : T ≤ T + 1)
    (h : SeqBanditHistory A Y (T + 1)) : banditHistoryPrefix T hle h = h.1 := by
  rw [banditHistoryPrefix_succ_of_le hle le_rfl, banditHistoryPrefix_self]

/-- Functoriality (transitivity) of `banditHistoryPrefix` across nested horizons $s \le t \le T$. -/
@[simp, grind =]
theorem banditHistoryPrefix_trans {A : Type u} {Y : Type v} {s t T : ℕ}
    (hst : s ≤ t) (htT : t ≤ T) (h : SeqBanditHistory A Y T) :
    banditHistoryPrefix s hst (banditHistoryPrefix t htT h) =
      banditHistoryPrefix s (hst.trans htT) h := by
  induction T with
  | zero =>
    have ht0 : t = 0 := Nat.le_zero.mp htT
    subst ht0
    simp
  | succ T ih =>
    by_cases htEq : t = T + 1
    · subst htEq
      simp
    · have ht : t ≤ T := by omega
      have hs : s ≤ T := hst.trans ht
      rw [banditHistoryPrefix_succ_of_le htT ht,
        banditHistoryPrefix_succ_of_le (hst.trans htT) hs, ih ht]

/-- Measurability of the prefix projection `banditHistoryPrefix`. -/
@[fun_prop]
theorem measurable_banditHistoryPrefix {A : Type u} {Y : Type v}
    [MeasurableSpace A] [MeasurableSpace Y] (t : ℕ) {T : ℕ} (hle : t ≤ T) :
    Measurable (banditHistoryPrefix (A := A) (Y := Y) t hle) := by
  induction T with
  | zero =>
    have ht0 : t = 0 := Nat.le_zero.mp hle
    subst ht0
    have hfun : banditHistoryPrefix (A := A) (Y := Y) 0 hle = id := by
      funext h
      exact banditHistoryPrefix_self hle h
    rw [hfun]
    exact measurable_id
  | succ T ih =>
    by_cases htEq : t = T + 1
    · subst htEq
      have hfun : banditHistoryPrefix (A := A) (Y := Y) (T + 1) hle = id := by
        funext h
        exact banditHistoryPrefix_self hle h
      rw [hfun]
      exact measurable_id
    · have ht : t ≤ T := by omega
      have hfun : banditHistoryPrefix (A := A) (Y := Y) t hle =
          fun h : SeqBanditHistory A Y (T + 1) ↦ banditHistoryPrefix t ht h.1 := by
        funext h
        exact banditHistoryPrefix_succ_of_le hle ht h
      rw [hfun]
      exact (ih ht).comp measurable_fst

/-- Action selected at round $i \in \{0, \dots, T - 1\}$ in a horizon-$T$ bandit history. -/
def banditHistoryAction {A : Type u} {Y : Type v} :
    ∀ {T : ℕ}, Fin T → SeqBanditHistory A Y T → A
  | 0, i, _ => i.elim0
  | _ + 1, i, h => Fin.lastCases h.2.1 (fun j ↦ banditHistoryAction j h.1) i

/-- Action at the final round `Fin.last T` of a horizon-$(T + 1)$ history. -/
@[simp, grind =]
theorem banditHistoryAction_last {A : Type u} {Y : Type v} {T : ℕ}
    (h : SeqBanditHistory A Y (T + 1)) : banditHistoryAction (Fin.last T) h = h.2.1 := by
  simp [banditHistoryAction]

/-- Action at an earlier round `i.castSucc` of a horizon-$(T + 1)$ history. -/
@[simp, grind =]
theorem banditHistoryAction_castSucc {A : Type u} {Y : Type v} {T : ℕ} (i : Fin T)
    (h : SeqBanditHistory A Y (T + 1)) :
    banditHistoryAction i.castSucc h = banditHistoryAction i h.1 := by
  simp [banditHistoryAction]

/-- Compatibility of `banditHistoryAction` with prefix projections `banditHistoryPrefix`. -/
theorem banditHistoryAction_prefix {A : Type u} {Y : Type v} {t T : ℕ} (hle : t ≤ T)
    (i : Fin t) (h : SeqBanditHistory A Y T) :
    banditHistoryAction (Fin.castLE hle i) h =
      banditHistoryAction i (banditHistoryPrefix t hle h) := by
  induction T with
  | zero =>
    have ht0 : t = 0 := Nat.le_zero.mp hle
    subst ht0
    exact i.elim0
  | succ T ih =>
    by_cases htEq : t = T + 1
    · subst htEq
      simp
    · have ht : t ≤ T := by omega
      have hcast : Fin.castLE hle i = (Fin.castLE ht i).castSucc := rfl
      rw [hcast, banditHistoryAction_castSucc, banditHistoryPrefix_succ_of_le hle ht, ih ht]

/-- Measurability of roundwise action extraction `banditHistoryAction`. -/
@[fun_prop]
theorem measurable_banditHistoryAction {A : Type u} {Y : Type v}
    [MeasurableSpace A] [MeasurableSpace Y] {T : ℕ} (i : Fin T) :
    Measurable (banditHistoryAction (A := A) (Y := Y) i) := by
  induction T with
  | zero => exact i.elim0
  | succ T ih =>
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · have hfun : banditHistoryAction (A := A) (Y := Y) (Fin.last T) =
          fun h : SeqBanditHistory A Y (T + 1) ↦ h.2.1 := by
        funext h
        exact banditHistoryAction_last h
      rw [hfun]
      exact measurable_fst.comp measurable_snd
    · have hfun : banditHistoryAction (A := A) (Y := Y) j.castSucc =
          fun h : SeqBanditHistory A Y (T + 1) ↦ banditHistoryAction j h.1 := by
        funext h
        exact banditHistoryAction_castSucc j h
      rw [hfun]
      exact (ih j).comp measurable_fst

/-- Reward observed at round $i \in \{0, \dots, T - 1\}$ in a horizon-$T$ bandit history. -/
def banditHistoryReward {A : Type u} {Y : Type v} :
    ∀ {T : ℕ}, Fin T → SeqBanditHistory A Y T → Y
  | 0, i, _ => i.elim0
  | _ + 1, i, h => Fin.lastCases h.2.2 (fun j ↦ banditHistoryReward j h.1) i

/-- Reward at the final round `Fin.last T` of a horizon-$(T + 1)$ history. -/
@[simp, grind =]
theorem banditHistoryReward_last {A : Type u} {Y : Type v} {T : ℕ}
    (h : SeqBanditHistory A Y (T + 1)) : banditHistoryReward (Fin.last T) h = h.2.2 := by
  simp [banditHistoryReward]

/-- Reward at an earlier round `i.castSucc` of a horizon-$(T + 1)$ history. -/
@[simp, grind =]
theorem banditHistoryReward_castSucc {A : Type u} {Y : Type v} {T : ℕ} (i : Fin T)
    (h : SeqBanditHistory A Y (T + 1)) :
    banditHistoryReward i.castSucc h = banditHistoryReward i h.1 := by
  simp [banditHistoryReward]

/-- Compatibility of `banditHistoryReward` with prefix projections `banditHistoryPrefix`. -/
theorem banditHistoryReward_prefix {A : Type u} {Y : Type v} {t T : ℕ} (hle : t ≤ T)
    (i : Fin t) (h : SeqBanditHistory A Y T) :
    banditHistoryReward (Fin.castLE hle i) h =
      banditHistoryReward i (banditHistoryPrefix t hle h) := by
  induction T with
  | zero =>
    have ht0 : t = 0 := Nat.le_zero.mp hle
    subst ht0
    exact i.elim0
  | succ T ih =>
    by_cases htEq : t = T + 1
    · subst htEq
      simp
    · have ht : t ≤ T := by omega
      have hcast : Fin.castLE hle i = (Fin.castLE ht i).castSucc := rfl
      rw [hcast, banditHistoryReward_castSucc, banditHistoryPrefix_succ_of_le hle ht, ih ht]

/-- Measurability of roundwise reward extraction `banditHistoryReward`. -/
@[fun_prop]
theorem measurable_banditHistoryReward {A : Type u} {Y : Type v}
    [MeasurableSpace A] [MeasurableSpace Y] {T : ℕ} (i : Fin T) :
    Measurable (banditHistoryReward (A := A) (Y := Y) i) := by
  induction T with
  | zero => exact i.elim0
  | succ T ih =>
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · have hfun : banditHistoryReward (A := A) (Y := Y) (Fin.last T) =
          fun h : SeqBanditHistory A Y (T + 1) ↦ h.2.2 := by
        funext h
        exact banditHistoryReward_last h
      rw [hfun]
      exact measurable_snd.comp measurable_snd
    · have hfun : banditHistoryReward (A := A) (Y := Y) j.castSucc =
          fun h : SeqBanditHistory A Y (T + 1) ↦ banditHistoryReward j h.1 := by
        funext h
        exact banditHistoryReward_castSucc j h
      rw [hfun]
      exact (ih j).comp measurable_fst

/-- Empirical number of times action $a \in A$ is selected across the $T$ rounds of a bandit
history $h \in (A \times Y)^T$. -/
def banditHistoryPullCount {A : Type u} {Y : Type v} [DecidableEq A] {T : ℕ} (a : A)
    (h : SeqBanditHistory A Y T) : ℕ :=
  (Finset.univ.filter fun i : Fin T ↦ banditHistoryAction i h = a).card

/-- Definitional equality for `ProbabilityTheory.banditHistoryPullCount`. -/
theorem banditHistoryPullCount_def {A : Type u} {Y : Type v} [DecidableEq A] {T : ℕ} (a : A)
    (h : SeqBanditHistory A Y T) :
    banditHistoryPullCount a h =
      (Finset.univ.filter fun i : Fin T ↦ banditHistoryAction i h = a).card := by
  rfl

/-- At horizon $0$, every action has pull count $0$. -/
@[simp, grind =]
theorem banditHistoryPullCount_zero {A : Type u} {Y : Type v} [DecidableEq A] (a : A)
    (h : SeqBanditHistory A Y 0) : banditHistoryPullCount a h = 0 := by
  simp [banditHistoryPullCount]

/-- Indicator-sum representation of `banditHistoryPullCount` over rounds $i \in \mathrm{Fin}\,T$. -/
theorem banditHistoryPullCount_eq_sum_ite {A : Type u} {Y : Type v} [DecidableEq A] {T : ℕ}
    (a : A) (h : SeqBanditHistory A Y T) :
    banditHistoryPullCount a h = ∑ i : Fin T, if banditHistoryAction i h = a then 1 else 0 := by
  rw [banditHistoryPullCount_def, Finset.card_filter]

/-- One-step recursion for `banditHistoryPullCount` at horizon $T + 1$. -/
theorem banditHistoryPullCount_succ {A : Type u} {Y : Type v} [DecidableEq A] {T : ℕ} (a : A)
    (h : SeqBanditHistory A Y (T + 1)) :
    banditHistoryPullCount a h = banditHistoryPullCount a h.1 + if h.2.1 = a then 1 else 0 := by
  rw [banditHistoryPullCount_eq_sum_ite, Fin.sum_univ_castSucc]
  simp [← banditHistoryPullCount_def]

/-- Total pull counts across a finite action space $A$ sum identically to the horizon $T$. -/
theorem sum_banditHistoryPullCount {A : Type u} {Y : Type v} [Fintype A] [DecidableEq A] (T : ℕ)
    (h : SeqBanditHistory A Y T) : ∑ a : A, banditHistoryPullCount a h = T := by
  simp_rw [banditHistoryPullCount_eq_sum_ite]
  rw [Finset.sum_comm]
  simp

/-- The pull count of any action over horizon $T$ is at most $T$. -/
theorem banditHistoryPullCount_le {A : Type u} {Y : Type v} [DecidableEq A] {T : ℕ} (a : A)
    (h : SeqBanditHistory A Y T) : banditHistoryPullCount a h ≤ T :=
  (Finset.card_le_univ _).trans_eq (Fintype.card_fin T)

/-- Measurability of `banditHistoryPullCount` when singletons in $A$ are measurable. -/
@[fun_prop]
theorem measurable_banditHistoryPullCount {A : Type u} {Y : Type v}
    [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace Y] [DecidableEq A]
    {T : ℕ} (a : A) : Measurable (banditHistoryPullCount (Y := Y) (T := T) a) := by
  induction T with
  | zero =>
    have hfun : banditHistoryPullCount (Y := Y) (T := 0) a = fun _ ↦ 0 := by
      funext h
      exact banditHistoryPullCount_zero a h
    rw [hfun]
    exact measurable_const
  | succ T ih =>
    have hfun : banditHistoryPullCount (Y := Y) (T := T + 1) a =
        fun h : SeqBanditHistory A Y (T + 1) ↦
          banditHistoryPullCount a h.1 + if h.2.1 = a then 1 else 0 := by
      funext h
      exact banditHistoryPullCount_succ a h
    rw [hfun]
    have hite : Measurable fun h : SeqBanditHistory A Y (T + 1) ↦
        if h.2.1 = a then (1 : ℕ) else 0 := by
      refine Measurable.ite ?_ measurable_const measurable_const
      exact (measurableSet_singleton a).preimage (measurable_fst.comp measurable_snd)
    exact (ih.comp measurable_fst).add hite

/-- Real-valued pull counts `ω ↦ (banditHistoryPullCount a ω : ℝ)` are Bochner integrable with
respect to every finite measure on `SeqBanditHistory A Y T`. -/
theorem integrable_banditHistoryPullCount {A : Type u} {Y : Type v}
    [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace Y] [DecidableEq A]
    {T : ℕ} (a : A) (μ : Measure (SeqBanditHistory A Y T)) [IsFiniteMeasure μ] :
    Integrable (fun ω ↦ (banditHistoryPullCount a ω : ℝ)) μ := by
  have hm : Measurable fun ω : SeqBanditHistory A Y T ↦ (banditHistoryPullCount a ω : ℝ) :=
    measurable_from_top.comp (measurable_banditHistoryPullCount a)
  refine Integrable.of_bound hm.aestronglyMeasurable (T : ℝ) ?_
  exact Filter.Eventually.of_forall fun ω ↦ by
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast banditHistoryPullCount_le a ω

end History

/-! ### Bandit Policy--Environment Step Kernel and Finite-Horizon Trajectory Law -/

section Trajectory

variable {A : Type u} {Y : Type v} [MeasurableSpace A] [MeasurableSpace Y]

/-- One-step bandit interaction kernel mapping a round-$t$ history $h_t$ to the joint law
$(\pi_t(h_t)) \otimes_{\mathrm{m}} \nu$ of the next action--reward pair $(A_t, Y_t)$. -/
noncomputable def seqBanditStepKernel {t : ℕ}
    (π_t : Kernel (SeqBanditHistory A Y t) A) (ν : Kernel A Y) :
    Kernel (SeqBanditHistory A Y t) (A × Y) :=
  π_t ⊗ₖ ν.prodMkLeft (SeqBanditHistory A Y t)

/-- Definitional equality for `ProbabilityTheory.seqBanditStepKernel`. -/
theorem seqBanditStepKernel_def {t : ℕ}
    (π_t : Kernel (SeqBanditHistory A Y t) A) (ν : Kernel A Y) :
    seqBanditStepKernel π_t ν = π_t ⊗ₖ ν.prodMkLeft (SeqBanditHistory A Y t) := by
  rfl

/-- S-finiteness of `seqBanditStepKernel`. -/
instance instIsSFiniteKernelSeqBanditStepKernel {t : ℕ}
    (π_t : Kernel (SeqBanditHistory A Y t) A) (ν : Kernel A Y) :
    IsSFiniteKernel (seqBanditStepKernel π_t ν) :=
  inferInstanceAs (IsSFiniteKernel (π_t ⊗ₖ ν.prodMkLeft (SeqBanditHistory A Y t)))

/-- Finiteness of `seqBanditStepKernel` for finite policy and environment kernels. -/
instance instIsFiniteKernelSeqBanditStepKernel {t : ℕ}
    (π_t : Kernel (SeqBanditHistory A Y t) A) (ν : Kernel A Y)
    [IsFiniteKernel π_t] [IsFiniteKernel ν] :
    IsFiniteKernel (seqBanditStepKernel π_t ν) :=
  inferInstanceAs (IsFiniteKernel (π_t ⊗ₖ ν.prodMkLeft (SeqBanditHistory A Y t)))

/-- Markov property of `seqBanditStepKernel` when both policy and environment kernels are
Markov. -/
instance instIsMarkovKernelSeqBanditStepKernel {t : ℕ}
    (π_t : Kernel (SeqBanditHistory A Y t) A) (ν : Kernel A Y)
    [IsMarkovKernel π_t] [IsMarkovKernel ν] :
    IsMarkovKernel (seqBanditStepKernel π_t ν) :=
  inferInstanceAs (IsMarkovKernel (π_t ⊗ₖ ν.prodMkLeft (SeqBanditHistory A Y t)))

/-- Evaluation of `seqBanditStepKernel` at history $h$ as the measure--kernel composition-product
$(\pi_t h) \otimes_{\mathrm{m}} \nu$. -/
@[simp]
theorem seqBanditStepKernel_apply {t : ℕ}
    (π_t : Kernel (SeqBanditHistory A Y t) A) (ν : Kernel A Y)
    [IsSFiniteKernel π_t] [IsSFiniteKernel ν] (h : SeqBanditHistory A Y t) :
    seqBanditStepKernel π_t ν h = (π_t h) ⊗ₘ ν := by
  rw [seqBanditStepKernel_def, Kernel.compProd_apply_eq_compProd_sectR]
  have hsect : Kernel.sectR (ν.prodMkLeft (SeqBanditHistory A Y t)) h = ν := by
    ext a s hs
    simp
  rw [hsect]

/-- Finite-horizon trajectory measure induced on `SeqBanditHistory A Y t` by a sequential bandit
policy $\pi = (\pi_s)_{s \in \mathbb{N}}$ interacting with stationary reward environment $\nu$. -/
noncomputable def banditTrajMeasure
    (π : ∀ t : ℕ, Kernel (SeqBanditHistory A Y t) A) (ν : Kernel A Y) :
    ∀ t : ℕ, Measure (SeqBanditHistory A Y t)
  | 0 => Measure.dirac ⟨()⟩
  | t + 1 => banditTrajMeasure π ν t ⊗ₘ seqBanditStepKernel (π t) ν

/-- At horizon $0$, `banditTrajMeasure` is the Dirac point mass at the empty history. -/
@[simp, grind =]
theorem banditTrajMeasure_zero
    (π : ∀ t : ℕ, Kernel (SeqBanditHistory A Y t) A) (ν : Kernel A Y) :
    banditTrajMeasure π ν 0 = Measure.dirac ⟨()⟩ := by
  rfl

/-- One-step recursion for `banditTrajMeasure` via `seqBanditStepKernel`. -/
@[simp, grind =]
theorem banditTrajMeasure_succ
    (π : ∀ t : ℕ, Kernel (SeqBanditHistory A Y t) A) (ν : Kernel A Y) (t : ℕ) :
    banditTrajMeasure π ν (t + 1) = banditTrajMeasure π ν t ⊗ₘ seqBanditStepKernel (π t) ν := by
  rfl

/-- When each policy kernel $\pi_s$ and the environment kernel $\nu$ are Markov kernels, the
induced finite-horizon trajectory measure `banditTrajMeasure π ν t` is a probability measure. -/
instance instIsProbabilityMeasureBanditTrajMeasure
    (π : ∀ t : ℕ, Kernel (SeqBanditHistory A Y t) A) (ν : Kernel A Y)
    [∀ t, IsMarkovKernel (π t)] [IsMarkovKernel ν] :
    ∀ t : ℕ, IsProbabilityMeasure (banditTrajMeasure π ν t)
  | 0 => by
    rw [banditTrajMeasure_zero]
    infer_instance
  | t + 1 => by
    have _ := instIsProbabilityMeasureBanditTrajMeasure π ν t
    rw [banditTrajMeasure_succ]
    infer_instance

/-- First-marginal consistency of `banditTrajMeasure` from horizon $t + 1$ to horizon $t$. -/
theorem fst_banditTrajMeasure_succ
    (π : ∀ t : ℕ, Kernel (SeqBanditHistory A Y t) A) (ν : Kernel A Y)
    [∀ t, IsMarkovKernel (π t)] [IsMarkovKernel ν] (t : ℕ) :
    (banditTrajMeasure π ν (t + 1)).fst = banditTrajMeasure π ν t := by
  rw [banditTrajMeasure_succ, Measure.fst_compProd]

private lemma map_fst_compProd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [SFinite μ] (κ : Kernel α β) [IsMarkovKernel κ] :
    (μ ⊗ₘ κ).map Prod.fst = μ := by
  ext s hs
  rw [Measure.map_apply measurable_fst hs]
  have hpre : Prod.fst ⁻¹' s = s ×ˢ (Set.univ : Set β) := by ext p; simp
  rw [hpre, Measure.compProd_apply_prod hs MeasurableSet.univ]
  simp

/-- Projecting the horizon-$T$ bandit trajectory measure to its initial $t$ rounds ($t \le T$)
recovers the horizon-$t$ trajectory measure (Ionescu-Tulcea prefix consistency). -/
theorem map_banditHistoryPrefix_banditTrajMeasure
    (π : ∀ t : ℕ, Kernel (SeqBanditHistory A Y t) A) (ν : Kernel A Y)
    [∀ t, IsMarkovKernel (π t)] [IsMarkovKernel ν]
    {t T : ℕ} (hle : t ≤ T) :
    (banditTrajMeasure π ν T).map (banditHistoryPrefix t hle) = banditTrajMeasure π ν t := by
  induction T with
  | zero =>
    have ht0 : t = 0 := Nat.le_zero.mp hle
    subst ht0
    have hfun : banditHistoryPrefix (A := A) (Y := Y) 0 hle = id := by
      funext h
      exact banditHistoryPrefix_self hle h
    rw [hfun, Measure.map_id]
  | succ T ih =>
    by_cases htEq : t = T + 1
    · subst htEq
      have hfun : banditHistoryPrefix (A := A) (Y := Y) (T + 1) hle = id := by
        funext h
        exact banditHistoryPrefix_self hle h
      rw [hfun, Measure.map_id]
    · have ht : t ≤ T := by omega
      have hcomp : banditHistoryPrefix (A := A) (Y := Y) t hle =
          (banditHistoryPrefix t ht) ∘ Prod.fst := by
        funext h
        exact banditHistoryPrefix_succ_of_le hle ht h
      rw [hcomp, ← Measure.map_map (measurable_banditHistoryPrefix t ht) measurable_fst,
        banditTrajMeasure_succ, map_fst_compProd, ih ht]

end Trajectory

/-! ### Sequential Bandit KL Divergence Decomposition -/

section DivergenceDecomposition

/-- Relative entropy between two one-step bandit kernels sharing the same policy kernel $\pi_t$ at
history $h$ reduces to the $\pi_t(h)$-average of arm relative entropies. -/
theorem klDiv_seqBanditStepKernel {A : Type u} {Y : Type v}
    [MeasurableSpace A] [MeasurableSpace Y] [MeasurableSpace.CountableOrCountablyGenerated A Y]
    {t : ℕ} (π_t : Kernel (SeqBanditHistory A Y t) A) (ν₁ ν₂ : Kernel A Y)
    [IsFiniteKernel π_t] [IsFiniteKernel ν₁] [IsFiniteKernel ν₂] (h : SeqBanditHistory A Y t) :
    klDiv (seqBanditStepKernel π_t ν₁ h) (seqBanditStepKernel π_t ν₂ h) =
      ∫⁻ a, klDiv (ν₁ a) (ν₂ a) ∂(π_t h) := by
  rw [seqBanditStepKernel_apply, seqBanditStepKernel_apply, TauCeti.klDiv_compProd_right]

/-- At horizon $0$, any two bandit trajectory laws agree on the empty history and have zero
relative entropy. -/
theorem klDiv_banditTrajMeasure_zero {A : Type u} {Y : Type v}
    [MeasurableSpace A] [MeasurableSpace Y]
    (π : ∀ t : ℕ, Kernel (SeqBanditHistory A Y t) A) (ν₁ ν₂ : Kernel A Y) :
    klDiv (banditTrajMeasure π ν₁ 0) (banditTrajMeasure π ν₂ 0) = 0 := by
  rw [banditTrajMeasure_zero, banditTrajMeasure_zero]
  let μ₀ : Measure (ULift.{max u v, 0} Unit) := Measure.dirac ⟨()⟩
  exact klDiv_self μ₀

/-- One-step relative-entropy chain rule for sequential bandit trajectory laws under a shared
Markov policy $\pi$ and two Markov reward environments $\nu_1, \nu_2$. -/
theorem klDiv_banditTrajMeasure_succ {A : Type u} {Y : Type v}
    [MeasurableSpace A] [MeasurableSpace Y]
    [MeasurableSpace.CountablyGenerated A] [MeasurableSpace.CountablyGenerated Y]
    (π : ∀ t : ℕ, Kernel (SeqBanditHistory A Y t) A) (ν₁ ν₂ : Kernel A Y)
    [∀ t, IsMarkovKernel (π t)] [IsMarkovKernel ν₁] [IsMarkovKernel ν₂] (t : ℕ) :
    klDiv (banditTrajMeasure π ν₁ (t + 1)) (banditTrajMeasure π ν₂ (t + 1)) =
      klDiv (banditTrajMeasure π ν₁ t) (banditTrajMeasure π ν₂ t) +
        ∫⁻ h, (∫⁻ a, klDiv (ν₁ a) (ν₂ a) ∂(π t h)) ∂(banditTrajMeasure π ν₁ t) := by
  rw [banditTrajMeasure_succ, banditTrajMeasure_succ, TauCeti.klDiv_compProd_eq_add_lintegral]
  simp_rw [klDiv_seqBanditStepKernel]

/-- Roundwise KL divergence decomposition on general countably generated action and reward spaces:
the trajectory relative entropy over $T$ rounds equals the sum over rounds $i \in \mathrm{Fin}\,T$
of the expected relative entropy of the arm selected at round $i$. -/
theorem klDiv_banditTrajMeasure_eq_sum_rounds {A : Type u} {Y : Type v}
    [MeasurableSpace A] [MeasurableSpace Y]
    [MeasurableSpace.CountablyGenerated A] [MeasurableSpace.CountablyGenerated Y]
    (π : ∀ t : ℕ, Kernel (SeqBanditHistory A Y t) A) (ν₁ ν₂ : Kernel A Y)
    [∀ t, IsMarkovKernel (π t)] [IsMarkovKernel ν₁] [IsMarkovKernel ν₂] (T : ℕ) :
    klDiv (banditTrajMeasure π ν₁ T) (banditTrajMeasure π ν₂ T) =
      ∑ i : Fin T, ∫⁻ ω, klDiv (ν₁ (banditHistoryAction i ω)) (ν₂ (banditHistoryAction i ω))
        ∂(banditTrajMeasure π ν₁ T) := by
  have hm_kl : Measurable fun a : A ↦ klDiv (ν₁ a) (ν₂ a) := Kernel.measurable_klDiv ν₁ ν₂
  induction T with
  | zero => simp
  | succ t ih =>
    rw [klDiv_banditTrajMeasure_succ, ih, Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp_rw [banditHistoryAction_castSucc, banditTrajMeasure_succ]
      have hm_j : Measurable fun ω : SeqBanditHistory A Y t × (A × Y) ↦
          klDiv (ν₁ (banditHistoryAction j ω.1)) (ν₂ (banditHistoryAction j ω.1)) :=
        (hm_kl.comp (measurable_banditHistoryAction j)).comp measurable_fst
      rw [Measure.lintegral_compProd hm_j]
      refine lintegral_congr fun h ↦ ?_
      simp
    · simp_rw [banditHistoryAction_last, banditTrajMeasure_succ]
      have hm_prod : Measurable fun ω : SeqBanditHistory A Y t × (A × Y) ↦
          klDiv (ν₁ ω.2.1) (ν₂ ω.2.1) :=
        hm_kl.comp (measurable_fst.comp measurable_snd)
      rw [Measure.lintegral_compProd hm_prod]
      refine lintegral_congr fun h ↦ ?_
      dsimp only
      rw [seqBanditStepKernel_apply,
        Measure.lintegral_compProd (f := fun b : A × Y ↦ klDiv (ν₁ b.1) (ν₂ b.1))
          (hm_kl.comp measurable_fst)]
      simp

/-- Pull-count KL divergence decomposition on finite action spaces (Lattimore--Szepesvári
divergence decomposition): in $\mathbb{R}_{\ge 0}^\infty$, the $T$-round trajectory relative entropy
equals $\sum_{a \in A} \mathbb{E}_{\pi,\nu_1}[N_a(T)] \, \mathrm{KL}(\nu_1(a) \Vert \nu_2(a))$
without finiteness assumptions on arm divergences. -/
theorem klDiv_banditTrajMeasure_eq_sum_lintegral {A : Type u} {Y : Type v}
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [DecidableEq A]
    [MeasurableSpace Y] [MeasurableSpace.CountablyGenerated Y]
    (π : ∀ t : ℕ, Kernel (SeqBanditHistory A Y t) A) (ν₁ ν₂ : Kernel A Y)
    [∀ t, IsMarkovKernel (π t)] [IsMarkovKernel ν₁] [IsMarkovKernel ν₂] (T : ℕ) :
    klDiv (banditTrajMeasure π ν₁ T) (banditTrajMeasure π ν₂ T) =
      ∑ a : A, (∫⁻ ω, (banditHistoryPullCount a ω : ℝ≥0∞) ∂(banditTrajMeasure π ν₁ T)) *
        klDiv (ν₁ a) (ν₂ a) := by
  have hm_ind : ∀ (i : Fin T) (a : A),
      Measurable fun ω : SeqBanditHistory A Y T ↦
        if banditHistoryAction i ω = a then (1 : ℝ≥0∞) else 0 := fun i a ↦
    Measurable.ite ((measurableSet_singleton a).preimage (measurable_banditHistoryAction i))
      measurable_const measurable_const
  have hpoint : ∀ (i : Fin T) (ω : SeqBanditHistory A Y T),
      klDiv (ν₁ (banditHistoryAction i ω)) (ν₂ (banditHistoryAction i ω)) =
        ∑ a : A, (if banditHistoryAction i ω = a then (1 : ℝ≥0∞) else 0) *
          klDiv (ν₁ a) (ν₂ a) := fun i ω ↦ by
    simp
  rw [klDiv_banditTrajMeasure_eq_sum_rounds]
  simp_rw [hpoint]
  have hsum_i : ∀ i : Fin T,
      (∫⁻ ω, ∑ a : A, (if banditHistoryAction i ω = a then (1 : ℝ≥0∞) else 0) *
          klDiv (ν₁ a) (ν₂ a) ∂(banditTrajMeasure π ν₁ T)) =
        ∑ a : A, (∫⁻ ω, (if banditHistoryAction i ω = a then (1 : ℝ≥0∞) else 0)
          ∂(banditTrajMeasure π ν₁ T)) * klDiv (ν₁ a) (ν₂ a) := fun i ↦ by
    rw [lintegral_finsetSum _ fun a _ ↦ (hm_ind i a).mul_const _]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    exact lintegral_mul_const (klDiv (ν₁ a) (ν₂ a)) (hm_ind i a)
  simp_rw [hsum_i]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.sum_mul]
  congr 1
  rw [← lintegral_finsetSum _ fun i _ ↦ hm_ind i a]
  refine lintegral_congr fun ω ↦ ?_
  rw [banditHistoryPullCount_eq_sum_ite, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hp : banditHistoryAction i ω = a
  · simp only [hp, ↓reduceIte, Nat.cast_one]
  · simp only [hp, ↓reduceIte, Nat.cast_zero]

/-- Real-valued Bochner-expectation form of the sequential bandit KL divergence decomposition when
each arm divergence $\mathrm{KL}(\nu_1(a) \Vert \nu_2(a))$ is finite. -/
theorem toReal_klDiv_banditTrajMeasure_eq_sum_integral {A : Type u} {Y : Type v}
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [DecidableEq A]
    [MeasurableSpace Y] [MeasurableSpace.CountablyGenerated Y]
    (π : ∀ t : ℕ, Kernel (SeqBanditHistory A Y t) A) (ν₁ ν₂ : Kernel A Y)
    [∀ t, IsMarkovKernel (π t)] [IsMarkovKernel ν₁] [IsMarkovKernel ν₂] (T : ℕ)
    (hfin : ∀ a : A, klDiv (ν₁ a) (ν₂ a) ≠ ∞) :
    (klDiv (banditTrajMeasure π ν₁ T) (banditTrajMeasure π ν₂ T)).toReal =
      ∑ a : A, (∫ ω, (banditHistoryPullCount a ω : ℝ) ∂(banditTrajMeasure π ν₁ T)) *
        (klDiv (ν₁ a) (ν₂ a)).toReal := by
  let μ := banditTrajMeasure π ν₁ T
  have hpull_ne_top :
      ∀ a : A, (∫⁻ ω, (banditHistoryPullCount a ω : ℝ≥0∞) ∂μ) ≠ ∞ := fun a ↦ by
    have hle : (∫⁻ ω, (banditHistoryPullCount a ω : ℝ≥0∞) ∂μ) ≤ ∫⁻ _, (T : ℝ≥0∞) ∂μ :=
      lintegral_mono fun ω ↦ Nat.cast_le.mpr (banditHistoryPullCount_le a ω)
    refine ne_top_of_le_ne_top ?_ hle
    simp [μ]
  rw [klDiv_banditTrajMeasure_eq_sum_lintegral,
    ENNReal.toReal_sum fun a _ ↦ ENNReal.mul_ne_top (hpull_ne_top a) (hfin a)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [ENNReal.toReal_mul]
  congr 1
  have hm : Measurable fun ω : SeqBanditHistory A Y T ↦ (banditHistoryPullCount a ω : ℝ) :=
    measurable_from_top.comp (measurable_banditHistoryPullCount a)
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun ω ↦ Nat.cast_nonneg _) hm.aestronglyMeasurable]
  simp_rw [ENNReal.ofReal_natCast]
  rfl

/-- Uniform $\mathbb{R}_{\ge 0}^\infty$ trajectory KL divergence bound on general (possibly
infinite or continuous) countably generated action spaces: if every arm divergence is at most $B$,
then the $T$-round trajectory KL divergence is at most $T \cdot B$. -/
theorem klDiv_banditTrajMeasure_le_mul {A : Type u} {Y : Type v}
    [MeasurableSpace A] [MeasurableSpace Y]
    [MeasurableSpace.CountablyGenerated A] [MeasurableSpace.CountablyGenerated Y]
    (π : ∀ t : ℕ, Kernel (SeqBanditHistory A Y t) A) (ν₁ ν₂ : Kernel A Y)
    [∀ t, IsMarkovKernel (π t)] [IsMarkovKernel ν₁] [IsMarkovKernel ν₂] (T : ℕ)
    {B : ℝ≥0∞} (hB : ∀ a : A, klDiv (ν₁ a) (ν₂ a) ≤ B) :
    klDiv (banditTrajMeasure π ν₁ T) (banditTrajMeasure π ν₂ T) ≤ (T : ℝ≥0∞) * B := by
  rw [klDiv_banditTrajMeasure_eq_sum_rounds]
  calc ∑ i : Fin T, ∫⁻ ω, klDiv (ν₁ (banditHistoryAction i ω)) (ν₂ (banditHistoryAction i ω))
        ∂(banditTrajMeasure π ν₁ T)
    _ ≤ ∑ _i : Fin T, ∫⁻ _ω, B ∂(banditTrajMeasure π ν₁ T) :=
      Finset.sum_le_sum fun i _ ↦ lintegral_mono fun ω ↦ hB (banditHistoryAction i ω)
    _ = (T : ℝ≥0∞) * B := by simp

/-- Finiteness of the $T$-round bandit trajectory KL divergence under a finite uniform bound on
arm divergences. -/
theorem klDiv_banditTrajMeasure_ne_top {A : Type u} {Y : Type v}
    [MeasurableSpace A] [MeasurableSpace Y]
    [MeasurableSpace.CountablyGenerated A] [MeasurableSpace.CountablyGenerated Y]
    (π : ∀ t : ℕ, Kernel (SeqBanditHistory A Y t) A) (ν₁ ν₂ : Kernel A Y)
    [∀ t, IsMarkovKernel (π t)] [IsMarkovKernel ν₁] [IsMarkovKernel ν₂] (T : ℕ)
    {B : ℝ≥0∞} (hB : ∀ a : A, klDiv (ν₁ a) (ν₂ a) ≤ B) (hB_top : B ≠ ∞) :
    klDiv (banditTrajMeasure π ν₁ T) (banditTrajMeasure π ν₂ T) ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top T) hB_top)
    (klDiv_banditTrajMeasure_le_mul π ν₁ ν₂ T hB)

/-- Real-valued uniform trajectory KL divergence bound: if every arm divergence satisfies
$\mathrm{KL}(\nu_1(a) \Vert \nu_2(a)) \le \mathrm{ofReal}(C)$ with $0 \le C$, then the real-valued
$T$-round trajectory KL divergence is at most $T \cdot C$. -/
theorem toReal_klDiv_banditTrajMeasure_le_mul {A : Type u} {Y : Type v}
    [MeasurableSpace A] [MeasurableSpace Y]
    [MeasurableSpace.CountablyGenerated A] [MeasurableSpace.CountablyGenerated Y]
    (π : ∀ t : ℕ, Kernel (SeqBanditHistory A Y t) A) (ν₁ ν₂ : Kernel A Y)
    [∀ t, IsMarkovKernel (π t)] [IsMarkovKernel ν₁] [IsMarkovKernel ν₂] (T : ℕ)
    {C : ℝ} (hC : 0 ≤ C) (hB : ∀ a : A, klDiv (ν₁ a) (ν₂ a) ≤ ENNReal.ofReal C) :
    (klDiv (banditTrajMeasure π ν₁ T) (banditTrajMeasure π ν₂ T)).toReal ≤ (T : ℝ) * C := by
  have hle := klDiv_banditTrajMeasure_le_mul π ν₁ ν₂ T hB
  have htop : (T : ℝ≥0∞) * ENNReal.ofReal C ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top T) ENNReal.ofReal_ne_top
  calc (klDiv (banditTrajMeasure π ν₁ T) (banditTrajMeasure π ν₂ T)).toReal
    _ ≤ ((T : ℝ≥0∞) * ENNReal.ofReal C).toReal := ENNReal.toReal_mono htop hle
    _ = (T : ℝ) * C := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hC]

/-- Exact sharpness of `klDiv_banditTrajMeasure_le_mul`: the deterministic constant policy that
selects arm $a_0 \in A$ at every round achieves trajectory relative entropy equal to
$T \cdot \mathrm{KL}(\nu_1(a_0) \Vert \nu_2(a_0))$. -/
theorem klDiv_banditTrajMeasure_const_dirac {A : Type u} {Y : Type v}
    [MeasurableSpace A] [MeasurableSpace Y]
    [MeasurableSpace.CountablyGenerated A] [MeasurableSpace.CountablyGenerated Y]
    (a₀ : A) (ν₁ ν₂ : Kernel A Y) [IsMarkovKernel ν₁] [IsMarkovKernel ν₂] (T : ℕ) :
    klDiv
      (banditTrajMeasure (fun t ↦ Kernel.const (SeqBanditHistory A Y t) (Measure.dirac a₀)) ν₁ T)
      (banditTrajMeasure (fun t ↦ Kernel.const (SeqBanditHistory A Y t) (Measure.dirac a₀)) ν₂ T) =
      (T : ℝ≥0∞) * klDiv (ν₁ a₀) (ν₂ a₀) := by
  let π₀ : ∀ t : ℕ, Kernel (SeqBanditHistory A Y t) A :=
    fun t ↦ Kernel.const (SeqBanditHistory A Y t) (Measure.dirac a₀)
  change klDiv (banditTrajMeasure π₀ ν₁ T) (banditTrajMeasure π₀ ν₂ T) =
    (T : ℝ≥0∞) * klDiv (ν₁ a₀) (ν₂ a₀)
  have hm_kl : Measurable fun a : A ↦ klDiv (ν₁ a) (ν₂ a) := Kernel.measurable_klDiv ν₁ ν₂
  induction T with
  | zero => simp [π₀]
  | succ t ih =>
    rw [klDiv_banditTrajMeasure_succ, ih]
    have hstep : (∫⁻ h, (∫⁻ a, klDiv (ν₁ a) (ν₂ a) ∂(π₀ t h)) ∂(banditTrajMeasure π₀ ν₁ t)) =
        klDiv (ν₁ a₀) (ν₂ a₀) := by
      have hinner : ∀ h : SeqBanditHistory A Y t,
          (∫⁻ a, klDiv (ν₁ a) (ν₂ a) ∂(π₀ t h)) = klDiv (ν₁ a₀) (ν₂ a₀) := fun h ↦ by
        simp [π₀, lintegral_dirac' a₀ hm_kl]
      simp_rw [hinner]
      simp
    rw [hstep, Nat.cast_add, Nat.cast_one, add_mul, one_mul]

end DivergenceDecomposition

end ProbabilityTheory
