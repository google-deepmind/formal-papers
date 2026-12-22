module

public import PaperLib.Probability.CoveringHittingTimes.MeanHitting

import PaperLib.Probability.CoveringHittingTimes.CoverTime

/-!
# Markov-Kernel Exit-Before-Set Probabilities and Boundary-Value Uniqueness

For a homogeneous discrete-time Markov kernel `κ : Kernel S S` on a measurable state space `S`,
two-barrier exit events and expected entrance times satisfy linear boundary-value equations: the
probability of entering a target set `B` strictly before a competing barrier `C` solves a
homogeneous harmonic Dirichlet problem outside `B ∪ C`, while the expected entrance time into a
measurable set `A` solves an inhomogeneous Poisson equation with unit source outside `A`.

First, we define the strict exit-before-set path event `ProbabilityTheory.hitBeforeEvent B C`, its
`ℝ≥0∞`-valued probability `ProbabilityTheory.Kernel.ennrealHitBeforeProb κ B C x`, and its
`[0, 1]`-valued real probability `ProbabilityTheory.Kernel.hitBeforeProb κ B C x`, together with
boundary, monotonicity, and measurability APIs.

Second, we establish the disjoint partition identity for finite entrance into `B ∪ C`, first-step
harmonicity outside `B ∪ C` in both `ℝ≥0∞` Lebesgue and Bochner integral forms, and the minimal
nonnegative superharmonic characterization `ennrealHitBeforeProb_le_of_superharmonic`.

Third, we prove uniqueness of measurable uniformly bounded real solutions to both the homogeneous
Dirichlet problem (`eq_hitBeforeProb_of_bounded`) and the signed inhomogeneous Poisson problem
(`eq_toReal_meanSetHittingTime_of_bounded`), together with the almost-sure finite hitting criterion
`hittingAfter_ne_top_of_meanSetHittingTime_ne_top`.

## Main declarations

* `ProbabilityTheory.hitBeforeEvent`: strict exit-before-set trajectory event
  `{ω : ℕ → S | Function.hittingAfter ω B 0 < Function.hittingAfter ω C 0}`.
* `ProbabilityTheory.Kernel.ennrealHitBeforeProb`, `ProbabilityTheory.Kernel.hitBeforeProb`:
  `ℝ≥0∞`-valued and real-valued probabilities of hitting `B` strictly before `C` from `x : S`.
* `ProbabilityTheory.Kernel.ennrealHitBeforeProb_add_symm`,
  `ProbabilityTheory.Kernel.hitBeforeProb_add_symm`,
  `ProbabilityTheory.Kernel.hitBeforeProb_add_symm_eq_one`: disjoint partition of finite entrance
  into `B ∪ C` between `hitBeforeEvent B C` and `hitBeforeEvent C B`.
* `ProbabilityTheory.Kernel.ennrealHitBeforeProb_eq_lintegral`,
  `ProbabilityTheory.Kernel.hitBeforeProb_eq_integral`: first-step harmonicity outside `B ∪ C`.
* `ProbabilityTheory.Kernel.ennrealHitBeforeProb_le_of_superharmonic`: minimal nonnegative
  superharmonic characterization of `ennrealHitBeforeProb`.
* `ProbabilityTheory.Kernel.hittingAfter_ne_top_of_meanSetHittingTime_ne_top`: almost-sure finite
  entrance into `A` from finite expected entrance time `κ.meanSetHittingTime A x ≠ ⊤`.
* `ProbabilityTheory.Kernel.eq_hitBeforeProb_of_bounded`,
  `ProbabilityTheory.Kernel.eq_toReal_meanSetHittingTime_of_bounded`: uniqueness of bounded real
  solutions to the Dirichlet and signed Poisson boundary-value problems.
-/

public section

open MeasureTheory TauCeti.Probability
open scoped ENNReal

/-! ### Exit-before-set path event and Markov kernel exit probabilities -/

namespace ProbabilityTheory

section HitBeforeEvent

variable {S : Type*}

/-- The **strict exit-before-set event** on coordinate path space `ℕ → S`, consisting of all
trajectories `ω` whose first entrance time into `B` from time `0` is strictly smaller in
`WithTop ℕ` than their first entrance time into `C` from time `0` (which in particular forces
finite entrance into `B`). -/
def hitBeforeEvent (B C : Set S) : Set (ℕ → S) :=
  {ω | Function.hittingAfter ω B 0 < Function.hittingAfter ω C 0}

/-- Unfolding equation for `ProbabilityTheory.hitBeforeEvent`. -/
theorem hitBeforeEvent_def (B C : Set S) :
    hitBeforeEvent B C =
      {ω | Function.hittingAfter ω B 0 < Function.hittingAfter ω C 0} := (rfl)

/-- A trajectory `ω` belongs to `hitBeforeEvent B C` iff its entrance time into `B` from time `0`
is strictly less than its entrance time into `C` from time `0`. -/
@[simp, grind =]
theorem mem_hitBeforeEvent_iff {B C : Set S} {ω : ℕ → S} :
    ω ∈ hitBeforeEvent B C ↔
      Function.hittingAfter ω B 0 < Function.hittingAfter ω C 0 := by
  rw [hitBeforeEvent_def, Set.mem_ofPred_eq]

/-- Hitting the empty set strictly before `C` is the empty event. -/
@[simp, grind =]
theorem hitBeforeEvent_empty_left (C : Set S) : hitBeforeEvent (∅ : Set S) C = ∅ := by
  ext ω; simp

/-- Hitting `B` strictly before `B` itself is the empty event. -/
@[simp, grind =]
theorem hitBeforeEvent_self (B : Set S) : hitBeforeEvent B B = ∅ := by
  ext ω; simp

private lemma hittingAfter_pos_of_notMem_zero {A : Set S} {ω : ℕ → S} (h0 : ω 0 ∉ A) :
    (0 : WithTop ℕ) < Function.hittingAfter ω A 0 := by
  by_contra! hle
  have h0' : Function.hittingAfter ω A 0 ≤ WithTop.some 0 := hle
  rw [Function.hittingAfter_le_iff] at h0'
  obtain ⟨j, ⟨_, hj0⟩, hjA⟩ := h0'
  exact h0 ((by omega : j = 0) ▸ hjA)

/-- When `B` and `C` are measurable subsets of `S`, `hitBeforeEvent B C` is measurable in the
product `σ`-algebra on `ℕ → S`. -/
theorem measurableSet_hitBeforeEvent [MeasurableSpace S] {B C : Set S}
    (hB : MeasurableSet B) (hC : MeasurableSet C) :
    MeasurableSet (hitBeforeEvent B C) :=
  measurableSet_hittingAfter_coord_lt hB hC 0 0

end HitBeforeEvent

namespace Kernel

section HitBeforeDefs

variable {S : Type*} [MeasurableSpace S] (κ : Kernel S S) [IsMarkovKernel κ]

/-- The **extended exit-before-set probability** `h_κ(B, C; x)` valued in `ℝ≥0∞`, giving the
canonical path measure under `markovChainLaw (Measure.dirac x) κ` of entering `B` strictly before
`C`. -/
noncomputable def ennrealHitBeforeProb (B C : Set S) (x : S) : ℝ≥0∞ :=
  markovChainLaw (Measure.dirac x) κ (hitBeforeEvent B C)

/-- The **real-valued exit-before-set probability** `h_κ(B, C; x) ∈ [0, 1]`, giving the real path
probability under `markovChainLaw (Measure.dirac x) κ` of entering `B` strictly before `C`. -/
noncomputable def hitBeforeProb (B C : Set S) (x : S) : ℝ :=
  (markovChainLaw (Measure.dirac x) κ).real (hitBeforeEvent B C)

/-- Unfolding equation for `ProbabilityTheory.Kernel.ennrealHitBeforeProb`. -/
theorem ennrealHitBeforeProb_def (B C : Set S) (x : S) :
    κ.ennrealHitBeforeProb B C x = markovChainLaw (Measure.dirac x) κ (hitBeforeEvent B C) := (rfl)

/-- Unfolding equation for `ProbabilityTheory.Kernel.hitBeforeProb`. -/
theorem hitBeforeProb_def (B C : Set S) (x : S) :
    κ.hitBeforeProb B C x = (markovChainLaw (Measure.dirac x) κ).real (hitBeforeEvent B C) := (rfl)

/-- Every `ℝ≥0∞`-valued exit-before probability is at most `1`. -/
theorem ennrealHitBeforeProb_le_one (B C : Set S) (x : S) :
    κ.ennrealHitBeforeProb B C x ≤ 1 := by rw [ennrealHitBeforeProb_def]; exact prob_le_one

/-- Every `ℝ≥0∞`-valued exit-before probability is finite (`≠ ⊤`). -/
theorem ennrealHitBeforeProb_ne_top (B C : Set S) (x : S) :
    κ.ennrealHitBeforeProb B C x ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (κ.ennrealHitBeforeProb_le_one B C x)

/-- `κ.hitBeforeProb B C x` is the real projection `(κ.ennrealHitBeforeProb B C x).toReal`. -/
theorem hitBeforeProb_eq_toReal_ennrealHitBeforeProb (B C : Set S) (x : S) :
    κ.hitBeforeProb B C x = (κ.ennrealHitBeforeProb B C x).toReal := by
  rw [hitBeforeProb_def, ennrealHitBeforeProb_def, measureReal_def]

/-- `κ.ennrealHitBeforeProb B C x` lifts `κ.hitBeforeProb B C x` via `ENNReal.ofReal`. -/
theorem ennrealHitBeforeProb_eq_ofReal_hitBeforeProb (B C : Set S) (x : S) :
    κ.ennrealHitBeforeProb B C x = ENNReal.ofReal (κ.hitBeforeProb B C x) := by
  rw [hitBeforeProb_eq_toReal_ennrealHitBeforeProb,
    ENNReal.ofReal_toReal (κ.ennrealHitBeforeProb_ne_top B C x)]

/-- Every real exit-before probability is nonnegative. -/
theorem hitBeforeProb_nonneg (B C : Set S) (x : S) : 0 ≤ κ.hitBeforeProb B C x := by
  rw [hitBeforeProb_def]; exact measureReal_nonneg

/-- Every real exit-before probability is at most `1`. -/
theorem hitBeforeProb_le_one (B C : Set S) (x : S) : κ.hitBeforeProb B C x ≤ 1 := by
  rw [hitBeforeProb_def]; exact measureReal_le_one

/-- The `ℝ≥0∞` probability of hitting `∅` before `C` is `0`. -/
@[simp, grind =]
theorem ennrealHitBeforeProb_empty_left (C : Set S) (x : S) :
    κ.ennrealHitBeforeProb ∅ C x = 0 := by simp [ennrealHitBeforeProb_def]

/-- The real probability of hitting `∅` before `C` is `0`. -/
@[simp, grind =]
theorem hitBeforeProb_empty_left (C : Set S) (x : S) :
    κ.hitBeforeProb ∅ C x = 0 := by simp [hitBeforeProb_def]

/-- The `ℝ≥0∞` probability of hitting `B` strictly before `B` is `0`. -/
@[simp, grind =]
theorem ennrealHitBeforeProb_self (B : Set S) (x : S) :
    κ.ennrealHitBeforeProb B B x = 0 := by simp [ennrealHitBeforeProb_def]

/-- The real probability of hitting `B` strictly before `B` is `0`. -/
@[simp, grind =]
theorem hitBeforeProb_self (B : Set S) (x : S) :
    κ.hitBeforeProb B B x = 0 := by simp [hitBeforeProb_def]

/-- Starting inside a measurable barrier `C` forces `κ.ennrealHitBeforeProb B C x = 0`. -/
@[simp, grind =]
theorem ennrealHitBeforeProb_of_mem_right {B C : Set S} (hC : MeasurableSet C) {x : S}
    (hxC : x ∈ C) : κ.ennrealHitBeforeProb B C x = 0 := by
  rw [ennrealHitBeforeProb_def]
  refine measure_mono_null (t := {ω : ℕ → S | ω 0 ∉ C}) (fun ω hω hx0 ↦ ?_)
    (ae_iff.mp (κ.ae_eval_zero_mem_of_mem hC hxC))
  have h0 : Function.hittingAfter ω C 0 = 0 :=
    le_bot_iff.mp (Function.hittingAfter_le_of_mem le_rfl (by simpa using hx0))
  exact not_lt_bot (h0 ▸ mem_hitBeforeEvent_iff.mp hω)

/-- Starting inside a measurable barrier `C` forces `κ.hitBeforeProb B C x = 0`. -/
@[simp, grind =]
theorem hitBeforeProb_of_mem_right {B C : Set S} (hC : MeasurableSet C) {x : S}
    (hxC : x ∈ C) : κ.hitBeforeProb B C x = 0 := by
  rw [hitBeforeProb_eq_toReal_ennrealHitBeforeProb,
    κ.ennrealHitBeforeProb_of_mem_right hC hxC, ENNReal.toReal_zero]

/-- Starting inside `B \ C` for measurable `B` and `C` gives `κ.ennrealHitBeforeProb B C x = 1`. -/
@[simp, grind =]
theorem ennrealHitBeforeProb_of_mem_left {B C : Set S} (hB : MeasurableSet B)
    (hC : MeasurableSet C) {x : S} (hxB : x ∈ B) (hxC : x ∉ C) :
    κ.ennrealHitBeforeProb B C x = 1 := by
  rw [ennrealHitBeforeProb_def, ← prob_compl_eq_zero_iff (measurableSet_hitBeforeEvent hB hC)]
  refine ae_iff.mp ?_
  filter_upwards [κ.ae_eval_zero_mem_of_mem hB hxB,
    κ.ae_eval_zero_mem_of_mem hC.compl hxC] with ω hωB hωC
  have hB0 : Function.hittingAfter ω B 0 = 0 :=
    le_bot_iff.mp (Function.hittingAfter_le_of_mem le_rfl hωB)
  rw [mem_hitBeforeEvent_iff, hB0]
  exact hittingAfter_pos_of_notMem_zero hωC

/-- Starting inside `B \ C` for measurable `B` and `C` gives `κ.hitBeforeProb B C x = 1`. -/
@[simp, grind =]
theorem hitBeforeProb_of_mem_left {B C : Set S} (hB : MeasurableSet B) (hC : MeasurableSet C)
    {x : S} (hxB : x ∈ B) (hxC : x ∉ C) :
    κ.hitBeforeProb B C x = 1 := by
  rw [hitBeforeProb_eq_toReal_ennrealHitBeforeProb,
    κ.ennrealHitBeforeProb_of_mem_left hB hC hxB hxC, ENNReal.toReal_one]

end HitBeforeDefs

/-! ### First-step harmonicity, disjoint partition, and minimal superharmonicity -/

section PathOrderHelpers

private def hitBeforeTruncEvent {S : Type*} (B C : Set S) (n : ℕ) : Set (ℕ → S) :=
  {ω | ω ∈ hitBeforeEvent B C ∧ Function.hittingAfter ω B 0 ≤ (n : WithTop ℕ)}

private lemma withTop_one_add_lt_one_add_iff (t₁ t₂ : WithTop ℕ) :
    1 + t₁ < 1 + t₂ ↔ t₁ < t₂ := by
  induction t₁ using WithTop.recTopCoe with
  | top => simp
  | coe a =>
    induction t₂ using WithTop.recTopCoe with
    | top => change WithTop.some (1 + a) < ⊤ ↔ WithTop.some a < ⊤; simp
    | coe b =>
      change WithTop.some (1 + a) < WithTop.some (1 + b) ↔ WithTop.some a < WithTop.some b
      rw [WithTop.coe_lt_coe, WithTop.coe_lt_coe]; omega

private lemma withTop_one_add_le_succ_iff (t : WithTop ℕ) (n : ℕ) :
    1 + t ≤ ((n + 1 : ℕ) : WithTop ℕ) ↔ t ≤ (n : WithTop ℕ) := by
  induction t using WithTop.recTopCoe with
  | top => simp
  | coe k =>
    change WithTop.some (1 + k) ≤ WithTop.some (n + 1) ↔ WithTop.some k ≤ WithTop.some n
    rw [WithTop.coe_le_coe, WithTop.coe_le_coe]; omega

private lemma withTop_succ_lt_one_add_iff (n : ℕ) (t : WithTop ℕ) :
    ((n + 1 : ℕ) : WithTop ℕ) < 1 + t ↔ (n : WithTop ℕ) < t := by
  induction t using WithTop.recTopCoe with
  | top => simp
  | coe k =>
    change WithTop.some (n + 1) < WithTop.some (1 + k) ↔ WithTop.some n < WithTop.some k
    rw [WithTop.coe_lt_coe, WithTop.coe_lt_coe]; omega

private lemma hittingAfter_zero_eq_one_add_shift {S : Type*} {A : Set S} {ω : ℕ → S}
    (h0 : ω 0 ∉ A) :
    Function.hittingAfter ω A 0 = 1 + Function.hittingAfter (shift S ω) A 0 := by
  rw [← hittingAfter_succ_of_notMem (u := fun k (w : ℕ → S) ↦ w k) h0,
    hittingAfter_coord_succ, add_comm]

private lemma monotone_hitBeforeTruncEvent {S : Type*} (B C : Set S) :
    Monotone (hitBeforeTruncEvent B C) :=
  fun _ _ hij _ hω ↦ ⟨hω.1, hω.2.trans (WithTop.coe_le_coe.mpr hij)⟩

private lemma iUnion_hitBeforeTruncEvent {S : Type*} (B C : Set S) :
    (⋃ n : ℕ, hitBeforeTruncEvent B C n) = hitBeforeEvent B C := by
  ext ω
  simp only [Set.mem_iUnion, hitBeforeTruncEvent, Set.mem_ofPred_eq]
  refine ⟨fun ⟨_, hω, _⟩ ↦ hω, fun hω ↦ ?_⟩
  cases hBω : Function.hittingAfter ω B 0 with
  | top =>
    have hlt := mem_hitBeforeEvent_iff.mp hω
    rw [hBω] at hlt
    exact absurd hlt not_top_lt
  | coe n => exact ⟨n, hω, le_rfl⟩

private lemma mem_hitBeforeTruncEvent_succ_iff_shift {S : Type*} {B C : Set S} {ω : ℕ → S}
    (h0B : ω 0 ∉ B) (h0C : ω 0 ∉ C) (n : ℕ) :
    ω ∈ hitBeforeTruncEvent B C (n + 1) ↔ shift S ω ∈ hitBeforeTruncEvent B C n := by
  change (ω ∈ hitBeforeEvent B C ∧
      Function.hittingAfter ω B 0 ≤ ((n + 1 : ℕ) : WithTop ℕ)) ↔
    (shift S ω ∈ hitBeforeEvent B C ∧
      Function.hittingAfter (shift S ω) B 0 ≤ (n : WithTop ℕ))
  rw [mem_hitBeforeEvent_iff, mem_hitBeforeEvent_iff,
    hittingAfter_zero_eq_one_add_shift h0B, hittingAfter_zero_eq_one_add_shift h0C,
    withTop_one_add_lt_one_add_iff, withTop_one_add_le_succ_iff]

end PathOrderHelpers

section HarmonicAndMinimality

variable {S : Type*} [MeasurableSpace S] (κ : Kernel S S) [IsMarkovKernel κ]

private lemma measurableSet_hitBeforeTruncEvent {B C : Set S} (hB : MeasurableSet B)
    (hC : MeasurableSet C) (n : ℕ) :
    MeasurableSet (hitBeforeTruncEvent B C n) :=
  (measurableSet_hitBeforeEvent hB hC).inter
    ((measurableSet_Iic : MeasurableSet (Set.Iic (n : WithTop ℕ))).preimage
      (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0) hB).measurable')

/-- For measurable target sets `B` and `C`, `x ↦ κ.ennrealHitBeforeProb B C x` is measurable. -/
@[fun_prop]
theorem measurable_ennrealHitBeforeProb {B C : Set S} (hB : MeasurableSet B)
    (hC : MeasurableSet C) :
    Measurable (κ.ennrealHitBeforeProb B C) := by
  have heq : κ.ennrealHitBeforeProb B C =
      fun x ↦ κ.markovChainKernel x (hitBeforeEvent B C) :=
    funext fun x ↦ by rw [ennrealHitBeforeProb_def, Kernel.markovChainKernel_apply]
  exact heq ▸ κ.markovChainKernel.measurable_coe (measurableSet_hitBeforeEvent hB hC)

/-- For measurable target sets `B` and `C`, `x ↦ κ.hitBeforeProb B C x` is measurable. -/
@[fun_prop]
theorem measurable_hitBeforeProb {B C : Set S} (hB : MeasurableSet B) (hC : MeasurableSet C) :
    Measurable (κ.hitBeforeProb B C) := by
  have heq : κ.hitBeforeProb B C = fun x ↦ (κ.ennrealHitBeforeProb B C x).toReal :=
    funext (κ.hitBeforeProb_eq_toReal_ennrealHitBeforeProb B C)
  exact heq ▸ (κ.measurable_ennrealHitBeforeProb hB hC).ennreal_toReal

/-- Because `κ.hitBeforeProb B C` is measurable and `[0, 1]`-valued, it is Bochner integrable
against every one-step slice `κ x`. -/
theorem integrable_hitBeforeProb {B C : Set S} (hB : MeasurableSet B) (hC : MeasurableSet C)
    (x : S) :
    Integrable (κ.hitBeforeProb B C) (κ x) :=
  Integrable.of_bound (κ.measurable_hitBeforeProb hB hC).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun y ↦ by
      rw [Real.norm_of_nonneg (κ.hitBeforeProb_nonneg B C y)]
      exact κ.hitBeforeProb_le_one B C y)

/-- **Disjoint exit-before partition (`ℝ≥0∞` form).** When `B` and `C` are disjoint measurable
sets, any trajectory entering `B ∪ C` in finite time enters either `B` strictly before `C` or `C`
strictly before `B`, so the two exit-before probabilities sum to the entrance probability of
`B ∪ C`. -/
theorem ennrealHitBeforeProb_add_symm {B C : Set S} (hB : MeasurableSet B)
    (hC : MeasurableSet C) (hBC : Disjoint B C) (x : S) :
    κ.ennrealHitBeforeProb B C x + κ.ennrealHitBeforeProb C B x =
      markovChainLaw (Measure.dirac x) κ
        {ω | Function.hittingAfter ω (B ∪ C) 0 ≠ ⊤} := by
  have hdisj : Disjoint (hitBeforeEvent B C) (hitBeforeEvent C B) :=
    Set.disjoint_left.mpr fun ω h1 h2 ↦
      lt_asymm (mem_hitBeforeEvent_iff.mp h1) (mem_hitBeforeEvent_iff.mp h2)
  have hunion : hitBeforeEvent B C ∪ hitBeforeEvent C B =
      {ω | Function.hittingAfter ω (B ∪ C) 0 ≠ ⊤} := by
    ext ω
    simp only [Set.mem_union, mem_hitBeforeEvent_iff, Set.mem_ofPred_eq]
    have hun : Function.hittingAfter ω (B ∪ C) 0 =
        min (Function.hittingAfter ω B 0) (Function.hittingAfter ω C 0) :=
      hittingAfter_union_apply (fun k (w : ℕ → S) ↦ w k) B C 0 ω
    rw [hun]
    set tB := Function.hittingAfter ω B 0
    set tC := Function.hittingAfter ω C 0
    refine ⟨?_, fun hne ↦ ?_⟩
    · rintro (hlt | hlt)
      · exact ((min_le_left tB tC).trans_lt (lt_of_lt_of_le hlt le_top)).ne
      · exact ((min_le_right tB tC).trans_lt (lt_of_lt_of_le hlt le_top)).ne
    · rcases lt_trichotomy tB tC with hlt | heq | hgt
      · exact Or.inl hlt
      · exfalso
        cases hB_eq : tB with
        | top =>
          rw [hB_eq] at heq; rw [hB_eq, ← heq, min_self] at hne; exact hne rfl
        | coe k =>
          have hmem : ∀ {D : Set S},
              Function.hittingAfter ω D 0 = (k : WithTop ℕ) → ω k ∈ D :=
            fun {D} hD ↦ by
              have hm := Function.hittingAfter_mem_of_ne_top (f := ω) (A := D) (t₀ := 0)
                (by simp [hD])
              rwa [show (Function.hittingAfter ω D 0).untopA = k by rw [hD]; rfl] at hm
          have hkC : tC = (k : WithTop ℕ) := heq ▸ hB_eq
          exact Set.disjoint_left.mp hBC (hmem hB_eq) (hmem hkC)
      · exact Or.inr hgt
  rw [ennrealHitBeforeProb_def, ennrealHitBeforeProb_def,
    ← measure_union hdisj (measurableSet_hitBeforeEvent hC hB), hunion]

/-- **Disjoint exit-before partition (real-valued form).** When `B` and `C` are disjoint measurable
sets, `κ.hitBeforeProb B C x + κ.hitBeforeProb C B x` equals the real probability of entering
`B ∪ C` in finite time. -/
theorem hitBeforeProb_add_symm {B C : Set S} (hB : MeasurableSet B) (hC : MeasurableSet C)
    (hBC : Disjoint B C) (x : S) :
    κ.hitBeforeProb B C x + κ.hitBeforeProb C B x =
      (markovChainLaw (Measure.dirac x) κ).real
        {ω | Function.hittingAfter ω (B ∪ C) 0 ≠ ⊤} := by
  rw [hitBeforeProb_eq_toReal_ennrealHitBeforeProb, hitBeforeProb_eq_toReal_ennrealHitBeforeProb,
    measureReal_def, ← ENNReal.toReal_add (κ.ennrealHitBeforeProb_ne_top B C x)
      (κ.ennrealHitBeforeProb_ne_top C B x),
    κ.ennrealHitBeforeProb_add_symm hB hC hBC x]

/-- When `B` and `C` are disjoint measurable sets and `B ∪ C` is entered almost surely from `x`,
`κ.hitBeforeProb B C x + κ.hitBeforeProb C B x = 1`. -/
theorem hitBeforeProb_add_symm_eq_one {B C : Set S} (hB : MeasurableSet B)
    (hC : MeasurableSet C) (hBC : Disjoint B C) {x : S}
    (hhit : markovChainLaw (Measure.dirac x) κ
      {ω | Function.hittingAfter ω (B ∪ C) 0 ≠ ⊤} = 1) :
    κ.hitBeforeProb B C x + κ.hitBeforeProb C B x = 1 := by
  rw [κ.hitBeforeProb_add_symm hB hC hBC x, measureReal_def, hhit, ENNReal.toReal_one]

/-- **First-step harmonicity of `ennrealHitBeforeProb`.** Starting from any state `x ∉ B ∪ C`,
`κ.ennrealHitBeforeProb B C x` equals its one-step transition expectation against `κ x`. -/
theorem ennrealHitBeforeProb_eq_lintegral {B C : Set S} (hB : MeasurableSet B)
    (hC : MeasurableSet C) {x : S} (hx : x ∉ B ∪ C) :
    κ.ennrealHitBeforeProb B C x = ∫⁻ y, κ.ennrealHitBeforeProb B C y ∂(κ x) := by
  have hH : MeasurableSet (hitBeforeEvent B C) := measurableSet_hitBeforeEvent hB hC
  have hae : (hitBeforeEvent B C : Set (ℕ → S)) =ᵐ[markovChainLaw (Measure.dirac x) κ]
      ((shift S)^[1] ⁻¹' hitBeforeEvent B C) := by
    filter_upwards [κ.ae_eval_zero_mem_of_mem (hB.union hC).compl hx] with ω hω0
    rw [Set.mem_preimage, Function.iterate_one, mem_hitBeforeEvent_iff, mem_hitBeforeEvent_iff,
      hittingAfter_zero_eq_one_add_shift (fun hb ↦ hω0 (Or.inl hb)),
      hittingAfter_zero_eq_one_add_shift (fun hc ↦ hω0 (Or.inr hc)),
      withTop_one_add_lt_one_add_iff]
  rw [ennrealHitBeforeProb_def, measure_congr hae,
    ← Measure.map_apply (measurable_shift_iterate 1) hH,
    Measure.markovChainLaw_map_shift_iterate, pow_one, Measure.dirac_bind κ.measurable,
    Measure.markovChainLaw_eq_comp,
    Measure.bind_apply hH κ.markovChainKernel.measurable.aemeasurable]
  exact lintegral_congr fun y ↦ by rw [Kernel.markovChainKernel_apply, ennrealHitBeforeProb_def]

/-- **First-step harmonicity of `hitBeforeProb` (Bochner integral form).** Starting from any state
`x ∉ B ∪ C`, `κ.hitBeforeProb B C x = ∫ y, κ.hitBeforeProb B C y ∂(κ x)`. -/
theorem hitBeforeProb_eq_integral {B C : Set S} (hB : MeasurableSet B) (hC : MeasurableSet C)
    {x : S} (hx : x ∉ B ∪ C) :
    κ.hitBeforeProb B C x = ∫ y, κ.hitBeforeProb B C y ∂(κ x) := by
  have hfn : κ.hitBeforeProb B C = fun y ↦ (κ.ennrealHitBeforeProb B C y).toReal :=
    funext (κ.hitBeforeProb_eq_toReal_ennrealHitBeforeProb B C)
  rw [κ.hitBeforeProb_eq_toReal_ennrealHitBeforeProb B C x,
    κ.ennrealHitBeforeProb_eq_lintegral hB hC hx, hfn,
    integral_toReal (κ.measurable_ennrealHitBeforeProb hB hC).aemeasurable
      (Filter.Eventually.of_forall fun y ↦ (κ.ennrealHitBeforeProb_ne_top B C y).lt_top)]

/-- **Minimal nonnegative superharmonic characterization of `ennrealHitBeforeProb`.** If
`g : S → ℝ≥0∞` is measurable, satisfies `1 ≤ g x` on `B \ C`, and is `κ`-superharmonic outside
`B ∪ C` (`∫⁻ y, g y ∂(κ x) ≤ g x`), then `κ.ennrealHitBeforeProb B C x ≤ g x` for all `x : S`. -/
theorem ennrealHitBeforeProb_le_of_superharmonic {B C : Set S} (hB : MeasurableSet B)
    (hC : MeasurableSet C) {g : S → ℝ≥0∞} (hg : Measurable g)
    (hB_ge : ∀ x ∈ B \ C, 1 ≤ g x)
    (hstep : ∀ x ∉ B ∪ C, ∫⁻ y, g y ∂(κ x) ≤ g x) (x : S) :
    κ.ennrealHitBeforeProb B C x ≤ g x := by
  let U : ℕ → Set (ℕ → S) :=
    fun n ↦ {ω | (n : WithTop ℕ) < Function.hittingAfter ω (B ∪ C) 0}
  let F : ℕ → (ℕ → S) → ℝ≥0∞ := fun n ω ↦
    (hitBeforeTruncEvent B C n).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω +
      (U n).indicator (fun ω' ↦ g (ω' n)) ω
  have hτU := (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0)
    (hB.union hC)).measurable'
  have hFm : ∀ n : ℕ, Measurable (F n) := fun n ↦
    (measurable_const.indicator (measurableSet_hitBeforeTruncEvent hB hC n)).add
      ((hg.comp (measurable_pi_apply n)).indicator
        ((measurableSet_Ioi : MeasurableSet (Set.Ioi (n : WithTop ℕ))).preimage hτU))
  have hF_bdry : ∀ (n : ℕ) {z : S}, z ∈ B ∪ C →
      ∫⁻ ω, F n ω ∂markovChainLaw (Measure.dirac z) κ ≤ g z := fun n {z} hz ↦ by
    by_cases hzC : z ∈ C
    · have hae : ∀ᵐ ω ∂markovChainLaw (Measure.dirac z) κ, F n ω = 0 := by
        filter_upwards [κ.ae_eval_zero_mem_of_mem hC hzC] with ω h0C
        have hC0 : Function.hittingAfter ω C 0 = 0 :=
          le_bot_iff.mp (Function.hittingAfter_le_of_mem le_rfl h0C)
        have hU0 : Function.hittingAfter ω (B ∪ C) 0 = 0 :=
          le_bot_iff.mp (Function.hittingAfter_le_of_mem le_rfl (Or.inr h0C))
        have hn1 : ω ∉ hitBeforeTruncEvent B C n :=
          fun h ↦ not_lt_bot (hC0 ▸ mem_hitBeforeEvent_iff.mp h.1)
        have hn2 : ω ∉ U n := by simp only [U, Set.mem_ofPred_eq, hU0]; exact not_lt_bot
        simp [F, Set.indicator_of_notMem hn1, Set.indicator_of_notMem hn2]
      rw [lintegral_congr_ae hae, lintegral_zero]; exact zero_le
    · have hzB : z ∈ B := hz.resolve_right hzC
      have hae : ∀ᵐ ω ∂markovChainLaw (Measure.dirac z) κ, F n ω ≤ 1 := by
        filter_upwards [κ.ae_eval_zero_mem_of_mem hB hzB] with ω h0B
        have hU0 : Function.hittingAfter ω (B ∪ C) 0 = 0 :=
          le_bot_iff.mp (Function.hittingAfter_le_of_mem le_rfl (Or.inl h0B))
        have hn2 : ω ∉ U n := by simp only [U, Set.mem_ofPred_eq, hU0]; exact not_lt_bot
        dsimp only [F]; rw [Set.indicator_of_notMem hn2, add_zero]
        by_cases h1 : ω ∈ hitBeforeTruncEvent B C n <;> simp [h1]
      exact (lintegral_mono_ae hae).trans ((by simp : ∫⁻ _, (1 : ℝ≥0∞)
        ∂markovChainLaw (Measure.dirac z) κ = 1).le.trans (hB_ge z ⟨hzB, hzC⟩))
  have hF_le : ∀ (n : ℕ) (z : S),
      ∫⁻ ω, F n ω ∂markovChainLaw (Measure.dirac z) κ ≤ g z := by
    intro n
    induction n with
    | zero =>
      intro z
      by_cases hz : z ∈ B ∪ C
      · exact hF_bdry 0 hz
      · have hae : ∀ᵐ ω ∂markovChainLaw (Measure.dirac z) κ, F 0 ω = g (ω 0) := by
          filter_upwards [κ.ae_eval_zero_mem_of_mem (hB.union hC).compl hz] with ω h0BC
          have hn1 : ω ∉ hitBeforeTruncEvent B C 0 := fun h ↦
            not_lt_of_ge h.2 (hittingAfter_pos_of_notMem_zero fun hb ↦ h0BC (Or.inl hb))
          have hm2 : ω ∈ U 0 := hittingAfter_pos_of_notMem_zero h0BC
          dsimp only [F]; rw [Set.indicator_of_notMem hn1, zero_add, Set.indicator_of_mem hm2]
        rw [lintegral_congr_ae hae, ← MeasureTheory.lintegral_map hg (measurable_pi_apply 0),
          markovChainLaw_map_eval_zero, lintegral_dirac' z hg]
    | succ n ih =>
      intro z
      by_cases hz : z ∈ B ∪ C
      · exact hF_bdry (n + 1) hz
      · have hae : ∀ᵐ ω ∂markovChainLaw (Measure.dirac z) κ,
            F (n + 1) ω = F n ((shift S)^[1] ω) := by
          filter_upwards [κ.ae_eval_zero_mem_of_mem (hB.union hC).compl hz] with ω h0BC
          rw [Function.iterate_one]
          have hm1 := mem_hitBeforeTruncEvent_succ_iff_shift
            (fun hb ↦ h0BC (Or.inl hb)) (fun hc ↦ h0BC (Or.inr hc)) n
          have hm2 : ω ∈ U (n + 1) ↔ shift S ω ∈ U n := by
            simp only [U, Set.mem_ofPred_eq, hittingAfter_zero_eq_one_add_shift h0BC,
              withTop_succ_lt_one_add_iff]
          dsimp only [F]; congr 1
          · by_cases h1 : shift S ω ∈ hitBeforeTruncEvent B C n
            · rw [Set.indicator_of_mem (hm1.mpr h1), Set.indicator_of_mem h1]
            · rw [Set.indicator_of_notMem (mt hm1.mp h1), Set.indicator_of_notMem h1]
          · by_cases h2 : shift S ω ∈ U n
            · rw [Set.indicator_of_mem (hm2.mpr h2), Set.indicator_of_mem h2, shift_apply,
                Nat.add_comm]
            · rw [Set.indicator_of_notMem (mt hm2.mp h2), Set.indicator_of_notMem h2]
        rw [lintegral_congr_ae hae,
          ← MeasureTheory.lintegral_map (hFm n) (measurable_shift_iterate 1),
          Measure.markovChainLaw_map_shift_iterate, pow_one, Measure.dirac_bind κ.measurable,
          Measure.markovChainLaw_eq_comp,
          Measure.lintegral_bind κ.markovChainKernel.measurable.aemeasurable (hFm n).aemeasurable]
        refine (lintegral_mono fun y ↦ ?_).trans (hstep z hz)
        dsimp only; rw [Kernel.markovChainKernel_apply]; exact ih y
  have htend := tendsto_measure_iUnion_atTop (μ := markovChainLaw (Measure.dirac x) κ)
    (monotone_hitBeforeTruncEvent B C)
  rw [iUnion_hitBeforeTruncEvent, ← ennrealHitBeforeProb_def] at htend
  refine le_of_tendsto' htend fun n ↦ ?_
  dsimp only [Function.comp_apply]
  rw [← one_mul (markovChainLaw (Measure.dirac x) κ (hitBeforeTruncEvent B C n)),
    ← lintegral_indicator_const (measurableSet_hitBeforeTruncEvent hB hC n)]
  exact (lintegral_mono fun _ ↦ le_self_add).trans (hF_le n x)

end HarmonicAndMinimality

/-! ### Uniqueness of bounded solutions for Dirichlet and signed Poisson boundary problems -/

section Uniqueness

variable {S : Type*} [MeasurableSpace S] (κ : Kernel S S) [IsMarkovKernel κ]

/-- **Bounded harmonic Dirichlet uniqueness.** Let `B` and `C` be disjoint measurable sets such
that `B ∪ C` is entered almost surely from every state `x : S`. Any measurable uniformly bounded
function `u : S → ℝ` satisfying `u = 1` on `B`, `u = 0` on `C`, and `u x = ∫ y, u y ∂(κ x)` outside
`B ∪ C` coincides identically with `κ.hitBeforeProb B C`. -/
theorem eq_hitBeforeProb_of_bounded {B C : Set S} (hB : MeasurableSet B) (hC : MeasurableSet C)
    (hBC : Disjoint B C)
    (hhit : ∀ x : S, markovChainLaw (Measure.dirac x) κ
      {ω | Function.hittingAfter ω (B ∪ C) 0 ≠ ⊤} = 1)
    {u : S → ℝ} (hu : Measurable u) (hbdd : ∃ M : ℝ, ∀ x : S, |u x| ≤ M)
    (huB : ∀ x ∈ B, u x = 1) (huC : ∀ x ∈ C, u x = 0)
    (hharm : ∀ x ∉ B ∪ C, u x = ∫ y, u y ∂(κ x)) (x : S) :
    u x = κ.hitBeforeProb B C x := by
  obtain ⟨M₀, hM₀⟩ := hbdd
  let K : ℝ := max M₀ 0 + 2
  have hK_pos : 0 < K := by positivity
  let w : S → ℝ := fun z ↦ u z - κ.hitBeforeProb B C z
  have hw_meas : Measurable w := hu.sub (κ.measurable_hitBeforeProb hB hC)
  have hw_bdd : ∀ z : S, |w z| ≤ K := fun z ↦ by
    have h1 : |u z| ≤ max M₀ 0 := (hM₀ z).trans (le_max_left M₀ 0)
    have h2 : |κ.hitBeforeProb B C z| ≤ 1 := by
      rw [abs_of_nonneg (κ.hitBeforeProb_nonneg B C z)]; exact κ.hitBeforeProb_le_one B C z
    refine (abs_sub _ _).trans ?_; dsimp [K]; linarith
  have hw_int : ∀ z : S, Integrable w (κ z) := fun z ↦
    Integrable.of_bound hw_meas.aestronglyMeasurable K (Filter.Eventually.of_forall fun y ↦ by
      rw [Real.norm_eq_abs]; exact hw_bdd y)
  have hw_BC : ∀ z ∈ B ∪ C, w z = 0 := fun z hz ↦ by
    rcases hz with hzB | hzC
    · dsimp [w]
      rw [huB z hzB, κ.hitBeforeProb_of_mem_left hB hC hzB (Set.disjoint_left.mp hBC hzB), sub_self]
    · dsimp [w]; rw [huC z hzC, κ.hitBeforeProb_of_mem_right hC hzC, sub_self]
  have hw_harm : ∀ z ∉ B ∪ C, w z = ∫ y, w y ∂(κ z) := fun z hz ↦ by
    have hint_u : Integrable u (κ z) :=
      Integrable.of_bound hu.aestronglyMeasurable (max M₀ 0)
        (Filter.Eventually.of_forall fun y ↦ by
          rw [Real.norm_eq_abs]; exact (hM₀ y).trans (le_max_left M₀ 0))
    dsimp [w]
    rw [hharm z hz, κ.hitBeforeProb_eq_integral hB hC hz,
      ← integral_sub hint_u (κ.integrable_hitBeforeProb hB hC z)]
  have hsign : ∀ s : ℝ, |s| ≤ 1 → 0 ≤ s * w x := fun s hs ↦ by
    let g : S → ℝ := fun z ↦ 1 + (s / K) * w z
    have hg_nn : ∀ z : S, 0 ≤ g z := fun z ↦ by
      have hprod : |(s / K) * w z| ≤ 1 := by
        rw [abs_mul, abs_div, abs_of_pos hK_pos]
        exact (mul_le_mul_of_nonneg_left (hw_bdd z) (div_nonneg (abs_nonneg s) hK_pos.le)).trans
          (by rw [div_mul_cancel₀ _ hK_pos.ne']; exact hs)
      dsimp [g]; linarith [neg_le_of_abs_le hprod]
    have hg_super := κ.ennrealHitBeforeProb_le_of_superharmonic (B := B ∪ C) (C := ∅)
      (g := fun z ↦ ENNReal.ofReal (g z)) (hB.union hC) MeasurableSet.empty
      (measurable_const.add (hw_meas.const_mul (s / K))).ennreal_ofReal
      (fun z ⟨hz, _⟩ ↦ by dsimp [g]; rw [hw_BC z hz, mul_zero, add_zero, ENNReal.ofReal_one])
      (fun z hz ↦ by
        have hz' : z ∉ B ∪ C := fun h ↦ hz (Or.inl h)
        have hint_g : Integrable g (κ z) :=
          (integrable_const 1).add ((hw_int z).const_mul (s / K))
        rw [← ofReal_integral_eq_lintegral_ofReal hint_g (Filter.Eventually.of_forall hg_nn)]
        refine ENNReal.ofReal_le_ofReal ?_
        dsimp [g]
        rw [integral_add (integrable_const 1) ((hw_int z).const_mul (s / K)),
          integral_const, probReal_univ, one_smul, integral_const_mul, ← hw_harm z hz'])
      x
    have h1 : κ.ennrealHitBeforeProb (B ∪ C) ∅ x = 1 := by
      have hpart := κ.ennrealHitBeforeProb_add_symm (hB.union hC) MeasurableSet.empty
        (Set.disjoint_empty _) x
      rw [Set.union_empty, hhit x, κ.ennrealHitBeforeProb_empty_left, add_zero] at hpart
      exact hpart
    rw [h1] at hg_super
    have h1_le : 1 ≤ g x := ENNReal.one_le_ofReal.mp hg_super
    dsimp [g] at h1_le
    have hsw : 0 ≤ (s / K) * w x := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hsw hK_pos.le,
      show K * ((s / K) * w x) = s * w x by field_simp [hK_pos.ne']]
  have hw_ge := hsign 1 (by norm_num)
  have hw_le := hsign (-1) (by norm_num)
  dsimp [w] at hw_ge hw_le
  linarith

/-- If the expected entrance time `κ.meanSetHittingTime A x` into a measurable set `A` is finite
(`≠ ⊤`), then trajectories started at `x` enter `A` in finite time almost surely. -/
theorem hittingAfter_ne_top_of_meanSetHittingTime_ne_top {A : Set S}
    (hA : MeasurableSet A) {x : S} (hmean : κ.meanSetHittingTime A x ≠ ⊤) :
    markovChainLaw (Measure.dirac x) κ
      {ω | Function.hittingAfter ω A 0 ≠ ⊤} = 1 := by
  rw [← prob_compl_eq_zero_iff (measurableSet_hittingAfter_coord_ne_top hA 0)]
  refine ae_iff.mp ?_
  have hτ_enn : Measurable fun ω : ℕ → S ↦
      ENat.toENNReal (Function.hittingAfter ω A 0) :=
    (measurable_of_countable (fun t : WithTop ℕ ↦ ENat.toENNReal t)).comp
      (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0) hA).measurable'
  filter_upwards [ae_lt_top hτ_enn (κ.meanSetHittingTime_def A x ▸ hmean)] with ω hlt htop
  have htop' : ENat.toENNReal (⊤ : WithTop ℕ) = ⊤ := ENat.toENNReal_top
  exact hlt.ne (by rw [htop, htop'])

/-- **Bounded signed Poisson uniqueness.** Let `A` be a measurable set whose mean entrance time
`κ.meanSetHittingTime A x` is finite (`≠ ⊤`) from every state `x : S`. Any measurable uniformly
bounded signed function `v : S → ℝ` vanishing on `A` and satisfying
`v x = 1 + ∫ y, v y ∂(κ x)` outside `A` equals `(κ.meanSetHittingTime A x).toReal` everywhere. -/
theorem eq_toReal_meanSetHittingTime_of_bounded {A : Set S} (hA : MeasurableSet A)
    (hmean : ∀ x : S, κ.meanSetHittingTime A x ≠ ⊤) {v : S → ℝ} (hv : Measurable v)
    (hbdd : ∃ M : ℝ, ∀ x : S, |v x| ≤ M) (hzero : ∀ x ∈ A, v x = 0)
    (heq : ∀ x ∉ A, v x = 1 + ∫ y, v y ∂(κ x)) (x : S) :
    v x = (κ.meanSetHittingTime A x).toReal := by
  obtain ⟨M₀, hM₀⟩ := hbdd
  let M : ℝ := max M₀ 0
  have hM : ∀ z : S, |v z| ≤ M := fun z ↦ (hM₀ z).trans (le_max_left M₀ 0)
  have hint_v : ∀ z : S, Integrable v (κ z) := fun z ↦
    Integrable.of_bound hv.aestronglyMeasurable M (Filter.Eventually.of_forall fun y ↦ by
      rw [Real.norm_eq_abs]; exact hM y)
  let g : S → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (v z + M)
  have hg_step : ∀ z ∉ A, 1 + ∫⁻ y, g y ∂(κ z) ≤ g z := fun z hzA ↦ by
    have hnn : ∀ y, 0 ≤ v y + M := fun y ↦ by linarith [neg_le_of_abs_le (hM y)]
    have hint_g : Integrable (fun y ↦ v y + M) (κ z) := (hint_v z).add (integrable_const M)
    have hint_nn : 0 ≤ ∫ y, (v y + M) ∂(κ z) := integral_nonneg hnn
    rw [← ofReal_integral_eq_lintegral_ofReal hint_g (Filter.Eventually.of_forall hnn),
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hint_nn,
      integral_add (hint_v z) (integrable_const M), integral_const, probReal_univ, one_smul]
    exact ENNReal.ofReal_le_ofReal (by linarith [heq z hzA])
  have hm_le : ∀ z : S, κ.meanSetHittingTime A z ≤ ENNReal.ofReal (2 * M) := fun z ↦
    (κ.meanSetHittingTime_le_of_superharmonic hA (hv.add_const M).ennreal_ofReal hg_step z).trans
      (ENNReal.ofReal_le_ofReal (by linarith [le_of_abs_le (hM z)]))
  let m : S → ℝ := fun z ↦ (κ.meanSetHittingTime A z).toReal
  have hm_meas : Measurable m := (κ.measurable_meanSetHittingTime hA).ennreal_toReal
  have hm_bdd : ∀ z : S, |m z| ≤ 2 * M := fun z ↦ by
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal (by linarith [le_max_right M₀ 0]) (hm_le z)
  have hint_m : ∀ z : S, Integrable m (κ z) := fun z ↦
    Integrable.of_bound hm_meas.aestronglyMeasurable (2 * M) (Filter.Eventually.of_forall fun y ↦ by
      rw [Real.norm_eq_abs]; exact hm_bdd y)
  have hm_poiss : ∀ z ∉ A, m z = 1 + ∫ y, m y ∂(κ z) := fun z hzA ↦ by
    have hlint_ne : ∫⁻ y, κ.meanSetHittingTime A y ∂(κ z) ≠ ⊤ := fun htop ↦
      hmean z (by rw [κ.meanSetHittingTime_eq_one_add_lintegral hA hzA, htop, add_top])
    dsimp only [m]
    rw [κ.meanSetHittingTime_eq_one_add_lintegral hA hzA,
      ENNReal.toReal_add ENNReal.one_ne_top hlint_ne, ENNReal.toReal_one,
      integral_toReal (κ.measurable_meanSetHittingTime hA).aemeasurable
        (Filter.Eventually.of_forall fun y ↦ (hmean y).lt_top)]
  have hhit : ∀ z : S, markovChainLaw (Measure.dirac z) κ
      {ω | Function.hittingAfter ω (∅ ∪ A) 0 ≠ ⊤} = 1 := fun z ↦ by
    rw [Set.empty_union]
    exact κ.hittingAfter_ne_top_of_meanSetHittingTime_ne_top hA (hmean z)
  have hw := κ.eq_hitBeforeProb_of_bounded MeasurableSet.empty hA (Set.empty_disjoint A) hhit
    (u := fun z ↦ v z - m z) (hv.sub hm_meas)
    ⟨3 * M, fun z ↦ (abs_sub _ _).trans (by linarith [hM z, hm_bdd z])⟩
    (fun _ hx ↦ absurd hx (Set.notMem_empty _))
    (fun z hzA ↦ by
      dsimp only [m]
      rw [hzero z hzA, κ.meanSetHittingTime_eq_zero_of_mem hA hzA, ENNReal.toReal_zero, sub_self])
    (fun z hzA ↦ by
      have hzA' : z ∉ A := fun h ↦ hzA (Or.inr h)
      rw [integral_sub (hint_v z) (hint_m z), heq z hzA', hm_poiss z hzA']; ring)
    x
  rw [κ.hitBeforeProb_empty_left A x] at hw
  exact sub_eq_zero.mp hw

end Uniqueness

end Kernel

end ProbabilityTheory

end
