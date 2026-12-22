module

public import Mathlib.Probability.Kernel.Basic
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Independence.InfinitePi

/-!
# Countable Mark-Driven Jump Processes and Competing Exponential Clocks

This module develops the canonical product clock probability space and single-step competing
exponential clock laws for mark-driven continuous-time Markov jump processes, under standard Lean
axioms.

## Main declarations

* `ProbabilityTheory.JumpClockSpace`, `ProbabilityTheory.jumpClockStepMeasure`,
  `ProbabilityTheory.markJumpClockMeasure`, `ProbabilityTheory.shiftJumpClock`,
  `ProbabilityTheory.mapJumpClock`: canonical step and trajectory exponential clock spaces,
  measure-preserving step shifts, and mark permutations.
* `ProbabilityTheory.DependsOnPrefix`, `ProbabilityTheory.IsPrefixMeasurableSet`,
  `ProbabilityTheory.markJumpClockMeasure_stepStopping_inter`: prefix measurability and
  step-stopping independence on `JumpClockSpace`.
* `ProbabilityTheory.MarkJumpProcess`: mark-driven jump specification with positive rates,
  `totalRate`, `generator`, `embeddedKernel`, `scaledClock`, `stepHold`, and `stepMark`, together
  with exact competing-clock joint and marginal laws.

## References

* Felipe Penafiel, Kádmo Laxa, *Metastability and phase transition in a social network model
  with multiple opinions*, arXiv:2607.19651 (2026) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

universe u v u₁ u₂ v₁ v₂

/-! ### Canonical competing-exponential clock probability space -/

/-- Canonical sample space `ℕ → ι → ℝ` of countable sequences of mark-indexed real clock
readings, endowed with the product measurable space. -/
abbrev JumpClockSpace (ι : Type v) : Type v := ℕ → ι → ℝ

/-- Single-step product law of independent rate-`1` exponential clocks indexed by `ι`. -/
noncomputable def jumpClockStepMeasure (ι : Type v) : Measure (ι → ℝ) :=
  Measure.infinitePi fun _ : ι ↦ expMeasure 1

theorem jumpClockStepMeasure_def (ι : Type v) :
    jumpClockStepMeasure ι = Measure.infinitePi fun _ : ι ↦ expMeasure 1 := by rfl

private instance instIsProbabilityMeasureExpOne : IsProbabilityMeasure (expMeasure 1) :=
  isProbabilityMeasure_expMeasure zero_lt_one

/-- The single-step competing-clock measure is a probability measure. -/
instance isProbabilityMeasure_jumpClockStepMeasure (ι : Type v) :
    IsProbabilityMeasure (jumpClockStepMeasure ι) := by
  rw [jumpClockStepMeasure_def]; infer_instance

/-- Canonical product probability measure on `JumpClockSpace ι` making all step-clock vectors
independent with law `jumpClockStepMeasure ι`. -/
noncomputable def markJumpClockMeasure (ι : Type v) : Measure (JumpClockSpace ι) :=
  Measure.infinitePi fun _ : ℕ ↦ jumpClockStepMeasure ι

theorem markJumpClockMeasure_def (ι : Type v) :
    markJumpClockMeasure ι = Measure.infinitePi fun _ : ℕ ↦ jumpClockStepMeasure ι := by rfl

/-- The canonical trajectory clock measure is a probability measure. -/
instance isProbabilityMeasure_markJumpClockMeasure (ι : Type v) :
    IsProbabilityMeasure (markJumpClockMeasure ι) := by
  rw [markJumpClockMeasure_def]; infer_instance

/-- Under `jumpClockStepMeasure ι`, each coordinate clock `w ↦ w i` has law `expMeasure 1`. -/
theorem hasLaw_eval_jumpClockStepMeasure {ι : Type v} (i : ι) :
    HasLaw (fun w : ι → ℝ ↦ w i) (expMeasure 1) (jumpClockStepMeasure ι) :=
  ⟨(measurable_pi_apply i).aemeasurable,
    by rw [jumpClockStepMeasure_def]; exact Measure.infinitePi_map_eval (μ := fun _ ↦ _) i⟩

/-- Under `markJumpClockMeasure ι`, the `m`-th step clock vector has law
`jumpClockStepMeasure ι`. -/
theorem hasLaw_eval_markJumpClockMeasure {ι : Type v} (m : ℕ) :
    HasLaw (fun ω : JumpClockSpace ι ↦ ω m) (jumpClockStepMeasure ι)
      (markJumpClockMeasure ι) :=
  ⟨(measurable_pi_apply m).aemeasurable,
    by rw [markJumpClockMeasure_def]; exact Measure.infinitePi_map_eval (μ := fun _ ↦ _) m⟩

/-- Discrete shift of the clock sequence by `k` jump steps. -/
def shiftJumpClock {ι : Type v} (k : ℕ) (ω : JumpClockSpace ι) (n : ℕ) : ι → ℝ := ω (n + k)

theorem shiftJumpClock_def {ι : Type v} (k : ℕ) :
    shiftJumpClock (ι := ι) k = fun ω n ↦ ω (n + k) := by rfl

@[simp, grind =] theorem shiftJumpClock_apply {ι : Type v} (k : ℕ) (ω : JumpClockSpace ι)
    (n : ℕ) : shiftJumpClock k ω n = ω (n + k) := by rfl

@[simp, grind =] theorem shiftJumpClock_zero {ι : Type v} (ω : JumpClockSpace ι) :
    shiftJumpClock 0 ω = ω := by ext n i; simp

theorem shiftJumpClock_add {ι : Type v} (k m : ℕ) (ω : JumpClockSpace ι) :
    shiftJumpClock k (shiftJumpClock m ω) = shiftJumpClock (k + m) ω := by
  ext n i; simp [Nat.add_assoc]

/-- `shiftJumpClock k` is measurable on `JumpClockSpace ι`. -/
theorem measurable_shiftJumpClock {ι : Type v} (k : ℕ) :
    Measurable (shiftJumpClock (ι := ι) k) :=
  Measurable.of_eval fun n ↦ measurable_pi_apply (n + k)

/-- Joint law of the `k`-step prefix and the post-`k` shifted clock trajectory under
`markJumpClockMeasure ι`. -/
theorem map_prefix_prod_shiftJumpClock {ι : Type v} (k : ℕ) :
    (markJumpClockMeasure ι).map (fun ω ↦ (fun j : Fin k ↦ ω j, shiftJumpClock k ω)) =
      ((markJumpClockMeasure ι).map fun ω (j : Fin k) ↦ ω j).prod (markJumpClockMeasure ι) := by
  have hg : Function.Injective (fun n : ℕ ↦ n + k) := fun _ _ h ↦ Nat.add_right_cancel h
  have hdisj : Disjoint (Set.range fun j : Fin k ↦ j.val) (Set.range fun n : ℕ ↦ n + k) := by
    rw [Set.disjoint_left]; rintro _ ⟨j, rfl⟩ ⟨n, hn⟩; dsimp at hn; have := j.isLt; omega
  simpa [markJumpClockMeasure_def, shiftJumpClock_def] using
    TauCeti.Probability.infinitePi_map_pair_comp (fun _ : ℕ ↦ jumpClockStepMeasure ι) hg hdisj

/-- `shiftJumpClock k` preserves `markJumpClockMeasure ι`. -/
theorem measurePreserving_shiftJumpClock {ι : Type v} (k : ℕ) :
    MeasurePreserving (shiftJumpClock (ι := ι) k)
      (markJumpClockMeasure ι) (markJumpClockMeasure ι) :=
  ⟨measurable_shiftJumpClock k, by
    rw [markJumpClockMeasure_def]
    exact Measure.map_infinitePi_infinitePi_of_inj fun _ _ h ↦ Nat.add_right_cancel h⟩

/-- The first `k` step-clock vectors and `shiftJumpClock k` are independent under
`markJumpClockMeasure ι`. -/
theorem indepFun_prefix_shiftJumpClock {ι : Type v} (k : ℕ) :
    IndepFun (fun ω : JumpClockSpace ι ↦ fun j : Fin k ↦ ω j)
      (shiftJumpClock k) (markJumpClockMeasure ι) := by
  have hpre : Measurable fun ω : JumpClockSpace ι ↦ fun j : Fin k ↦ ω j :=
    Measurable.of_eval fun j : Fin k ↦ measurable_pi_apply j.val
  rw [indepFun_iff_map_prod_eq_prod_map_map hpre.aemeasurable
    (measurable_shiftJumpClock k).aemeasurable]
  simpa [(measurePreserving_shiftJumpClock (ι := ι) k).map_eq] using
    map_prefix_prod_shiftJumpClock (ι := ι) k

/-- Relabeling of mark coordinates on `JumpClockSpace` induced by `eι : ι₁ ≃ ι₂`. -/
def mapJumpClock {ι₁ : Type v₁} {ι₂ : Type v₂} (eι : ι₁ ≃ ι₂)
    (ω : JumpClockSpace ι₁) (n : ℕ) (j : ι₂) : ℝ := ω n (eι.symm j)

theorem mapJumpClock_def {ι₁ : Type v₁} {ι₂ : Type v₂} (eι : ι₁ ≃ ι₂) :
    mapJumpClock eι = fun ω n j ↦ ω n (eι.symm j) := by rfl

@[simp, grind =] theorem mapJumpClock_apply {ι₁ : Type v₁} {ι₂ : Type v₂} (eι : ι₁ ≃ ι₂)
    (ω : JumpClockSpace ι₁) (n : ℕ) (j : ι₂) : mapJumpClock eι ω n j = ω n (eι.symm j) := by rfl

/-- `mapJumpClock eι` is measurable. -/
theorem measurable_mapJumpClock {ι₁ : Type v₁} {ι₂ : Type v₂} (eι : ι₁ ≃ ι₂) :
    Measurable (mapJumpClock eι) :=
  Measurable.of_eval fun n ↦ Measurable.of_eval fun j ↦
    (measurable_pi_apply (eι.symm j)).comp (measurable_pi_apply n)

private theorem measurePreserving_step_equiv {ι₁ : Type v₁} {ι₂ : Type v₂} (eι : ι₁ ≃ ι₂) :
    MeasurePreserving (fun (w : ι₁ → ℝ) (j : ι₂) ↦ w (eι.symm j))
      (jumpClockStepMeasure ι₁) (jumpClockStepMeasure ι₂) :=
  ⟨Measurable.of_eval fun j ↦ measurable_pi_apply (eι.symm j), by
    rw [jumpClockStepMeasure_def, jumpClockStepMeasure_def]
    exact Measure.map_infinitePi_infinitePi_of_inj eι.symm.injective⟩

/-- `mapJumpClock eι` is measure-preserving from `markJumpClockMeasure ι₁` to
`markJumpClockMeasure ι₂`. -/
theorem measurePreserving_mapJumpClock {ι₁ : Type v₁} {ι₂ : Type v₂} (eι : ι₁ ≃ ι₂) :
    MeasurePreserving (mapJumpClock eι) (markJumpClockMeasure ι₁) (markJumpClockMeasure ι₂) := by
  refine ⟨measurable_mapJumpClock eι, ?_⟩
  rw [markJumpClockMeasure_def, markJumpClockMeasure_def, mapJumpClock_def]
  have hf : Measurable fun (w : ι₁ → ℝ) (j : ι₂) ↦ w (eι.symm j) :=
    Measurable.of_eval fun j ↦ measurable_pi_apply (eι.symm j)
  simpa [(measurePreserving_step_equiv eι).map_eq] using
    Measure.infinitePi_map_pi (μ := fun _ : ℕ ↦ jumpClockStepMeasure ι₁) fun _ ↦ hf

/-- A trajectory observable `f : JumpClockSpace ι → α` depends only on the first `k` jump-clock
vectors when it factors through `fun ω (j : Fin k) ↦ ω j`. -/
def DependsOnPrefix {ι : Type v} {α : Type*} (k : ℕ) (f : JumpClockSpace ι → α) : Prop :=
  ∃ g : (Fin k → ι → ℝ) → α, ∀ ω, f ω = g (fun j ↦ ω j)

theorem dependsOnPrefix_def {ι : Type v} {α : Type*} (k : ℕ) (f : JumpClockSpace ι → α) :
    DependsOnPrefix k f = ∃ g : (Fin k → ι → ℝ) → α, ∀ ω, f ω = g (fun j ↦ ω j) := by rfl

@[simp, grind =] theorem dependsOnPrefix_iff {ι : Type v} {α : Type*} {k : ℕ}
    {f : JumpClockSpace ι → α} :
    DependsOnPrefix k f ↔ ∃ g : (Fin k → ι → ℝ) → α, ∀ ω, f ω = g (fun j ↦ ω j) := by rfl

/-- An event `F : Set (JumpClockSpace ι)` is `k`-prefix measurable if it is the preimage of a
measurable set in `Fin k → ι → ℝ` along `fun ω (j : Fin k) ↦ ω j`. -/
def IsPrefixMeasurableSet {ι : Type v} (k : ℕ) (F : Set (JumpClockSpace ι)) : Prop :=
  ∃ A : Set (Fin k → ι → ℝ), MeasurableSet A ∧ F = (fun ω (j : Fin k) ↦ ω j) ⁻¹' A

theorem isPrefixMeasurableSet_def {ι : Type v} (k : ℕ) (F : Set (JumpClockSpace ι)) :
    IsPrefixMeasurableSet k F =
      ∃ A : Set (Fin k → ι → ℝ), MeasurableSet A ∧ F = (fun ω (j : Fin k) ↦ ω j) ⁻¹' A := by rfl

@[simp, grind =] theorem isPrefixMeasurableSet_iff {ι : Type v} {k : ℕ}
    {F : Set (JumpClockSpace ι)} : IsPrefixMeasurableSet k F ↔
      ∃ A : Set (Fin k → ι → ℝ), MeasurableSet A ∧ F = (fun ω (j : Fin k) ↦ ω j) ⁻¹' A := by rfl

theorem IsPrefixMeasurableSet.measurableSet {ι : Type v} {k : ℕ} {F : Set (JumpClockSpace ι)}
    (hF : IsPrefixMeasurableSet k F) : MeasurableSet F := by
  rcases hF with ⟨A, hA, rfl⟩
  exact hA.preimage (Measurable.of_eval fun j : Fin k ↦ measurable_pi_apply j.val)

theorem IsPrefixMeasurableSet.mono_le {ι : Type v} {k m : ℕ} (hkm : k ≤ m)
    {F : Set (JumpClockSpace ι)} (hF : IsPrefixMeasurableSet k F) :
    IsPrefixMeasurableSet m F := by
  rcases hF with ⟨A, hA, rfl⟩
  exact ⟨(fun (p : Fin m → ι → ℝ) (j : Fin k) ↦ p ⟨j.val, j.isLt.trans_le hkm⟩) ⁻¹' A,
    hA.preimage (Measurable.of_eval fun j : Fin k ↦
      measurable_pi_apply (⟨j.val, j.isLt.trans_le hkm⟩ : Fin m)), rfl⟩

theorem IsPrefixMeasurableSet.inter {ι : Type v} {k : ℕ} {F₁ F₂ : Set (JumpClockSpace ι)}
    (h₁ : IsPrefixMeasurableSet k F₁) (h₂ : IsPrefixMeasurableSet k F₂) :
    IsPrefixMeasurableSet k (F₁ ∩ F₂) := by
  rcases h₁ with ⟨A₁, hA₁, rfl⟩; rcases h₂ with ⟨A₂, hA₂, rfl⟩; exact ⟨A₁ ∩ A₂, hA₁.inter hA₂, rfl⟩

theorem isPrefixMeasurableSet_biInter {ι : Type v} {α : Type*} {k : ℕ} (s : Finset α)
    {F : α → Set (JumpClockSpace ι)} (hF : ∀ a ∈ s, IsPrefixMeasurableSet k (F a)) :
    IsPrefixMeasurableSet k (⋂ a ∈ s, F a) := by
  classical
  induction s using Finset.cons_induction with
  | empty => exact ⟨Set.univ, MeasurableSet.univ, by simp⟩
  | cons a s _ ih =>
    rw [Finset.cons_eq_insert, show (⋂ x ∈ insert a s, F x) = F a ∩ ⋂ x ∈ s, F x by ext ω; simp]
    exact (hF a (Finset.mem_cons_self a s)).inter
      (ih fun b hb ↦ hF b (Finset.mem_cons.mpr (Or.inr hb)))

/-- Exact factorization of `markJumpClockMeasure ι` between any `k`-prefix measurable event `F` and
any measurable post-`k` event `shiftJumpClock k ⁻¹' B`. -/
theorem markJumpClockMeasure_inter_preimage_shiftJumpClock {ι : Type v} {k : ℕ}
    {F : Set (JumpClockSpace ι)} (hF : IsPrefixMeasurableSet k F)
    {B : Set (JumpClockSpace ι)} (hB : MeasurableSet B) :
    markJumpClockMeasure ι (F ∩ shiftJumpClock k ⁻¹' B) =
      markJumpClockMeasure ι F * markJumpClockMeasure ι B := by
  rcases hF with ⟨A, hA, rfl⟩
  rw [(indepFun_iff_measure_inter_preimage_eq_mul.mp (indepFun_prefix_shiftJumpClock (ι := ι) k))
    A B hA hB, (measurePreserving_shiftJumpClock (ι := ι) k).measure_preimage hB.nullMeasurableSet]

/-- Step-stopping Strong Markov factorization on `JumpClockSpace ι`: for any `τ : JumpClockSpace ι →
ℕ∞`, any `k`-prefix measurable event `F ⊆ {ω | τ ω = k}`, and any measurable post-stopping event
`B`, shifting by `(τ ω).toNat` is independent of `F` and distributed as `markJumpClockMeasure ι`. -/
theorem markJumpClockMeasure_stepStopping_inter {ι : Type v} (τ : JumpClockSpace ι → ℕ∞) (k : ℕ)
    {F : Set (JumpClockSpace ι)} (hFsub : F ⊆ {ω | τ ω = (k : ℕ∞)})
    (hF : IsPrefixMeasurableSet k F) {B : Set (JumpClockSpace ι)} (hB : MeasurableSet B) :
    markJumpClockMeasure ι (F ∩ (fun ω ↦ shiftJumpClock (τ ω).toNat ω) ⁻¹' B) =
      markJumpClockMeasure ι F * markJumpClockMeasure ι B := by
  rw [show F ∩ (fun ω ↦ shiftJumpClock (τ ω).toNat ω) ⁻¹' B = F ∩ shiftJumpClock k ⁻¹' B by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage]
    exact and_congr_right fun hω ↦ by have hτ : τ ω = (k : ℕ∞) := hFsub hω; simp [hτ]]
  exact markJumpClockMeasure_inter_preimage_shiftJumpClock hF hB

/-! ### Mark-driven jump processes and competing exponential clocks -/

/-- Generator data of a mark-driven jump process on state space `S` with mark space `ι`, assigning
to each mark `i : ι` and state `s : S` a post-jump state `step i s` and a strictly positive firing
rate `rate s i > 0`. -/
@[ext]
structure MarkJumpProcess (S : Type u) (ι : Type v) where
  /-- Post-jump state after mark `i` fires from state `s`. -/
  step : ι → S → S
  /-- Firing rate of mark `i` in state `s`. -/
  rate : S → ι → ℝ
  /-- Every mark has strictly positive firing rate in every state. -/
  rate_pos : ∀ s i, 0 < rate s i

namespace MarkJumpProcess

section Basic

variable {S : Type u} {ι : Type v}

/-- Total exit rate `∑ i, M.rate s i` from state `s`. -/
def totalRate [Fintype ι] (M : MarkJumpProcess S ι) (s : S) : ℝ := ∑ i : ι, M.rate s i

theorem totalRate_def [Fintype ι] (M : MarkJumpProcess S ι) :
    M.totalRate = fun s ↦ ∑ i : ι, M.rate s i := by rfl

@[simp, grind =] theorem totalRate_apply [Fintype ι] (M : MarkJumpProcess S ι) (s : S) :
    M.totalRate s = ∑ i : ι, M.rate s i := by rfl

/-- Total exit rate is strictly positive in every state when the mark set is nonempty. -/
theorem totalRate_pos [Fintype ι] [Nonempty ι] (M : MarkJumpProcess S ι) (s : S) :
    0 < M.totalRate s := Finset.sum_pos (fun i _ ↦ M.rate_pos s i) Finset.univ_nonempty

theorem rate_le_totalRate [Fintype ι] (M : MarkJumpProcess S ι) (s : S) (i : ι) :
    M.rate s i ≤ M.totalRate s :=
  Finset.single_le_sum (fun j _ ↦ (M.rate_pos s j).le) (Finset.mem_univ i)

/-- Discrete-generator action `(Lf)(s) = ∑ i, rate s i * (f (step i s) - f s)`. -/
def generator [Fintype ι] (M : MarkJumpProcess S ι) (f : S → ℝ) (s : S) : ℝ :=
  ∑ i : ι, M.rate s i * (f (M.step i s) - f s)

theorem generator_def [Fintype ι] (M : MarkJumpProcess S ι) (f : S → ℝ) :
    M.generator f = fun s ↦ ∑ i : ι, M.rate s i * (f (M.step i s) - f s) := by rfl

@[simp, grind =] theorem generator_apply [Fintype ι] (M : MarkJumpProcess S ι) (f : S → ℝ)
    (s : S) : M.generator f s = ∑ i : ι, M.rate s i * (f (M.step i s) - f s) := by rfl

/-- Embedded one-step transition kernel on a discrete measurable state space, weighting `M.step i s`
by `M.rate s i / M.totalRate s`. -/
noncomputable def embeddedKernel [MeasurableSpace S] [DiscreteMeasurableSpace S] [Fintype ι]
    (M : MarkJumpProcess S ι) : Kernel S S where
  toFun s := ∑ i : ι, ENNReal.ofReal (M.rate s i / M.totalRate s) • Measure.dirac (M.step i s)
  measurable' := Measurable.of_discrete

theorem embeddedKernel_def [MeasurableSpace S] [DiscreteMeasurableSpace S] [Fintype ι]
    (M : MarkJumpProcess S ι) : (M.embeddedKernel : S → Measure S) = fun s ↦
      ∑ i : ι, ENNReal.ofReal (M.rate s i / M.totalRate s) • Measure.dirac (M.step i s) := by rfl

@[simp, grind =] theorem embeddedKernel_apply [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [Fintype ι] (M : MarkJumpProcess S ι) (s : S) : M.embeddedKernel s =
      ∑ i : ι, ENNReal.ofReal (M.rate s i / M.totalRate s) • Measure.dirac (M.step i s) := by rfl

private theorem finset_sum_measure_apply {α : Type*} [MeasurableSpace α] {β : Type*}
    (s : Finset β) (μ : β → Measure α) (A : Set α) : (∑ b ∈ s, μ b) A = ∑ b ∈ s, μ b A := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => simp only [Finset.sum_cons, FunLike.coe_add, Pi.add_apply, ih]

/-- Evaluation of `M.embeddedKernel s` on any subset `A : Set S`. -/
theorem embeddedKernel_apply' [MeasurableSpace S] [DiscreteMeasurableSpace S] [Fintype ι]
    (M : MarkJumpProcess S ι) (s : S) (A : Set S) : M.embeddedKernel s A =
      ∑ i : ι, A.indicator (fun _ ↦ ENNReal.ofReal (M.rate s i / M.totalRate s)) (M.step i s) := by
  rw [embeddedKernel_apply, finset_sum_measure_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_apply, Measure.dirac_apply' _ (DiscreteMeasurableSpace.forall_measurableSet A)]
  by_cases h : M.step i s ∈ A <;> simp [h]

/-- Evaluation of `M.embeddedKernel s` on a singleton `{s'}`. -/
theorem embeddedKernel_singleton [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [Fintype ι] [Nonempty ι] (M : MarkJumpProcess S ι) (s s' : S) :
    M.embeddedKernel s {s'} = ENNReal.ofReal
      ((∑ i : ι, ({s'} : Set S).indicator (fun _ ↦ M.rate s i) (M.step i s)) / M.totalRate s) := by
  rw [embeddedKernel_apply', Finset.sum_div, ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by
    by_cases h : M.step i s ∈ ({s'} : Set S)
    · rw [Set.indicator_of_mem h]; exact div_nonneg (M.rate_pos s i).le (M.totalRate_pos s).le
    · simp [h]]
  exact Finset.sum_congr rfl fun i _ ↦ by by_cases h : M.step i s = s' <;> simp [h]

/-- `M.embeddedKernel` is a Markov kernel whenever `ι` is nonempty. -/
instance isMarkovKernel_embeddedKernel [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [Fintype ι] [Nonempty ι] (M : MarkJumpProcess S ι) : IsMarkovKernel M.embeddedKernel :=
  ⟨fun s ↦ ⟨by
    rw [embeddedKernel_apply']; simp only [Set.indicator_univ]
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦
        div_nonneg (M.rate_pos s i).le (M.totalRate_pos s).le,
      ← Finset.sum_div, ← totalRate_apply, div_self (M.totalRate_pos s).ne', ENNReal.ofReal_one]⟩⟩

/-- Rate-rescaled non-negative clock reading `max (w i) 0 / M.rate s i` for mark `i` in
state `s`. -/
noncomputable def scaledClock (M : MarkJumpProcess S ι) (s : S) (w : ι → ℝ) (i : ι) : ℝ :=
  max (w i) 0 / M.rate s i

theorem scaledClock_def (M : MarkJumpProcess S ι) (s : S) :
    M.scaledClock s = fun w i ↦ max (w i) 0 / M.rate s i := by rfl

@[simp, grind =] theorem scaledClock_apply (M : MarkJumpProcess S ι) (s : S) (w : ι → ℝ) (i : ι) :
    M.scaledClock s w i = max (w i) 0 / M.rate s i := by rfl

theorem scaledClock_nonneg (M : MarkJumpProcess S ι) (s : S) (w : ι → ℝ) (i : ι) :
    0 ≤ M.scaledClock s w i := div_nonneg (le_max_right _ _) (M.rate_pos s i).le

theorem measurable_scaledClock (M : MarkJumpProcess S ι) (s : S) (i : ι) :
    Measurable (fun w : ι → ℝ ↦ M.scaledClock s w i) := by
  simpa only [scaledClock_apply] using
    ((measurable_pi_apply i).max
      (measurable_const : Measurable fun _ : ι → ℝ ↦ (0 : ℝ))).div_const (M.rate s i)

/-- Positivity comparison for `M.scaledClock s w i` at nonnegative thresholds `t ≥ 0`. -/
theorem lt_scaledClock_iff_of_nonneg (M : MarkJumpProcess S ι) (s : S) (w : ι → ℝ) (i : ι)
    {t : ℝ} (ht : 0 ≤ t) : t < M.scaledClock s w i ↔ M.rate s i * t < w i := by
  rw [scaledClock_apply, lt_div_iff₀ (M.rate_pos s i), mul_comm t]
  have hrt : 0 ≤ M.rate s i * t := mul_nonneg (M.rate_pos s i).le ht
  refine ⟨fun h ↦ ?_, fun h ↦ h.trans_le (le_max_left _ _)⟩
  rcases le_or_gt (w i) 0 with hw | hw
  · rw [max_eq_right hw] at h; linarith
  · rwa [max_eq_left hw.le] at h

/-- Single-step holding time `min_{i : ι} scaledClock s w i` in state `s`. -/
noncomputable def stepHold [Fintype ι] [Nonempty ι] (M : MarkJumpProcess S ι)
    (s : S) (w : ι → ℝ) : ℝ := Finset.univ.inf' Finset.univ_nonempty (M.scaledClock s w)

theorem stepHold_def [Fintype ι] [Nonempty ι] (M : MarkJumpProcess S ι) (s : S) :
    M.stepHold s = fun w ↦ Finset.univ.inf' Finset.univ_nonempty (M.scaledClock s w) := by rfl

@[simp, grind =] theorem stepHold_apply [Fintype ι] [Nonempty ι] (M : MarkJumpProcess S ι)
    (s : S) (w : ι → ℝ) :
    M.stepHold s w = Finset.univ.inf' Finset.univ_nonempty (M.scaledClock s w) := by rfl

theorem stepHold_le_scaledClock [Fintype ι] [Nonempty ι] (M : MarkJumpProcess S ι)
    (s : S) (w : ι → ℝ) (i : ι) : M.stepHold s w ≤ M.scaledClock s w i := by
  rw [stepHold_apply]; exact Finset.inf'_le _ (Finset.mem_univ i)

theorem stepHold_nonneg [Fintype ι] [Nonempty ι] (M : MarkJumpProcess S ι) (s : S) (w : ι → ℝ) :
    0 ≤ M.stepHold s w := by
  rw [stepHold_apply, Finset.le_inf'_iff]; exact fun i _ ↦ M.scaledClock_nonneg s w i

theorem lt_stepHold_iff [Fintype ι] [Nonempty ι] (M : MarkJumpProcess S ι)
    (s : S) (w : ι → ℝ) {t : ℝ} : t < M.stepHold s w ↔ ∀ i : ι, t < M.scaledClock s w i := by
  simp [stepHold_apply, Finset.lt_inf'_iff]

theorem measurable_stepHold [Fintype ι] [Nonempty ι] (M : MarkJumpProcess S ι) (s : S) :
    Measurable (M.stepHold s) := by
  classical
  have hmeas : ∀ B : Finset ι, ∀ hB : B.Nonempty,
      Measurable fun w : ι → ℝ ↦ B.inf' hB (M.scaledClock s w) := fun B ↦ by
    induction B using Finset.cons_induction with
    | empty => intro hB; exact absurd hB Finset.not_nonempty_empty
    | cons a B _ ih =>
      intro _; rcases B.eq_empty_or_nonempty with rfl | hBne
      · simpa using M.measurable_scaledClock s a
      · simpa only [Finset.inf'_cons hBne] using (M.measurable_scaledClock s a).min (ih hBne)
  simpa only [stepHold_def] using hmeas Finset.univ Finset.univ_nonempty

private noncomputable def minClockFinset [Fintype ι] [Nonempty ι] (M : MarkJumpProcess S ι)
    (s : S) (w : ι → ℝ) : Finset (Fin (Fintype.card ι)) :=
  (@Finset.filter ι (fun i ↦ M.scaledClock s w i = M.stepHold s w)
    (Classical.decPred _) Finset.univ).image (Fintype.equivFin ι)

private theorem minClockFinset_nonempty [Fintype ι] [Nonempty ι] (M : MarkJumpProcess S ι)
    (s : S) (w : ι → ℝ) : (minClockFinset M s w).Nonempty := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (M.scaledClock s w)
  exact ⟨Fintype.equivFin ι i, Finset.mem_image.mpr
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by rw [stepHold_apply, ← hi]⟩, rfl⟩⟩

/-- Winning mark achieving `M.stepHold s w`, breaking ties deterministically via
`Fintype.equivFin ι`. -/
noncomputable def stepMark [Fintype ι] [Nonempty ι] (M : MarkJumpProcess S ι)
    (s : S) (w : ι → ℝ) : ι :=
  (Fintype.equivFin ι).symm ((minClockFinset M s w).min' (minClockFinset_nonempty M s w))

/-- The chosen winning mark attains the minimum rescaled clock `M.stepHold s w`. -/
theorem scaledClock_stepMark [Fintype ι] [Nonempty ι] (M : MarkJumpProcess S ι)
    (s : S) (w : ι → ℝ) : M.scaledClock s w (M.stepMark s w) = M.stepHold s w := by
  have hmem := Finset.min'_mem (minClockFinset M s w) (minClockFinset_nonempty M s w)
  unfold minClockFinset at hmem
  rcases Finset.mem_image.mp hmem with ⟨i, hi, heq⟩
  have hsymm : M.stepMark s w = i := by
    unfold stepMark minClockFinset; rw [← heq, Equiv.symm_apply_apply]
  rw [hsymm]; exact (Finset.mem_filter.mp hi).2

/-- Whenever mark `i₀` has strictly smaller rescaled clock than all other marks, `stepMark` selects
`i₀` regardless of the tie-breaking enumeration. -/
theorem stepMark_eq_of_lt [Fintype ι] [Nonempty ι] (M : MarkJumpProcess S ι)
    (s : S) (w : ι → ℝ) {i₀ : ι}
    (hlt : ∀ j : ι, j ≠ i₀ → M.scaledClock s w i₀ < M.scaledClock s w j) :
    M.stepMark s w = i₀ := by
  by_contra hne
  linarith [hlt _ hne, M.scaledClock_stepMark s w ▸ M.stepHold_le_scaledClock s w i₀]

theorem measurableSet_stepMark_eq [Fintype ι] [Nonempty ι] (M : MarkJumpProcess S ι)
    (s : S) (i : ι) : MeasurableSet {w : ι → ℝ | M.stepMark s w = i} := by
  classical
  let e := Fintype.equivFin ι
  rw [show {w : ι → ℝ | M.stepMark s w = i} = {w | M.scaledClock s w i = M.stepHold s w} ∩
      ⋂ j ∈ Finset.univ.filter (fun j : ι ↦ e j < e i),
        {w | M.scaledClock s w j ≠ M.stepHold s w} by
    ext w; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_filter,
      Finset.mem_univ, true_and]
    refine ⟨fun hw ↦ ⟨hw ▸ M.scaledClock_stepMark s w, fun j hj hjeq ↦ ?_⟩, fun ⟨hieq, hlt⟩ ↦ ?_⟩
    · have hmin : (minClockFinset M s w).min' (minClockFinset_nonempty M s w) = e i := by
        simpa [e, stepMark] using congrArg e hw
      exact not_lt_of_ge (hmin ▸ Finset.min'_le _ _ (Finset.mem_image.mpr
        ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjeq⟩, rfl⟩)) hj
    · have himem : e i ∈ minClockFinset M s w :=
        Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hieq⟩, rfl⟩
      have hmin : (minClockFinset M s w).min' (minClockFinset_nonempty M s w) = e i :=
        le_antisymm (Finset.min'_le _ _ himem) (Finset.le_min' _ _ _ fun k hk ↦ by
          rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
          by_contra hnotle; exact hlt j (lt_of_not_ge hnotle) (Finset.mem_filter.mp hj).2)
      change e.symm ((minClockFinset M s w).min' _) = i; rw [hmin, Equiv.symm_apply_apply]]
  exact (measurableSet_eq_fun (M.measurable_scaledClock s i) (M.measurable_stepHold s)).inter
    (Finset.measurableSet_biInter _ fun j _ ↦
      (measurableSet_eq_fun (M.measurable_scaledClock s j) (M.measurable_stepHold s)).compl)

/-- `M.stepMark s` is measurable for any measurable space structure on `ι`. -/
theorem measurable_stepMark [Fintype ι] [Nonempty ι] [MeasurableSpace ι]
    (M : MarkJumpProcess S ι) (s : S) : Measurable (M.stepMark s) := by
  classical
  intro B _
  rw [show M.stepMark s ⁻¹' B = ⋃ i ∈ Finset.univ.filter (· ∈ B), {w | M.stepMark s w = i} by
    ext w; simp]
  exact Finset.measurableSet_biUnion _ fun i _ ↦ M.measurableSet_stepMark_eq s i

end Basic

/-! ### Competing exponential clock joint law -/

section CompetingClocks

private theorem ae_clock_pos {ι : Type v} [Finite ι] :
    ∀ᵐ w ∂jumpClockStepMeasure ι, ∀ i : ι, 0 < w i :=
  eventually_all.mpr fun i ↦
    TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (hasLaw_eval_jumpClockStepMeasure i)

/-- Under `markJumpClockMeasure ι`, every coordinate clock `ω m i` is almost surely strictly
positive. -/
theorem ae_traj_clock_pos {ι : Type v} [Finite ι] :
    ∀ᵐ ω ∂markJumpClockMeasure ι, ∀ (m : ℕ) (i : ι), 0 < ω m i :=
  eventually_countable_forall.mpr fun m ↦ eventually_all.mpr fun i ↦
    TauCeti.Probability.ae_pos_of_hasLaw_expMeasure
      ⟨((measurable_pi_apply i).comp (measurable_pi_apply m)).aemeasurable, by
        rw [show (fun ω : JumpClockSpace ι ↦ ω m i) = (fun w : ι → ℝ ↦ w i) ∘ (fun ω ↦ ω m)
          from rfl, ← Measure.map_map (measurable_pi_apply i) (measurable_pi_apply m),
          (hasLaw_eval_markJumpClockMeasure (ι := ι) m).map_eq]
        exact (hasLaw_eval_jumpClockStepMeasure i).map_eq⟩

/-- Memoryless shift identity for restricted exponential measures: restricting `expMeasure r` to
`(a, ∞)` (`a ≥ 0`) and shifting by `x ↦ x - a` gives `exp(-(r * a)) • expMeasure r`. -/
theorem map_sub_restrict_expMeasure {r a : ℝ} (hr : 0 < r) (ha : 0 ≤ a) :
    ((expMeasure r).restrict (Ioi a)).map (fun x ↦ x - a) =
      ENNReal.ofReal (Real.exp (-(r * a))) • expMeasure r := by
  have hma : expMeasure r (Ioi a) = ENNReal.ofReal (Real.exp (-(r * a))) := by
    rw [TauCeti.Probability.measure_Ioi_expMeasure hr, ite_eq_left_iff.mpr fun h ↦ absurd ha h]
  have hrest : (expMeasure r).restrict (Ioi a) =
      expMeasure r (Ioi a) • cond (expMeasure r) (Ioi a) := by
    change _ = expMeasure r (Ioi a) • ((expMeasure r (Ioi a))⁻¹ • (expMeasure r).restrict (Ioi a))
    rw [smul_smul, ENNReal.mul_inv_cancel
      (hma ▸ (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne') (hma ▸ ENNReal.ofReal_ne_top), one_smul]
  rw [hrest, Measure.map_smul _ (by fun_prop),
    TauCeti.Probability.map_sub_cond_expMeasure hr ha, hma]

private theorem setLIntegral_Ioi_exp_neg_mul_expMeasure_one {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) :
    ∫⁻ x in Ioi a, ENNReal.ofReal (Real.exp (-(c * x))) ∂expMeasure 1 =
      ENNReal.ofReal (Real.exp (-((1 + c) * a)) / (1 + c)) := by
  have hrew : ∫⁻ x in Ioi a, ENNReal.ofReal (Real.exp (-(c * x))) ∂expMeasure 1 =
      ∫⁻ y, ENNReal.ofReal (Real.exp (-(c * a)) * Real.exp ((-c) * y))
        ∂(((expMeasure 1).restrict (Ioi a)).map fun x ↦ x - a) := by
    rw [lintegral_map (by fun_prop) (by fun_prop)]
    exact lintegral_congr fun x ↦ by rw [← Real.exp_add]; congr 2; ring
  rw [hrew, map_sub_restrict_expMeasure zero_lt_one ha, lintegral_smul_measure]
  have hint : Integrable (fun y : ℝ ↦ Real.exp ((-c) * y)) (expMeasure 1) :=
    (TauCeti.Probability.integrable_exp_mul_expMeasure_iff zero_lt_one).mpr (by linarith)
  have hmgf : ∫ y : ℝ, Real.exp ((-c) * y) ∂expMeasure 1 = 1 / (1 + c) := by
    simpa [ProbabilityTheory.mgf, sub_neg_eq_add] using
      TauCeti.Probability.mgf_id_expMeasure (r := 1) (t := -c) zero_lt_one (by linarith)
  simp_rw [ENNReal.ofReal_mul (Real.exp_nonneg _)]
  rw [lintegral_const_mul _ (by fun_prop),
    ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ Real.exp_nonneg _),
    hmgf, smul_eq_mul, ← ENNReal.ofReal_mul (Real.exp_nonneg _),
    ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  congr 1; rw [one_mul, ← mul_assoc, ← Real.exp_add, show -a + -(c * a) = -((1 + c) * a) by ring,
    mul_one_div]

/-- Under `jumpClockStepMeasure ι`, every rescaled clock reading is almost surely strictly
positive. -/
theorem ae_scaledClock_pos {S : Type u} {ι : Type v} [Finite ι]
    (M : MarkJumpProcess S ι) (s : S) :
    ∀ᵐ w ∂jumpClockStepMeasure ι, ∀ i : ι, 0 < M.scaledClock s w i := by
  filter_upwards [ae_clock_pos (ι := ι)] with w hw i
  rw [scaledClock_apply, max_eq_left (hw i).le]; exact div_pos (hw i) (M.rate_pos s i)

/-- Under `jumpClockStepMeasure ι`, the rescaled clock readings `M.scaledClock s w` are almost
surely pairwise distinct. -/
theorem ae_scaledClock_injective {S : Type u} {ι : Type v} [Finite ι]
    (M : MarkJumpProcess S ι) (s : S) :
    ∀ᵐ w ∂jumpClockStepMeasure ι, Function.Injective (M.scaledClock s w) := by
  have hpair : ∀ i j : ι, ∀ᵐ w ∂jumpClockStepMeasure ι,
      i ≠ j → M.scaledClock s w i ≠ M.scaledClock s w j := fun i j ↦ by
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ hne ↦ absurd hij hne
    · let c : ℝ := M.rate s j / M.rate s i
      have hml : MeasurableSet {p : ℝ × ℝ | p.2 = c * p.1} :=
        measurableSet_eq_fun measurable_snd (measurable_const.mul measurable_fst)
      have hzero : jumpClockStepMeasure ι {w : ι → ℝ | w j = c * w i} = 0 := by
        rw [show {w : ι → ℝ | w j = c * w i} = (fun w ↦ (w i, w j)) ⁻¹' {p | p.2 = c * p.1}
            from rfl, ← Measure.map_apply ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
            hml, jumpClockStepMeasure_def, Measure.infinitePi_map_eval_prod hij,
          Measure.prod_apply hml]
        have hsec : ∀ x : ℝ, expMeasure 1 (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.2 = c * p.1}) = 0 :=
          fun x ↦ by rw [show Prod.mk x ⁻¹' _ = {c * x} by ext y; simp]; exact measure_singleton _
        simp_rw [hsec]; simp
      filter_upwards [ae_clock_pos (ι := ι), compl_mem_ae_iff.mpr hzero] with w hw hne _ heq
      apply hne; change w j = (M.rate s j / M.rate s i) * w i
      rw [scaledClock_apply, scaledClock_apply, max_eq_left (hw i).le, max_eq_left (hw j).le,
        div_eq_div_iff (M.rate_pos s i).ne' (M.rate_pos s j).ne'] at heq
      have hri : M.rate s i ≠ 0 := (M.rate_pos s i).ne'; field_simp; linarith
  filter_upwards [eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ hpair i j]
    with w hw i j heq
  by_contra hij; exact hw i j hij heq

variable {S : Type u} {ι : Type v} [Fintype ι] [Nonempty ι] (M : MarkJumpProcess S ι)

/-- Under `jumpClockStepMeasure ι`, the single-step holding time `M.stepHold s` is almost surely
strictly positive. -/
theorem ae_stepHold_pos (s : S) : ∀ᵐ w ∂jumpClockStepMeasure ι, 0 < M.stepHold s w := by
  filter_upwards [M.ae_scaledClock_pos s] with w hw using (M.lt_stepHold_iff s w).mpr hw

/-- Exact joint tail formula for a competing-exponential step: for `t ≥ 0`, the event that the
holding time exceeds `t` and mark `i` wins has probability
`(M.rate s i / M.totalRate s) * exp (-M.totalRate s * t)`. -/
theorem jumpClockStepMeasure_gt_and_stepMark_eq (s : S) (i : ι) {t : ℝ} (ht : 0 ≤ t) :
    jumpClockStepMeasure ι {w | t < M.stepHold s w ∧ M.stepMark s w = i} =
      ENNReal.ofReal ((M.rate s i / M.totalRate s) * Real.exp (-M.totalRate s * t)) := by
  classical
  let G : Set (ι → ℝ) :=
    {w | M.rate s i * t < w i ∧ ∀ j : ι, j ≠ i → M.rate s j * (w i / M.rate s i) < w j}
  have hae : ({w : ι → ℝ | t < M.stepHold s w ∧ M.stepMark s w = i} : Set (ι → ℝ)) =ᵐ[
      jumpClockStepMeasure ι] G := by
    filter_upwards [ae_clock_pos (ι := ι), M.ae_scaledClock_injective s] with w hw hinj
    have hsc : ∀ k : ι, M.scaledClock s w k = w k / M.rate s k := fun k ↦ by
      rw [scaledClock_apply, max_eq_left (hw k).le]
    simp only [Set.mem_ofPred_eq, G]; constructor
    · rintro ⟨ht_lt, hmark⟩
      refine ⟨(M.lt_scaledClock_iff_of_nonneg s w i ht).mp
        (ht_lt.trans_le (M.stepHold_le_scaledClock s w i)), fun j hj ↦ ?_⟩
      have hle : M.scaledClock s w i ≤ M.scaledClock s w j := by
        have h1 := M.scaledClock_stepMark s w; rw [hmark] at h1
        exact h1 ▸ M.stepHold_le_scaledClock s w j
      have hlt := lt_of_le_of_ne hle fun heq ↦ hj (hinj heq).symm
      rwa [hsc i, hsc j, lt_div_iff₀ (M.rate_pos s j), mul_comm] at hlt
    · rintro ⟨hwi, hlt⟩
      have hsc_lt : ∀ j : ι, j ≠ i → M.scaledClock s w i < M.scaledClock s w j := fun j hj ↦ by
        rw [hsc i, hsc j, lt_div_iff₀ (M.rate_pos s j), mul_comm]; exact hlt j hj
      refine ⟨(M.lt_stepHold_iff s w).mpr fun j ↦ ?_, M.stepMark_eq_of_lt s w hsc_lt⟩
      by_cases hj : j = i
      · subst hj; exact (M.lt_scaledClock_iff_of_nonneg s w j ht).mpr hwi
      · exact ((M.lt_scaledClock_iff_of_nonneg s w i ht).mpr hwi).trans (hsc_lt j hj)
  rw [measure_congr hae]
  let J := {j : ι // j ≠ i}
  let φ : (ι → ℝ) → ℝ × (J → ℝ) := fun w ↦ (w i, fun j : J ↦ w j.val)
  have hφ_meas : Measurable φ :=
    (measurable_pi_apply i).prodMk (Measurable.of_eval fun j : J ↦ measurable_pi_apply j.val)
  have hmap_φ : (jumpClockStepMeasure ι).map φ =
      (expMeasure 1).prod (Measure.infinitePi fun _ : J ↦ expMeasure 1) := by
    have hdisj : Disjoint (Set.range fun _ : Unit ↦ i) (Set.range (Subtype.val : J → ι)) := by
      rw [Set.disjoint_left]; rintro _ ⟨⟨⟩, rfl⟩ ⟨j, hj⟩; exact j.property hj
    have hcomp := TauCeti.Probability.infinitePi_map_pair_comp (fun _ : ι ↦ expMeasure 1)
      (e := fun _ : Unit ↦ i) (g := (Subtype.val : J → ι)) Subtype.val_injective hdisj
    let ψ : (Unit → ℝ) × (J → ℝ) → ℝ × (J → ℝ) := Prod.map (fun u : Unit → ℝ ↦ u ()) id
    have hψ : Measurable ψ := (measurable_pi_apply ()).prodMap measurable_id
    rw [jumpClockStepMeasure_def,
      show φ = ψ ∘ (fun w : ι → ℝ ↦ (fun _ : Unit ↦ w i, fun j : J ↦ w j.val)) from rfl,
      ← Measure.map_map hψ ((Measurable.of_eval fun _ ↦ measurable_pi_apply i).prodMk
        (Measurable.of_eval fun j : J ↦ measurable_pi_apply j.val)), hcomp]
    have hfst : ((Measure.infinitePi fun _ : ι ↦ expMeasure 1).map
        (fun (w : ι → ℝ) (_ : Unit) ↦ w i)).map (fun u : Unit → ℝ ↦ u ()) = expMeasure 1 := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      exact Measure.infinitePi_map_eval (μ := fun _ : ι ↦ expMeasure 1) i
    simpa [ψ, hfst] using (Measure.map_prod_map
      ((Measure.infinitePi fun _ : ι ↦ expMeasure 1).map fun (w : ι → ℝ) (_ : Unit) ↦ w i)
      (Measure.infinitePi fun _ : J ↦ expMeasure 1) (measurable_pi_apply ()) measurable_id).symm
  let H : Set (ℝ × (J → ℝ)) :=
    {p | M.rate s i * t < p.1} ∩ ⋂ j : J, {p | M.rate s j.val * (p.1 / M.rate s i) < p.2 j}
  have hH_meas : MeasurableSet H := (measurableSet_lt measurable_const measurable_fst).inter
    (MeasurableSet.iInter fun j : J ↦ measurableSet_lt
      (measurable_const.mul (measurable_fst.div_const _))
      ((measurable_pi_apply j).comp measurable_snd))
  rw [show G = φ ⁻¹' H by ext w; simp [G, φ, H, J],
    ← Measure.map_apply hφ_meas hH_meas, hmap_φ, Measure.prod_apply hH_meas]
  let c : ℝ := (M.totalRate s - M.rate s i) / M.rate s i
  have hsum_J : ∑ j : J, M.rate s j.val = M.totalRate s - M.rate s i := by
    have hsub := Finset.add_sum_erase Finset.univ (M.rate s) (Finset.mem_univ i)
    have her : ∑ j ∈ Finset.univ.erase i, M.rate s j = ∑ j : J, M.rate s j.val :=
      Finset.sum_bij (fun j hj ↦ ⟨j, (Finset.mem_erase.mp hj).1⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun ⟨j, hj⟩ _ ↦ ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩, rfl⟩) (fun _ _ ↦ rfl)
    rw [← her, totalRate_apply]; linarith
  have hsec : ∀ x : ℝ, (Measure.infinitePi fun _ : J ↦ expMeasure 1) (Prod.mk x ⁻¹' H) =
      (Ioi (M.rate s i * t)).indicator (fun y ↦ ENNReal.ofReal (Real.exp (-(c * y)))) x := by
    intro x; by_cases hx : M.rate s i * t < x
    · rw [Set.indicator_of_mem hx,
        show Prod.mk x ⁻¹' H = Set.univ.pi fun j : J ↦ Ioi (M.rate s j.val * (x / M.rate s i))
          by ext u; simp [H, hx],
        Measure.infinitePi_eq_pi, Measure.pi_pi]
      have hx0 : 0 ≤ x := (mul_nonneg (M.rate_pos s i).le ht).trans hx.le
      have hp : (∏ j : J, expMeasure 1 (Ioi (M.rate s j.val * (x / M.rate s i)))) =
          ∏ j : J, ENNReal.ofReal (Real.exp (-(M.rate s j.val * (x / M.rate s i)))) :=
        Finset.prod_congr rfl fun j _ ↦ by
          have hn : 0 ≤ M.rate s j.val * (x / M.rate s i) :=
            mul_nonneg (M.rate_pos s j.val).le (div_nonneg hx0 (M.rate_pos s i).le)
          rw [TauCeti.Probability.measure_Ioi_expMeasure zero_lt_one,
            ite_eq_left_iff.mpr fun h ↦ absurd hn h, one_mul]
      rw [hp, ← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ Real.exp_nonneg _, ← Real.exp_sum]
      congr 2; simp_rw [← neg_mul]
      rw [← Finset.sum_mul, Finset.sum_neg_distrib, hsum_J]; dsimp [c]; ring
    · rw [Set.indicator_of_notMem hx, show Prod.mk x ⁻¹' H = ∅ by ext u; simp [H, hx]]; simp
  simp_rw [hsec]
  rw [lintegral_indicator measurableSet_Ioi,
    setLIntegral_Ioi_exp_neg_mul_expMeasure_one (mul_nonneg (M.rate_pos s i).le ht)
      (div_nonneg (sub_nonneg.mpr (M.rate_le_totalRate s i)) (M.rate_pos s i).le)]
  congr 1
  have hri : M.rate s i ≠ 0 := (M.rate_pos s i).ne'
  have hR : M.totalRate s ≠ 0 := (M.totalRate_pos s).ne'
  have h1c : 1 + c = M.totalRate s / M.rate s i := by dsimp [c]; rw [one_add_div hri]; ring
  rw [h1c, show -((M.totalRate s / M.rate s i) * (M.rate s i * t)) = -M.totalRate s * t
    by field_simp]; field_simp

/-- Marginal winning-mark probability under `jumpClockStepMeasure ι`: mark `i` wins with
probability `M.rate s i / M.totalRate s`. -/
theorem jumpClockStepMeasure_stepMark_eq (s : S) (i : ι) :
    jumpClockStepMeasure ι {w | M.stepMark s w = i} =
      ENNReal.ofReal (M.rate s i / M.totalRate s) := by
  have hae : ({w : ι → ℝ | M.stepMark s w = i} : Set (ι → ℝ)) =ᵐ[jumpClockStepMeasure ι]
      {w | 0 < M.stepHold s w ∧ M.stepMark s w = i} := by
    filter_upwards [M.ae_stepHold_pos s] with w hw using ⟨fun h ↦ ⟨hw, h⟩, And.right⟩
  rw [measure_congr hae, M.jumpClockStepMeasure_gt_and_stepMark_eq s i le_rfl]; simp

/-- The post-jump state `w ↦ M.step (M.stepMark s w) s` has law `M.embeddedKernel s` under
`jumpClockStepMeasure ι`. -/
theorem hasLaw_step_stepMark [MeasurableSpace S] [DiscreteMeasurableSpace S] (s : S) :
    HasLaw (fun w ↦ M.step (M.stepMark s w) s) (M.embeddedKernel s) (jumpClockStepMeasure ι) where
  aemeasurable := by
    let _ : MeasurableSpace ι := ⊤
    exact ((Measurable.of_discrete (f := fun i : ι ↦ M.step i s)).comp
      (M.measurable_stepMark s)).aemeasurable
  map_eq := by
    classical
    ext A hA; let _ : MeasurableSpace ι := ⊤
    have hm : Measurable fun w : ι → ℝ ↦ M.step (M.stepMark s w) s :=
      (Measurable.of_discrete (f := fun i : ι ↦ M.step i s)).comp (M.measurable_stepMark s)
    rw [Measure.map_apply hm hA,
      show (fun w : ι → ℝ ↦ M.step (M.stepMark s w) s) ⁻¹' A =
        ⋃ i ∈ Finset.univ.filter (fun i : ι ↦ M.step i s ∈ A), {w | M.stepMark s w = i}
        by ext w; simp,
      measure_biUnion_finset (f := fun i : ι ↦ {w | M.stepMark s w = i})
        (fun i _ j _ hij ↦ Set.disjoint_left.mpr fun w hwi hwj ↦ hij (hwi.symm.trans hwj))
        (fun i _ ↦ M.measurableSet_stepMark_eq s i)]
    simp_rw [M.jumpClockStepMeasure_stepMark_eq s]
    rw [M.embeddedKernel_apply' s A, Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ ↦ by by_cases h : M.step i s ∈ A <;> simp [h]

/-- Marginal tail formula for `M.stepHold s`: for `t ≥ 0`,
`jumpClockStepMeasure ι {w | t < M.stepHold s w} = exp (-M.totalRate s * t)`. -/
theorem jumpClockStepMeasure_stepHold_gt (s : S) {t : ℝ} (ht : 0 ≤ t) :
    jumpClockStepMeasure ι {w | t < M.stepHold s w} =
      ENNReal.ofReal (Real.exp (-M.totalRate s * t)) := by
  classical
  rw [show {w : ι → ℝ | t < M.stepHold s w} =
      ⋃ i ∈ (Finset.univ : Finset ι), {w | t < M.stepHold s w ∧ M.stepMark s w = i} by ext w; simp,
    measure_biUnion_finset (f := fun i : ι ↦ {w | t < M.stepHold s w ∧ M.stepMark s w = i})
      (fun i _ j _ hij ↦ Set.disjoint_left.mpr fun w hwi hwj ↦ hij (hwi.2.symm.trans hwj.2))
      (fun i _ ↦ (measurableSet_lt measurable_const (M.measurable_stepHold s)).inter
        (M.measurableSet_stepMark_eq s i))]
  simp_rw [M.jumpClockStepMeasure_gt_and_stepMark_eq s _ ht]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦
      mul_nonneg (div_nonneg (M.rate_pos s i).le (M.totalRate_pos s).le) (Real.exp_nonneg _),
    ← Finset.sum_mul, ← Finset.sum_div, ← totalRate_apply,
    div_self (M.totalRate_pos s).ne', one_mul]

/-- The single-step holding time `M.stepHold s` has law `expMeasure (M.totalRate s)` under
`jumpClockStepMeasure ι`. -/
theorem hasLaw_stepHold (s : S) :
    HasLaw (M.stepHold s) (expMeasure (M.totalRate s)) (jumpClockStepMeasure ι) where
  aemeasurable := (M.measurable_stepHold s).aemeasurable
  map_eq := by
    have _ : IsProbabilityMeasure ((jumpClockStepMeasure ι).map (M.stepHold s)) :=
      ⟨by simp [Measure.map_apply (M.measurable_stepHold s) MeasurableSet.univ]⟩
    have _ : IsProbabilityMeasure (expMeasure (M.totalRate s)) :=
      isProbabilityMeasure_expMeasure (M.totalRate_pos s)
    refine Measure.ext_of_Iic _ _ fun a ↦ ?_
    have hc : ∀ μ : Measure ℝ, [IsProbabilityMeasure μ] → μ (Iic a) = 1 - μ (Ioi a) := fun μ _ ↦ by
      rw [← compl_Ioi, measure_compl measurableSet_Ioi (measure_ne_top μ _), measure_univ]
    rw [hc, hc, Measure.map_apply (M.measurable_stepHold s) measurableSet_Ioi,
      TauCeti.Probability.measure_Ioi_expMeasure (M.totalRate_pos s)]
    rcases le_or_gt 0 a with ha | ha
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ha h,
        show M.stepHold s ⁻¹' Ioi a = {w | a < M.stepHold s w} from rfl,
        M.jumpClockStepMeasure_stepHold_gt s ha, neg_mul]
    · have huniv : M.stepHold s ⁻¹' Ioi a = Set.univ :=
        Set.eq_univ_iff_forall.mpr fun w ↦ ha.trans_le (M.stepHold_nonneg s w)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt ha), ENNReal.ofReal_one,
        huniv, measure_univ]

/-- Under `jumpClockStepMeasure ι`, the single-step holding time `M.stepHold s` and winning mark
`M.stepMark s` are independent. -/
theorem indepFun_stepHold_stepMark [MeasurableSpace ι] (s : S) :
    IndepFun (M.stepHold s) (M.stepMark s) (jumpClockStepMeasure ι) := by
  classical
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  have hsingle : ∀ (A : Set ℝ), MeasurableSet A → ∀ i : ι,
      jumpClockStepMeasure ι (M.stepHold s ⁻¹' A ∩ {w | M.stepMark s w = i}) =
        jumpClockStepMeasure ι (M.stepHold s ⁻¹' A) *
          jumpClockStepMeasure ι {w | M.stepMark s w = i} := fun A hA i ↦ by
    let μ₁ : Measure ℝ :=
      ((jumpClockStepMeasure ι).restrict {w | M.stepMark s w = i}).map (M.stepHold s)
    let μ₂ : Measure ℝ :=
      jumpClockStepMeasure ι {w | M.stepMark s w = i} • (jumpClockStepMeasure ι).map (M.stepHold s)
    have _ : IsFiniteMeasure μ₁ := ⟨by
      simp [μ₁, Measure.map_apply (M.measurable_stepHold s) MeasurableSet.univ,
        lt_top_iff_ne_top, measure_ne_top]⟩
    have _ : IsFiniteMeasure μ₂ := ⟨by
      simp [μ₂, Measure.map_apply (M.measurable_stepHold s) MeasurableSet.univ,
        lt_top_iff_ne_top, measure_ne_top]⟩
    have hμ_eq : μ₁ = μ₂ := Measure.ext_of_Iic μ₁ μ₂ fun a ↦ by
      have hIoi : μ₁ (Ioi a) = μ₂ (Ioi a) := by
        dsimp [μ₁, μ₂]
        rw [Measure.map_apply (M.measurable_stepHold s) measurableSet_Ioi,
          Measure.restrict_apply (measurableSet_Ioi.preimage (M.measurable_stepHold s)),
          smul_apply, Measure.map_apply (M.measurable_stepHold s) measurableSet_Ioi, smul_eq_mul]
        rcases le_or_gt 0 a with ha | ha
        · rw [show M.stepHold s ⁻¹' Ioi a ∩ {w | M.stepMark s w = i} =
              {w | a < M.stepHold s w ∧ M.stepMark s w = i} from rfl,
            show M.stepHold s ⁻¹' Ioi a = {w | a < M.stepHold s w} from rfl,
            M.jumpClockStepMeasure_gt_and_stepMark_eq s i ha,
            M.jumpClockStepMeasure_stepMark_eq s i, M.jumpClockStepMeasure_stepHold_gt s ha,
            ← ENNReal.ofReal_mul (div_nonneg (M.rate_pos s i).le (M.totalRate_pos s).le)]
        · have huniv : M.stepHold s ⁻¹' Ioi a = Set.univ :=
            Set.eq_univ_iff_forall.mpr fun w ↦ ha.trans_le (M.stepHold_nonneg s w)
          rw [huniv, Set.univ_inter, measure_univ, mul_one]
      rw [← compl_Ioi, measure_compl measurableSet_Ioi (measure_ne_top μ₁ _),
        measure_compl measurableSet_Ioi (measure_ne_top μ₂ _), hIoi]
      simp [μ₁, μ₂, Measure.map_apply (M.measurable_stepHold s) MeasurableSet.univ]
    simpa [μ₁, μ₂, Measure.map_apply (M.measurable_stepHold s) hA,
      Measure.restrict_apply (hA.preimage (M.measurable_stepHold s)), mul_comm] using
      congrArg (fun ν : Measure ℝ ↦ ν A) hμ_eq
  intro A B hA _
  rw [show M.stepMark s ⁻¹' B = ⋃ i ∈ Finset.univ.filter (· ∈ B), {w | M.stepMark s w = i}
      by ext w; simp, Set.inter_iUnion₂,
    measure_biUnion_finset (f := fun i : ι ↦ M.stepHold s ⁻¹' A ∩ {w | M.stepMark s w = i})
      (fun i _ j _ hij ↦ Set.disjoint_left.mpr fun w hwi hwj ↦ hij (hwi.2.symm.trans hwj.2))
      (fun i _ ↦ (hA.preimage (M.measurable_stepHold s)).inter (M.measurableSet_stepMark_eq s i)),
    measure_biUnion_finset (f := fun i : ι ↦ {w | M.stepMark s w = i})
      (fun i _ j _ hij ↦ Set.disjoint_left.mpr fun w hwi hwj ↦ hij (hwi.symm.trans hwj))
      (fun i _ ↦ M.measurableSet_stepMark_eq s i)]
  simp_rw [hsingle A hA]; rw [← Finset.mul_sum]

end CompetingClocks
end MarkJumpProcess
end ProbabilityTheory
