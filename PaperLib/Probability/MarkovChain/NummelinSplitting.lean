/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Coupling.DoeblinMinorization
public import TauCeti.Probability.Kernel.Composition.Power
public import TauCeti.Probability.MarkovChain.StrongMarkov.Basic
public import TauCeti.Probability.Process.SuccessiveVisits

/-!
# Small-Set Minorization and Nummelin Split Markov Kernels

General-state-space small-set minorization and Nummelin split-chain construction for discrete-time
homogeneous Markov chains on `(S, 𝒮)` (Nummelin 1978, 1984; Athreya–Ney 1978; Meyn–Tweedie 2009):

1. **Accessible small-set minorization and stationary uniqueness**:
   `ProbabilityTheory.IsAccessibleSmallSetMinorized` combines `m`-step small-set Doeblin
   minorization `IsSmallSetDoeblinMinorized (κ ^ m) C δ ν` (`0 < m`, `0 < δ`, `MeasurableSet C`)
   with skeleton accessibility `∀ x, ∃ n, 0 < (κ ^ (n * m)) x C`, yielding strict stationary mass
   `0 < π C` and uniqueness of invariant probability measures via mutual-singularity decomposition.
2. **Explicit `m = 1` Nummelin split kernel**: coin-flip lifting kernel `nummelinCoinKernel`,
   lifted initial/stationary measure `nummelinLiftMeasure`, residual transition kernel
   `nummelinResidualKernel`, step kernel `nummelinStepKernel`, and split transition kernel
   `nummelinSplitKernel = nummelinCoinKernel ∘ₖ nummelinStepKernel`, proving the intertwining
   identity `nummelinStepKernel ∘ₖ nummelinCoinKernel = κ`, stationary lifting, atom renewal from
   `univ ×ˢ {true}`, and exact marginal projection `markovChainLaw_nummelinSplitKernel_map_fst`.
3. **General-`m` regeneration epochs and algebraic block decomposition**: `regenEpoch`, `regenSum`,
   `regenTime`, `regenBlockEnd`, `regenInitSum`, `regenBlockSum`, `regenBlockCount`, `regenTailSum`,
   and the exact finite-horizon identity `sum_range_eq_regenBlock_decomposition`, plus strong
   Markov renewal `markovChainLaw_nummelinSplitKernel_restrict_map_postRegen` at `splitVisit k`.
4. **`[Nontrivial]` two-state witnesses**: `twoStateSplitWitnessMeasure`,
   `twoStateSplitWitnessKernel`, and sharpness `not_isAccessibleSmallSetMinorized_id_bool`.

Kac's regenerative block integration formula, mutual independence of post-initial blocks, and
Foster–Lyapunov geometric drift exponential moments are developed in
`PaperLib.Probability.MarkovChain.RegenerativeKac`.

## Main declarations

* `ProbabilityTheory.IsAccessibleSmallSetMinorized`, `.measure_smallSet_pos`, `.eq_of_invariant`,
  `ProbabilityTheory.isAccessibleSmallSetMinorized_singleton`.
* `ProbabilityTheory.nummelinCoinKernel`, `ProbabilityTheory.nummelinLiftMeasure`,
  `ProbabilityTheory.nummelinResidualKernel`, `ProbabilityTheory.nummelinStepKernel`,
  `ProbabilityTheory.nummelinSplitKernel`, `ProbabilityTheory.nummelinLiftMeasure_atom`,
  `ProbabilityTheory.nummelinSplitKernel_apply_true`,
  `ProbabilityTheory.invariant_nummelinSplitKernel_liftMeasure`,
  `ProbabilityTheory.markovChainLaw_nummelinSplitKernel_map_fst`.
* `ProbabilityTheory.regenEpoch`, `ProbabilityTheory.regenSum`, `ProbabilityTheory.regenTime`,
  `ProbabilityTheory.regenBlockEnd`, `ProbabilityTheory.regenBlockCount`,
  `ProbabilityTheory.regenInitSum`, `ProbabilityTheory.regenBlockSum`,
  `ProbabilityTheory.regenTailSum`, `ProbabilityTheory.sum_range_eq_regenBlock_decomposition`.
* `ProbabilityTheory.splitVisit`, `ProbabilityTheory.splitRegenTime`,
  `ProbabilityTheory.nummelinPostRegen`, `ProbabilityTheory.nummelinRegenBlock`,
  `ProbabilityTheory.markovChainLaw_nummelinSplitKernel_restrict_map_postRegen`.
* `ProbabilityTheory.twoStateSplitWitnessMeasure`, `ProbabilityTheory.twoStateSplitWitnessKernel`,
  `ProbabilityTheory.isAccessibleSmallSetMinorized_twoStateSplitWitness`,
  `ProbabilityTheory.eq_twoStateSplitWitnessMeasure_of_invariant`,
  `ProbabilityTheory.not_isAccessibleSmallSetMinorized_id_bool`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter TauCeti TauCeti.Probability
open scoped ENNReal BigOperators

namespace ProbabilityTheory

/-! ### 1. Accessible Small-Set Minorization and Stationary Uniqueness -/

section AccessibleSmallSet
variable {S : Type*} [MeasurableSpace S]

/-- **Accessible small-set minorization**: `κ ^ m` (`0 < m`) satisfies
`IsSmallSetDoeblinMinorized (κ ^ m) C δ ν` (`0 < δ`, `MeasurableSet C`) and every `x : S` reaches
`C` along the `m`-step skeleton (`∃ n, 0 < (κ ^ (n * m)) x C`). -/
def IsAccessibleSmallSetMinorized (κ : Kernel S S) (m : ℕ) (C : Set S) (δ : ℝ)
    (ν : Measure S) : Prop :=
  0 < m ∧ 0 < δ ∧ MeasurableSet C ∧ IsSmallSetDoeblinMinorized (κ ^ m) C δ ν ∧
    ∀ x : S, ∃ n : ℕ, 0 < (κ ^ (n * m)) x C

/-- Definitional expansion of `ProbabilityTheory.IsAccessibleSmallSetMinorized`. -/
theorem isAccessibleSmallSetMinorized_def (κ : Kernel S S) (m : ℕ) (C : Set S) (δ : ℝ)
    (ν : Measure S) : IsAccessibleSmallSetMinorized κ m C δ ν = (0 < m ∧ 0 < δ ∧ MeasurableSet C ∧
      IsSmallSetDoeblinMinorized (κ ^ m) C δ ν ∧ ∀ x : S, ∃ n : ℕ, 0 < (κ ^ (n * m)) x C) := rfl

/-- Logical characterization of `ProbabilityTheory.IsAccessibleSmallSetMinorized`. -/
@[simp, grind =] theorem isAccessibleSmallSetMinorized_iff {κ : Kernel S S} {m : ℕ} {C : Set S}
    {δ : ℝ} {ν : Measure S} : IsAccessibleSmallSetMinorized κ m C δ ν ↔ 0 < m ∧ 0 < δ ∧
      MeasurableSet C ∧ IsSmallSetDoeblinMinorized (κ ^ m) C δ ν ∧
        ∀ x : S, ∃ n : ℕ, 0 < (κ ^ (n * m)) x C := Iff.rfl

section Projections
variable {κ : Kernel S S} {m : ℕ} {C : Set S} {δ : ℝ} {ν : Measure S}

/-- Positivity of the minorization step `m`. -/
theorem IsAccessibleSmallSetMinorized.step_pos (h : IsAccessibleSmallSetMinorized κ m C δ ν) :
    0 < m := h.1

/-- Positivity of the minorization constant `δ`. -/
theorem IsAccessibleSmallSetMinorized.delta_pos (h : IsAccessibleSmallSetMinorized κ m C δ ν) :
    0 < δ := h.2.1

/-- Measurability of the small set `C`. -/
theorem IsAccessibleSmallSetMinorized.measurableSet (h : IsAccessibleSmallSetMinorized κ m C δ ν) :
    MeasurableSet C := h.2.2.1

/-- Underlying `m`-step `IsSmallSetDoeblinMinorized` condition on `C`. -/
theorem IsAccessibleSmallSetMinorized.smallSetDoeblin
    (h : IsAccessibleSmallSetMinorized κ m C δ ν) : IsSmallSetDoeblinMinorized (κ ^ m) C δ ν :=
  h.2.2.2.1

/-- The minorizing measure `ν` is a probability measure. -/
theorem IsAccessibleSmallSetMinorized.isProbabilityMeasure
    (h : IsAccessibleSmallSetMinorized κ m C δ ν) : IsProbabilityMeasure ν :=
  h.smallSetDoeblin.isProbabilityMeasure

/-- Every starting state `x : S` reaches `C` along the `m`-step skeleton. -/
theorem IsAccessibleSmallSetMinorized.accessible
    (h : IsAccessibleSmallSetMinorized κ m C δ ν) (x : S) : ∃ n : ℕ, 0 < (κ ^ (n * m)) x C :=
  h.2.2.2.2 x

private theorem eq_of_le_of_univ_eq {μ₁ μ₂ : Measure S} [IsFiniteMeasure μ₂]
    (hle : μ₁ ≤ μ₂) (huniv : μ₁ univ = μ₂ univ) : μ₁ = μ₂ :=
  Measure.ext fun A hA ↦ le_antisymm (hle A) <| by
    by_contra hlt; have h2 := hle Aᶜ
    have htot : μ₁ A + μ₁ Aᶜ = μ₂ A + μ₂ Aᶜ := by
      rw [← measure_union disjoint_compl_right hA.compl, union_compl_self,
        ← measure_union disjoint_compl_right hA.compl, union_compl_self, huniv]
    exact (lt_of_lt_of_le (ENNReal.add_lt_add_right (ne_top_of_le_ne_top (measure_ne_top μ₂ Aᶜ) h2)
      (lt_of_not_ge hlt)) (add_le_add_right h2 _)).ne htot

private theorem comp_mono_right {η : Kernel S S} {μ₁ μ₂ : Measure S} (h : μ₁ ≤ μ₂) :
    η ∘ₘ μ₁ ≤ η ∘ₘ μ₂ := Measure.le_iff.mpr fun _ hA ↦ by
  rw [Measure.bind_apply hA η.aemeasurable, Measure.bind_apply hA η.aemeasurable]
  exact lintegral_mono' h le_rfl

/-- **Positivity of stationary mass on an accessible small set**. -/
theorem IsAccessibleSmallSetMinorized.measure_smallSet_pos
    (h : IsAccessibleSmallSetMinorized κ m C δ ν) {π : Measure S} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) : 0 < π C := by
  by_contra hnot; have hzero : π C = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hnot)
  have hnull (n : ℕ) : ∀ᵐ x ∂π, (κ ^ (n * m)) x C = 0 :=
    (lintegral_eq_zero_iff ((κ ^ (n * m)).measurable_coe h.measurableSet)).mp <| by
      rw [← Measure.bind_apply h.measurableSet (κ ^ (n * m)).aemeasurable,
        hπ.pow_comp (n * m), hzero]
  have hne : ∀ᵐ x ∂π, False := (ae_all_iff.mpr hnull).mono fun x hx ↦
    let ⟨n, hn⟩ := h.accessible x; hn.ne' (hx n)
  exact one_ne_zero ((measure_univ (μ := π)).symm.trans (by simpa using ae_iff.mp hne))

/-- **Uniqueness of invariant probability measures under accessible small-set minorization**. -/
theorem IsAccessibleSmallSetMinorized.eq_of_invariant [IsMarkovKernel κ]
    (h : IsAccessibleSmallSetMinorized κ m C δ ν) {π₁ π₂ : Measure S}
    [IsProbabilityMeasure π₁] [IsProbabilityMeasure π₂]
    (h₁ : κ.Invariant π₁) (h₂ : κ.Invariant π₂) : π₁ = π₂ := by
  by_contra hne
  set γ := π₁ ⊓ π₂; have : IsFiniteMeasure γ := isFiniteMeasure_of_le π₁ inf_le_left
  have hγ_inv : κ.Invariant γ := eq_of_le_of_univ_eq
    (le_inf ((comp_mono_right inf_le_left).trans h₁.le)
      ((comp_mono_right inf_le_right).trans h₂.le))
    (by rw [Measure.bind_apply MeasurableSet.univ κ.aemeasurable]; simp)
  set ρ₁ := π₁ - γ; set ρ₂ := π₂ - γ
  have hρ₁ : ρ₁ + γ = π₁ := Measure.sub_add_cancel_of_le inf_le_left
  have hρ₂ : ρ₂ + γ = π₂ := Measure.sub_add_cancel_of_le inf_le_right
  have hsub {ρ π : Measure S} (hπ : κ.Invariant π) (ha : ρ + γ = π) : κ.Invariant ρ :=
    Measure.ext fun A _ ↦ (ENNReal.add_left_inj (measure_ne_top γ A)).mp <| by
      simpa [_root_.add_apply, hγ_inv.def] using congrArg (fun μ : Measure S ↦ μ A)
        (show (κ ∘ₘ ρ) + (κ ∘ₘ γ) = ρ + γ by rw [← Measure.comp_add, ha, hπ.def])
  have hρ₁_u : ρ₁ univ ≠ 0 := fun h0 ↦ hne <| eq_of_le_of_univ_eq
    ((by simpa [Measure.measure_univ_eq_zero.mp h0] using hρ₁ : γ = π₁) ▸ inf_le_right) (by simp)
  have hρ₂_u : ρ₂ univ ≠ 0 := fun h0 ↦ hne <| (eq_of_le_of_univ_eq
    ((by simpa [Measure.measure_univ_eq_zero.mp h0] using hρ₂ : γ = π₂) ▸ inf_le_left)
      (by simp)).symm
  have : IsFiniteMeasure ρ₁ := isFiniteMeasure_of_le π₁ Measure.sub_le
  have : IsFiniteMeasure ρ₂ := isFiniteMeasure_of_le π₂ Measure.sub_le
  set μ₁ := (ρ₁ univ)⁻¹ • ρ₁; set μ₂ := (ρ₂ univ)⁻¹ • ρ₂
  have : IsProbabilityMeasure μ₁ :=
    ⟨by simp [μ₁, ENNReal.inv_mul_cancel hρ₁_u (measure_ne_top ρ₁ univ)]⟩
  have : IsProbabilityMeasure μ₂ :=
    ⟨by simp [μ₂, ENNReal.inv_mul_cancel hρ₂_u (measure_ne_top ρ₂ univ)]⟩
  have hμ₁ : κ.Invariant μ₁ := by rw [Kernel.Invariant, Measure.comp_smul, (hsub h₁ hρ₁).def]
  have hμ₂ : κ.Invariant μ₂ := by rw [Kernel.Invariant, Measure.comp_smul, (hsub h₂ hρ₂).def]
  have hinf0 : ρ₁ ⊓ ρ₂ = 0 := Measure.ext fun A _ ↦ nonpos_iff_eq_zero.mp <|
    ENNReal.le_of_add_le_add_right (measure_ne_top γ A) <| by
      simpa [_root_.add_apply] using (le_inf (hρ₁ ▸ add_le_add_left inf_le_left γ)
        (hρ₂ ▸ add_le_add_left inf_le_right γ) : (ρ₁ ⊓ ρ₂) + γ ≤ γ) A
  have hdisj : Disjoint μ₁ μ₂ :=
    ((Measure.mutuallySingular_of_disjoint (disjoint_iff.mpr hinf0)).smul _).symm.smul
      _ |>.symm.disjoint
  have hlow (μ : Measure S) (hμ : κ.Invariant μ) : (ENNReal.ofReal δ * μ C) • ν ≤ μ :=
    Measure.le_iff.mpr fun B hB ↦ by
      rw [_root_.smul_apply, smul_eq_mul]
      calc ENNReal.ofReal δ * μ C * ν B = ∫⁻ _ in C, ENNReal.ofReal δ * ν B ∂μ := by
            rw [setLIntegral_const]; ring
        _ ≤ ∫⁻ x in C, (κ ^ m) x B ∂μ :=
            setLIntegral_mono' h.measurableSet fun _ hx ↦ h.smallSetDoeblin.le_apply hx hB
        _ ≤ ∫⁻ x, (κ ^ m) x B ∂μ := setLIntegral_le_lintegral C _
        _ = μ B := by rw [← Measure.bind_apply hB (κ ^ m).aemeasurable, hμ.pow_comp m]
  set α := ENNReal.ofReal δ * min (μ₁ C) (μ₂ C)
  have hα_pos : 0 < α := ENNReal.mul_pos (ENNReal.ofReal_pos.mpr h.delta_pos).ne'
    (lt_min (h.measure_smallSet_pos hμ₁) (h.measure_smallSet_pos hμ₂)).ne'
  have hsl {a b : ℝ≥0∞} (hab : a ≤ b) : a • ν ≤ b • ν :=
    Measure.le_iff'.mpr fun _ ↦ by simpa [_root_.smul_apply] using mul_le_mul_left hab _
  have h0 : α • ν = 0 := le_antisymm
    (hdisj ((hsl (mul_le_mul_right (min_le_left _ _) _)).trans (hlow μ₁ hμ₁))
      ((hsl (mul_le_mul_right (min_le_right _ _) _)).trans (hlow μ₂ hμ₂))) bot_le
  have := h.isProbabilityMeasure
  have h0u := congrArg (fun μ : Measure S ↦ μ univ) h0
  exact hα_pos.ne' (by simpa [_root_.smul_apply, smul_eq_mul] using h0u)

end Projections

/-- **Accessible-state specialization**: on a measurable-singleton space, an accessible state `x₀`
satisfies `IsAccessibleSmallSetMinorized κ 1 {x₀} 1 (κ x₀)`. -/
theorem isAccessibleSmallSetMinorized_singleton [MeasurableSingletonClass S]
    (κ : Kernel S S) [IsMarkovKernel κ] (x₀ : S) (hacc : ∀ x : S, ∃ n : ℕ, 0 < (κ ^ n) x {x₀}) :
    IsAccessibleSmallSetMinorized κ 1 {x₀} 1 (κ x₀) := by
  refine ⟨zero_lt_one, zero_lt_one, measurableSet_singleton x₀, ?_, fun x ↦ ?_⟩
  · rw [pow_one, isSmallSetDoeblinMinorized_iff]
    exact ⟨zero_le_one, inferInstance, fun x hx _ _ ↦ by
      rw [mem_singleton_iff.mp hx, ENNReal.ofReal_one, one_mul]⟩
  · obtain ⟨n, hn⟩ := hacc x; exact ⟨n, by simpa only [mul_one] using hn⟩

end AccessibleSmallSet

/-! ### 2. Explicit `m = 1` Nummelin Split Kernel -/

section NummelinSplitKernel
variable {S : Type*} [MeasurableSpace S]

/-- **Nummelin coin-flip lifting kernel** `S → S × Bool`, flipping `true` with probability `δ` on
`C` and deterministically setting `false` outside `C`. -/
def nummelinCoinKernel {C : Set S} (hC : MeasurableSet C) (δ : ℝ) : Kernel S (S × Bool) where
  toFun x := by
    classical
    exact if x ∈ C then
      ENNReal.ofReal (1 - δ) • Measure.dirac (x, false) + ENNReal.ofReal δ • Measure.dirac (x, true)
    else Measure.dirac (x, false)
  measurable' := by
    classical
    refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
    have hd (b : Bool) : Measurable fun x : S ↦ Measure.dirac (x, b) A :=
      (Measure.measurable_coe hA).comp
        (Measure.measurable_dirac.comp (measurable_id.prodMk measurable_const))
    have heq : (fun x : S ↦ (if x ∈ C then ENNReal.ofReal (1 - δ) • Measure.dirac (x, false) +
          ENNReal.ofReal δ • Measure.dirac (x, true) else Measure.dirac (x, false)) A) =
        fun x : S ↦ if x ∈ C then ENNReal.ofReal (1 - δ) * Measure.dirac (x, false) A +
          ENNReal.ofReal δ * Measure.dirac (x, true) A else Measure.dirac (x, false) A := by
      funext x; split_ifs <;> simp
    rw [heq]
    exact Measurable.ite hC ((measurable_const.mul (hd false)).add (measurable_const.mul (hd true)))
      (hd false)

/-- Pointwise evaluation of `ProbabilityTheory.nummelinCoinKernel`. -/
theorem nummelinCoinKernel_def {C : Set S} (hC : MeasurableSet C) (δ : ℝ) (x : S)
    [Decidable (x ∈ C)] :
    nummelinCoinKernel hC δ x = if x ∈ C then ENNReal.ofReal (1 - δ) • Measure.dirac (x, false) +
      ENNReal.ofReal δ • Measure.dirac (x, true) else Measure.dirac (x, false) := by
  by_cases hx : x ∈ C <;> simp [nummelinCoinKernel, hx]

/-- On `x ∈ C`, `nummelinCoinKernel` flips `true` with weight `δ` and `false` with `1 - δ`. -/
@[simp, grind =] theorem nummelinCoinKernel_apply_of_mem {C : Set S} (hC : MeasurableSet C) (δ : ℝ)
    {x : S} (hx : x ∈ C) : nummelinCoinKernel hC δ x =
      ENNReal.ofReal (1 - δ) • Measure.dirac (x, false) +
        ENNReal.ofReal δ • Measure.dirac (x, true) := by
  classical rw [nummelinCoinKernel_def, ite_eq_left hx]

/-- Outside `C`, `nummelinCoinKernel` deterministically outputs `(x, false)`. -/
@[simp, grind =] theorem nummelinCoinKernel_apply_of_notMem {C : Set S} (hC : MeasurableSet C)
    (δ : ℝ) {x : S} (hx : x ∉ C) : nummelinCoinKernel hC δ x = Measure.dirac (x, false) := by
  classical rw [nummelinCoinKernel_def, ite_eq_right hx]

/-- For `δ ∈ [0, 1]`, `nummelinCoinKernel hC δ` is a Markov kernel. -/
theorem isMarkovKernel_nummelinCoinKernel {C : Set S} (hC : MeasurableSet C) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) : IsMarkovKernel (nummelinCoinKernel hC δ) := ⟨fun x ↦ ⟨by
  by_cases hx : x ∈ C
  · rw [nummelinCoinKernel_apply_of_mem hC δ hx]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, measure_univ, mul_one,
      ← ENNReal.ofReal_add (sub_nonneg.mpr hδ1) hδ0, sub_add_cancel, ENNReal.ofReal_one]
  · rw [nummelinCoinKernel_apply_of_notMem hC δ hx, measure_univ]⟩⟩

/-- Projecting `nummelinCoinKernel hC δ x` onto `S` yields `Measure.dirac x`. -/
@[simp, grind =] theorem nummelinCoinKernel_map_fst {C : Set S} (hC : MeasurableSet C) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (x : S) :
    (nummelinCoinKernel hC δ x).map Prod.fst = Measure.dirac x := by
  refine Measure.ext fun A hA ↦ ?_; rw [Measure.map_apply measurable_fst hA]
  by_cases hx : x ∈ C <;> by_cases hA' : x ∈ A <;>
    simp [hx, hA', Measure.dirac_apply' _ (hA.preimage measurable_fst), Measure.dirac_apply' _ hA,
      ← ENNReal.ofReal_add (sub_nonneg.mpr hδ1) hδ0]

/-- **Nummelin lifted measure**: pushforward of `ξ` along `nummelinCoinKernel`. -/
def nummelinLiftMeasure (ξ : Measure S) {C : Set S} (hC : MeasurableSet C) (δ : ℝ) :
    Measure (S × Bool) := nummelinCoinKernel hC δ ∘ₘ ξ

/-- Definitional expansion of `ProbabilityTheory.nummelinLiftMeasure`. -/
theorem nummelinLiftMeasure_def (ξ : Measure S) {C : Set S} (hC : MeasurableSet C) (δ : ℝ) :
    nummelinLiftMeasure ξ hC δ = nummelinCoinKernel hC δ ∘ₘ ξ := rfl

/-- Lifting a probability measure `ξ` with `δ ∈ [0, 1]` yields a probability measure. -/
theorem isProbabilityMeasure_nummelinLiftMeasure (ξ : Measure S) [IsProbabilityMeasure ξ]
    {C : Set S} (hC : MeasurableSet C) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    IsProbabilityMeasure (nummelinLiftMeasure ξ hC δ) := by
  have := isMarkovKernel_nummelinCoinKernel hC hδ0 hδ1
  rw [nummelinLiftMeasure_def]; infer_instance

/-- First-marginal projection of `nummelinLiftMeasure ξ hC δ` recovers `ξ`. -/
@[simp, grind =] theorem nummelinLiftMeasure_map_fst (ξ : Measure S) {C : Set S}
    (hC : MeasurableSet C) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (nummelinLiftMeasure ξ hC δ).map Prod.fst = ξ := by
  rw [nummelinLiftMeasure_def, Measure.map_comp _ _ measurable_fst]
  refine Measure.ext fun A hA ↦ ?_; rw [Measure.bind_apply hA (Kernel.map _ _).aemeasurable]
  simp_rw [Kernel.map_apply _ measurable_fst, nummelinCoinKernel_map_fst hC hδ0 hδ1]
  rw [← Measure.bind_apply hA Measure.measurable_dirac.aemeasurable, Measure.bind_dirac]

/-- **Atom mass of the lifted measure**:
`nummelinLiftMeasure ξ hC δ (univ ×ˢ {true}) = ENNReal.ofReal δ * ξ C`. -/
@[simp, grind =] theorem nummelinLiftMeasure_atom (ξ : Measure S) {C : Set S} (hC : MeasurableSet C)
    (δ : ℝ) :
    nummelinLiftMeasure ξ hC δ (univ ×ˢ ({true} : Set Bool)) = ENNReal.ofReal δ * ξ C := by
  have hA : MeasurableSet (univ ×ˢ ({true} : Set Bool) : Set (S × Bool)) :=
    MeasurableSet.univ.prod (measurableSet_singleton true)
  rw [nummelinLiftMeasure_def, Measure.bind_apply hA (nummelinCoinKernel hC δ).aemeasurable,
    ← lintegral_indicator_const hC]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ C <;> simp [hx, Measure.dirac_apply' _ hA]

/-- **Nummelin residual transition kernel**: `(1 - δ)⁻¹ • (κ x - δ • ν)` on `C` (when `δ < 1`, and
`ν` when `δ ≥ 1`) and `κ x` outside `C`. -/
def nummelinResidualKernel (κ : Kernel S S) {C : Set S} (hC : MeasurableSet C) (δ : ℝ)
    (ν : Measure S) (hmin : IsSmallSetDoeblinMinorized κ C δ ν) : Kernel S S where
  toFun x := by
    classical
    exact if x ∈ C then
      if δ < 1 then (ENNReal.ofReal (1 - δ))⁻¹ • (κ x - ENNReal.ofReal δ • ν) else ν else κ x
  measurable' := by
    classical
    refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
    have := hmin.isProbabilityMeasure
    have : IsFiniteMeasure (ENNReal.ofReal δ • ν) :=
      ⟨by simp [_root_.smul_apply, smul_eq_mul, measure_univ]⟩
    have heq : (fun x : S ↦ (if x ∈ C then if δ < 1 then
          (ENNReal.ofReal (1 - δ))⁻¹ • (κ x - ENNReal.ofReal δ • ν) else ν else κ x) A) =
        fun x : S ↦ if x ∈ C then if δ < 1 then
          (ENNReal.ofReal (1 - δ))⁻¹ * (κ x A - ENNReal.ofReal δ * ν A) else ν A else κ x A := by
      funext x; by_cases hx : x ∈ C
      · simp only [ite_eq_left hx]; split_ifs
        · rw [_root_.smul_apply, smul_eq_mul, Measure.sub_apply hA (hmin.smul_le hx),
            _root_.smul_apply, smul_eq_mul]
        · rfl
      · simp [hx]
    rw [heq]; refine Measurable.ite hC ?_ (κ.measurable_coe hA)
    by_cases hδ : δ < 1
    · simp only [ite_eq_left hδ]
      exact Measurable.mul measurable_const ((κ.measurable_coe hA).sub measurable_const)
    · simp only [ite_eq_right hδ]
      exact measurable_const

/-- **Nummelin step kernel** `(S × Bool) → S`, transitioning according to `ν` when `p.2 = true` and
`nummelinResidualKernel` when `p.2 = false`. -/
def nummelinStepKernel (κ : Kernel S S) {C : Set S} (hC : MeasurableSet C) (δ : ℝ)
    (ν : Measure S) (hmin : IsSmallSetDoeblinMinorized κ C δ ν) : Kernel (S × Bool) S where
  toFun p := if p.2 then ν else nummelinResidualKernel κ hC δ ν hmin p.1
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
    rw [show (fun p : S × Bool ↦
          (if p.2 then ν else nummelinResidualKernel κ hC δ ν hmin p.1) A) =
        fun p : S × Bool ↦ if p.2 = true then ν A
          else nummelinResidualKernel κ hC δ ν hmin p.1 A by funext ⟨_, b⟩; cases b <;> rfl]
    exact Measurable.ite ((measurableSet_singleton true).preimage measurable_snd) measurable_const
      (((nummelinResidualKernel κ hC δ ν hmin).measurable_coe hA).comp measurable_fst)

/-- **Nummelin split chain kernel** on `S × Bool`: `nummelinCoinKernel ∘ₖ nummelinStepKernel`. -/
def nummelinSplitKernel (κ : Kernel S S) {C : Set S} (hC : MeasurableSet C) (δ : ℝ)
    (ν : Measure S) (hmin : IsSmallSetDoeblinMinorized κ C δ ν) : Kernel (S × Bool) (S × Bool) :=
  nummelinCoinKernel hC δ ∘ₖ nummelinStepKernel κ hC δ ν hmin

section SplitKernelAPI
variable (κ : Kernel S S) {C : Set S} (hC : MeasurableSet C) {δ : ℝ} {ν : Measure S}
  (hmin : IsSmallSetDoeblinMinorized κ C δ ν)

/-- Pointwise evaluation of `ProbabilityTheory.nummelinResidualKernel`. -/
theorem nummelinResidualKernel_def (x : S) [Decidable (x ∈ C)] :
    nummelinResidualKernel κ hC δ ν hmin x = if x ∈ C then
      if δ < 1 then (ENNReal.ofReal (1 - δ))⁻¹ • (κ x - ENNReal.ofReal δ • ν) else ν else κ x := by
  by_cases hx : x ∈ C <;> simp [nummelinResidualKernel, hx]

/-- On `x ∈ C` with `δ < 1`, `nummelinResidualKernel` equals `(1 - δ)⁻¹ • (κ x - δ • ν)`. -/
@[simp, grind =] theorem nummelinResidualKernel_apply_of_mem_of_lt {x : S} (hx : x ∈ C)
    (hlt : δ < 1) : nummelinResidualKernel κ hC δ ν hmin x =
      (ENNReal.ofReal (1 - δ))⁻¹ • (κ x - ENNReal.ofReal δ • ν) := by
  classical rw [nummelinResidualKernel_def, ite_eq_left hx, ite_eq_left hlt]

/-- Outside `C`, `nummelinResidualKernel` agrees with `κ`. -/
@[simp, grind =] theorem nummelinResidualKernel_apply_of_notMem {x : S} (hx : x ∉ C) :
    nummelinResidualKernel κ hC δ ν hmin x = κ x := by
  classical rw [nummelinResidualKernel_def, ite_eq_right hx]

/-- **Mixture decomposition on `C`**: `δ • ν + (1 - δ) • residual x = κ x` for `x ∈ C`. -/
theorem nummelin_mixture_eq [IsMarkovKernel κ] {x : S} (hx : x ∈ C) :
    ENNReal.ofReal δ • ν + ENNReal.ofReal (1 - δ) • nummelinResidualKernel κ hC δ ν hmin x =
      κ x := by
  classical
  have := hmin.isProbabilityMeasure
  have : IsFiniteMeasure (ENNReal.ofReal δ • ν) :=
    ⟨by simp [_root_.smul_apply, smul_eq_mul, measure_univ]⟩
  rw [nummelinResidualKernel_def, ite_eq_left hx]
  by_cases hlt : δ < 1
  · rw [ite_eq_left hlt, smul_smul,
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (sub_pos.mpr hlt)).ne' ENNReal.ofReal_ne_top,
      one_smul, add_comm, Measure.sub_add_cancel_of_le (hmin.smul_le hx)]
  · have hδeq : δ = 1 := le_antisymm (hmin.eps_le_one ⟨x, hx⟩) (not_lt.mp hlt)
    rw [ite_eq_right hlt, hδeq, sub_self, ENNReal.ofReal_zero, zero_smul, add_zero,
      ENNReal.ofReal_one, one_smul]
    exact eq_of_le_of_univ_eq (by simpa [hδeq] using hmin.smul_le hx) (by simp)

/-- When `κ` is a Markov kernel, `nummelinResidualKernel` is a Markov kernel. -/
theorem isMarkovKernel_nummelinResidualKernel [IsMarkovKernel κ] :
    IsMarkovKernel (nummelinResidualKernel κ hC δ ν hmin) := by
  classical
  have := hmin.isProbabilityMeasure
  have : IsFiniteMeasure (ENNReal.ofReal δ • ν) :=
    ⟨by simp [_root_.smul_apply, smul_eq_mul, measure_univ]⟩
  refine ⟨fun x ↦ ⟨?_⟩⟩; rw [nummelinResidualKernel_def]
  by_cases hx : x ∈ C
  · rw [ite_eq_left hx]; by_cases hlt : δ < 1
    · rw [ite_eq_left hlt, _root_.smul_apply, smul_eq_mul,
        Measure.sub_apply MeasurableSet.univ (hmin.smul_le hx), _root_.smul_apply, smul_eq_mul,
        measure_univ, measure_univ, mul_one, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_sub 1 hmin.eps_nonneg,
        ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (sub_pos.mpr hlt)).ne' ENNReal.ofReal_ne_top,
        ENNReal.ofReal_one]
    · rw [ite_eq_right hlt, measure_univ]
  · rw [ite_eq_right hx, measure_univ]

/-- Pointwise evaluation of `ProbabilityTheory.nummelinStepKernel`. -/
theorem nummelinStepKernel_def (p : S × Bool) : nummelinStepKernel κ hC δ ν hmin p =
    if p.2 then ν else nummelinResidualKernel κ hC δ ν hmin p.1 := rfl

/-- When the coin flag is `true`, `nummelinStepKernel` transitions according to `ν`. -/
@[simp, grind =] theorem nummelinStepKernel_apply_true (x : S) :
    nummelinStepKernel κ hC δ ν hmin (x, true) = ν := rfl

/-- When the coin flag is `false`, `nummelinStepKernel` transitions via `nummelinResidualKernel`. -/
@[simp, grind =] theorem nummelinStepKernel_apply_false (x : S) :
    nummelinStepKernel κ hC δ ν hmin (x, false) = nummelinResidualKernel κ hC δ ν hmin x := rfl

/-- When `κ` is a Markov kernel, `nummelinStepKernel` is a Markov kernel. -/
theorem isMarkovKernel_nummelinStepKernel [IsMarkovKernel κ] :
    IsMarkovKernel (nummelinStepKernel κ hC δ ν hmin) := by
  have := hmin.isProbabilityMeasure; have := isMarkovKernel_nummelinResidualKernel κ hC hmin
  refine ⟨fun ⟨x, b⟩ ↦ ?_⟩
  cases b
  · rw [nummelinStepKernel_apply_false]; infer_instance
  · rw [nummelinStepKernel_apply_true]; infer_instance

/-- **Key intertwining identity**: `nummelinStepKernel ∘ₖ nummelinCoinKernel = κ`. -/
theorem nummelinStepKernel_comp_coinKernel [IsMarkovKernel κ] :
    nummelinStepKernel κ hC δ ν hmin ∘ₖ nummelinCoinKernel hC δ = κ := by
  ext x A hA; rw [Kernel.comp_apply' _ _ _ hA]
  by_cases hx : x ∈ C
  · rw [nummelinCoinKernel_apply_of_mem hC δ hx, lintegral_add_measure, lintegral_smul_measure,
      lintegral_smul_measure,
      lintegral_dirac' _ ((nummelinStepKernel κ hC δ ν hmin).measurable_coe hA),
      lintegral_dirac' _ ((nummelinStepKernel κ hC δ ν hmin).measurable_coe hA),
      nummelinStepKernel_apply_false, nummelinStepKernel_apply_true, smul_eq_mul, smul_eq_mul,
      add_comm]
    simpa [_root_.add_apply, _root_.smul_apply, smul_eq_mul] using
      congrArg (fun μ : Measure S ↦ μ A) (nummelin_mixture_eq κ hC hmin hx)
  · rw [nummelinCoinKernel_apply_of_notMem hC δ hx,
      lintegral_dirac' _ ((nummelinStepKernel κ hC δ ν hmin).measurable_coe hA),
      nummelinStepKernel_apply_false, nummelinResidualKernel_apply_of_notMem κ hC hmin hx]

/-- Definitional expansion of `ProbabilityTheory.nummelinSplitKernel`. -/
theorem nummelinSplitKernel_def : nummelinSplitKernel κ hC δ ν hmin =
    nummelinCoinKernel hC δ ∘ₖ nummelinStepKernel κ hC δ ν hmin := rfl

/-- When `κ` is a Markov kernel and `δ ≤ 1`, `nummelinSplitKernel` is a Markov kernel. -/
theorem isMarkovKernel_nummelinSplitKernel [IsMarkovKernel κ] (hδ1 : δ ≤ 1) :
    IsMarkovKernel (nummelinSplitKernel κ hC δ ν hmin) := by
  have := isMarkovKernel_nummelinCoinKernel hC hmin.eps_nonneg hδ1
  have := isMarkovKernel_nummelinStepKernel κ hC hmin
  rw [nummelinSplitKernel_def]; infer_instance

/-- **State-independent renewal from the atom `Set.univ ×ˢ {true}`**. -/
@[simp, grind =] theorem nummelinSplitKernel_apply_true (x : S) :
    nummelinSplitKernel κ hC δ ν hmin (x, true) = nummelinLiftMeasure ν hC δ := by
  rw [nummelinSplitKernel_def, Kernel.comp_apply, nummelinStepKernel_apply_true,
    nummelinLiftMeasure_def]

/-- When `p.2 = false`, `nummelinSplitKernel` lifts `nummelinResidualKernel` by coin flipping. -/
@[simp, grind =] theorem nummelinSplitKernel_apply_false (x : S) :
    nummelinSplitKernel κ hC δ ν hmin (x, false) =
      nummelinLiftMeasure (nummelinResidualKernel κ hC δ ν hmin x) hC δ := by
  rw [nummelinSplitKernel_def, Kernel.comp_apply, nummelinStepKernel_apply_false,
    nummelinLiftMeasure_def]

/-- Intertwining of `nummelinSplitKernel` with `nummelinLiftMeasure`. -/
theorem nummelinSplitKernel_comp_liftMeasure [IsMarkovKernel κ] (ξ : Measure S) :
    nummelinSplitKernel κ hC δ ν hmin ∘ₘ nummelinLiftMeasure ξ hC δ =
      nummelinLiftMeasure (κ ∘ₘ ξ) hC δ := by
  rw [nummelinSplitKernel_def, nummelinLiftMeasure_def, nummelinLiftMeasure_def,
    Measure.comp_assoc, Kernel.comp_assoc, nummelinStepKernel_comp_coinKernel, ← Measure.comp_assoc]

/-- **Stationary lift**: `κ.Invariant π` lifts to
`(nummelinSplitKernel ...).Invariant (nummelinLiftMeasure π ...)`. -/
theorem invariant_nummelinSplitKernel_liftMeasure [IsMarkovKernel κ] {π : Measure S}
    (hπ : κ.Invariant π) :
    (nummelinSplitKernel κ hC δ ν hmin).Invariant (nummelinLiftMeasure π hC δ) := by
  rw [Kernel.Invariant, nummelinSplitKernel_comp_liftMeasure, hπ.def]

end SplitKernelAPI

private theorem lintegral_nummelinCoinKernel_fst {C : Set S} (hC : MeasurableSet C) (δ : ℝ) (x : S)
    {f : S × Bool → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂nummelinCoinKernel hC δ x = ∫⁻ z, f (x, z.2) ∂nummelinCoinKernel hC δ x := by
  have hf' : Measurable fun z : S × Bool ↦ f (x, z.2) :=
    hf.comp (measurable_const.prodMk measurable_snd)
  by_cases hx : x ∈ C
  · rw [nummelinCoinKernel_apply_of_mem hC δ hx, lintegral_add_measure, lintegral_add_measure,
      lintegral_smul_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_smul_measure, lintegral_dirac' _ hf, lintegral_dirac' _ hf,
      lintegral_dirac' _ hf', lintegral_dirac' _ hf']
  · rw [nummelinCoinKernel_apply_of_notMem hC δ hx, lintegral_dirac' _ hf, lintegral_dirac' _ hf']

private theorem nummelinLiftMeasure_prod (μ : Measure S) {C : Set S} (hC : MeasurableSet C) (δ : ℝ)
    {D : Set S} {B : Set Bool} (hD : MeasurableSet D) (hB : MeasurableSet B) :
    nummelinLiftMeasure μ hC δ (D ×ˢ B) =
      ∫⁻ x in D, ((nummelinCoinKernel hC δ).map Prod.snd) x B ∂μ := by
  rw [nummelinLiftMeasure_def,
    Measure.bind_apply (hD.prod hB) (nummelinCoinKernel hC δ).aemeasurable,
    ← lintegral_indicator hD]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ D
  · rw [indicator_of_mem hx, Kernel.map_apply _ measurable_snd, Measure.map_apply measurable_snd hB]
    have hi (b : Bool) : (D ×ˢ B).indicator (1 : S × Bool → ℝ≥0∞) (x, b) =
        (Prod.snd ⁻¹' B).indicator 1 (x, b) := by by_cases hb : b ∈ B <;> simp [hx, hb]
    by_cases hxC : x ∈ C <;> simp [hxC, Measure.dirac_apply' _ (hD.prod hB),
      Measure.dirac_apply' _ (hB.preimage measurable_snd), hi]
  · rw [indicator_of_notMem hx]
    by_cases hxC : x ∈ C <;> simp [hxC, Measure.dirac_apply' _ (hD.prod hB), hx]

/-- **Exact marginal projection (P1)**: projecting the Nummelin split chain started from
`nummelinLiftMeasure ξ hC δ` onto its `S`-coordinate recovers `markovChainLaw ξ κ`. -/
theorem markovChainLaw_nummelinSplitKernel_map_fst (κ : Kernel S S) [IsMarkovKernel κ]
    {C : Set S} (hC : MeasurableSet C) {δ : ℝ} (hδ1 : δ ≤ 1) {ν : Measure S}
    (hmin : IsSmallSetDoeblinMinorized κ C δ ν) (ξ : Measure S) [IsFiniteMeasure ξ]
    [IsMarkovKernel (nummelinSplitKernel κ hC δ ν hmin)] :
    (markovChainLaw (nummelinLiftMeasure ξ hC δ) (nummelinSplitKernel κ hC δ ν hmin)).map
        (fun ω k ↦ (ω k).1) = markovChainLaw ξ κ := by
  have := isMarkovKernel_nummelinCoinKernel hC hmin.eps_nonneg hδ1
  have : IsFiniteMeasure (nummelinLiftMeasure ξ hC δ) := by
    rw [nummelinLiftMeasure_def]; infer_instance
  set K := nummelinSplitKernel κ hC δ ν hmin; set P := markovChainLaw (nummelinLiftMeasure ξ hC δ) K
  set Φ := (nummelinCoinKernel hC δ).map Prod.snd
  have hpc (n : ℕ) : P.map (fun ω ↦ ((fun i : Fin (n + 1) ↦ (ω i.val).1), (ω n).2)) =
      (P.map fun ω (i : Fin (n + 1)) ↦ (ω i.val).1) ⊗ₘ
        Φ.comap (fun w : Fin (n + 1) → S ↦ w (Fin.last n)) (measurable_pi_apply _) := by
    refine Measure.ext_prod fun {A B} hA hB ↦ ?_
    let pre : (ℕ → S × Bool) → (Fin (n + 1) → S) := fun ω i ↦ (ω i.val).1
    have hpre : Measurable pre :=
      measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i.val)
    have hpair : Measurable fun ω : ℕ → S × Bool ↦ (pre ω, (ω n).2) :=
      hpre.prodMk (measurable_snd.comp (measurable_pi_apply n))
    rw [Measure.map_apply hpair (hA.prod hB), Measure.compProd_apply_prod hA hB,
      setLIntegral_map hA (Kernel.measurable_coe _ hB) hpre]
    cases n with
    | zero =>
      let e0 : S → (Fin 1 → S) := fun x _ ↦ x
      have hAe0 : MeasurableSet (e0 ⁻¹' A) :=
        hA.preimage (measurable_pi_iff.mpr fun _ ↦ measurable_id)
      have hev0 : Measurable fun ω : ℕ → S × Bool ↦ ω 0 := measurable_pi_apply 0
      rw [show (fun ω : ℕ → S × Bool ↦ (pre ω, (ω 0).2)) ⁻¹' (A ×ˢ B) =
            (fun ω ↦ ω 0) ⁻¹' ((e0 ⁻¹' A) ×ˢ B) by ext ω; simp [pre, e0],
        ← Measure.map_apply hev0 (hAe0.prod hB), markovChainLaw_map_eval_zero,
        nummelinLiftMeasure_prod ξ hC δ hAe0 hB]
      change _ = ∫⁻ ω in pre ⁻¹' A, (((fun a ↦ Φ a B) ∘ Prod.fst) (ω 0)) ∂P
      rw [show pre ⁻¹' A = (fun ω : ℕ → S × Bool ↦ ω 0) ⁻¹' (Prod.fst ⁻¹' (e0 ⁻¹' A)) by
            ext ω; simp [pre, e0],
        ← setLIntegral_map (hAe0.preimage measurable_fst)
            ((Φ.measurable_coe hB).comp measurable_fst) hev0,
        markovChainLaw_map_eval_zero]
      change _ = ∫⁻ y in Prod.fst ⁻¹' (e0 ⁻¹' A), Φ y.1 B ∂nummelinLiftMeasure ξ hC δ
      rw [← setLIntegral_map hAe0 (Φ.measurable_coe hB) measurable_fst,
        nummelinLiftMeasure_map_fst ξ hC hmin.eps_nonneg hδ1]
    | succ n =>
      let sn : (Fin (n + 1) → S × Bool) × (S × Bool) → (Fin (n + 2) → S) :=
        fun q ↦ Fin.snoc (α := fun _ ↦ S) (fun i : Fin (n + 1) ↦ (q.1 i).1) q.2.1
      have hsn_m : Measurable sn := measurable_pi_iff.mpr fun i ↦
        Fin.lastCases (motive := fun i ↦ Measurable fun q ↦ sn q i)
          (by rw [show (fun q ↦ sn q (Fin.last (n + 1))) = Prod.fst ∘ Prod.snd from
              funext fun _ ↦ Fin.snoc_last _ _]; exact measurable_fst.comp measurable_snd)
          (fun j ↦ by
            rw [show (fun q ↦ sn q j.castSucc) = Prod.fst ∘ (fun w ↦ w j) ∘ Prod.fst from
              funext fun _ ↦ Fin.snoc_castSucc _ _ _]
            exact measurable_fst.comp ((measurable_pi_apply j).comp measurable_fst)) i
      have hsn_eq (ω : ℕ → S × Bool) : sn ((fun i : Fin (n + 1) ↦ ω i.val), ω (n + 1)) = pre ω := by
        funext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [sn, pre]
      let pref : (ℕ → S × Bool) → (Fin (n + 1) → S × Bool) × (S × Bool) :=
        fun ω ↦ ((fun i : Fin (n + 1) ↦ ω i.val), ω (n + 1))
      have hpref_m : Measurable pref :=
        (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val).prodMk (measurable_pi_apply
            (n + 1))
      have hQ : MeasurableSet (sn ⁻¹' A ∩ (fun q ↦ q.2.2) ⁻¹' B) :=
        (hA.preimage hsn_m).inter (hB.preimage (measurable_snd.comp measurable_snd))
      have hG : Measurable fun q : (Fin (n + 1) → S × Bool) × (S × Bool) ↦
          (sn ⁻¹' A).indicator (fun q' ↦ Φ q'.2.1 B) q :=
        ((Φ.measurable_coe hB).comp (measurable_fst.comp measurable_snd)).indicator
          (hA.preimage hsn_m)
      rw [show (fun ω : ℕ → S × Bool ↦ (pre ω, (ω (n + 1)).2)) ⁻¹' (A ×ˢ B) =
            pref ⁻¹' (sn ⁻¹' A ∩ (fun q ↦ q.2.2) ⁻¹' B) by ext ω; simp [pref, hsn_eq],
        ← Measure.map_apply hpref_m hQ, markovChainLaw_map_prefix_succ_eq_compProd,
        Measure.compProd_apply hQ]
      have hR : ∫⁻ ω in pre ⁻¹' A, (Φ.comap (fun w : Fin (n + 2) → S ↦ w (Fin.last (n + 1)))
            (measurable_pi_apply _)) (pre ω) B ∂P =
          ∫⁻ q, (sn ⁻¹' A).indicator (fun q' ↦ Φ q'.2.1 B) q ∂(P.map pref) := by
        rw [lintegral_map hG hpref_m, ← lintegral_indicator (hA.preimage hpre)]
        refine lintegral_congr fun ω ↦ ?_
        have hmem_iff : pref ω ∈ sn ⁻¹' A ↔ ω ∈ pre ⁻¹' A := by simp [pref, hsn_eq]
        by_cases hm : ω ∈ pre ⁻¹' A
        · rw [indicator_of_mem hm, indicator_of_mem (hmem_iff.mpr hm)]; rfl
        · rw [indicator_of_notMem hm, indicator_of_notMem (mt hmem_iff.mp hm)]
      rw [hR, markovChainLaw_map_prefix_succ_eq_compProd, Measure.lintegral_compProd hG]
      refine lintegral_congr fun w ↦ ?_; simp only [Kernel.comap_apply]
      set Aw : Set S := {y : S | Fin.snoc (α := fun _ ↦ S) (fun i : Fin (n + 1) ↦ (w i).1) y ∈ A}
      have hAw : MeasurableSet Aw := hA.preimage (measurable_pi_iff.mpr fun i ↦
        Fin.lastCases (motive := fun i ↦ Measurable fun y : S ↦
            Fin.snoc (α := fun _ ↦ S) (fun j : Fin (n + 1) ↦ (w j).1) y i)
          (by simp only [Fin.snoc_last]; exact measurable_id)
          (fun _ ↦ by simp only [Fin.snoc_castSucc]; exact measurable_const) i)
      have hK_eq : K (w (Fin.last n)) =
          nummelinLiftMeasure (nummelinStepKernel κ hC δ ν hmin (w (Fin.last n))) hC δ := rfl
      rw [show Prod.mk w ⁻¹' (sn ⁻¹' A ∩ (fun q ↦ q.2.2) ⁻¹' B) = Aw ×ˢ B by
          ext ⟨_, _⟩; simp [Aw, sn],
        hK_eq, nummelinLiftMeasure_prod _ hC δ hAw hB]
      conv_lhs =>
        rw [← nummelinLiftMeasure_map_fst (nummelinStepKernel κ hC δ ν hmin (w (Fin.last n))) hC
            hmin.eps_nonneg hδ1,
          setLIntegral_map hAw (Φ.measurable_coe hB) measurable_fst,
          ← lintegral_indicator (hAw.preimage measurable_fst)]
      refine lintegral_congr fun b ↦ ?_
      have hb_iff : (w, b) ∈ sn ⁻¹' A ↔ b ∈ Prod.fst ⁻¹' Aw := Iff.rfl
      by_cases hb : b ∈ Prod.fst ⁻¹' Aw
      · rw [indicator_of_mem hb, indicator_of_mem (hb_iff.mpr hb)]
      · rw [indicator_of_notMem hb, indicator_of_notMem (mt hb_iff.mp hb)]
  let π₁ : (ℕ → S × Bool) → (ℕ → S) := fun ω k ↦ (ω k).1
  have hπ₁ : Measurable π₁ :=
    measurable_pi_iff.mpr fun k ↦ measurable_fst.comp (measurable_pi_apply k)
  refine Measure.eq_markovChainLaw ξ κ ?_ fun n ↦ ?_
  · rw [Measure.map_map (measurable_pi_apply 0) hπ₁,
      show (fun x : ℕ → S ↦ x 0) ∘ π₁ = Prod.fst ∘ (fun ω : ℕ → S × Bool ↦ ω 0) from rfl,
      ← Measure.map_map measurable_fst (measurable_pi_apply 0), markovChainLaw_map_eval_zero,
      nummelinLiftMeasure_map_fst ξ hC hmin.eps_nonneg hδ1]
  · refine Measure.ext_prod fun {A B} hA hB ↦ ?_
    let preS : (ℕ → S) → (Fin (n + 1) → S) := fun x i ↦ x i.val
    have hpreS : Measurable preS := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val
    let preP : (ℕ → S × Bool) → (Fin (n + 1) → S) := fun ω i ↦ (ω i.val).1
    have hpreP : Measurable preP :=
      measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i.val)
    have hpairP : Measurable fun ω : ℕ → S × Bool ↦ (preP ω, (ω n).2) :=
      hpreP.prodMk (measurable_snd.comp (measurable_pi_apply n))
    rw [Measure.map_map (hpreS.prodMk (measurable_pi_apply (n + 1))) hπ₁,
      Measure.map_map hpreS hπ₁, Measure.map_apply
        ((hpreS.prodMk (measurable_pi_apply (n + 1))).comp hπ₁) (hA.prod hB),
      Measure.compProd_apply_prod hA hB]
    have hpiLE : MeasurableSet[Filtration.piLE n] (preP ⁻¹' A) := by
      rw [Filtration.piLE_eq_comap_prefix]
      exact ⟨(fun (w : Fin (n + 1) → S × Bool) i ↦ (w i).1) ⁻¹' A,
        hA.preimage (measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i)),
        rfl⟩
    rw [show ((fun x : ℕ → S ↦ (preS x, x (n + 1))) ∘ π₁) ⁻¹' (A ×ˢ B) =
        preP ⁻¹' A ∩ (fun ω : ℕ → S × Bool ↦ ω (n + 1)) ⁻¹' (Prod.fst ⁻¹' B) from rfl,
      Measure.markovChainLaw_inter_preimage_eval_add (nummelinLiftMeasure ξ hC δ) K n 1
        hpiLE (hB.preimage measurable_fst), pow_one]
    have hKfst (p : S × Bool) : K p (Prod.fst ⁻¹' B) = nummelinStepKernel κ hC δ ν hmin p B := by
      rw [← Measure.map_apply measurable_fst hB]
      change (nummelinLiftMeasure (nummelinStepKernel κ hC δ ν hmin p) hC δ).map Prod.fst B = _
      rw [nummelinLiftMeasure_map_fst _ hC hmin.eps_nonneg hδ1]
    simp_rw [hKfst]
    have hsp : Measurable fun q : (Fin (n + 1) → S) × Bool ↦
        nummelinStepKernel κ hC δ ν hmin (q.1 (Fin.last n), q.2) B :=
      ((nummelinStepKernel κ hC δ ν hmin).measurable_coe hB).comp
        (((measurable_pi_apply (Fin.last n)).comp measurable_fst).prodMk measurable_snd)
    have hlhs : ∫⁻ ω in preP ⁻¹' A, nummelinStepKernel κ hC δ ν hmin (ω n) B ∂P =
        ∫⁻ q in A ×ˢ univ, nummelinStepKernel κ hC δ ν hmin (q.1 (Fin.last n), q.2) B
          ∂(P.map fun ω ↦ (preP ω, (ω n).2)) := by
      rw [setLIntegral_map (hA.prod .univ) hsp hpairP,
        show (fun ω : ℕ → S × Bool ↦ (preP ω, (ω n).2)) ⁻¹' (A ×ˢ univ) = preP ⁻¹' A by
          ext ω; simp]
      exact setLIntegral_congr_fun (hA.preimage hpreP) fun ω _ ↦ by simp [preP]
    rw [hlhs, hpc n, Measure.setLIntegral_compProd hsp hA MeasurableSet.univ]
    change ∫⁻ w in A, _ ∂(P.map preP) = ∫⁻ w in A, _ ∂(P.map preP)
    refine setLIntegral_congr_fun hA fun w _ ↦ ?_
    have hm_b : Measurable fun b : Bool ↦ nummelinStepKernel κ hC δ ν hmin (w (Fin.last n), b) B :=
      ((nummelinStepKernel κ hC δ ν hmin).measurable_coe hB).comp
        (measurable_const.prodMk measurable_id)
    dsimp only [Φ]
    rw [Kernel.comap_apply, Kernel.comap_apply, Kernel.map_apply _ measurable_snd,
      setLIntegral_univ, lintegral_map hm_b measurable_snd]
    have hcs := congrArg (fun η : Kernel S S ↦ η (w (Fin.last n)) B)
      (nummelinStepKernel_comp_coinKernel κ hC hmin)
    rw [Kernel.comp_apply' _ _ _ hB] at hcs
    rw [← hcs, lintegral_nummelinCoinKernel_fst hC δ (w (Fin.last n))
      ((nummelinStepKernel κ hC δ ν hmin).measurable_coe hB)]

end NummelinSplitKernel

/-! ### 3. Regeneration Epochs, Block Decomposition, and Strong Markov Renewal -/

section RegenBlockDecomposition
variable {S : Type*}

/-- **Regeneration epoch** `regenEpoch m k ω`: `(k + 1)`-th positive integer `j ≥ 1` with
`(ω (j * m - 1)).2 = true`, valued in `WithTop ℕ`. -/
def regenEpoch (m k : ℕ) (ω : ℕ → S × Bool) : WithTop ℕ :=
  successiveVisit (fun j (w : ℕ → S × Bool) ↦ (w ((j + 1) * m - 1)).2) true k ω + 1

/-- Definitional expansion of `ProbabilityTheory.regenEpoch`. -/
theorem regenEpoch_def (m k : ℕ) (ω : ℕ → S × Bool) : regenEpoch m k ω =
    successiveVisit (fun j (w : ℕ → S × Bool) ↦ (w ((j + 1) * m - 1)).2) true k ω + 1 := rfl

/-- Natural-number partial sum `S_{k+1} = regenSum m k ω` (`0` if `regenEpoch m k ω = ⊤`). -/
def regenSum (m k : ℕ) (ω : ℕ → S × Bool) : ℕ := (regenEpoch m k ω).untopD 0

/-- Definitional expansion of `ProbabilityTheory.regenSum`. -/
theorem regenSum_def (m k : ℕ) (ω : ℕ → S × Bool) :
    regenSum m k ω = (regenEpoch m k ω).untopD 0 := rfl

/-- **Inter-regeneration length** `T_{k+1} = regenTime m k ω`. -/
def regenTime (m : ℕ) : ℕ → (ℕ → S × Bool) → ℕ
  | 0, ω => regenSum m 0 ω
  | k + 1, ω => regenSum m (k + 1) ω - regenSum m k ω

/-- Initial regeneration length `regenTime m 0 ω = regenSum m 0 ω`. -/
@[simp, grind =] theorem regenTime_zero (m : ℕ) (ω : ℕ → S × Bool) :
    regenTime m 0 ω = regenSum m 0 ω := rfl

/-- `(k + 1)`-th inter-regeneration length `regenSum m (k + 1) ω - regenSum m k ω`. -/
@[simp, grind =] theorem regenTime_succ (m k : ℕ) (ω : ℕ → S × Bool) :
    regenTime m (k + 1) ω = regenSum m (k + 1) ω - regenSum m k ω := rfl

/-- Monotonicity of `k ↦ regenEpoch m k ω`. -/
theorem regenEpoch_monotone (m : ℕ) (ω : ℕ → S × Bool) : Monotone fun k ↦ regenEpoch m k ω :=
  fun _ _ hij ↦ add_le_add_left (successiveVisit_monotone _ true ω hij) 1

/-- When finite, `regenEpoch m k ω` equals the coerced natural number `regenSum m k ω`. -/
theorem regenEpoch_eq_coe_regenSum {m k : ℕ} {ω : ℕ → S × Bool} (hfin : regenEpoch m k ω ≠ ⊤) :
    regenEpoch m k ω = (regenSum m k ω : WithTop ℕ) := by
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hfin; rw [regenSum, ← hr]; rfl

/-- Every finite regeneration epoch has strictly positive `regenSum`. -/
theorem regenSum_pos_of_ne_top {m k : ℕ} {ω : ℕ → S × Bool} (hfin : regenEpoch m k ω ≠ ⊤) :
    0 < regenSum m k ω := by
  have hsv : successiveVisit (fun j (w : ℕ → S × Bool) ↦ (w ((j + 1) * m - 1)).2)
      true k ω ≠ ⊤ := fun htop ↦ hfin (by simp [regenEpoch_def, htop])
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hsv
  have heq : regenEpoch m k ω = ((r + 1 : ℕ) : WithTop ℕ) := by rw [regenEpoch_def, ← hr]; rfl
  rw [regenSum, heq]; exact Nat.succ_pos r

/-- Consecutive finite regeneration sums are strictly increasing. -/
theorem regenSum_lt_succ_of_ne_top {m k : ℕ} {ω : ℕ → S × Bool}
    (hfin : regenEpoch m (k + 1) ω ≠ ⊤) : regenSum m k ω < regenSum m (k + 1) ω := by
  have hsv1 : successiveVisit (fun j (w : ℕ → S × Bool) ↦ (w ((j + 1) * m - 1)).2)
      true (k + 1) ω ≠ ⊤ := fun htop ↦ hfin (by simp [regenEpoch_def, htop])
  have hsv0 : successiveVisit (fun j (w : ℕ → S × Bool) ↦ (w ((j + 1) * m - 1)).2)
      true k ω ≠ ⊤ :=
    ne_top_of_le_ne_top hsv1 (successiveVisit_monotone _ true ω (Nat.le_succ k))
  obtain ⟨r₀, hr₀⟩ := WithTop.ne_top_iff_exists.mp hsv0
  obtain ⟨r₁, hr₁⟩ := WithTop.ne_top_iff_exists.mp hsv1
  have hrlt : r₀ < r₁ :=
    WithTop.coe_lt_coe.mp (by rw [hr₀, hr₁]; exact successiveVisit_lt_succ hsv0)
  have h0 : regenSum m k ω = r₀ + 1 := by rw [regenSum, regenEpoch_def, ← hr₀]; rfl
  have h1 : regenSum m (k + 1) ω = r₁ + 1 := by rw [regenSum, regenEpoch_def, ← hr₁]; rfl
  omega

/-- Partial-sum telescoping: `∑ i ∈ range (k + 1), regenTime m i ω = regenSum m k ω`. -/
theorem sum_regenTime_eq_regenSum {m k : ℕ} {ω : ℕ → S × Bool} (hfin : regenEpoch m k ω ≠ ⊤) :
    ∑ i ∈ Finset.range (k + 1), regenTime m i ω = regenSum m k ω := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ,
      ih (ne_top_of_le_ne_top hfin (regenEpoch_monotone m ω (Nat.le_succ k))),
      regenTime_succ, Nat.add_sub_of_le (regenSum_lt_succ_of_ne_top hfin).le]

/-- **0-indexed block endpoint** `m * regenSum m k ω + m - 1`. -/
def regenBlockEnd (m k : ℕ) (ω : ℕ → S × Bool) : ℕ := m * regenSum m k ω + m - 1

/-- Definitional expansion of `ProbabilityTheory.regenBlockEnd`. -/
theorem regenBlockEnd_def (m k : ℕ) (ω : ℕ → S × Bool) :
    regenBlockEnd m k ω = m * regenSum m k ω + m - 1 := rfl

/-- For `m = 1`, `regenBlockEnd 1 k ω` simplifies to `regenSum 1 k ω`. -/
@[simp, grind =] theorem regenBlockEnd_one (k : ℕ) (ω : ℕ → S × Bool) :
    regenBlockEnd 1 k ω = regenSum 1 k ω := by simp [regenBlockEnd]

/-- **Initial block sum** `Z_0` up to `regenBlockEnd m 0 ω`. -/
def regenInitSum (m : ℕ) (f : S → ℝ) (ω : ℕ → S × Bool) : ℝ :=
  ∑ i ∈ Finset.range (regenBlockEnd m 0 ω), f (ω i).1

/-- Definitional expansion of `ProbabilityTheory.regenInitSum`. -/
theorem regenInitSum_def (m : ℕ) (f : S → ℝ) (ω : ℕ → S × Bool) :
    regenInitSum m f ω = ∑ i ∈ Finset.range (regenBlockEnd m 0 ω), f (ω i).1 := rfl

/-- **Interior block sum** `Z_{k+1}` over `[regenBlockEnd m k ω, regenBlockEnd m (k + 1) ω)`. -/
def regenBlockSum (m : ℕ) (f : S → ℝ) (k : ℕ) (ω : ℕ → S × Bool) : ℝ :=
  ∑ i ∈ Finset.Ico (regenBlockEnd m k ω) (regenBlockEnd m (k + 1) ω), f (ω i).1

/-- Definitional expansion of `ProbabilityTheory.regenBlockSum`. -/
theorem regenBlockSum_def (m : ℕ) (f : S → ℝ) (k : ℕ) (ω : ℕ → S × Bool) :
    regenBlockSum m f k ω =
      ∑ i ∈ Finset.Ico (regenBlockEnd m k ω) (regenBlockEnd m (k + 1) ω), f (ω i).1 := rfl

/-- **Completed interior block count** `N(n, ω)` before horizon `n`. -/
def regenBlockCount (m n : ℕ) (ω : ℕ → S × Bool) : ℕ :=
  ((Finset.range n).filter
    fun k ↦ regenEpoch m (k + 1) ω ≠ ⊤ ∧ regenBlockEnd m (k + 1) ω ≤ n).card

/-- Definitional expansion of `ProbabilityTheory.regenBlockCount`. -/
theorem regenBlockCount_def (m n : ℕ) (ω : ℕ → S × Bool) : regenBlockCount m n ω =
    ((Finset.range n).filter
      fun k ↦ regenEpoch m (k + 1) ω ≠ ⊤ ∧ regenBlockEnd m (k + 1) ω ≤ n).card := rfl

/-- **Tail block sum** after the last completed regeneration block before horizon `n`. -/
def regenTailSum (m n : ℕ) (f : S → ℝ) (ω : ℕ → S × Bool) : ℝ :=
  ∑ i ∈ Finset.Ico (regenBlockEnd m (regenBlockCount m n ω) ω) n, f (ω i).1

/-- Definitional expansion of `ProbabilityTheory.regenTailSum`. -/
theorem regenTailSum_def (m n : ℕ) (f : S → ℝ) (ω : ℕ → S × Bool) : regenTailSum m n f ω =
    ∑ i ∈ Finset.Ico (regenBlockEnd m (regenBlockCount m n ω) ω) n, f (ω i).1 := rfl

/-- **Exact algebraic block decomposition** of `∑ i ∈ range n, f (ω i).1` into initial, completed
interior, and tail regeneration blocks. -/
theorem sum_range_eq_regenBlock_decomposition {m n : ℕ} (hm : 0 < m) (f : S → ℝ)
    {ω : ℕ → S × Bool} (hfin : ∀ k, regenEpoch m k ω ≠ ⊤) (hinit : regenBlockEnd m 0 ω ≤ n) :
    ∑ i ∈ Finset.range n, f (ω i).1 = regenInitSum m f ω +
      (∑ k ∈ Finset.range (regenBlockCount m n ω), regenBlockSum m f k ω) +
      regenTailSum m n f ω := by
  have hstrict : StrictMono fun k ↦ regenBlockEnd m k ω := strictMono_nat_of_lt_succ fun k ↦ by
    have := Nat.mul_lt_mul_of_pos_left (regenSum_lt_succ_of_ne_top (hfin (k + 1))) hm
    dsimp only [regenBlockEnd]; omega
  set N := regenBlockCount m n ω
  have hbound : regenBlockEnd m N ω ≤ n := by
    by_cases hN : N = 0
    · simpa [hN] using hinit
    · set s := (Finset.range n).filter
        fun k ↦ regenEpoch m (k + 1) ω ≠ ⊤ ∧ regenBlockEnd m (k + 1) ω ≤ n
      have hdown : ∀ a b, a ≤ b → b ∈ s → a ∈ s := fun a b hab hb ↦ by
        rw [Finset.mem_filter, Finset.mem_range] at hb ⊢
        exact ⟨lt_of_le_of_lt hab hb.1, hfin (a + 1),
          (hstrict.monotone (Nat.succ_le_succ hab)).trans hb.2.2⟩
      have hfilt : s = Finset.range N := Finset.eq_of_subset_of_card_le (fun a ha ↦ by
        rw [Finset.mem_range]; by_contra hnot
        have hcard := Finset.card_le_card (s := Finset.range (a + 1)) (t := s) fun b hb ↦
          hdown b a (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)) ha
        rw [Finset.card_range] at hcard; change a + 1 ≤ N at hcard; omega)
        (by rw [Finset.card_range]; rfl)
      have hmem : N - 1 ∈ s :=
        hfilt ▸ Finset.mem_range.mpr (Nat.sub_lt (Nat.pos_of_ne_zero hN) zero_lt_one)
      simpa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hN)] using (Finset.mem_filter.mp hmem).2.2
  have htel (M : ℕ) : regenInitSum m f ω + ∑ k ∈ Finset.range M, regenBlockSum m f k ω =
      ∑ i ∈ Finset.range (regenBlockEnd m M ω), f (ω i).1 := by
    induction M with
    | zero => simp [regenInitSum]
    | succ M ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ih, regenBlockSum,
        ← Finset.sum_range_add_sum_Ico (fun i ↦ f (ω i).1) (hstrict.monotone (Nat.le_succ M))]
  rw [htel N, regenTailSum, Finset.sum_range_add_sum_Ico (fun i ↦ f (ω i).1) hbound]

end RegenBlockDecomposition

section SplitVisitAndRenewal
variable {S : Type*}

/-- `k`-th (0-indexed) time `n : ℕ` with `(ω n).2 = true`, valued in `WithTop ℕ`. -/
def splitVisit (k : ℕ) (ω : ℕ → S × Bool) : WithTop ℕ :=
  successiveVisit (fun n (w : ℕ → S × Bool) ↦ (w n).2) true k ω

/-- Definitional expansion of `ProbabilityTheory.splitVisit`. -/
theorem splitVisit_def (k : ℕ) (ω : ℕ → S × Bool) :
    splitVisit k ω = successiveVisit (fun n (w : ℕ → S × Bool) ↦ (w n).2) true k ω := rfl

/-- For `m = 1`, `regenEpoch 1 k ω` equals `splitVisit k ω + 1`. -/
@[simp, grind =] theorem regenEpoch_one_eq_splitVisit_add_one (k : ℕ) (ω : ℕ → S × Bool) :
    regenEpoch 1 k ω = splitVisit k ω + 1 := by simp [regenEpoch_def, splitVisit_def]

/-- **First regeneration length** `Function.hittingAfter (fun n ↦ (ω n).2) {true} 0 + 1`. -/
def splitRegenTime (ω : ℕ → S × Bool) : WithTop ℕ :=
  Function.hittingAfter (fun n ↦ (ω n).2) {true} 0 + 1

/-- Definitional expansion of `ProbabilityTheory.splitRegenTime`. -/
theorem splitRegenTime_def (ω : ℕ → S × Bool) :
    splitRegenTime ω = Function.hittingAfter (fun n ↦ (ω n).2) {true} 0 + 1 := rfl

/-- **Post-regeneration shifted trajectory** starting one step after `splitVisit k`. -/
def nummelinPostRegen (k : ℕ) (ω : ℕ → S × Bool) : ℕ → S × Bool :=
  stoppedValue (fun n ↦ (shift (S × Bool))^[n]) (regenEpoch 1 k) ω

/-- Definitional expansion of `ProbabilityTheory.nummelinPostRegen`. -/
theorem nummelinPostRegen_def (k : ℕ) (ω : ℕ → S × Bool) :
    nummelinPostRegen k ω = stoppedValue (fun n ↦ (shift (S × Bool))^[n]) (regenEpoch 1 k) ω := rfl

/-- **Post-initial regeneration block functional** evaluating `F` on `nummelinPostRegen k ω`. -/
def nummelinRegenBlock {α : Type*} (F : (ℕ → S × Bool) → α) (k : ℕ) (ω : ℕ → S × Bool) : α :=
  F (nummelinPostRegen k ω)

/-- Definitional expansion of `ProbabilityTheory.nummelinRegenBlock`. -/
@[simp, grind =] theorem nummelinRegenBlock_def {α : Type*} (F : (ℕ → S × Bool) → α) (k : ℕ)
    (ω : ℕ → S × Bool) : nummelinRegenBlock F k ω = F (nummelinPostRegen k ω) := rfl

/-- When `splitVisit k ω = n`, `nummelinPostRegen k ω` shifts `ω` by `n + 1` steps. -/
theorem nummelinPostRegen_eq_shift_of_eq {k n : ℕ} {ω : ℕ → S × Bool}
    (h : splitVisit k ω = (n : WithTop ℕ)) :
    nummelinPostRegen k ω = (shift (S × Bool))^[n + 1] ω := by
  have hreg : regenEpoch 1 k ω = ((n + 1 : ℕ) : WithTop ℕ) := by
    rw [regenEpoch_one_eq_splitVisit_add_one, h]; rfl
  have hu : (regenEpoch 1 k ω).untopA = n + 1 := by rw [hreg]; rfl
  dsimp only [nummelinPostRegen, stoppedValue]
  rw [hu]

section MeasurableRenewal
variable [MeasurableSpace S]

/-- The regeneration-flag process `n ↦ (ω n).2` is adapted to `Filtration.piLE`. -/
theorem adapted_snd_piLE : Adapted (Filtration.piLE (X := fun _ : ℕ ↦ S × Bool))
    (fun n (w : ℕ → S × Bool) ↦ (w n).2) := fun n ↦
  measurable_snd.comp (Filtration.adapted_piLE (X := fun _ : ℕ ↦ S × Bool) n)

/-- `splitVisit k` is a stopping time for `Filtration.piLE`. -/
theorem isStoppingTime_splitVisit (k : ℕ) :
    IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ S × Bool)) (splitVisit (S := S) k) :=
  adapted_snd_piLE.isStoppingTime_successiveVisit (measurableSet_singleton true) k

/-- Measurability of `splitVisit k`. -/
@[fun_prop] theorem measurable_splitVisit (k : ℕ) : Measurable (splitVisit (S := S) k) :=
  (isStoppingTime_splitVisit k).measurable'

/-- Measurability of `splitRegenTime`. -/
@[fun_prop] theorem measurable_splitRegenTime : Measurable (splitRegenTime (S := S)) :=
  Measurable.add (adapted_snd_piLE.isStoppingTime_hittingAfter (n := 0)
    (measurableSet_singleton true)).measurable' measurable_const

/-- Measurability of `nummelinPostRegen k`. -/
@[fun_prop] theorem measurable_nummelinPostRegen (k : ℕ) :
    Measurable (nummelinPostRegen (S := S) k) :=
  measurable_stoppedValue_of_countable (fun n ↦ measurable_shift_iterate n) (by
    rw [show regenEpoch (S := S) 1 k = fun ω ↦ splitVisit k ω + 1 from
      funext (regenEpoch_one_eq_splitVisit_add_one k)]
    exact Measurable.add (measurable_splitVisit k) measurable_const)

/-- **Strong Markov renewal at `splitVisit k`**: conditioning on any `ℱ_{splitVisit k}`-event
`A ∩ {splitVisit k ≠ ⊤}` and pushing forward along `nummelinPostRegen k` restarts the split chain
independently from `nummelinLiftMeasure ν hC δ`. -/
theorem markovChainLaw_nummelinSplitKernel_restrict_map_postRegen
    (κ : Kernel S S) {C : Set S} (hC : MeasurableSet C) {δ : ℝ} {ν : Measure S}
    (hmin : IsSmallSetDoeblinMinorized κ C δ ν)
    [IsMarkovKernel (nummelinSplitKernel κ hC δ ν hmin)] (μ₀ : Measure (S × Bool))
    [IsFiniteMeasure μ₀] (k : ℕ) {A : Set (ℕ → S × Bool)}
    (hA : MeasurableSet[(isStoppingTime_splitVisit (S := S) k).measurableSpace] A) :
    ((markovChainLaw μ₀ (nummelinSplitKernel κ hC δ ν hmin)).restrict
        (A ∩ {ω | splitVisit k ω ≠ ⊤})).map (nummelinPostRegen k) =
      markovChainLaw μ₀ (nummelinSplitKernel κ hC δ ν hmin) (A ∩ {ω | splitVisit k ω ≠ ⊤}) •
        markovChainLaw (nummelinLiftMeasure ν hC δ) (nummelinSplitKernel κ hC δ ν hmin) := by
  set K := nummelinSplitKernel κ hC δ ν hmin; set P := markovChainLaw μ₀ K
  have hτ := isStoppingTime_splitVisit (S := S) k
  have hS : MeasurableSet (A ∩ {ω | splitVisit k ω ≠ ⊤}) :=
    (hτ.measurableSpace_le _ hA).inter ((measurableSet_singleton ⊤).preimage hτ.measurable').compl
  have hθ : Measurable (stoppedValue (fun n ↦ (shift (S × Bool))^[n]) (splitVisit k)) :=
    measurable_stoppedValue_of_countable (fun n ↦ measurable_shift_iterate n) hτ.measurable'
  have hshift_eq : ∀ ω ∈ A ∩ {ω | splitVisit k ω ≠ ⊤}, nummelinPostRegen k ω =
      (shift (S × Bool) ∘ stoppedValue (fun n ↦ (shift (S × Bool))^[n]) (splitVisit k)) ω := by
    intro ω hω; obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hω.2
    rw [nummelinPostRegen_eq_shift_of_eq hn.symm]
    have hu : (splitVisit k ω).untopA = n := by rw [← hn]; rfl
    simp only [Function.comp_apply, stoppedValue, hu]
    funext j; simp [shift_apply, shift_iterate_apply]; congr 1; omega
  rw [Measure.map_congr (ae_restrict_of_forall_mem hS hshift_eq),
    ← Measure.map_map (measurable_shift (α := S × Bool)) hθ,
    Measure.markovChainLaw_restrict_map_stoppedValue_shift_iterate μ₀ K hτ hA]
  set ρ := (P.restrict (A ∩ {ω | splitVisit k ω ≠ ⊤})).map
    (stoppedValue (fun n (w : ℕ → S × Bool) ↦ w n) (splitVisit k))
  have : IsFiniteMeasure ρ := inferInstance
  rw [show (markovChainLaw ρ K).map (shift (S × Bool)) = markovChainLaw (K ∘ₘ ρ) K by
    simpa [Function.iterate_one, pow_one] using Measure.markovChainLaw_map_shift_iterate ρ K 1]
  have hKρ : K ∘ₘ ρ = P (A ∩ {ω | splitVisit k ω ≠ ⊤}) • nummelinLiftMeasure ν hC δ := by
    have hY : Measurable (stoppedValue (fun n (w : ℕ → S × Bool) ↦ w n) (splitVisit k)) :=
      (Filtration.adapted_piLE.measurable_stoppedValue hτ).mono hτ.measurableSpace_le le_rfl
    have hρ_true : ∀ᵐ p ∂ρ, p.2 = true :=
      (ae_map_iff hY.aemeasurable ((measurableSet_singleton true).preimage measurable_snd)).mpr
        (ae_restrict_of_forall_mem hS fun ω hω ↦ by
          obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hω.2
          have hu : (splitVisit k ω).untopA = n := by rw [← hn]; rfl
          simpa [stoppedValue, hu] using (successiveVisit_eq_coe_iff.mp hn.symm).1)
    refine Measure.ext fun B hB ↦ ?_
    have hK_const : ∀ᵐ p ∂ρ, K p B = (fun _ : S × Bool ↦ nummelinLiftMeasure ν hC δ B) p :=
      hρ_true.mono fun p hp ↦ by
        rw [show p = (p.1, true) from Prod.ext rfl hp]
        exact congrArg (· B) (nummelinSplitKernel_apply_true κ hC hmin p.1)
    rw [Measure.bind_apply hB K.aemeasurable, _root_.smul_apply, smul_eq_mul,
      lintegral_congr_ae hK_const, lintegral_const, Measure.map_apply hY MeasurableSet.univ,
      Set.preimage_univ, Measure.restrict_apply_univ, mul_comm]
  rw [hKρ, Measure.markovChainLaw_eq_comp, Measure.markovChainLaw_eq_comp,
    Measure.bind_smul _ _ K.markovChainKernel.measurable.aemeasurable]

end MeasurableRenewal

end SplitVisitAndRenewal

/-! ### 4. `[Nontrivial]` Witnesses -/

section Witnesses

/-- Uniform probability measure `(1 / 2) δ_false + (1 / 2) δ_true` on `Bool`. -/
def twoStateSplitWitnessMeasure : Measure Bool :=
  ENNReal.ofReal (1 / 2) • Measure.dirac false + ENNReal.ofReal (1 / 2) • Measure.dirac true

/-- Definitional expansion of `ProbabilityTheory.twoStateSplitWitnessMeasure`. -/
theorem twoStateSplitWitnessMeasure_def : twoStateSplitWitnessMeasure =
    ENNReal.ofReal (1 / 2) • Measure.dirac false +
      ENNReal.ofReal (1 / 2) • Measure.dirac true := rfl

/-- `twoStateSplitWitnessMeasure` is a probability measure on `Bool`. -/
instance instIsProbabilityMeasureTwoStateSplitWitnessMeasure :
    IsProbabilityMeasure twoStateSplitWitnessMeasure := ⟨by
  rw [twoStateSplitWitnessMeasure]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, measure_univ, mul_one,
    ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  norm_num⟩

/-- Explicit two-state (`Bool`) Markov kernel `resetMixtureKernel (1 / 2) μ_unif`. -/
def twoStateSplitWitnessKernel : Kernel Bool Bool :=
  resetMixtureKernel (1 / 2) twoStateSplitWitnessMeasure

/-- Definitional expansion of `ProbabilityTheory.twoStateSplitWitnessKernel`. -/
theorem twoStateSplitWitnessKernel_def :
    twoStateSplitWitnessKernel = resetMixtureKernel (1 / 2) twoStateSplitWitnessMeasure := rfl

/-- `twoStateSplitWitnessKernel` is a Markov kernel on `Bool`. -/
instance instIsMarkovKernelTwoStateSplitWitnessKernel :
    IsMarkovKernel twoStateSplitWitnessKernel :=
  isMarkovKernel_resetMixtureKernel (by norm_num) (by norm_num) _

/-- `twoStateSplitWitnessMeasure` is invariant for `twoStateSplitWitnessKernel`. -/
theorem invariant_twoStateSplitWitness :
    twoStateSplitWitnessKernel.Invariant twoStateSplitWitnessMeasure := by
  rw [Kernel.Invariant]; refine Measure.ext fun A hA ↦ ?_
  rw [Measure.bind_apply hA twoStateSplitWitnessKernel.aemeasurable]
  have hf : (fun a ↦ twoStateSplitWitnessKernel a A) =
      fun a ↦ ENNReal.ofReal (1 - 1 / 2) * A.indicator 1 a +
        ENNReal.ofReal (1 / 2) * twoStateSplitWitnessMeasure A := by
    ext a
    simp [twoStateSplitWitnessKernel, resetMixtureKernel_apply, Measure.dirac_apply' _ hA]
  have hm1 : Measurable fun a : Bool ↦ ENNReal.ofReal (1 - 1 / 2) * A.indicator 1 a :=
    Measurable.mul measurable_const (measurable_one.indicator hA)
  rw [hf, lintegral_add_left hm1, lintegral_const_mul _ (measurable_one.indicator hA),
    show A.indicator (1 : Bool → ℝ≥0∞) = A.indicator (fun _ ↦ 1) from rfl,
    lintegral_indicator_const hA, one_mul, lintegral_const, measure_univ, mul_one, ← add_mul,
    ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  norm_num

/-- Positive `[Nontrivial]` witness: `twoStateSplitWitnessKernel` satisfies
`IsAccessibleSmallSetMinorized` on `C = {true}` with `m = 1`, `δ = 1 / 2`, and
`ν = twoStateSplitWitnessMeasure`. -/
theorem isAccessibleSmallSetMinorized_twoStateSplitWitness :
    IsAccessibleSmallSetMinorized twoStateSplitWitnessKernel 1 ({true} : Set Bool) (1 / 2)
      twoStateSplitWitnessMeasure := by
  refine ⟨zero_lt_one, by norm_num, measurableSet_singleton true, ?_, fun x ↦ ⟨1, ?_⟩⟩
  · rw [pow_one]
    exact isSmallSetDoeblinMinorized_resetMixtureKernel (ε := 1 / 2) (by norm_num)
      ({true} : Set Bool) twoStateSplitWitnessMeasure
  · simp only [pow_one, twoStateSplitWitnessKernel, resetMixtureKernel_apply,
      twoStateSplitWitnessMeasure, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton true), indicator_of_mem, mem_singleton_iff,
      Pi.one_apply, mul_one]
    exact lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
      (ENNReal.ofReal_pos.mpr (by norm_num)).ne')
      ((mul_le_mul_right le_add_self _).trans le_add_self)

/-- Small-set Doeblin minorization of `twoStateSplitWitnessKernel` on `{true}` at level `1 / 2`. -/
theorem isSmallSetDoeblinMinorized_twoStateSplitWitness :
    IsSmallSetDoeblinMinorized twoStateSplitWitnessKernel ({true} : Set Bool) (1 / 2)
      twoStateSplitWitnessMeasure := by
  simpa only [pow_one] using isAccessibleSmallSetMinorized_twoStateSplitWitness.smallSetDoeblin

/-- `nummelinSplitKernel` specialized to `twoStateSplitWitnessKernel` is a Markov kernel. -/
instance instIsMarkovKernelNummelinSplitTwoStateWitness :
    IsMarkovKernel (nummelinSplitKernel twoStateSplitWitnessKernel (measurableSet_singleton true)
      (1 / 2) twoStateSplitWitnessMeasure isSmallSetDoeblinMinorized_twoStateSplitWitness) :=
  isMarkovKernel_nummelinSplitKernel twoStateSplitWitnessKernel (measurableSet_singleton true)
    isSmallSetDoeblinMinorized_twoStateSplitWitness (by norm_num)

/-- Uniqueness witness: `twoStateSplitWitnessMeasure` is the unique invariant probability measure
of `twoStateSplitWitnessKernel`. -/
theorem eq_twoStateSplitWitnessMeasure_of_invariant {π : Measure Bool} [IsProbabilityMeasure π]
    (hπ : twoStateSplitWitnessKernel.Invariant π) : π = twoStateSplitWitnessMeasure :=
  isAccessibleSmallSetMinorized_twoStateSplitWitness.eq_of_invariant hπ
    invariant_twoStateSplitWitness

/-- Negative `[Nontrivial]` witness: `Kernel.id` on `Bool` does NOT satisfy
`IsAccessibleSmallSetMinorized` on `{true}` for any `m`, `δ`, `ν`. -/
theorem not_isAccessibleSmallSetMinorized_id_bool (m : ℕ) (δ : ℝ) (ν : Measure Bool) :
    ¬ IsAccessibleSmallSetMinorized (Kernel.id : Kernel Bool Bool) m ({true} : Set Bool) δ ν := by
  intro h; obtain ⟨n, hn⟩ := h.accessible false
  have hpow : ∀ k : ℕ, ((Kernel.id : Kernel Bool Bool) ^ k) = Kernel.id := fun k ↦ by
    induction k with
    | zero => rw [pow_zero, Kernel.one_def]
    | succ k ih => rw [pow_succ, ih, ← Kernel.one_def, mul_one]
  rw [hpow (n * m), Kernel.id_apply, Measure.dirac_apply' _ (measurableSet_singleton true)] at hn
  simp at hn

end Witnesses

end ProbabilityTheory
