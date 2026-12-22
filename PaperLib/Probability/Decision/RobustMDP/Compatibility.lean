module

public import PaperLib.Probability.Decision.RobustMDP.Bellman

import PaperLib.Analysis.Convex.Straszewicz
import Mathlib.Analysis.Convex.KreinMilman

/-!
# Finite-State Robust MDPs: DP-Compatibility, SSP, and Exposed-Point Rectangularity

Dynamic programming compatibility, simultaneous solvability properties (SSP), value-feasibility
equivalences, exposed-point characterization of compact convex rectangularity, and sharpness
counterexamples for finite-state discounted robust Markov decision processes.

## Main declarations

- Compatibility and SSP predicates: `ProbabilityTheory.IsStronglySDPCompatible`,
  `ProbabilityTheory.IsStronglySADPCompatible`, `ProbabilityTheory.IsWeaklySDPCompatible`,
  `ProbabilityTheory.IsWeaklySADPCompatible`, `ProbabilityTheory.HasStrongSSSP`,
  `ProbabilityTheory.HasStrongSASSP`, `ProbabilityTheory.HasWeakSSSP`,
  `ProbabilityTheory.HasWeakSASSP`, state-action reward equivalences
  (`ProbabilityTheory.isWeaklySDPCompatible_iff_forall_isStateActionReward`,
  `ProbabilityTheory.isWeaklySADPCompatible_iff_forall_isStateActionReward`), and downward
  implications (`ProbabilityTheory.HasStrongSASSP.hasStrongSSSP`,
  `ProbabilityTheory.HasStrongSASSP.hasWeakSASSP`,
  `ProbabilityTheory.HasStrongSSSP.hasWeakSSSP`,
  `ProbabilityTheory.HasWeakSASSP.hasWeakSSSP`,
  `ProbabilityTheory.IsStronglySDPCompatible.isWeaklySDPCompatible`,
  `ProbabilityTheory.IsStronglySADPCompatible.isWeaklySADPCompatible`,
  `ProbabilityTheory.IsStronglySADPCompatible.isStronglySDPCompatible`,
  `ProbabilityTheory.IsWeaklySADPCompatible.isWeaklySDPCompatible`,
  `ProbabilityTheory.rmdpSAValue_eq_rmdpSValue_of_isStronglySADPCompatible`,
  `ProbabilityTheory.rmdpSAValue_eq_rmdpSValue_of_isWeaklySADPCompatible`).
- Equivalence of compatibility, value feasibility, and SSP:
  `ProbabilityTheory.HasStrongSSSP.isStronglySDPCompatible`,
  `ProbabilityTheory.HasStrongSASSP.isStronglySADPCompatible`,
  `ProbabilityTheory.HasWeakSSSP.isWeaklySDPCompatible`,
  `ProbabilityTheory.HasWeakSASSP.isWeaklySADPCompatible`,
  `ProbabilityTheory.tfae_isStronglySDPCompatible`,
  `ProbabilityTheory.tfae_isStronglySADPCompatible`,
  `ProbabilityTheory.tfae_isWeaklySDPCompatible`,
  `ProbabilityTheory.tfae_isWeaklySADPCompatible`.
- Exposed-point characterization of rectangularity:
  `ProbabilityTheory.IsSRectangular.hasStrongSSSP`,
  `ProbabilityTheory.IsSARectangular.hasStrongSASSP`,
  `ProbabilityTheory.hasStrongSSSP_iff_isSRectangular`,
  `ProbabilityTheory.hasStrongSASSP_iff_isSARectangular`,
  `ProbabilityTheory.isStronglySDPCompatible_iff_isSRectangular`,
  `ProbabilityTheory.isStronglySADPCompatible_iff_isSARectangular`.
- Sharpness and `Fin 2` witnesses: positive and negative `Fin 2` witnesses for all eight
  predicates, `ProbabilityTheory.exists_hasStrongSASSP_not_isSRectangular_fin_two`,
  `ProbabilityTheory.not_hasStrongSSSP_empty`, and `ProbabilityTheory.not_hasStrongSASSP_empty`.

## References

* Julien Grand-Clément, Nian Si, Shengbo Wang, *Dynamic Programming-Compatible Uncertainty Sets
  in Robust Markov Decision Processes*, arXiv:2411.08435 (2024) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open scoped BigOperators
open Finset

namespace ProbabilityTheory

/-! ### 1. DP-Compatibility and Simultaneous Solvability Predicates -/

section Predicates

variable {S A : Type*}

/-- An uncertainty set `Ps` is strongly `s`-DP-compatible if for every stationary policy `π`,
arbitrary reward tensor `r`, discount factor `γ ∈ [0, 1)`, and initial distribution `μ`, the
worst-case expected nominal policy value equals `∑ s, μ s * rmdpSValue Ps r γ π s`. -/
def IsStronglySDPCompatible [Fintype S] [Fintype A] (Ps : Set (S → A → S → ℝ)) : Prop :=
  ∀ (π : S → A → ℝ) (r : S → A → S → ℝ) (γ : ℝ) (μ : S → ℝ),
    IsStationaryPolicy π → 0 ≤ γ → γ < 1 → IsProbDist μ →
      sInf ((fun P ↦ ∑ s, μ s * rmdpNominalValue r γ π P s) '' Ps) =
        ∑ s, μ s * rmdpSValue Ps r γ π s

/-- Unfolding formula for `ProbabilityTheory.IsStronglySDPCompatible`. -/
lemma isStronglySDPCompatible_def [Fintype S] [Fintype A] (Ps : Set (S → A → S → ℝ)) :
    IsStronglySDPCompatible Ps =
      (∀ (π : S → A → ℝ) (r : S → A → S → ℝ) (γ : ℝ) (μ : S → ℝ),
        IsStationaryPolicy π → 0 ≤ γ → γ < 1 → IsProbDist μ →
          sInf ((fun P ↦ ∑ s, μ s * rmdpNominalValue r γ π P s) '' Ps) =
            ∑ s, μ s * rmdpSValue Ps r γ π s) := rfl

/-- Characterization of `ProbabilityTheory.IsStronglySDPCompatible`. -/
@[simp, grind =] lemma isStronglySDPCompatible_iff [Fintype S] [Fintype A]
    {Ps : Set (S → A → S → ℝ)} : IsStronglySDPCompatible Ps ↔
      ∀ (π : S → A → ℝ) (r : S → A → S → ℝ) (γ : ℝ) (μ : S → ℝ),
        IsStationaryPolicy π → 0 ≤ γ → γ < 1 → IsProbDist μ →
          sInf ((fun P ↦ ∑ s, μ s * rmdpNominalValue r γ π P s) '' Ps) =
            ∑ s, μ s * rmdpSValue Ps r γ π s := Iff.rfl

/-- An uncertainty set `Ps` is strongly `(s, a)`-DP-compatible if for every stationary policy `π`,
arbitrary reward tensor `r`, discount factor `γ ∈ [0, 1)`, and initial distribution `μ`, the
worst-case expected nominal policy value equals `∑ s, μ s * rmdpSAValue Ps r γ π s`. -/
def IsStronglySADPCompatible [Fintype S] [Fintype A] (Ps : Set (S → A → S → ℝ)) : Prop :=
  ∀ (π : S → A → ℝ) (r : S → A → S → ℝ) (γ : ℝ) (μ : S → ℝ),
    IsStationaryPolicy π → 0 ≤ γ → γ < 1 → IsProbDist μ →
      sInf ((fun P ↦ ∑ s, μ s * rmdpNominalValue r γ π P s) '' Ps) =
        ∑ s, μ s * rmdpSAValue Ps r γ π s

/-- Unfolding formula for `ProbabilityTheory.IsStronglySADPCompatible`. -/
lemma isStronglySADPCompatible_def [Fintype S] [Fintype A] (Ps : Set (S → A → S → ℝ)) :
    IsStronglySADPCompatible Ps =
      (∀ (π : S → A → ℝ) (r : S → A → S → ℝ) (γ : ℝ) (μ : S → ℝ),
        IsStationaryPolicy π → 0 ≤ γ → γ < 1 → IsProbDist μ →
          sInf ((fun P ↦ ∑ s, μ s * rmdpNominalValue r γ π P s) '' Ps) =
            ∑ s, μ s * rmdpSAValue Ps r γ π s) := rfl

/-- Characterization of `ProbabilityTheory.IsStronglySADPCompatible`. -/
@[simp, grind =] lemma isStronglySADPCompatible_iff [Fintype S] [Fintype A]
    {Ps : Set (S → A → S → ℝ)} : IsStronglySADPCompatible Ps ↔
      ∀ (π : S → A → ℝ) (r : S → A → S → ℝ) (γ : ℝ) (μ : S → ℝ),
        IsStationaryPolicy π → 0 ≤ γ → γ < 1 → IsProbDist μ →
          sInf ((fun P ↦ ∑ s, μ s * rmdpNominalValue r γ π P s) '' Ps) =
            ∑ s, μ s * rmdpSAValue Ps r γ π s := Iff.rfl

/-- An uncertainty set `Ps` is weakly `s`-DP-compatible if for every stationary policy `π`,
next-state-independent reward `stateActionReward r₀`, discount factor `γ ∈ [0, 1)`, and initial
distribution `μ`, the worst-case expected nominal policy value equals
`∑ s, μ s * rmdpSValue Ps (stateActionReward r₀) γ π s`. -/
def IsWeaklySDPCompatible [Fintype S] [Fintype A] (Ps : Set (S → A → S → ℝ)) : Prop :=
  ∀ (π : S → A → ℝ) (r₀ : S → A → ℝ) (γ : ℝ) (μ : S → ℝ),
    IsStationaryPolicy π → 0 ≤ γ → γ < 1 → IsProbDist μ →
      sInf ((fun P ↦ ∑ s, μ s * rmdpNominalValue (stateActionReward r₀) γ π P s) '' Ps) =
        ∑ s, μ s * rmdpSValue Ps (stateActionReward r₀) γ π s

/-- Unfolding formula for `ProbabilityTheory.IsWeaklySDPCompatible`. -/
lemma isWeaklySDPCompatible_def [Fintype S] [Fintype A] (Ps : Set (S → A → S → ℝ)) :
    IsWeaklySDPCompatible Ps =
      (∀ (π : S → A → ℝ) (r₀ : S → A → ℝ) (γ : ℝ) (μ : S → ℝ),
        IsStationaryPolicy π → 0 ≤ γ → γ < 1 → IsProbDist μ →
          sInf ((fun P ↦ ∑ s, μ s * rmdpNominalValue (stateActionReward r₀) γ π P s) '' Ps) =
            ∑ s, μ s * rmdpSValue Ps (stateActionReward r₀) γ π s) := rfl

/-- Characterization of `ProbabilityTheory.IsWeaklySDPCompatible`. -/
@[simp, grind =] lemma isWeaklySDPCompatible_iff [Fintype S] [Fintype A]
    {Ps : Set (S → A → S → ℝ)} : IsWeaklySDPCompatible Ps ↔
      ∀ (π : S → A → ℝ) (r₀ : S → A → ℝ) (γ : ℝ) (μ : S → ℝ),
        IsStationaryPolicy π → 0 ≤ γ → γ < 1 → IsProbDist μ →
          sInf ((fun P ↦ ∑ s, μ s * rmdpNominalValue (stateActionReward r₀) γ π P s) '' Ps) =
            ∑ s, μ s * rmdpSValue Ps (stateActionReward r₀) γ π s := Iff.rfl

/-- Characterization of `ProbabilityTheory.IsWeaklySDPCompatible` over all `IsStateActionReward`
tensors. -/
theorem isWeaklySDPCompatible_iff_forall_isStateActionReward [Fintype S] [Fintype A]
    {Ps : Set (S → A → S → ℝ)} : IsWeaklySDPCompatible Ps ↔
      ∀ (π : S → A → ℝ) (r : S → A → S → ℝ) (γ : ℝ) (μ : S → ℝ),
        IsStationaryPolicy π → IsStateActionReward r → 0 ≤ γ → γ < 1 → IsProbDist μ →
          sInf ((fun P ↦ ∑ s, μ s * rmdpNominalValue r γ π P s) '' Ps) =
            ∑ s, μ s * rmdpSValue Ps r γ π s := by
  refine ⟨fun h π r γ μ hπ hr hγ₀ hγ₁ hμ ↦ ?_, fun h π r₀ γ μ hπ hγ₀ hγ₁ hμ ↦
    h π (stateActionReward r₀) γ μ hπ (isStateActionReward_stateActionReward r₀) hγ₀ hγ₁ hμ⟩
  obtain ⟨r₀, rfl⟩ := isStateActionReward_iff_exists.mp hr
  exact h π r₀ γ μ hπ hγ₀ hγ₁ hμ

/-- An uncertainty set `Ps` is weakly `(s, a)`-DP-compatible if for every stationary policy `π`,
next-state-independent reward `stateActionReward r₀`, discount factor `γ ∈ [0, 1)`, and initial
distribution `μ`, the worst-case expected nominal policy value equals
`∑ s, μ s * rmdpSAValue Ps (stateActionReward r₀) γ π s`. -/
def IsWeaklySADPCompatible [Fintype S] [Fintype A] (Ps : Set (S → A → S → ℝ)) : Prop :=
  ∀ (π : S → A → ℝ) (r₀ : S → A → ℝ) (γ : ℝ) (μ : S → ℝ),
    IsStationaryPolicy π → 0 ≤ γ → γ < 1 → IsProbDist μ →
      sInf ((fun P ↦ ∑ s, μ s * rmdpNominalValue (stateActionReward r₀) γ π P s) '' Ps) =
        ∑ s, μ s * rmdpSAValue Ps (stateActionReward r₀) γ π s

/-- Unfolding formula for `ProbabilityTheory.IsWeaklySADPCompatible`. -/
lemma isWeaklySADPCompatible_def [Fintype S] [Fintype A] (Ps : Set (S → A → S → ℝ)) :
    IsWeaklySADPCompatible Ps =
      (∀ (π : S → A → ℝ) (r₀ : S → A → ℝ) (γ : ℝ) (μ : S → ℝ),
        IsStationaryPolicy π → 0 ≤ γ → γ < 1 → IsProbDist μ →
          sInf ((fun P ↦ ∑ s, μ s * rmdpNominalValue (stateActionReward r₀) γ π P s) '' Ps) =
            ∑ s, μ s * rmdpSAValue Ps (stateActionReward r₀) γ π s) := rfl

/-- Characterization of `ProbabilityTheory.IsWeaklySADPCompatible`. -/
@[simp, grind =] lemma isWeaklySADPCompatible_iff [Fintype S] [Fintype A]
    {Ps : Set (S → A → S → ℝ)} : IsWeaklySADPCompatible Ps ↔
      ∀ (π : S → A → ℝ) (r₀ : S → A → ℝ) (γ : ℝ) (μ : S → ℝ),
        IsStationaryPolicy π → 0 ≤ γ → γ < 1 → IsProbDist μ →
          sInf ((fun P ↦ ∑ s, μ s * rmdpNominalValue (stateActionReward r₀) γ π P s) '' Ps) =
            ∑ s, μ s * rmdpSAValue Ps (stateActionReward r₀) γ π s := Iff.rfl

/-- Characterization of `ProbabilityTheory.IsWeaklySADPCompatible` over all `IsStateActionReward`
tensors. -/
theorem isWeaklySADPCompatible_iff_forall_isStateActionReward [Fintype S] [Fintype A]
    {Ps : Set (S → A → S → ℝ)} : IsWeaklySADPCompatible Ps ↔
      ∀ (π : S → A → ℝ) (r : S → A → S → ℝ) (γ : ℝ) (μ : S → ℝ),
        IsStationaryPolicy π → IsStateActionReward r → 0 ≤ γ → γ < 1 → IsProbDist μ →
          sInf ((fun P ↦ ∑ s, μ s * rmdpNominalValue r γ π P s) '' Ps) =
            ∑ s, μ s * rmdpSAValue Ps r γ π s := by
  refine ⟨fun h π r γ μ hπ hr hγ₀ hγ₁ hμ ↦ ?_, fun h π r₀ γ μ hπ hγ₀ hγ₁ hμ ↦
    h π (stateActionReward r₀) γ μ hπ (isStateActionReward_stateActionReward r₀) hγ₀ hγ₁ hμ⟩
  obtain ⟨r₀, rfl⟩ := isStateActionReward_iff_exists.mp hr
  exact h π r₀ γ μ hπ hγ₀ hγ₁ hμ

/-- An uncertainty set `Ps` satisfies the strong `s`-simultaneous solvability property (`s`-SSP) if
for every tensor `V : S → A → S → ℝ`, there exists `P ∈ Ps` minimizing
`∑ a, ∑ s', P s a s' * V s a s'` simultaneously across all `s : S`. -/
def HasStrongSSSP [Fintype S] [Fintype A] (Ps : Set (S → A → S → ℝ)) : Prop :=
  ∀ V : S → A → S → ℝ, (⋂ s : S, sArgMin Ps (fun P ↦ ∑ a, ∑ s', P s a s' * V s a s')).Nonempty

/-- Unfolding formula for `ProbabilityTheory.HasStrongSSSP`. -/
lemma hasStrongSSSP_def [Fintype S] [Fintype A] (Ps : Set (S → A → S → ℝ)) :
    HasStrongSSSP Ps =
      (∀ V : S → A → S → ℝ,
        (⋂ s : S, sArgMin Ps (fun P ↦ ∑ a, ∑ s', P s a s' * V s a s')).Nonempty) := rfl

/-- Characterization of `ProbabilityTheory.HasStrongSSSP`. -/
@[simp, grind =] lemma hasStrongSSSP_iff [Fintype S] [Fintype A] {Ps : Set (S → A → S → ℝ)} :
    HasStrongSSSP Ps ↔ ∀ V : S → A → S → ℝ,
      (⋂ s : S, sArgMin Ps (fun P ↦ ∑ a, ∑ s', P s a s' * V s a s')).Nonempty := Iff.rfl

/-- An uncertainty set `Ps` satisfies the strong `(s, a)`-simultaneous solvability property
(`sa`-SSP) if for every tensor `V : S → A → S → ℝ`, there exists `P ∈ Ps` minimizing
`∑ s', P s a s' * V s a s'` simultaneously across all `(s, a) : S × A`. -/
def HasStrongSASSP [Fintype S] (Ps : Set (S → A → S → ℝ)) : Prop :=
  ∀ V : S → A → S → ℝ,
    (⋂ s : S, ⋂ a : A, sArgMin Ps (fun P ↦ ∑ s', P s a s' * V s a s')).Nonempty

/-- Unfolding formula for `ProbabilityTheory.HasStrongSASSP`. -/
lemma hasStrongSASSP_def [Fintype S] (Ps : Set (S → A → S → ℝ)) :
    HasStrongSASSP Ps = (∀ V : S → A → S → ℝ,
      (⋂ s : S, ⋂ a : A, sArgMin Ps (fun P ↦ ∑ s', P s a s' * V s a s')).Nonempty) := rfl

/-- Characterization of `ProbabilityTheory.HasStrongSASSP`. -/
@[simp, grind =] lemma hasStrongSASSP_iff [Fintype S] {Ps : Set (S → A → S → ℝ)} :
    HasStrongSASSP Ps ↔ ∀ V : S → A → S → ℝ,
      (⋂ s : S, ⋂ a : A, sArgMin Ps (fun P ↦ ∑ s', P s a s' * V s a s')).Nonempty := Iff.rfl

/-- An uncertainty set `Ps` satisfies the weak `s`-simultaneous solvability property if for every
stationary policy `π` and state-value vector `V : S → ℝ`, there exists `P ∈ Ps` minimizing
`∑ a, π s a * ∑ s', P s a s' * V s'` simultaneously across all `s : S`. -/
def HasWeakSSSP [Fintype S] [Fintype A] (Ps : Set (S → A → S → ℝ)) : Prop :=
  ∀ (π : S → A → ℝ) (V : S → ℝ), IsStationaryPolicy π →
    (⋂ s : S, sArgMin Ps (fun P ↦ ∑ a, π s a * ∑ s', P s a s' * V s')).Nonempty

/-- Unfolding formula for `ProbabilityTheory.HasWeakSSSP`. -/
lemma hasWeakSSSP_def [Fintype S] [Fintype A] (Ps : Set (S → A → S → ℝ)) :
    HasWeakSSSP Ps = (∀ (π : S → A → ℝ) (V : S → ℝ), IsStationaryPolicy π →
      (⋂ s : S, sArgMin Ps (fun P ↦ ∑ a, π s a * ∑ s', P s a s' * V s')).Nonempty) := rfl

/-- Characterization of `ProbabilityTheory.HasWeakSSSP`. -/
@[simp, grind =] lemma hasWeakSSSP_iff [Fintype S] [Fintype A] {Ps : Set (S → A → S → ℝ)} :
    HasWeakSSSP Ps ↔ ∀ (π : S → A → ℝ) (V : S → ℝ), IsStationaryPolicy π →
      (⋂ s : S, sArgMin Ps (fun P ↦ ∑ a, π s a * ∑ s', P s a s' * V s')).Nonempty := Iff.rfl

/-- An uncertainty set `Ps` satisfies the weak `(s, a)`-simultaneous solvability property if for
every state-value vector `V : S → ℝ`, there exists `P ∈ Ps` minimizing `∑ s', P s a s' * V s'`
simultaneously across all `(s, a) : S × A`. -/
def HasWeakSASSP [Fintype S] (Ps : Set (S → A → S → ℝ)) : Prop :=
  ∀ V : S → ℝ, (⋂ s : S, ⋂ a : A, sArgMin Ps (fun P ↦ ∑ s', P s a s' * V s')).Nonempty

/-- Unfolding formula for `ProbabilityTheory.HasWeakSASSP`. -/
lemma hasWeakSASSP_def [Fintype S] (Ps : Set (S → A → S → ℝ)) :
    HasWeakSASSP Ps = (∀ V : S → ℝ,
      (⋂ s : S, ⋂ a : A, sArgMin Ps (fun P ↦ ∑ s', P s a s' * V s')).Nonempty) := rfl

/-- Characterization of `ProbabilityTheory.HasWeakSASSP`. -/
@[simp, grind =] lemma hasWeakSASSP_iff [Fintype S] {Ps : Set (S → A → S → ℝ)} :
    HasWeakSASSP Ps ↔ ∀ V : S → ℝ,
      (⋂ s : S, ⋂ a : A, sArgMin Ps (fun P ↦ ∑ s', P s a s' * V s')).Nonempty := Iff.rfl

end Predicates

section DownwardImplications

variable {S A : Type*}

/-- Strong `(s, a)`-SSP implies strong `s`-SSP when the action space is nonempty. -/
theorem HasStrongSASSP.hasStrongSSSP [Fintype S] [Fintype A] [Nonempty A]
    {Ps : Set (S → A → S → ℝ)} (h : HasStrongSASSP Ps) : HasStrongSSSP Ps := by
  intro V
  obtain ⟨P, hP⟩ := h V
  rw [Set.mem_iInter] at hP
  obtain ⟨a₀⟩ := ‹Nonempty A›
  refine ⟨P, Set.mem_iInter.mpr fun s ↦ mem_sArgMin_iff.mpr ?_⟩
  have hP0 := mem_sArgMin_iff.mp ((Set.mem_iInter.mp (hP s)) a₀)
  exact ⟨hP0.1, fun Q hQ ↦ sum_le_sum fun a _ ↦
    (mem_sArgMin_iff.mp ((Set.mem_iInter.mp (hP s)) a)).2 Q hQ⟩

/-- Strong `(s, a)`-SSP implies weak `(s, a)`-SSP. -/
theorem HasStrongSASSP.hasWeakSASSP [Fintype S] {Ps : Set (S → A → S → ℝ)}
    (h : HasStrongSASSP Ps) : HasWeakSASSP Ps :=
  fun V ↦ h (fun _ _ s' ↦ V s')

/-- Strong `s`-SSP implies weak `s`-SSP. -/
theorem HasStrongSSSP.hasWeakSSSP [Fintype S] [Fintype A] {Ps : Set (S → A → S → ℝ)}
    (h : HasStrongSSSP Ps) : HasWeakSSSP Ps := by
  intro π V _
  obtain ⟨P, hP⟩ := h (fun s a s' ↦ π s a * V s')
  refine ⟨P, Set.mem_iInter.mpr fun s ↦ ?_⟩
  have hmin : ∀ Q : S → A → S → ℝ,
      (∑ a, ∑ s', Q s a s' * (π s a * V s')) = ∑ a, π s a * ∑ s', Q s a s' * V s' := by
    intro Q; refine sum_congr rfl fun a _ ↦ ?_
    rw [mul_sum]; exact sum_congr rfl fun s' _ ↦ by ring
  simpa only [hmin] using Set.mem_iInter.mp hP s

/-- Weak `(s, a)`-SSP implies weak `s`-SSP. -/
theorem HasWeakSASSP.hasWeakSSSP [Fintype S] [Fintype A] {Ps : Set (S → A → S → ℝ)}
    (h : HasWeakSASSP Ps) : HasWeakSSSP Ps := by
  intro π V hπ
  obtain ⟨P, hP⟩ := h V
  rw [Set.mem_iInter] at hP
  refine ⟨P, Set.mem_iInter.mpr fun s ↦ ?_⟩
  have : Nonempty S := ⟨s⟩
  obtain ⟨a₀⟩ := hπ.nonempty_action (S := S)
  have hP0 := mem_sArgMin_iff.mp ((Set.mem_iInter.mp (hP s)) a₀)
  exact mem_sArgMin_iff.mpr ⟨hP0.1, fun Q hQ ↦ sum_le_sum fun a _ ↦
    mul_le_mul_of_nonneg_left
      ((mem_sArgMin_iff.mp ((Set.mem_iInter.mp (hP s)) a)).2 Q hQ) (hπ.nonneg s a)⟩

/-- Strong `s`-DP-compatibility implies weak `s`-DP-compatibility. -/
theorem IsStronglySDPCompatible.isWeaklySDPCompatible [Fintype S] [Fintype A]
    {Ps : Set (S → A → S → ℝ)} (h : IsStronglySDPCompatible Ps) : IsWeaklySDPCompatible Ps :=
  fun π r₀ γ μ hπ hγ₀ hγ₁ hμ ↦ h π (stateActionReward r₀) γ μ hπ hγ₀ hγ₁ hμ

/-- Strong `(s, a)`-DP-compatibility implies weak `(s, a)`-DP-compatibility. -/
theorem IsStronglySADPCompatible.isWeaklySADPCompatible [Fintype S] [Fintype A]
    {Ps : Set (S → A → S → ℝ)} (h : IsStronglySADPCompatible Ps) : IsWeaklySADPCompatible Ps :=
  fun π r₀ γ μ hπ hγ₀ hγ₁ hμ ↦ h π (stateActionReward r₀) γ μ hπ hγ₀ hγ₁ hμ

private lemma rmdpSAValue_eq_rmdpSValue_of_sInf_eq [Fintype S] [Fintype A]
    {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty) (hPs : IsMDPKernelSet Ps)
    {r : S → A → S → ℝ} {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π : S → A → ℝ}
    (hπ : IsStationaryPolicy π)
    (heq : ∀ μ : S → ℝ, IsProbDist μ →
      sInf ((fun P ↦ ∑ s, μ s * rmdpNominalValue r γ π P s) '' Ps) =
        ∑ s, μ s * rmdpSAValue Ps r γ π s) :
    rmdpSAValue Ps r γ π = rmdpSValue Ps r γ π := by
  classical
  ext s
  refine le_antisymm (rmdpSAValue_le_rmdpSValue hPs_ne hPs r hγ₀ hγ₁ hπ s) ?_
  let μ : S → ℝ := fun s' ↦ if s' = s then 1 else 0
  have hμ : IsProbDist μ := isProbDist_ite_eq s
  have hsum : ∀ f : S → ℝ, ∑ s', μ s' * f s' = f s := fun f ↦ by
    simp [μ]
  calc rmdpSValue Ps r γ π s
      ≤ sInf ((fun P ↦ ∑ s', μ s' * rmdpNominalValue r γ π P s') '' Ps) :=
        le_csInf (hPs_ne.image _) fun _ ⟨P, hP, h⟩ ↦ h ▸ by
          dsimp only; rw [hsum]
          exact rmdpSValue_le_rmdpNominalValue hPs_ne hPs r hγ₀ hγ₁ hπ hP s
    _ = ∑ s', μ s' * rmdpSAValue Ps r γ π s' := heq μ hμ
    _ = rmdpSAValue Ps r γ π s := hsum _

/-- Under strong `(s, a)`-DP-compatibility, the `sa`- and `s`-rectangular policy values
coincide identically. -/
theorem rmdpSAValue_eq_rmdpSValue_of_isStronglySADPCompatible [Fintype S] [Fintype A]
    {Ps : Set (S → A → S → ℝ)} (hCompat : IsStronglySADPCompatible Ps)
    (r : S → A → S → ℝ) (γ : ℝ) (π : S → A → ℝ) :
    rmdpSAValue Ps r γ π = rmdpSValue Ps r γ π := by
  by_cases h : Ps.Nonempty ∧ IsMDPKernelSet Ps ∧ IsStationaryPolicy π ∧ 0 ≤ γ ∧ γ < 1
  · exact rmdpSAValue_eq_rmdpSValue_of_sInf_eq h.1 h.2.1 h.2.2.2.1 h.2.2.2.2 h.2.2.1
      fun μ hμ ↦ hCompat π r γ μ h.2.2.1 h.2.2.2.1 h.2.2.2.2 hμ
  · rw [rmdpSAValue_of_not Ps r γ π h, rmdpSValue_of_not Ps r γ π h]

/-- Under weak `(s, a)`-DP-compatibility, the `sa`- and `s`-rectangular policy values coincide for
every state-action reward tensor satisfying `IsStateActionReward`. -/
theorem rmdpSAValue_eq_rmdpSValue_of_isWeaklySADPCompatible [Fintype S] [Fintype A]
    {Ps : Set (S → A → S → ℝ)} (hCompat : IsWeaklySADPCompatible Ps)
    {r : S → A → S → ℝ} (hr : IsStateActionReward r) (γ : ℝ) (π : S → A → ℝ) :
    rmdpSAValue Ps r γ π = rmdpSValue Ps r γ π := by
  by_cases h : Ps.Nonempty ∧ IsMDPKernelSet Ps ∧ IsStationaryPolicy π ∧ 0 ≤ γ ∧ γ < 1
  · exact rmdpSAValue_eq_rmdpSValue_of_sInf_eq h.1 h.2.1 h.2.2.2.1 h.2.2.2.2 h.2.2.1
      fun μ hμ ↦ isWeaklySADPCompatible_iff_forall_isStateActionReward.mp hCompat
        π r γ μ h.2.2.1 hr h.2.2.2.1 h.2.2.2.2 hμ
  · rw [rmdpSAValue_of_not Ps r γ π h, rmdpSValue_of_not Ps r γ π h]

/-- Strong `(s, a)`-DP-compatibility implies strong `s`-DP-compatibility. -/
theorem IsStronglySADPCompatible.isStronglySDPCompatible [Fintype S] [Fintype A]
    {Ps : Set (S → A → S → ℝ)} (hCompat : IsStronglySADPCompatible Ps) :
    IsStronglySDPCompatible Ps := by
  intro π r γ μ hπ hγ₀ hγ₁ hμ
  rw [← rmdpSAValue_eq_rmdpSValue_of_isStronglySADPCompatible hCompat r γ π]
  exact hCompat π r γ μ hπ hγ₀ hγ₁ hμ

/-- Weak `(s, a)`-DP-compatibility implies weak `s`-DP-compatibility. -/
theorem IsWeaklySADPCompatible.isWeaklySDPCompatible [Fintype S] [Fintype A]
    {Ps : Set (S → A → S → ℝ)} (hCompat : IsWeaklySADPCompatible Ps) :
    IsWeaklySDPCompatible Ps := by
  intro π r₀ γ μ hπ hγ₀ hγ₁ hμ
  rw [← rmdpSAValue_eq_rmdpSValue_of_isWeaklySADPCompatible hCompat
    (isStateActionReward_stateActionReward r₀) γ π]
  exact hCompat π r₀ γ μ hπ hγ₀ hγ₁ hμ

end DownwardImplications

/-! ### 2. Equivalence of Compatibility, Value Feasibility, and SSP -/

section SSPEquivalence

private lemma bddBelow_image_saSum {S A : Type*} [Fintype S] {Ps : Set (S → A → S → ℝ)}
    (hPs : IsMDPKernelSet Ps) (W : S → ℝ) (s : S) (a : A) :
    BddBelow ((fun P ↦ ∑ s', P s a s' * W s') '' Ps) := by
  refine ⟨-∑ s', |W s'|, fun _ ⟨P, hP, h⟩ ↦ h ▸ ?_⟩
  have hp := isMDPTransitionKernel_iff_forall_isProbDist.mp (hPs P hP) s a
  exact (abs_le.mp <| (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s' _ ↦ by
    rw [abs_mul, abs_of_nonneg (hp.nonneg s')]
    exact mul_le_of_le_one_left (abs_nonneg _) (hp.le_one s'))).1

variable {S A : Type*} [Fintype S] [Fintype A]

private lemma sInf_sum_mul_eq_of_le_of_exists {Ps : Set (S → A → S → ℝ)}
    (hPs_ne : Ps.Nonempty) (hPs : IsMDPKernelSet Ps) {r : S → A → S → ℝ} {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π : S → A → ℝ} (hπ : IsStationaryPolicy π)
    {μ : S → ℝ} (hμ : IsProbDist μ) {w : S → ℝ}
    (hle : ∀ P ∈ Ps, w ≤ rmdpNominalValue r γ π P)
    (hex : ∃ P ∈ Ps, rmdpNominalValue r γ π P = w) :
    sInf ((fun P ↦ ∑ s, μ s * rmdpNominalValue r γ π P s) '' Ps) = ∑ s, μ s * w s := by
  obtain ⟨Phat, hPhat, hPhat_eq⟩ := hex
  refine le_antisymm ?_ (le_csInf (hPs_ne.image _) fun _ ⟨P, hP, h⟩ ↦ h ▸
    sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hle P hP s) (hμ.nonneg s))
  calc sInf ((fun P ↦ ∑ s, μ s * rmdpNominalValue r γ π P s) '' Ps)
      ≤ ∑ s, μ s * rmdpNominalValue r γ π Phat s :=
        csInf_le (bddBelow_image_sum_mul_rmdpNominalValue hPs r hπ hγ₀ hγ₁ μ) ⟨Phat, hPhat, rfl⟩
    _ = ∑ s, μ s * w s := by simp only [hPhat_eq]

/-- Strong `s`-SSP implies strong `s`-DP-compatibility without requiring compactness of `Ps`. -/
theorem HasStrongSSSP.isStronglySDPCompatible {Ps : Set (S → A → S → ℝ)}
    (hPs_ne : Ps.Nonempty) (hPs : IsMDPKernelSet Ps) (hSSP : HasStrongSSSP Ps) :
    IsStronglySDPCompatible Ps := by
  intro π r γ μ hπ hγ₀ hγ₁ hμ
  let u : S → ℝ := rmdpSValue Ps r γ π
  obtain ⟨Phat, hPhat_i⟩ := hSSP (fun s a s' ↦ π s a * (r s a s' + γ * u s'))
  have hS : Nonempty S := hμ.nonempty
  obtain ⟨s₀⟩ := hS
  have hPhat : Phat ∈ Ps := (mem_sArgMin_iff.mp (Set.mem_iInter.mp hPhat_i s₀)).1
  have hfix : rmdpNominalBellmanOp r γ π Phat u = u := by
    ext s
    have hs := mem_sArgMin_iff.mp (Set.mem_iInter.mp hPhat_i s)
    have hsum : ∀ P : S → A → S → ℝ,
        ∑ a, ∑ s', P s a s' * (π s a * (r s a s' + γ * u s')) =
          rmdpNominalBellmanOp r γ π P u s := fun P ↦ by
      rw [rmdpNominalBellmanOp_apply]
      exact sum_congr rfl fun a _ ↦ by
        rw [mul_sum]; exact sum_congr rfl fun s' _ ↦ by ring
    have hle : rmdpNominalBellmanOp r γ π Phat u s ≤ rmdpSBellmanOp Ps r γ π u s := by
      rw [rmdpSBellmanOp_apply]
      exact le_csInf (hPs_ne.image _) fun _ ⟨Q, hQ, h⟩ ↦ h ▸ by
        dsimp only; rw [← hsum Phat, ← hsum Q]; exact hs.2 Q hQ
    exact (le_antisymm hle (rmdpSBellmanOp_le_nominal hPs r γ π u hPhat s)).trans
      (congr_fun (rmdpSBellmanOp_rmdpSValue hPs_ne hPs r hγ₀ hγ₁ hπ) s)
  exact sInf_sum_mul_eq_of_le_of_exists hPs_ne hPs hγ₀ hγ₁ hπ hμ
    (fun P hP ↦ rmdpSValue_le_rmdpNominalValue hPs_ne hPs r hγ₀ hγ₁ hπ hP)
    ⟨Phat, hPhat, (eq_rmdpNominalValue_of_fixedPt r hπ (hPs Phat hPhat) hγ₀ hγ₁ hfix).symm⟩

/-- Strong `(s, a)`-SSP implies strong `(s, a)`-DP-compatibility without requiring compactness
of `Ps`. -/
theorem HasStrongSASSP.isStronglySADPCompatible {Ps : Set (S → A → S → ℝ)}
    (hPs_ne : Ps.Nonempty) (hPs : IsMDPKernelSet Ps) (hSSP : HasStrongSASSP Ps) :
    IsStronglySADPCompatible Ps := by
  intro π r γ μ hπ hγ₀ hγ₁ hμ
  let uhat : S → ℝ := rmdpSAValue Ps r γ π
  obtain ⟨Phat, hPhat_i⟩ := hSSP (fun s a s' ↦ r s a s' + γ * uhat s')
  have hS : Nonempty S := hμ.nonempty
  have hA : Nonempty A := hπ.nonempty_action (S := S)
  obtain ⟨s₀⟩ := hS
  obtain ⟨a₀⟩ := hA
  have hPhat : Phat ∈ Ps :=
    (mem_sArgMin_iff.mp (Set.mem_iInter.mp (Set.mem_iInter.mp hPhat_i s₀) a₀)).1
  have hfix : rmdpNominalBellmanOp r γ π Phat uhat = uhat := by
    ext s
    have hrow : ∀ a, ∑ s', Phat s a s' * (r s a s' + γ * uhat s') =
        sInf ((fun P ↦ ∑ s', P s a s' * (r s a s' + γ * uhat s')) '' Ps) := fun a ↦ by
      have hsa := mem_sArgMin_iff.mp (Set.mem_iInter.mp (Set.mem_iInter.mp hPhat_i s) a)
      refine le_antisymm (le_csInf (hPs_ne.image _) fun _ ⟨Q, hQ, h⟩ ↦ h ▸ hsa.2 Q hQ) ?_
      exact csInf_le (bddBelow_image_saSum hPs (fun s' ↦ r s a s' + γ * uhat s') s a)
        ⟨Phat, hPhat, rfl⟩
    calc rmdpNominalBellmanOp r γ π Phat uhat s
        = ∑ a, π s a * sInf ((fun P ↦ ∑ s', P s a s' * (r s a s' + γ * uhat s')) '' Ps) := by
          rw [rmdpNominalBellmanOp_apply]; exact sum_congr rfl fun a _ ↦ congr_arg _ (hrow a)
      _ = rmdpSABellmanOp Ps r γ π uhat s := (rmdpSABellmanOp_apply Ps r γ π uhat s).symm
      _ = uhat s := congr_fun (rmdpSABellmanOp_rmdpSAValue hPs_ne hPs r hγ₀ hγ₁ hπ) s
  exact sInf_sum_mul_eq_of_le_of_exists hPs_ne hPs hγ₀ hγ₁ hπ hμ
    (fun P hP ↦ rmdpSAValue_le_rmdpNominalValue hPs_ne hPs r hγ₀ hγ₁ hπ hP)
    ⟨Phat, hPhat, (eq_rmdpNominalValue_of_fixedPt r hπ (hPs Phat hPhat) hγ₀ hγ₁ hfix).symm⟩

/-- Weak `s`-SSP implies weak `s`-DP-compatibility without requiring compactness of `Ps`. -/
theorem HasWeakSSSP.isWeaklySDPCompatible {Ps : Set (S → A → S → ℝ)}
    (hPs_ne : Ps.Nonempty) (hPs : IsMDPKernelSet Ps) (hSSP : HasWeakSSSP Ps) :
    IsWeaklySDPCompatible Ps := by
  intro π r₀ γ μ hπ hγ₀ hγ₁ hμ
  let u : S → ℝ := rmdpSValue Ps (stateActionReward r₀) γ π
  obtain ⟨Phat, hPhat_i⟩ := hSSP π (fun s' ↦ γ * u s') hπ
  have hS : Nonempty S := hμ.nonempty
  obtain ⟨s₀⟩ := hS
  have hPhat : Phat ∈ Ps := (mem_sArgMin_iff.mp (Set.mem_iInter.mp hPhat_i s₀)).1
  have hfix : rmdpNominalBellmanOp (stateActionReward r₀) γ π Phat u = u := by
    ext s
    have hs := mem_sArgMin_iff.mp (Set.mem_iInter.mp hPhat_i s)
    have hfac : ∀ Q ∈ Ps, rmdpNominalBellmanOp (stateActionReward r₀) γ π Q u s =
        (∑ a, π s a * r₀ s a) + ∑ a, π s a * ∑ s', Q s a s' * (γ * u s') := fun Q hQ ↦ by
      rw [rmdpNominalBellmanOp_stateActionReward (hPs Q hQ)]
      simp only [mul_add, sum_add_distrib]; congr 1
      refine sum_congr rfl fun a _ ↦ ?_
      simp only [mul_sum]; exact sum_congr rfl fun s' _ ↦ by ring
    have hle : rmdpNominalBellmanOp (stateActionReward r₀) γ π Phat u s ≤
        rmdpSBellmanOp Ps (stateActionReward r₀) γ π u s := by
      rw [rmdpSBellmanOp_apply]
      refine le_csInf (hPs_ne.image _) fun _ ⟨Q, hQ, h⟩ ↦ h ▸ ?_
      dsimp only; rw [hfac Phat hPhat, hfac Q hQ]
      exact add_le_add le_rfl (hs.2 Q hQ)
    exact (le_antisymm hle (rmdpSBellmanOp_le_nominal hPs _ γ π u hPhat s)).trans
      (congr_fun (rmdpSBellmanOp_rmdpSValue hPs_ne hPs _ hγ₀ hγ₁ hπ) s)
  exact sInf_sum_mul_eq_of_le_of_exists hPs_ne hPs hγ₀ hγ₁ hπ hμ
    (fun P hP ↦ rmdpSValue_le_rmdpNominalValue hPs_ne hPs _ hγ₀ hγ₁ hπ hP)
    ⟨Phat, hPhat, (eq_rmdpNominalValue_of_fixedPt _ hπ (hPs Phat hPhat) hγ₀ hγ₁ hfix).symm⟩

/-- Weak `(s, a)`-SSP implies weak `(s, a)`-DP-compatibility without requiring compactness
of `Ps`. -/
theorem HasWeakSASSP.isWeaklySADPCompatible {Ps : Set (S → A → S → ℝ)}
    (hPs_ne : Ps.Nonempty) (hPs : IsMDPKernelSet Ps) (hSSP : HasWeakSASSP Ps) :
    IsWeaklySADPCompatible Ps := by
  intro π r₀ γ μ hπ hγ₀ hγ₁ hμ
  let uhat : S → ℝ := rmdpSAValue Ps (stateActionReward r₀) γ π
  obtain ⟨Phat, hPhat_i⟩ := hSSP (fun s' ↦ γ * uhat s')
  have hS : Nonempty S := hμ.nonempty
  have hA : Nonempty A := hπ.nonempty_action (S := S)
  obtain ⟨s₀⟩ := hS
  obtain ⟨a₀⟩ := hA
  have hPhat : Phat ∈ Ps :=
    (mem_sArgMin_iff.mp (Set.mem_iInter.mp (Set.mem_iInter.mp hPhat_i s₀) a₀)).1
  have hfix : rmdpNominalBellmanOp (stateActionReward r₀) γ π Phat uhat = uhat := by
    ext s
    have hfac : ∀ Q ∈ Ps, ∀ a, ∑ s', Q s a s' * (stateActionReward r₀ s a s' + γ * uhat s') =
        r₀ s a + ∑ s', Q s a s' * (γ * uhat s') := fun Q hQ a ↦ by
      rw [sum_stateActionReward_add_mul
        (isMDPTransitionKernel_iff_forall_isProbDist.mp (hPs Q hQ) s a)]
      congr 1; rw [mul_sum]; exact sum_congr rfl fun s' _ ↦ by ring
    have hrow : ∀ a, ∑ s', Phat s a s' * (stateActionReward r₀ s a s' + γ * uhat s') =
        sInf ((fun P ↦ ∑ s', P s a s' * (stateActionReward r₀ s a s' + γ * uhat s')) '' Ps) :=
      fun a ↦ by
        have hsa := mem_sArgMin_iff.mp (Set.mem_iInter.mp (Set.mem_iInter.mp hPhat_i s) a)
        refine le_antisymm (le_csInf (hPs_ne.image _) fun _ ⟨Q, hQ, h⟩ ↦ h ▸ by
          dsimp only; rw [hfac Phat hPhat a, hfac Q hQ a]
          exact add_le_add le_rfl (hsa.2 Q hQ)) ?_
        exact csInf_le
          (bddBelow_image_saSum hPs (fun s' ↦ stateActionReward r₀ s a s' + γ * uhat s') s a)
          ⟨Phat, hPhat, rfl⟩
    calc rmdpNominalBellmanOp (stateActionReward r₀) γ π Phat uhat s
        = ∑ a, π s a *
            sInf ((fun P ↦ ∑ s', P s a s' * (stateActionReward r₀ s a s' + γ * uhat s')) '' Ps) :=
          by rw [rmdpNominalBellmanOp_apply]; exact sum_congr rfl fun a _ ↦ congr_arg _ (hrow a)
      _ = rmdpSABellmanOp Ps (stateActionReward r₀) γ π uhat s :=
          (rmdpSABellmanOp_apply Ps _ γ π uhat s).symm
      _ = uhat s := congr_fun (rmdpSABellmanOp_rmdpSAValue hPs_ne hPs _ hγ₀ hγ₁ hπ) s
  exact sInf_sum_mul_eq_of_le_of_exists hPs_ne hPs hγ₀ hγ₁ hπ hμ
    (fun P hP ↦ rmdpSAValue_le_rmdpNominalValue hPs_ne hPs _ hγ₀ hγ₁ hπ hP)
    ⟨Phat, hPhat, (eq_rmdpNominalValue_of_fixedPt _ hπ (hPs Phat hPhat) hγ₀ hγ₁ hfix).symm⟩

private lemma exists_nominalValue_eq_of_sInf_eq [Nonempty S] {Ps : Set (S → A → S → ℝ)}
    (hPs_ne : Ps.Nonempty) (hc : IsCompact Ps) (hPs : IsMDPKernelSet Ps)
    {r : S → A → S → ℝ} {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π : S → A → ℝ}
    (hπ : IsStationaryPolicy π) {w : S → ℝ}
    (hle : ∀ P ∈ Ps, w ≤ rmdpNominalValue r γ π P)
    (heq : sInf ((fun P ↦ ∑ s, (Fintype.card S : ℝ)⁻¹ * rmdpNominalValue r γ π P s) '' Ps) =
      ∑ s, (Fintype.card S : ℝ)⁻¹ * w s) :
    ∃ P ∈ Ps, rmdpNominalValue r γ π P = w := by
  let μ₀ : S → ℝ := fun _ ↦ (Fintype.card S : ℝ)⁻¹
  have hcont : ContinuousOn (fun P ↦ ∑ s, μ₀ s * rmdpNominalValue r γ π P s) Ps :=
    (continuousOn_sum_mul_rmdpNominalValue r hπ hγ₀ hγ₁ μ₀).mono
      (isMDPKernelSet_iff_subset.mp hPs)
  obtain ⟨Phat, hPhat, hmin⟩ := hc.exists_isMinOn hPs_ne hcont
  have hsInf : ∑ s, μ₀ s * rmdpNominalValue r γ π Phat s = ∑ s, μ₀ s * w s := by
    refine le_antisymm ?_ ?_
    · rw [← heq]
      exact le_csInf (hPs_ne.image _) fun _ ⟨Q, hQ, h⟩ ↦ h ▸ hmin hQ
    · rw [← heq]
      exact csInf_le (bddBelow_image_sum_mul_rmdpNominalValue hPs r hπ hγ₀ hγ₁ μ₀)
        ⟨Phat, hPhat, rfl⟩
  have hzero : ∑ s, μ₀ s * (rmdpNominalValue r γ π Phat s - w s) = 0 := by
    simp only [mul_sub, sum_sub_distrib, hsInf, sub_self]
  have hterm := (sum_eq_zero_iff_of_nonneg fun s _ ↦
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (sub_nonneg.mpr (hle Phat hPhat s))).mp hzero
  refine ⟨Phat, hPhat, funext fun s ↦ ?_⟩
  have hne : μ₀ s ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  exact sub_eq_zero.mp ((mul_eq_zero.mp (hterm s (mem_univ s))).resolve_left hne)

private lemma isProbDist_uniform_state [Nonempty S] :
    IsProbDist (fun _ : S ↦ (Fintype.card S : ℝ)⁻¹) :=
  isProbDist_iff.mpr ⟨fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _), by
    simp [Fintype.card_ne_zero]⟩

/-- Equivalence of strong `s`-DP-compatibility, uniform value feasibility, and strong `s`-SSP for
nonempty compact uncertainty sets on nonempty finite state and action spaces. -/
theorem tfae_isStronglySDPCompatible [Nonempty S] [Nonempty A] {Ps : Set (S → A → S → ℝ)}
    (hPs_ne : Ps.Nonempty) (hc : IsCompact Ps) (hPs : IsMDPKernelSet Ps) :
    List.TFAE
      [ IsStronglySDPCompatible Ps,
        ∀ (π : S → A → ℝ) (r : S → A → S → ℝ) (γ : ℝ),
          IsStationaryPolicy π → 0 ≤ γ → γ < 1 →
            ∃ P ∈ Ps, rmdpNominalValue r γ π P = rmdpSValue Ps r γ π,
        HasStrongSSSP Ps ] := by
  tfae_have 1 → 2 := fun hCompat π r γ hπ hγ₀ hγ₁ ↦
    exists_nominalValue_eq_of_sInf_eq hPs_ne hc hPs hγ₀ hγ₁ hπ
      (fun P hP ↦ rmdpSValue_le_rmdpNominalValue hPs_ne hPs r hγ₀ hγ₁ hπ hP)
      (hCompat π r γ _ hπ hγ₀ hγ₁ isProbDist_uniform_state)
  tfae_have 2 → 3 := fun hFeas V ↦ by
    let π : S → A → ℝ := uniformStationaryPolicy
    have hπ := isStationaryPolicy_uniformStationaryPolicy S A
    obtain ⟨Phat, hPhat, hval⟩ := hFeas π V 0 hπ le_rfl zero_lt_one
    have hfix_nom := rmdpNominalBellmanOp_rmdpNominalValue V hπ (hPs Phat hPhat) le_rfl zero_lt_one
    have hfix_s := rmdpSBellmanOp_rmdpSValue hPs_ne hPs V le_rfl zero_lt_one hπ
    refine ⟨Phat, Set.mem_iInter.mpr fun s ↦ mem_sArgMin_iff.mpr ⟨hPhat, fun Q hQ ↦ ?_⟩⟩
    have hcA : (0 : ℝ) < (Fintype.card A : ℝ)⁻¹ :=
      inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
    have hle := rmdpSBellmanOp_le_nominal hPs V 0 π (rmdpSValue Ps V 0 π) hQ s
    rw [hfix_s, ← hval, ← hfix_nom] at hle
    simp only [rmdpNominalBellmanOp_apply, π, uniformStationaryPolicy_apply, zero_mul, add_zero,
      ← mul_sum] at hle
    exact le_of_mul_le_mul_left hle hcA
  tfae_have 3 → 1 := fun hSSP ↦ hSSP.isStronglySDPCompatible hPs_ne hPs
  tfae_finish

/-- Equivalence of strong `(s, a)`-DP-compatibility, uniform value feasibility, and strong
`(s, a)`-SSP for nonempty compact uncertainty sets on nonempty finite state and action spaces. -/
theorem tfae_isStronglySADPCompatible [Nonempty S] [Nonempty A] {Ps : Set (S → A → S → ℝ)}
    (hPs_ne : Ps.Nonempty) (hc : IsCompact Ps) (hPs : IsMDPKernelSet Ps) :
    List.TFAE
      [ IsStronglySADPCompatible Ps,
        ∀ (π : S → A → ℝ) (r : S → A → S → ℝ) (γ : ℝ),
          IsStationaryPolicy π → 0 ≤ γ → γ < 1 →
            ∃ P ∈ Ps, rmdpNominalValue r γ π P = rmdpSAValue Ps r γ π,
        HasStrongSASSP Ps ] := by
  tfae_have 1 → 2 := fun hCompat π r γ hπ hγ₀ hγ₁ ↦
    exists_nominalValue_eq_of_sInf_eq hPs_ne hc hPs hγ₀ hγ₁ hπ
      (fun P hP ↦ rmdpSAValue_le_rmdpNominalValue hPs_ne hPs r hγ₀ hγ₁ hπ hP)
      (hCompat π r γ _ hπ hγ₀ hγ₁ isProbDist_uniform_state)
  tfae_have 2 → 3 := fun hFeas V ↦ by
    let π : S → A → ℝ := uniformStationaryPolicy
    have hπ := isStationaryPolicy_uniformStationaryPolicy S A
    obtain ⟨Phat, hPhat, hval⟩ := hFeas π V 0 hπ le_rfl zero_lt_one
    have hfix_nom := rmdpNominalBellmanOp_rmdpNominalValue V hπ (hPs Phat hPhat) le_rfl zero_lt_one
    have hfix_sa := rmdpSABellmanOp_rmdpSAValue hPs_ne hPs V le_rfl zero_lt_one hπ
    refine ⟨Phat, Set.mem_iInter.mpr fun s ↦ Set.mem_iInter.mpr fun a ↦
      mem_sArgMin_iff.mpr ⟨hPhat, fun Q hQ ↦ ?_⟩⟩
    have hzero : ∑ b : A, (Fintype.card A : ℝ)⁻¹ * (∑ s', Phat s b s' * V s b s' -
        sInf ((fun P ↦ ∑ s', P s b s' * V s b s') '' Ps)) = 0 := by
      have heq := congr_fun (hfix_nom.trans (hval.trans hfix_sa.symm)) s
      simp only [rmdpNominalBellmanOp_apply, rmdpSABellmanOp_apply, uniformStationaryPolicy_apply,
        zero_mul, add_zero] at heq
      rw [← sub_eq_zero, ← sum_sub_distrib] at heq
      simpa only [mul_sub] using heq
    have hbdd : ∀ b, BddBelow ((fun P ↦ ∑ s', P s b s' * V s b s') '' Ps) :=
      fun b ↦ bddBelow_image_saSum hPs (fun s' ↦ V s b s') s b
    have hterm := (sum_eq_zero_iff_of_nonneg fun b _ ↦
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (sub_nonneg.mpr (csInf_le (hbdd b) ⟨Phat, hPhat, rfl⟩))).mp hzero
    have hne : (Fintype.card A : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    have ha_eq := sub_eq_zero.mp ((mul_eq_zero.mp (hterm a (mem_univ a))).resolve_left hne)
    dsimp only at ha_eq
    rw [ha_eq]
    exact csInf_le (hbdd a) ⟨Q, hQ, rfl⟩
  tfae_have 3 → 1 := fun hSSP ↦ hSSP.isStronglySADPCompatible hPs_ne hPs
  tfae_finish

/-- Equivalence of weak `s`-DP-compatibility, uniform value feasibility, and weak `s`-SSP for
nonempty compact uncertainty sets on a nonempty finite state space and finite action space. -/
theorem tfae_isWeaklySDPCompatible [Nonempty S] {Ps : Set (S → A → S → ℝ)}
    (hPs_ne : Ps.Nonempty) (hc : IsCompact Ps) (hPs : IsMDPKernelSet Ps) :
    List.TFAE
      [ IsWeaklySDPCompatible Ps,
        ∀ (π : S → A → ℝ) (r₀ : S → A → ℝ) (γ : ℝ),
          IsStationaryPolicy π → 0 ≤ γ → γ < 1 →
            ∃ P ∈ Ps, rmdpNominalValue (stateActionReward r₀) γ π P =
              rmdpSValue Ps (stateActionReward r₀) γ π,
        HasWeakSSSP Ps ] := by
  tfae_have 1 → 2 := fun hCompat π r₀ γ hπ hγ₀ hγ₁ ↦
    exists_nominalValue_eq_of_sInf_eq hPs_ne hc hPs hγ₀ hγ₁ hπ
      (fun P hP ↦ rmdpSValue_le_rmdpNominalValue hPs_ne hPs _ hγ₀ hγ₁ hπ hP)
      (hCompat π r₀ γ _ hπ hγ₀ hγ₁ isProbDist_uniform_state)
  tfae_have 2 → 3 := fun hFeas π V hπ ↦ by
    let r₀ : S → A → ℝ :=
      fun s _ ↦ V s - (1 / 2 : ℝ) * sInf ((fun P ↦ ∑ a, π s a * ∑ s', P s a s' * V s') '' Ps)
    have hV_fix : rmdpSBellmanOp Ps (stateActionReward r₀) (1 / 2) π V = V := by
      ext s
      rw [rmdpSBellmanOp_stateActionReward hPs_ne hPs r₀ (by norm_num) π V s]
      simp only [r₀, ← sum_mul, hπ.sum_eq_one, one_mul, sub_add_cancel]
    have hV_val :=
      (eq_rmdpSValue_of_fixedPt hPs_ne hPs _ (by norm_num) (by norm_num) hπ hV_fix).symm
    obtain ⟨Phat, hPhat, hnom_eq⟩ := hFeas π r₀ (1 / 2) hπ (by norm_num) (by norm_num)
    have hnom_fix : rmdpNominalBellmanOp (stateActionReward r₀) (1 / 2) π Phat V = V := by
      rw [← hV_val, ← hnom_eq]
      exact rmdpNominalBellmanOp_rmdpNominalValue _ hπ (hPs Phat hPhat) (by norm_num) (by norm_num)
    refine ⟨Phat, Set.mem_iInter.mpr fun s ↦ mem_sArgMin_iff.mpr ⟨hPhat, fun Q hQ ↦ ?_⟩⟩
    have hstep := (congr_fun hnom_fix s).trans (congr_fun hV_fix s).symm
    rw [rmdpNominalBellmanOp_stateActionReward (hPs Phat hPhat),
      rmdpSBellmanOp_stateActionReward hPs_ne hPs r₀ (by norm_num) π V s] at hstep
    have hsum_eq : ∑ a, π s a * (r₀ s a + 1 / 2 * ∑ s', Phat s a s' * V s') =
        (∑ a, π s a * r₀ s a) + 1 / 2 * ∑ a, π s a * ∑ s', Phat s a s' * V s' := by
      simp only [mul_add, sum_add_distrib]; congr 1; rw [mul_sum]
      exact sum_congr rfl fun a _ ↦ by ring
    rw [hsum_eq] at hstep
    have hinf_eq : ∑ a, π s a * ∑ s', Phat s a s' * V s' =
        sInf ((fun P ↦ ∑ a, π s a * ∑ s', P s a s' * V s') '' Ps) := by linarith
    have hbdd : BddBelow ((fun P ↦ ∑ a, π s a * ∑ s', P s a s' * V s') '' Ps) :=
      ⟨-∑ a, |π s a| * ∑ s', |V s'|, fun _ ⟨P, hP, h⟩ ↦ h ▸ by
        have hbd : |∑ a, π s a * ∑ s', P s a s' * V s'| ≤ ∑ a, |π s a| * ∑ s', |V s'| := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ ↦ ?_)
          rw [abs_mul]; refine mul_le_mul_of_nonneg_left
            ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s' _ ↦ ?_)) (abs_nonneg _)
          have hp := isMDPTransitionKernel_iff_forall_isProbDist.mp (hPs P hP) s a
          rw [abs_mul, abs_of_nonneg (hp.nonneg s')]
          exact mul_le_of_le_one_left (abs_nonneg _) (hp.le_one s')
        exact (abs_le.mp hbd).1⟩
    exact hinf_eq.symm ▸ csInf_le hbdd ⟨Q, hQ, rfl⟩
  tfae_have 3 → 1 := fun hSSP ↦ hSSP.isWeaklySDPCompatible hPs_ne hPs
  tfae_finish

/-- Equivalence of weak `(s, a)`-DP-compatibility, uniform value feasibility, and weak
`(s, a)`-SSP for nonempty compact uncertainty sets on nonempty finite state and action spaces. -/
theorem tfae_isWeaklySADPCompatible [Nonempty S] [Nonempty A] {Ps : Set (S → A → S → ℝ)}
    (hPs_ne : Ps.Nonempty) (hc : IsCompact Ps) (hPs : IsMDPKernelSet Ps) :
    List.TFAE
      [ IsWeaklySADPCompatible Ps,
        ∀ (π : S → A → ℝ) (r₀ : S → A → ℝ) (γ : ℝ),
          IsStationaryPolicy π → 0 ≤ γ → γ < 1 →
            ∃ P ∈ Ps, rmdpNominalValue (stateActionReward r₀) γ π P =
              rmdpSAValue Ps (stateActionReward r₀) γ π,
        HasWeakSASSP Ps ] := by
  tfae_have 1 → 2 := fun hCompat π r₀ γ hπ hγ₀ hγ₁ ↦
    exists_nominalValue_eq_of_sInf_eq hPs_ne hc hPs hγ₀ hγ₁ hπ
      (fun P hP ↦ rmdpSAValue_le_rmdpNominalValue hPs_ne hPs _ hγ₀ hγ₁ hπ hP)
      (hCompat π r₀ γ _ hπ hγ₀ hγ₁ isProbDist_uniform_state)
  tfae_have 2 → 3 := fun hFeas V ↦ by
    let π : S → A → ℝ := uniformStationaryPolicy
    have hπ := isStationaryPolicy_uniformStationaryPolicy S A
    let r₀ : S → A → ℝ :=
      fun s a ↦ V s - (1 / 2 : ℝ) * sInf ((fun P ↦ ∑ s', P s a s' * V s') '' Ps)
    have hV_fix : rmdpSABellmanOp Ps (stateActionReward r₀) (1 / 2) π V = V := by
      ext s
      rw [rmdpSABellmanOp_stateActionReward hPs_ne hPs r₀ (by norm_num) π V s]
      simp only [r₀, sub_add_cancel, ← sum_mul]
      rw [hπ.sum_eq_one s, one_mul]
    have hV_val :=
      (eq_rmdpSAValue_of_fixedPt hPs_ne hPs _ (by norm_num) (by norm_num) hπ hV_fix).symm
    obtain ⟨Phat, hPhat, hnom_eq⟩ := hFeas π r₀ (1 / 2) hπ (by norm_num) (by norm_num)
    have hnom_fix : rmdpNominalBellmanOp (stateActionReward r₀) (1 / 2) π Phat V = V := by
      rw [← hV_val, ← hnom_eq]
      exact rmdpNominalBellmanOp_rmdpNominalValue _ hπ (hPs Phat hPhat) (by norm_num) (by norm_num)
    refine ⟨Phat, Set.mem_iInter.mpr fun s ↦ Set.mem_iInter.mpr fun a ↦
      mem_sArgMin_iff.mpr ⟨hPhat, fun Q hQ ↦ ?_⟩⟩
    have hbdd : ∀ b, BddBelow ((fun P ↦ ∑ s', P s b s' * V s') '' Ps) :=
      fun b ↦ bddBelow_image_saSum hPs V s b
    have hzero : ∑ b : A, ((Fintype.card A : ℝ)⁻¹ * (1 / 2 : ℝ)) *
        (∑ s', Phat s b s' * V s' - sInf ((fun P ↦ ∑ s', P s b s' * V s') '' Ps)) = 0 := by
      have heq := congr_fun (hnom_fix.trans hV_fix.symm) s
      rw [rmdpNominalBellmanOp_stateActionReward (hPs Phat hPhat),
        rmdpSABellmanOp_stateActionReward hPs_ne hPs r₀ (by norm_num) π V s,
        ← sub_eq_zero, ← sum_sub_distrib] at heq
      refine Eq.trans (sum_congr rfl fun b _ ↦ ?_) heq
      dsimp only [π]; rw [uniformStationaryPolicy_apply]; ring
    have hterm := (sum_eq_zero_iff_of_nonneg fun b _ ↦
      mul_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (by norm_num))
        (sub_nonneg.mpr (csInf_le (hbdd b) ⟨Phat, hPhat, rfl⟩))).mp hzero
    have hne : (Fintype.card A : ℝ)⁻¹ * (1 / 2 : ℝ) ≠ 0 :=
      mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)) (by norm_num)
    have ha_eq := sub_eq_zero.mp ((mul_eq_zero.mp (hterm a (mem_univ a))).resolve_left hne)
    dsimp only at ha_eq
    rw [ha_eq]
    exact csInf_le (hbdd a) ⟨Q, hQ, rfl⟩
  tfae_have 3 → 1 := fun hSSP ↦ hSSP.isWeaklySADPCompatible hPs_ne hPs
  tfae_finish

end SSPEquivalence

/-! ### 3. Product Exposed-Point Characterization of Rectangularity -/

section RectangularityCharacterization

variable {S A : Type*}

/-- Every nonempty compact `s`-rectangular uncertainty set satisfies strong `s`-SSP. -/
theorem IsSRectangular.hasStrongSSSP [Fintype S] [Fintype A] {Ps : Set (S → A → S → ℝ)}
    (hPs_ne : Ps.Nonempty) (hc : IsCompact Ps) (hrec : IsSRectangular Ps) :
    HasStrongSSSP Ps := by
  intro V
  have hex : ∀ s : S, ∃ p ∈ sMarginal Ps s, ∀ q ∈ sMarginal Ps s,
      ∑ a, ∑ s', p a s' * V s a s' ≤ ∑ a, ∑ s', q a s' * V s a s' := fun s ↦
    (isCompact_sMarginal hc s).exists_isMinOn (nonempty_sMarginal hPs_ne s)
      (by fun_prop : Continuous (fun p : A → S → ℝ ↦ ∑ a, ∑ s', p a s' * V s a s')).continuousOn
  let Phat : S → A → S → ℝ := fun s ↦ (hex s).choose
  have hPhat : Phat ∈ Ps := by
    rw [isSRectangular_iff.mp hrec]
    exact mem_sRectExt_iff.mpr fun s ↦ (hex s).choose_spec.1
  refine ⟨Phat, Set.mem_iInter.mpr fun s ↦ mem_sArgMin_iff.mpr ⟨hPhat, fun Q hQ ↦ ?_⟩⟩
  exact (hex s).choose_spec.2 (Q s) (mem_sMarginal_iff.mpr ⟨Q, hQ, rfl⟩)

/-- Every nonempty compact `(s, a)`-rectangular uncertainty set satisfies strong `(s, a)`-SSP. -/
theorem IsSARectangular.hasStrongSASSP [Fintype S] {Ps : Set (S → A → S → ℝ)}
    (hPs_ne : Ps.Nonempty) (hc : IsCompact Ps) (hrec : IsSARectangular Ps) :
    HasStrongSASSP Ps := by
  intro V
  have hex : ∀ (s : S) (a : A), ∃ p ∈ saMarginal Ps s a, ∀ q ∈ saMarginal Ps s a,
      ∑ s', p s' * V s a s' ≤ ∑ s', q s' * V s a s' := fun s a ↦
    (isCompact_saMarginal hc s a).exists_isMinOn (nonempty_saMarginal hPs_ne s a)
      (by fun_prop : Continuous (fun p : S → ℝ ↦ ∑ s', p s' * V s a s')).continuousOn
  let Phat : S → A → S → ℝ := fun s a ↦ (hex s a).choose
  have hPhat : Phat ∈ Ps := by
    rw [isSARectangular_iff.mp hrec]
    exact mem_saRectExt_iff.mpr fun s a ↦ (hex s a).choose_spec.1
  refine ⟨Phat, Set.mem_iInter.mpr fun s ↦ Set.mem_iInter.mpr fun a ↦
    mem_sArgMin_iff.mpr ⟨hPhat, fun Q hQ ↦ ?_⟩⟩
  exact (hex s a).choose_spec.2 (Q s a) (mem_saMarginal_iff.mpr ⟨Q, hQ, rfl⟩)

private lemma sRectExt_subset_of_hasStrongSSSP [Fintype S] [Fintype A] {Ps : Set (S → A → S → ℝ)}
    (hPs_ne : Ps.Nonempty) (hc : IsCompact Ps) (hconv : Convex ℝ Ps) (hSSP : HasStrongSSSP Ps) :
    sRectExt Ps ⊆ Ps := by
  classical
  have hexp_sub : Set.univ.pi (fun s ↦ (sMarginal Ps s).exposedPoints ℝ) ⊆ Ps := by
    intro p hp
    by_cases hS : Nonempty S
    · obtain ⟨s₀⟩ := hS
      choose l hl using fun s ↦ (exposed_point_def.mp (hp s trivial)).2
      let e : A → S → (A → S → ℝ) := fun a s' a' s'' ↦
        if a = a' then (if s' = s'' then 1 else 0) else 0
      let V : S → A → S → ℝ := fun s a s' ↦ -l s (e a s')
      have hl_eq : ∀ s (q : A → S → ℝ), ∑ a, ∑ s', q a s' * V s a s' = -l s q := fun s q ↦ by
        have hq : q = ∑ a, ∑ s', q a s' • e a s' := by
          ext a' s''
          simp [e, mul_ite]
        conv_rhs => rw [hq]
        simp only [V, map_sum, map_smul, smul_eq_mul, sum_neg_distrib, mul_neg]
      obtain ⟨Q, hQ_i⟩ := hSSP V
      have hQ : Q ∈ Ps := (mem_sArgMin_iff.mp (Set.mem_iInter.mp hQ_i s₀)).1
      suffices hQp : Q = p from hQp ▸ hQ
      ext s a s'
      have hQs : Q s ∈ sMarginal Ps s := mem_sMarginal_iff.mpr ⟨Q, hQ, rfl⟩
      obtain ⟨P_s, hPs_mem, hPs_eq⟩ :=
        mem_sMarginal_iff.mp (exposed_point_def.mp (hp s trivial)).1
      have hmin := (mem_sArgMin_iff.mp (Set.mem_iInter.mp hQ_i s)).2 P_s hPs_mem
      rw [hl_eq s (Q s), hl_eq s (P_s s), hPs_eq, neg_le_neg_iff] at hmin
      exact congrFun (congrFun ((hl s (Q s) hQs).2 hmin) a) s'
    · obtain ⟨Q₀, hQ₀⟩ := hPs_ne
      have : IsEmpty S := not_nonempty_iff.mp hS
      rwa [Subsingleton.elim p Q₀]
  have hcl_exp : Set.univ.pi (fun s ↦ closure ((sMarginal Ps s).exposedPoints ℝ)) ⊆ Ps := by
    rw [← closure_pi_set]
    exact (closure_mono hexp_sub).trans hc.isClosed.closure_eq.subset
  have hext_sub : (sRectExt Ps).extremePoints ℝ ⊆ Ps := by
    rw [sRectExt_def, extremePoints_pi]
    exact (Set.pi_mono fun s _ ↦
      (convex_sMarginal hconv s).extremePoints_subset_closure_exposedPoints
        (isCompact_sMarginal hc s)).trans hcl_exp
  have hcl_hull : closure (convexHull ℝ ((sRectExt Ps).extremePoints ℝ)) ⊆ Ps :=
    closure_minimal (convexHull_min hext_sub hconv) hc.isClosed
  rwa [closure_convexHull_extremePoints (isCompact_sRectExt hc) (convex_sRectExt hconv)] at hcl_hull

private lemma saRectExt_subset_of_hasStrongSASSP [Fintype S] {Ps : Set (S → A → S → ℝ)}
    (hPs_ne : Ps.Nonempty) (hc : IsCompact Ps) (hconv : Convex ℝ Ps) (hSSP : HasStrongSASSP Ps) :
    saRectExt Ps ⊆ Ps := by
  classical
  have hexp_sub :
      Set.univ.pi (fun s ↦ Set.univ.pi (fun a ↦ (saMarginal Ps s a).exposedPoints ℝ)) ⊆ Ps := by
    intro p hp
    by_cases hSA : Nonempty S ∧ Nonempty A
    · obtain ⟨⟨s₀⟩, ⟨a₀⟩⟩ := hSA
      choose l hl using fun s a ↦ (exposed_point_def.mp (hp s trivial a trivial)).2
      let e : S → (S → ℝ) := fun s' s'' ↦ if s'' = s' then 1 else 0
      let V : S → A → S → ℝ := fun s a s' ↦ -l s a (e s')
      have hl_eq : ∀ s a (q : S → ℝ), ∑ s', q s' * V s a s' = -l s a q := fun s a q ↦ by
        have hq : q = ∑ s', q s' • e s' := by
          ext s''; simp [e]
        conv_rhs => rw [hq]
        simp only [V, map_sum, map_smul, smul_eq_mul, sum_neg_distrib, mul_neg]
      obtain ⟨Q, hQ_i⟩ := hSSP V
      have hQ : Q ∈ Ps :=
        (mem_sArgMin_iff.mp (Set.mem_iInter.mp (Set.mem_iInter.mp hQ_i s₀) a₀)).1
      suffices hQp : Q = p from hQp ▸ hQ
      ext s a s'
      have hQsa : Q s a ∈ saMarginal Ps s a := mem_saMarginal_iff.mpr ⟨Q, hQ, rfl⟩
      obtain ⟨P_sa, hPsa_mem, hPsa_eq⟩ :=
        mem_saMarginal_iff.mp (exposed_point_def.mp (hp s trivial a trivial)).1
      have hmin :=
        (mem_sArgMin_iff.mp (Set.mem_iInter.mp (Set.mem_iInter.mp hQ_i s) a)).2 P_sa hPsa_mem
      rw [hl_eq s a (Q s a), hl_eq s a (P_sa s a), hPsa_eq, neg_le_neg_iff] at hmin
      exact congrFun ((hl s a (Q s a) hQsa).2 hmin) s'
    · obtain ⟨Q₀, hQ₀⟩ := hPs_ne
      rw [not_and_or, not_nonempty_iff, not_nonempty_iff] at hSA
      rcases hSA with hSe | hAe
      · have : IsEmpty S := hSe
        rwa [Subsingleton.elim p Q₀]
      · have : IsEmpty A := hAe
        rwa [Subsingleton.elim p Q₀]
  have hcl_exp :
      Set.univ.pi (fun s ↦ Set.univ.pi (fun a ↦ closure ((saMarginal Ps s a).exposedPoints ℝ))) ⊆
        Ps := by
    have hpi : closure (Set.univ.pi fun s ↦
        Set.univ.pi fun a ↦ (saMarginal Ps s a).exposedPoints ℝ) =
        Set.univ.pi fun s ↦ Set.univ.pi fun a ↦ closure ((saMarginal Ps s a).exposedPoints ℝ) := by
      rw [closure_pi_set]
      exact congrArg (Set.univ.pi) (funext fun s ↦ closure_pi_set _ _)
    rw [← hpi]
    exact (closure_mono hexp_sub).trans hc.isClosed.closure_eq.subset
  have hsa_pi : saRectExt Ps = Set.univ.pi (fun s ↦ Set.univ.pi (fun a ↦ saMarginal Ps s a)) := by
    ext P; simp [mem_saRectExt_iff]
  have hext_sub : (saRectExt Ps).extremePoints ℝ ⊆ Ps := by
    rw [hsa_pi, extremePoints_pi]
    simp_rw [extremePoints_pi]
    exact (Set.pi_mono fun s _ ↦ Set.pi_mono fun a _ ↦
      (convex_saMarginal hconv s a).extremePoints_subset_closure_exposedPoints
        (isCompact_saMarginal hc s a)).trans hcl_exp
  have hcl_hull : closure (convexHull ℝ ((saRectExt Ps).extremePoints ℝ)) ⊆ Ps :=
    closure_minimal (convexHull_min hext_sub hconv) hc.isClosed
  rwa [closure_convexHull_extremePoints (isCompact_saRectExt hc)
    (convex_saRectExt hconv)] at hcl_hull

/-- A nonempty compact convex uncertainty set satisfies strong `s`-SSP if and only if it is
`s`-rectangular. -/
theorem hasStrongSSSP_iff_isSRectangular [Fintype S] [Fintype A] {Ps : Set (S → A → S → ℝ)}
    (hPs_ne : Ps.Nonempty) (hc : IsCompact Ps) (hconv : Convex ℝ Ps) :
    HasStrongSSSP Ps ↔ IsSRectangular Ps :=
  ⟨fun hSSP ↦ isSRectangular_iff_subset.mpr (sRectExt_subset_of_hasStrongSSSP hPs_ne hc hconv hSSP),
    fun hrec ↦ hrec.hasStrongSSSP hPs_ne hc⟩

/-- A nonempty compact convex uncertainty set satisfies strong `(s, a)`-SSP if and only if it is
`(s, a)`-rectangular. -/
theorem hasStrongSASSP_iff_isSARectangular [Fintype S] {Ps : Set (S → A → S → ℝ)}
    (hPs_ne : Ps.Nonempty) (hc : IsCompact Ps) (hconv : Convex ℝ Ps) :
    HasStrongSASSP Ps ↔ IsSARectangular Ps :=
  ⟨fun hSSP ↦ isSARectangular_iff_subset.mpr
      (saRectExt_subset_of_hasStrongSASSP hPs_ne hc hconv hSSP),
    fun hrec ↦ hrec.hasStrongSASSP hPs_ne hc⟩

/-- A nonempty compact convex MDP kernel set on nonempty finite state and action spaces is strongly
`s`-DP-compatible if and only if it is `s`-rectangular. -/
theorem isStronglySDPCompatible_iff_isSRectangular [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty) (hc : IsCompact Ps) (hconv : Convex ℝ Ps)
    (hPs : IsMDPKernelSet Ps) :
    IsStronglySDPCompatible Ps ↔ IsSRectangular Ps :=
  ((tfae_isStronglySDPCompatible hPs_ne hc hPs).out 1 3).trans
    (hasStrongSSSP_iff_isSRectangular hPs_ne hc hconv)

/-- A nonempty compact convex MDP kernel set on nonempty finite state and action spaces is strongly
`(s, a)`-DP-compatible if and only if it is `(s, a)`-rectangular. -/
theorem isStronglySADPCompatible_iff_isSARectangular [Fintype S] [Fintype A] [Nonempty S]
    [Nonempty A] {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty) (hc : IsCompact Ps)
    (hconv : Convex ℝ Ps) (hPs : IsMDPKernelSet Ps) :
    IsStronglySADPCompatible Ps ↔ IsSARectangular Ps :=
  ((tfae_isStronglySADPCompatible hPs_ne hc hPs).out 1 3).trans
    (hasStrongSASSP_iff_isSARectangular hPs_ne hc hconv)

end RectangularityCharacterization

/-! ### 4. Positive/Negative `Fin 2` Witnesses and Sharpness Counterexamples -/

section WitnessesAndSharpness

private def compatFailPId : Fin 2 → Fin 2 → Fin 2 → ℝ := fun s _ s' ↦ if s' = s then 1 else 0

private def compatFailPFlip : Fin 2 → Fin 2 → Fin 2 → ℝ := fun s _ s' ↦ if s' ≠ s then 1 else 0

private def compatFailSet : Set (Fin 2 → Fin 2 → Fin 2 → ℝ) := {compatFailPId, compatFailPFlip}

private lemma isMDPTransitionKernel_compatFailPId : IsMDPTransitionKernel compatFailPId :=
  isMDPTransitionKernel_iff_forall_isProbDist.mpr fun s _ ↦ isProbDist_ite_eq s

private lemma isMDPTransitionKernel_compatFailPFlip : IsMDPTransitionKernel compatFailPFlip :=
  isMDPTransitionKernel_iff_forall_isProbDist.mpr fun s _ ↦ isProbDist_iff.mpr
    ⟨fun s' ↦ by dsimp only [compatFailPFlip]; split_ifs <;> norm_num,
      by fin_cases s <;> simp [compatFailPFlip, Fin.sum_univ_two]⟩

private lemma isMDPKernelSet_compatFailSet : IsMDPKernelSet compatFailSet := fun P hP ↦ by
  rcases hP with rfl | rfl
  · exact isMDPTransitionKernel_compatFailPId
  · exact isMDPTransitionKernel_compatFailPFlip

private lemma not_hasWeakSSSP_compatFailSet : ¬ HasWeakSSSP compatFailSet := by
  intro h
  let π : Fin 2 → Fin 2 → ℝ := uniformStationaryPolicy
  let V : Fin 2 → ℝ := fun s ↦ if s = 0 then 1 else 0
  obtain ⟨P, hP_i⟩ := h π V (isStationaryPolicy_uniformStationaryPolicy (Fin 2) (Fin 2))
  have hP0 := mem_sArgMin_iff.mp (Set.mem_iInter.mp hP_i 0)
  have hP1 := mem_sArgMin_iff.mp (Set.mem_iInter.mp hP_i 1)
  have h0 := hP0.2 compatFailPFlip (Set.mem_insert_of_mem _ rfl)
  have h1 := hP1.2 compatFailPId (Set.mem_insert _ _)
  rcases hP0.1 with rfl | rfl
  · norm_num [compatFailPId, compatFailPFlip, π, V, uniformStationaryPolicy_apply,
      Fin.sum_univ_two] at h0
  · norm_num [compatFailPId, compatFailPFlip, π, V, uniformStationaryPolicy_apply,
      Fin.sum_univ_two] at h1

private lemma not_isWeaklySDPCompatible_compatFailSet : ¬ IsWeaklySDPCompatible compatFailSet := by
  intro hCompat
  let r₀ : Fin 2 → Fin 2 → ℝ := fun s _ ↦ if s = 0 then 1 else 0
  let π : Fin 2 → Fin 2 → ℝ := uniformStationaryPolicy
  let μ : Fin 2 → ℝ := fun s ↦ if s = 0 then 1 else 0
  have hπ := isStationaryPolicy_uniformStationaryPolicy (Fin 2) (Fin 2)
  have hμ : IsProbDist μ := isProbDist_ite_eq 0
  have hPs_ne : compatFailSet.Nonempty := ⟨compatFailPId, Set.mem_insert _ _⟩
  let v₁ : Fin 2 → ℝ := fun s ↦ if s = 0 then 2 else 0
  let v₂ : Fin 2 → ℝ := fun s ↦ if s = 0 then 4 / 3 else 2 / 3
  let u : Fin 2 → ℝ := fun s ↦ if s = 0 then 1 else 0
  have hv₁ : rmdpNominalValue (stateActionReward r₀) (1 / 2) π compatFailPId = v₁ := by
    refine (eq_rmdpNominalValue_of_fixedPt _ hπ isMDPTransitionKernel_compatFailPId
      (by norm_num) (by norm_num) ?_).symm
    ext s; rw [rmdpNominalBellmanOp_stateActionReward isMDPTransitionKernel_compatFailPId]
    fin_cases s <;> norm_num [compatFailPId, r₀, π, v₁, uniformStationaryPolicy_apply,
      Fin.sum_univ_two]
  have hv₂ : rmdpNominalValue (stateActionReward r₀) (1 / 2) π compatFailPFlip = v₂ := by
    refine (eq_rmdpNominalValue_of_fixedPt _ hπ isMDPTransitionKernel_compatFailPFlip
      (by norm_num) (by norm_num) ?_).symm
    ext s; rw [rmdpNominalBellmanOp_stateActionReward isMDPTransitionKernel_compatFailPFlip]
    fin_cases s <;> norm_num [compatFailPFlip, r₀, π, v₂, uniformStationaryPolicy_apply,
      Fin.sum_univ_two]
  have hPId_u : ∀ s,
      rmdpNominalBellmanOp (stateActionReward r₀) (1 / 2) π compatFailPId u s =
        if s = 0 then 3 / 2 else 0 := fun s ↦ by
    rw [rmdpNominalBellmanOp_stateActionReward isMDPTransitionKernel_compatFailPId]
    fin_cases s <;> norm_num [compatFailPId, r₀, π, u, uniformStationaryPolicy_apply,
      Fin.sum_univ_two]
  have hPFlip_u : ∀ s,
      rmdpNominalBellmanOp (stateActionReward r₀) (1 / 2) π compatFailPFlip u s =
        if s = 0 then 1 else 1 / 2 := fun s ↦ by
    rw [rmdpNominalBellmanOp_stateActionReward isMDPTransitionKernel_compatFailPFlip]
    fin_cases s <;> norm_num [compatFailPFlip, r₀, π, u, uniformStationaryPolicy_apply,
      Fin.sum_univ_two]
  have hu : rmdpSValue compatFailSet (stateActionReward r₀) (1 / 2) π = u := by
    refine (eq_rmdpSValue_of_fixedPt hPs_ne isMDPKernelSet_compatFailSet _ (by norm_num)
      (by norm_num) hπ ?_).symm
    ext s; rw [rmdpSBellmanOp_apply]
    have hbdd_u : BddBelow
        ((fun P ↦ rmdpNominalBellmanOp (stateActionReward r₀) (1 / 2) π P u s) ''
          compatFailSet) := ⟨0, fun _ ⟨P, hP, h⟩ ↦ h ▸ by
      dsimp only
      rcases hP with rfl | rfl
      · rw [hPId_u s]; split_ifs <;> norm_num
      · rw [hPFlip_u s]; split_ifs <;> norm_num⟩
    fin_cases s
    · refine le_antisymm (csInf_le hbdd_u ⟨compatFailPFlip, Set.mem_insert_of_mem _ rfl, by
          dsimp only
          have h0 : rmdpNominalBellmanOp (stateActionReward r₀) (1 / 2) π compatFailPFlip u 0 =
              u 0 := by rw [hPFlip_u 0]; norm_num [u]
          exact h0⟩) (le_csInf (hPs_ne.image _) fun _ ⟨P, hP, h⟩ ↦ h ▸ ?_)
      dsimp only
      rcases hP with rfl | rfl
      · have h0 : u 0 ≤ rmdpNominalBellmanOp (stateActionReward r₀) (1 / 2) π compatFailPId u 0 :=
          by rw [hPId_u 0]; norm_num [u]
        exact h0
      · have h0 : u 0 ≤
            rmdpNominalBellmanOp (stateActionReward r₀) (1 / 2) π compatFailPFlip u 0 := by
          rw [hPFlip_u 0]; norm_num [u]
        exact h0
    · refine le_antisymm (csInf_le hbdd_u ⟨compatFailPId, Set.mem_insert _ _, by
          dsimp only
          have h1 : rmdpNominalBellmanOp (stateActionReward r₀) (1 / 2) π compatFailPId u 1 =
              u 1 := by rw [hPId_u 1]; norm_num [u]
          exact h1⟩) (le_csInf (hPs_ne.image _) fun _ ⟨P, hP, h⟩ ↦ h ▸ ?_)
      dsimp only
      rcases hP with rfl | rfl
      · have h1 : u 1 ≤ rmdpNominalBellmanOp (stateActionReward r₀) (1 / 2) π compatFailPId u 1 :=
          by rw [hPId_u 1]; norm_num [u]
        exact h1
      · have h1 : u 1 ≤
            rmdpNominalBellmanOp (stateActionReward r₀) (1 / 2) π compatFailPFlip u 1 := by
          rw [hPFlip_u 1]; norm_num [u]
        exact h1
  have heq := hCompat π r₀ (1 / 2) μ hπ (by norm_num) (by norm_num) hμ
  have hge : (4 / 3 : ℝ) ≤
      sInf ((fun P ↦ ∑ s, μ s * rmdpNominalValue (stateActionReward r₀) (1 / 2) π P s) ''
        compatFailSet) := by
    refine le_csInf (hPs_ne.image _) fun _ ⟨P, hP, h⟩ ↦ h ▸ ?_
    dsimp only
    rcases hP with rfl | rfl
    · rw [hv₁]; norm_num [μ, v₁, Fin.sum_univ_two]
    · rw [hv₂]; norm_num [μ, v₂, Fin.sum_univ_two]
  have hrhs : ∑ s, μ s * rmdpSValue compatFailSet (stateActionReward r₀) (1 / 2) π s = 1 := by
    rw [hu]; norm_num [μ, u, Fin.sum_univ_two]
  linarith

private lemma hasStrongSASSP_mdpKernelSet_fin_two :
    HasStrongSASSP (mdpKernelSet (Fin 2) (Fin 2)) :=
  (isSARectangular_mdpKernelSet (Fin 2) (Fin 2)).hasStrongSASSP
    (nonempty_mdpKernelSet (Fin 2) (Fin 2)) (isCompact_mdpKernelSet (Fin 2) (Fin 2))

private lemma isStronglySADPCompatible_mdpKernelSet_fin_two :
    IsStronglySADPCompatible (mdpKernelSet (Fin 2) (Fin 2)) :=
  hasStrongSASSP_mdpKernelSet_fin_two.isStronglySADPCompatible
    (nonempty_mdpKernelSet (Fin 2) (Fin 2)) (isMDPKernelSet_mdpKernelSet (Fin 2) (Fin 2))

/-- Positive witness on `Fin 2`: `mdpKernelSet (Fin 2) (Fin 2)` is strongly
`(s, a)`-DP-compatible. -/
theorem exists_isStronglySADPCompatible_fin_two :
    ∃ Ps : Set (Fin 2 → Fin 2 → Fin 2 → ℝ), IsStronglySADPCompatible Ps :=
  ⟨mdpKernelSet (Fin 2) (Fin 2), isStronglySADPCompatible_mdpKernelSet_fin_two⟩

/-- Positive witness on `Fin 2`: `mdpKernelSet (Fin 2) (Fin 2)` is strongly
`s`-DP-compatible. -/
theorem exists_isStronglySDPCompatible_fin_two :
    ∃ Ps : Set (Fin 2 → Fin 2 → Fin 2 → ℝ), IsStronglySDPCompatible Ps :=
  ⟨mdpKernelSet (Fin 2) (Fin 2),
    isStronglySADPCompatible_mdpKernelSet_fin_two.isStronglySDPCompatible⟩

/-- Positive witness on `Fin 2`: `mdpKernelSet (Fin 2) (Fin 2)` is weakly
`(s, a)`-DP-compatible. -/
theorem exists_isWeaklySADPCompatible_fin_two :
    ∃ Ps : Set (Fin 2 → Fin 2 → Fin 2 → ℝ), IsWeaklySADPCompatible Ps :=
  ⟨mdpKernelSet (Fin 2) (Fin 2),
    isStronglySADPCompatible_mdpKernelSet_fin_two.isWeaklySADPCompatible⟩

/-- Positive witness on `Fin 2`: `mdpKernelSet (Fin 2) (Fin 2)` is weakly `s`-DP-compatible. -/
theorem exists_isWeaklySDPCompatible_fin_two :
    ∃ Ps : Set (Fin 2 → Fin 2 → Fin 2 → ℝ), IsWeaklySDPCompatible Ps :=
  ⟨mdpKernelSet (Fin 2) (Fin 2),
    isStronglySADPCompatible_mdpKernelSet_fin_two.isStronglySDPCompatible.isWeaklySDPCompatible⟩

/-- Positive witness on `Fin 2`: `mdpKernelSet (Fin 2) (Fin 2)` satisfies strong `(s, a)`-SSP. -/
theorem exists_hasStrongSASSP_fin_two :
    ∃ Ps : Set (Fin 2 → Fin 2 → Fin 2 → ℝ), HasStrongSASSP Ps :=
  ⟨mdpKernelSet (Fin 2) (Fin 2), hasStrongSASSP_mdpKernelSet_fin_two⟩

/-- Positive witness on `Fin 2`: `mdpKernelSet (Fin 2) (Fin 2)` satisfies strong `s`-SSP. -/
theorem exists_hasStrongSSSP_fin_two :
    ∃ Ps : Set (Fin 2 → Fin 2 → Fin 2 → ℝ), HasStrongSSSP Ps :=
  ⟨mdpKernelSet (Fin 2) (Fin 2), hasStrongSASSP_mdpKernelSet_fin_two.hasStrongSSSP⟩

/-- Positive witness on `Fin 2`: `mdpKernelSet (Fin 2) (Fin 2)` satisfies weak `(s, a)`-SSP. -/
theorem exists_hasWeakSASSP_fin_two :
    ∃ Ps : Set (Fin 2 → Fin 2 → Fin 2 → ℝ), HasWeakSASSP Ps :=
  ⟨mdpKernelSet (Fin 2) (Fin 2), hasStrongSASSP_mdpKernelSet_fin_two.hasWeakSASSP⟩

/-- Positive witness on `Fin 2`: `mdpKernelSet (Fin 2) (Fin 2)` satisfies weak `s`-SSP. -/
theorem exists_hasWeakSSSP_fin_two :
    ∃ Ps : Set (Fin 2 → Fin 2 → Fin 2 → ℝ), HasWeakSSSP Ps :=
  ⟨mdpKernelSet (Fin 2) (Fin 2), hasStrongSASSP_mdpKernelSet_fin_two.hasWeakSASSP.hasWeakSSSP⟩

/-- Negative witness on `Fin 2`: `compatFailSet` fails weak `s`-DP-compatibility. -/
theorem exists_not_isWeaklySDPCompatible_fin_two :
    ∃ Ps : Set (Fin 2 → Fin 2 → Fin 2 → ℝ), ¬ IsWeaklySDPCompatible Ps :=
  ⟨compatFailSet, not_isWeaklySDPCompatible_compatFailSet⟩

/-- Negative witness on `Fin 2`: `compatFailSet` fails strong `s`-DP-compatibility. -/
theorem exists_not_isStronglySDPCompatible_fin_two :
    ∃ Ps : Set (Fin 2 → Fin 2 → Fin 2 → ℝ), ¬ IsStronglySDPCompatible Ps :=
  ⟨compatFailSet, fun h ↦ not_isWeaklySDPCompatible_compatFailSet h.isWeaklySDPCompatible⟩

/-- Negative witness on `Fin 2`: `compatFailSet` fails weak `(s, a)`-DP-compatibility. -/
theorem exists_not_isWeaklySADPCompatible_fin_two :
    ∃ Ps : Set (Fin 2 → Fin 2 → Fin 2 → ℝ), ¬ IsWeaklySADPCompatible Ps :=
  ⟨compatFailSet, fun h ↦ not_isWeaklySDPCompatible_compatFailSet h.isWeaklySDPCompatible⟩

/-- Negative witness on `Fin 2`: `compatFailSet` fails strong `(s, a)`-DP-compatibility. -/
theorem exists_not_isStronglySADPCompatible_fin_two :
    ∃ Ps : Set (Fin 2 → Fin 2 → Fin 2 → ℝ), ¬ IsStronglySADPCompatible Ps :=
  ⟨compatFailSet, fun h ↦
    not_isWeaklySDPCompatible_compatFailSet h.isStronglySDPCompatible.isWeaklySDPCompatible⟩

/-- Negative witness on `Fin 2`: `compatFailSet` fails weak `s`-SSP. -/
theorem exists_not_hasWeakSSSP_fin_two :
    ∃ Ps : Set (Fin 2 → Fin 2 → Fin 2 → ℝ), ¬ HasWeakSSSP Ps :=
  ⟨compatFailSet, not_hasWeakSSSP_compatFailSet⟩

/-- Negative witness on `Fin 2`: `compatFailSet` fails weak `(s, a)`-SSP. -/
theorem exists_not_hasWeakSASSP_fin_two :
    ∃ Ps : Set (Fin 2 → Fin 2 → Fin 2 → ℝ), ¬ HasWeakSASSP Ps :=
  ⟨compatFailSet, fun h ↦ not_hasWeakSSSP_compatFailSet h.hasWeakSSSP⟩

/-- Negative witness on `Fin 2`: `compatFailSet` fails strong `s`-SSP. -/
theorem exists_not_hasStrongSSSP_fin_two :
    ∃ Ps : Set (Fin 2 → Fin 2 → Fin 2 → ℝ), ¬ HasStrongSSSP Ps :=
  ⟨compatFailSet, fun h ↦ not_hasWeakSSSP_compatFailSet h.hasWeakSSSP⟩

/-- Negative witness on `Fin 2`: `compatFailSet` fails strong `(s, a)`-SSP. -/
theorem exists_not_hasStrongSASSP_fin_two :
    ∃ Ps : Set (Fin 2 → Fin 2 → Fin 2 → ℝ), ¬ HasStrongSASSP Ps :=
  ⟨compatFailSet, fun h ↦ not_hasWeakSSSP_compatFailSet h.hasStrongSSSP.hasWeakSSSP⟩

/-- Convexity sharpness on `Fin 2`: the five-point compact nonconvex uncertainty set on
`Fin 2 → Fin 1 → Fin 2 → ℝ` satisfies both strong `(s, a)`-SSP and strong `s`-SSP while failing
`s`-rectangularity, `(s, a)`-rectangularity, and convexity. -/
theorem exists_hasStrongSASSP_not_isSRectangular_fin_two :
    ∃ Ps : Set (Fin 2 → Fin 1 → Fin 2 → ℝ),
      Ps.Nonempty ∧ IsCompact Ps ∧ IsMDPKernelSet Ps ∧
      HasStrongSASSP Ps ∧ HasStrongSSSP Ps ∧
      ¬ IsSRectangular Ps ∧ ¬ IsSARectangular Ps ∧ ¬ Convex ℝ Ps := by
  let K : ℝ → ℝ → Fin 2 → Fin 1 → Fin 2 → ℝ :=
    fun p q s _ ↦ if s = 0 then binaryPrior p else binaryPrior q
  let Ps : Set (Fin 2 → Fin 1 → Fin 2 → ℝ) :=
    {K 0 0, K 0 1, K 1 0, K 1 1, K (1 / 2) (1 / 2)}
  have hK_kern : ∀ {p q : ℝ}, 0 ≤ p → p ≤ 1 → 0 ≤ q → q ≤ 1 →
      IsMDPTransitionKernel (K p q) := fun {p q} hp0 hp1 hq0 hq1 ↦
    isMDPTransitionKernel_iff_forall_isProbDist.mpr fun s _ ↦ by
      fin_cases s
      · exact isProbDist_binaryPrior hp0 hp1
      · exact isProbDist_binaryPrior hq0 hq1
  have hPs_ne : Ps.Nonempty := ⟨K 0 0, Set.mem_insert _ _⟩
  have hPs_fin : Ps.Finite :=
    ((((Set.finite_singleton _).insert _).insert _).insert _).insert _
  have hPs_kern : IsMDPKernelSet Ps := fun P hP ↦ by
    rcases hP with rfl | rfl | rfl | rfl | rfl
    · exact hK_kern (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact hK_kern (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact hK_kern (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact hK_kern (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact hK_kern (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hSSP : HasStrongSASSP Ps := by
    intro V
    let b : Fin 2 → ℝ := fun s ↦ if V s 0 0 ≤ V s 0 1 then 1 else 0
    have hPhat : K (b 0) (b 1) ∈ Ps := by
      dsimp only [b]; split_ifs <;> simp [Ps]
    refine ⟨K (b 0) (b 1), Set.mem_iInter.mpr fun s ↦ Set.mem_iInter.mpr fun a ↦
      mem_sArgMin_iff.mpr ⟨hPhat, fun Q hQ ↦ ?_⟩⟩
    fin_cases a
    have hrow : ∀ {p : ℝ}, 0 ≤ p → p ≤ 1 →
        b s * V s 0 0 + (1 - b s) * V s 0 1 ≤ p * V s 0 0 + (1 - p) * V s 0 1 := by
      intro p hp0 hp1
      dsimp only [b]; split_ifs with hV <;> nlinarith
    fin_cases s
    · rcases hQ with rfl | rfl | rfl | rfl | rfl
      · simpa [K, Fin.sum_univ_two] using hrow (p := 0) (by norm_num) (by norm_num)
      · simpa [K, Fin.sum_univ_two] using hrow (p := 0) (by norm_num) (by norm_num)
      · simpa [K, Fin.sum_univ_two] using hrow (p := 1) (by norm_num) (by norm_num)
      · simpa [K, Fin.sum_univ_two] using hrow (p := 1) (by norm_num) (by norm_num)
      · simpa [K, Fin.sum_univ_two] using hrow (p := 1 / 2) (by norm_num) (by norm_num)
    · rcases hQ with rfl | rfl | rfl | rfl | rfl
      · simpa [K, Fin.sum_univ_two] using hrow (p := 0) (by norm_num) (by norm_num)
      · simpa [K, Fin.sum_univ_two] using hrow (p := 1) (by norm_num) (by norm_num)
      · simpa [K, Fin.sum_univ_two] using hrow (p := 0) (by norm_num) (by norm_num)
      · simpa [K, Fin.sum_univ_two] using hrow (p := 1) (by norm_num) (by norm_num)
      · simpa [K, Fin.sum_univ_two] using hrow (p := 1 / 2) (by norm_num) (by norm_num)
  have hPmix_not_mem : K 0 (1 / 2) ∉ Ps := by
    rintro (h | h | h | h | h)
    · have h1 := congrFun (congrFun (congrFun h 1) 0) 0; norm_num [K] at h1
    · have h1 := congrFun (congrFun (congrFun h 1) 0) 0; norm_num [K] at h1
    · have h0 := congrFun (congrFun (congrFun h 0) 0) 0; norm_num [K] at h0
    · have h0 := congrFun (congrFun (congrFun h 0) 0) 0; norm_num [K] at h0
    · have h0 := congrFun (congrFun (congrFun h 0) 0) 0; norm_num [K] at h0
  have hnot_srec : ¬ IsSRectangular Ps := by
    intro hrec
    have hPmix_ext : K 0 (1 / 2) ∈ sRectExt Ps := mem_sRectExt_iff.mpr fun s ↦ by
      fin_cases s
      · exact mem_sMarginal_iff.mpr ⟨K 0 0, Set.mem_insert _ _, rfl⟩
      · exact mem_sMarginal_iff.mpr ⟨K (1 / 2) (1 / 2),
          Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
            (Set.mem_insert_of_mem _ rfl))), rfl⟩
    exact hPmix_not_mem ((isSRectangular_iff_subset.mp hrec) hPmix_ext)
  have hnot_conv : ¬ Convex ℝ Ps := by
    intro hconv
    have hmid : (1 / 2 : ℝ) • K 0 0 + (1 / 2 : ℝ) • K 0 1 ∈ Ps :=
      hconv (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
        (by norm_num) (by norm_num) (by norm_num)
    have hmid_eq : (1 / 2 : ℝ) • K 0 0 + (1 / 2 : ℝ) • K 0 1 = K 0 (1 / 2) := by
      ext s a s'; fin_cases s <;> fin_cases a <;> fin_cases s' <;> norm_num [K]
    exact hPmix_not_mem (hmid_eq ▸ hmid)
  exact ⟨Ps, hPs_ne, hPs_fin.isCompact, hPs_kern, hSSP, hSSP.hasStrongSSSP, hnot_srec,
    fun hSA ↦ hnot_srec hSA.isSRectangular, hnot_conv⟩

/-- Nonemptiness sharpness for `HasStrongSSSP`: on any nonempty finite state space, the empty
uncertainty set fails strong `s`-SSP (even though it is compact, convex, and `s`-rectangular). -/
theorem not_hasStrongSSSP_empty {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] :
    ¬ HasStrongSSSP (∅ : Set (S → A → S → ℝ)) := by
  intro h
  obtain ⟨P, hP⟩ := h 0
  obtain ⟨s₀⟩ := ‹Nonempty S›
  exact (mem_sArgMin_iff.mp (Set.mem_iInter.mp hP s₀)).1

/-- Nonemptiness sharpness for `HasStrongSASSP`: on any nonempty finite state and action spaces,
the empty uncertainty set fails strong `(s, a)`-SSP (even though it is compact, convex, and
`(s, a)`-rectangular). -/
theorem not_hasStrongSASSP_empty {S A : Type*} [Fintype S] [Nonempty S] [Nonempty A] :
    ¬ HasStrongSASSP (∅ : Set (S → A → S → ℝ)) := by
  intro h
  obtain ⟨P, hP⟩ := h 0
  obtain ⟨s₀⟩ := ‹Nonempty S›
  obtain ⟨a₀⟩ := ‹Nonempty A›
  exact (mem_sArgMin_iff.mp (Set.mem_iInter.mp (Set.mem_iInter.mp hP s₀) a₀)).1

end WitnessesAndSharpness

end ProbabilityTheory
