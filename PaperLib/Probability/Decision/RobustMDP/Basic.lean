module

public import PaperLib.Probability.Control.BellmanDuality
public import PaperLib.Probability.MarkovGame.Basic

/-!
# Finite-State Robust MDPs: Policies, Kernels, Marginals, Extensions, and Uncertainty Sets

Canonical foundations for finite-state discounted robust MDPs (`π : S → A → ℝ`,
`P : S → A → S → ℝ`, `r : S → A → S → ℝ`, `Ps : Set (S → A → S → ℝ)`):
1. Simplex and kernel sets (`probDistSet`, `IsMDPKernelSet`, `mdpKernelSet`).
2. Stationary policies (`IsStationaryPolicy`, `stationaryPolicySet`, `detStationaryPolicy`,
   `uniformStationaryPolicy`, `IsStochasticMatrix` bridge, `PMF` conversions, `Fin 2` witnesses).
3. Marginals, extensions, state-action rewards, `sArgMin` (`saMarginal`, `sMarginal`, `saRectExt`,
   `sRectExt`, `IsSARectangular`, `IsSRectangular`, `IsStateActionReward`, `stateActionReward`,
   `sArgMin` with convexity/compactness/closedness/kernel preservation).
4. Structured uncertainty set classes (`rRectangularSet`, `IsRRectangular`, `genRectSet`,
   `IsGeneralizedRectangular`, `sPlusRRectSet`, `IsSPlusRRectangular`, `IsGeneralizedRRectangular`)
   with kernel validity, compactness, inclusions, and `Fin 2` witnesses.

## Main declarations

* `ProbabilityTheory.probDistSet`, `ProbabilityTheory.IsMDPKernelSet`,
  `ProbabilityTheory.mdpKernelSet`, `ProbabilityTheory.IsStationaryPolicy`,
  `ProbabilityTheory.stationaryPolicySet`, `ProbabilityTheory.detStationaryPolicy`,
  `ProbabilityTheory.uniformStationaryPolicy`, `ProbabilityTheory.IsStationaryPolicy.toPMF`,
  `ProbabilityTheory.pmfToStationaryPolicy`, `ProbabilityTheory.saMarginal`,
  `ProbabilityTheory.sMarginal`, `ProbabilityTheory.saRectExt`, `ProbabilityTheory.sRectExt`,
  `ProbabilityTheory.IsSARectangular`, `ProbabilityTheory.IsSRectangular`,
  `ProbabilityTheory.IsStateActionReward`, `ProbabilityTheory.stateActionReward`,
  `ProbabilityTheory.sArgMin`, `ProbabilityTheory.rRectangularSet`,
  `ProbabilityTheory.IsRRectangular`, `ProbabilityTheory.genRectSet`,
  `ProbabilityTheory.IsGeneralizedRectangular`, `ProbabilityTheory.sPlusRRectSet`,
  `ProbabilityTheory.IsSPlusRRectangular`, `ProbabilityTheory.IsGeneralizedRRectangular`.

## References

* Julien Grand-Clément, Nian Si, Shengbo Wang, *Dynamic Programming-Compatible Uncertainty Sets
  in Robust Markov Decision Processes*, arXiv:2411.08435 (2024) (source licensed under CC BY
  4.0).
-/

@[expose] public section
open scoped BigOperators ENNReal
open Finset
namespace ProbabilityTheory

/-! ### 1. Simplex and Kernel Sets -/
section SimplexAndKernels
/-- The set of all real-valued probability distributions on a finite type `X`. -/
def probDistSet (X : Type*) [Fintype X] : Set (X → ℝ) := {p | IsProbDist p}

/-- Unfolding formula for `ProbabilityTheory.probDistSet`. -/
lemma probDistSet_def (X : Type*) [Fintype X] : probDistSet X = {p | IsProbDist p} := rfl

/-- Membership characterization for `ProbabilityTheory.probDistSet`. -/
@[simp, grind =] lemma mem_probDistSet_iff {X : Type*} [Fintype X] {p : X → ℝ} :
    p ∈ probDistSet X ↔ IsProbDist p := Iff.rfl

private lemma probDistSet_eq_range (X : Type*) [Fintype X] :
    probDistSet X = Set.range (fun t : Convexity.StdSimplex ℝ X ↦ (t.weights : X → ℝ)) := by
  ext p; rw [mem_probDistSet_iff]; exact isProbDist_iff_mem_stdSimplex

/-- The probability simplex `probDistSet X` is convex over `ℝ`. -/
theorem convex_probDistSet (X : Type*) [Fintype X] : Convex ℝ (probDistSet X) := by
  rw [probDistSet_eq_range]; exact Convexity.StdSimplex.convex_range_toFun_comp_weights ℝ X

/-- The probability simplex `probDistSet X` is compact. -/
theorem isCompact_probDistSet (X : Type*) [Fintype X] : IsCompact (probDistSet X) := by
  rw [probDistSet_eq_range]
  exact isCompact_range (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ X).continuous

/-- The probability simplex `probDistSet X` is closed. -/
theorem isClosed_probDistSet (X : Type*) [Fintype X] :
    IsClosed (probDistSet X) := (isCompact_probDistSet X).isClosed

/-- On a nonempty finite type `X`, `probDistSet X` is nonempty. -/
theorem nonempty_probDistSet (X : Type*) [Fintype X] [Nonempty X] : (probDistSet X).Nonempty :=
  ⟨fun _ ↦ (Fintype.card X : ℝ)⁻¹, mem_probDistSet_iff.mpr (isProbDist_iff.mpr
    ⟨fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _), by simp [Fintype.card_ne_zero]⟩)⟩

/-- `IsMDPTransitionKernel P` holds iff each slice `P s a` satisfies `IsProbDist`. -/
theorem isMDPTransitionKernel_iff_forall_isProbDist {S A : Type*} [Fintype S]
    {P : S → A → S → ℝ} : IsMDPTransitionKernel P ↔ ∀ s a, IsProbDist (P s a) := by
  rw [isMDPTransitionKernel_iff]; simp only [isProbDist_iff, forall_and]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun s a s' ↦ h1 a s s', fun s a ↦ h2 a s⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun a s s' ↦ h1 s a s', fun a s ↦ h2 s a⟩⟩

/-- `IsMDPTransitionKernel P` holds iff each slice `P s a` belongs to `probDistSet S`. -/
theorem isMDPTransitionKernel_iff_forall_mem_probDistSet {S A : Type*} [Fintype S]
    {P : S → A → S → ℝ} : IsMDPTransitionKernel P ↔ ∀ s a, P s a ∈ probDistSet S := by
  simp only [mem_probDistSet_iff]; exact isMDPTransitionKernel_iff_forall_isProbDist

/-- A set `Ps` is a valid MDP kernel set if `∀ P ∈ Ps, IsMDPTransitionKernel P`. -/
def IsMDPKernelSet {S A : Type*} [Fintype S] (Ps : Set (S → A → S → ℝ)) : Prop :=
  ∀ P ∈ Ps, IsMDPTransitionKernel P

/-- Characterization of `ProbabilityTheory.IsMDPKernelSet`. -/
@[simp, grind =] lemma isMDPKernelSet_iff {S A : Type*} [Fintype S] {Ps : Set (S → A → S → ℝ)} :
    IsMDPKernelSet Ps ↔ ∀ P ∈ Ps, IsMDPTransitionKernel P := Iff.rfl

/-- Every transition probability in an `IsMDPKernelSet` is nonnegative. -/
lemma IsMDPKernelSet.nonneg {S A : Type*} [Fintype S] {Ps : Set (S → A → S → ℝ)}
    (hPs : IsMDPKernelSet Ps) {P : S → A → S → ℝ} (hP : P ∈ Ps) (s : S) (a : A) (s' : S) :
    0 ≤ P s a s' := (hPs P hP).nonneg s a s'

/-- Every state-action transition vector in an `IsMDPKernelSet` sums to `1`. -/
lemma IsMDPKernelSet.sum_eq_one {S A : Type*} [Fintype S] {Ps : Set (S → A → S → ℝ)}
    (hPs : IsMDPKernelSet Ps) {P : S → A → S → ℝ} (hP : P ∈ Ps) (s : S) (a : A) :
    ∑ s', P s a s' = 1 := (hPs P hP).sum_eq_one s a

/-- Any subset of an `IsMDPKernelSet` is an `IsMDPKernelSet`. -/
lemma IsMDPKernelSet.subset {S A : Type*} [Fintype S] {Ps Qs : Set (S → A → S → ℝ)}
    (hPs : IsMDPKernelSet Ps) (hsub : Qs ⊆ Ps) : IsMDPKernelSet Qs := fun P hQ ↦ hPs P (hsub hQ)

/-- The set of all MDP transition kernels `P : S → A → S → ℝ` on a finite state space `S`. -/
def mdpKernelSet (S A : Type*) [Fintype S] : Set (S → A → S → ℝ) := {P | IsMDPTransitionKernel P}

/-- Unfolding formula for `ProbabilityTheory.mdpKernelSet`. -/
lemma mdpKernelSet_def (S A : Type*) [Fintype S] :
    mdpKernelSet S A = {P | IsMDPTransitionKernel P} := rfl

/-- Membership characterization for `ProbabilityTheory.mdpKernelSet`. -/
@[simp, grind =] lemma mem_mdpKernelSet_iff {S A : Type*} [Fintype S] {P : S → A → S → ℝ} :
    P ∈ mdpKernelSet S A ↔ IsMDPTransitionKernel P := Iff.rfl

/-- `IsMDPKernelSet Ps` holds iff `Ps ⊆ mdpKernelSet S A`. -/
lemma isMDPKernelSet_iff_subset {S A : Type*} [Fintype S] {Ps : Set (S → A → S → ℝ)} :
    IsMDPKernelSet Ps ↔ Ps ⊆ mdpKernelSet S A := Iff.rfl

/-- `mdpKernelSet S A` is an `IsMDPKernelSet`. -/
lemma isMDPKernelSet_mdpKernelSet (S A : Type*) [Fintype S] :
    IsMDPKernelSet (mdpKernelSet S A) := fun _ hP ↦ hP

private lemma mdpKernelSet_eq_pi (S A : Type*) [Fintype S] :
    mdpKernelSet S A = Set.univ.pi (fun _ : S ↦ Set.univ.pi (fun _ : A ↦ probDistSet S)) := by
  ext P; rw [mem_mdpKernelSet_iff, isMDPTransitionKernel_iff_forall_mem_probDistSet]; simp

/-- The set `mdpKernelSet S A` is convex over `ℝ`. -/
theorem convex_mdpKernelSet (S A : Type*) [Fintype S] : Convex ℝ (mdpKernelSet S A) := by
  rw [mdpKernelSet_eq_pi]; exact convex_pi fun _ _ ↦ convex_pi fun _ _ ↦ convex_probDistSet S

/-- The set `mdpKernelSet S A` is compact. -/
theorem isCompact_mdpKernelSet (S A : Type*) [Fintype S] : IsCompact (mdpKernelSet S A) := by
  rw [mdpKernelSet_eq_pi]
  exact isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_probDistSet S

/-- The set `mdpKernelSet S A` is closed. -/
theorem isClosed_mdpKernelSet (S A : Type*) [Fintype S] :
    IsClosed (mdpKernelSet S A) := (isCompact_mdpKernelSet S A).isClosed

/-- On a nonempty finite state space `S`, `mdpKernelSet S A` is nonempty. -/
theorem nonempty_mdpKernelSet (S A : Type*) [Fintype S] [Nonempty S] :
    (mdpKernelSet S A).Nonempty := by
  obtain ⟨p, hp⟩ := nonempty_probDistSet S
  exact ⟨fun _ _ ↦ p, mem_mdpKernelSet_iff.mpr
    (isMDPTransitionKernel_iff_forall_mem_probDistSet.mpr fun _ _ ↦ hp)⟩

/-- Positive witness on `Fin 2`: `mdpKernelSet (Fin 2) (Fin 2)` satisfies `IsMDPKernelSet`. -/
theorem exists_isMDPKernelSet_fin_two :
    ∃ Ps : Set (Fin 2 → Fin 2 → Fin 2 → ℝ), IsMDPKernelSet Ps :=
  ⟨mdpKernelSet (Fin 2) (Fin 2), isMDPKernelSet_mdpKernelSet (Fin 2) (Fin 2)⟩

/-- Negative witness on `Fin 2`: `{0}` fails `IsMDPKernelSet`. -/
theorem exists_not_isMDPKernelSet_fin_two :
    ∃ Ps : Set (Fin 2 → Fin 2 → Fin 2 → ℝ), ¬ IsMDPKernelSet Ps :=
  ⟨{0}, fun h ↦ by have hsum := h.sum_eq_one (P := 0) rfl 0 0; simp at hsum⟩
end SimplexAndKernels

/-! ### 2. Stationary Policies -/
section StationaryPolicies
variable {S A : Type*}
/-- A function `π : S → A → ℝ` on finite `A` is a stationary policy if `∀ s, IsProbDist (π s)`. -/
def IsStationaryPolicy [Fintype A] (π : S → A → ℝ) : Prop := ∀ s, IsProbDist (π s)

/-- Characterization of `ProbabilityTheory.IsStationaryPolicy`. -/
@[simp, grind =] lemma isStationaryPolicy_iff [Fintype A] {π : S → A → ℝ} :
    IsStationaryPolicy π ↔ ∀ s, IsProbDist (π s) := Iff.rfl

/-- The set of all stationary randomized policies `π : S → A → ℝ`. -/
def stationaryPolicySet (S A : Type*) [Fintype A] : Set (S → A → ℝ) := {π | IsStationaryPolicy π}

/-- Unfolding formula for `ProbabilityTheory.stationaryPolicySet`. -/
lemma stationaryPolicySet_def (S A : Type*) [Fintype A] :
    stationaryPolicySet S A = {π | IsStationaryPolicy π} := rfl

/-- Membership characterization for `ProbabilityTheory.stationaryPolicySet`. -/
@[simp, grind =] lemma mem_stationaryPolicySet_iff [Fintype A] {π : S → A → ℝ} :
    π ∈ stationaryPolicySet S A ↔ IsStationaryPolicy π := Iff.rfl

/-- Every action probability of a stationary policy is nonnegative. -/
lemma IsStationaryPolicy.nonneg [Fintype A] {π : S → A → ℝ}
    (hπ : IsStationaryPolicy π) (s : S) (a : A) : 0 ≤ π s a := (hπ s).nonneg a

/-- At each state `s`, the action probabilities of a stationary policy sum to `1`. -/
lemma IsStationaryPolicy.sum_eq_one [Fintype A] {π : S → A → ℝ}
    (hπ : IsStationaryPolicy π) (s : S) : ∑ a, π s a = 1 := (hπ s).sum_eq_one

/-- Every action probability of a stationary policy is at most `1`. -/
lemma IsStationaryPolicy.le_one [Fintype A] {π : S → A → ℝ}
    (hπ : IsStationaryPolicy π) (s : S) (a : A) : π s a ≤ 1 := (hπ s).le_one a

/-- Every action probability of a stationary policy lies in `[0, 1]`. -/
lemma IsStationaryPolicy.mem_Icc [Fintype A] {π : S → A → ℝ}
    (hπ : IsStationaryPolicy π) (s : S) (a : A) : π s a ∈ Set.Icc 0 1 := (hπ s).mem_Icc a

/-- A stationary policy on a nonempty state space forces the action space to be nonempty. -/
lemma IsStationaryPolicy.nonempty_action [Fintype A] {π : S → A → ℝ}
    (hπ : IsStationaryPolicy π) [Nonempty S] : Nonempty A :=
  let ⟨s⟩ := ‹Nonempty S›; (hπ s).nonempty

/-- Equivalence between `IsStochasticMatrix (Matrix.of π)` and `IsStationaryPolicy π`. -/
theorem isStochasticMatrix_iff_isStationaryPolicy [Fintype A] {π : S → A → ℝ} :
    IsStochasticMatrix (Matrix.of π) ↔ IsStationaryPolicy π := by
  rw [isStochasticMatrix_iff_forall_isProbDist, isStationaryPolicy_iff]; rfl

/-- Deterministic stationary policy placing unit mass on action `d s` at state `s`. -/
noncomputable def detStationaryPolicy (d : S → A) : S → A → ℝ :=
  fun s a ↦ by classical exact if d s = a then 1 else 0

/-- Unfolding formula for `ProbabilityTheory.detStationaryPolicy`. -/
lemma detStationaryPolicy_def (d : S → A) :
    detStationaryPolicy d = fun s a ↦ by classical exact if d s = a then 1 else 0 := rfl

/-- At state `s`, `detStationaryPolicy d` assigns probability `1` to action `d s`. -/
@[simp, grind =] lemma detStationaryPolicy_apply_self (d : S → A) (s : S) :
    detStationaryPolicy d s (d s) = 1 := by rw [detStationaryPolicy_def]; classical simp

/-- At state `s`, `detStationaryPolicy d` assigns probability `0` to any action `a ≠ d s`. -/
lemma detStationaryPolicy_apply_of_ne (d : S → A) {s : S} {a : A} (h : d s ≠ a) :
    detStationaryPolicy d s a = 0 := by rw [detStationaryPolicy_def]; classical simp [h]

/-- Entrywise evaluation of `ProbabilityTheory.detStationaryPolicy` under `[DecidableEq A]`. -/
@[simp, grind =] lemma detStationaryPolicy_apply [DecidableEq A] (d : S → A) (s : S) (a : A) :
    detStationaryPolicy d s a = if d s = a then 1 else 0 := by
  by_cases h : d s = a
  · subst h; simp
  · simp [detStationaryPolicy_apply_of_ne d h, h]

/-- Every deterministic rule `d : S → A` into finite `A` induces a stationary policy. -/
theorem isStationaryPolicy_detStationaryPolicy [Fintype A] (d : S → A) :
    IsStationaryPolicy (detStationaryPolicy d) := by
  rw [isStationaryPolicy_iff]; intro s; rw [isProbDist_iff]
  refine ⟨fun a ↦ ?_, ?_⟩
  · by_cases h : d s = a
    · simp [← h]
    · simp [detStationaryPolicy_apply_of_ne d h]
  · rw [Finset.sum_eq_single (d s) (fun _ _ ha ↦ detStationaryPolicy_apply_of_ne d ha.symm)
      (fun h ↦ (h (Finset.mem_univ _)).elim), detStationaryPolicy_apply_self]

/-- Uniform stationary randomized policy assigning mass `(Fintype.card A)⁻¹` to every action. -/
noncomputable def uniformStationaryPolicy [Fintype A] : S → A → ℝ :=
  fun _ _ ↦ (Fintype.card A : ℝ)⁻¹

/-- Unfolding formula for `ProbabilityTheory.uniformStationaryPolicy`. -/
lemma uniformStationaryPolicy_def (S A : Type*) [Fintype A] :
    (uniformStationaryPolicy : S → A → ℝ) = fun _ _ ↦ (Fintype.card A : ℝ)⁻¹ := rfl

/-- Evaluation formula for `ProbabilityTheory.uniformStationaryPolicy`. -/
@[simp, grind =] lemma uniformStationaryPolicy_apply [Fintype A] (s : S) (a : A) :
    (uniformStationaryPolicy : S → A → ℝ) s a = (Fintype.card A : ℝ)⁻¹ := rfl

/-- On nonempty finite `A`, `uniformStationaryPolicy` is a stationary policy. -/
theorem isStationaryPolicy_uniformStationaryPolicy (S A : Type*) [Fintype A] [Nonempty A] :
    IsStationaryPolicy (uniformStationaryPolicy : S → A → ℝ) := by
  rw [isStationaryPolicy_iff]; intro _; rw [isProbDist_iff]
  exact ⟨fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _), by simp [Fintype.card_ne_zero]⟩

/-- On nonempty finite `A`, `stationaryPolicySet S A` is nonempty. -/
theorem nonempty_stationaryPolicySet (S A : Type*) [Fintype A] [Nonempty A] :
    (stationaryPolicySet S A).Nonempty :=
  ⟨uniformStationaryPolicy, isStationaryPolicy_uniformStationaryPolicy S A⟩

private lemma stationaryPolicySet_eq_pi (S A : Type*) [Fintype A] :
    stationaryPolicySet S A = Set.univ.pi (fun _ : S ↦ probDistSet A) := by ext π; simp

/-- The set `stationaryPolicySet S A` is convex over `ℝ`. -/
theorem convex_stationaryPolicySet (S A : Type*) [Fintype A] :
    Convex ℝ (stationaryPolicySet S A) := by
  rw [stationaryPolicySet_eq_pi]; exact convex_pi fun _ _ ↦ convex_probDistSet A

/-- The set `stationaryPolicySet S A` is compact. -/
theorem isCompact_stationaryPolicySet (S A : Type*) [Fintype A] :
    IsCompact (stationaryPolicySet S A) := by
  rw [stationaryPolicySet_eq_pi]; exact isCompact_univ_pi fun _ ↦ isCompact_probDistSet A

/-- The set `stationaryPolicySet S A` is closed. -/
theorem isClosed_stationaryPolicySet (S A : Type*) [Fintype A] :
    IsClosed (stationaryPolicySet S A) := (isCompact_stationaryPolicySet S A).isClosed

/-- Convert a real-valued stationary policy `π : S → A → ℝ` to a family of `PMF A` laws. -/
noncomputable def IsStationaryPolicy.toPMF [Fintype A] {π : S → A → ℝ}
    (hπ : IsStationaryPolicy π) (s : S) : PMF A := (hπ s).toPMF

/-- Unfolding formula for `ProbabilityTheory.IsStationaryPolicy.toPMF`. -/
lemma IsStationaryPolicy.toPMF_def [Fintype A] {π : S → A → ℝ}
    (hπ : IsStationaryPolicy π) (s : S) : hπ.toPMF s = (hπ s).toPMF := rfl

/-- Evaluation formula for `ProbabilityTheory.IsStationaryPolicy.toPMF`. -/
@[simp, grind =] lemma IsStationaryPolicy.toPMF_apply [Fintype A] {π : S → A → ℝ}
    (hπ : IsStationaryPolicy π) (s : S) (a : A) :
    hπ.toPMF s a = ENNReal.ofReal (π s a) := (hπ s).toPMF_apply a

/-- Recovering `π s a` from `hπ.toPMF s a` via `ENNReal.toReal`. -/
@[grind =] lemma IsStationaryPolicy.toReal_toPMF_apply [Fintype A] {π : S → A → ℝ}
    (hπ : IsStationaryPolicy π) (s : S) (a : A) :
    (hπ.toPMF s a).toReal = π s a := (hπ s).toReal_toPMF_apply a

/-- Convert a `PMF`-valued stationary policy `π : S → PMF A` to `S → A → ℝ`. -/
noncomputable def pmfToStationaryPolicy (π : S → PMF A) : S → A → ℝ := fun s ↦ (π s).toProbDist

/-- Unfolding formula for `ProbabilityTheory.pmfToStationaryPolicy`. -/
lemma pmfToStationaryPolicy_def (π : S → PMF A) :
    pmfToStationaryPolicy π = fun s ↦ (π s).toProbDist := rfl

/-- Entrywise evaluation of `ProbabilityTheory.pmfToStationaryPolicy`. -/
@[simp, grind =] lemma pmfToStationaryPolicy_apply (π : S → PMF A) (s : S) (a : A) :
    pmfToStationaryPolicy π s a = (π s a).toReal := (π s).toProbDist_apply a

/-- On finite `A`, `pmfToStationaryPolicy π` is a stationary policy. -/
lemma isStationaryPolicy_pmfToStationaryPolicy [Fintype A] (π : S → PMF A) :
    IsStationaryPolicy (pmfToStationaryPolicy π) := fun s ↦ (π s).isProbDist_toProbDist

/-- Converting a real-valued stationary policy to `PMF` and back recovers it. -/
@[simp, grind =] lemma IsStationaryPolicy.pmfToStationaryPolicy_toPMF [Fintype A]
    {π : S → A → ℝ} (hπ : IsStationaryPolicy π) : pmfToStationaryPolicy hπ.toPMF = π := by
  ext s a; exact hπ.toReal_toPMF_apply s a

/-- Converting a `PMF`-valued policy to `S → A → ℝ` and back recovers it. -/
@[simp, grind =] lemma pmfToStationaryPolicy_toPMF [Fintype A] (π : S → PMF A) :
    (isStationaryPolicy_pmfToStationaryPolicy π).toPMF = π := by
  ext s a; exact DFunLike.congr_fun (π s).toPMF_toProbDist a

/-- Positive witness on `Fin 2`: there exists a stationary policy on `Fin 2`. -/
theorem exists_isStationaryPolicy_fin_two : ∃ π : Fin 2 → Fin 2 → ℝ, IsStationaryPolicy π :=
  ⟨detStationaryPolicy (fun _ ↦ 0), isStationaryPolicy_detStationaryPolicy _⟩

/-- Negative witness on `Fin 2`: the zero function is not a stationary policy on `Fin 2`. -/
theorem exists_not_isStationaryPolicy_fin_two : ∃ π : Fin 2 → Fin 2 → ℝ, ¬ IsStationaryPolicy π :=
  ⟨0, fun h ↦ not_isProbDist_zero (h 0)⟩
end StationaryPolicies

/-! ### 3. Marginals, Rectangular Extensions, State-Action Rewards, and `sArgMin` -/
section MarginalsAndExtensions
variable {S A : Type*}

/-- The `(s, a)`-marginal of `Ps`, collecting `P s a` as `P` ranges over `Ps`. -/
def saMarginal (Ps : Set (S → A → S → ℝ)) (s : S) (a : A) : Set (S → ℝ) := (fun P ↦ P s a) '' Ps

/-- Unfolding formula for `ProbabilityTheory.saMarginal`. -/
lemma saMarginal_def (Ps : Set (S → A → S → ℝ)) (s : S) (a : A) :
    saMarginal Ps s a = (fun P ↦ P s a) '' Ps := rfl

/-- Membership characterization for `ProbabilityTheory.saMarginal`. -/
@[simp, grind =] lemma mem_saMarginal_iff {Ps : Set (S → A → S → ℝ)} {s : S} {a : A}
    {p : S → ℝ} : p ∈ saMarginal Ps s a ↔ ∃ P ∈ Ps, P s a = p := Iff.rfl

/-- The `s`-marginal of `Ps`, collecting state slices `P s` for `P ∈ Ps`. -/
def sMarginal (Ps : Set (S → A → S → ℝ)) (s : S) : Set (A → S → ℝ) := (fun P ↦ P s) '' Ps

/-- Unfolding formula for `ProbabilityTheory.sMarginal`. -/
lemma sMarginal_def (Ps : Set (S → A → S → ℝ)) (s : S) :
    sMarginal Ps s = (fun P ↦ P s) '' Ps := rfl

/-- Membership characterization for `ProbabilityTheory.sMarginal`. -/
@[simp, grind =] lemma mem_sMarginal_iff {Ps : Set (S → A → S → ℝ)} {s : S}
    {p : A → S → ℝ} : p ∈ sMarginal Ps s ↔ ∃ P ∈ Ps, P s = p := Iff.rfl

/-- The `(s, a)`-rectangular extension of `Ps`. -/
def saRectExt (Ps : Set (S → A → S → ℝ)) : Set (S → A → S → ℝ) :=
  {P | ∀ s a, P s a ∈ saMarginal Ps s a}

/-- Unfolding formula for `ProbabilityTheory.saRectExt`. -/
lemma saRectExt_def (Ps : Set (S → A → S → ℝ)) :
    saRectExt Ps = {P | ∀ s a, P s a ∈ saMarginal Ps s a} := rfl

/-- Membership characterization for `ProbabilityTheory.saRectExt`. -/
@[simp, grind =] lemma mem_saRectExt_iff {Ps : Set (S → A → S → ℝ)} {P : S → A → S → ℝ} :
    P ∈ saRectExt Ps ↔ ∀ s a, P s a ∈ saMarginal Ps s a := Iff.rfl

private lemma saRectExt_eq_pi (Ps : Set (S → A → S → ℝ)) :
    saRectExt Ps = Set.univ.pi (fun s ↦ Set.univ.pi (fun a ↦ saMarginal Ps s a)) := by ext P; simp

/-- The `s`-rectangular extension of `Ps`: the Cartesian product of `sMarginal Ps s`. -/
def sRectExt (Ps : Set (S → A → S → ℝ)) : Set (S → A → S → ℝ) := Set.univ.pi (sMarginal Ps)

/-- Unfolding formula for `ProbabilityTheory.sRectExt`. -/
lemma sRectExt_def (Ps : Set (S → A → S → ℝ)) : sRectExt Ps = Set.univ.pi (sMarginal Ps) := rfl

/-- Membership characterization for `ProbabilityTheory.sRectExt`. -/
@[simp, grind =] lemma mem_sRectExt_iff {Ps : Set (S → A → S → ℝ)} {P : S → A → S → ℝ} :
    P ∈ sRectExt Ps ↔ ∀ s, P s ∈ sMarginal Ps s := Set.mem_univ_pi

/-- Every uncertainty set `Ps` is contained in `sRectExt Ps`. -/
theorem subset_sRectExt (Ps : Set (S → A → S → ℝ)) : Ps ⊆ sRectExt Ps :=
  fun P hP ↦ mem_sRectExt_iff.mpr fun _ ↦ mem_sMarginal_iff.mpr ⟨P, hP, rfl⟩

/-- `sRectExt Ps` is contained in `saRectExt Ps`. -/
theorem sRectExt_subset_saRectExt (Ps : Set (S → A → S → ℝ)) : sRectExt Ps ⊆ saRectExt Ps := by
  intro P hP s a
  obtain ⟨Q, hQ, hQs⟩ := mem_sMarginal_iff.mp (mem_sRectExt_iff.mp hP s)
  exact mem_saMarginal_iff.mpr ⟨Q, hQ, congrFun hQs a⟩

/-- Every uncertainty set `Ps` is contained in `saRectExt Ps`. -/
theorem subset_saRectExt (Ps : Set (S → A → S → ℝ)) : Ps ⊆ saRectExt Ps :=
  (subset_sRectExt Ps).trans (sRectExt_subset_saRectExt Ps)

/-- Taking the `s`-marginal of `sRectExt Ps` recovers `sMarginal Ps s`. -/
@[simp, grind =] lemma sMarginal_sRectExt (Ps : Set (S → A → S → ℝ)) (s : S) :
    sMarginal (sRectExt Ps) s = sMarginal Ps s := by
  refine Set.Subset.antisymm (fun _ ⟨P, hP, hPs⟩ ↦ hPs ▸ mem_sRectExt_iff.mp hP s) fun p hp ↦ ?_
  obtain ⟨Q, hQ, rfl⟩ := mem_sMarginal_iff.mp hp
  exact mem_sMarginal_iff.mpr ⟨Q, subset_sRectExt Ps hQ, rfl⟩

/-- Taking the `(s, a)`-marginal of `saRectExt Ps` recovers `saMarginal Ps s a`. -/
@[simp, grind =] lemma saMarginal_saRectExt (Ps : Set (S → A → S → ℝ)) (s : S) (a : A) :
    saMarginal (saRectExt Ps) s a = saMarginal Ps s a := by
  refine Set.Subset.antisymm (fun _ ⟨P, hP, hPa⟩ ↦ hPa ▸ mem_saRectExt_iff.mp hP s a)
    fun p hp ↦ ?_
  obtain ⟨Q, hQ, rfl⟩ := mem_saMarginal_iff.mp hp
  exact mem_saMarginal_iff.mpr ⟨Q, subset_saRectExt Ps hQ, rfl⟩

/-- `sRectExt` is idempotent. -/
@[simp, grind =] lemma sRectExt_sRectExt (Ps : Set (S → A → S → ℝ)) :
    sRectExt (sRectExt Ps) = sRectExt Ps := by ext P; simp

/-- `saRectExt` is idempotent. -/
@[simp, grind =] lemma saRectExt_saRectExt (Ps : Set (S → A → S → ℝ)) :
    saRectExt (saRectExt Ps) = saRectExt Ps := by ext P; simp

/-- Nonemptiness is preserved by `saMarginal`. -/
lemma nonempty_saMarginal {Ps : Set (S → A → S → ℝ)} (hPs : Ps.Nonempty) (s : S) (a : A) :
    (saMarginal Ps s a).Nonempty := hPs.image _

/-- Nonemptiness is preserved by `sMarginal`. -/
lemma nonempty_sMarginal {Ps : Set (S → A → S → ℝ)} (hPs : Ps.Nonempty) (s : S) :
    (sMarginal Ps s).Nonempty := hPs.image _

/-- Nonemptiness is preserved by `sRectExt`. -/
lemma nonempty_sRectExt {Ps : Set (S → A → S → ℝ)} (hPs : Ps.Nonempty) :
    (sRectExt Ps).Nonempty := hPs.mono (subset_sRectExt Ps)

/-- Nonemptiness is preserved by `saRectExt`. -/
lemma nonempty_saRectExt {Ps : Set (S → A → S → ℝ)} (hPs : Ps.Nonempty) :
    (saRectExt Ps).Nonempty := hPs.mono (subset_saRectExt Ps)

/-- Convexity over `ℝ` is preserved by `saMarginal`. -/
theorem convex_saMarginal {Ps : Set (S → A → S → ℝ)} (hPs : Convex ℝ Ps) (s : S) (a : A) :
    Convex ℝ (saMarginal Ps s a) := by
  rintro _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩ x y hx hy hxy
  exact ⟨x • P + y • Q, hPs hP hQ hx hy hxy, rfl⟩

/-- Convexity over `ℝ` is preserved by `sMarginal`. -/
theorem convex_sMarginal {Ps : Set (S → A → S → ℝ)} (hPs : Convex ℝ Ps) (s : S) :
    Convex ℝ (sMarginal Ps s) := by
  rintro _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩ x y hx hy hxy
  exact ⟨x • P + y • Q, hPs hP hQ hx hy hxy, rfl⟩

/-- Convexity over `ℝ` is preserved by `sRectExt`. -/
theorem convex_sRectExt {Ps : Set (S → A → S → ℝ)} (hPs : Convex ℝ Ps) :
    Convex ℝ (sRectExt Ps) := convex_pi fun s _ ↦ convex_sMarginal hPs s

/-- Convexity over `ℝ` is preserved by `saRectExt`. -/
theorem convex_saRectExt {Ps : Set (S → A → S → ℝ)} (hPs : Convex ℝ Ps) :
    Convex ℝ (saRectExt Ps) := by
  rw [saRectExt_eq_pi]; exact convex_pi fun s _ ↦ convex_pi fun a _ ↦ convex_saMarginal hPs s a

/-- Compactness is preserved by `saMarginal`. -/
theorem isCompact_saMarginal {Ps : Set (S → A → S → ℝ)} (hPs : IsCompact Ps) (s : S) (a : A) :
    IsCompact (saMarginal Ps s a) := hPs.image ((continuous_apply a).comp (continuous_apply s))

/-- Compactness is preserved by `sMarginal`. -/
theorem isCompact_sMarginal {Ps : Set (S → A → S → ℝ)} (hPs : IsCompact Ps) (s : S) :
    IsCompact (sMarginal Ps s) := hPs.image (continuous_apply s)

/-- Compactness is preserved by `sRectExt`. -/
theorem isCompact_sRectExt {Ps : Set (S → A → S → ℝ)} (hPs : IsCompact Ps) :
    IsCompact (sRectExt Ps) := isCompact_univ_pi fun s ↦ isCompact_sMarginal hPs s

/-- Compactness is preserved by `saRectExt`. -/
theorem isCompact_saRectExt {Ps : Set (S → A → S → ℝ)} (hPs : IsCompact Ps) :
    IsCompact (saRectExt Ps) := by
  rw [saRectExt_eq_pi]
  exact isCompact_univ_pi fun s ↦ isCompact_univ_pi fun a ↦ isCompact_saMarginal hPs s a

/-- A closed MDP kernel set is compact. -/
theorem isCompact_of_isClosed_of_isMDPKernelSet [Fintype S] {Ps : Set (S → A → S → ℝ)}
    (hc : IsClosed Ps) (hk : IsMDPKernelSet Ps) :
    IsCompact Ps := (isCompact_mdpKernelSet S A).of_isClosed_subset hc hk

/-- For a closed MDP kernel set `Ps`, `saMarginal Ps s a` is closed. -/
theorem isClosed_saMarginal [Fintype S] {Ps : Set (S → A → S → ℝ)} (hc : IsClosed Ps)
    (hk : IsMDPKernelSet Ps) (s : S) (a : A) : IsClosed (saMarginal Ps s a) :=
  (isCompact_saMarginal (isCompact_of_isClosed_of_isMDPKernelSet hc hk) s a).isClosed

/-- For a closed MDP kernel set `Ps`, `sMarginal Ps s` is closed. -/
theorem isClosed_sMarginal [Fintype S] {Ps : Set (S → A → S → ℝ)} (hc : IsClosed Ps)
    (hk : IsMDPKernelSet Ps) (s : S) : IsClosed (sMarginal Ps s) :=
  (isCompact_sMarginal (isCompact_of_isClosed_of_isMDPKernelSet hc hk) s).isClosed

/-- If every `s`-marginal of `Ps` is closed, then `sRectExt Ps` is closed. -/
theorem isClosed_sRectExt_of_forall {Ps : Set (S → A → S → ℝ)}
    (h : ∀ s, IsClosed (sMarginal Ps s)) : IsClosed (sRectExt Ps) := isClosed_set_pi fun s _ ↦ h s

/-- If every `(s, a)`-marginal of `Ps` is closed, then `saRectExt Ps` is closed. -/
theorem isClosed_saRectExt_of_forall {Ps : Set (S → A → S → ℝ)}
    (h : ∀ s a, IsClosed (saMarginal Ps s a)) : IsClosed (saRectExt Ps) := by
  rw [saRectExt_eq_pi]; exact isClosed_set_pi fun s _ ↦ isClosed_set_pi fun a _ ↦ h s a

/-- For a closed MDP kernel set `Ps`, `sRectExt Ps` is closed. -/
theorem isClosed_sRectExt [Fintype S] {Ps : Set (S → A → S → ℝ)} (hc : IsClosed Ps)
    (hk : IsMDPKernelSet Ps) : IsClosed (sRectExt Ps) :=
  (isCompact_sRectExt (isCompact_of_isClosed_of_isMDPKernelSet hc hk)).isClosed

/-- For a closed MDP kernel set `Ps`, `saRectExt Ps` is closed. -/
theorem isClosed_saRectExt [Fintype S] {Ps : Set (S → A → S → ℝ)} (hc : IsClosed Ps)
    (hk : IsMDPKernelSet Ps) : IsClosed (saRectExt Ps) :=
  (isCompact_saRectExt (isCompact_of_isClosed_of_isMDPKernelSet hc hk)).isClosed

/-- Every `(s, a)`-marginal of an `IsMDPKernelSet` lies inside `probDistSet S`. -/
lemma IsMDPKernelSet.saMarginal_subset [Fintype S] {Ps : Set (S → A → S → ℝ)}
    (hPs : IsMDPKernelSet Ps) (s : S) (a : A) : saMarginal Ps s a ⊆ probDistSet S := by
  rintro p ⟨P, hP, rfl⟩
  exact mem_probDistSet_iff.mpr (isMDPTransitionKernel_iff_forall_isProbDist.mp (hPs P hP) s a)

/-- Every `s`-marginal of an `IsMDPKernelSet` consists of action-indexed probability laws. -/
lemma IsMDPKernelSet.sMarginal_subset [Fintype S] {Ps : Set (S → A → S → ℝ)}
    (hPs : IsMDPKernelSet Ps) (s : S) : sMarginal Ps s ⊆ {f | ∀ a, IsProbDist (f a)} := by
  rintro p ⟨P, hP, rfl⟩ a; exact isMDPTransitionKernel_iff_forall_isProbDist.mp (hPs P hP) s a

/-- The `(s, a)`-rectangular extension of an `IsMDPKernelSet` is an `IsMDPKernelSet`. -/
theorem IsMDPKernelSet.saRectExt [Fintype S] {Ps : Set (S → A → S → ℝ)}
    (hPs : IsMDPKernelSet Ps) : IsMDPKernelSet (saRectExt Ps) := fun _ hP ↦
  isMDPTransitionKernel_iff_forall_mem_probDistSet.mpr fun s a ↦
    hPs.saMarginal_subset s a (mem_saRectExt_iff.mp hP s a)

/-- The `s`-rectangular extension of an `IsMDPKernelSet` is an `IsMDPKernelSet`. -/
theorem IsMDPKernelSet.sRectExt [Fintype S] {Ps : Set (S → A → S → ℝ)}
    (hPs : IsMDPKernelSet Ps) :
    IsMDPKernelSet (sRectExt Ps) := hPs.saRectExt.subset (sRectExt_subset_saRectExt Ps)

/-- An uncertainty set `Ps` is `(s, a)`-rectangular if `Ps = saRectExt Ps`. -/
def IsSARectangular (Ps : Set (S → A → S → ℝ)) : Prop := Ps = saRectExt Ps

/-- Characterization of `ProbabilityTheory.IsSARectangular`. -/
@[simp, grind =] lemma isSARectangular_iff {Ps : Set (S → A → S → ℝ)} :
    IsSARectangular Ps ↔ Ps = saRectExt Ps := Iff.rfl

/-- Subset characterization of `(s, a)`-rectangularity. -/
theorem isSARectangular_iff_subset {Ps : Set (S → A → S → ℝ)} :
    IsSARectangular Ps ↔ saRectExt Ps ⊆ Ps :=
  ⟨fun h ↦ h ▸ Set.Subset.rfl, fun h ↦ Set.Subset.antisymm (subset_saRectExt Ps) h⟩

/-- Every `(s, a)`-rectangular extension is `(s, a)`-rectangular. -/
lemma isSARectangular_saRectExt (Ps : Set (S → A → S → ℝ)) :
    IsSARectangular (saRectExt Ps) := (saRectExt_saRectExt Ps).symm

/-- `mdpKernelSet S A` is `(s, a)`-rectangular. -/
theorem isSARectangular_mdpKernelSet (S A : Type*) [Fintype S] :
    IsSARectangular (mdpKernelSet S A) :=
  isSARectangular_iff_subset.mpr fun P hP ↦
    mem_mdpKernelSet_iff.mpr ((isMDPKernelSet_mdpKernelSet S A).saRectExt P hP)

/-- An uncertainty set `Ps` is `s`-rectangular if `Ps = sRectExt Ps`. -/
def IsSRectangular (Ps : Set (S → A → S → ℝ)) : Prop := Ps = sRectExt Ps

/-- Characterization of `ProbabilityTheory.IsSRectangular`. -/
@[simp, grind =] lemma isSRectangular_iff {Ps : Set (S → A → S → ℝ)} :
    IsSRectangular Ps ↔ Ps = sRectExt Ps := Iff.rfl

/-- Subset characterization of `s`-rectangularity. -/
theorem isSRectangular_iff_subset {Ps : Set (S → A → S → ℝ)} :
    IsSRectangular Ps ↔ sRectExt Ps ⊆ Ps :=
  ⟨fun h ↦ h ▸ Set.Subset.rfl, fun h ↦ Set.Subset.antisymm (subset_sRectExt Ps) h⟩

/-- Every `s`-rectangular extension is `s`-rectangular. -/
lemma isSRectangular_sRectExt (Ps : Set (S → A → S → ℝ)) :
    IsSRectangular (sRectExt Ps) := (sRectExt_sRectExt Ps).symm

/-- Every `(s, a)`-rectangular uncertainty set is `s`-rectangular. -/
theorem IsSARectangular.isSRectangular {Ps : Set (S → A → S → ℝ)} (hPs : IsSARectangular Ps) :
    IsSRectangular Ps := isSRectangular_iff_subset.mpr
  ((sRectExt_subset_saRectExt Ps).trans (isSARectangular_iff_subset.mp hPs))

/-- Positive witness on `Fin 2`: `mdpKernelSet (Fin 2) (Fin 2)` is `(s, a)`-rectangular. -/
theorem exists_isSARectangular_fin_two :
    ∃ Ps : Set (Fin 2 → Fin 2 → Fin 2 → ℝ), IsSARectangular Ps :=
  ⟨mdpKernelSet (Fin 2) (Fin 2), isSARectangular_mdpKernelSet (Fin 2) (Fin 2)⟩

/-- Separation witness on `Fin 2`: an `IsMDPKernelSet` that is `s`-rectangular but not
`(s, a)`-rectangular. -/
theorem exists_isSRectangular_not_isSARectangular_fin_two :
    ∃ Ps : Set (Fin 2 → Fin 2 → Fin 2 → ℝ), IsSRectangular Ps ∧ ¬ IsSARectangular Ps := by
  let Ps : Set (Fin 2 → Fin 2 → Fin 2 → ℝ) := {P | IsMDPTransitionKernel P ∧ ∀ s, P s 0 = P s 1}
  refine ⟨Ps, isSRectangular_iff_subset.mpr fun P hP ↦ ?_, fun hSA ↦ ?_⟩
  · have hstep : ∀ s, ∃ Q ∈ Ps, Q s = P s := fun s ↦ mem_sMarginal_iff.mp (mem_sRectExt_iff.mp hP s)
    refine ⟨isMDPTransitionKernel_iff_forall_isProbDist.mpr fun s a ↦ ?_, fun s ↦ ?_⟩
    · obtain ⟨Q, hQ, hQs⟩ := hstep s; rw [← hQs]
      exact isMDPTransitionKernel_iff_forall_isProbDist.mp hQ.1 s a
    · obtain ⟨Q, hQ, hQs⟩ := hstep s; rw [← hQs]; exact hQ.2 s
  · let P₀ : Fin 2 → Fin 2 → Fin 2 → ℝ := fun _ _ s' ↦ if s' = 0 then 1 else 0
    let P₁ : Fin 2 → Fin 2 → Fin 2 → ℝ := fun _ _ s' ↦ if s' = 1 then 1 else 0
    have hP₀ : P₀ ∈ Ps :=
      ⟨isMDPTransitionKernel_iff_forall_isProbDist.mpr fun _ _ ↦ isProbDist_ite_eq 0, fun _ ↦ rfl⟩
    have hP₁ : P₁ ∈ Ps :=
      ⟨isMDPTransitionKernel_iff_forall_isProbDist.mpr fun _ _ ↦ isProbDist_ite_eq 1, fun _ ↦ rfl⟩
    let Pbad : Fin 2 → Fin 2 → Fin 2 → ℝ := fun s a ↦ if a = 0 then P₀ s a else P₁ s a
    have hPbad : Pbad ∈ saRectExt Ps := fun s a ↦ by
      fin_cases a
      · exact mem_saMarginal_iff.mpr ⟨P₀, hP₀, rfl⟩
      · exact mem_saMarginal_iff.mpr ⟨P₁, hP₁, rfl⟩
    have h01 := congrFun (((isSARectangular_iff_subset.mp hSA) hPbad).2 0) 0
    norm_num [Pbad, P₀, P₁] at h01

/-- Negative witness on `Fin 2`: there is an uncertainty set not `(s, a)`-rectangular. -/
theorem exists_not_isSARectangular_fin_two :
    ∃ Ps : Set (Fin 2 → Fin 2 → Fin 2 → ℝ), ¬ IsSARectangular Ps :=
  let ⟨Ps, _, h⟩ := exists_isSRectangular_not_isSARectangular_fin_two; ⟨Ps, h⟩

/-- Negative witness on `Fin 2`: a two-element `IsMDPKernelSet` that is not `s`-rectangular. -/
theorem exists_not_isSRectangular_fin_two :
    ∃ Ps : Set (Fin 2 → Fin 2 → Fin 2 → ℝ), ¬ IsSRectangular Ps := by
  let P₀ : Fin 2 → Fin 2 → Fin 2 → ℝ := fun _ _ s' ↦ if s' = 0 then 1 else 0
  let P₁ : Fin 2 → Fin 2 → Fin 2 → ℝ := fun _ _ s' ↦ if s' = 1 then 1 else 0
  refine ⟨{P₀, P₁}, fun hS ↦ ?_⟩
  let Pmix : Fin 2 → Fin 2 → Fin 2 → ℝ := fun s ↦ if s = 0 then P₀ s else P₁ s
  have hPmix : Pmix ∈ sRectExt {P₀, P₁} := mem_sRectExt_iff.mpr fun s ↦ by
    fin_cases s
    · exact mem_sMarginal_iff.mpr ⟨P₀, Set.mem_insert P₀ {P₁}, rfl⟩
    · exact mem_sMarginal_iff.mpr ⟨P₁, Set.mem_insert_of_mem P₀ (Set.mem_singleton P₁), rfl⟩
  rcases (isSRectangular_iff_subset.mp hS) hPmix with h0 | h1
  · have h := congrFun (congrFun (congrFun h0 1) 0) 0; norm_num [Pmix, P₀, P₁] at h
  · have h := congrFun (congrFun (congrFun h1 0) 0) 0; norm_num [Pmix, P₀, P₁] at h

end MarginalsAndExtensions

/-! ### 4. State-Action Rewards and `sArgMin` -/
section StateActionRewards
variable {S A : Type*}
/-- A reward `r : S → A → S → ℝ` is state-action if `r s a s' = r s a s''` everywhere. -/
def IsStateActionReward (r : S → A → S → ℝ) : Prop := ∀ s a s' s'', r s a s' = r s a s''

/-- Characterization of `ProbabilityTheory.IsStateActionReward`. -/
@[simp, grind =] lemma isStateActionReward_iff {r : S → A → S → ℝ} :
    IsStateActionReward r ↔ ∀ s a s' s'', r s a s' = r s a s'' := Iff.rfl

/-- Lift a state-action reward `r₀ : S → A → ℝ` to `S → A → S → ℝ`. -/
def stateActionReward (r₀ : S → A → ℝ) : S → A → S → ℝ := fun s a _ ↦ r₀ s a

/-- Unfolding formula for `ProbabilityTheory.stateActionReward`. -/
lemma stateActionReward_def (r₀ : S → A → ℝ) : stateActionReward r₀ = fun s a _ ↦ r₀ s a := rfl

/-- Entrywise evaluation of `ProbabilityTheory.stateActionReward`. -/
@[simp, grind =] lemma stateActionReward_apply (r₀ : S → A → ℝ) (s : S) (a : A) (s' : S) :
    stateActionReward r₀ s a s' = r₀ s a := rfl

/-- Every lifted `stateActionReward r₀` satisfies `IsStateActionReward`. -/
lemma isStateActionReward_stateActionReward (r₀ : S → A → ℝ) :
    IsStateActionReward (stateActionReward r₀) := fun _ _ _ _ ↦ rfl

/-- A reward `r` is state-action iff `r = stateActionReward r₀` for some `r₀ : S → A → ℝ`. -/
theorem isStateActionReward_iff_exists {r : S → A → S → ℝ} :
    IsStateActionReward r ↔ ∃ r₀ : S → A → ℝ, r = stateActionReward r₀ := by
  refine ⟨fun hr ↦ ?_, fun ⟨r₀, h⟩ ↦ h ▸ isStateActionReward_stateActionReward r₀⟩
  by_cases hS : Nonempty S
  · obtain ⟨s₀⟩ := hS
    exact ⟨fun s a ↦ r s a s₀, funext fun s ↦ funext fun a ↦ funext fun s' ↦ hr s a s' s₀⟩
  · exact ⟨0, funext fun s ↦ False.elim (hS ⟨s⟩)⟩

/-- Positive witness on `Fin 2`: `stateActionReward` yields a state-action reward. -/
theorem exists_isStateActionReward_fin_two :
    ∃ r : Fin 2 → Fin 2 → Fin 2 → ℝ, IsStateActionReward r :=
  ⟨stateActionReward (fun s _ ↦ (s : ℝ)), isStateActionReward_stateActionReward _⟩

/-- Negative witness on `Fin 2`: a reward depending on the next state is not state-action. -/
theorem exists_not_isStateActionReward_fin_two :
    ∃ r : Fin 2 → Fin 2 → Fin 2 → ℝ, ¬ IsStateActionReward r :=
  ⟨fun _ _ s' ↦ (s' : ℝ), fun h ↦ by have h01 := h 0 0 0 1; norm_num at h01⟩
end StateActionRewards

section ArgMin
/-- The set of minimizers of `f : E → ℝ` over `K : Set E`: `{x ∈ K | ∀ y ∈ K, f x ≤ f y}`. -/
def sArgMin {E : Type*} (K : Set E) (f : E → ℝ) : Set E := {x ∈ K | ∀ y ∈ K, f x ≤ f y}

/-- Unfolding formula for `ProbabilityTheory.sArgMin`. -/
lemma sArgMin_def {E : Type*} (K : Set E) (f : E → ℝ) :
    sArgMin K f = {x ∈ K | ∀ y ∈ K, f x ≤ f y} := rfl

/-- Membership characterization for `ProbabilityTheory.sArgMin`. -/
@[simp, grind =] lemma mem_sArgMin_iff {E : Type*} {K : Set E} {f : E → ℝ} {x : E} :
    x ∈ sArgMin K f ↔ x ∈ K ∧ ∀ y ∈ K, f x ≤ f y := Iff.rfl

/-- Every minimizer in `sArgMin K f` belongs to `K`. -/
lemma sArgMin_subset {E : Type*} (K : Set E) (f : E → ℝ) : sArgMin K f ⊆ K := fun _ hx ↦ hx.1

/-- On a nonempty compact set `K`, a continuous-on real function `f` attains its minimum. -/
theorem sArgMin_nonempty_of_isCompact {E : Type*} [TopologicalSpace E] {K : Set E} {f : E → ℝ}
    (hK : IsCompact K) (hne : K.Nonempty) (hf : ContinuousOn f K) :
    (sArgMin K f).Nonempty := hK.exists_isMinOn hne hf

/-- Under `BddBelow (f '' K)`, `x ∈ sArgMin K f` iff `x ∈ K` and `f x = sInf (f '' K)`. -/
theorem mem_sArgMin_iff_eq_sInf {E : Type*} {K : Set E} {f : E → ℝ}
    (hbdd : BddBelow (f '' K)) {x : E} : x ∈ sArgMin K f ↔ x ∈ K ∧ f x = sInf (f '' K) := by
  refine ⟨fun ⟨hx, hmin⟩ ↦ ⟨hx, le_antisymm ?_ (csInf_le hbdd ⟨x, hx, rfl⟩)⟩,
    fun ⟨hx, heq⟩ ↦ ⟨hx, fun y hy ↦ heq.symm ▸ csInf_le hbdd ⟨y, hy, rfl⟩⟩⟩
  exact le_csInf ⟨f x, x, hx, rfl⟩ fun r ⟨y, hy, hry⟩ ↦ hry ▸ hmin y hy

/-- Positive witness on `Fin 2`: `0` minimizes `(i : ℝ)` over `Set.univ : Set (Fin 2)`. -/
theorem exists_mem_sArgMin_fin_two :
    ∃ x : Fin 2, x ∈ sArgMin (Set.univ : Set (Fin 2)) (fun i ↦ (i : ℝ)) :=
  ⟨0, mem_sArgMin_iff.mpr ⟨trivial, fun y _ ↦ by fin_cases y <;> norm_num⟩⟩

/-- Negative witness on `Fin 2`: `1` does not minimize `(i : ℝ)` over `Set.univ : Set (Fin 2)`. -/
theorem exists_not_mem_sArgMin_fin_two :
    ∃ x : Fin 2, x ∉ sArgMin (Set.univ : Set (Fin 2)) (fun i ↦ (i : ℝ)) :=
  ⟨1, fun h ↦ by have hlt := (mem_sArgMin_iff.mp h).2 0 trivial; norm_num at hlt⟩

/-- Sharpness witness on `ℝ`: the open interval `(0, 1)` has no minimizer for `id`. -/
theorem sArgMin_Ioo_id_eq_empty : sArgMin (Set.Ioo (0 : ℝ) 1) id = ∅ := by
  ext x; simp only [mem_sArgMin_iff, Set.mem_Ioo, id_eq, Set.mem_empty_iff_false, iff_false,
    not_and]
  intro hx hmin; linarith [hmin (x / 2) ⟨by linarith, by linarith⟩]
end ArgMin

/-! ### 5. Structured Non-Rectangular Uncertainty Set Classes -/
section StructuredUncertaintySets
variable {S A : Type*}

private lemma isProbDist_sum_mul {ι X : Type*} [Fintype ι] [Fintype X] {u : ι → ℝ}
    {w : ι → X → ℝ} (hu : IsProbDist u) (hw : ∀ i, IsProbDist (w i)) :
    IsProbDist (fun x ↦ ∑ i, u i * w i x) := by
  rw [isProbDist_iff]
  refine ⟨fun x ↦ Finset.sum_nonneg fun i _ ↦ mul_nonneg (hu.nonneg i) ((hw i).nonneg x), ?_⟩
  rw [Finset.sum_comm]; simp only [← Finset.mul_sum, (hw _).sum_eq_one, mul_one, hu.sum_eq_one]

/-- The `r`-rectangular uncertainty set generated by weights `u` and factor sets `W`. -/
def rRectangularSet (r : ℕ) (u : S → A → Fin r → ℝ) (W : Fin r → Set (S → ℝ)) :
    Set (S → A → S → ℝ) := {P | ∃ w ∈ Set.univ.pi W, ∀ s a s', P s a s' = ∑ i, u s a i * w i s'}

/-- Unfolding formula for `ProbabilityTheory.rRectangularSet`. -/
lemma rRectangularSet_def (r : ℕ) (u : S → A → Fin r → ℝ) (W : Fin r → Set (S → ℝ)) :
    rRectangularSet r u W =
      {P | ∃ w ∈ Set.univ.pi W, ∀ s a s', P s a s' = ∑ i, u s a i * w i s'} := rfl

/-- Membership characterization for `ProbabilityTheory.rRectangularSet`. -/
@[simp, grind =] lemma mem_rRectangularSet_iff {r : ℕ} {u : S → A → Fin r → ℝ}
    {W : Fin r → Set (S → ℝ)} {P : S → A → S → ℝ} : P ∈ rRectangularSet r u W ↔
      ∃ w ∈ Set.univ.pi W, ∀ s a s', P s a s' = ∑ i, u s a i * w i s' := Iff.rfl

private lemma rRectangularSet_eq_image (r : ℕ) (u : S → A → Fin r → ℝ) (W : Fin r → Set (S → ℝ)) :
    rRectangularSet r u W =
      (fun (w : Fin r → S → ℝ) s a s' ↦ ∑ i, u s a i * w i s') '' Set.univ.pi W := by
  ext P; simp only [mem_rRectangularSet_iff, Set.mem_image]
  exact ⟨fun ⟨w, hw, hP⟩ ↦ ⟨w, hw, funext fun s ↦ funext fun a ↦ funext fun s' ↦ (hP s a s').symm⟩,
    fun ⟨w, hw, hP⟩ ↦ ⟨w, hw, fun s a s' ↦ hP ▸ rfl⟩⟩

/-- Compactness of `rRectangularSet r u W` when each factor set `W i` is compact. -/
theorem isCompact_rRectangularSet {r : ℕ} (u : S → A → Fin r → ℝ) {W : Fin r → Set (S → ℝ)}
    (hW : ∀ i, IsCompact (W i)) : IsCompact (rRectangularSet r u W) := by
  rw [rRectangularSet_eq_image]; exact (isCompact_univ_pi hW).image (by fun_prop)

/-- An uncertainty set `Ps` is `r`-rectangular if `Ps = rRectangularSet r u W` for `r > 0`,
factor weights `u s a` in the simplex, and factor sets `W i ⊆ probDistSet S`. -/
def IsRRectangular [Fintype S] (Ps : Set (S → A → S → ℝ)) : Prop :=
  ∃ (r : ℕ) (_ : 0 < r) (u : S → A → Fin r → ℝ) (W : Fin r → Set (S → ℝ)),
    (∀ s a, IsProbDist (u s a)) ∧ (∀ i, W i ⊆ probDistSet S) ∧ Ps = rRectangularSet r u W

/-- Characterization of `ProbabilityTheory.IsRRectangular`. -/
@[simp, grind =] lemma isRRectangular_iff [Fintype S] {Ps : Set (S → A → S → ℝ)} :
    IsRRectangular Ps ↔ ∃ (r : ℕ) (_ : 0 < r) (u : S → A → Fin r → ℝ) (W : Fin r → Set (S → ℝ)),
      (∀ s a, IsProbDist (u s a)) ∧ (∀ i, W i ⊆ probDistSet S) ∧
      Ps = rRectangularSet r u W := Iff.rfl

/-- Every `r`-rectangular uncertainty set is an `IsMDPKernelSet`. -/
theorem IsRRectangular.isMDPKernelSet [Fintype S] {Ps : Set (S → A → S → ℝ)}
    (hPs : IsRRectangular Ps) : IsMDPKernelSet Ps := by
  obtain ⟨r, _, u, W, hu, hW, rfl⟩ := hPs; intro P hP
  obtain ⟨w, hw, hPeq⟩ := mem_rRectangularSet_iff.mp hP
  refine isMDPTransitionKernel_iff_forall_isProbDist.mpr fun s a ↦ ?_
  rw [show P s a = fun s' ↦ ∑ i, u s a i * w i s' from funext (hPeq s a)]
  exact isProbDist_sum_mul (hu s a) fun i ↦ mem_probDistSet_iff.mp (hW i (hw i trivial))

/-- The generalized rectangular uncertainty set generated by `W` and statewise `U`. -/
def genRectSet (r : ℕ) (W : Fin r → Set (S → ℝ)) (U : S → Set (A → Fin r → ℝ)) :
    Set (S → A → S → ℝ) :=
  {P | ∃ w ∈ Set.univ.pi W, ∃ u ∈ Set.univ.pi U, ∀ s a s', P s a s' = ∑ i, u s a i * w i s'}

/-- Unfolding formula for `ProbabilityTheory.genRectSet`. -/
lemma genRectSet_def (r : ℕ) (W : Fin r → Set (S → ℝ)) (U : S → Set (A → Fin r → ℝ)) :
    genRectSet r W U = {P | ∃ w ∈ Set.univ.pi W, ∃ u ∈ Set.univ.pi U,
      ∀ s a s', P s a s' = ∑ i, u s a i * w i s'} := rfl

/-- Membership characterization for `ProbabilityTheory.genRectSet`. -/
@[simp, grind =] lemma mem_genRectSet_iff {r : ℕ} {W : Fin r → Set (S → ℝ)}
    {U : S → Set (A → Fin r → ℝ)} {P : S → A → S → ℝ} : P ∈ genRectSet r W U ↔
      ∃ w ∈ Set.univ.pi W, ∃ u ∈ Set.univ.pi U, ∀ s a s', P s a s' = ∑ i, u s a i * w i s' :=
  Iff.rfl

private lemma genRectSet_eq_image (r : ℕ) (W : Fin r → Set (S → ℝ)) (U : S → Set (A → Fin r → ℝ)) :
    genRectSet r W U = (fun (wu : (Fin r → S → ℝ) × (S → A → Fin r → ℝ)) s a s' ↦
      ∑ i, wu.2 s a i * wu.1 i s') '' (Set.univ.pi W ×ˢ Set.univ.pi U) := by
  ext P; simp only [mem_genRectSet_iff, Set.mem_image, Set.mem_prod, Prod.exists]
  exact ⟨fun ⟨w, hw, u, hu, hP⟩ ↦
      ⟨w, u, ⟨hw, hu⟩, funext fun s ↦ funext fun a ↦ funext fun s' ↦ (hP s a s').symm⟩,
    fun ⟨w, u, ⟨hw, hu⟩, hP⟩ ↦ ⟨w, hw, u, hu, fun s a s' ↦ hP ▸ rfl⟩⟩

/-- Compactness of `genRectSet r W U` when all `W i` and `U s` are compact. -/
theorem isCompact_genRectSet {r : ℕ} {W : Fin r → Set (S → ℝ)} {U : S → Set (A → Fin r → ℝ)}
    (hW : ∀ i, IsCompact (W i)) (hU : ∀ s, IsCompact (U s)) : IsCompact (genRectSet r W U) := by
  rw [genRectSet_eq_image]
  exact ((isCompact_univ_pi hW).prod (isCompact_univ_pi hU)).image (by fun_prop)

/-- An uncertainty set `Ps` is generalized rectangular if `Ps = genRectSet r W U` for `r > 0`,
compact factor sets `W i ⊆ probDistSet S`, and compact statewise simplex-valued `U s`. -/
def IsGeneralizedRectangular [Fintype S] (Ps : Set (S → A → S → ℝ)) : Prop :=
  ∃ (r : ℕ) (_ : 0 < r) (W : Fin r → Set (S → ℝ)) (U : S → Set (A → Fin r → ℝ)),
    (∀ i, W i ⊆ probDistSet S ∧ IsCompact (W i)) ∧
    (∀ s, U s ⊆ {v | ∀ a, IsProbDist (v a)} ∧ IsCompact (U s)) ∧ Ps = genRectSet r W U

/-- Characterization of `ProbabilityTheory.IsGeneralizedRectangular`. -/
@[simp, grind =] lemma isGeneralizedRectangular_iff [Fintype S] {Ps : Set (S → A → S → ℝ)} :
    IsGeneralizedRectangular Ps ↔ ∃ (r : ℕ) (_ : 0 < r) (W : Fin r → Set (S → ℝ))
      (U : S → Set (A → Fin r → ℝ)), (∀ i, W i ⊆ probDistSet S ∧ IsCompact (W i)) ∧
      (∀ s, U s ⊆ {v | ∀ a, IsProbDist (v a)} ∧ IsCompact (U s)) ∧ Ps = genRectSet r W U := Iff.rfl

/-- Every generalized rectangular uncertainty set is an `IsMDPKernelSet`. -/
theorem IsGeneralizedRectangular.isMDPKernelSet [Fintype S] {Ps : Set (S → A → S → ℝ)}
    (hPs : IsGeneralizedRectangular Ps) : IsMDPKernelSet Ps := by
  obtain ⟨r, _, W, U, hW, hU, rfl⟩ := hPs; intro P hP
  obtain ⟨w, hw, u, hu, hPeq⟩ := mem_genRectSet_iff.mp hP
  refine isMDPTransitionKernel_iff_forall_isProbDist.mpr fun s a ↦ ?_
  rw [show P s a = fun s' ↦ ∑ i, u s a i * w i s' from funext (hPeq s a)]
  exact isProbDist_sum_mul ((hU s).1 (hu s trivial) a)
    fun i ↦ mem_probDistSet_iff.mp ((hW i).1 (hw i trivial))

/-- Every generalized rectangular uncertainty set is compact. -/
theorem IsGeneralizedRectangular.isCompact [Fintype S] {Ps : Set (S → A → S → ℝ)}
    (hPs : IsGeneralizedRectangular Ps) : IsCompact Ps := by
  obtain ⟨r, _, W, U, hW, hU, rfl⟩ := hPs
  exact isCompact_genRectSet (fun i ↦ (hW i).2) (fun s ↦ (hU s).2)

/-- The `(s + r)`-rectangular uncertainty set splitting states along `S₁`. -/
def sPlusRRectSet (S₁ : Set S) (M : S → Set (A → S → ℝ)) (r : ℕ) (u : S → A → Fin r → ℝ)
    (W : Fin r → Set (S → ℝ)) : Set (S → A → S → ℝ) := {P | (∀ s ∈ S₁, P s ∈ M s) ∧
  ∃ w ∈ Set.univ.pi W, ∀ s ∉ S₁, ∀ a s', P s a s' = ∑ i, u s a i * w i s'}

/-- Unfolding formula for `ProbabilityTheory.sPlusRRectSet`. -/
lemma sPlusRRectSet_def (S₁ : Set S) (M : S → Set (A → S → ℝ)) (r : ℕ) (u : S → A → Fin r → ℝ)
    (W : Fin r → Set (S → ℝ)) : sPlusRRectSet S₁ M r u W = {P | (∀ s ∈ S₁, P s ∈ M s) ∧
      ∃ w ∈ Set.univ.pi W, ∀ s ∉ S₁, ∀ a s', P s a s' = ∑ i, u s a i * w i s'} := rfl

/-- Membership characterization for `ProbabilityTheory.sPlusRRectSet`. -/
@[simp, grind =] lemma mem_sPlusRRectSet_iff {S₁ : Set S} {M : S → Set (A → S → ℝ)} {r : ℕ}
    {u : S → A → Fin r → ℝ} {W : Fin r → Set (S → ℝ)} {P : S → A → S → ℝ} :
    P ∈ sPlusRRectSet S₁ M r u W ↔ (∀ s ∈ S₁, P s ∈ M s) ∧
      ∃ w ∈ Set.univ.pi W, ∀ s ∉ S₁, ∀ a s', P s a s' = ∑ i, u s a i * w i s' := Iff.rfl

/-- An uncertainty set `Ps` is `(s + r)`-rectangular if it equals `sPlusRRectSet S₁ M r u W`
with compact simplex-valued `M s` (`s ∈ S₁`), `u s a` (`s ∉ S₁`), and factor sets `W i`. -/
def IsSPlusRRectangular [Fintype S] (Ps : Set (S → A → S → ℝ)) : Prop :=
  ∃ (S₁ : Set S) (M : S → Set (A → S → ℝ)) (r : ℕ) (_ : 0 < r) (u : S → A → Fin r → ℝ)
    (W : Fin r → Set (S → ℝ)), (∀ s ∈ S₁, M s ⊆ {f | ∀ a, IsProbDist (f a)} ∧ IsCompact (M s)) ∧
    (∀ s ∉ S₁, ∀ a, IsProbDist (u s a)) ∧ (∀ i, W i ⊆ probDistSet S ∧ IsCompact (W i)) ∧
    Ps = sPlusRRectSet S₁ M r u W

/-- Characterization of `ProbabilityTheory.IsSPlusRRectangular`. -/
@[simp, grind =] lemma isSPlusRRectangular_iff [Fintype S] {Ps : Set (S → A → S → ℝ)} :
    IsSPlusRRectangular Ps ↔ ∃ (S₁ : Set S) (M : S → Set (A → S → ℝ)) (r : ℕ) (_ : 0 < r)
      (u : S → A → Fin r → ℝ) (W : Fin r → Set (S → ℝ)),
      (∀ s ∈ S₁, M s ⊆ {f | ∀ a, IsProbDist (f a)} ∧ IsCompact (M s)) ∧
      (∀ s ∉ S₁, ∀ a, IsProbDist (u s a)) ∧ (∀ i, W i ⊆ probDistSet S ∧ IsCompact (W i)) ∧
      Ps = sPlusRRectSet S₁ M r u W := Iff.rfl

/-- Every `(s + r)`-rectangular uncertainty set is an `IsMDPKernelSet`. -/
theorem IsSPlusRRectangular.isMDPKernelSet [Fintype S] {Ps : Set (S → A → S → ℝ)}
    (hPs : IsSPlusRRectangular Ps) : IsMDPKernelSet Ps := by
  obtain ⟨S₁, M, r, _, u, W, hM, hu, hW, rfl⟩ := hPs; intro P hP
  obtain ⟨hP1, w, hw, hP2⟩ := mem_sPlusRRectSet_iff.mp hP
  refine isMDPTransitionKernel_iff_forall_isProbDist.mpr fun s a ↦ ?_
  by_cases hs : s ∈ S₁
  · exact (hM s hs).1 (hP1 s hs) a
  · rw [show P s a = fun s' ↦ ∑ i, u s a i * w i s' from funext (hP2 s hs a)]
    exact isProbDist_sum_mul (hu s hs a) fun i ↦ mem_probDistSet_iff.mp ((hW i).1 (hw i trivial))

/-- Every `(s + r)`-rectangular uncertainty set is compact. -/
theorem IsSPlusRRectangular.isCompact [Fintype S] {Ps : Set (S → A → S → ℝ)}
    (hPs : IsSPlusRRectangular Ps) : IsCompact Ps := by
  classical
  obtain ⟨S₁, M, r, _, u, W, hM, _, hW, rfl⟩ := hPs
  let M' : S → Set (A → S → ℝ) := fun s ↦ if s ∈ S₁ then M s else {0}
  let Φ : (S → A → S → ℝ) × (Fin r → S → ℝ) → (S → A → S → ℝ) :=
    fun pw s ↦ if s ∈ S₁ then pw.1 s else fun a s' ↦ ∑ i, u s a i * pw.2 i s'
  have himg : sPlusRRectSet S₁ M r u W = Φ '' (Set.univ.pi M' ×ˢ Set.univ.pi W) := by
    ext P; simp only [mem_sPlusRRectSet_iff, Set.mem_image, Set.mem_prod, Set.mem_univ_pi,
      Prod.exists]
    refine ⟨fun ⟨hP1, w, hw, hP2⟩ ↦ ⟨fun s ↦ if s ∈ S₁ then P s else 0, w,
        ⟨fun s ↦ by by_cases hs : s ∈ S₁ <;> simp [M', hs, hP1], hw⟩,
        by ext s a s'; by_cases hs : s ∈ S₁ <;> simp [Φ, hs, hP2]⟩,
      fun ⟨Q, w, ⟨hQ, hw⟩, hP⟩ ↦ ⟨fun s hs ↦ ?_, w, hw, fun s hs a s' ↦ ?_⟩⟩
    · simpa [← hP, Φ, M', hs] using hQ s
    · simp [← hP, Φ, hs]
  rw [himg]
  refine ((isCompact_univ_pi fun s ↦ ?_).prod (isCompact_univ_pi fun i ↦ (hW i).2)).image ?_
  · by_cases hs : s ∈ S₁
    · simpa [M', hs] using (hM s hs).2
    · simp [M', hs]
  · refine continuous_pi fun s ↦ ?_; by_cases hs : s ∈ S₁
    · simp only [Φ, hs, ↓reduceIte]; exact (continuous_apply s).comp continuous_fst
    · simp only [Φ, hs, ↓reduceIte]; fun_prop

/-- An uncertainty set `Ps` is generalized `r`-rectangular if it is generalized rectangular with
each `U s` factoring as `Set.univ.pi Usa` of compact simplex subsets. -/
def IsGeneralizedRRectangular [Fintype S] (Ps : Set (S → A → S → ℝ)) : Prop :=
  ∃ (r : ℕ) (_ : 0 < r) (W : Fin r → Set (S → ℝ)) (U : S → Set (A → Fin r → ℝ)),
    (∀ i, W i ⊆ probDistSet S ∧ IsCompact (W i)) ∧ (∀ s, ∃ Usa : A → Set (Fin r → ℝ),
      (∀ a, Usa a ⊆ probDistSet (Fin r) ∧ IsCompact (Usa a)) ∧ U s = Set.univ.pi Usa) ∧
    Ps = genRectSet r W U

/-- Characterization of `ProbabilityTheory.IsGeneralizedRRectangular`. -/
@[simp, grind =] lemma isGeneralizedRRectangular_iff [Fintype S] {Ps : Set (S → A → S → ℝ)} :
    IsGeneralizedRRectangular Ps ↔ ∃ (r : ℕ) (_ : 0 < r) (W : Fin r → Set (S → ℝ))
      (U : S → Set (A → Fin r → ℝ)), (∀ i, W i ⊆ probDistSet S ∧ IsCompact (W i)) ∧
      (∀ s, ∃ Usa : A → Set (Fin r → ℝ),
        (∀ a, Usa a ⊆ probDistSet (Fin r) ∧ IsCompact (Usa a)) ∧ U s = Set.univ.pi Usa) ∧
      Ps = genRectSet r W U := Iff.rfl

/-- Every generalized `r`-rectangular uncertainty set is generalized rectangular. -/
theorem IsGeneralizedRRectangular.isGeneralizedRectangular [Fintype S]
    {Ps : Set (S → A → S → ℝ)} (hPs : IsGeneralizedRRectangular Ps) :
    IsGeneralizedRectangular Ps := by
  obtain ⟨r, hr, W, U, hW, hU, rfl⟩ := hPs; refine ⟨r, hr, W, U, hW, fun s ↦ ?_, rfl⟩
  obtain ⟨Usa, hUsa, hUs⟩ := hU s; rw [hUs]
  exact ⟨fun v hv a ↦ mem_probDistSet_iff.mp ((hUsa a).1 (hv a trivial)),
    isCompact_univ_pi fun a ↦ (hUsa a).2⟩

/-- Every generalized `r`-rectangular uncertainty set is an `IsMDPKernelSet`. -/
theorem IsGeneralizedRRectangular.isMDPKernelSet [Fintype S] {Ps : Set (S → A → S → ℝ)}
    (hPs : IsGeneralizedRRectangular Ps) :
    IsMDPKernelSet Ps := hPs.isGeneralizedRectangular.isMDPKernelSet

/-- Every generalized `r`-rectangular uncertainty set is compact. -/
theorem IsGeneralizedRRectangular.isCompact [Fintype S] {Ps : Set (S → A → S → ℝ)}
    (hPs : IsGeneralizedRRectangular Ps) : IsCompact Ps := hPs.isGeneralizedRectangular.isCompact

/-- Any `r`-rectangular set with compact factor sets `W i` is generalized `r`-rectangular. -/
theorem isGeneralizedRRectangular_rRectangularSet [Fintype S] {r : ℕ} (hr : 0 < r)
    {u : S → A → Fin r → ℝ} {W : Fin r → Set (S → ℝ)} (hu : ∀ s a, IsProbDist (u s a))
    (hW : ∀ i, W i ⊆ probDistSet S ∧ IsCompact (W i)) :
    IsGeneralizedRRectangular (rRectangularSet r u W) := by
  refine ⟨r, hr, W, fun s ↦ {u s}, hW, fun s ↦ ⟨fun a ↦ {u s a}, fun a ↦
    ⟨Set.singleton_subset_iff.mpr (mem_probDistSet_iff.mpr (hu s a)), isCompact_singleton⟩,
    by ext v; simp [funext_iff]⟩, ?_⟩
  ext P; simp only [mem_rRectangularSet_iff, mem_genRectSet_iff, Set.mem_univ_pi,
    Set.mem_singleton_iff]
  exact ⟨fun ⟨w, hw, hP⟩ ↦ ⟨w, hw, u, fun _ ↦ rfl, hP⟩,
    fun ⟨w, hw, u', hu', hP⟩ ↦ ⟨w, hw, fun s a s' ↦ (hP s a s').trans (by rw [hu' s])⟩⟩

/-- Positive witness on `Fin 2`: the shared-simplex uncertainty set is `r`-rectangular. -/
theorem exists_isRRectangular_fin_two : ∃ Ps : Set (Fin 2 → Fin 2 → Fin 2 → ℝ), IsRRectangular Ps :=
  ⟨rRectangularSet 1 (fun _ _ _ ↦ 1) (fun _ ↦ probDistSet (Fin 2)), 1, Nat.one_pos,
    fun _ _ _ ↦ 1, fun _ ↦ probDistSet (Fin 2), fun _ _ ↦ isProbDist_const_one,
    fun _ ↦ Set.Subset.rfl, rfl⟩

/-- Positive witness on `Fin 2`: the shared-simplex set is generalized `r`-rectangular. -/
theorem exists_isGeneralizedRRectangular_fin_two :
    ∃ Ps : Set (Fin 2 → Fin 2 → Fin 2 → ℝ), IsGeneralizedRRectangular Ps :=
  ⟨rRectangularSet 1 (fun _ _ _ ↦ 1) (fun _ ↦ probDistSet (Fin 2)),
    isGeneralizedRRectangular_rRectangularSet Nat.one_pos (fun _ _ ↦ isProbDist_const_one)
      fun _ ↦ ⟨Set.Subset.rfl, isCompact_probDistSet (Fin 2)⟩⟩

/-- Positive witness on `Fin 2`: the shared-simplex set is generalized rectangular. -/
theorem exists_isGeneralizedRectangular_fin_two :
    ∃ Ps : Set (Fin 2 → Fin 2 → Fin 2 → ℝ), IsGeneralizedRectangular Ps :=
  let ⟨Ps, hPs⟩ := exists_isGeneralizedRRectangular_fin_two; ⟨Ps, hPs.isGeneralizedRectangular⟩

/-- Positive witness on `Fin 2`: the shared-simplex set is `(s + r)`-rectangular. -/
theorem exists_isSPlusRRectangular_fin_two :
    ∃ Ps : Set (Fin 2 → Fin 2 → Fin 2 → ℝ), IsSPlusRRectangular Ps :=
  ⟨sPlusRRectSet ∅ (fun _ ↦ ∅) 1 (fun _ _ _ ↦ 1) (fun _ ↦ probDistSet (Fin 2)), ∅, fun _ ↦ ∅, 1,
    Nat.one_pos, fun _ _ _ ↦ 1, fun _ ↦ probDistSet (Fin 2), fun _ hs ↦ False.elim hs,
    fun _ _ _ ↦ isProbDist_const_one, fun _ ↦ ⟨Set.Subset.rfl, isCompact_probDistSet (Fin 2)⟩,
    rfl⟩

private lemma not_isMDPKernelSet_singleton_zero_fin_two :
    ¬ IsMDPKernelSet ({(0 : Fin 2 → Fin 2 → Fin 2 → ℝ)} : Set (Fin 2 → Fin 2 → Fin 2 → ℝ)) := by
  intro h; have hsum := h.sum_eq_one (P := 0) rfl 0 0; simp at hsum

/-- Negative witness on `Fin 2`: `{0}` is not `r`-rectangular. -/
theorem exists_not_isRRectangular_fin_two :
    ∃ Ps : Set (Fin 2 → Fin 2 → Fin 2 → ℝ), ¬ IsRRectangular Ps :=
  ⟨{0}, fun h ↦ not_isMDPKernelSet_singleton_zero_fin_two h.isMDPKernelSet⟩

/-- Negative witness on `Fin 2`: `{0}` is not generalized rectangular. -/
theorem exists_not_isGeneralizedRectangular_fin_two :
    ∃ Ps : Set (Fin 2 → Fin 2 → Fin 2 → ℝ), ¬ IsGeneralizedRectangular Ps :=
  ⟨{0}, fun h ↦ not_isMDPKernelSet_singleton_zero_fin_two h.isMDPKernelSet⟩

/-- Negative witness on `Fin 2`: `{0}` is not `(s + r)`-rectangular. -/
theorem exists_not_isSPlusRRectangular_fin_two :
    ∃ Ps : Set (Fin 2 → Fin 2 → Fin 2 → ℝ), ¬ IsSPlusRRectangular Ps :=
  ⟨{0}, fun h ↦ not_isMDPKernelSet_singleton_zero_fin_two h.isMDPKernelSet⟩

/-- Negative witness on `Fin 2`: `{0}` is not generalized `r`-rectangular. -/
theorem exists_not_isGeneralizedRRectangular_fin_two :
    ∃ Ps : Set (Fin 2 → Fin 2 → Fin 2 → ℝ), ¬ IsGeneralizedRRectangular Ps :=
  ⟨{0}, fun h ↦ not_isMDPKernelSet_singleton_zero_fin_two h.isMDPKernelSet⟩
end StructuredUncertaintySets
end ProbabilityTheory
