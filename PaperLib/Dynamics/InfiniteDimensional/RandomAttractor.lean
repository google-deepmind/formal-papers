module

public import PaperLib.Dynamics.InfiniteDimensional.PullbackAttractor
public import PaperLib.Dynamics.InfiniteDimensional.RandomDynamicalSystem
public import Mathlib.Analysis.Normed.Lp.lpSpace

import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Pullback Absorption, Global Random Attractors, and Asymptotic Nullity

This module develops pullback absorption, global random attractors over the universe of tempered
random sets, Crauel uniqueness, random pullback omega-limit sets, Bates–Lisei–Lu existence under
pullback asymptotic compactness, and Han–Shen–Zhou existence on two-sided square-summable lattice
spaces under random asymptotic nullity, proved strictly under standard Lean axioms:

1. **Pullback attraction and absorption**: `Dynamics.Random.PullbackAttractsRandom`,
   `Dynamics.Random.pullbackAttractsRandom_iff_tendsto_hausdorffSemidist`, closure stability of
   norm radii and tempered random sets, and `Dynamics.Random.IsPullbackAbsorbing`.
2. **Global random attractors and Crauel uniqueness**: `Dynamics.Random.IsGlobalRandomAttractor`,
   `Dynamics.Random.IsStrictGlobalRandomAttractor`, and
   `Dynamics.Random.IsGlobalRandomAttractor.ae_eq`.
3. **Random pullback omega-limit set and Bates–Lisei–Lu theorem**:
   `Dynamics.Random.randomOmegaLimit`, `Dynamics.Random.IsPullbackAsymptoticallyCompactAt`,
   `Dynamics.Random.isCompactRandomSet_randomOmegaLimit`,
   `Dynamics.Random.isStrictGlobalRandomAttractor_randomOmegaLimit`, and
   `Dynamics.Random.exists_isGlobalRandomAttractor_of_asymptoticallyCompact`.
4. **Random asymptotic nullity and Han–Shen–Zhou lattice theorem**:
   `Dynamics.Random.IsRandomAsymptoticallyNullAt`, `Dynamics.Random.IsRandomAsymptoticallyNull`,
   `Dynamics.Random.isStrictGlobalRandomAttractor_randomOmegaLimit_lp`, and
   `Dynamics.Random.exists_isGlobalRandomAttractor_lp_of_asymptoticallyNull`.
5. **Non-vacuity and sharpness witnesses**: absorbing, attracting, and asymptotically null
   witnesses for `expContractionRDS γ` (`0 < γ`), and non-existence for `expContractionRDS 0`.

## Main declarations

- `Dynamics.Random.PullbackAttractsRandom`, `Dynamics.Random.IsPullbackAbsorbing`.
- `Dynamics.Random.IsGlobalRandomAttractor`, `Dynamics.Random.IsStrictGlobalRandomAttractor`,
  `Dynamics.Random.IsGlobalRandomAttractor.ae_eq`.
- `Dynamics.Random.randomOmegaLimit`, `Dynamics.Random.IsPullbackAsymptoticallyCompactAt`,
  `Dynamics.Random.isStrictGlobalRandomAttractor_randomOmegaLimit`,
  `Dynamics.Random.exists_isGlobalRandomAttractor_of_asymptoticallyCompact`.
- `Dynamics.Random.IsRandomAsymptoticallyNullAt`, `Dynamics.Random.IsRandomAsymptoticallyNull`,
  `Dynamics.Random.isStrictGlobalRandomAttractor_randomOmegaLimit_lp`,
  `Dynamics.Random.exists_isGlobalRandomAttractor_lp_of_asymptoticallyNull`.

## References

* Anhui Gu, Yangrong Li, Jia Li, *A random attractor for stochastic porous media equations on
  infinite lattices*, arXiv:1409.5938 (2014) (source licensed under CC BY 3.0).
-/

public section

namespace Dynamics.Random

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### 1. Pullback absorption and pullback attraction -/

section PseudoMetricAttraction

variable {Ω H : Type*} [MeasurableSpace Ω] [PseudoMetricSpace H]

/-- `A : Ω → Set H` **pullback attracts** `B : Ω → Set H` `μ`-almost everywhere under `(θ, φ)` if
`Metric.hausdorffESemidist (φ t.toNNReal (θ (-t) ω) '' B (θ (-t) ω)) (A ω) → 0` a.e. -/
def PullbackAttractsRandom (θ : ℝ → Ω → Ω) (μ : Measure Ω) (φ : ℝ≥0 → Ω → H → H)
    (A B : Ω → Set H) : Prop :=
  ∀ᵐ ω ∂μ, Tendsto
    (fun t : ℝ ↦ Metric.hausdorffESemidist (φ t.toNNReal (θ (-t) ω) '' B (θ (-t) ω)) (A ω))
    atTop (𝓝 0)

lemma pullbackAttractsRandom_def (θ : ℝ → Ω → Ω) (μ : Measure Ω) (φ : ℝ≥0 → Ω → H → H) :
    PullbackAttractsRandom (H := H) θ μ φ = fun A B ↦ ∀ᵐ ω ∂μ, Tendsto
      (fun t : ℝ ↦ Metric.hausdorffESemidist (φ t.toNNReal (θ (-t) ω) '' B (θ (-t) ω)) (A ω))
      atTop (𝓝 0) := by rfl

lemma pullbackAttractsRandom_iff {θ : ℝ → Ω → Ω} {μ : Measure Ω} {φ : ℝ≥0 → Ω → H → H}
    {A B : Ω → Set H} : PullbackAttractsRandom θ μ φ A B ↔ ∀ᵐ ω ∂μ, Tendsto
      (fun t : ℝ ↦ Metric.hausdorffESemidist (φ t.toNNReal (θ (-t) ω) '' B (θ (-t) ω)) (A ω))
      atTop (𝓝 0) := Iff.rfl

/-- Every family `A` pullback attracts the constant empty family. -/
lemma pullbackAttractsRandom_empty (θ : ℝ → Ω → Ω) (μ : Measure Ω) (φ : ℝ≥0 → Ω → H → H)
    (A : Ω → Set H) : PullbackAttractsRandom θ μ φ A (fun _ ↦ ∅) := by
  simp [pullbackAttractsRandom_iff]

/-- Monotonicity of `PullbackAttractsRandom` in the target `A` up to `μ`-null sets. -/
lemma PullbackAttractsRandom.mono_left {θ : ℝ → Ω → Ω} {μ : Measure Ω} {φ : ℝ≥0 → Ω → H → H}
    {A₁ A₂ B : Ω → Set H} (h : PullbackAttractsRandom θ μ φ A₁ B)
    (hsub : ∀ᵐ ω ∂μ, A₁ ω ⊆ A₂ ω) : PullbackAttractsRandom θ μ φ A₂ B := by
  rw [pullbackAttractsRandom_iff] at h ⊢; filter_upwards [h, hsub] with ω hω hsubω
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hω
    (fun _ ↦ zero_le) fun _ ↦ Metric.hausdorffESemidist_anti_right hsubω

/-- Antitonicity of `PullbackAttractsRandom` in the attracted family `B`. -/
lemma PullbackAttractsRandom.mono_right {θ : ℝ → Ω → Ω} {μ : Measure Ω} {φ : ℝ≥0 → Ω → H → H}
    {A B₁ B₂ : Ω → Set H} (h : PullbackAttractsRandom θ μ φ A B₂) (hsub : ∀ ω, B₁ ω ⊆ B₂ ω) :
    PullbackAttractsRandom θ μ φ A B₁ := by
  rw [pullbackAttractsRandom_iff] at h ⊢; filter_upwards [h] with ω hω
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hω
    (fun _ ↦ zero_le) fun _ ↦ Metric.hausdorffESemidist_mono_left (image_mono (hsub _))

/-- Congruence of `PullbackAttractsRandom` under almost-everywhere equality of target families. -/
lemma PullbackAttractsRandom.congr_left {θ : ℝ → Ω → Ω} {μ : Measure Ω} {φ : ℝ≥0 → Ω → H → H}
    {A₁ A₂ B : Ω → Set H} (h : PullbackAttractsRandom θ μ φ A₁ B) (heq : A₁ =ᵐ[μ] A₂) :
    PullbackAttractsRandom θ μ φ A₂ B := h.mono_left (heq.mono fun _ hω ↦ hω.subset)

/-- From `PullbackAttractsRandom`, the finite real Hausdorff semidistance tends to `0` a.e. -/
lemma PullbackAttractsRandom.tendsto_hausdorffSemidist {θ : ℝ → Ω → Ω} {μ : Measure Ω}
    {φ : ℝ≥0 → Ω → H → H} {A B : Ω → Set H} (h : PullbackAttractsRandom θ μ φ A B) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun t : ℝ ↦ Metric.hausdorffSemidist (φ t.toNNReal (θ (-t) ω) '' B (θ (-t) ω)) (A ω))
      atTop (𝓝 0) := by
  filter_upwards [pullbackAttractsRandom_iff.mp h] with ω hω
  have h_toReal : Tendsto (fun t : ℝ ↦
      (Metric.hausdorffESemidist (φ t.toNNReal (θ (-t) ω) '' B (θ (-t) ω)) (A ω)).toReal)
      atTop (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hω
  exact h_toReal.congr fun _ ↦ Metric.toReal_hausdorffESemidist _ _

/-- Equivalence between `PullbackAttractsRandom` and convergence of `Metric.hausdorffSemidist`
when pullback images are eventually bounded and target fibers are nonempty `μ`-a.e. -/
theorem pullbackAttractsRandom_iff_tendsto_hausdorffSemidist {θ : ℝ → Ω → Ω} {μ : Measure Ω}
    {φ : ℝ≥0 → Ω → H → H} {A B : Ω → Set H} (hA_ne : ∀ᵐ ω ∂μ, (A ω).Nonempty)
    (hbdd : ∀ᵐ ω ∂μ, ∀ᶠ t : ℝ in atTop,
      Bornology.IsBounded (φ t.toNNReal (θ (-t) ω) '' B (θ (-t) ω))) :
    PullbackAttractsRandom θ μ φ A B ↔ ∀ᵐ ω ∂μ, Tendsto
      (fun t : ℝ ↦ Metric.hausdorffSemidist (φ t.toNNReal (θ (-t) ω) '' B (θ (-t) ω)) (A ω))
      atTop (𝓝 0) := by
  refine ⟨fun h ↦ h.tendsto_hausdorffSemidist, fun h ↦ pullbackAttractsRandom_iff.mpr ?_⟩
  filter_upwards [h, hA_ne, hbdd] with ω hω hne hbddω
  have h_eq : (fun t : ℝ ↦
      ENNReal.ofReal (Metric.hausdorffSemidist (φ t.toNNReal (θ (-t) ω) '' B (θ (-t) ω)) (A ω)))
      =ᶠ[atTop] fun t : ℝ ↦
      Metric.hausdorffESemidist (φ t.toNNReal (θ (-t) ω) '' B (θ (-t) ω)) (A ω) := by
    filter_upwards [hbddω] with _ ht using Metric.ofReal_hausdorffSemidist ht hne
  exact (ENNReal.ofReal_zero ▸ (ENNReal.continuous_ofReal.tendsto 0).comp hω).congr' h_eq

/-- Pullback attraction of frequently nonempty backward fibers forces `A ω` nonempty `μ`-a.e. -/
lemma PullbackAttractsRandom.ae_nonempty {θ : ℝ → Ω → Ω} {μ : Measure Ω} {φ : ℝ≥0 → Ω → H → H}
    {A B : Ω → Set H} (h : PullbackAttractsRandom θ μ φ A B)
    (hB : ∀ᵐ ω ∂μ, ∃ᶠ t : ℝ in atTop, (B (θ (-t) ω)).Nonempty) : ∀ᵐ ω ∂μ, (A ω).Nonempty := by
  filter_upwards [pullbackAttractsRandom_iff.mp h, hB] with ω hω hBω
  by_contra hA_emp; rw [Set.not_nonempty_iff_eq_empty] at hA_emp
  rcases (hBω.and_eventually (ENNReal.tendsto_nhds_zero.mp hω 1 one_pos)).exists with
    ⟨t, hBt, hle⟩
  rw [hA_emp, Metric.hausdorffESemidist_empty_right (hBt.image _)] at hle
  exact ENNReal.top_ne_one (top_unique hle).symm

end PseudoMetricAttraction

section NormedAbsorption

variable {Ω H : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup H]

@[simp, grind =]
lemma setNormRadius_closure (s : Set H) : setNormRadius (closure s) = setNormRadius s := by
  refine le_antisymm (setNormRadius_le_iff.mpr fun x hx ↦ ?_) (setNormRadius_mono subset_closure)
  by_contra hlt; push Not at hlt
  rcases Metric.isOpen_iff.mp (isOpen_lt continuous_const continuous_eNorm) x hlt with ⟨ε, hε, hb⟩
  rcases Metric.mem_closure_iff.mp hx ε hε with ⟨z, hzs, hxz⟩
  exact not_le_of_gt (hb (Metric.mem_ball'.mpr hxz)) (enorm_le_setNormRadius hzs)

@[simp, grind =]
lemma realSetNormRadius_closure (s : Set H) :
    realSetNormRadius (closure s) = realSetNormRadius s := by
  rw [realSetNormRadius_def, setNormRadius_closure, ← realSetNormRadius_def]

/-- Pointwise closure preserves `Dynamics.Random.IsTemperedRandomSet`. -/
lemma IsTemperedRandomSet.closure {θ : ℝ → Ω → Ω} {μ : Measure Ω} {B : Ω → Set H}
    (hB : IsTemperedRandomSet θ μ B) : IsTemperedRandomSet θ μ (fun ω ↦ closure (B ω)) := by
  rcases isBoundedRandomSet_iff.mp hB.isBoundedRandomSet with ⟨x₀, r, hr_meas, hr_pos, hr_sub⟩
  refine isTemperedRandomSet_iff.mpr ⟨isRandomSet_closure.mpr hB.isRandomSet,
    isBoundedRandomSet_iff.mpr ⟨x₀, r, hr_meas, hr_pos,
      fun ω ↦ closure_minimal (hr_sub ω) Metric.isClosed_closedBall⟩, ?_⟩
  simpa only [realSetNormRadius_closure] using hB.ae_tempered

/-- `K : Ω → Set H` is **pullback absorbing** in the universe of tempered random sets if `K` is
tempered and absorbs `φ t.toNNReal (θ (-t) ω) '' B (θ (-t) ω)` for large `t` `μ`-a.e. for every
tempered random set `B`. -/
def IsPullbackAbsorbing (θ : ℝ → Ω → Ω) (μ : Measure Ω) (φ : ℝ≥0 → Ω → H → H)
    (K : Ω → Set H) : Prop :=
  IsTemperedRandomSet θ μ K ∧ ∀ B : Ω → Set H, IsTemperedRandomSet θ μ B →
    ∀ᵐ ω ∂μ, ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, t₀ ≤ t →
      φ t.toNNReal (θ (-t) ω) '' B (θ (-t) ω) ⊆ K ω

lemma isPullbackAbsorbing_def (θ : ℝ → Ω → Ω) (μ : Measure Ω) (φ : ℝ≥0 → Ω → H → H) :
    IsPullbackAbsorbing (H := H) θ μ φ = fun K ↦ IsTemperedRandomSet θ μ K ∧
      ∀ B : Ω → Set H, IsTemperedRandomSet θ μ B → ∀ᵐ ω ∂μ, ∃ t₀ : ℝ, 0 < t₀ ∧
        ∀ t : ℝ, t₀ ≤ t → φ t.toNNReal (θ (-t) ω) '' B (θ (-t) ω) ⊆ K ω := by rfl

lemma isPullbackAbsorbing_iff {θ : ℝ → Ω → Ω} {μ : Measure Ω} {φ : ℝ≥0 → Ω → H → H}
    {K : Ω → Set H} : IsPullbackAbsorbing θ μ φ K ↔ IsTemperedRandomSet θ μ K ∧
      ∀ B : Ω → Set H, IsTemperedRandomSet θ μ B → ∀ᵐ ω ∂μ, ∃ t₀ : ℝ, 0 < t₀ ∧
        ∀ t : ℝ, t₀ ≤ t → φ t.toNNReal (θ (-t) ω) '' B (θ (-t) ω) ⊆ K ω := Iff.rfl

lemma IsPullbackAbsorbing.isTemperedRandomSet {θ : ℝ → Ω → Ω} {μ : Measure Ω}
    {φ : ℝ≥0 → Ω → H → H} {K : Ω → Set H} (hK : IsPullbackAbsorbing θ μ φ K) :
    IsTemperedRandomSet θ μ K := (isPullbackAbsorbing_iff.mp hK).1

lemma IsPullbackAbsorbing.ae_absorbs {θ : ℝ → Ω → Ω} {μ : Measure Ω}
    {φ : ℝ≥0 → Ω → H → H} {K B : Ω → Set H} (hK : IsPullbackAbsorbing θ μ φ K)
    (hB : IsTemperedRandomSet θ μ B) : ∀ᵐ ω ∂μ, ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, t₀ ≤ t →
      φ t.toNNReal (θ (-t) ω) '' B (θ (-t) ω) ⊆ K ω := (isPullbackAbsorbing_iff.mp hK).2 B hB

/-- Pointwise closure preserves `Dynamics.Random.IsPullbackAbsorbing`. -/
lemma IsPullbackAbsorbing.closure {θ : ℝ → Ω → Ω} {μ : Measure Ω}
    {φ : ℝ≥0 → Ω → H → H} {K : Ω → Set H} (hK : IsPullbackAbsorbing θ μ φ K) :
    IsPullbackAbsorbing θ μ φ (fun ω ↦ closure (K ω)) := by
  refine isPullbackAbsorbing_iff.mpr ⟨hK.isTemperedRandomSet.closure, fun B hB ↦ ?_⟩
  filter_upwards [hK.ae_absorbs hB] with ω ⟨t₀, ht₀, habs⟩
  exact ⟨t₀, ht₀, fun t ht ↦ (habs t ht).trans subset_closure⟩

/-- Almost-everywhere nonemptiness of any pullback absorbing set. -/
lemma IsPullbackAbsorbing.ae_nonempty {θ : ℝ → Ω → Ω} {μ : Measure Ω}
    {φ : ℝ≥0 → Ω → H → H} {K : Ω → Set H} (hK : IsPullbackAbsorbing θ μ φ K) :
    ∀ᵐ ω ∂μ, (K ω).Nonempty := by
  have h0 := isTemperedRandomSet_const_of_isBounded θ μ
    (Bornology.isBounded_singleton (x := (0 : H)))
  filter_upwards [hK.ae_absorbs h0] with ω ⟨t₀, _, ht₀⟩
  exact ⟨φ t₀.toNNReal (θ (-t₀) ω) 0, ht₀ t₀ le_rfl ⟨0, rfl, rfl⟩⟩

/-! ### 2. Global random attractors and Crauel uniqueness -/

/-- `A : Ω → Set H` is a **global random attractor** for `(θ, μ, φ)` if `A` is an a.e. compact
random set, cocycle invariant `μ`-a.e., and pullback attracts all tempered random sets. -/
def IsGlobalRandomAttractor (θ : ℝ → Ω → Ω) (μ : Measure Ω) (φ : ℝ≥0 → Ω → H → H)
    (A : Ω → Set H) : Prop :=
  IsAECompactRandomSet A μ ∧ (∀ᵐ ω ∂μ, ∀ t : ℝ≥0, φ t ω '' A ω = A (θ (t : ℝ) ω)) ∧
    ∀ B : Ω → Set H, IsTemperedRandomSet θ μ B → PullbackAttractsRandom θ μ φ A B

lemma isGlobalRandomAttractor_def (θ : ℝ → Ω → Ω) (μ : Measure Ω) (φ : ℝ≥0 → Ω → H → H) :
    IsGlobalRandomAttractor (H := H) θ μ φ = fun A ↦ IsAECompactRandomSet A μ ∧
      (∀ᵐ ω ∂μ, ∀ t : ℝ≥0, φ t ω '' A ω = A (θ (t : ℝ) ω)) ∧
      ∀ B : Ω → Set H, IsTemperedRandomSet θ μ B → PullbackAttractsRandom θ μ φ A B := by rfl

lemma isGlobalRandomAttractor_iff {θ : ℝ → Ω → Ω} {μ : Measure Ω} {φ : ℝ≥0 → Ω → H → H}
    {A : Ω → Set H} : IsGlobalRandomAttractor θ μ φ A ↔ IsAECompactRandomSet A μ ∧
      (∀ᵐ ω ∂μ, ∀ t : ℝ≥0, φ t ω '' A ω = A (θ (t : ℝ) ω)) ∧
      ∀ B : Ω → Set H, IsTemperedRandomSet θ μ B → PullbackAttractsRandom θ μ φ A B := Iff.rfl

lemma IsGlobalRandomAttractor.isAECompactRandomSet {θ : ℝ → Ω → Ω} {μ : Measure Ω}
    {φ : ℝ≥0 → Ω → H → H} {A : Ω → Set H} (hA : IsGlobalRandomAttractor θ μ φ A) :
    IsAECompactRandomSet A μ := (isGlobalRandomAttractor_iff.mp hA).1

lemma IsGlobalRandomAttractor.isRandomSet {θ : ℝ → Ω → Ω} {μ : Measure Ω}
    {φ : ℝ≥0 → Ω → H → H} {A : Ω → Set H} (hA : IsGlobalRandomAttractor θ μ φ A) :
    IsRandomSet A := hA.isAECompactRandomSet.isRandomSet

lemma IsGlobalRandomAttractor.ae_invariant {θ : ℝ → Ω → Ω} {μ : Measure Ω}
    {φ : ℝ≥0 → Ω → H → H} {A : Ω → Set H} (hA : IsGlobalRandomAttractor θ μ φ A) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, φ t ω '' A ω = A (θ (t : ℝ) ω) := (isGlobalRandomAttractor_iff.mp hA).2.1

lemma IsGlobalRandomAttractor.pullbackAttracts {θ : ℝ → Ω → Ω} {μ : Measure Ω}
    {φ : ℝ≥0 → Ω → H → H} {A B : Ω → Set H} (hA : IsGlobalRandomAttractor θ μ φ A)
    (hB : IsTemperedRandomSet θ μ B) : PullbackAttractsRandom θ μ φ A B :=
  (isGlobalRandomAttractor_iff.mp hA).2.2 B hB

/-- Almost-everywhere nonemptiness of a global random attractor. -/
lemma IsGlobalRandomAttractor.ae_nonempty {θ : ℝ → Ω → Ω} {μ : Measure Ω}
    {φ : ℝ≥0 → Ω → H → H} {A : Ω → Set H} (hA : IsGlobalRandomAttractor θ μ φ A) :
    ∀ᵐ ω ∂μ, (A ω).Nonempty := by
  have h0 := isTemperedRandomSet_const_of_isBounded θ μ
    (Bornology.isBounded_singleton (x := (0 : H)))
  exact (hA.pullbackAttracts h0).ae_nonempty
    (Eventually.of_forall fun _ ↦ Frequently.of_forall fun _ ↦ ⟨0, rfl⟩)

/-- `A : Ω → Set H` is a **strict global random attractor** if `A` is a compact random set
everywhere, cocycle invariant everywhere, and pullback attracts all tempered random sets. -/
def IsStrictGlobalRandomAttractor (θ : ℝ → Ω → Ω) (μ : Measure Ω) (φ : ℝ≥0 → Ω → H → H)
    (A : Ω → Set H) : Prop :=
  IsCompactRandomSet A ∧ (∀ (t : ℝ≥0) (ω : Ω), φ t ω '' A ω = A (θ (t : ℝ) ω)) ∧
    ∀ B : Ω → Set H, IsTemperedRandomSet θ μ B → PullbackAttractsRandom θ μ φ A B

lemma isStrictGlobalRandomAttractor_def (θ : ℝ → Ω → Ω) (μ : Measure Ω) (φ : ℝ≥0 → Ω → H → H) :
    IsStrictGlobalRandomAttractor (H := H) θ μ φ = fun A ↦ IsCompactRandomSet A ∧
      (∀ (t : ℝ≥0) (ω : Ω), φ t ω '' A ω = A (θ (t : ℝ) ω)) ∧
      ∀ B : Ω → Set H, IsTemperedRandomSet θ μ B → PullbackAttractsRandom θ μ φ A B := by rfl

lemma isStrictGlobalRandomAttractor_iff {θ : ℝ → Ω → Ω} {μ : Measure Ω} {φ : ℝ≥0 → Ω → H → H}
    {A : Ω → Set H} : IsStrictGlobalRandomAttractor θ μ φ A ↔ IsCompactRandomSet A ∧
      (∀ (t : ℝ≥0) (ω : Ω), φ t ω '' A ω = A (θ (t : ℝ) ω)) ∧
      ∀ B : Ω → Set H, IsTemperedRandomSet θ μ B → PullbackAttractsRandom θ μ φ A B := Iff.rfl

lemma IsStrictGlobalRandomAttractor.isCompactRandomSet {θ : ℝ → Ω → Ω} {μ : Measure Ω}
    {φ : ℝ≥0 → Ω → H → H} {A : Ω → Set H} (hA : IsStrictGlobalRandomAttractor θ μ φ A) :
    IsCompactRandomSet A := (isStrictGlobalRandomAttractor_iff.mp hA).1

lemma IsStrictGlobalRandomAttractor.invariant {θ : ℝ → Ω → Ω} {μ : Measure Ω}
    {φ : ℝ≥0 → Ω → H → H} {A : Ω → Set H} (hA : IsStrictGlobalRandomAttractor θ μ φ A)
    (t : ℝ≥0) (ω : Ω) : φ t ω '' A ω = A (θ (t : ℝ) ω) :=
  (isStrictGlobalRandomAttractor_iff.mp hA).2.1 t ω

/-- Every strict global random attractor is a global random attractor. -/
lemma IsStrictGlobalRandomAttractor.isGlobalRandomAttractor {θ : ℝ → Ω → Ω} {μ : Measure Ω}
    {φ : ℝ≥0 → Ω → H → H} {A : Ω → Set H} (hA : IsStrictGlobalRandomAttractor θ μ φ A) :
    IsGlobalRandomAttractor θ μ φ A :=
  isGlobalRandomAttractor_iff.mpr ⟨hA.isCompactRandomSet.isAECompactRandomSet μ,
    Eventually.of_forall fun ω t ↦ hA.invariant t ω,
    (isStrictGlobalRandomAttractor_iff.mp hA).2.2⟩

end NormedAbsorption

section CrauelUniqueness

private lemma measurable_infEDist_eval {Ω H : Type*} [MeasurableSpace Ω] [PseudoMetricSpace H]
    [SeparableSpace H] [Nonempty H] [MeasurableSpace H] [OpensMeasurableSpace H]
    {g : Ω → H} (hg : Measurable g) {B : Ω → Set H} (hB : IsRandomSet B) :
    Measurable fun ω ↦ Metric.infEDist (g ω) (B ω) := by
  rcases TopologicalSpace.exists_dense_seq H with ⟨d, hd⟩
  have h_eq : (fun ω ↦ Metric.infEDist (g ω) (B ω)) =
      fun ω ↦ ⨅ k : ℕ, (edist (g ω) (d k) + Metric.infEDist (d k) (B ω)) := by
    ext ω
    refine le_antisymm (le_iInf fun _ ↦ Metric.infEDist_le_edist_add_infEDist)
      (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_)
    rcases Metric.mem_closure_iff.mp (hd.closure_eq ▸ Set.mem_univ (g ω))
      ((ε : ℝ) / 2) (half_pos hε) with ⟨_, ⟨k, rfl⟩, hxk⟩
    have hxk_ed : edist (g ω) (d k) ≤ (ε : ℝ≥0∞) / 2 := by
      rw [edist_dist, show ((ε : ℝ≥0∞) / 2) = ENNReal.ofReal ((ε : ℝ) / 2) by
        rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_ofNat]]
      exact ENNReal.ofReal_le_ofReal hxk.le
    have hdk_le :
        Metric.infEDist (d k) (B ω) ≤ edist (g ω) (d k) + Metric.infEDist (g ω) (B ω) := by
      rw [edist_comm (g ω) (d k)]; exact Metric.infEDist_le_edist_add_infEDist
    calc ⨅ m : ℕ, (edist (g ω) (d m) + Metric.infEDist (d m) (B ω))
        ≤ edist (g ω) (d k) + (edist (g ω) (d k) + Metric.infEDist (g ω) (B ω)) :=
          (iInf_le _ k).trans (by gcongr)
      _ ≤ (ε : ℝ≥0∞) / 2 + ((ε : ℝ≥0∞) / 2 + Metric.infEDist (g ω) (B ω)) := by gcongr
      _ = Metric.infEDist (g ω) (B ω) + ↑ε := by rw [← add_assoc, ENNReal.add_halves, add_comm]
  rw [h_eq]
  exact Measurable.iInf fun k ↦
    ((continuous_id.edist continuous_const).measurable.comp hg).add (isRandomSet_iff.mp hB (d k))

private lemma measurable_hausdorffESemidist_image_const {Ω H : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace H] [SeparableSpace H] [Nonempty H] [MeasurableSpace H]
    [OpensMeasurableSpace H] {F : Ω → H → H} (hF_cont : ∀ ω, Continuous (F ω))
    (hF_meas : ∀ x, Measurable fun ω ↦ F ω x) {S : Set H} (hS : S.Nonempty)
    {B : Ω → Set H} (hB : IsRandomSet B) :
    Measurable fun ω ↦ Metric.hausdorffESemidist (F ω '' S) (B ω) := by
  have : TopologicalSpace.SeparableSpace S :=
    (TopologicalSpace.IsSeparable.of_separableSpace S).separableSpace
  have : Nonempty S := hS.to_subtype
  rcases TopologicalSpace.exists_dense_seq S with ⟨u, hu⟩
  have h_eq : (fun ω ↦ Metric.hausdorffESemidist (F ω '' S) (B ω)) =
      fun ω ↦ ⨆ m : ℕ, Metric.infEDist (F ω (u m).val) (B ω) := by
    ext ω
    have hsub : S ⊆ closure (Set.range fun m : ℕ ↦ (u m).val) := fun x hx ↦ by
      have hx' : (⟨x, hx⟩ : S) ∈ closure (Set.range u) := hu.closure_eq ▸ Set.mem_univ _
      rw [Metric.mem_closure_iff] at hx' ⊢; intro ε hε
      rcases hx' ε hε with ⟨_, ⟨m, rfl⟩, hxz⟩; exact ⟨(u m).val, ⟨m, rfl⟩, hxz⟩
    refine le_antisymm ?_ (iSup_le fun m ↦
      Metric.infEDist_le_hausdorffESemidist ⟨(u m).val, (u m).property, rfl⟩)
    have himg := (image_mono hsub).trans (image_closure_subset_closure_image (hF_cont ω))
    refine (Metric.hausdorffESemidist_mono_left himg).trans ?_
    rw [Metric.hausdorffESemidist_closure_left]
    refine Metric.hausdorffESemidist_le_iff.mpr ?_
    rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
    exact le_iSup (fun k : ℕ ↦ Metric.infEDist (F ω (u k).val) (B ω)) m
  rw [h_eq]; exact Measurable.iSup fun m ↦ measurable_infEDist_eval (hF_meas (u m).val) hB

private lemma nonemptyFallback_isRandomSet {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] {B : Ω → Set H} (hB : IsRandomSet B) :
    IsRandomSet (fun ω ↦ if B ω = ∅ then ({(0 : H)} : Set H) else B ω) := by
  classical
  rw [isRandomSet_iff]; intro x
  have h_eq : (fun ω ↦ Metric.infEDist x (if B ω = ∅ then ({(0 : H)} : Set H) else B ω)) =
      fun ω ↦ if ω ∈ {ω' : Ω | B ω' = ∅} then edist x 0 else Metric.infEDist x (B ω) := by
    ext ω; by_cases h : B ω = ∅ <;> simp [h]
  rw [h_eq]
  exact Measurable.ite hB.measurableSet_empty measurable_const (isRandomSet_iff.mp hB x)

private lemma ae_subset_of_isGlobalRandomAttractor {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [CompleteSpace H] [SeparableSpace H]
    [MeasurableSpace H] [BorelSpace H] {θ : ℝ → Ω → Ω} {μ : Measure Ω}
    {φ : ℝ≥0 → Ω → H → H} (hmds : IsMetricDynamicalSystem θ μ)
    (hφ : IsContinuousRDS θ φ) {A₁ A₂ : Ω → Set H}
    (hA₁ : IsGlobalRandomAttractor θ μ φ A₁) (hA₂ : IsGlobalRandomAttractor θ μ φ A₂) :
    ∀ᵐ ω ∂μ, A₁ ω ⊆ A₂ ω := by
  classical
  have hprob : IsProbabilityMeasure μ := hmds.isProbabilityMeasure
  let C₁ : Ω → Set H := fun ω ↦ if closure (A₁ ω) = ∅ then {(0 : H)} else closure (A₁ ω)
  have hC₁_rand : IsRandomSet C₁ :=
    nonemptyFallback_isRandomSet (isRandomSet_closure.mpr hA₁.isRandomSet)
  have hC₁_closed : ∀ ω, IsClosed (C₁ ω) := fun ω ↦ by
    dsimp only [C₁]; split_ifs <;> [exact isClosed_singleton; exact isClosed_closure]
  have hC₁_ne : ∀ ω, (C₁ ω).Nonempty := fun ω ↦ by
    dsimp only [C₁]; split_ifs with h <;> [exact ⟨0, rfl⟩; exact Set.ne_empty_iff_nonempty.mp h]
  have hC₁_ae : C₁ =ᵐ[μ] A₁ := by
    filter_upwards [hA₁.isAECompactRandomSet.ae_isClosed, hA₁.ae_nonempty] with ω hcl hne
    dsimp only [C₁]
    rw [hcl.closure_eq, ite_eq_right_iff.mpr fun h ↦ (Set.ne_empty_iff_nonempty.mpr hne h).elim]
  have hr_meas : Measurable fun ω ↦ setNormRadius (C₁ ω) :=
    hC₁_rand.measurable_setNormRadius hC₁_closed hC₁_ne
  have hr_lt : ∀ᵐ ω ∂μ, setNormRadius (C₁ ω) < ⊤ := by
    filter_upwards [hC₁_ae, hA₁.isAECompactRandomSet.ae_isBounded] with ω hω hbdd
    exact hω ▸ setNormRadius_lt_top_iff_isBounded.mpr hbdd
  have h_dist_zero : ∀ {ε : ℝ≥0∞}, 0 < ε →
      μ {ω : Ω | ε < Metric.hausdorffESemidist (C₁ ω) (A₂ ω)} = 0 := fun {ε} hε ↦ by
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_) zero_le
    simp only [zero_add]
    have hδ2 : (0 : ℝ≥0∞) < (δ : ℝ≥0∞) / 2 := ENNReal.half_pos (ENNReal.coe_ne_zero.mpr hδ.ne')
    let F : ℕ → Set Ω := fun N ↦ {ω : Ω | (N : ℝ≥0∞) < setNormRadius (C₁ ω)}
    have hF_meas : ∀ N, MeasurableSet (F N) := fun _ ↦ hr_meas measurableSet_Ioi
    have hF_inter : μ (⋂ N : ℕ, F N) = 0 := by
      refine measure_mono_null ?_ (ae_iff.mp hr_lt); intro ω hω hlt
      obtain ⟨N, hN⟩ := exists_nat_gt (setNormRadius (C₁ ω)).toReal
      have hN' : setNormRadius (C₁ ω) ≤ (N : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_toReal hlt.ne, ← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal hN.le
      exact not_le_of_gt (Set.mem_iInter.mp hω N) hN'
    have hF_tend : Tendsto (fun N : ℕ ↦ μ (F N)) atTop (𝓝 0) := by
      simpa [Function.comp_def, hF_inter] using MeasureTheory.tendsto_measure_iInter_atTop
        (fun N ↦ (hF_meas N).nullMeasurableSet)
        (fun _ _ hNM _ hω ↦ lt_of_le_of_lt (Nat.cast_le (α := ℝ≥0∞).mpr hNM) hω)
        ⟨0, measure_ne_top μ _⟩
    rcases (ENNReal.tendsto_nhds_zero.mp hF_tend _ hδ2).exists with ⟨N, hN_le⟩
    let D : Set H := Metric.closedBall (0 : H) (N : ℝ)
    have hD_temp : IsTemperedRandomSet θ μ (fun _ ↦ D) :=
      isTemperedRandomSet_const_of_isBounded θ μ Metric.isBounded_closedBall
    let g : ℕ → Ω → ℝ≥0∞ := fun n ω ↦
      Metric.hausdorffESemidist (φ (n : ℝ≥0) (θ (-(n : ℝ)) ω) '' D) (A₂ ω)
    have hg_meas : ∀ n : ℕ, Measurable (g n) := fun n ↦
      measurable_hausdorffESemidist_image_const
        (fun ω ↦ hφ.continuous (n : ℝ≥0) (θ (-(n : ℝ)) ω))
        (fun x ↦ (hφ.measurable_eval (n : ℝ≥0) x).comp
          (hmds.isMeasurableFlow.measurable (-(n : ℝ))))
        ⟨0, Metric.mem_closedBall_self (Nat.cast_nonneg N)⟩ hA₂.isRandomSet
    have hg_ae : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ g n ω) atTop (𝓝 0) := by
      filter_upwards [pullbackAttractsRandom_iff.mp (hA₂.pullbackAttracts hD_temp)] with ω hω
      exact (hω.comp tendsto_natCast_atTop_atTop).congr fun n ↦ by simp [g, Real.toNNReal_natCast]
    let Hset : ℕ → Set Ω := fun M ↦ ⋃ k : ℕ, {ω : Ω | ε < g (M + k) ω}
    have hH_meas : ∀ M : ℕ, MeasurableSet (Hset M) := fun M ↦
      MeasurableSet.iUnion fun k ↦ hg_meas (M + k) measurableSet_Ioi
    have hH_inter : μ (⋂ M : ℕ, Hset M) = 0 := by
      refine measure_mono_null ?_ (ae_iff.mp hg_ae); intro ω hω htend
      rcases eventually_atTop.mp (ENNReal.tendsto_nhds_zero.mp htend ε hε) with ⟨M, hM⟩
      rcases Set.mem_iUnion.mp (Set.mem_iInter.mp hω M) with ⟨k, hk⟩
      exact not_le_of_gt hk (hM (M + k) (Nat.le_add_right M k))
    have hH_tend : Tendsto (fun M : ℕ ↦ μ (Hset M)) atTop (𝓝 0) := by
      simpa [Function.comp_def, hH_inter] using MeasureTheory.tendsto_measure_iInter_atTop
        (fun M ↦ (hH_meas M).nullMeasurableSet)
        (fun M₁ M₂ _ _ hω ↦ by
          rcases Set.mem_iUnion.mp hω with ⟨k, hk⟩
          exact Set.mem_iUnion.mpr
            ⟨(M₂ - M₁) + k, by rwa [show M₁ + ((M₂ - M₁) + k) = M₂ + k by omega]⟩)
        ⟨0, measure_ne_top μ _⟩
    rcases (ENNReal.tendsto_nhds_zero.mp hH_tend _ hδ2).exists with ⟨n, hn_le⟩
    have hmp_n := hmds.isFamilyMeasurePreserving (-(n : ℝ))
    have hC₁_inv_ae : ∀ᵐ ω ∂μ, C₁ ω = φ (n : ℝ≥0) (θ (-(n : ℝ)) ω) '' C₁ (θ (-(n : ℝ)) ω) := by
      filter_upwards [hC₁_ae, hmp_n.quasiMeasurePreserving.ae hC₁_ae,
        hmp_n.quasiMeasurePreserving.ae hA₁.ae_invariant] with ω h1 h2 hinv
      rw [h1, h2, hinv (n : ℝ≥0), NNReal.coe_natCast, hmds.isMeasurableFlow.comp_neg (n : ℝ) ω]
    let Z : Set Ω := {ω : Ω | C₁ ω ≠ φ (n : ℝ≥0) (θ (-(n : ℝ)) ω) '' C₁ (θ (-(n : ℝ)) ω)}
    have hZ_zero : μ Z = 0 := by simpa [Z] using ae_iff.mp hC₁_inv_ae
    have h_sub : {ω : Ω | ε < Metric.hausdorffESemidist (C₁ ω) (A₂ ω)} ⊆
        Z ∪ (θ (-(n : ℝ)) ⁻¹' F N ∪ Hset n) := fun ω hω ↦ by
      by_cases hZ : ω ∈ Z
      · exact Or.inl hZ
      · by_cases hFN : θ (-(n : ℝ)) ω ∈ F N
        · exact Or.inr (Or.inl hFN)
        · refine Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨0, ?_⟩))
          simp only [Nat.add_zero, Set.mem_ofPred_eq] at hω ⊢
          have h_ball : C₁ (θ (-(n : ℝ)) ω) ⊆ D := fun x hx ↦ by
            rw [Metric.mem_closedBall, dist_zero_right]
            have hxe := (enorm_le_setNormRadius hx).trans (not_lt.mp hFN)
            rw [← ofReal_norm, ← ENNReal.ofReal_natCast] at hxe
            exact (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg N)).mp hxe
          exact hω.trans_le
            ((not_not.mp hZ) ▸ Metric.hausdorffESemidist_mono_left (image_mono h_ball))
    calc μ {ω : Ω | ε < Metric.hausdorffESemidist (C₁ ω) (A₂ ω)}
        ≤ μ Z + μ (θ (-(n : ℝ)) ⁻¹' F N ∪ Hset n) :=
          (measure_mono h_sub).trans (measure_union_le _ _)
      _ ≤ μ (F N) + μ (Hset n) := by
          rw [hZ_zero, zero_add]
          exact (measure_union_le _ _).trans_eq
            (by rw [hmp_n.measure_preimage (hF_meas N).nullMeasurableSet])
      _ ≤ ↑δ := (add_le_add hN_le hn_le).trans_eq (ENNReal.add_halves _)
  have h_zero_ae : ∀ᵐ ω ∂μ, Metric.hausdorffESemidist (C₁ ω) (A₂ ω) = 0 := by
    have hall : ∀ k : ℕ, ∀ᵐ ω ∂μ,
        Metric.hausdorffESemidist (C₁ ω) (A₂ ω) ≤ (1 : ℝ≥0∞) / ((k : ℝ≥0∞) + 1) := fun k ↦ by
      rw [ae_iff]
      simpa only [not_le] using h_dist_zero (ε := (1 : ℝ≥0∞) / ((k : ℝ≥0∞) + 1))
        (ENNReal.div_pos one_ne_zero (by finiteness))
    filter_upwards [ae_all_iff.mpr hall] with ω hω
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) zero_le
    simp only [zero_add]
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / (ε : ℝ))
    have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h1 : (1 : ℝ) / ((k : ℝ) + 1) ≤ (ε : ℝ) := by
      rw [div_le_iff₀ hpos]
      linarith [(div_lt_iff₀ (show (0 : ℝ) < ε from hε)).mp hk, show (0 : ℝ) < ε from hε]
    refine (hω k).trans ?_
    calc (1 : ℝ≥0∞) / ((k : ℝ≥0∞) + 1) = ENNReal.ofReal ((1 : ℝ) / ((k : ℝ) + 1)) := by
            rw [ENNReal.ofReal_div_of_pos hpos, ENNReal.ofReal_one,
              ENNReal.ofReal_add (Nat.cast_nonneg k) zero_le_one, ENNReal.ofReal_natCast,
              ENNReal.ofReal_one]
      _ ≤ ↑ε := (ENNReal.ofReal_le_ofReal h1).trans_eq ENNReal.ofReal_coe_nnreal
  filter_upwards [hC₁_ae, hA₂.isAECompactRandomSet.ae_isClosed, h_zero_ae] with ω h1 hcl h0
  exact h1 ▸ hcl.hausdorffESemidist_eq_zero_iff.mp h0

/-- **Crauel uniqueness theorem**: on a separable Banach Borel phase space `H`, any two global
random attractors `A₁` and `A₂` for a continuous RDS `φ` over a metric dynamical system `(θ, μ)`
coincide `μ`-almost everywhere (`A₁ =ᵐ[μ] A₂`), without requiring either attractor to be tempered.
-/
theorem IsGlobalRandomAttractor.ae_eq {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [CompleteSpace H] [SeparableSpace H]
    [MeasurableSpace H] [BorelSpace H] {θ : ℝ → Ω → Ω} {μ : Measure Ω}
    {φ : ℝ≥0 → Ω → H → H} (hmds : IsMetricDynamicalSystem θ μ)
    (hφ : IsContinuousRDS θ φ) {A₁ A₂ : Ω → Set H}
    (hA₁ : IsGlobalRandomAttractor θ μ φ A₁) (hA₂ : IsGlobalRandomAttractor θ μ φ A₂) :
    A₁ =ᵐ[μ] A₂ := by
  filter_upwards [ae_subset_of_isGlobalRandomAttractor hmds hφ hA₁ hA₂,
    ae_subset_of_isGlobalRandomAttractor hmds hφ hA₂ hA₁] with _ h12 h21 using
      Subset.antisymm h12 h21

end CrauelUniqueness

/-! ### 3. Random pullback omega-limit set and Bates–Lisei–Lu existence -/

section RandomOmegaLimit

section TopologicalOmegaLimit

variable {Ω H : Type*} [TopologicalSpace H]

/-- The **random pullback omega-limit set** of `K : Ω → Set H` under `(θ, φ)` at sample `ω : Ω`:
`⋂ τ : ℝ≥0, closure (⋃ t ≥ (τ : ℝ), φ t.toNNReal (θ (-t) ω) '' K (θ (-t) ω))`. -/
def randomOmegaLimit (θ : ℝ → Ω → Ω) (φ : ℝ≥0 → Ω → H → H) (K : Ω → Set H) (ω : Ω) : Set H :=
  ⋂ τ : ℝ≥0, closure (⋃ (t : ℝ) (_ : (τ : ℝ) ≤ t), φ t.toNNReal (θ (-t) ω) '' K (θ (-t) ω))

lemma randomOmegaLimit_def (θ : ℝ → Ω → Ω) (φ : ℝ≥0 → Ω → H → H) (K : Ω → Set H) :
    randomOmegaLimit θ φ K = fun ω ↦ ⋂ τ : ℝ≥0,
      closure (⋃ (t : ℝ) (_ : (τ : ℝ) ≤ t), φ t.toNNReal (θ (-t) ω) '' K (θ (-t) ω)) := by rfl

@[simp, grind =]
lemma randomOmegaLimit_apply (θ : ℝ → Ω → Ω) (φ : ℝ≥0 → Ω → H → H) (K : Ω → Set H) (ω : Ω) :
    randomOmegaLimit θ φ K ω = ⋂ τ : ℝ≥0,
      closure (⋃ (t : ℝ) (_ : (τ : ℝ) ≤ t), φ t.toNNReal (θ (-t) ω) '' K (θ (-t) ω)) := by rfl

/-- Every fiber of `randomOmegaLimit θ φ K` is closed. -/
lemma isClosed_randomOmegaLimit (θ : ℝ → Ω → Ω) (φ : ℝ≥0 → Ω → H → H) (K : Ω → Set H) (ω : Ω) :
    IsClosed (randomOmegaLimit θ φ K ω) := isClosed_iInter fun _ ↦ isClosed_closure

/-- Monotonicity of `randomOmegaLimit` under pointwise subset inclusion. -/
lemma randomOmegaLimit_mono (θ : ℝ → Ω → Ω) (φ : ℝ≥0 → Ω → H → H) {K₁ K₂ : Ω → Set H}
    (hsub : ∀ ω, K₁ ω ⊆ K₂ ω) (ω : Ω) :
    randomOmegaLimit θ φ K₁ ω ⊆ randomOmegaLimit θ φ K₂ ω :=
  iInter_mono fun _ ↦ closure_mono (iUnion₂_mono fun _ _ ↦ image_mono (hsub _))

/-- Starting the outer intersection at any `T₀ ≥ 0` yields `randomOmegaLimit θ φ K ω`. -/
theorem randomOmegaLimit_eq_biInter_ge (θ : ℝ → Ω → Ω) (φ : ℝ≥0 → Ω → H → H)
    (K : Ω → Set H) (ω : Ω) {T₀ : ℝ} (hT₀ : 0 ≤ T₀) :
    (⋂ (τ : ℝ) (_ : T₀ ≤ τ),
        closure (⋃ (t : ℝ) (_ : τ ≤ t), φ t.toNNReal (θ (-t) ω) '' K (θ (-t) ω))) =
      randomOmegaLimit θ φ K ω := by
  refine Subset.antisymm (fun y hy ↦ ?_) (fun y hy ↦ Set.mem_iInter₂.mpr fun τ hτ ↦ ?_)
  · rw [randomOmegaLimit_apply, Set.mem_iInter]; intro τ
    exact closure_mono
      (iUnion₂_mono' fun t ht ↦ ⟨t, (le_max_left (τ : ℝ) T₀).trans ht, Subset.rfl⟩)
      (Set.mem_iInter₂.mp hy (max (τ : ℝ) T₀) (le_max_right (τ : ℝ) T₀))
  · have h := Set.mem_iInter.mp (randomOmegaLimit_apply θ φ K ω ▸ hy) τ.toNNReal
    rwa [Real.coe_toNNReal τ (hT₀.trans hτ)] at h

/-- When each `φ t ω'` is continuous on `H`, replacing `K` by `ω' ↦ closure (K ω')` leaves
`randomOmegaLimit` unchanged at every `ω`. -/
theorem randomOmegaLimit_closure_eq {θ : ℝ → Ω → Ω} {φ : ℝ≥0 → Ω → H → H}
    (hcont : ∀ (t : ℝ≥0) (ω' : Ω), Continuous (φ t ω')) (K : Ω → Set H) (ω : Ω) :
    randomOmegaLimit θ φ (fun ω' ↦ closure (K ω')) ω = randomOmegaLimit θ φ K ω := by
  refine Subset.antisymm (iInter_mono fun τ ↦ closure_minimal (iUnion₂_subset fun t ht ↦ ?_)
    isClosed_closure) (randomOmegaLimit_mono θ φ (fun _ ↦ subset_closure) ω)
  exact (image_closure_subset_closure_image (hcont t.toNNReal (θ (-t) ω))).trans
    (closure_mono (subset_iUnion₂ (s := fun r (_ : (τ : ℝ) ≤ r) ↦
      φ r.toNNReal (θ (-r) ω) '' K (θ (-r) ω)) t ht))

/-- If `K ω` is closed and absorbs `K` at `ω`, then `randomOmegaLimit θ φ K ω ⊆ K ω`. -/
lemma randomOmegaLimit_subset_of_absorbs {θ : ℝ → Ω → Ω} {φ : ℝ≥0 → Ω → H → H}
    {K : Ω → Set H} {ω : Ω} (hK_closed : IsClosed (K ω))
    (habs : ∃ t₀ : ℝ, 0 ≤ t₀ ∧ ∀ t : ℝ, t₀ ≤ t →
      φ t.toNNReal (θ (-t) ω) '' K (θ (-t) ω) ⊆ K ω) :
    randomOmegaLimit θ φ K ω ⊆ K ω := by
  rcases habs with ⟨t₀, ht₀, hsub⟩; rw [randomOmegaLimit_apply]
  exact (iInter_subset _ t₀.toNNReal).trans (closure_minimal
    (iUnion₂_subset fun t ht ↦ hsub t (by rwa [Real.coe_toNNReal t₀ ht₀] at ht)) hK_closed)

/-- Pointwise asymptotic compactness of pullback orbits of `K` at sample `ω`. -/
def IsPullbackAsymptoticallyCompactAt (θ : ℝ → Ω → Ω) (φ : ℝ≥0 → Ω → H → H)
    (K : Ω → Set H) (ω : Ω) : Prop :=
  ∀ (t : ℕ → ℝ) (x : ℕ → H), Tendsto t atTop atTop → (∀ n, 0 ≤ t n) →
    (∀ n, x n ∈ φ (t n).toNNReal (θ (-t n) ω) '' K (θ (-t n) ω)) →
    ∃ y : H, ∃ sub : ℕ → ℕ, StrictMono sub ∧ Tendsto (x ∘ sub) atTop (𝓝 y)

lemma isPullbackAsymptoticallyCompactAt_def (θ : ℝ → Ω → Ω) (φ : ℝ≥0 → Ω → H → H)
    (K : Ω → Set H) (ω : Ω) : IsPullbackAsymptoticallyCompactAt θ φ K ω =
      ∀ (t : ℕ → ℝ) (x : ℕ → H), Tendsto t atTop atTop → (∀ n, 0 ≤ t n) →
        (∀ n, x n ∈ φ (t n).toNNReal (θ (-t n) ω) '' K (θ (-t n) ω)) →
        ∃ y : H, ∃ sub : ℕ → ℕ, StrictMono sub ∧ Tendsto (x ∘ sub) atTop (𝓝 y) := by rfl

lemma isPullbackAsymptoticallyCompactAt_iff {θ : ℝ → Ω → Ω} {φ : ℝ≥0 → Ω → H → H}
    {K : Ω → Set H} {ω : Ω} : IsPullbackAsymptoticallyCompactAt θ φ K ω ↔
      ∀ (t : ℕ → ℝ) (x : ℕ → H), Tendsto t atTop atTop → (∀ n, 0 ≤ t n) →
        (∀ n, x n ∈ φ (t n).toNNReal (θ (-t n) ω) '' K (θ (-t n) ω)) →
        ∃ y : H, ∃ sub : ℕ → ℕ, StrictMono sub ∧ Tendsto (x ∘ sub) atTop (𝓝 y) := Iff.rfl

private lemma mem_randomOmegaLimit_of_tendsto {θ : ℝ → Ω → Ω} {φ : ℝ≥0 → Ω → H → H}
    {K : Ω → Set H} {ω : Ω} {t : ℕ → ℝ} {x : ℕ → H} {y : H} (ht : Tendsto t atTop atTop)
    (hx : ∀ᶠ n in atTop, x n ∈ φ (t n).toNNReal (θ (-t n) ω) '' K (θ (-t n) ω))
    (hy : Tendsto x atTop (𝓝 y)) : y ∈ randomOmegaLimit θ φ K ω := by
  rw [randomOmegaLimit_apply, Set.mem_iInter]; intro τ; refine mem_closure_of_tendsto hy ?_
  filter_upwards [ht.eventually (eventually_ge_atTop (τ : ℝ)), hx] with n htn hxn
  exact Set.mem_iUnion₂.mpr ⟨t n, htn, hxn⟩

end TopologicalOmegaLimit

/-- Sequential characterization of `randomOmegaLimit` in a pseudometric space. -/
theorem mem_randomOmegaLimit_iff_seq {Ω H : Type*} [PseudoMetricSpace H]
    {θ : ℝ → Ω → Ω} {φ : ℝ≥0 → Ω → H → H} {K : Ω → Set H} {ω : Ω} {y : H} :
    y ∈ randomOmegaLimit θ φ K ω ↔ ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧ (∀ n, 0 ≤ t n) ∧
      ∃ z : ℕ → H, (∀ n, z n ∈ K (θ (-t n) ω)) ∧
        Tendsto (fun n ↦ φ (t n).toNNReal (θ (-t n) ω) (z n)) atTop (𝓝 y) := by
  refine ⟨fun hy ↦ ?_, fun ⟨t, ht, _, z, hz, hy⟩ ↦
    mem_randomOmegaLimit_of_tendsto ht (Eventually.of_forall fun n ↦ ⟨z n, hz n, rfl⟩) hy⟩
  have h_ex : ∀ n : ℕ, ∃ t : ℝ, (n : ℝ) ≤ t ∧ ∃ z ∈ K (θ (-t) ω),
      dist (φ t.toNNReal (θ (-t) ω) z) y < 1 / ((n : ℝ) + 1) := fun n ↦ by
    rcases Metric.mem_closure_iff.mp
      (Set.mem_iInter.mp (randomOmegaLimit_apply θ φ K ω ▸ hy) (n : ℝ≥0))
      (1 / ((n : ℝ) + 1)) (by positivity) with ⟨w, hw, hyw⟩
    rcases Set.mem_iUnion₂.mp hw with ⟨t, htn, z, hz, rfl⟩
    exact ⟨t, by simpa using htn, z, hz, dist_comm y _ ▸ hyw⟩
  choose t htn z hz hdist using h_ex
  refine ⟨t, tendsto_atTop_mono htn tendsto_natCast_atTop_atTop,
    fun n ↦ (Nat.cast_nonneg n).trans (htn n), z, hz, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  filter_upwards [(Metric.tendsto_nhds.mp
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))) ε hε] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hn; exact (hdist n).trans hn

/-- Forward cocycle inclusion `φ s ω '' randomOmegaLimit θ φ K ω ⊆ randomOmegaLimit θ φ K (θ s ω)`
for every sample `ω` and time `s ≥ 0`. -/
theorem image_randomOmegaLimit_subset {Ω H : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace H] [MeasurableSpace H] {θ : ℝ → Ω → Ω} {φ : ℝ≥0 → Ω → H → H}
    (hθ : IsMeasurableFlow θ) (hφ : IsContinuousRDS θ φ) (K : Ω → Set H) (s : ℝ≥0) (ω : Ω) :
    φ s ω '' randomOmegaLimit θ φ K ω ⊆ randomOmegaLimit θ φ K (θ (s : ℝ) ω) := by
  rintro _ ⟨y, hy, rfl⟩
  rcases mem_randomOmegaLimit_iff_seq.mp hy with ⟨t, ht_top, ht0, z, hz, hy_lim⟩
  let t' : ℕ → ℝ := fun n ↦ t n + (s : ℝ)
  have h_shift : ∀ n : ℕ, θ (-t' n) (θ (s : ℝ) ω) = θ (-t n) ω := fun n ↦ by
    rw [← hθ.map_add (s : ℝ) (-t' n) ω, show (s : ℝ) + -t' n = -t n by dsimp [t']; ring]
  have h_cocycle : ∀ n : ℕ, φ (t' n).toNNReal (θ (-t' n) (θ (s : ℝ) ω)) (z n) =
      φ s ω (φ (t n).toNNReal (θ (-t n) ω) (z n)) := fun n ↦ by
    have h_nn : (t' n).toNNReal = (t n).toNNReal + s := by
      change (t n + (s : ℝ)).toNNReal = (t n).toNNReal + s
      rw [Real.toNNReal_add (ht0 n) (NNReal.coe_nonneg s), Real.toNNReal_coe]
    rw [h_nn, h_shift n, hφ.map_add (t n).toNNReal s (θ (-t n) ω) (z n),
      Real.coe_toNNReal (t n) (ht0 n), hθ.comp_neg (t n) ω]
  exact mem_randomOmegaLimit_of_tendsto (tendsto_atTop_add_const_right atTop (s : ℝ) ht_top)
    (Eventually.of_forall fun n ↦ ⟨z n, (h_shift n).symm ▸ hz n, rfl⟩)
    ((((hφ.continuous s ω).tendsto y).comp hy_lim).congr fun n ↦ (h_cocycle n).symm)

/-- Under pullback asymptotic compactness at `ω`, `randomOmegaLimit θ φ K ω` is nonempty whenever
`K (θ (-t) ω)` is frequently nonempty as `t → +∞`. -/
theorem IsPullbackAsymptoticallyCompactAt.nonempty_randomOmegaLimit {Ω H : Type*}
    [TopologicalSpace H] {θ : ℝ → Ω → Ω} {φ : ℝ≥0 → Ω → H → H} {K : Ω → Set H} {ω : Ω}
    (hac : IsPullbackAsymptoticallyCompactAt θ φ K ω)
    (hne : ∃ᶠ t : ℝ in atTop, (K (θ (-t) ω)).Nonempty) :
    (randomOmegaLimit θ φ K ω).Nonempty := by
  have h_ex : ∀ n : ℕ, ∃ t : ℝ, (n : ℝ) ≤ t ∧ (K (θ (-t) ω)).Nonempty := fun n ↦ by
    rcases (hne.and_eventually (eventually_ge_atTop (n : ℝ))).exists with ⟨t, ht_ne, htn⟩
    exact ⟨t, htn, ht_ne⟩
  choose t htn hz_ne using h_ex; choose z hz using hz_ne
  rcases isPullbackAsymptoticallyCompactAt_iff.mp hac t
    (fun n ↦ φ (t n).toNNReal (θ (-t n) ω) (z n))
    (tendsto_atTop_mono htn tendsto_natCast_atTop_atTop)
    (fun n ↦ (Nat.cast_nonneg n).trans (htn n))
    (fun n ↦ ⟨z n, hz n, rfl⟩) with ⟨y, sub, hsub, hy_lim⟩
  exact ⟨y, mem_randomOmegaLimit_of_tendsto
    ((tendsto_atTop_mono htn tendsto_natCast_atTop_atTop).comp hsub.tendsto_atTop)
    (Eventually.of_forall fun k ↦ ⟨z (sub k), hz (sub k), rfl⟩) hy_lim⟩

/-- Under pullback asymptotic compactness at `ω`, `randomOmegaLimit θ φ K ω` is compact. -/
theorem IsPullbackAsymptoticallyCompactAt.isCompact_randomOmegaLimit {Ω H : Type*}
    [MetricSpace H] {θ : ℝ → Ω → Ω} {φ : ℝ≥0 → Ω → H → H} {K : Ω → Set H} {ω : Ω}
    (hac : IsPullbackAsymptoticallyCompactAt θ φ K ω) :
    IsCompact (randomOmegaLimit θ φ K ω) := by
  refine isCompact_iff_isSeqCompact.mpr fun y hy ↦ ?_
  have h_ex : ∀ n : ℕ, ∃ t : ℝ, (n : ℝ) ≤ t ∧ ∃ x ∈ φ t.toNNReal (θ (-t) ω) '' K (θ (-t) ω),
      dist x (y n) < 1 / ((n : ℝ) + 1) := fun n ↦ by
    rcases Metric.mem_closure_iff.mp
      (Set.mem_iInter.mp (randomOmegaLimit_apply θ φ K ω ▸ hy n) (n : ℝ≥0))
      (1 / ((n : ℝ) + 1)) (by positivity) with ⟨x, hx_u, hxy⟩
    rcases Set.mem_iUnion₂.mp hx_u with ⟨t, htn, hx⟩
    exact ⟨t, by simpa using htn, x, hx, dist_comm (y n) x ▸ hxy⟩
  choose t htn x hx hdist using h_ex
  have ht_top : Tendsto t atTop atTop := tendsto_atTop_mono htn tendsto_natCast_atTop_atTop
  rcases isPullbackAsymptoticallyCompactAt_iff.mp hac t x ht_top
    (fun n ↦ (Nat.cast_nonneg n).trans (htn n)) hx with ⟨z, sub, hsub, hz_lim⟩
  refine ⟨z, mem_randomOmegaLimit_of_tendsto (ht_top.comp hsub.tendsto_atTop)
    (Eventually.of_forall fun k ↦ hx (sub k)) hz_lim, sub, hsub,
    Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hsub.tendsto_atTop)
    (ε / 2) (half_pos hε), Metric.tendsto_nhds.mp hz_lim (ε / 2) (half_pos hε)] with k hk1 hk2
  simp only [Function.comp_apply] at hk1
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hk1
  calc dist (y (sub k)) z ≤ dist (x (sub k)) (y (sub k)) + dist (x (sub k)) z := by
        rw [dist_comm (x _)]; exact dist_triangle _ _ _
    _ < ε := (add_lt_add ((hdist (sub k)).trans hk1) hk2).trans_eq (add_halves ε)

/-- Under pullback asymptotic compactness at `ω`, `randomOmegaLimit θ φ K ω` pullback attracts `K`
at `ω`. -/
theorem IsPullbackAsymptoticallyCompactAt.tendsto_hausdorffESemidist_randomOmegaLimit
    {Ω H : Type*} [PseudoMetricSpace H] {θ : ℝ → Ω → Ω} {φ : ℝ≥0 → Ω → H → H}
    {K : Ω → Set H} {ω : Ω} (hac : IsPullbackAsymptoticallyCompactAt θ φ K ω) :
    Tendsto (fun t : ℝ ↦ Metric.hausdorffESemidist
      (φ t.toNNReal (θ (-t) ω) '' K (θ (-t) ω)) (randomOmegaLimit θ φ K ω)) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]; intro ε hε
  by_contra h_not; rw [eventually_atTop] at h_not; push Not at h_not
  have h_ex : ∀ n : ℕ, ∃ t : ℝ, (n : ℝ) ≤ t ∧ ∃ x ∈ φ t.toNNReal (θ (-t) ω) '' K (θ (-t) ω),
      ε < Metric.infEDist x (randomOmegaLimit θ φ K ω) := fun n ↦ by
    rcases h_not n with ⟨t, htn, hlt⟩
    rcases Metric.lt_hausdorffESemidist_iff.mp hlt with ⟨x, hx, hinf⟩
    exact ⟨t, htn, x, hx, hinf⟩
  choose t htn x hx hgt using h_ex
  have ht_top : Tendsto t atTop atTop := tendsto_atTop_mono htn tendsto_natCast_atTop_atTop
  rcases isPullbackAsymptoticallyCompactAt_iff.mp hac t x ht_top
    (fun n ↦ (Nat.cast_nonneg n).trans (htn n)) hx with ⟨z, sub, hsub, hz_lim⟩
  have hz_mem := mem_randomOmegaLimit_of_tendsto (ht_top.comp hsub.tendsto_atTop)
    (Eventually.of_forall fun k ↦ hx (sub k)) hz_lim
  rcases (EMetric.tendsto_nhds.mp hz_lim ε hε).exists with ⟨k, hk⟩
  exact not_lt_of_ge (Metric.infEDist_le_edist_of_mem hz_mem) (hk.trans (hgt (sub k)))

/-- Under pullback asymptotic compactness at `ω`, strict cocycle invariance
`φ s ω '' randomOmegaLimit θ φ K ω = randomOmegaLimit θ φ K (θ s ω)` holds for every `s ≥ 0`. -/
theorem IsPullbackAsymptoticallyCompactAt.image_randomOmegaLimit_eq {Ω H : Type*}
    [MeasurableSpace Ω] [MetricSpace H] [MeasurableSpace H]
    {θ : ℝ → Ω → Ω} {φ : ℝ≥0 → Ω → H → H} (hθ : IsMeasurableFlow θ)
    (hφ : IsContinuousRDS θ φ) {K : Ω → Set H} {ω : Ω}
    (hac : IsPullbackAsymptoticallyCompactAt θ φ K ω) (s : ℝ≥0) :
    φ s ω '' randomOmegaLimit θ φ K ω = randomOmegaLimit θ φ K (θ (s : ℝ) ω) := by
  refine Subset.antisymm (image_randomOmegaLimit_subset hθ hφ K s ω) fun y hy ↦ ?_
  rcases mem_randomOmegaLimit_iff_seq.mp hy with ⟨t', ht'_top, _, z, hz, hy_lim⟩
  rcases eventually_atTop.mp (ht'_top.eventually (eventually_ge_atTop (s : ℝ))) with ⟨N, hN⟩
  let t : ℕ → ℝ := fun n ↦ t' (n + N) - (s : ℝ)
  have ht0 : ∀ n : ℕ, 0 ≤ t n := fun n ↦ sub_nonneg.mpr (hN (n + N) (Nat.le_add_left N n))
  have ht_top : Tendsto t atTop atTop :=
    tendsto_atTop_add_const_right atTop (-(s : ℝ)) ((tendsto_add_atTop_iff_nat N).mpr ht'_top)
  have h_shift : ∀ n : ℕ, θ (-t' (n + N)) (θ (s : ℝ) ω) = θ (-t n) ω := fun n ↦ by
    rw [← hθ.map_add (s : ℝ) (-t' (n + N)) ω,
      show (s : ℝ) + -t' (n + N) = -t n by dsimp [t]; ring]
  let w : ℕ → H := fun n ↦ φ (t n).toNNReal (θ (-t n) ω) (z (n + N))
  have hw_mem : ∀ n : ℕ, w n ∈ φ (t n).toNNReal (θ (-t n) ω) '' K (θ (-t n) ω) :=
    fun n ↦ ⟨z (n + N), h_shift n ▸ hz (n + N), rfl⟩
  rcases isPullbackAsymptoticallyCompactAt_iff.mp hac t w ht_top ht0 hw_mem with
    ⟨x, sub, hsub, hx_lim⟩
  have h_cocycle : ∀ k : ℕ, φ s ω (w (sub k)) =
      φ (t' (sub k + N)).toNNReal (θ (-t' (sub k + N)) (θ (s : ℝ) ω)) (z (sub k + N)) := by
    intro k
    have h_nn : (t' (sub k + N)).toNNReal = (t (sub k)).toNNReal + s := by
      rw [show t' (sub k + N) = t (sub k) + (s : ℝ) by dsimp [t]; ring,
        Real.toNNReal_add (ht0 (sub k)) (NNReal.coe_nonneg s), Real.toNNReal_coe]
    rw [h_nn, h_shift (sub k), hφ.map_add (t (sub k)).toNNReal s (θ (-t (sub k)) ω),
      Real.coe_toNNReal (t (sub k)) (ht0 (sub k)), hθ.comp_neg (t (sub k)) ω]
  exact ⟨x, mem_randomOmegaLimit_of_tendsto (ht_top.comp hsub.tendsto_atTop)
      (Eventually.of_forall fun k ↦ hw_mem (sub k)) hx_lim,
    tendsto_nhds_unique (((hφ.continuous s ω).tendsto x).comp hx_lim)
      ((((tendsto_add_atTop_iff_nat N).mpr hy_lim).comp hsub.tendsto_atTop).congr
        fun k ↦ (h_cocycle k).symm)⟩

private lemma pullbackAttractsRandom_of_absorbs {Ω H : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace H] [MeasurableSpace H] {θ : ℝ → Ω → Ω} {μ : Measure Ω}
    {φ : ℝ≥0 → Ω → H → H} (hθ : IsMeasurableFlow θ) (hmp : IsFamilyMeasurePreserving θ μ)
    (hφ : IsContinuousRDS θ φ) {A K B : Ω → Set H} (h_attr : PullbackAttractsRandom θ μ φ A K)
    (h_abs : ∀ᵐ ω ∂μ, ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, t₀ ≤ t →
      φ t.toNNReal (θ (-t) ω) '' B (θ (-t) ω) ⊆ K ω) :
    PullbackAttractsRandom θ μ φ A B := by
  have h_abs_all := ae_all_iff.mpr fun n : ℕ ↦ (hmp (-(n : ℝ))).quasiMeasurePreserving.ae h_abs
  rw [pullbackAttractsRandom_iff] at h_attr ⊢
  filter_upwards [h_attr, h_abs_all] with ω hω habs_n
  rw [ENNReal.tendsto_nhds_zero]; intro ε hε
  rcases (ENNReal.tendsto_nhds_zero.mp (hω.comp tendsto_natCast_atTop_atTop) ε hε).exists with
    ⟨n, hn_le⟩
  simp only [Function.comp_apply, Real.toNNReal_natCast] at hn_le
  rcases habs_n n with ⟨t₀, ht₀, habs_t₀⟩
  filter_upwards [eventually_ge_atTop ((n : ℝ) + t₀)] with t ht
  let r : ℝ := t - (n : ℝ)
  have hr_ge : t₀ ≤ r := by dsimp [r]; linarith
  have hr_nn : 0 ≤ r := ht₀.le.trans hr_ge
  have ht_eq : t.toNNReal = r.toNNReal + (n : ℝ≥0) := by
    rw [show t = r + (n : ℝ) by dsimp [r]; ring,
      Real.toNNReal_add hr_nn (Nat.cast_nonneg n), Real.toNNReal_natCast]
  have hθ_eq : θ (-t) ω = θ (-r) (θ (-(n : ℝ)) ω) := by
    rw [← hθ.map_add (-(n : ℝ)) (-r) ω, show -(n : ℝ) + -r = -t by dsimp [r]; ring]
  refine (Metric.hausdorffESemidist_mono_left ?_).trans hn_le
  rw [ht_eq, hθ_eq, hφ.image_add r.toNNReal (n : ℝ≥0) (θ (-r) (θ (-(n : ℝ)) ω)),
    Real.coe_toNNReal r hr_nn, hθ.comp_neg r (θ (-(n : ℝ)) ω)]
  exact image_mono (habs_t₀ r hr_ge)

private lemma exists_measurable_infEDist_randomOmegaLimit {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [CompleteSpace H] [SeparableSpace H]
    [MeasurableSpace H] [BorelSpace H] {θ : ℝ → Ω → Ω} {φ : ℝ≥0 → Ω → H → H}
    (hθ : IsMeasurableFlow θ) (hφ : IsContinuousRDS θ φ) {K : Ω → Set H}
    (hK : IsRandomSet K) (hK_closed : ∀ ω, IsClosed (K ω)) {S : Set Ω}
    (hS_ac : ∀ ω ∈ S, IsPullbackAsymptoticallyCompactAt θ φ K ω)
    (hS_ae : ∀ ω ∈ S, ∀ᵐ s : ℝ ∂volume, 0 ≤ s →
      (K (θ (-s) ω)).Nonempty ∧
        randomOmegaLimit θ φ K ω ⊆ φ s.toNNReal (θ (-s) ω) '' K (θ (-s) ω)) (x : H) :
    ∃ G : Ω → ℝ≥0∞, Measurable G ∧
      ∀ ω ∈ S, Metric.infEDist x (randomOmegaLimit θ φ K ω) = G ω := by
  classical
  let K' : Ω → Set H := fun ω ↦ if K ω = ∅ then {(0 : H)} else K ω
  have hK'_closed : ∀ ω, IsClosed (K' ω) := fun ω ↦ by
    dsimp only [K']; split_ifs <;> [exact isClosed_singleton; exact hK_closed ω]
  have hK'_ne : ∀ ω, (K' ω).Nonempty := fun ω ↦ by
    dsimp only [K']; split_ifs with h <;> [exact ⟨0, rfl⟩; exact Set.ne_empty_iff_nonempty.mp h]
  rcases (nonemptyFallback_isRandomSet hK).exists_seq_measurable_selector hK'_closed hK'_ne with
    ⟨sel, hsel_meas, _, hsel_dense⟩
  let h : ℝ × Ω → ℝ≥0∞ := fun p ↦
    ⨅ m : ℕ, edist x (φ p.1.toNNReal (θ (-p.1) p.2) (sel m (θ (-p.1) p.2)))
  have hh_meas : Measurable h := Measurable.iInf fun m ↦ by
    have h_sh := hθ.measurable_uncurry.comp (measurable_fst.neg.prodMk measurable_snd)
    exact (continuous_const.edist continuous_id).measurable.comp (hφ.measurable_uncurry.comp
      ((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk
        (h_sh.prodMk ((hsel_meas m).comp h_sh))))
  let F : ℕ → Ω → ℝ≥0∞ := fun N ω ↦ ∫⁻ s in Set.Icc (N : ℝ) ((N : ℝ) + 1), h (s, ω) ∂volume
  refine ⟨fun ω ↦ ⨆ N : ℕ, F N ω, Measurable.iSup fun _ ↦ hh_meas.lintegral_prod_left',
    fun ω hωS ↦ ?_⟩
  let d₀ : ℝ≥0∞ := Metric.infEDist x (randomOmegaLimit θ φ K ω)
  have hvol_one : ∀ N : ℕ, volume (Set.Icc (N : ℝ) ((N : ℝ) + 1)) = 1 := fun _ ↦ by
    rw [Real.volume_Icc, add_sub_cancel_left, ENNReal.ofReal_one]
  have hh_eq_inf : ∀ {s : ℝ}, (K (θ (-s) ω)).Nonempty →
      h (s, ω) = Metric.infEDist x (φ s.toNNReal (θ (-s) ω) '' K (θ (-s) ω)) := fun {s} hs_ne ↦ by
    have hK_eq : K (θ (-s) ω) = closure (Set.range fun m ↦ sel m (θ (-s) ω)) := by
      have hd := hsel_dense (θ (-s) ω)
      rwa [ite_eq_right_iff.mpr fun h ↦ (Set.ne_empty_iff_nonempty.mpr hs_ne h).elim] at hd
    rw [hK_eq]
    refine le_antisymm (Metric.le_infEDist.mpr ?_)
      (le_iInf fun m ↦ Metric.infEDist_le_edist_of_mem
        ⟨sel m (θ (-s) ω), subset_closure (Set.mem_range_self m), rfl⟩)
    rintro _ ⟨z, hz, rfl⟩
    have himg := image_closure_subset_closure_image
      (hφ.continuous s.toNNReal (θ (-s) ω)) ⟨z, hz, rfl⟩
    have hle : h (s, ω) ≤
        Metric.infEDist x (φ s.toNNReal (θ (-s) ω) '' Set.range fun m ↦ sel m (θ (-s) ω)) := by
      rw [Metric.le_infEDist]; rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩; exact iInf_le _ m
    exact hle.trans
      (by rw [← Metric.infEDist_closure]; exact Metric.infEDist_le_edist_of_mem himg)
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) (iSup_le fun N ↦ ?_)
  · rcases eventually_atTop.mp (ENNReal.tendsto_nhds_zero.mp
      (hS_ac ω hωS).tendsto_hausdorffESemidist_randomOmegaLimit _ (ENNReal.coe_pos.mpr hε)) with
      ⟨T, hT⟩
    obtain ⟨N, hTN⟩ := exists_nat_ge T
    have hae_Icc : ∀ᵐ s : ℝ ∂volume.restrict (Set.Icc (N : ℝ) ((N : ℝ) + 1)),
        d₀ ≤ h (s, ω) + ↑ε := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hS_ae ω hωS] with s hs hs_mem
      rcases hs ((Nat.cast_nonneg N).trans hs_mem.1) with ⟨hs_ne, _⟩
      rw [hh_eq_inf hs_ne]
      exact (Metric.infEDist_le_infEDist_add_hausdorffESemidist _ _ _).trans
        (add_le_add_right (hT s (hTN.trans hs_mem.1)) _)
    have h_int := lintegral_mono_ae hae_Icc
    rw [lintegral_const, Measure.restrict_apply_univ, hvol_one N, mul_one,
      lintegral_add_right _ measurable_const, lintegral_const,
      Measure.restrict_apply_univ, hvol_one N, mul_one] at h_int
    exact h_int.trans (add_le_add_left (le_iSup (fun M ↦ F M ω) N) _)
  · have hae_le : ∀ᵐ s : ℝ ∂volume.restrict (Set.Icc (N : ℝ) ((N : ℝ) + 1)), h (s, ω) ≤ d₀ := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hS_ae ω hωS] with s hs hs_mem
      rcases hs ((Nat.cast_nonneg N).trans hs_mem.1) with ⟨hs_ne, hs_sub⟩
      exact hh_eq_inf hs_ne ▸ Metric.infEDist_anti hs_sub
    exact (lintegral_mono_ae hae_le).trans_eq
      (by rw [lintegral_const, Measure.restrict_apply_univ, hvol_one N, mul_one])

/-- Pointwise everywhere measurability and compactness of `randomOmegaLimit θ φ K` when `K` is a
closed nonempty random set that absorbs itself everywhere and is pullback asymptotically compact
everywhere. -/
theorem isCompactRandomSet_randomOmegaLimit {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [CompleteSpace H] [SeparableSpace H]
    [MeasurableSpace H] [BorelSpace H] {θ : ℝ → Ω → Ω} {φ : ℝ≥0 → Ω → H → H}
    (hθ : IsMeasurableFlow θ) (hφ : IsContinuousRDS θ φ) {K : Ω → Set H}
    (hK : IsRandomSet K) (hK_closed : ∀ ω, IsClosed (K ω)) (hK_ne : ∀ ω, (K ω).Nonempty)
    (hK_self : ∀ ω, ∃ t₀ : ℝ, 0 ≤ t₀ ∧ ∀ t : ℝ, t₀ ≤ t →
      φ t.toNNReal (θ (-t) ω) '' K (θ (-t) ω) ⊆ K ω)
    (hK_ac : ∀ ω, IsPullbackAsymptoticallyCompactAt θ φ K ω) :
    IsCompactRandomSet (randomOmegaLimit θ φ K) := by
  refine isCompactRandomSet_iff.mpr ⟨isRandomSet_iff.mpr fun x ↦ ?_,
    fun ω ↦ (hK_ac ω).isCompact_randomOmegaLimit⟩
  rcases exists_measurable_infEDist_randomOmegaLimit hθ hφ hK hK_closed (S := Set.univ)
    (fun ω _ ↦ hK_ac ω)
    (fun ω _ ↦ Eventually.of_forall fun s hs ↦ ⟨hK_ne _, by
      have hinv := (hK_ac (θ (-s) ω)).image_randomOmegaLimit_eq hθ hφ s.toNNReal
      rw [Real.coe_toNNReal s hs, hθ.comp_neg s ω] at hinv
      exact hinv ▸ image_mono (randomOmegaLimit_subset_of_absorbs (hK_closed _) (hK_self _))⟩) x
    with ⟨G, hG_meas, hG_eq⟩
  rwa [show (fun ω ↦ Metric.infEDist x (randomOmegaLimit θ φ K ω)) = G from
    funext fun ω ↦ hG_eq ω (Set.mem_univ ω)]

/-- **Strict Bates–Lisei–Lu random attractor theorem**: when a closed pullback-absorbing set `K`
is nonempty everywhere, absorbs itself everywhere, and satisfies pullback asymptotic compactness
everywhere, `randomOmegaLimit θ φ K` itself is a strict global random attractor. -/
theorem isStrictGlobalRandomAttractor_randomOmegaLimit {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [CompleteSpace H] [SeparableSpace H]
    [MeasurableSpace H] [BorelSpace H] {θ : ℝ → Ω → Ω} {μ : Measure Ω}
    {φ : ℝ≥0 → Ω → H → H} (hθ : IsMeasurableFlow θ) (hmp : IsFamilyMeasurePreserving θ μ)
    (hφ : IsContinuousRDS θ φ) {K : Ω → Set H} (hK_abs : IsPullbackAbsorbing θ μ φ K)
    (hK_closed : ∀ ω, IsClosed (K ω)) (hK_ne : ∀ ω, (K ω).Nonempty)
    (hK_self : ∀ ω, ∃ t₀ : ℝ, 0 ≤ t₀ ∧ ∀ t : ℝ, t₀ ≤ t →
      φ t.toNNReal (θ (-t) ω) '' K (θ (-t) ω) ⊆ K ω)
    (hK_ac : ∀ ω, IsPullbackAsymptoticallyCompactAt θ φ K ω) :
    IsStrictGlobalRandomAttractor θ μ φ (randomOmegaLimit θ φ K) :=
  isStrictGlobalRandomAttractor_iff.mpr
    ⟨isCompactRandomSet_randomOmegaLimit hθ hφ hK_abs.isTemperedRandomSet.isRandomSet
      hK_closed hK_ne hK_self hK_ac, fun t ω ↦ (hK_ac ω).image_randomOmegaLimit_eq hθ hφ t,
      fun _ hB ↦ pullbackAttractsRandom_of_absorbs hθ hmp hφ
        (pullbackAttractsRandom_iff.mpr (Eventually.of_forall fun ω ↦
          (hK_ac ω).tendsto_hausdorffESemidist_randomOmegaLimit)) (hK_abs.ae_absorbs hB)⟩

/-- **Bates–Lisei–Lu random attractor existence and uniqueness theorem**: on a separable Banach
Borel phase space `H`, if `K` is a closed pullback-absorbing set for a continuous RDS `φ` over a
metric dynamical system `(θ, μ)` and `IsPullbackAsymptoticallyCompactAt θ φ K ω` holds `μ`-a.e.,
then `φ` possesses a strict global random attractor equal `μ`-a.e. to `randomOmegaLimit θ φ K`
and unique up to `μ`-null sets. -/
theorem exists_isGlobalRandomAttractor_of_asymptoticallyCompact {Ω H : Type*}
    [MeasurableSpace Ω] [NormedAddCommGroup H] [CompleteSpace H] [SeparableSpace H]
    [MeasurableSpace H] [BorelSpace H] {θ : ℝ → Ω → Ω} {μ : Measure Ω}
    {φ : ℝ≥0 → Ω → H → H} (hmds : IsMetricDynamicalSystem θ μ) (hφ : IsContinuousRDS θ φ)
    {K : Ω → Set H} (hK_abs : IsPullbackAbsorbing θ μ φ K) (hK_closed : ∀ ω, IsClosed (K ω))
    (hK_ac : ∀ᵐ ω ∂μ, IsPullbackAsymptoticallyCompactAt θ φ K ω) :
    ∃ A : Ω → Set H, IsStrictGlobalRandomAttractor θ μ φ A ∧
      IsGlobalRandomAttractor θ μ φ A ∧ A =ᵐ[μ] randomOmegaLimit θ φ K ∧
      ∀ A' : Ω → Set H, IsGlobalRandomAttractor θ μ φ A' → A' =ᵐ[μ] A := by
  classical
  have hprob : IsProbabilityMeasure μ := hmds.isProbabilityMeasure
  have hθ : IsMeasurableFlow θ := hmds.isMeasurableFlow
  have hmp : IsFamilyMeasurePreserving θ μ := hmds.isFamilyMeasurePreserving
  let P : Ω → Prop := fun ω ↦ (K ω).Nonempty ∧
    (∃ t₀ : ℝ, 0 ≤ t₀ ∧ ∀ t : ℝ, t₀ ≤ t → φ t.toNNReal (θ (-t) ω) '' K (θ (-t) ω) ⊆ K ω) ∧
    IsPullbackAsymptoticallyCompactAt θ φ K ω
  have hP_ae : ∀ᵐ ω ∂μ, P ω := by
    filter_upwards [hK_abs.ae_nonempty, hK_abs.ae_absorbs hK_abs.isTemperedRandomSet, hK_ac] with
      ω hne ⟨t₀, ht₀, habs⟩ hac using ⟨hne, ⟨t₀, ht₀.le, habs⟩, hac⟩
  rcases MeasureTheory.exists_measurable_superset_of_null (ae_iff.mp hP_ae) with
    ⟨N₀, hN₀_sub, hN₀_meas, hN₀_zero⟩
  let Ω₀ : Set Ω := N₀ᶜ; have hΩ₀_meas : MeasurableSet Ω₀ := hN₀_meas.compl
  have hΩ₀_compl : μ Ω₀ᶜ = 0 := by simpa [Ω₀] using hN₀_zero
  have hΩ₀_P : ∀ ω ∈ Ω₀, P ω := fun ω hω ↦ not_not.mp fun hnot ↦ hω (hN₀_sub hnot)
  let bad : Set (ℝ × Ω) := (fun p : ℝ × Ω ↦ θ (-p.1) p.2) ⁻¹' Ω₀ᶜ
  have hbad_meas : MeasurableSet bad :=
    (hθ.measurable_uncurry.comp (measurable_fst.neg.prodMk measurable_snd)) hΩ₀_meas.compl
  let vbad : Ω → ℝ≥0∞ := fun ω ↦ volume ((fun s : ℝ ↦ (s, ω)) ⁻¹' bad)
  have hvbad_meas : Measurable vbad := measurable_measure_prodMk_right hbad_meas
  let Ω_inv : Set Ω := vbad ⁻¹' {0}
  have hΩ_inv_meas : MeasurableSet Ω_inv := hvbad_meas (measurableSet_singleton 0)
  have h_prod_zero : (volume.prod μ) bad = 0 := by
    rw [MeasureTheory.Measure.prod_apply hbad_meas]
    have h_zero : ∀ s : ℝ, μ (Prod.mk s ⁻¹' bad) = 0 := fun s ↦ by
      change μ (θ (-s) ⁻¹' Ω₀ᶜ) = 0
      rw [(hmp (-s)).measure_preimage hΩ₀_meas.compl.nullMeasurableSet, hΩ₀_compl]
    simp [h_zero]
  have h_int_vbad : ∫⁻ ω, vbad ω ∂μ = 0 := by
    have h_symm := MeasureTheory.lintegral_prod_symm' (μ := volume) (ν := μ)
      (bad.indicator 1) (measurable_const.indicator hbad_meas)
    rw [lintegral_indicator_one hbad_meas, h_prod_zero] at h_symm
    rw [← h_symm.symm]; congr 1; ext ω
    have h_ind : (fun x : ℝ ↦ bad.indicator (1 : ℝ × Ω → ℝ≥0∞) (x, ω)) =
        ((fun s : ℝ ↦ (s, ω)) ⁻¹' bad).indicator 1 := by
      ext s; by_cases hs : (s, ω) ∈ bad <;> simp [hs]
    rw [h_ind]; exact (lintegral_indicator_one
      (hbad_meas.preimage (measurable_id.prodMk measurable_const))).symm
  have hae_Ω_inv : ∀ᵐ ω ∂μ, ω ∈ Ω_inv := (lintegral_eq_zero_iff hvbad_meas).mp h_int_vbad
  have hΩ_inv_shift : ∀ (t : ℝ) {ω : Ω}, ω ∈ Ω_inv → θ t ω ∈ Ω_inv := fun t {ω} hω ↦ by
    change volume ((fun s : ℝ ↦ (s, θ t ω)) ⁻¹' bad) = 0
    have hpre : (fun s : ℝ ↦ (s, θ t ω)) ⁻¹' bad =
        (fun s : ℝ ↦ s + (-t)) ⁻¹' ((fun u : ℝ ↦ (u, ω)) ⁻¹' bad) := by
      ext s; simp only [Set.mem_preimage, bad, Set.mem_compl_iff]
      rw [← hθ.map_add t (-s) ω, show t + -s = -(s + -t) by ring]
    rwa [hpre, MeasureTheory.measure_preimage_add_right volume (-t)]
  have hΩ_inv_ac : ∀ ω ∈ Ω_inv, IsPullbackAsymptoticallyCompactAt θ φ K ω := fun ω hω ↦ by
    have hne_Ioo : (Set.Ioo (1 : ℝ) 2 ∩ {s : ℝ | θ (-s) ω ∈ Ω₀}).Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hsub : Set.Ioo (1 : ℝ) 2 ⊆ (fun u : ℝ ↦ (u, ω)) ⁻¹' bad := fun s hs hmem ↦
        Set.eq_empty_iff_forall_notMem.mp hemp s ⟨hs, hmem⟩
      have hzero : volume (Set.Ioo (1 : ℝ) 2) = 0 := measure_mono_null hsub hω
      rw [Real.volume_Ioo] at hzero; norm_num at hzero
    rcases hne_Ioo with ⟨r, hr_Ioo, hr_Ω₀⟩; have hr_pos : 0 < r := zero_lt_one.trans hr_Ioo.1
    rcases (hΩ₀_P _ hr_Ω₀).2 with ⟨_, hac_r⟩
    rw [isPullbackAsymptoticallyCompactAt_iff]; intro t x ht_top _ hx
    rcases eventually_atTop.mp (ht_top.eventually (eventually_ge_atTop r)) with ⟨N, hN⟩
    let t' : ℕ → ℝ := fun k ↦ t (k + N) - r
    have ht'0 : ∀ k, 0 ≤ t' k := fun k ↦ sub_nonneg.mpr (hN (k + N) (Nat.le_add_left N k))
    have ht'_top : Tendsto t' atTop atTop :=
      tendsto_atTop_add_const_right atTop (-r) ((tendsto_add_atTop_iff_nat N).mpr ht_top)
    have h_decomp : ∀ k : ℕ, ∃ w ∈ φ (t' k).toNNReal (θ (-t' k) (θ (-r) ω)) ''
        K (θ (-t' k) (θ (-r) ω)), x (k + N) = φ r.toNNReal (θ (-r) ω) w := fun k ↦ by
      rcases hx (k + N) with ⟨z, hz, hxz⟩
      have hθ_eq : θ (-t (k + N)) ω = θ (-t' k) (θ (-r) ω) := by
        rw [← hθ.map_add (-r) (-t' k) ω, show -r + -t' k = -t (k + N) by dsimp [t']; ring]
      have ht_nn : (t (k + N)).toNNReal = (t' k).toNNReal + r.toNNReal := by
        rw [show t (k + N) = t' k + r by dsimp [t']; ring, Real.toNNReal_add (ht'0 k) hr_pos.le]
      refine ⟨φ (t' k).toNNReal (θ (-t' k) (θ (-r) ω)) z, ⟨z, hθ_eq ▸ hz, rfl⟩, ?_⟩
      rw [← hxz, ht_nn, hθ_eq, hφ.map_add (t' k).toNNReal r.toNNReal _ z,
        Real.coe_toNNReal (t' k) (ht'0 k), hθ.comp_neg (t' k) (θ (-r) ω)]
    choose w hw hxw using h_decomp
    rcases isPullbackAsymptoticallyCompactAt_iff.mp hac_r t' w ht'_top ht'0 hw with
      ⟨w₀, sub, hsub, hw_lim⟩
    exact ⟨φ r.toNNReal (θ (-r) ω) w₀, fun j ↦ sub j + N,
      fun _ _ hij ↦ Nat.add_lt_add_right (hsub hij) N,
      (((hφ.continuous r.toNNReal (θ (-r) ω)).tendsto w₀).comp hw_lim).congr
        fun j ↦ (hxw (sub j)).symm⟩
  let A : Ω → Set H := fun ω ↦ if ω ∈ Ω_inv then randomOmegaLimit θ φ K ω else ∅
  have hA_rand : IsRandomSet A := isRandomSet_iff.mpr fun x ↦ by
    rcases exists_measurable_infEDist_randomOmegaLimit hθ hφ
      hK_abs.isTemperedRandomSet.isRandomSet hK_closed hΩ_inv_ac
      (fun ω hω ↦ by
        filter_upwards [show ∀ᵐ s : ℝ ∂volume, θ (-s) ω ∈ Ω₀ from hω] with s hs_Ω₀ hs_nn
        rcases hΩ₀_P _ hs_Ω₀ with ⟨hs_ne, hs_abs, _⟩
        have hinv := (hΩ_inv_ac (θ (-s) ω) (hΩ_inv_shift (-s) hω)).image_randomOmegaLimit_eq
          hθ hφ s.toNNReal
        rw [Real.coe_toNNReal s hs_nn, hθ.comp_neg s ω] at hinv
        exact ⟨hs_ne,
          hinv ▸ image_mono (randomOmegaLimit_subset_of_absorbs (hK_closed _) hs_abs)⟩)
      x with ⟨G, hG_meas, hG_eq⟩
    have h_eq : (fun ω ↦ Metric.infEDist x (A ω)) = fun ω ↦ if ω ∈ Ω_inv then G ω else ⊤ := by
      ext ω; by_cases hω : ω ∈ Ω_inv
      · simp only [A, hω, ↓reduceIte]; exact hG_eq ω hω
      · simp [A, hω]
    rw [h_eq]; exact Measurable.ite hΩ_inv_meas hG_meas measurable_const
  have hA_cpt : IsCompactRandomSet A := isCompactRandomSet_iff.mpr ⟨hA_rand, fun ω ↦ by
    dsimp only [A]; split_ifs with hω
    · exact (hΩ_inv_ac ω hω).isCompact_randomOmegaLimit
    · exact isCompact_empty⟩
  have hA_inv : ∀ (t : ℝ≥0) (ω : Ω), φ t ω '' A ω = A (θ (t : ℝ) ω) := fun t ω ↦ by
    have hiff : ω ∈ Ω_inv ↔ θ (t : ℝ) ω ∈ Ω_inv :=
      ⟨fun h ↦ hΩ_inv_shift (t : ℝ) h, fun h ↦ hθ.neg_comp (t : ℝ) ω ▸ hΩ_inv_shift (-(t : ℝ)) h⟩
    by_cases hω : ω ∈ Ω_inv
    · simp only [A, hω, hiff.mp hω, ↓reduceIte]
      exact (hΩ_inv_ac ω hω).image_randomOmegaLimit_eq hθ hφ t
    · simp [A, hω, show θ (t : ℝ) ω ∉ Ω_inv from fun h ↦ hω (hiff.mpr h)]
  have hA_ae : A =ᵐ[μ] randomOmegaLimit θ φ K := by
    filter_upwards [hae_Ω_inv] with ω hω; simp [A, hω]
  have hA_strict : IsStrictGlobalRandomAttractor θ μ φ A :=
    isStrictGlobalRandomAttractor_iff.mpr ⟨hA_cpt, hA_inv, fun B hB ↦
      pullbackAttractsRandom_of_absorbs hθ hmp hφ
        (pullbackAttractsRandom_iff.mpr (by
          filter_upwards [hae_Ω_inv] with ω hω
          simp only [A, hω, ↓reduceIte]
          exact (hΩ_inv_ac ω hω).tendsto_hausdorffESemidist_randomOmegaLimit))
        (hK_abs.ae_absorbs hB)⟩
  exact ⟨A, hA_strict, hA_strict.isGlobalRandomAttractor, hA_ae,
    fun A' hA' ↦ hA'.ae_eq hmds hφ hA_strict.isGlobalRandomAttractor⟩

end RandomOmegaLimit

/-! ### 4. Random asymptotic nullity and Han–Shen–Zhou lattice attractor theorem -/

section RandomAsymptoticNullity

private lemma norm_sub_sum_single_lp_two_le {v : lp (fun _ : ℤ ↦ ℝ) 2} {I₀ : ℕ} {ε : ℝ}
    (hε : 0 ≤ ε) (htail : (∑' i : ℤ, if (I₀ : ℤ) < |i| then (v i) ^ 2 else 0) ≤ ε ^ 2) :
    ‖v - ∑ i : Finset.Icc (-(I₀ : ℤ)) (I₀ : ℤ), lp.single 2 i.val (v i.val)‖ ≤ ε := by
  let S : Finset ℤ := Finset.Icc (-(I₀ : ℤ)) (I₀ : ℤ)
  let s_fin : lp (fun _ : ℤ ↦ ℝ) 2 := ∑ i : S, lp.single 2 i.val (v i.val)
  let w : lp (fun _ : ℤ ↦ ℝ) 2 := v - s_fin
  refine lp.norm_le_of_tsum_le (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) hε ?_
  have hw_coord : ∀ j : ℤ, ‖w j‖ ^ (2 : ℝ≥0∞).toReal =
      if (I₀ : ℤ) < |j| then (v j) ^ 2 else 0 := fun j ↦ by
    have h_sub : w j = v j - ∑ i : S, (lp.single 2 i.val (v i.val) : lp (fun _ : ℤ ↦ ℝ) 2) j := by
      have h2 : s_fin j = ∑ i : S, (lp.single 2 i.val (v i.val) : lp (fun _ : ℤ ↦ ℝ) 2) j := by
        simpa [s_fin] using congr_fun (FunLike.coe_sum Finset.univ
          fun i : S ↦ (lp.single 2 i.val (v i.val) : lp (fun _ : ℤ ↦ ℝ) 2)) j
      exact (congr_fun (FunLike.coe_sub v s_fin) j).trans (congr_arg (v j - ·) h2)
    have h_rpow : ‖w j‖ ^ (2 : ℝ≥0∞).toReal = (w j) ^ 2 := by
      rw [show (2 : ℝ≥0∞).toReal = (2 : ℕ) by norm_num, Real.rpow_natCast]; exact sq_abs (w j)
    rw [h_rpow, h_sub]
    by_cases hj : (I₀ : ℤ) < |j|
    · have hjS : j ∉ S := by
        simp only [S, Finset.mem_Icc, not_and_or, not_le]
        rcases lt_abs.mp hj with h1 | h2 <;> [exact Or.inr h1; exact Or.inl (by linarith)]
      have hsum0 : (∑ i : S, (lp.single 2 i.val (v i.val) : lp (fun _ : ℤ ↦ ℝ) 2) j) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          rw [lp.single_apply, Pi.single_eq_of_ne (by rintro rfl; exact hjS i.property)]
      simp only [hj, ↓reduceIte, hsum0, sub_zero]
    · have hjS : j ∈ S := Finset.mem_Icc.mpr (abs_le.mp (not_lt.mp hj))
      have hsum_v : (∑ i : S, (lp.single 2 i.val (v i.val) : lp (fun _ : ℤ ↦ ℝ) 2) j) = v j := by
        rw [Finset.sum_eq_single (⟨j, hjS⟩ : S)]
        · rw [lp.single_apply, Pi.single_eq_same]
        · intro i _ hne; rw [lp.single_apply, Pi.single_eq_of_ne fun h ↦ hne (Subtype.ext h.symm)]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      simp only [hj, ↓reduceIte, hsum_v, sub_self, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow]
  rwa [tsum_congr hw_coord, show (2 : ℝ≥0∞).toReal = (2 : ℕ) by norm_num, Real.rpow_natCast]

private lemma exists_subseq_lp_of_tail_tight {x : ℕ → lp (fun _ : ℤ ↦ ℝ) 2}
    (hbdd : ∃ R : ℝ, 0 ≤ R ∧ ∀ᶠ n in atTop, ‖x n‖ ≤ R)
    (htail : ∀ ε : ℝ, 0 < ε → ∃ (N₀ I₀ : ℕ), ∀ n : ℕ, N₀ ≤ n →
      (∑' i : ℤ, if (I₀ : ℤ) < |i| then (x n i) ^ 2 else 0) ≤ ε ^ 2) :
    ∃ y : lp (fun _ : ℤ ↦ ℝ) 2, ∃ sub : ℕ → ℕ, StrictMono sub ∧
      Tendsto (x ∘ sub) atTop (𝓝 y) := by
  rcases hbdd with ⟨R, _, hR_ev⟩
  rcases eventually_atTop.mp hR_ev with ⟨N_R, hN_R⟩
  have htb : TotallyBounded (Set.range x) := by
    rw [Metric.totallyBounded_iff]; intro ε hε
    rcases htail (ε / 2) (half_pos hε) with ⟨N₀, I₀, hI₀⟩
    let M : ℕ := max N_R N₀
    let S : Finset ℤ := Finset.Icc (-(I₀ : ℤ)) (I₀ : ℤ)
    let Φ : (S → ℝ) → lp (fun _ : ℤ ↦ ℝ) 2 := fun c ↦ ∑ i : S, lp.single 2 i.val (c i)
    have hΦ_cont : Continuous Φ := continuous_finsetSum _ fun i _ ↦
      (lp.singleContinuousLinearMap ℝ (fun _ : ℤ ↦ ℝ) 2 i.val).continuous.comp (continuous_apply i)
    let Q : Set (S → ℝ) := Set.pi Set.univ fun _ : S ↦ Metric.closedBall (0 : ℝ) R
    have hQ_cpt : IsCompact (Φ '' Q) :=
      (isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 R).image hΦ_cont
    rcases Metric.totallyBounded_iff.mp hQ_cpt.totallyBounded (ε / 2) (half_pos hε) with
      ⟨t₁, ht₁_fin, ht₁_cov⟩
    refine ⟨(x '' Set.Iio M) ∪ t₁, ((Set.finite_Iio M).image x).union ht₁_fin, ?_⟩
    rintro _ ⟨n, rfl⟩
    by_cases hn : n < M
    · exact Set.mem_iUnion₂.mpr ⟨x n, Or.inl ⟨n, hn, rfl⟩, Metric.mem_ball_self hε⟩
    · have hnM : M ≤ n := not_lt.mp hn
      have hnR : ‖x n‖ ≤ R := hN_R n ((le_max_left N_R N₀).trans hnM)
      let c : S → ℝ := fun i ↦ x n i.val
      have hcQ : c ∈ Q := fun i _ ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (lp.norm_apply_le_norm (by norm_num) (x n) i.val).trans hnR
      rcases Set.mem_iUnion₂.mp (ht₁_cov ⟨c, hcQ, rfl⟩) with ⟨y, hyt₁, hy_dist⟩
      refine Set.mem_iUnion₂.mpr ⟨y, Or.inr hyt₁, ?_⟩
      rw [Metric.mem_ball] at hy_dist ⊢
      have h_tail : dist (x n) (Φ c) ≤ ε / 2 := dist_eq_norm (x n) (Φ c) ▸
        norm_sub_sum_single_lp_two_le (half_pos hε).le (hI₀ n ((le_max_right N_R N₀).trans hnM))
      exact (dist_triangle (x n) (Φ c) y).trans_lt
        ((add_lt_add_of_le_of_lt h_tail hy_dist).trans_eq (add_halves ε))
  rcases (isCompact_iff_totallyBounded_isComplete.mpr
    ⟨htb.closure, isClosed_closure.isComplete⟩).isSeqCompact
      (fun n ↦ subset_closure (Set.mem_range_self n)) with ⟨y, _, sub, hsub, hlim⟩
  exact ⟨y, sub, hsub, hlim⟩

/-- Pointwise **random asymptotic nullity** of `φ` on `K` at sample `ω`. -/
def IsRandomAsymptoticallyNullAt {Ω : Type*} (θ : ℝ → Ω → Ω)
    (φ : ℝ≥0 → Ω → lp (fun _ : ℤ ↦ ℝ) 2 → lp (fun _ : ℤ ↦ ℝ) 2)
    (K : Ω → Set (lp (fun _ : ℤ ↦ ℝ) 2)) (ω : Ω) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (T : ℝ) (I₀ : ℕ), 0 < T ∧ ∀ t : ℝ, T ≤ t → ∀ u ∈ K (θ (-t) ω),
    (∑' i : ℤ, if (I₀ : ℤ) < |i| then (φ t.toNNReal (θ (-t) ω) u i) ^ 2 else 0) ≤ ε ^ 2

lemma isRandomAsymptoticallyNullAt_def {Ω : Type*} (θ : ℝ → Ω → Ω)
    (φ : ℝ≥0 → Ω → lp (fun _ : ℤ ↦ ℝ) 2 → lp (fun _ : ℤ ↦ ℝ) 2)
    (K : Ω → Set (lp (fun _ : ℤ ↦ ℝ) 2)) (ω : Ω) :
    IsRandomAsymptoticallyNullAt θ φ K ω = (∀ ε : ℝ, 0 < ε → ∃ (T : ℝ) (I₀ : ℕ), 0 < T ∧
      ∀ t : ℝ, T ≤ t → ∀ u ∈ K (θ (-t) ω),
        (∑' i : ℤ, if (I₀ : ℤ) < |i| then (φ t.toNNReal (θ (-t) ω) u i) ^ 2 else 0) ≤ ε ^ 2) := by
  rfl

@[simp, grind =]
lemma isRandomAsymptoticallyNullAt_iff {Ω : Type*} {θ : ℝ → Ω → Ω}
    {φ : ℝ≥0 → Ω → lp (fun _ : ℤ ↦ ℝ) 2 → lp (fun _ : ℤ ↦ ℝ) 2}
    {K : Ω → Set (lp (fun _ : ℤ ↦ ℝ) 2)} {ω : Ω} :
    IsRandomAsymptoticallyNullAt θ φ K ω ↔ ∀ ε : ℝ, 0 < ε → ∃ (T : ℝ) (I₀ : ℕ), 0 < T ∧
      ∀ t : ℝ, T ≤ t → ∀ u ∈ K (θ (-t) ω),
        (∑' i : ℤ, if (I₀ : ℤ) < |i| then (φ t.toNNReal (θ (-t) ω) u i) ^ 2 else 0) ≤ ε ^ 2 :=
  Iff.rfl

/-- Subtype `tsum` form of `IsRandomAsymptoticallyNullAt` over `{i : ℤ // I₀ < |i|}`. -/
theorem isRandomAsymptoticallyNullAt_iff_subtype {Ω : Type*} {θ : ℝ → Ω → Ω}
    {φ : ℝ≥0 → Ω → lp (fun _ : ℤ ↦ ℝ) 2 → lp (fun _ : ℤ ↦ ℝ) 2}
    {K : Ω → Set (lp (fun _ : ℤ ↦ ℝ) 2)} {ω : Ω} :
    IsRandomAsymptoticallyNullAt θ φ K ω ↔ ∀ ε : ℝ, 0 < ε → ∃ (T : ℝ) (I₀ : ℕ), 0 < T ∧
      ∀ t : ℝ, T ≤ t → ∀ u ∈ K (θ (-t) ω),
        (∑' i : {i : ℤ // (I₀ : ℤ) < |i|}, (φ t.toNNReal (θ (-t) ω) u i.val) ^ 2) ≤ ε ^ 2 := by
  rw [isRandomAsymptoticallyNullAt_iff]
  have h_eq : ∀ (I₀ : ℕ) (g : ℤ → ℝ), (∑' i : {i : ℤ // (I₀ : ℤ) < |i|}, (g i.val) ^ 2) =
      ∑' i : ℤ, if (I₀ : ℤ) < |i| then (g i) ^ 2 else 0 := fun I₀ g ↦
    (tsum_subtype {i : ℤ | (I₀ : ℤ) < |i|} (fun i : ℤ ↦ (g i) ^ 2)).trans
      (tsum_congr fun i ↦ by simp [Set.indicator_apply])
  exact forall₂_congr fun _ _ ↦ exists_congr fun _ ↦ exists_congr fun I₀ ↦
    and_congr_right fun _ ↦ forall₂_congr fun t _ ↦ forall₂_congr fun u _ ↦ by
      rw [h_eq I₀ (fun i ↦ φ t.toNNReal (θ (-t) ω) u i)]

private lemma summable_tail_sq_lp_two (v : lp (fun _ : ℤ ↦ ℝ) 2) (I₀ : ℕ) :
    Summable (fun i : ℤ ↦ if (I₀ : ℤ) < |i| then (v i) ^ 2 else 0) := by
  have hsq : Summable (fun i : ℤ ↦ (v i) ^ 2) :=
    ((lp.memℓp v).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).congr fun i ↦ by
      rw [show (2 : ℝ≥0∞).toReal = (2 : ℕ) by norm_num, Real.rpow_natCast]; exact sq_abs (v i)
  exact Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
    (fun _ ↦ by split_ifs <;> [exact le_rfl; exact sq_nonneg _]) hsq

/-- Closure invariance of `IsRandomAsymptoticallyNullAt` when each `φ t ω'` is continuous. -/
theorem isRandomAsymptoticallyNullAt_closure_iff {Ω : Type*} {θ : ℝ → Ω → Ω}
    {φ : ℝ≥0 → Ω → lp (fun _ : ℤ ↦ ℝ) 2 → lp (fun _ : ℤ ↦ ℝ) 2}
    (hcont : ∀ (t : ℝ≥0) (ω' : Ω), Continuous (φ t ω'))
    {K : Ω → Set (lp (fun _ : ℤ ↦ ℝ) 2)} {ω : Ω} :
    IsRandomAsymptoticallyNullAt θ φ (fun ω' ↦ closure (K ω')) ω ↔
      IsRandomAsymptoticallyNullAt θ φ K ω := by
  refine ⟨fun h ↦ isRandomAsymptoticallyNullAt_iff.mpr fun ε hε ↦ ?_,
    fun h ↦ isRandomAsymptoticallyNullAt_iff.mpr fun ε hε ↦ ?_⟩
  · rcases isRandomAsymptoticallyNullAt_iff.mp h ε hε with ⟨T, I₀, hT, h_tail⟩
    exact ⟨T, I₀, hT, fun t ht u hu ↦ h_tail t ht u (subset_closure hu)⟩
  · rcases isRandomAsymptoticallyNullAt_iff.mp h ε hε with ⟨T, I₀, hT, h_tail⟩
    refine ⟨T, I₀, hT, fun t ht u hu ↦
      (summable_tail_sq_lp_two (φ t.toNNReal (θ (-t) ω) u) I₀).tsum_le_of_sum_le fun F ↦ ?_⟩
    rcases mem_closure_iff_seq_limit.mp hu with ⟨u_seq, hu_mem, hu_lim⟩
    have h_fsum_lim : Tendsto
        (fun k : ℕ ↦ ∑ i ∈ F,
          if (I₀ : ℤ) < |i| then (φ t.toNNReal (θ (-t) ω) (u_seq k) i) ^ 2 else 0)
        atTop (𝓝 (∑ i ∈ F,
          if (I₀ : ℤ) < |i| then (φ t.toNNReal (θ (-t) ω) u i) ^ 2 else 0)) := by
      refine tendsto_finsetSum F fun i _ ↦ ?_
      by_cases hi : (I₀ : ℤ) < |i|
      · simp only [hi, ↓reduceIte]
        exact ((((lp.evalCLM ℝ (fun _ : ℤ ↦ ℝ) 2 i).continuous.comp
          (hcont t.toNNReal (θ (-t) ω))).pow 2).tendsto u).comp hu_lim
      · simp [hi]
    exact le_of_tendsto h_fsum_lim (Eventually.of_forall fun k ↦
      ((summable_tail_sq_lp_two (φ t.toNNReal (θ (-t) ω) (u_seq k)) I₀).sum_le_tsum F
        fun _ _ ↦ by split_ifs <;> positivity).trans (h_tail t ht (u_seq k) (hu_mem k)))

/-- Almost-everywhere **random asymptotic nullity** of `φ` on `K` for `(θ, μ)`. -/
def IsRandomAsymptoticallyNull {Ω : Type*} [MeasurableSpace Ω] (θ : ℝ → Ω → Ω) (μ : Measure Ω)
    (φ : ℝ≥0 → Ω → lp (fun _ : ℤ ↦ ℝ) 2 → lp (fun _ : ℤ ↦ ℝ) 2)
    (K : Ω → Set (lp (fun _ : ℤ ↦ ℝ) 2)) : Prop := ∀ᵐ ω ∂μ, IsRandomAsymptoticallyNullAt θ φ K ω

lemma isRandomAsymptoticallyNull_def {Ω : Type*} [MeasurableSpace Ω] (θ : ℝ → Ω → Ω)
    (μ : Measure Ω) (φ : ℝ≥0 → Ω → lp (fun _ : ℤ ↦ ℝ) 2 → lp (fun _ : ℤ ↦ ℝ) 2)
    (K : Ω → Set (lp (fun _ : ℤ ↦ ℝ) 2)) :
    IsRandomAsymptoticallyNull θ μ φ K = ∀ᵐ ω ∂μ, IsRandomAsymptoticallyNullAt θ φ K ω := by rfl

@[simp, grind =]
lemma isRandomAsymptoticallyNull_iff {Ω : Type*} [MeasurableSpace Ω] {θ : ℝ → Ω → Ω}
    {μ : Measure Ω} {φ : ℝ≥0 → Ω → lp (fun _ : ℤ ↦ ℝ) 2 → lp (fun _ : ℤ ↦ ℝ) 2}
    {K : Ω → Set (lp (fun _ : ℤ ↦ ℝ) 2)} :
    IsRandomAsymptoticallyNull θ μ φ K ↔ ∀ᵐ ω ∂μ, IsRandomAsymptoticallyNullAt θ φ K ω := Iff.rfl

/-- Random asymptotic nullity at `ω` together with boundedness of `K ω` and eventual pullback
absorption into `closure (K ω)` implies pullback asymptotic compactness at `ω`. -/
theorem IsRandomAsymptoticallyNullAt.isPullbackAsymptoticallyCompactAt {Ω : Type*}
    {θ : ℝ → Ω → Ω} {φ : ℝ≥0 → Ω → lp (fun _ : ℤ ↦ ℝ) 2 → lp (fun _ : ℤ ↦ ℝ) 2}
    {K : Ω → Set (lp (fun _ : ℤ ↦ ℝ) 2)} {ω : Ω}
    (hnull : IsRandomAsymptoticallyNullAt θ φ K ω) (hbdd : Bornology.IsBounded (K ω))
    (habs : ∃ t₀ : ℝ, 0 ≤ t₀ ∧ ∀ t : ℝ, t₀ ≤ t →
      φ t.toNNReal (θ (-t) ω) '' K (θ (-t) ω) ⊆ closure (K ω)) :
    IsPullbackAsymptoticallyCompactAt θ φ K ω := by
  rw [isPullbackAsymptoticallyCompactAt_iff]; intro t x ht_top _ hx
  rcases hbdd.closure.subset_closedBall 0 with ⟨R, hR_sub⟩
  rcases habs with ⟨t₀, _, ht₀⟩
  refine exists_subseq_lp_of_tail_tight ⟨max R 0, le_max_right R 0, ?_⟩ fun ε hε ↦ ?_
  · filter_upwards [ht_top.eventually (eventually_ge_atTop t₀)] with n hn
    have hx_ball := hR_sub (ht₀ (t n) hn (hx n))
    rw [Metric.mem_closedBall, dist_zero_right] at hx_ball
    exact hx_ball.trans (le_max_left R 0)
  · rcases isRandomAsymptoticallyNullAt_iff.mp hnull ε hε with ⟨T, I₀, _, hT⟩
    rcases eventually_atTop.mp (ht_top.eventually (eventually_ge_atTop T)) with ⟨N₀, hN₀⟩
    refine ⟨N₀, I₀, fun n hn ↦ ?_⟩
    rcases hx n with ⟨u, hu, hxu⟩; simpa only [← hxu] using hT (t n) (hN₀ n hn) u hu

/-- Random asymptotic nullity at `ω` implies pullback asymptotic compactness of
`ω' ↦ closure (K ω')` at `ω`. -/
theorem IsRandomAsymptoticallyNullAt.isPullbackAsymptoticallyCompactAt_closure {Ω : Type*}
    {θ : ℝ → Ω → Ω} {φ : ℝ≥0 → Ω → lp (fun _ : ℤ ↦ ℝ) 2 → lp (fun _ : ℤ ↦ ℝ) 2}
    (hcont : ∀ (t : ℝ≥0) (ω' : Ω), Continuous (φ t ω'))
    {K : Ω → Set (lp (fun _ : ℤ ↦ ℝ) 2)} {ω : Ω}
    (hnull : IsRandomAsymptoticallyNullAt θ φ K ω) (hbdd : Bornology.IsBounded (K ω))
    (habs : ∃ t₀ : ℝ, 0 ≤ t₀ ∧ ∀ t : ℝ, t₀ ≤ t →
      φ t.toNNReal (θ (-t) ω) '' K (θ (-t) ω) ⊆ closure (K ω)) :
    IsPullbackAsymptoticallyCompactAt θ φ (fun ω' ↦ closure (K ω')) ω := by
  refine ((isRandomAsymptoticallyNullAt_closure_iff hcont).mpr
    hnull).isPullbackAsymptoticallyCompactAt hbdd.closure ?_
  rcases habs with ⟨t₀, ht₀, hsub⟩
  refine ⟨t₀, ht₀, fun t ht ↦ ?_⟩
  rw [closure_closure]
  exact (image_closure_subset_closure_image (hcont t.toNNReal (θ (-t) ω))).trans
    (closure_minimal (hsub t ht) isClosed_closure)

/-- **Strict Han–Shen–Zhou `ℓ²` global random attractor theorem**: if `K` is a pullback-absorbing
set on `lp (fun _ : ℤ ↦ ℝ) 2` that is nonempty everywhere, pullback absorbed into `closure (K ω)`
everywhere, and satisfies `IsRandomAsymptoticallyNullAt` everywhere, then `randomOmegaLimit θ φ K`
itself is a strict global random attractor. -/
theorem isStrictGlobalRandomAttractor_randomOmegaLimit_lp {Ω : Type*} [MeasurableSpace Ω]
    {θ : ℝ → Ω → Ω} {μ : Measure Ω}
    {φ : ℝ≥0 → Ω → lp (fun _ : ℤ ↦ ℝ) 2 → lp (fun _ : ℤ ↦ ℝ) 2}
    (hθ : IsMeasurableFlow θ) (hmp : IsFamilyMeasurePreserving θ μ)
    (hφ : let : MeasurableSpace (lp (fun _ : ℤ ↦ ℝ) 2) := borel (lp (fun _ : ℤ ↦ ℝ) 2)
      IsContinuousRDS θ φ)
    {K : Ω → Set (lp (fun _ : ℤ ↦ ℝ) 2)}
    (hK_abs : let : MeasurableSpace (lp (fun _ : ℤ ↦ ℝ) 2) := borel (lp (fun _ : ℤ ↦ ℝ) 2)
      IsPullbackAbsorbing θ μ φ K)
    (hK_ne : ∀ ω, (K ω).Nonempty)
    (hK_self : ∀ ω, ∃ t₀ : ℝ, 0 ≤ t₀ ∧ ∀ t : ℝ, t₀ ≤ t →
      φ t.toNNReal (θ (-t) ω) '' K (θ (-t) ω) ⊆ closure (K ω))
    (hK_null : ∀ ω, IsRandomAsymptoticallyNullAt θ φ K ω) :
    let : MeasurableSpace (lp (fun _ : ℤ ↦ ℝ) 2) := borel (lp (fun _ : ℤ ↦ ℝ) 2)
    IsStrictGlobalRandomAttractor θ μ φ (randomOmegaLimit θ φ K) := by
  let : MeasurableSpace (lp (fun _ : ℤ ↦ ℝ) 2) := borel (lp (fun _ : ℤ ↦ ℝ) 2)
  have : BorelSpace (lp (fun _ : ℤ ↦ ℝ) 2) := ⟨rfl⟩
  have : TopologicalSpace.SeparableSpace (lp (fun _ : ℤ ↦ ℝ) 2) :=
    lp.separableSpace (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  let Kcl : Ω → Set (lp (fun _ : ℤ ↦ ℝ) 2) := fun ω ↦ closure (K ω)
  have hKcl_self : ∀ ω, ∃ t₀ : ℝ, 0 ≤ t₀ ∧ ∀ t : ℝ, t₀ ≤ t →
      φ t.toNNReal (θ (-t) ω) '' Kcl (θ (-t) ω) ⊆ Kcl ω := fun ω ↦ by
    rcases hK_self ω with ⟨t₀, ht₀, hsub⟩
    exact ⟨t₀, ht₀, fun t ht ↦
      (image_closure_subset_closure_image (hφ.continuous t.toNNReal (θ (-t) ω))).trans
        (closure_minimal (hsub t ht) isClosed_closure)⟩
  have h_strict := isStrictGlobalRandomAttractor_randomOmegaLimit hθ hmp hφ
    hK_abs.closure (fun _ ↦ isClosed_closure) (fun ω ↦ (hK_ne ω).closure) hKcl_self fun ω ↦
      (hK_null ω).isPullbackAsymptoticallyCompactAt_closure hφ.continuous
        (hK_abs.isTemperedRandomSet.isBoundedRandomSet.isBounded ω) (hK_self ω)
  rwa [show randomOmegaLimit θ φ Kcl = randomOmegaLimit θ φ K from
    funext fun ω ↦ randomOmegaLimit_closure_eq hφ.continuous K ω] at h_strict

/-- **Han–Shen–Zhou `ℓ²` global random attractor theorem**: for any continuous RDS `φ` on
`lp (fun _ : ℤ ↦ ℝ) 2` over a metric dynamical system `(θ, μ)`, if `K` is a pullback-absorbing
random set (not necessarily closed) and `IsRandomAsymptoticallyNull θ μ φ K` holds, then `φ`
possesses a strict global random attractor equal `μ`-almost everywhere to `randomOmegaLimit θ φ K`
and unique up to `μ`-null sets. -/
theorem exists_isGlobalRandomAttractor_lp_of_asymptoticallyNull {Ω : Type*} [MeasurableSpace Ω]
    {θ : ℝ → Ω → Ω} {μ : Measure Ω}
    {φ : ℝ≥0 → Ω → lp (fun _ : ℤ ↦ ℝ) 2 → lp (fun _ : ℤ ↦ ℝ) 2}
    (hmds : IsMetricDynamicalSystem θ μ)
    (hφ : let : MeasurableSpace (lp (fun _ : ℤ ↦ ℝ) 2) := borel (lp (fun _ : ℤ ↦ ℝ) 2)
      IsContinuousRDS θ φ)
    {K : Ω → Set (lp (fun _ : ℤ ↦ ℝ) 2)}
    (hK_abs : let : MeasurableSpace (lp (fun _ : ℤ ↦ ℝ) 2) := borel (lp (fun _ : ℤ ↦ ℝ) 2)
      IsPullbackAbsorbing θ μ φ K)
    (hK_null : IsRandomAsymptoticallyNull θ μ φ K) :
    let : MeasurableSpace (lp (fun _ : ℤ ↦ ℝ) 2) := borel (lp (fun _ : ℤ ↦ ℝ) 2)
    ∃ A : Ω → Set (lp (fun _ : ℤ ↦ ℝ) 2), IsStrictGlobalRandomAttractor θ μ φ A ∧
      IsGlobalRandomAttractor θ μ φ A ∧ A =ᵐ[μ] randomOmegaLimit θ φ K ∧
      ∀ A' : Ω → Set (lp (fun _ : ℤ ↦ ℝ) 2), IsGlobalRandomAttractor θ μ φ A' → A' =ᵐ[μ] A := by
  let : MeasurableSpace (lp (fun _ : ℤ ↦ ℝ) 2) := borel (lp (fun _ : ℤ ↦ ℝ) 2)
  have : BorelSpace (lp (fun _ : ℤ ↦ ℝ) 2) := ⟨rfl⟩
  have : TopologicalSpace.SeparableSpace (lp (fun _ : ℤ ↦ ℝ) 2) :=
    lp.separableSpace (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  let Kcl : Ω → Set (lp (fun _ : ℤ ↦ ℝ) 2) := fun ω ↦ closure (K ω)
  have hKcl_ac : ∀ᵐ ω ∂μ, IsPullbackAsymptoticallyCompactAt θ φ Kcl ω := by
    filter_upwards [hK_abs.ae_absorbs hK_abs.isTemperedRandomSet,
      isRandomAsymptoticallyNull_iff.mp hK_null] with ω ⟨t₀, ht₀, habs⟩ hnull
    exact hnull.isPullbackAsymptoticallyCompactAt_closure hφ.continuous
      (hK_abs.isTemperedRandomSet.isBoundedRandomSet.isBounded ω)
      ⟨t₀, ht₀.le, fun t ht ↦ (habs t ht).trans subset_closure⟩
  rcases exists_isGlobalRandomAttractor_of_asymptoticallyCompact hmds hφ hK_abs.closure
    (fun _ ↦ isClosed_closure) hKcl_ac with ⟨A, hA_strict, hA_glob, hA_ae, hA_uniq⟩
  have h_om_eq : randomOmegaLimit θ φ Kcl = randomOmegaLimit θ φ K :=
    funext fun ω ↦ randomOmegaLimit_closure_eq hφ.continuous K ω
  exact ⟨A, hA_strict, hA_glob, h_om_eq ▸ hA_ae, hA_uniq⟩

end RandomAsymptoticNullity

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- For `0 < γ`, the constant unit closed ball is pullback absorbing for `expContractionRDS γ` on
any real normed space. -/
theorem isPullbackAbsorbing_closedBall_expContractionRDS {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (θ : ℝ → Ω → Ω) (μ : Measure Ω) {γ : ℝ}
    (hγ : 0 < γ) : IsPullbackAbsorbing θ μ (expContractionRDS (Ω := Ω) (E := E) γ)
      (fun _ ↦ Metric.closedBall (0 : E) 1) := by
  refine isPullbackAbsorbing_iff.mpr
    ⟨isTemperedRandomSet_const_of_isBounded θ μ Metric.isBounded_closedBall, fun B hB ↦ ?_⟩
  filter_upwards [hB.ae_tempered] with ω hω
  rcases eventually_atTop.mp (Metric.tendsto_nhds.mp (hω γ hγ) 1 zero_lt_one) with ⟨T, hT⟩
  refine ⟨max T 1, lt_of_lt_of_le zero_lt_one (le_max_right T 1), fun t ht ↦ ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have ht0 : 0 ≤ t := zero_le_one.trans ((le_max_right T 1).trans ht)
  have hlt := hT t ((le_max_left T 1).trans ht)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (mul_nonneg (Real.exp_pos _).le (realSetNormRadius_nonneg _))] at hlt
  rw [Metric.mem_closedBall, dist_zero_right, norm_expContractionRDS, Real.coe_toNNReal t ht0]
  exact (mul_le_mul_of_nonneg_left
    (norm_le_realSetNormRadius (hB.isBoundedRandomSet.isBounded _) hx)
    (Real.exp_pos _).le).trans hlt.le

/-- Positive witness: for `0 < γ`, the singleton `{0}` is a strict global random attractor for
`expContractionRDS γ` on any real normed space. -/
theorem isStrictGlobalRandomAttractor_expContractionRDS {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (θ : ℝ → Ω → Ω) (μ : Measure Ω) {γ : ℝ}
    (hγ : 0 < γ) : IsStrictGlobalRandomAttractor θ μ (expContractionRDS (Ω := Ω) (E := E) γ)
      (fun _ ↦ ({(0 : E)} : Set E)) := by
  refine isStrictGlobalRandomAttractor_iff.mpr
    ⟨isCompactRandomSet_const_of_isCompact isCompact_singleton, fun _ _ ↦ by simp,
      fun B hB ↦ pullbackAttractsRandom_iff.mpr ?_⟩
  filter_upwards [hB.ae_tempered] with ω hω
  have h_lim : Tendsto
      (fun t : ℝ ↦ ENNReal.ofReal (Real.exp (-γ * t) * realSetNormRadius (B (θ (-t) ω))))
      atTop (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp (hω γ hγ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_lim
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  refine Metric.hausdorffESemidist_le_iff.mpr ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [Metric.infEDist_singleton, edist_dist, dist_zero_right, norm_expContractionRDS,
    Real.coe_toNNReal t ht]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (norm_le_realSetNormRadius (hB.isBoundedRandomSet.isBounded _) hx) (Real.exp_pos _).le)

/-- On `lp (fun _ : ℤ ↦ ℝ) 2`, `expContractionRDS γ` (`0 < γ`) is random asymptotically null on
every tempered random set `K`. -/
theorem isRandomAsymptoticallyNull_expContractionRDS {Ω : Type*} [MeasurableSpace Ω]
    (θ : ℝ → Ω → Ω) (μ : Measure Ω) {γ : ℝ} (hγ : 0 < γ)
    {K : Ω → Set (lp (fun _ : ℤ ↦ ℝ) 2)} (hK : IsTemperedRandomSet θ μ K) :
    IsRandomAsymptoticallyNull θ μ (expContractionRDS γ) K := by
  rw [isRandomAsymptoticallyNull_iff]
  filter_upwards [hK.ae_tempered] with ω hω
  rw [isRandomAsymptoticallyNullAt_iff]; intro ε hε
  rcases eventually_atTop.mp (Metric.tendsto_nhds.mp (hω γ hγ) ε hε) with ⟨T, hT⟩
  refine ⟨max T 1, 0, lt_of_lt_of_le zero_lt_one (le_max_right T 1), fun t ht u hu ↦ ?_⟩
  have ht0 : 0 ≤ t := zero_le_one.trans ((le_max_right T 1).trans ht)
  have hlt := hT t ((le_max_left T 1).trans ht)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (mul_nonneg (Real.exp_pos _).le (realSetNormRadius_nonneg _))] at hlt
  let y : lp (fun _ : ℤ ↦ ℝ) 2 := expContractionRDS γ t.toNNReal (θ (-t) ω) u
  have hy_norm : ‖y‖ ≤ ε := by
    dsimp [y]; rw [norm_expContractionRDS, Real.coe_toNNReal t ht0]
    exact (mul_le_mul_of_nonneg_left
      (norm_le_realSetNormRadius (hK.isBoundedRandomSet.isBounded _) hu)
      (Real.exp_pos _).le).trans hlt.le
  have hy_sq : Summable (fun i : ℤ ↦ (y i) ^ 2) :=
    ((lp.memℓp y).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).congr fun i ↦ by
      rw [show (2 : ℝ≥0∞).toReal = (2 : ℕ) by norm_num, Real.rpow_natCast]; exact sq_abs (y i)
  let S_sum : ℝ := ∑' i : ℤ, (y i) ^ 2
  have h1 : (∑' i : ℤ, if (0 : ℤ) < |i| then (y i) ^ 2 else 0) ≤ S_sum :=
    Summable.tsum_le_tsum (fun _ ↦ by split_ifs <;> [exact le_rfl; exact sq_nonneg _])
      (summable_tail_sq_lp_two y 0) hy_sq
  have hcongr : (∑' i : ℤ, ‖y i‖ ^ (2 : ℝ≥0∞).toReal) = S_sum :=
    tsum_congr fun i ↦ by
      rw [show (2 : ℝ≥0∞).toReal = (2 : ℕ) by norm_num, Real.rpow_natCast]; exact sq_abs (y i)
  have hy_eq : ‖y‖ = √S_sum :=
    (lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) y).trans
      (by rw [hcongr, show (1 : ℝ) / (2 : ℝ≥0∞).toReal = 1 / 2 by norm_num, Real.sqrt_eq_rpow])
  have h2 : S_sum = ‖y‖ ^ 2 := by rw [hy_eq, Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _)]
  exact (h1.trans_eq h2).trans (pow_le_pow_left₀ (norm_nonneg y) hy_norm 2)

/-- Negative sharpness witness: on any nontrivial real normed space `E` and nonzero measure `μ`,
the zero-rate cocycle `expContractionRDS 0` admits no global random attractor. -/
theorem not_exists_isGlobalRandomAttractor_expContractionRDS_zero {Ω E : Type*}
    [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    (θ : ℝ → Ω → Ω) (μ : Measure Ω) [NeZero μ] :
    ¬ ∃ A : Ω → Set E, IsGlobalRandomAttractor θ μ (expContractionRDS (Ω := Ω) (E := E) 0) A := by
  rintro ⟨A, hA⟩
  rcases exists_ne (0 : E) with ⟨v, hv⟩
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hmem_all : ∀ n : ℕ, ∀ᵐ ω ∂μ, (n : ℝ) • v ∈ closure (A ω) := fun n ↦ by
    have htemp := isTemperedRandomSet_const_of_isBounded θ μ
      (Bornology.isBounded_singleton (x := (n : ℝ) • v))
    filter_upwards [pullbackAttractsRandom_iff.mp (hA.pullbackAttracts htemp)] with ω hω
    exact Metric.mem_closure_iff_infEDist_zero.mpr
      (tendsto_nhds_unique tendsto_const_nhds (hω.congr fun t ↦ by simp))
  have hae : ∀ᵐ ω ∂μ, IsCompact (A ω) ∧ ∀ n : ℕ, (n : ℝ) • v ∈ closure (A ω) := by
    filter_upwards [hA.isAECompactRandomSet.ae_isCompact, ae_all_iff.mpr hmem_all] with ω hc hm
    exact ⟨hc, hm⟩
  have : (ae μ).NeBot := ae_neBot.mpr (NeZero.ne μ)
  rcases hae.exists with ⟨ω, hcpt, hmem⟩
  rcases hcpt.isBounded.subset_closedBall 0 with ⟨R, hR⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (max R 0 / ‖v‖)
  have hn_mem : (n : ℝ) • v ∈ Metric.closedBall 0 R := hR (hcpt.isClosed.closure_eq ▸ hmem n)
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_natCast] at hn_mem
  linarith [(div_lt_iff₀ hv_pos).mp hn, le_max_left R 0]

end Witnesses

end Dynamics.Random
