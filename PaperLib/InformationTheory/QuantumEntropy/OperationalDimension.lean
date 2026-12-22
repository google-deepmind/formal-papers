module

public import Mathlib.Analysis.Convex.Cone.Basic
public import Mathlib.Analysis.Convex.Cone.InnerDual
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Convex.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Operational and Information Dimension in Generalized Probabilistic Theories

This module develops the convex-cone state-effect framework for finite-outcome measurements,
distinguishability, and pairwise distinguishability in generalized probabilistic theories (GPTs)
under standard Lean axioms:

1. **State-effect spaces** (`QuantumInformation.StateEffectSpace`): a real inner product space `V`
   equipped with pointed convex cones `stateCone` and `effectCone` and an order unit `unit`
   such that `⟪e, ω⟫_ℝ ≥ 0` for all `ω ∈ stateCone` and `e ∈ effectCone`, together with the
   Hilbert-space dual-cone constructor `StateEffectSpace.ofProperCone`.
2. **Normalized states, effects, and measurements**: `StateEffectSpace.IsNormalizedState`,
   `StateEffectSpace.normalizedStates`, `StateEffectSpace.IsEffect`, and
   `StateEffectSpace.IsMeasurement`, with unit-interval probability bounds and coarse-graining
   identities.
3. **Full and pairwise distinguishability**: `StateEffectSpace.IsDistinguishable` and
   `StateEffectSpace.IsPairwiseDistinguishable`, proving injectivity, pullback along injections,
   coarse-graining from full to pairwise distinguishability, equivalence with binary
   (`Bool`-indexed) measurements, and convex-polytope vertex upper bounds
   (`card_isPairwiseDistinguishable_le_of_exists_convexCombo`).
4. **Operational and information dimension**: `StateEffectSpace.HasOperationalDim`,
   `StateEffectSpace.operationalDim`, `StateEffectSpace.HasInformationDim`, and
   `StateEffectSpace.informationDim`, establishing uniqueness and the inequality `d₁ ≤ d₂`
   between operational dimension `d₁` and information dimension `d₂`.
5. **Classical simplex systems**: `StateEffectSpace.classicalSimplexStateEffectSpace` and
   `StateEffectSpace.classicalBitStateEffectSpace`, proving that the `d`-level classical simplex
   state-effect space has both operational dimension and information dimension equal to `d`.

## Main declarations

- `QuantumInformation.StateEffectSpace`, `QuantumInformation.StateEffectSpace.ofProperCone`.
- `QuantumInformation.StateEffectSpace.IsNormalizedState`,
  `QuantumInformation.StateEffectSpace.normalizedStates`,
  `QuantumInformation.StateEffectSpace.IsEffect`,
  `QuantumInformation.StateEffectSpace.IsMeasurement`.
- `QuantumInformation.StateEffectSpace.IsDistinguishable`,
  `QuantumInformation.StateEffectSpace.IsPairwiseDistinguishable`,
  `QuantumInformation.StateEffectSpace.isPairwiseDistinguishable_iff_binaryMeasurement`,
  `QuantumInformation.StateEffectSpace.card_isPairwiseDistinguishable_le_of_exists_convexCombo`.
- `QuantumInformation.StateEffectSpace.HasOperationalDim`,
  `QuantumInformation.StateEffectSpace.operationalDim`,
  `QuantumInformation.StateEffectSpace.HasInformationDim`,
  `QuantumInformation.StateEffectSpace.informationDim`,
  `QuantumInformation.StateEffectSpace.operationalDim_le_informationDim_of_has`.
- `QuantumInformation.StateEffectSpace.classicalSimplexStateEffectSpace`,
  `QuantumInformation.StateEffectSpace.hasInformationDim_classicalSimplex`,
  `QuantumInformation.StateEffectSpace.hasOperationalDim_classicalSimplex`,
  `QuantumInformation.StateEffectSpace.classicalBitStateEffectSpace`,
  `QuantumInformation.StateEffectSpace.hasInformationDim_classicalBit`,
  `QuantumInformation.StateEffectSpace.hasOperationalDim_classicalBit`.

## References

* Sahil Gopalkrishna Naik, Edwin Peter Lobo, Samrat Sen, Ramkrishna Patra, Mir Alimuddin, et
  al., *Composition of multipartite quantum systems: perspective from time-like paradigm*,
  arXiv:2107.08675 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped InnerProductSpace

namespace QuantumInformation

/-! ### 1. State-effect spaces -/

/-- A state-effect space over a real inner product space `V`, consisting of pointed convex cones
of unnormalized states and unnormalized effects together with an order unit `unit` pairing
nonnegatively with all cone elements. -/
@[ext]
structure StateEffectSpace (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  /-- The convex cone of unnormalized states. -/
  stateCone : ConvexCone ℝ V
  /-- The convex cone of unnormalized effects. -/
  effectCone : ConvexCone ℝ V
  /-- The deterministic unit effect normalizing states. -/
  unit : V
  /-- The state cone contains the zero vector. -/
  pointed_stateCone : stateCone.Pointed
  /-- The effect cone contains the zero vector. -/
  pointed_effectCone : effectCone.Pointed
  /-- Pairing any state with any effect yields a nonnegative real number. -/
  inner_nonneg : ∀ ⦃ω e : V⦄, ω ∈ stateCone → e ∈ effectCone → 0 ≤ ⟪e, ω⟫_ℝ
  /-- The unit effect belongs to the effect cone. -/
  unit_mem : unit ∈ effectCone

namespace StateEffectSpace

/-- Construct a `StateEffectSpace` from a proper cone `K` in a real Hilbert space and an element
`u` in its inner dual cone `ProperCone.innerDual K`. -/
noncomputable def ofProperCone {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] (K : ProperCone ℝ V) (u : V) (hu : u ∈ ProperCone.innerDual (K : Set V)) :
    StateEffectSpace V where
  stateCone := K.toPointedCone.toConvexCone
  effectCone := (ProperCone.innerDual (K : Set V)).toPointedCone.toConvexCone
  unit := u
  pointed_stateCone := K.pointed_toConvexCone
  pointed_effectCone := (ProperCone.innerDual (K : Set V)).pointed_toConvexCone
  inner_nonneg := fun _ e hω he => by
    rw [real_inner_comm]
    exact ProperCone.mem_innerDual.mp he hω
  unit_mem := hu

/-- The state cone of `ofProperCone K u hu` is `K`. -/
@[simp]
theorem ofProperCone_stateCone {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] (K : ProperCone ℝ V) (u : V) (hu : u ∈ ProperCone.innerDual (K : Set V)) :
    (ofProperCone K u hu).stateCone = K := by
  rfl

/-- The effect cone of `ofProperCone K u hu` is the inner dual cone of `K`. -/
@[simp]
theorem ofProperCone_effectCone {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] (K : ProperCone ℝ V) (u : V) (hu : u ∈ ProperCone.innerDual (K : Set V)) :
    (ofProperCone K u hu).effectCone = PointedCone.dual (innerₗ V) (K : Set V) := by
  rfl

/-- Membership in the effect cone of `ofProperCone K u hu` is membership in
`ProperCone.innerDual K`. -/
theorem mem_ofProperCone_effectCone_iff {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] (K : ProperCone ℝ V) (u : V) (hu : u ∈ ProperCone.innerDual (K : Set V))
    {e : V} :
    e ∈ (ofProperCone K u hu).effectCone ↔ e ∈ ProperCone.innerDual (K : Set V) := by
  rfl

/-- The unit effect of `ofProperCone K u hu` is `u`. -/
@[simp]
theorem ofProperCone_unit {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] (K : ProperCone ℝ V) (u : V) (hu : u ∈ ProperCone.innerDual (K : Set V)) :
    (ofProperCone K u hu).unit = u := by
  rfl

section Basic

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (S : StateEffectSpace V)

/-- The zero vector lies in `S.stateCone`. -/
@[simp]
theorem zero_mem_stateCone : (0 : V) ∈ S.stateCone :=
  S.pointed_stateCone

/-- The zero vector lies in `S.effectCone`. -/
@[simp]
theorem zero_mem_effectCone : (0 : V) ∈ S.effectCone :=
  S.pointed_effectCone

/-- Nonnegative scalar multiples of elements in `S.stateCone` remain in `S.stateCone`. -/
theorem smul_mem_stateCone {c : ℝ} (hc : 0 ≤ c) {ω : V} (hω : ω ∈ S.stateCone) :
    c • ω ∈ S.stateCone := by
  rcases hc.eq_or_lt with rfl | hc
  · simp
  · exact S.stateCone.smul_mem hc hω

/-- Nonnegative scalar multiples of elements in `S.effectCone` remain in `S.effectCone`. -/
theorem smul_mem_effectCone {c : ℝ} (hc : 0 ≤ c) {e : V} (he : e ∈ S.effectCone) :
    c • e ∈ S.effectCone := by
  rcases hc.eq_or_lt with rfl | hc
  · simp
  · exact S.effectCone.smul_mem hc he

/-! ### 2. Normalized states, effects, and measurements -/

/-- A vector `ω : V` is a normalized state of `S` if `ω ∈ S.stateCone` and `⟪S.unit, ω⟫_ℝ = 1`. -/
def IsNormalizedState (ω : V) : Prop :=
  ω ∈ S.stateCone ∧ ⟪S.unit, ω⟫_ℝ = 1

/-- Definitional expansion of `StateEffectSpace.IsNormalizedState`. -/
theorem isNormalizedState_def (ω : V) :
  S.IsNormalizedState ω = (ω ∈ S.stateCone ∧ ⟪S.unit, ω⟫_ℝ = 1) := by
  rfl

/-- Unfolding equivalence for `StateEffectSpace.IsNormalizedState`. -/
@[simp, grind =]
theorem isNormalizedState_iff (ω : V) :
    S.IsNormalizedState ω ↔ ω ∈ S.stateCone ∧ ⟪S.unit, ω⟫_ℝ = 1 := by
  rfl

/-- The set of normalized states of `S`. -/
def normalizedStates : Set V :=
  {ω | S.IsNormalizedState ω}

/-- Definitional expansion of `StateEffectSpace.normalizedStates`. -/
theorem normalizedStates_def :
    S.normalizedStates = {ω | S.IsNormalizedState ω} := by
  rfl

/-- Membership characterization for `StateEffectSpace.normalizedStates`. -/
@[simp, grind =]
theorem mem_normalizedStates (ω : V) : ω ∈ S.normalizedStates ↔ S.IsNormalizedState ω := by
  rfl

/-- The set of normalized states of `S` is convex. -/
theorem convex_normalizedStates : Convex ℝ S.normalizedStates := by
  rw [convex_iff_forall_pos]
  rintro x hx y hy a b ha hb hab
  rw [mem_normalizedStates, isNormalizedState_iff] at hx hy ⊢
  refine ⟨S.stateCone.add_mem (S.stateCone.smul_mem ha hx.1) (S.stateCone.smul_mem hb hy.1), ?_⟩
  rw [inner_add_right, inner_smul_right, inner_smul_right, hx.2, hy.2, mul_one, mul_one, hab]

/-- A vector `e : V` is an effect of `S` if both `e` and `S.unit - e` lie in `S.effectCone`. -/
def IsEffect (e : V) : Prop :=
  e ∈ S.effectCone ∧ S.unit - e ∈ S.effectCone

/-- Definitional expansion of `StateEffectSpace.IsEffect`. -/
theorem isEffect_def (e : V) :
    S.IsEffect e = (e ∈ S.effectCone ∧ S.unit - e ∈ S.effectCone) := by
  rfl

/-- Unfolding equivalence for `StateEffectSpace.IsEffect`. -/
@[grind =]
theorem isEffect_iff (e : V) :
    S.IsEffect e ↔ e ∈ S.effectCone ∧ S.unit - e ∈ S.effectCone := by
  rfl

/-- The zero vector is an effect. -/
@[simp]
theorem isEffect_zero : S.IsEffect 0 := by
  rw [isEffect_iff]
  exact ⟨S.zero_mem_effectCone, by simpa using S.unit_mem⟩

/-- The unit vector `S.unit` is an effect. -/
@[simp]
theorem isEffect_unit : S.IsEffect S.unit := by
  rw [isEffect_iff]
  exact ⟨S.unit_mem, by simp⟩

/-- Complementing an effect by subtracting from `S.unit` preserves the effect property. -/
@[simp, grind =]
theorem isEffect_unit_sub_iff (e : V) : S.IsEffect (S.unit - e) ↔ S.IsEffect e := by
  simp [isEffect_iff, sub_sub_cancel, and_comm]

/-- Any effect pairs nonnegatively with any element of the state cone. -/
theorem inner_nonneg_of_isEffect {e ω : V} (he : S.IsEffect e) (hω : ω ∈ S.stateCone) :
    0 ≤ ⟪e, ω⟫_ℝ :=
  S.inner_nonneg hω (S.isEffect_iff e |>.mp he).1

/-- Any effect pairs to at most `1` with any normalized state. -/
theorem inner_le_one_of_isEffect {e ω : V} (he : S.IsEffect e) (hω : S.IsNormalizedState ω) :
    ⟪e, ω⟫_ℝ ≤ 1 := by
  rw [isEffect_iff] at he
  rw [isNormalizedState_iff] at hω
  have h : 0 ≤ ⟪S.unit - e, ω⟫_ℝ := S.inner_nonneg hω.1 he.2
  rw [inner_sub_left, hω.2, sub_nonneg] at h
  exact h

/-- Any effect pairs with any normalized state to a value in `[0, 1]`. -/
theorem inner_mem_Icc_of_isEffect {e ω : V} (he : S.IsEffect e) (hω : S.IsNormalizedState ω) :
    ⟪e, ω⟫_ℝ ∈ Set.Icc 0 1 :=
  ⟨S.inner_nonneg_of_isEffect he (S.isNormalizedState_iff ω |>.mp hω).1,
    S.inner_le_one_of_isEffect he hω⟩

/-- A finite family `e : ι → V` is a measurement if each `e i` is an effect and
`∑ i, e i = S.unit`. -/
def IsMeasurement {ι : Type*} [Fintype ι] (e : ι → V) : Prop :=
  (∀ i, S.IsEffect (e i)) ∧ ∑ i, e i = S.unit

/-- Definitional expansion of `StateEffectSpace.IsMeasurement`. -/
theorem isMeasurement_def {ι : Type*} [Fintype ι] (e : ι → V) :
    S.IsMeasurement e = ((∀ i, S.IsEffect (e i)) ∧ ∑ i, e i = S.unit) := by
  rfl

/-- Unfolding equivalence for `StateEffectSpace.IsMeasurement`. -/
@[simp, grind =]
theorem isMeasurement_iff {ι : Type*} [Fintype ι] (e : ι → V) :
    S.IsMeasurement e ↔ (∀ i, S.IsEffect (e i)) ∧ ∑ i, e i = S.unit := by
  rfl

private theorem sum_mem_effectCone {ι : Type*} (s : Finset ι) {e : ι → V}
    (he : ∀ i ∈ s, e i ∈ S.effectCone) : ∑ i ∈ s, e i ∈ S.effectCone := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact S.effectCone.add_mem (he a (Finset.mem_insert_self a s))
      (ih fun i hi => he i (Finset.mem_insert_of_mem hi))

/-- Any finite family of elements in `S.effectCone` summing to `S.unit` forms a valid
measurement. -/
theorem isMeasurement_of_mem_effectCone_sum_eq {ι : Type*} [Fintype ι] {e : ι → V}
    (he : ∀ i, e i ∈ S.effectCone) (hsum : ∑ i, e i = S.unit) : S.IsMeasurement e := by
  classical
  rw [isMeasurement_iff]
  refine ⟨fun i => (S.isEffect_iff _).mpr ⟨he i, ?_⟩, hsum⟩
  have hsub : S.unit - e i = ∑ j ∈ Finset.univ.erase i, e j := by
    rw [← hsum, Finset.sum_erase_eq_sub (Finset.mem_univ i)]
  rw [hsub]
  exact S.sum_mem_effectCone _ fun j _ => he j

/-- Outcome probabilities of any measurement on a normalized state sum to `1`. -/
theorem sum_inner_eq_one_of_isMeasurement {ι : Type*} [Fintype ι] {e : ι → V}
    (he : S.IsMeasurement e) {ω : V} (hω : S.IsNormalizedState ω) :
    ∑ i, ⟪e i, ω⟫_ℝ = 1 := by
  rw [isMeasurement_iff] at he
  rw [isNormalizedState_iff] at hω
  rw [← sum_inner, he.2, hω.2]

/-- Characterization of binary (`Bool`-indexed) measurements in `S`. -/
theorem isMeasurement_bool_iff (e : Bool → V) :
    S.IsMeasurement e ↔ S.IsEffect (e true) ∧ e false = S.unit - e true := by
  rw [isMeasurement_iff, Fintype.sum_bool]
  constructor
  · rintro ⟨heff, hsum⟩
    exact ⟨heff true, eq_sub_of_add_eq' hsum⟩
  · rintro ⟨htrue, hfalse⟩
    refine ⟨fun b => ?_, by rw [hfalse, add_sub_cancel]⟩
    cases b
    · rw [hfalse, isEffect_unit_sub_iff]
      exact htrue
    · exact htrue

/-! ### 3. Full and pairwise distinguishability -/

/-- A finite family `ω : ι → V` of normalized states is distinguishable if there exists a
measurement `e : ι → V` such that `⟪e i, ω j⟫_ℝ = 1` for `i = j` and `0` otherwise. -/
def IsDistinguishable {ι : Type*} [Fintype ι] (ω : ι → V) : Prop := by
  classical
  exact (∀ i, S.IsNormalizedState (ω i)) ∧
    ∃ e : ι → V, S.IsMeasurement e ∧ ∀ i j, ⟪e i, ω j⟫_ℝ = if i = j then 1 else 0

/-- Unfolding equivalence for `StateEffectSpace.IsDistinguishable`. -/
@[simp, grind =]
theorem isDistinguishable_iff {ι : Type*} [Fintype ι] (ω : ι → V) :
    S.IsDistinguishable ω ↔ by
      classical
      exact (∀ i, S.IsNormalizedState (ω i)) ∧
        ∃ e : ι → V, S.IsMeasurement e ∧ ∀ i j, ⟪e i, ω j⟫_ℝ = if i = j then 1 else 0 := by
  rfl

/-- A family `ω : ι → V` of normalized states is pairwise distinguishable if for every distinct
pair `i ≠ j` there is an effect `e` satisfying `⟪e, ω i⟫_ℝ = 1` and `⟪e, ω j⟫_ℝ = 0`. -/
def IsPairwiseDistinguishable {ι : Type*} (ω : ι → V) : Prop :=
  (∀ i, S.IsNormalizedState (ω i)) ∧
    ∀ ⦃i j : ι⦄, i ≠ j → ∃ e : V, S.IsEffect e ∧ ⟪e, ω i⟫_ℝ = 1 ∧ ⟪e, ω j⟫_ℝ = 0

/-- Unfolding equivalence for `StateEffectSpace.IsPairwiseDistinguishable`. -/
@[simp, grind =]
theorem isPairwiseDistinguishable_iff {ι : Type*} (ω : ι → V) :
    S.IsPairwiseDistinguishable ω ↔
      (∀ i, S.IsNormalizedState (ω i)) ∧
        ∀ ⦃i j : ι⦄, i ≠ j → ∃ e : V, S.IsEffect e ∧ ⟪e, ω i⟫_ℝ = 1 ∧ ⟪e, ω j⟫_ℝ = 0 := by
  rfl

variable {S}

/-- Any pairwise distinguishable family of states is injective. -/
theorem IsPairwiseDistinguishable.injective {ι : Type*} {ω : ι → V}
    (hω : S.IsPairwiseDistinguishable ω) : Function.Injective ω := by
  rw [isPairwiseDistinguishable_iff] at hω
  intro i j hij
  by_contra hne
  obtain ⟨e, _, hi, hj⟩ := hω.2 hne
  rw [hij, hj] at hi
  exact zero_ne_one hi

/-- Pulling back a pairwise distinguishable family along an injective map preserves pairwise
distinguishability. -/
theorem IsPairwiseDistinguishable.comp_injective {ι ι' : Type*} {ω : ι → V}
    (hω : S.IsPairwiseDistinguishable ω) {f : ι' → ι} (hf : Function.Injective f) :
    S.IsPairwiseDistinguishable (ω ∘ f) := by
  rw [isPairwiseDistinguishable_iff] at hω ⊢
  exact ⟨fun i => hω.1 (f i), fun _ _ hij => hω.2 (hf.ne hij)⟩

variable (S)

/-- Pairwise distinguishability is equivalent to the existence of a binary (`Bool`-indexed)
measurement for each ordered pair of distinct indices. -/
theorem isPairwiseDistinguishable_iff_binaryMeasurement {ι : Type*} (ω : ι → V) :
    S.IsPairwiseDistinguishable ω ↔
      (∀ i, S.IsNormalizedState (ω i)) ∧
        ∀ ⦃i j : ι⦄, i ≠ j →
          ∃ e : Bool → V, S.IsMeasurement e ∧ ⟪e true, ω i⟫_ℝ = 1 ∧ ⟪e false, ω j⟫_ℝ = 1 := by
  rw [isPairwiseDistinguishable_iff]
  refine and_congr_right fun hnorm => ?_
  refine forall₃_congr fun i j _ => ?_
  have hnj : ⟪S.unit, ω j⟫_ℝ = 1 := (S.isNormalizedState_iff _ |>.mp (hnorm j)).2
  constructor
  · rintro ⟨e₀, he₀, hi, hj⟩
    refine ⟨fun b => if b then e₀ else S.unit - e₀, ?_, ?_⟩
    · rw [S.isMeasurement_bool_iff]
      exact ⟨he₀, rfl⟩
    · simp only [↓reduceIte, Bool.false_eq_true, inner_sub_left, hnj, hi, hj, sub_zero,
        and_self]
  · rintro ⟨e, he, hi, hj⟩
    rw [S.isMeasurement_bool_iff] at he
    refine ⟨e true, he.1, hi, ?_⟩
    rw [he.2, inner_sub_left, hnj, sub_eq_iff_eq_add] at hj
    linarith

variable {S}

/-- Any distinguishable family of states is pairwise distinguishable by coarse-graining `e i` and
`S.unit - e i`. -/
theorem IsDistinguishable.isPairwiseDistinguishable {ι : Type*} [Fintype ι] {ω : ι → V}
    (hω : S.IsDistinguishable ω) : S.IsPairwiseDistinguishable ω := by
  classical
  rw [isDistinguishable_iff] at hω
  rw [S.isPairwiseDistinguishable_iff_binaryMeasurement]
  refine ⟨hω.1, fun i j hij => ?_⟩
  obtain ⟨e, he, hinner⟩ := hω.2
  rw [isMeasurement_iff] at he
  refine ⟨fun b => if b then e i else S.unit - e i, ?_, ?_⟩
  · rw [S.isMeasurement_bool_iff]
    exact ⟨he.1 i, rfl⟩
  · have hii : ⟪e i, ω i⟫_ℝ = 1 := by simpa using hinner i i
    have hij' : ⟪e i, ω j⟫_ℝ = 0 := by simpa [hij] using hinner i j
    have hnj : ⟪S.unit, ω j⟫_ℝ = 1 := (S.isNormalizedState_iff _ |>.mp (hω.1 j)).2
    simp [inner_sub_left, hnj, hii, hij']

/-- Convex-polytope vertex bound for pairwise distinguishability: if every normalized state of `S`
is a convex combination of a finite family `v : κ → V` of normalized states, then any finite
pairwise distinguishable family `ω : ι → V` in `S` has cardinality at most `Fintype.card κ`.
-/
theorem card_isPairwiseDistinguishable_le_of_exists_convexCombo {ι κ : Type*} [Fintype ι]
    [Fintype κ] {v : κ → V} (hv : ∀ k, S.IsNormalizedState (v k))
    (hgen : ∀ x, S.IsNormalizedState x →
      ∃ w : κ → ℝ, (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 ∧ x = ∑ k, w k • v k)
    {ω : ι → V} (hω : S.IsPairwiseDistinguishable ω) :
    Fintype.card ι ≤ Fintype.card κ := by
  classical
  rw [isPairwiseDistinguishable_iff] at hω
  choose w hw0 hw1 hweq using fun i : ι => hgen (ω i) (hω.1 i)
  have hex : ∀ i : ι, ∃ k : κ, 0 < w i k := by
    intro i
    by_contra! hle
    have hsum_le : ∑ k : κ, w i k ≤ 0 := Finset.sum_nonpos fun k _ => hle k
    linarith [hw1 i]
  choose f hf using hex
  suffices hinj : Function.Injective f by
    exact Fintype.card_le_of_injective f hinj
  intro i j hij
  by_contra hne
  obtain ⟨e, he, hei, hej⟩ := hω.2 hne
  have he_nonneg : ∀ k : κ, 0 ≤ ⟪e, v k⟫_ℝ := fun k =>
    S.inner_nonneg_of_isEffect he (S.isNormalizedState_iff _ |>.mp (hv k)).1
  have he_le_one : ∀ k : κ, ⟪e, v k⟫_ℝ ≤ 1 := fun k =>
    S.inner_le_one_of_isEffect he (hv k)
  have hsum_j : ∑ k : κ, w j k * ⟪e, v k⟫_ℝ = 0 := by
    rw [← hej, hweq j, inner_sum]
    exact Finset.sum_congr rfl fun k _ => (inner_smul_right _ _ _).symm
  have hterm_j0 : w j (f j) * ⟪e, v (f j)⟫_ℝ = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_nonneg (hw0 j k) (he_nonneg k)).mp hsum_j
      (f j) (Finset.mem_univ _)
  have he_fj_zero : ⟪e, v (f j)⟫_ℝ = 0 :=
    (mul_eq_zero.mp hterm_j0).resolve_left (hf j).ne'
  have hsum_i : ∑ k : κ, w i k * (1 - ⟪e, v k⟫_ℝ) = 0 := by
    have h1 : ∑ k : κ, w i k * ⟪e, v k⟫_ℝ = 1 := by
      rw [← hei, hweq i, inner_sum]
      exact Finset.sum_congr rfl fun k _ => (inner_smul_right _ _ _).symm
    calc
      ∑ k : κ, w i k * (1 - ⟪e, v k⟫_ℝ)
          = (∑ k : κ, w i k) - ∑ k : κ, w i k * ⟪e, v k⟫_ℝ := by
              simp [mul_sub, Finset.sum_sub_distrib]
      _ = 1 - 1 := by rw [hw1 i, h1]
      _ = 0 := sub_self 1
  have hterm_i0 : w i (f i) * (1 - ⟪e, v (f i)⟫_ℝ) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
      mul_nonneg (hw0 i k) (sub_nonneg.mpr (he_le_one k))).mp hsum_i (f i) (Finset.mem_univ _)
  have he_fi_one : ⟪e, v (f i)⟫_ℝ = 1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hterm_i0).resolve_left (hf i).ne') |>.symm
  rw [hij, he_fj_zero] at he_fi_one
  exact zero_ne_one he_fi_one

variable (S)

/-! ### 4. Operational and information dimension -/

/-- `S` has operational dimension `d` if `d` is the maximum cardinality of a distinguishable family
of normalized states in `S`. -/
def HasOperationalDim (d : ℕ) : Prop :=
  (∃ ω : Fin d → V, S.IsDistinguishable ω) ∧
    ∀ n (ω : Fin n → V), S.IsDistinguishable ω → n ≤ d

/-- Unfolding equivalence for `StateEffectSpace.HasOperationalDim`. -/
@[simp, grind =]
theorem hasOperationalDim_iff (d : ℕ) :
    S.HasOperationalDim d ↔
      (∃ ω : Fin d → V, S.IsDistinguishable ω) ∧
        ∀ n (ω : Fin n → V), S.IsDistinguishable ω → n ≤ d := by
  rfl

/-- The operational dimension of `S`, defined as the supremum of cardinalities of distinguishable
state ensembles. -/
noncomputable def operationalDim : ℕ :=
  sSup {n : ℕ | ∃ ω : Fin n → V, S.IsDistinguishable ω}

/-- Definitional expansion of `StateEffectSpace.operationalDim`. -/
theorem operationalDim_def :
    S.operationalDim = sSup {n : ℕ | ∃ ω : Fin n → V, S.IsDistinguishable ω} := by
  rfl

/-- `S` has information dimension `d` if `d` is the maximum cardinality of a pairwise
distinguishable family of normalized states in `S`. -/
def HasInformationDim (d : ℕ) : Prop :=
  (∃ ω : Fin d → V, S.IsPairwiseDistinguishable ω) ∧
    ∀ n (ω : Fin n → V), S.IsPairwiseDistinguishable ω → n ≤ d

/-- Unfolding equivalence for `StateEffectSpace.HasInformationDim`. -/
@[simp, grind =]
theorem hasInformationDim_iff (d : ℕ) :
    S.HasInformationDim d ↔
      (∃ ω : Fin d → V, S.IsPairwiseDistinguishable ω) ∧
        ∀ n (ω : Fin n → V), S.IsPairwiseDistinguishable ω → n ≤ d := by
  rfl

/-- The information dimension of `S`, defined as the supremum of cardinalities of pairwise
distinguishable state ensembles. -/
noncomputable def informationDim : ℕ :=
  sSup {n : ℕ | ∃ ω : Fin n → V, S.IsPairwiseDistinguishable ω}

/-- Definitional expansion of `StateEffectSpace.informationDim`. -/
theorem informationDim_def :
    S.informationDim = sSup {n : ℕ | ∃ ω : Fin n → V, S.IsPairwiseDistinguishable ω} := by
  rfl

variable {S}

/-- If `S` has operational dimension `d`, then `S.operationalDim = d`. -/
theorem HasOperationalDim.operationalDim_eq {d : ℕ} (h : S.HasOperationalDim d) :
    S.operationalDim = d := by
  rw [hasOperationalDim_iff] at h
  rw [operationalDim_def]
  refine le_antisymm ?_ ?_
  · exact csSup_le ⟨d, h.1⟩ fun n ⟨ω, hω⟩ => h.2 n ω hω
  · exact le_csSup ⟨d, fun n ⟨ω, hω⟩ => h.2 n ω hω⟩ h.1

/-- If `S` has information dimension `d`, then `S.informationDim = d`. -/
theorem HasInformationDim.informationDim_eq {d : ℕ} (h : S.HasInformationDim d) :
    S.informationDim = d := by
  rw [hasInformationDim_iff] at h
  rw [informationDim_def]
  refine le_antisymm ?_ ?_
  · exact csSup_le ⟨d, h.1⟩ fun n ⟨ω, hω⟩ => h.2 n ω hω
  · exact le_csSup ⟨d, fun n ⟨ω, hω⟩ => h.2 n ω hω⟩ h.1

/-- Operational dimension is bounded above by information dimension whenever both exist. -/
theorem operationalDim_le_informationDim_of_has {d₁ d₂ : ℕ}
    (h₁ : S.HasOperationalDim d₁) (h₂ : S.HasInformationDim d₂) : d₁ ≤ d₂ := by
  rw [hasOperationalDim_iff] at h₁
  rw [hasInformationDim_iff] at h₂
  obtain ⟨ω, hω⟩ := h₁.1
  exact h₂.2 d₁ ω hω.isPairwiseDistinguishable

/-- Operational dimension is unique when it exists. -/
theorem HasOperationalDim.unique {d₁ d₂ : ℕ}
    (h₁ : S.HasOperationalDim d₁) (h₂ : S.HasOperationalDim d₂) : d₁ = d₂ := by
  rw [← h₁.operationalDim_eq, ← h₂.operationalDim_eq]

/-- Information dimension is unique when it exists. -/
theorem HasInformationDim.unique {d₁ d₂ : ℕ}
    (h₁ : S.HasInformationDim d₁) (h₂ : S.HasInformationDim d₂) : d₁ = d₂ := by
  rw [← h₁.informationDim_eq, ← h₂.informationDim_eq]

end Basic

/-! ### 5. Classical simplex state-effect spaces -/

/-- The `d`-level classical simplex state-effect space on `EuclideanSpace ℝ (Fin d)`, equipped with
entrywise nonnegative state and effect cones and all-ones order unit. -/
def classicalSimplexStateEffectSpace (d : ℕ) :
    StateEffectSpace (EuclideanSpace ℝ (Fin d)) where
  stateCone := {
    carrier := {x | ∀ k : Fin d, 0 ≤ x k}
    smul_mem' := fun _ hc _ hx k => mul_nonneg hc.le (hx k)
    add_mem' := fun _ hx _ hy k => add_nonneg (hx k) (hy k)
  }
  effectCone := {
    carrier := {x | ∀ k : Fin d, 0 ≤ x k}
    smul_mem' := fun _ hc _ hx k => mul_nonneg hc.le (hx k)
    add_mem' := fun _ hx _ hy k => add_nonneg (hx k) (hy k)
  }
  unit := WithLp.toLp 2 fun _ : Fin d => (1 : ℝ)
  pointed_stateCone := fun _ => le_rfl
  pointed_effectCone := fun _ => le_rfl
  inner_nonneg := fun _ _ hω he => by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hω k) (he k)
  unit_mem := fun _ => zero_le_one

/-- Membership in `(classicalSimplexStateEffectSpace d).stateCone` is entrywise nonnegativity. -/
@[simp]
theorem mem_classicalSimplex_stateCone_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ (classicalSimplexStateEffectSpace d).stateCone ↔ ∀ k : Fin d, 0 ≤ x k := by
  rfl

/-- Membership in `(classicalSimplexStateEffectSpace d).effectCone` is entrywise nonnegativity. -/
@[simp]
theorem mem_classicalSimplex_effectCone_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ (classicalSimplexStateEffectSpace d).effectCone ↔ ∀ k : Fin d, 0 ≤ x k := by
  rfl

/-- Coordinate evaluation of `(classicalSimplexStateEffectSpace d).unit`. -/
@[simp]
theorem classicalSimplex_unit_apply (d : ℕ) (k : Fin d) :
    (classicalSimplexStateEffectSpace d).unit k = 1 := by
  rfl

private noncomputable def classicalSimplexBasis (d : ℕ) (i : Fin d) :
    EuclideanSpace ℝ (Fin d) :=
  EuclideanSpace.single i 1

private theorem isNormalizedState_classicalSimplexBasis (d : ℕ) (i : Fin d) :
    (classicalSimplexStateEffectSpace d).IsNormalizedState (classicalSimplexBasis d i) := by
  rw [isNormalizedState_iff, mem_classicalSimplex_stateCone_iff]
  refine ⟨fun k => ?_, ?_⟩
  · simp only [classicalSimplexBasis, PiLp.single_apply]
    split_ifs <;> norm_num
  · dsimp only [classicalSimplexBasis]
    rw [EuclideanSpace.inner_single_right]
    simp [classicalSimplex_unit_apply]

private theorem isDistinguishable_classicalSimplexBasis (d : ℕ) :
    (classicalSimplexStateEffectSpace d).IsDistinguishable (classicalSimplexBasis d) := by
  rw [isDistinguishable_iff]
  refine ⟨isNormalizedState_classicalSimplexBasis d, classicalSimplexBasis d, ?_, fun i j => ?_⟩
  · refine (classicalSimplexStateEffectSpace d).isMeasurement_of_mem_effectCone_sum_eq
      (fun i => ?_) ?_
    · rw [mem_classicalSimplex_effectCone_iff]
      intro k
      simp only [classicalSimplexBasis, PiLp.single_apply]
      split_ifs <;> norm_num
    · ext k
      simp [classicalSimplexBasis, classicalSimplex_unit_apply]
  · simp only [classicalSimplexBasis, EuclideanSpace.inner_single_left, PiLp.single_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]

private theorem exists_convexCombo_classicalSimplex {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : (classicalSimplexStateEffectSpace d).IsNormalizedState x) :
    ∃ w : Fin d → ℝ, (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 ∧
      x = ∑ k, w k • classicalSimplexBasis d k := by
  rw [isNormalizedState_iff, mem_classicalSimplex_stateCone_iff] at hx
  refine ⟨fun k => x k, hx.1, ?_, ?_⟩
  · have h := hx.2
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    simpa [dotProduct, classicalSimplex_unit_apply] using h
  · ext k
    simp [classicalSimplexBasis, Pi.single_apply]

/-- The `d`-level classical simplex state-effect space has information dimension `d`. -/
theorem hasInformationDim_classicalSimplex (d : ℕ) :
    (classicalSimplexStateEffectSpace d).HasInformationDim d := by
  rw [hasInformationDim_iff]
  refine ⟨⟨classicalSimplexBasis d,
      (isDistinguishable_classicalSimplexBasis d).isPairwiseDistinguishable⟩, fun n ω hω => ?_⟩
  simpa using card_isPairwiseDistinguishable_le_of_exists_convexCombo
    (isNormalizedState_classicalSimplexBasis d)
    (fun _ hx => exists_convexCombo_classicalSimplex hx) hω

/-- The `d`-level classical simplex state-effect space has operational dimension `d`. -/
theorem hasOperationalDim_classicalSimplex (d : ℕ) :
    (classicalSimplexStateEffectSpace d).HasOperationalDim d := by
  rw [hasOperationalDim_iff]
  refine ⟨⟨classicalSimplexBasis d, isDistinguishable_classicalSimplexBasis d⟩,
    fun n ω hω => ?_⟩
  exact ((classicalSimplexStateEffectSpace d).hasInformationDim_iff d |>.mp
    (hasInformationDim_classicalSimplex d)).2 n ω hω.isPairwiseDistinguishable

/-- The classical two-level (bit) state-effect space on `EuclideanSpace ℝ (Fin 2)`. -/
def classicalBitStateEffectSpace : StateEffectSpace (EuclideanSpace ℝ (Fin 2)) :=
  classicalSimplexStateEffectSpace 2

/-- Definitional expansion of `StateEffectSpace.classicalBitStateEffectSpace`. -/
theorem classicalBitStateEffectSpace_def :
    classicalBitStateEffectSpace = classicalSimplexStateEffectSpace 2 := by
  rfl

/-- The classical bit state-effect space has information dimension `2`. -/
theorem hasInformationDim_classicalBit : classicalBitStateEffectSpace.HasInformationDim 2 := by
  rw [classicalBitStateEffectSpace_def]
  exact hasInformationDim_classicalSimplex 2

/-- The classical bit state-effect space has operational dimension `2`. -/
theorem hasOperationalDim_classicalBit : classicalBitStateEffectSpace.HasOperationalDim 2 := by
  rw [classicalBitStateEffectSpace_def]
  exact hasOperationalDim_classicalSimplex 2

end StateEffectSpace

end QuantumInformation
