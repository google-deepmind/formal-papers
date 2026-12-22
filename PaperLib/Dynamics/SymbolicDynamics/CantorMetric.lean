module

public import Mathlib.Data.Int.Interval
public import Mathlib.Dynamics.SymbolicDynamics.Basic
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.MetricSpace.Ultra.Basic

/-!
# Exhaustions and Generalized Cantor Metrics on Full Shifts

This module develops finite coordinate exhaustions `SymbolicDynamics.FullShift.Exhaustion ι` of an
index type `ι` and the induced generalized Cantor ultrametric `Exhaustion.cantorDist` on full
configuration spaces `ι → A`, corresponding.

## Main declarations

* `SymbolicDynamics.FullShift.Exhaustion`: monotone `Finset ι` exhaustion starting at `∅` and
  covering every coordinate, with `FunLike`/`CoeFun`, `@[ext]`, `subset_of_finset`,
  `ofSurjective`, and `nonempty_of_countable`.
* `SymbolicDynamics.FullShift.Exhaustion.agreeSet`,
  `SymbolicDynamics.FullShift.Exhaustion.agreeLevel`: agreement levels of configurations along `E`,
  boundedness off the diagonal, agreement on `E (E.agreeLevel x y)`, mismatch at
  `E (E.agreeLevel x y + 1)`, and threshold characterizations.
* `SymbolicDynamics.FullShift.Exhaustion.cantorDist`: generalized Cantor distance
  `2 ^ (-agreeLevel)` off the diagonal, with symmetry, `[0, 1]` bounds, separation, ultrametric
  inequality, dyadic threshold equivalences, and `isOpen_pi_iff_cantorDist`.
* `SymbolicDynamics.FullShift.Exhaustion.cantorPseudoMetricSpace` and
  `SymbolicDynamics.FullShift.Exhaustion.cantorMetricSpace`: `@[instance_reducible]` structures via
  `PseudoMetricSpace.ofDistTopology` whose topology equals `Pi.topologicalSpace` definitionally
  (`rfl`), with `IsUltrametricDist`, `BoundedSpace`, `CompleteSpace`, and cylinder ball formulas.
* `SymbolicDynamics.FullShift.Exhaustion.cantorDist_comp_le_of_mapsTo`,
  `SymbolicDynamics.FullShift.Exhaustion.isometry_comp_of_equiv_image`,
  `SymbolicDynamics.FullShift.Exhaustion.cantorDist_post_comp_eq_of_injective`, and
  `SymbolicDynamics.FullShift.Exhaustion.isometry_post_comp_of_injective`: contraction and
  isometry bridges under index maps and injective alphabet maps.
* `SymbolicDynamics.FullShift.Exhaustion.intStandard` and
  `SymbolicDynamics.FullShift.Exhaustion.natStandard`: standard exhaustions on `ℤ` and `ℕ`, with
  `neg_mem_intStandard_iff` and `ball_intStandard_eq_cylinder`.
* Concrete positive and negative witnesses on `ℕ → Bool` and `ℤ → Bool`: distance values, strict
  ultrametric triangle, reversal isometry, non-contractive `shift 1`, and constant post-composition.

## References

* Alonso Castillo-Ramirez, Luguis De Los Santos Baños, *Topological Dynamics of Pullback Maps on
  Full Shifts*, arXiv:2607.06423 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set

namespace SymbolicDynamics.FullShift

/-! ### 1. Finite Exhaustions of Index Types -/

/-- An exhaustion of an index type `ι` by a monotone sequence of finite subsets starting at `∅`
and eventually covering every coordinate `i : ι`. -/
structure Exhaustion (ι : Type*) where
  /-- The sequence of finite coordinate windows. -/
  sets : ℕ → Finset ι
  /-- The zeroth window is empty. -/
  empty_zero : sets 0 = ∅
  /-- Windows increase monotonically with the level `n : ℕ`. -/
  mono : Monotone sets
  /-- Every coordinate belongs to some finite window. -/
  mem_exists : ∀ i : ι, ∃ n : ℕ, i ∈ sets n

namespace Exhaustion

section Basic

variable {ι : Type*}

/-- Coerce an `Exhaustion ι` to its underlying sequence `ℕ → Finset ι` via `FunLike`. -/
instance instFunLike : FunLike (Exhaustion ι) ℕ (Finset ι) where
  coe E := E.sets
  coe_injective | ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, rfl => rfl

/-- Rewrites `E.sets` to the function coercion `⇑E`. -/
@[simp]
theorem coe_sets (E : Exhaustion ι) : E.sets = E := rfl

/-- Two exhaustions are equal if and only if they have the same finite set at every level. -/
@[ext]
theorem ext {E₁ E₂ : Exhaustion ι} (h : ∀ n : ℕ, E₁ n = E₂ n) : E₁ = E₂ :=
  DFunLike.ext E₁ E₂ h

/-- The zeroth window `E 0` of any exhaustion `E` is empty. -/
@[simp]
theorem empty_zero' (E : Exhaustion ι) : E 0 = ∅ := E.empty_zero

/-- Monotonicity of an exhaustion `E`: `m ≤ n` implies `E m ⊆ E n`. -/
theorem mono_le (E : Exhaustion ι) {m n : ℕ} (h : m ≤ n) : E m ⊆ E n := E.mono h

/-- Every finite subset `F : Finset ι` is contained in `E n` for some `n : ℕ`. -/
theorem subset_of_finset (E : Exhaustion ι) (F : Finset ι) : ∃ n : ℕ, F ⊆ E n := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨0, Finset.empty_subset _⟩
  | @insert a s _ ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨m, hm⟩ := E.mem_exists a
    refine ⟨max n m, Finset.insert_subset_iff.mpr ⟨?_, ?_⟩⟩
    · exact E.mono_le (le_max_right n m) hm
    · exact hn.trans (E.mono_le (le_max_left n m))

/-- Construct an exhaustion of `ι` from a surjection `f : ℕ → ι` by taking images of initial
segments `Finset.range n`. -/
noncomputable def ofSurjective (f : ℕ → ι) (hf : Function.Surjective f) : Exhaustion ι := by
  classical
  exact
    { sets := fun n ↦ (Finset.range n).image f
      empty_zero := by simp
      mono := fun _ _ h ↦ Finset.image_subset_image (Finset.range_mono h)
      mem_exists := fun i ↦
        let ⟨n, hn⟩ := hf i
        ⟨n + 1, Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n), hn⟩⟩ }

/-- Definitional expansion of `Exhaustion.ofSurjective`. -/
theorem ofSurjective_def (f : ℕ → ι) (hf : Function.Surjective f) (n : ℕ) :
    ofSurjective f hf n = (by classical exact (Finset.range n).image f) := rfl

/-- Membership in `ofSurjective f hf n` characterizes images of indices `< n`. -/
@[simp, grind =]
theorem mem_ofSurjective_iff (f : ℕ → ι) (hf : Function.Surjective f) (n : ℕ) (i : ι) :
    i ∈ ofSurjective f hf n ↔ ∃ k < n, f k = i := by
  classical
  change i ∈ (Finset.range n).image f ↔ ∃ k < n, f k = i
  simp

/-- Every countable index type admits an exhaustion. -/
theorem nonempty_of_countable [Countable ι] : Nonempty (Exhaustion ι) := by
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · exact ⟨⟨fun _ ↦ ∅, rfl, monotone_const, isEmptyElim⟩⟩
  · obtain ⟨f, hf⟩ := exists_surjective_nat ι
    exact ⟨ofSurjective f hf⟩

end Basic

/-! ### 2. Agreement Sets and Agreement Levels -/

section AgreeLevel

variable {ι A : Type*}

/-- The set of exhaustion levels `n : ℕ` on whose finite window `E n` two configurations `x, y`
coincide everywhere. -/
def agreeSet (E : Exhaustion ι) (x y : ι → A) : Set ℕ :=
  {n : ℕ | ∀ i ∈ E n, x i = y i}

/-- Definitional expansion of `Exhaustion.agreeSet`. -/
theorem agreeSet_def (E : Exhaustion ι) (x y : ι → A) :
    E.agreeSet x y = {n : ℕ | ∀ i ∈ E n, x i = y i} := rfl

/-- Membership characterization for `Exhaustion.agreeSet`. -/
@[simp, grind =]
theorem mem_agreeSet_iff (E : Exhaustion ι) (x y : ι → A) (n : ℕ) :
    n ∈ E.agreeSet x y ↔ ∀ i ∈ E n, x i = y i := Iff.rfl

/-- Symmetry of `Exhaustion.agreeSet`. -/
theorem agreeSet_comm (E : Exhaustion ι) (x y : ι → A) :
    E.agreeSet x y = E.agreeSet y x := by
  ext n
  simp [eq_comm]

/-- Level `0` always belongs to `E.agreeSet x y` because `E 0 = ∅`. -/
theorem zero_mem_agreeSet (E : Exhaustion ι) (x y : ι → A) : 0 ∈ E.agreeSet x y := by
  intro i hi
  rw [E.empty_zero'] at hi
  exact (Finset.notMem_empty i hi).elim

/-- Whenever `x ≠ y`, the agreement set `E.agreeSet x y` is bounded above. -/
theorem bddAbove_agreeSet_of_ne (E : Exhaustion ι) {x y : ι → A} (h : x ≠ y) :
    BddAbove (E.agreeSet x y) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  obtain ⟨N, hN⟩ := E.mem_exists i
  refine ⟨N, fun n hn ↦ ?_⟩
  by_contra hlt
  exact hi (hn i (E.mono_le (Nat.lt_of_not_ge hlt).le hN))

/-- The **agreement level** of two configurations `x, y : ι → A` along an exhaustion `E`,
defined as `sSup (E.agreeSet x y)`. -/
noncomputable def agreeLevel (E : Exhaustion ι) (x y : ι → A) : ℕ :=
  sSup (E.agreeSet x y)

/-- Definitional expansion of `Exhaustion.agreeLevel`. -/
theorem agreeLevel_def (E : Exhaustion ι) (x y : ι → A) :
    E.agreeLevel x y = sSup (E.agreeSet x y) := rfl

/-- For distinct configurations `x ≠ y`, they agree on every coordinate in `E (E.agreeLevel x y)`.
-/
theorem eqOn_agreeLevel_of_ne (E : Exhaustion ι) {x y : ι → A} (h : x ≠ y) :
    ∀ i ∈ E (E.agreeLevel x y), x i = y i :=
  Nat.sSup_mem ⟨0, E.zero_mem_agreeSet x y⟩ (E.bddAbove_agreeSet_of_ne h)

/-- For distinct configurations `x ≠ y`, there is a mismatch coordinate in
`E (E.agreeLevel x y + 1)`. -/
theorem exists_ne_succ_agreeLevel_of_ne (E : Exhaustion ι) {x y : ι → A} (h : x ≠ y) :
    ∃ i ∈ E (E.agreeLevel x y + 1), x i ≠ y i := by
  have hnot : E.agreeLevel x y + 1 ∉ E.agreeSet x y := fun hmem ↦ by
    have hle := le_csSup (E.bddAbove_agreeSet_of_ne h) hmem
    change E.agreeLevel x y + 1 ≤ E.agreeLevel x y at hle
    omega
  rw [mem_agreeSet_iff] at hnot
  push Not at hnot
  exact hnot

/-- For distinct configurations `x ≠ y`, `n ≤ E.agreeLevel x y` holds if and only if `x` and `y`
agree on `E n`. -/
theorem le_agreeLevel_iff_of_ne (E : Exhaustion ι) {x y : ι → A} (h : x ≠ y) (n : ℕ) :
    n ≤ E.agreeLevel x y ↔ ∀ i ∈ E n, x i = y i := by
  refine ⟨fun hle i hi ↦ E.eqOn_agreeLevel_of_ne h i (E.mono_le hle hi), fun hmem ↦ ?_⟩
  exact le_csSup (E.bddAbove_agreeSet_of_ne h) hmem

/-- For distinct configurations `x ≠ y`, `E.agreeLevel x y < n` holds if and only if `x` and `y`
disagree at some coordinate in `E n`. -/
theorem agreeLevel_lt_iff_of_ne (E : Exhaustion ι) {x y : ι → A} (h : x ≠ y) (n : ℕ) :
    E.agreeLevel x y < n ↔ ∃ i ∈ E n, x i ≠ y i := by
  rw [← not_le, E.le_agreeLevel_iff_of_ne h]
  push Not
  rfl

/-- Symmetry of `Exhaustion.agreeLevel`. -/
theorem agreeLevel_comm (E : Exhaustion ι) (x y : ι → A) :
    E.agreeLevel x y = E.agreeLevel y x := by
  rw [agreeLevel_def, agreeLevel_def, E.agreeSet_comm x y]

end AgreeLevel

/-! ### 3. Generalized Cantor Distance and Ultrametric Space -/

section CantorDist

variable {ι A : Type*}

/-- The **generalized Cantor distance** on `ι → A` induced by an exhaustion `E : Exhaustion ι`,
equal to `0` when `x = y` and `2 ^ (-(E.agreeLevel x y : ℤ))` when `x ≠ y`. -/
noncomputable def cantorDist (E : Exhaustion ι) (x y : ι → A) : ℝ := by
  classical exact if x = y then 0 else (2 : ℝ) ^ (-(E.agreeLevel x y : ℤ))

/-- Definitional expansion of `Exhaustion.cantorDist`. -/
theorem cantorDist_def (E : Exhaustion ι) (x y : ι → A) :
    E.cantorDist x y =
      (by classical exact if x = y then 0 else (2 : ℝ) ^ (-(E.agreeLevel x y : ℤ))) :=
  rfl

/-- The generalized Cantor distance from any configuration to itself is `0`. -/
@[simp, grind =]
theorem cantorDist_self (E : Exhaustion ι) (x : ι → A) : E.cantorDist x x = 0 := by
  classical
  simp [cantorDist_def]

/-- Evaluation of `Exhaustion.cantorDist` on distinct configurations. -/
theorem cantorDist_of_ne (E : Exhaustion ι) {x y : ι → A} (h : x ≠ y) :
    E.cantorDist x y = (2 : ℝ) ^ (-(E.agreeLevel x y : ℤ)) := by
  classical
  simp [cantorDist_def, h]

/-- Symmetry of `Exhaustion.cantorDist`. -/
theorem cantorDist_comm (E : Exhaustion ι) (x y : ι → A) :
    E.cantorDist x y = E.cantorDist y x := by
  rcases eq_or_ne x y with rfl | h
  · rfl
  · rw [E.cantorDist_of_ne h, E.cantorDist_of_ne h.symm, E.agreeLevel_comm]

/-- Nonnegativity of `Exhaustion.cantorDist`. -/
theorem cantorDist_nonneg (E : Exhaustion ι) (x y : ι → A) : 0 ≤ E.cantorDist x y := by
  rcases eq_or_ne x y with rfl | h
  · simp
  · rw [E.cantorDist_of_ne h]
    exact zpow_nonneg zero_le_two _

/-- Uniform upper bound `E.cantorDist x y ≤ 1`. -/
theorem cantorDist_le_one (E : Exhaustion ι) (x y : ι → A) : E.cantorDist x y ≤ 1 := by
  rcases eq_or_ne x y with rfl | h
  · simp
  · rw [E.cantorDist_of_ne h, ← zpow_zero (2 : ℝ), zpow_le_zpow_iff_right₀ one_lt_two]
    omega

/-- Separation property: `E.cantorDist x y = 0` if and only if `x = y`. -/
@[simp, grind =]
theorem cantorDist_eq_zero_iff (E : Exhaustion ι) {x y : ι → A} :
    E.cantorDist x y = 0 ↔ x = y := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ E.cantorDist_self x⟩
  by_contra hne
  rw [E.cantorDist_of_ne hne] at h0
  exact (zpow_pos zero_lt_two _).ne' h0

/-- Strong ultrametric inequality for `Exhaustion.cantorDist`. -/
theorem cantorDist_ultrametric (E : Exhaustion ι) (x y z : ι → A) :
    E.cantorDist x z ≤ max (E.cantorDist x y) (E.cantorDist y z) := by
  rcases eq_or_ne x z with rfl | hxz
  · rw [E.cantorDist_self]
    exact le_max_of_le_left (E.cantorDist_nonneg x y)
  rcases eq_or_ne x y with rfl | hxy
  · exact le_max_right _ _
  rcases eq_or_ne y z with rfl | hyz
  · exact le_max_left _ _
  have hk : min (E.agreeLevel x y) (E.agreeLevel y z) ≤ E.agreeLevel x z := by
    rw [E.le_agreeLevel_iff_of_ne hxz]
    intro i hi
    have h1 := E.eqOn_agreeLevel_of_ne hxy i (E.mono_le (min_le_left _ _) hi)
    have h2 := E.eqOn_agreeLevel_of_ne hyz i (E.mono_le (min_le_right _ _) hi)
    exact h1.trans h2
  rw [E.cantorDist_of_ne hxz, E.cantorDist_of_ne hxy, E.cantorDist_of_ne hyz]
  rcases min_le_iff.mp hk with h1 | h2
  · refine le_max_of_le_left ((zpow_le_zpow_iff_right₀ one_lt_two).mpr ?_)
    omega
  · refine le_max_of_le_right ((zpow_le_zpow_iff_right₀ one_lt_two).mpr ?_)
    omega

/-- Triangle inequality for `Exhaustion.cantorDist`. -/
theorem cantorDist_triangle (E : Exhaustion ι) (x y z : ι → A) :
    E.cantorDist x z ≤ E.cantorDist x y + E.cantorDist y z :=
  (E.cantorDist_ultrametric x y z).trans
    (max_le_add_of_nonneg (E.cantorDist_nonneg x y) (E.cantorDist_nonneg y z))

/-- Non-strict dyadic threshold characterization: `E.cantorDist x y ≤ 2 ^ (-n)` if and only if
`x` and `y` agree on `E n`. -/
theorem cantorDist_le_pow_iff (E : Exhaustion ι) (x y : ι → A) (n : ℕ) :
    E.cantorDist x y ≤ (2 : ℝ) ^ (-(n : ℤ)) ↔ ∀ i ∈ E n, x i = y i := by
  rcases eq_or_ne x y with rfl | h
  · simp
  · rw [E.cantorDist_of_ne h, zpow_le_zpow_iff_right₀ one_lt_two]
    constructor
    · intro hle
      exact (E.le_agreeLevel_iff_of_ne h n).mp (by omega)
    · intro heq
      have hle := (E.le_agreeLevel_iff_of_ne h n).mpr heq
      omega

/-- Strict dyadic threshold characterization: `E.cantorDist x y < 2 ^ (-n)` if and only if
`x` and `y` agree on `E (n + 1)`. -/
theorem cantorDist_lt_pow_iff (E : Exhaustion ι) (x y : ι → A) (n : ℕ) :
    E.cantorDist x y < (2 : ℝ) ^ (-(n : ℤ)) ↔ ∀ i ∈ E (n + 1), x i = y i := by
  rcases eq_or_ne x y with rfl | h
  · simp
  · rw [E.cantorDist_of_ne h, zpow_lt_zpow_iff_right₀ one_lt_two]
    constructor
    · intro hlt
      exact (E.le_agreeLevel_iff_of_ne h (n + 1)).mp (by omega)
    · intro heq
      have hle := (E.le_agreeLevel_iff_of_ne h (n + 1)).mpr heq
      omega

/-- Over a discrete alphabet `A`, open sets in the product topology on `ι → A` coincide with
metric-open sets for `E.cantorDist`. -/
theorem isOpen_pi_iff_cantorDist (E : Exhaustion ι) [TopologicalSpace A] [DiscreteTopology A]
    (s : Set (ι → A)) :
    IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, E.cantorDist x y < ε → y ∈ s := by
  rw [isOpen_pi_iff]
  constructor
  · intro hs x hx
    obtain ⟨I, u, hu, hpi⟩ := hs x hx
    obtain ⟨n, hn⟩ := E.subset_of_finset I
    refine ⟨(2 : ℝ) ^ (-(n : ℤ)), zpow_pos zero_lt_two _, fun y hy ↦ hpi fun i hi ↦ ?_⟩
    have hxy := (E.cantorDist_lt_pow_iff x y n).mp hy i
      (E.mono_le (Nat.le_succ n) (hn (Finset.mem_coe.mp hi)))
    exact hxy ▸ (hu i (Finset.mem_coe.mp hi)).2
  · intro hs x hx
    obtain ⟨ε, hε, hball⟩ := hs x hx
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    have hpow : (2 : ℝ) ^ (-(n : ℤ)) < ε := by
      simpa only [zpow_neg, zpow_natCast, ← one_div, one_div_pow] using hn
    refine ⟨E n, fun i ↦ {x i}, fun i _ ↦ ⟨isOpen_discrete {x i}, mem_singleton _⟩,
      fun y hy ↦ hball y ?_⟩
    have hle : E.cantorDist x y ≤ (2 : ℝ) ^ (-(n : ℤ)) :=
      (E.cantorDist_le_pow_iff x y n).mpr fun i hi ↦ (hy i (Finset.mem_coe.mpr hi)).symm
    exact hle.trans_lt hpow

/-- The pseudometric space structure on `ι → A` induced by `E.cantorDist`, constructed via
`PseudoMetricSpace.ofDistTopology` so its topology equals `Pi.topologicalSpace` definitionally. -/
@[instance_reducible]
noncomputable def cantorPseudoMetricSpace (E : Exhaustion ι) (A : Type*)
    [TopologicalSpace A] [DiscreteTopology A] : PseudoMetricSpace (ι → A) :=
  PseudoMetricSpace.ofDistTopology E.cantorDist (E.cantorDist_self) (E.cantorDist_comm)
    (E.cantorDist_triangle) (E.isOpen_pi_iff_cantorDist)

/-- Definitional expansion of `Exhaustion.cantorPseudoMetricSpace`. -/
theorem cantorPseudoMetricSpace_def (E : Exhaustion ι) (A : Type*)
    [TopologicalSpace A] [DiscreteTopology A] :
    E.cantorPseudoMetricSpace A =
      PseudoMetricSpace.ofDistTopology E.cantorDist (E.cantorDist_self) (E.cantorDist_comm)
        (E.cantorDist_triangle) (E.isOpen_pi_iff_cantorDist) :=
  rfl

/-- Distance evaluation under `Exhaustion.cantorPseudoMetricSpace`. -/
theorem cantorPseudoMetricSpace_dist_eq (E : Exhaustion ι) [TopologicalSpace A]
    [DiscreteTopology A] (x y : ι → A) :
    @dist (ι → A) (E.cantorPseudoMetricSpace A).toDist x y = E.cantorDist x y :=
  rfl

/-- The topology induced by `Exhaustion.cantorPseudoMetricSpace` is definitionally
`Pi.topologicalSpace`. -/
theorem cantorPseudoMetricSpace_toTopologicalSpace (E : Exhaustion ι) (A : Type*)
    [TopologicalSpace A] [DiscreteTopology A] :
    (E.cantorPseudoMetricSpace A).toUniformSpace.toTopologicalSpace =
      (Pi.topologicalSpace : TopologicalSpace (ι → A)) :=
  rfl

/-- The metric space structure on `ι → A` induced by `E.cantorDist`, built atop
`E.cantorPseudoMetricSpace A` so its topology equals `Pi.topologicalSpace` definitionally. Not
registered as a global instance. -/
@[instance_reducible]
noncomputable def cantorMetricSpace (E : Exhaustion ι) (A : Type*)
    [TopologicalSpace A] [DiscreteTopology A] : MetricSpace (ι → A) where
  toPseudoMetricSpace := E.cantorPseudoMetricSpace A
  eq_of_dist_eq_zero h := (E.cantorDist_eq_zero_iff).mp h

/-- Definitional expansion of `Exhaustion.cantorMetricSpace`. -/
theorem cantorMetricSpace_def (E : Exhaustion ι) (A : Type*)
    [TopologicalSpace A] [DiscreteTopology A] :
    E.cantorMetricSpace A =
      { toPseudoMetricSpace := E.cantorPseudoMetricSpace A
        eq_of_dist_eq_zero := fun h ↦ (E.cantorDist_eq_zero_iff).mp h } :=
  rfl

/-- Distance evaluation under `Exhaustion.cantorMetricSpace`. -/
@[simp]
theorem cantorMetricSpace_dist_eq (E : Exhaustion ι) [TopologicalSpace A] [DiscreteTopology A]
    (x y : ι → A) :
    @dist (ι → A) (E.cantorMetricSpace A).toDist x y = E.cantorDist x y :=
  rfl

/-- The topology induced by `Exhaustion.cantorMetricSpace` is definitionally `Pi.topologicalSpace`.
-/
theorem cantorMetricSpace_toTopologicalSpace (E : Exhaustion ι) (A : Type*)
    [TopologicalSpace A] [DiscreteTopology A] :
    (E.cantorMetricSpace A).toUniformSpace.toTopologicalSpace =
      (Pi.topologicalSpace : TopologicalSpace (ι → A)) :=
  rfl

/-- `Exhaustion.cantorMetricSpace` is an ultrametric space. -/
theorem isUltrametricDist_cantorMetricSpace (E : Exhaustion ι) (A : Type*)
    [TopologicalSpace A] [DiscreteTopology A] :
    @IsUltrametricDist (ι → A) (E.cantorMetricSpace A).toDist :=
  @IsUltrametricDist.mk (ι → A) (E.cantorMetricSpace A).toDist (E.cantorDist_ultrametric)

/-- `Exhaustion.cantorMetricSpace` is a bounded metric space of diameter at most `1`. -/
theorem boundedSpace_cantorMetricSpace (E : Exhaustion ι) (A : Type*)
    [TopologicalSpace A] [DiscreteTopology A] :
    @BoundedSpace (ι → A) (E.cantorMetricSpace A).toPseudoMetricSpace.toBornology := by
  let _ : MetricSpace (ι → A) := E.cantorMetricSpace A
  exact Metric.boundedSpace_iff.mpr ⟨1, fun x y ↦ E.cantorDist_le_one x y⟩

/-- `Exhaustion.cantorMetricSpace` is a complete metric space for every discrete alphabet `A`. -/
theorem completeSpace_cantorMetricSpace (E : Exhaustion ι) (A : Type*)
    [TopologicalSpace A] [DiscreteTopology A] :
    @CompleteSpace (ι → A) (E.cantorMetricSpace A).toUniformSpace := by
  classical
  let _ : MetricSpace (ι → A) := E.cantorMetricSpace A
  refine Metric.complete_of_convergent_controlled_sequences
    (fun n : ℕ ↦ (2 : ℝ) ^ (-(n : ℤ))) (fun _ ↦ zpow_pos zero_lt_two _) fun u hu ↦ ?_
  let N₀ : ι → ℕ := fun i ↦ Nat.find (E.mem_exists i)
  have hN₀ : ∀ i : ι, i ∈ E (N₀ i) := fun i ↦ Nat.find_spec (E.mem_exists i)
  refine ⟨fun i ↦ u (N₀ i) i, tendsto_pi_nhds.mpr fun i ↦ ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.Ici_mem_atTop (N₀ i)] with n hn
  exact (E.cantorDist_lt_pow_iff (u (N₀ i)) (u n) (N₀ i)).mp
    (hu (N₀ i) (N₀ i) n le_rfl hn) i (E.mono_le (Nat.le_succ (N₀ i)) (hN₀ i))

/-- Open balls of radius `2 ^ (-n)` under `Exhaustion.cantorMetricSpace` equal cylinder sets on
`E (n + 1)`. -/
theorem ball_cantorMetricSpace_eq_cylinder (E : Exhaustion ι) [TopologicalSpace A]
    [DiscreteTopology A] (x : ι → A) (n : ℕ) :
    @Metric.ball (ι → A) (E.cantorMetricSpace A).toPseudoMetricSpace x ((2 : ℝ) ^ (-(n : ℤ))) =
      cylinder (E (n + 1)) x := by
  ext y
  change E.cantorDist y x < (2 : ℝ) ^ (-(n : ℤ)) ↔ y ∈ cylinder (E (n + 1)) x
  exact E.cantorDist_lt_pow_iff y x n

/-- Closed balls of radius `2 ^ (-n)` under `Exhaustion.cantorMetricSpace` equal cylinder sets on
`E n`. -/
theorem closedBall_cantorMetricSpace_eq_cylinder (E : Exhaustion ι) [TopologicalSpace A]
    [DiscreteTopology A] (x : ι → A) (n : ℕ) :
    @Metric.closedBall (ι → A) (E.cantorMetricSpace A).toPseudoMetricSpace x
        ((2 : ℝ) ^ (-(n : ℤ))) =
      cylinder (E n) x := by
  ext y
  change E.cantorDist y x ≤ (2 : ℝ) ^ (-(n : ℤ)) ↔ y ∈ cylinder (E n) x
  exact E.cantorDist_le_pow_iff y x n

end CantorDist

/-! ### 4. Contraction and Isometry Bridges -/

section Bridges

variable {ι A B : Type*}

/-- Any index self-map `φ : ι → ι` mapping each window `E n` into itself induces a
`1`-Lipschitz pre-composition map on `(ι → A, E.cantorDist)`. -/
theorem cantorDist_comp_le_of_mapsTo (E : Exhaustion ι) {φ : ι → ι}
    (hφ : ∀ n i, i ∈ E n → φ i ∈ E n) (x y : ι → A) :
    E.cantorDist (x ∘ φ) (y ∘ φ) ≤ E.cantorDist x y := by
  rcases eq_or_ne (x ∘ φ) (y ∘ φ) with heq | hne
  · rw [heq, E.cantorDist_self]
    exact E.cantorDist_nonneg x y
  · have hxy : x ≠ y := fun h ↦ hne (congrArg (· ∘ φ) h)
    rw [E.cantorDist_of_ne hxy, E.cantorDist_le_pow_iff]
    intro i hi
    exact E.eqOn_agreeLevel_of_ne hxy (φ i) (hφ (E.agreeLevel x y) i hi)

/-- Any equivalence `e : ι ≃ ι` preserving every window `E n` preserves `E.cantorDist` under
pre-composition. -/
theorem cantorDist_comp_eq_of_equiv (E : Exhaustion ι) {e : ι ≃ ι}
    (he : ∀ n i, e i ∈ E n ↔ i ∈ E n) (x y : ι → A) :
    E.cantorDist (x ∘ e) (y ∘ e) = E.cantorDist x y := by
  refine le_antisymm (E.cantorDist_comp_le_of_mapsTo (fun n i hi ↦ (he n i).mpr hi) x y) ?_
  have hsymm : ∀ n i, i ∈ E n → e.symm i ∈ E n := fun n i hi ↦ by
    rw [← he n (e.symm i), e.apply_symm_apply]
    exact hi
  have hle := E.cantorDist_comp_le_of_mapsTo hsymm (x ∘ e) (y ∘ e)
  simpa only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] using hle

/-- Pre-composition with an equivalence `e : ι ≃ ι` preserving every window `E n` is an
isometry of `ι → A` equipped with `E.cantorMetricSpace A`. -/
theorem isometry_comp_of_equiv_image (E : Exhaustion ι) [TopologicalSpace A] [DiscreteTopology A]
    {e : ι ≃ ι} (he : ∀ n i, e i ∈ E n ↔ i ∈ E n) :
    @Isometry (ι → A) (ι → A)
      (E.cantorMetricSpace A).toPseudoMetricSpace.toPseudoEMetricSpace
      (E.cantorMetricSpace A).toPseudoMetricSpace.toPseudoEMetricSpace
      (fun x : ι → A ↦ x ∘ e) := by
  let _ : MetricSpace (ι → A) := E.cantorMetricSpace A
  exact Isometry.of_dist_eq fun x y ↦ E.cantorDist_comp_eq_of_equiv he x y

/-- Post-composition by an injective alphabet map `f : A → B` preserves `E.cantorDist`. -/
theorem cantorDist_post_comp_eq_of_injective (E : Exhaustion ι) {f : A → B}
    (hf : Function.Injective f) (x y : ι → A) :
    E.cantorDist (f ∘ x) (f ∘ y) = E.cantorDist x y := by
  have hset : E.agreeSet (f ∘ x) (f ∘ y) = E.agreeSet x y := by
    ext n
    simp [hf.eq_iff]
  have hlev : E.agreeLevel (f ∘ x) (f ∘ y) = E.agreeLevel x y := by
    rw [agreeLevel_def, agreeLevel_def, hset]
  rcases eq_or_ne x y with rfl | hne
  · simp
  · have hne' : f ∘ x ≠ f ∘ y := fun h ↦ hne (hf.comp_left h)
    rw [E.cantorDist_of_ne hne', E.cantorDist_of_ne hne, hlev]

/-- Post-composition by an injective alphabet map `f : A → B` is an isometry between
`E.cantorMetricSpace A` and `E.cantorMetricSpace B`. -/
theorem isometry_post_comp_of_injective (E : Exhaustion ι) [TopologicalSpace A]
    [DiscreteTopology A] [TopologicalSpace B] [DiscreteTopology B] {f : A → B}
    (hf : Function.Injective f) :
    @Isometry (ι → A) (ι → B)
      (E.cantorMetricSpace A).toPseudoMetricSpace.toPseudoEMetricSpace
      (E.cantorMetricSpace B).toPseudoMetricSpace.toPseudoEMetricSpace
      (fun x : ι → A ↦ f ∘ x) := by
  let _ : MetricSpace (ι → A) := E.cantorMetricSpace A
  let _ : MetricSpace (ι → B) := E.cantorMetricSpace B
  exact Isometry.of_dist_eq fun x y ↦ E.cantorDist_post_comp_eq_of_injective hf x y

end Bridges

/-! ### 5. Standard Exhaustions on `ℤ` and `ℕ` -/

section StandardExhaustions

/-- The standard centered exhaustion of `ℤ` given by `intStandard 0 = ∅` and
`intStandard (n + 1) = Finset.Icc (-(n : ℤ)) (n : ℤ)`. -/
def intStandard : Exhaustion ℤ where
  sets
    | 0 => ∅
    | n + 1 => Finset.Icc (-(n : ℤ)) (n : ℤ)
  empty_zero := rfl
  mono := monotone_nat_of_le_succ fun
    | 0 => Finset.empty_subset _
    | n + 1 => Finset.Icc_subset_Icc (by omega) (by omega)
  mem_exists i := ⟨i.natAbs + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩

/-- Value of `Exhaustion.intStandard` at level `0`. -/
@[simp, grind =]
theorem intStandard_zero : intStandard 0 = ∅ := rfl

/-- Value of `Exhaustion.intStandard` at successor level `n + 1`. -/
@[simp, grind =]
theorem intStandard_succ (n : ℕ) : intStandard (n + 1) = Finset.Icc (-(n : ℤ)) (n : ℤ) := rfl

/-- Membership characterization for `Exhaustion.intStandard (n + 1)`. -/
theorem mem_intStandard_succ_iff (n : ℕ) (i : ℤ) :
    i ∈ intStandard (n + 1) ↔ -(n : ℤ) ≤ i ∧ i ≤ (n : ℤ) := by
  simp

/-- Symmetry of `Exhaustion.intStandard` under integer negation `i ↦ -i`. -/
theorem neg_mem_intStandard_iff (n : ℕ) (i : ℤ) :
    -i ∈ intStandard n ↔ i ∈ intStandard n := by
  cases n with
  | zero => simp
  | succ n => simp only [mem_intStandard_succ_iff]; omega

/-- Open balls of radius `2 ^ (-l)` under `intStandard.cantorMetricSpace A` equal symmetric
integer-interval cylinders on `[-l, l]`. -/
theorem ball_intStandard_eq_cylinder {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    (x : ℤ → A) (l : ℕ) :
    @Metric.ball (ℤ → A) (intStandard.cantorMetricSpace A).toPseudoMetricSpace
        x ((2 : ℝ) ^ (-(l : ℤ))) =
      cylinder (Finset.Icc (-(l : ℤ)) l) x := by
  rw [intStandard.ball_cantorMetricSpace_eq_cylinder, intStandard_succ]

/-- The standard prefix exhaustion of `ℕ` given by `natStandard n = Finset.range n`. -/
def natStandard : Exhaustion ℕ where
  sets := Finset.range
  empty_zero := Finset.range_zero
  mono := fun _ _ h ↦ Finset.range_mono h
  mem_exists i := ⟨i + 1, Finset.mem_range.mpr (Nat.lt_succ_self i)⟩

/-- Value of `Exhaustion.natStandard` at level `n`. -/
@[simp, grind =]
theorem natStandard_apply (n : ℕ) : natStandard n = Finset.range n := rfl

/-- Membership characterization for `Exhaustion.natStandard`. -/
theorem mem_natStandard_iff (n i : ℕ) : i ∈ natStandard n ↔ i < n :=
  Finset.mem_range

end StandardExhaustions

end Exhaustion

/-! ### 6. Concrete Positive and Negative Witnesses -/

section Witnesses

private lemma cantorDist_eq_inv_pow_of_agreeLevel {ι A : Type*} (E : Exhaustion ι)
    {x y : ι → A} (hne : x ≠ y) {k : ℕ} (hagree : ∀ i ∈ E k, x i = y i)
    (hdiff : ∃ i ∈ E (k + 1), x i ≠ y i) :
    E.cantorDist x y = (1 / 2 : ℝ) ^ k := by
  have hk_eq : E.agreeLevel x y = k := by
    apply le_antisymm
    · exact Nat.lt_succ_iff.mp ((E.agreeLevel_lt_iff_of_ne hne (k + 1)).mpr hdiff)
    · exact (E.le_agreeLevel_iff_of_ne hne k).mpr hagree
  rw [E.cantorDist_of_ne hne, hk_eq, zpow_neg, zpow_natCast, ← one_div, one_div_pow]

private lemma natStandard_cantorDist_eq {A : Type*} {x y : ℕ → A} {k : ℕ}
    (hagree : ∀ i < k, x i = y i) (hdiff : x k ≠ y k) :
    Exhaustion.natStandard.cantorDist x y = (1 / 2 : ℝ) ^ k :=
  cantorDist_eq_inv_pow_of_agreeLevel Exhaustion.natStandard (fun h ↦ hdiff (congrFun h k))
    (fun i hi ↦ hagree i ((Exhaustion.mem_natStandard_iff k i).mp hi))
    ⟨k, (Exhaustion.mem_natStandard_iff (k + 1) k).mpr (Nat.lt_succ_self k), hdiff⟩

/-- Constant `false` configuration on `ℕ`. -/
def natConstFalse : ℕ → Bool := fun _ ↦ false

/-- Binary configuration on `ℕ` equal to `false` at `0` and `true` from `1` onward. -/
def natStepOne : ℕ → Bool := fun n ↦ decide (1 ≤ n)

/-- Binary configuration on `ℕ` equal to `false` on `{0, 1}` and `true` from `2` onward. -/
def natStepTwo : ℕ → Bool := fun n ↦ decide (2 ≤ n)

/-- Exact generalized Cantor distance between `natConstFalse` and `natStepTwo` under
`Exhaustion.natStandard`, equal to `1 / 4`. -/
theorem cantorDist_natConstFalse_natStepTwo :
    Exhaustion.natStandard.cantorDist natConstFalse natStepTwo = (1 / 4 : ℝ) := by
  have h := natStandard_cantorDist_eq (x := natConstFalse) (y := natStepTwo) (k := 2)
    (fun i hi ↦ by rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> rfl)
    (by decide)
  norm_num at h ⊢
  exact h

/-- Exact generalized Cantor distance between `natConstFalse` and `natStepOne` under
`Exhaustion.natStandard`, equal to `1 / 2`. -/
theorem cantorDist_natConstFalse_natStepOne :
    Exhaustion.natStandard.cantorDist natConstFalse natStepOne = (1 / 2 : ℝ) := by
  have h := natStandard_cantorDist_eq (x := natConstFalse) (y := natStepOne) (k := 1)
    (fun i hi ↦ by obtain rfl : i = 0 := (by omega); rfl) (by decide)
  norm_num at h ⊢
  exact h

/-- Exact generalized Cantor distance between `natStepOne` and `natStepTwo` under
`Exhaustion.natStandard`, equal to `1 / 2`. -/
theorem cantorDist_natStepOne_natStepTwo :
    Exhaustion.natStandard.cantorDist natStepOne natStepTwo = (1 / 2 : ℝ) := by
  have h := natStandard_cantorDist_eq (x := natStepOne) (y := natStepTwo) (k := 1)
    (fun i hi ↦ by obtain rfl : i = 0 := (by omega); rfl) (by decide)
  norm_num at h ⊢
  exact h

/-- Concrete ultrametric witness on `ℕ → Bool`: `natConstFalse`, `natStepOne`, and `natStepTwo`
form a non-degenerate isosceles triangle with `d(x, z) = 1 / 4 < max(d(x, y), d(y, z)) = 1 / 2`.
-/
theorem cantorDist_natConstFalse_strict_ultrametric :
    Exhaustion.natStandard.cantorDist natConstFalse natStepTwo <
      max (Exhaustion.natStandard.cantorDist natConstFalse natStepOne)
        (Exhaustion.natStandard.cantorDist natStepOne natStepTwo) := by
  rw [cantorDist_natConstFalse_natStepTwo, cantorDist_natConstFalse_natStepOne,
    cantorDist_natStepOne_natStepTwo]
  norm_num

/-- Constant `false` configuration on `ℤ`. -/
def intConstFalse : ℤ → Bool := fun _ ↦ false

/-- Binary configuration on `ℤ` equal to `true` solely at index `1`. -/
def intSingleOne : ℤ → Bool := fun k ↦ decide (k = 1)

/-- Exact generalized Cantor distance between `intConstFalse` and `intSingleOne` under
`Exhaustion.intStandard`, equal to `1 / 2`. -/
theorem cantorDist_intConstFalse_intSingleOne :
    Exhaustion.intStandard.cantorDist intConstFalse intSingleOne = (1 / 2 : ℝ) := by
  have hne : intConstFalse ≠ intSingleOne := fun h ↦ by
    have h1 := congrFun h 1
    simp [intConstFalse, intSingleOne] at h1
  have h := cantorDist_eq_inv_pow_of_agreeLevel Exhaustion.intStandard hne (k := 1)
    (fun i hi ↦ by
      rw [Exhaustion.mem_intStandard_succ_iff] at hi
      obtain rfl : i = 0 := by omega
      simp [intConstFalse, intSingleOne])
    ⟨1, by rw [Exhaustion.mem_intStandard_succ_iff]; omega, by simp [intConstFalse, intSingleOne]⟩
  norm_num at h ⊢
  exact h

/-- Coordinate reversal `x ↦ (k ↦ x (-k))` is an isometry on `(ℤ → Bool)` equipped with
`Exhaustion.intStandard.cantorMetricSpace Bool`. -/
theorem isometry_rev_intStandard_bool :
    @Isometry (ℤ → Bool) (ℤ → Bool)
      (Exhaustion.intStandard.cantorMetricSpace Bool).toPseudoMetricSpace.toPseudoEMetricSpace
      (Exhaustion.intStandard.cantorMetricSpace Bool).toPseudoMetricSpace.toPseudoEMetricSpace
      (fun x : ℤ → Bool ↦ fun k ↦ x (-k)) :=
  Exhaustion.intStandard.isometry_comp_of_equiv_image (e := Equiv.neg ℤ)
    Exhaustion.neg_mem_intStandard_iff

/-- Reversal preserves the distance `1 / 2` between `intConstFalse` and `intSingleOne`. -/
theorem cantorDist_rev_intConstFalse_intSingleOne :
    Exhaustion.intStandard.cantorDist (fun k ↦ intConstFalse (-k)) (fun k ↦ intSingleOne (-k)) =
      (1 / 2 : ℝ) := by
  have h := Exhaustion.intStandard.cantorDist_comp_eq_of_equiv (e := Equiv.neg ℤ)
    Exhaustion.neg_mem_intStandard_iff intConstFalse intSingleOne
  exact h.trans cantorDist_intConstFalse_intSingleOne

/-- Negative witness for contraction/isometry hypotheses: shifting by `1 : ℤ` fails window
invariance `i ∈ E n → φ i ∈ E n` and strictly expands `intStandard.cantorDist` from `1 / 2` to
`1` on `(intConstFalse, intSingleOne)`. -/
theorem cantorDist_shift_one_intSingleOne_gt :
    Exhaustion.intStandard.cantorDist intConstFalse intSingleOne <
      Exhaustion.intStandard.cantorDist (shift (1 : ℤ) intConstFalse)
        (shift (1 : ℤ) intSingleOne) := by
  have hne : shift (1 : ℤ) intConstFalse ≠ shift (1 : ℤ) intSingleOne := fun h ↦ by
    have h0 := congrFun h 0
    simp [shift_apply, intConstFalse, intSingleOne] at h0
  have hshift := cantorDist_eq_inv_pow_of_agreeLevel Exhaustion.intStandard hne (k := 0)
    (fun i hi ↦ by
      rw [Exhaustion.intStandard_zero] at hi
      exact (Finset.notMem_empty i hi).elim)
    ⟨0, by rw [Exhaustion.mem_intStandard_succ_iff]; omega, by
      simp [shift_apply, intConstFalse, intSingleOne]⟩
  rw [cantorDist_intConstFalse_intSingleOne, hshift]
  norm_num

/-- Negative witness for `Injective f` in `cantorDist_post_comp_eq_of_injective`: constant
post-composition collapses distinct configurations at distance `1 / 2` to distance `0`. -/
theorem cantorDist_const_post_comp_ne :
    Exhaustion.intStandard.cantorDist ((fun _ : Bool ↦ false) ∘ intConstFalse)
        ((fun _ : Bool ↦ false) ∘ intSingleOne) ≠
      Exhaustion.intStandard.cantorDist intConstFalse intSingleOne := by
  have heq : (fun _ : Bool ↦ false) ∘ intConstFalse = (fun _ : Bool ↦ false) ∘ intSingleOne :=
    rfl
  rw [heq, Exhaustion.intStandard.cantorDist_self, cantorDist_intConstFalse_intSingleOne]
  norm_num

end Witnesses

end SymbolicDynamics.FullShift
