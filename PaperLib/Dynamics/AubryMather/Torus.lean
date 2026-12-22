module

public import PaperLib.Dynamics.Hamiltonian.LaxOleinik.Semigroup
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Euclidean Torus Covering, Lattice Periodicity, and Descent

This module provides the canonical covering-space interface between the Euclidean space
`EuclideanSpace ℝ (Fin d)` (with its Euclidean `L²` norm `‖·‖`) and the unit torus
`UnitAddTorus (Fin d) = (ℝ / ℤ)^d`, bridging `TauCeti.UnitAddTorus` and coordinatewise
`ℤ`-periodicity (`Dynamics.IsZPeriodic`).

## Main declarations

- `Dynamics.intLatticeVec`, `Dynamics.intShift`: integer lattice vectors in
  `EuclideanSpace ℝ (Fin d)` and isometric lattice translations.
- `Dynamics.IsLatticePeriodic`, `Dynamics.isLatticePeriodic_iff_isZPeriodic`,
  `Dynamics.IsPhaseLatticePeriodic`: lattice periodicity for configuration-space and
  phase-space functions, together with closure rules and non-vacuity witnesses.
- `Dynamics.toUnitAddTorus`, `Dynamics.isOpenQuotientMap_toUnitAddTorus`,
  `Dynamics.fundamentalCube`, `Dynamics.torusToFundamental`: the open quotient covering map onto
  `UnitAddTorus (Fin d)`, the half-open fundamental cube `[0, 1)^d`, and its measurable section.
- `Dynamics.descendLatticePeriodic`, `Dynamics.descendPhasePeriodic`,
  `Dynamics.IsPhaseLatticePeriodic.exists_bound_on_ball`: descent of lattice-periodic functions to
  `UnitAddTorus (Fin d)` and uniform bounds on bounded-velocity strips.
- `Dynamics.IsLatticePeriodic.exists_isMaxOn_univ`,
  `Dynamics.IsLatticePeriodic.exists_isMinOn_univ`,
  `Dynamics.IsLatticePeriodic.uniformContinuous_of_continuous`,
  `Dynamics.abs_sub_le_of_isLatticePeriodic_lipschitz`,
  `Dynamics.exists_subseq_tendstoUniformly_of_isLatticePeriodic_lipschitz`: compactness,
  oscillation bounds, and Arzelà–Ascoli sequential compactness for periodic Lipschitz families.
-/

@[expose] public section

namespace Dynamics

open Filter Metric Set Topology
open scoped BoundedContinuousFunction

/-! ### Integer lattice vectors and shifts -/

section LatticeShifts

variable {d : ℕ}

/-- Embed an integer lattice vector `k : Fin d → ℤ` into `EuclideanSpace ℝ (Fin d)`. -/
def intLatticeVec (k : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ (k i : ℝ))

/-- Definitional equality for `Dynamics.intLatticeVec`. -/
lemma intLatticeVec_def (k : Fin d → ℤ) :
    intLatticeVec k = WithLp.toLp 2 (fun i ↦ (k i : ℝ)) :=
  rfl

/-- Coordinate evaluation of `Dynamics.intLatticeVec`. -/
@[simp, grind =]
lemma intLatticeVec_apply (k : Fin d → ℤ) (i : Fin d) :
    intLatticeVec k i = (k i : ℝ) :=
  rfl

/-- The zero lattice vector maps to `0 : EuclideanSpace ℝ (Fin d)`. -/
@[simp]
lemma intLatticeVec_zero : intLatticeVec (0 : Fin d → ℤ) = 0 := by
  ext i
  simp

/-- `Dynamics.intLatticeVec` preserves addition. -/
lemma intLatticeVec_add (k₁ k₂ : Fin d → ℤ) :
    intLatticeVec (k₁ + k₂) = intLatticeVec k₁ + intLatticeVec k₂ := by
  ext i
  simp

/-- `Dynamics.intLatticeVec` preserves negation. -/
lemma intLatticeVec_neg (k : Fin d → ℤ) :
    intLatticeVec (-k) = -intLatticeVec k := by
  ext i
  simp

/-- `Dynamics.intLatticeVec` preserves subtraction. -/
lemma intLatticeVec_sub (k₁ k₂ : Fin d → ℤ) :
    intLatticeVec (k₁ - k₂) = intLatticeVec k₁ - intLatticeVec k₂ := by
  ext i
  simp

/-- `Dynamics.intLatticeVec` is injective. -/
theorem intLatticeVec_injective : Function.Injective (intLatticeVec (d := d)) := by
  intro k₁ k₂ h
  funext i
  have hi : (k₁ i : ℝ) = (k₂ i : ℝ) := by
    simpa only [intLatticeVec_apply] using congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) h
  exact Int.cast_injective hi

/-- Translate a point `x : EuclideanSpace ℝ (Fin d)` by the integer lattice vector `k`. -/
def intShift (k : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  x + intLatticeVec k

/-- Definitional equality for `Dynamics.intShift`. -/
lemma intShift_def (k : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    intShift k x = x + intLatticeVec k :=
  rfl

/-- Coordinate evaluation of `Dynamics.intShift`. -/
@[simp, grind =]
lemma intShift_apply (k : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    intShift k x i = x i + (k i : ℝ) :=
  rfl

/-- Shifting by the zero lattice vector is the identity. -/
@[simp]
lemma intShift_zero (x : EuclideanSpace ℝ (Fin d)) : intShift 0 x = x := by
  ext i
  simp

/-- Composition law for integer lattice translations. -/
lemma intShift_add (k₁ k₂ : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    intShift (k₁ + k₂) x = intShift k₁ (intShift k₂ x) := by
  ext i
  simp
  ring

/-- Shifting by `k` and then `-k` recovers the original point. -/
@[simp]
lemma intShift_neg_cancel (k : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    intShift (-k) (intShift k x) = x := by
  ext i
  simp

/-- Integer lattice translation is continuous. -/
theorem continuous_intShift (k : Fin d → ℤ) : Continuous (intShift k) :=
  continuous_id.add continuous_const

/-- Integer lattice translation is measurable. -/
theorem measurable_intShift (k : Fin d → ℤ) : Measurable (intShift k) :=
  (continuous_intShift k).measurable

/-- Integer lattice translation is an isometry of `EuclideanSpace ℝ (Fin d)`. -/
theorem isometry_intShift (k : Fin d → ℤ) : Isometry (intShift k) :=
  isometry_add_right (intLatticeVec k)

/-- Simultaneous lattice translation preserves Euclidean separation. -/
@[simp]
lemma norm_intShift_sub_intShift (k : Fin d → ℤ) (x y : EuclideanSpace ℝ (Fin d)) :
    ‖intShift k x - intShift k y‖ = ‖x - y‖ := by
  simp only [intShift_def, add_sub_add_right_eq_sub]

end LatticeShifts

/-! ### Lattice periodicity predicates -/

section LatticePeriodicity

variable {d : ℕ}

/-- `ℤ^d`-lattice periodicity on `EuclideanSpace ℝ (Fin d)`: `f (intShift k x) = f x` for all
`x` and `k : Fin d → ℤ`. -/
def IsLatticePeriodic {α : Type*} (f : EuclideanSpace ℝ (Fin d) → α) : Prop :=
  ∀ (x : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ), f (intShift k x) = f x

/-- Definitional equality for `Dynamics.IsLatticePeriodic`. -/
lemma isLatticePeriodic_def {α : Type*} (f : EuclideanSpace ℝ (Fin d) → α) :
    IsLatticePeriodic f =
      ∀ (x : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ), f (intShift k x) = f x :=
  rfl

/-- Unfolding characterization of `Dynamics.IsLatticePeriodic`. -/
@[simp, grind =]
lemma isLatticePeriodic_iff {α : Type*} {f : EuclideanSpace ℝ (Fin d) → α} :
    IsLatticePeriodic f ↔
      ∀ (x : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ), f (intShift k x) = f x :=
  Iff.rfl

/-- Bridge between `Dynamics.IsLatticePeriodic` on `EuclideanSpace ℝ (Fin d)` and
`Dynamics.IsZPeriodic` on `Fin d → ℝ` via `WithLp.equiv 2 (Fin d → ℝ)`. -/
theorem isLatticePeriodic_iff_isZPeriodic {α : Type*} (f : EuclideanSpace ℝ (Fin d) → α) :
    IsLatticePeriodic f ↔ IsZPeriodic (f ∘ (WithLp.equiv 2 (Fin d → ℝ)).symm) := by
  constructor
  · intro hf x k
    exact hf ((WithLp.equiv 2 (Fin d → ℝ)).symm x) k
  · intro hf x k
    exact hf (WithLp.equiv 2 (Fin d → ℝ) x) k

/-- Every constant function on `EuclideanSpace ℝ (Fin d)` is lattice-periodic. -/
lemma isLatticePeriodic_const {α : Type*} (c : α) :
    IsLatticePeriodic (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) :=
  fun _ _ ↦ rfl

/-- Pointwise sum of lattice-periodic functions is lattice-periodic. -/
lemma IsLatticePeriodic.add {α : Type*} [Add α] {f g : EuclideanSpace ℝ (Fin d) → α}
    (hf : IsLatticePeriodic f) (hg : IsLatticePeriodic g) :
    IsLatticePeriodic (fun x ↦ f x + g x) :=
  fun x k ↦ by dsimp only; rw [hf x k, hg x k]

/-- Pointwise difference of lattice-periodic functions is lattice-periodic. -/
lemma IsLatticePeriodic.sub {α : Type*} [Sub α] {f g : EuclideanSpace ℝ (Fin d) → α}
    (hf : IsLatticePeriodic f) (hg : IsLatticePeriodic g) :
    IsLatticePeriodic (fun x ↦ f x - g x) :=
  fun x k ↦ by dsimp only; rw [hf x k, hg x k]

/-- Pointwise product of lattice-periodic functions is lattice-periodic. -/
lemma IsLatticePeriodic.mul {α : Type*} [Mul α] {f g : EuclideanSpace ℝ (Fin d) → α}
    (hf : IsLatticePeriodic f) (hg : IsLatticePeriodic g) :
    IsLatticePeriodic (fun x ↦ f x * g x) :=
  fun x k ↦ by dsimp only; rw [hf x k, hg x k]

/-- Scalar multiple of a lattice-periodic function is lattice-periodic. -/
lemma IsLatticePeriodic.smul {R α : Type*} [SMul R α] (c : R)
    {f : EuclideanSpace ℝ (Fin d) → α} (hf : IsLatticePeriodic f) :
    IsLatticePeriodic (fun x ↦ c • f x) :=
  fun x k ↦ by dsimp only; rw [hf x k]

/-- Pointwise negation of a lattice-periodic function is lattice-periodic. -/
lemma IsLatticePeriodic.neg {α : Type*} [Neg α] {f : EuclideanSpace ℝ (Fin d) → α}
    (hf : IsLatticePeriodic f) : IsLatticePeriodic (fun x ↦ -f x) :=
  fun x k ↦ by dsimp only; rw [hf x k]

/-- Post-composition preserves lattice periodicity. -/
lemma IsLatticePeriodic.comp {α β : Type*} (g : α → β) {f : EuclideanSpace ℝ (Fin d) → α}
    (hf : IsLatticePeriodic f) : IsLatticePeriodic (g ∘ f) :=
  fun x k ↦ congrArg g (hf x k)

/-- Positive non-constant witness for `Dynamics.IsLatticePeriodic`: the fractional part of the
zeroth coordinate is lattice-periodic whenever `d ≠ 0`. -/
theorem isLatticePeriodic_fract_zero [NeZero d] :
    IsLatticePeriodic (fun x : EuclideanSpace ℝ (Fin d) ↦ Int.fract (x 0)) := fun x k ↦ by
  dsimp only
  rw [intShift_apply, Int.fract_add_intCast]

/-- Negative witness for `Dynamics.IsLatticePeriodic`: the zeroth coordinate projection is not
lattice-periodic whenever `d ≠ 0`. -/
theorem not_isLatticePeriodic_coord_zero [NeZero d] :
    ¬ IsLatticePeriodic (fun x : EuclideanSpace ℝ (Fin d) ↦ x 0) := by
  intro h
  have h0 := h 0 (fun _ ↦ 1)
  simp at h0

/-- On any nontrivial Euclidean space (`d ≠ 0`), there exist both a lattice-periodic function and a
function that fails lattice periodicity. -/
theorem exists_isLatticePeriodic_and_not [NeZero d] :
    ∃ f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ, IsLatticePeriodic f₁ ∧ ¬ IsLatticePeriodic f₂ :=
  ⟨fun x ↦ Int.fract (x 0), fun x ↦ x 0, isLatticePeriodic_fract_zero,
    not_isLatticePeriodic_coord_zero⟩

/-- Position-variable `ℤ^d`-lattice periodicity on the phase space
`EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)`. -/
def IsPhaseLatticePeriodic {α : Type*}
    (f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → α) : Prop :=
  ∀ (x v : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ), f (intShift k x, v) = f (x, v)

/-- Definitional equality for `Dynamics.IsPhaseLatticePeriodic`. -/
lemma isPhaseLatticePeriodic_def {α : Type*}
    (f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → α) :
    IsPhaseLatticePeriodic f =
      ∀ (x v : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ), f (intShift k x, v) = f (x, v) :=
  rfl

/-- Unfolding characterization of `Dynamics.IsPhaseLatticePeriodic`. -/
@[simp, grind =]
lemma isPhaseLatticePeriodic_iff {α : Type*}
    {f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → α} :
    IsPhaseLatticePeriodic f ↔
      ∀ (x v : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ), f (intShift k x, v) = f (x, v) :=
  Iff.rfl

/-- Positive non-constant witness for `Dynamics.IsPhaseLatticePeriodic` whenever `d ≠ 0`. -/
theorem isPhaseLatticePeriodic_fract_zero [NeZero d] :
    IsPhaseLatticePeriodic
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ Int.fract (p.1 0)) :=
  fun x _ k ↦ by
    dsimp only
    rw [intShift_apply, Int.fract_add_intCast]

/-- Negative witness for `Dynamics.IsPhaseLatticePeriodic` whenever `d ≠ 0`. -/
theorem not_isPhaseLatticePeriodic_fst_zero [NeZero d] :
    ¬ IsPhaseLatticePeriodic
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p.1 0) := by
  intro h
  have h0 := h 0 0 (fun _ ↦ 1)
  simp at h0

/-- On any nontrivial phase space (`d ≠ 0`), there exist both a phase lattice-periodic function and
a function failing phase lattice periodicity. -/
theorem exists_isPhaseLatticePeriodic_and_not [NeZero d] :
    ∃ f₁ f₂ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ,
      IsPhaseLatticePeriodic f₁ ∧ ¬ IsPhaseLatticePeriodic f₂ :=
  ⟨fun p ↦ Int.fract (p.1 0), fun p ↦ p.1 0, isPhaseLatticePeriodic_fract_zero,
    not_isPhaseLatticePeriodic_fst_zero⟩

end LatticePeriodicity

/-! ### Projection to `UnitAddTorus` and fundamental cube `[0, 1)^d` -/

section TorusProjection

variable {d : ℕ}

/-- Canonical covering projection from `EuclideanSpace ℝ (Fin d)` onto `UnitAddTorus (Fin d)`,
reducing each coordinate modulo `1`. -/
noncomputable def toUnitAddTorus (x : EuclideanSpace ℝ (Fin d)) : UnitAddTorus (Fin d) :=
  fun i ↦ (x i : UnitAddCircle)

/-- Definitional equality for `Dynamics.toUnitAddTorus`. -/
lemma toUnitAddTorus_def (x : EuclideanSpace ℝ (Fin d)) :
    toUnitAddTorus x = fun i ↦ (x i : UnitAddCircle) :=
  rfl

/-- Coordinate evaluation of `Dynamics.toUnitAddTorus`. -/
@[simp, grind =]
lemma toUnitAddTorus_apply (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    toUnitAddTorus x i = (x i : UnitAddCircle) :=
  rfl

/-- `Dynamics.toUnitAddTorus` is surjective onto `UnitAddTorus (Fin d)`. -/
theorem toUnitAddTorus_surjective : Function.Surjective (toUnitAddTorus (d := d)) := fun z ↦ by
  obtain ⟨y, hy⟩ := TauCeti.UnitAddTorus.surjective_coe z
  exact ⟨WithLp.toLp 2 y, hy⟩

/-- `Dynamics.toUnitAddTorus` is an open quotient map from `EuclideanSpace ℝ (Fin d)` onto
`UnitAddTorus (Fin d)`. -/
theorem isOpenQuotientMap_toUnitAddTorus : IsOpenQuotientMap (toUnitAddTorus (d := d)) := by
  have hcomp :
      toUnitAddTorus (d := d) =
        (fun y : Fin d → ℝ ↦ fun i ↦ (y i : UnitAddCircle)) ∘
          (EuclideanSpace.equiv (Fin d) ℝ) :=
    rfl
  rw [hcomp]
  exact TauCeti.UnitAddTorus.isOpenQuotientMap_coe.comp
    (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.isOpenQuotientMap

/-- Two points of `EuclideanSpace ℝ (Fin d)` project to the same point of `UnitAddTorus (Fin d)`
if and only if they differ by an integer lattice vector. -/
theorem toUnitAddTorus_eq_iff {x y : EuclideanSpace ℝ (Fin d)} :
    toUnitAddTorus x = toUnitAddTorus y ↔ ∃ k : Fin d → ℤ, y = intShift k x := by
  change ((fun i ↦ (x i : UnitAddCircle)) : UnitAddTorus (Fin d)) =
      (fun i ↦ (y i : UnitAddCircle)) ↔ _
  rw [TauCeti.UnitAddTorus.coe_eq_coe_iff (x := fun i ↦ x i) (y := fun i ↦ y i)]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    ext i
    simpa only [intShift_apply, Pi.add_apply] using congr_fun hk i
  · rintro ⟨k, rfl⟩
    exact ⟨k, funext fun i ↦ rfl⟩

/-- `Dynamics.toUnitAddTorus` is invariant under integer lattice translations. -/
@[simp]
lemma toUnitAddTorus_intShift (k : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    toUnitAddTorus (intShift k x) = toUnitAddTorus x :=
  (toUnitAddTorus_eq_iff.mpr ⟨k, rfl⟩).symm

/-- `Dynamics.toUnitAddTorus` sends `0` to `0`. -/
@[simp]
lemma toUnitAddTorus_zero : toUnitAddTorus (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  ext i
  simp

/-- `Dynamics.toUnitAddTorus` is additive. -/
lemma toUnitAddTorus_add (x y : EuclideanSpace ℝ (Fin d)) :
    toUnitAddTorus (x + y) = toUnitAddTorus x + toUnitAddTorus y := by
  ext i
  simp [toUnitAddTorus_apply]

/-- `Dynamics.toUnitAddTorus` is continuous. -/
theorem continuous_toUnitAddTorus : Continuous (toUnitAddTorus (d := d)) :=
  isOpenQuotientMap_toUnitAddTorus.continuous

/-- `Dynamics.toUnitAddTorus` is uniformly continuous. -/
theorem uniformContinuous_toUnitAddTorus : UniformContinuous (toUnitAddTorus (d := d)) := by
  let hom : EuclideanSpace ℝ (Fin d) →+ UnitAddTorus (Fin d) :=
    AddMonoidHom.mk' toUnitAddTorus toUnitAddTorus_add
  exact uniformContinuous_of_continuousAt_zero hom continuous_toUnitAddTorus.continuousAt

/-- `Dynamics.toUnitAddTorus` is measurable. -/
theorem measurable_toUnitAddTorus : Measurable (toUnitAddTorus (d := d)) :=
  continuous_toUnitAddTorus.measurable

/-- The half-open fundamental cube `[0, 1)^d` inside `EuclideanSpace ℝ (Fin d)`. -/
def fundamentalCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ Ico (0 : ℝ) 1}

/-- Definitional equality for `Dynamics.fundamentalCube`. -/
lemma fundamentalCube_def (d : ℕ) :
    fundamentalCube d = {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x i ∈ Ico (0 : ℝ) 1} :=
  rfl

/-- Membership characterization for `Dynamics.fundamentalCube`. -/
@[simp, grind =]
lemma mem_fundamentalCube_iff {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ fundamentalCube d ↔ ∀ i : Fin d, x i ∈ Ico (0 : ℝ) 1 :=
  Iff.rfl

/-- The fundamental cube `[0, 1)^d` is Borel measurable. -/
theorem measurableSet_fundamentalCube : MeasurableSet (fundamentalCube d) := by
  have heq :
      fundamentalCube d =
        ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹' Ico 0 1 := by
    ext x
    simp
  rw [heq]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_Ico.preimage (EuclideanSpace.proj i).continuous.measurable

/-- The only integer lattice vector lying in the fundamental cube `[0, 1)^d` is `0`. -/
theorem intLatticeVec_mem_fundamentalCube_iff {k : Fin d → ℤ} :
    intLatticeVec k ∈ fundamentalCube d ↔ k = 0 := by
  constructor
  · intro hk
    funext i
    have hi := hk i
    simp only [intLatticeVec_apply, mem_Ico] at hi
    have h0 : (0 : ℤ) ≤ k i := by exact_mod_cast hi.1
    have h1 : k i < (1 : ℤ) := by exact_mod_cast hi.2
    simp only [Pi.zero_apply]
    omega
  · rintro rfl i
    simp

/-- Every point of `EuclideanSpace ℝ (Fin d)` admits an integer lattice shift landing in
`fundamentalCube d`. -/
theorem exists_intShift_mem_fundamentalCube (x : EuclideanSpace ℝ (Fin d)) :
    ∃ k : Fin d → ℤ, intShift k x ∈ fundamentalCube d := by
  refine ⟨fun i ↦ -⌊x i⌋, fun i ↦ ?_⟩
  simp only [intShift_apply, Int.cast_neg, mem_Ico]
  exact ⟨by linarith [Int.floor_le (x i)], by linarith [Int.lt_floor_add_one (x i)]⟩

/-- Every point of `EuclideanSpace ℝ (Fin d)` admits a unique integer lattice shift landing in
`fundamentalCube d`. -/
theorem exists_unique_intShift_mem_fundamentalCube (x : EuclideanSpace ℝ (Fin d)) :
    ∃! k : Fin d → ℤ, intShift k x ∈ fundamentalCube d := by
  obtain ⟨k, hk⟩ := exists_intShift_mem_fundamentalCube x
  refine ⟨k, hk, fun k' hk' ↦ ?_⟩
  funext i
  have hi := hk i
  have hi' := hk' i
  simp only [intShift_apply, mem_Ico] at hi hi'
  have hlt1 : (k' i : ℝ) - (k i : ℝ) < 1 := by linarith
  have hlt2 : (k i : ℝ) - (k' i : ℝ) < 1 := by linarith
  have h1 : k' i - k i < (1 : ℤ) := by exact_mod_cast hlt1
  have h2 : k i - k' i < (1 : ℤ) := by exact_mod_cast hlt2
  omega

/-- Every point of the fundamental cube `[0, 1)^d` has Euclidean norm at most `√d`. -/
theorem norm_le_sqrt_of_mem_fundamentalCube {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ fundamentalCube d) : ‖x‖ ≤ Real.sqrt d := by
  rw [EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  calc
    ∑ i : Fin d, ‖x i‖ ^ 2 ≤ ∑ _i : Fin d, (1 : ℝ) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi := hx i
      rw [Real.norm_eq_abs, abs_of_nonneg hi.1]
      nlinarith [hi.1, hi.2]
    _ = (d : ℝ) := by simp

/-- Any two points `x, y : EuclideanSpace ℝ (Fin d)` have an integer lattice shift of `x` within
Euclidean distance `√d` of `y`. -/
theorem exists_intShift_norm_sub_le (x y : EuclideanSpace ℝ (Fin d)) :
    ∃ k : Fin d → ℤ, ‖y - intShift k x‖ ≤ Real.sqrt d := by
  obtain ⟨k, hk⟩ := exists_intShift_mem_fundamentalCube (y - x)
  refine ⟨-k, ?_⟩
  have heq : y - intShift (-k) x = intShift k (y - x) := by
    ext i
    simp
    ring
  rw [heq]
  exact norm_le_sqrt_of_mem_fundamentalCube hk

/-- Canonical measurable section `UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)` mapping each
point of the torus to its unique representative in `[0, 1)^d`. -/
noncomputable def torusToFundamental (z : UnitAddTorus (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ (AddCircle.equivIco (1 : ℝ) 0 (z i) : ℝ))

/-- Definitional equality for `Dynamics.torusToFundamental`. -/
lemma torusToFundamental_def (z : UnitAddTorus (Fin d)) :
    torusToFundamental z = WithLp.toLp 2 (fun i ↦ (AddCircle.equivIco (1 : ℝ) 0 (z i) : ℝ)) :=
  rfl

/-- Coordinate evaluation of `Dynamics.torusToFundamental`. -/
@[simp, grind =]
lemma torusToFundamental_apply (z : UnitAddTorus (Fin d)) (i : Fin d) :
    torusToFundamental z i = (AddCircle.equivIco (1 : ℝ) 0 (z i) : ℝ) :=
  rfl

/-- The section `Dynamics.torusToFundamental` is Borel measurable. -/
theorem measurable_torusToFundamental : Measurable (torusToFundamental (d := d)) := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have hcoord : Measurable (fun z : UnitAddTorus (Fin d) ↦
      fun i : Fin d ↦ (AddCircle.equivIco (1 : ℝ) 0 (z i) : ℝ)) := by
    refine Measurable.of_eval fun i ↦ ?_
    exact measurable_subtypeVal.comp
      ((AddCircle.measurableEquivIco (1 : ℝ) 0).measurable.comp (measurable_pi_apply i))
  exact (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.measurable.comp hcoord

/-- Every value of `Dynamics.torusToFundamental` lies in `fundamentalCube d`. -/
theorem torusToFundamental_mem (z : UnitAddTorus (Fin d)) :
    torusToFundamental z ∈ fundamentalCube d := fun i ↦ by
  simpa only [torusToFundamental_apply,
    zero_add] using (AddCircle.equivIco (1 : ℝ) 0 (z i)).property

/-- `Dynamics.torusToFundamental` is a right inverse of `Dynamics.toUnitAddTorus`. -/
@[simp]
lemma toUnitAddTorus_torusToFundamental (z : UnitAddTorus (Fin d)) :
    toUnitAddTorus (torusToFundamental z) = z := by
  ext i
  exact AddCircle.coe_equivIco

/-- On `fundamentalCube d`, `Dynamics.torusToFundamental` is a left inverse of
`Dynamics.toUnitAddTorus`. -/
theorem torusToFundamental_toUnitAddTorus_of_mem {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ fundamentalCube d) : torusToFundamental (toUnitAddTorus x) = x := by
  ext i
  have hi : x i ∈ Ico (0 : ℝ) (0 + 1) := by simpa only [zero_add] using hx i
  simpa only [torusToFundamental_apply, toUnitAddTorus_apply] using
    AddCircle.equivIco_coe_of_mem (p := (1 : ℝ)) (a := (0 : ℝ)) hi

end TorusProjection

/-! ### Descent, extrema, oscillation bounds, and Arzelà–Ascoli compactness -/

section DescentAndCompactness

variable {d : ℕ}

/-- Descend a function `f : EuclideanSpace ℝ (Fin d) → α` to `UnitAddTorus (Fin d)` via the
canonical section `torusToFundamental`. -/
noncomputable def descendLatticePeriodic {α : Type*} (f : EuclideanSpace ℝ (Fin d) → α)
    (z : UnitAddTorus (Fin d)) : α :=
  f (torusToFundamental z)

/-- Definitional equality for `Dynamics.descendLatticePeriodic`. -/
lemma descendLatticePeriodic_def {α : Type*} (f : EuclideanSpace ℝ (Fin d) → α)
    (z : UnitAddTorus (Fin d)) :
    descendLatticePeriodic f z = f (torusToFundamental z) :=
  rfl

/-- Evaluation of `Dynamics.descendLatticePeriodic`. -/
@[simp, grind =]
lemma descendLatticePeriodic_apply {α : Type*} (f : EuclideanSpace ℝ (Fin d) → α)
    (z : UnitAddTorus (Fin d)) :
    descendLatticePeriodic f z = f (torusToFundamental z) :=
  rfl

/-- A lattice-periodic function factors through `toUnitAddTorus` via `descendLatticePeriodic`. -/
theorem IsLatticePeriodic.descendLatticePeriodic_toUnitAddTorus {α : Type*}
    {f : EuclideanSpace ℝ (Fin d) → α} (hf : IsLatticePeriodic f)
    (x : EuclideanSpace ℝ (Fin d)) :
    descendLatticePeriodic f (toUnitAddTorus x) = f x := by
  have heq : toUnitAddTorus x = toUnitAddTorus (torusToFundamental (toUnitAddTorus x)) := by
    simp
  obtain ⟨k, hk⟩ := toUnitAddTorus_eq_iff.mp heq
  rw [descendLatticePeriodic_apply, hk]
  exact hf x k

/-- A continuous lattice-periodic function descends to a continuous function on
`UnitAddTorus (Fin d)`. -/
theorem IsLatticePeriodic.continuous_descendLatticePeriodic {α : Type*} [TopologicalSpace α]
    {f : EuclideanSpace ℝ (Fin d) → α} (hf : IsLatticePeriodic f) (hc : Continuous f) :
    Continuous (descendLatticePeriodic f) := by
  refine isOpenQuotientMap_toUnitAddTorus.continuous_comp_iff.mp ?_
  have hcomp : descendLatticePeriodic f ∘ toUnitAddTorus = f :=
    funext hf.descendLatticePeriodic_toUnitAddTorus
  rwa [hcomp]

/-- The descent of a measurable function along `torusToFundamental` is measurable. -/
theorem measurable_descendLatticePeriodic {α : Type*} [MeasurableSpace α]
    {f : EuclideanSpace ℝ (Fin d) → α} (hm : Measurable f) :
    Measurable (descendLatticePeriodic f) :=
  hm.comp measurable_torusToFundamental

/-- Descend a phase-space function `f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → α`
to `UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)` via `torusToFundamental` in the position
coordinate. -/
noncomputable def descendPhasePeriodic {α : Type*}
    (f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → α)
    (zv : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) : α :=
  f (torusToFundamental zv.1, zv.2)

/-- Definitional equality for `Dynamics.descendPhasePeriodic`. -/
lemma descendPhasePeriodic_def {α : Type*}
    (f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → α)
    (zv : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) :
    descendPhasePeriodic f zv = f (torusToFundamental zv.1, zv.2) :=
  rfl

/-- Evaluation of `Dynamics.descendPhasePeriodic`. -/
@[simp, grind =]
lemma descendPhasePeriodic_apply {α : Type*}
    (f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → α)
    (zv : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) :
    descendPhasePeriodic f zv = f (torusToFundamental zv.1, zv.2) :=
  rfl

/-- A phase lattice-periodic function factors through `(toUnitAddTorus, id)` via
`descendPhasePeriodic`. -/
theorem IsPhaseLatticePeriodic.descendPhasePeriodic_toUnitAddTorus {α : Type*}
    {f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → α} (hf : IsPhaseLatticePeriodic f)
    (x v : EuclideanSpace ℝ (Fin d)) :
    descendPhasePeriodic f (toUnitAddTorus x, v) = f (x, v) := by
  have heq : toUnitAddTorus x = toUnitAddTorus (torusToFundamental (toUnitAddTorus x)) := by
    simp
  obtain ⟨k, hk⟩ := toUnitAddTorus_eq_iff.mp heq
  rw [descendPhasePeriodic_apply, hk]
  exact hf x v k

/-- A continuous phase lattice-periodic function descends to a continuous function on
`UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)`. -/
theorem IsPhaseLatticePeriodic.continuous_descendPhasePeriodic {α : Type*} [TopologicalSpace α]
    {f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → α} (hf : IsPhaseLatticePeriodic f)
    (hc : Continuous f) : Continuous (descendPhasePeriodic f) := by
  have hq : IsOpenQuotientMap
      (Prod.map (toUnitAddTorus (d := d)) (id : EuclideanSpace ℝ (Fin d) → _)) :=
    ⟨toUnitAddTorus_surjective.prodMap Function.surjective_id,
      continuous_toUnitAddTorus.prodMap continuous_id,
      isOpenQuotientMap_toUnitAddTorus.isOpenMap.prodMap IsOpenMap.id⟩
  refine hq.continuous_comp_iff.mp ?_
  have hcomp :
      descendPhasePeriodic f ∘
          Prod.map (toUnitAddTorus (d := d)) (id : EuclideanSpace ℝ (Fin d) → _) = f :=
    funext fun p ↦ hf.descendPhasePeriodic_toUnitAddTorus p.1 p.2
  rwa [hcomp]

/-- The descent of a measurable phase-space function along `(torusToFundamental, id)` is
measurable. -/
theorem measurable_descendPhasePeriodic {α : Type*} [MeasurableSpace α]
    {f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → α} (hm : Measurable f) :
    Measurable (descendPhasePeriodic f) :=
  hm.comp (measurable_torusToFundamental.prodMap measurable_id)

/-- A continuous phase lattice-periodic function into a seminormed group is uniformly bounded on
every bounded-velocity strip `‖v‖ ≤ R` (`0 ≤ R`). -/
theorem IsPhaseLatticePeriodic.exists_bound_on_ball {F : Type*} [SeminormedAddCommGroup F]
    {f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → F} (hf : IsPhaseLatticePeriodic f)
    (hc : Continuous f) {R : ℝ} (hR : 0 ≤ R) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ x v : EuclideanSpace ℝ (Fin d), ‖v‖ ≤ R → ‖f (x, v)‖ ≤ M := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  set S : Set (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    (univ : Set (UnitAddTorus (Fin d))) ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin d)) R
  have hcomp : IsCompact S := isCompact_univ.prod (isCompact_closedBall 0 R)
  have hne : S.Nonempty := ⟨(0, 0), mem_univ 0, mem_closedBall_self hR⟩
  have hnorm : Continuous (fun zv : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖descendPhasePeriodic f zv‖) :=
    (hf.continuous_descendPhasePeriodic hc).norm
  obtain ⟨zv₀, -, hmax⟩ := hcomp.exists_isMaxOn hne hnorm.continuousOn
  refine ⟨‖descendPhasePeriodic f zv₀‖, norm_nonneg _, fun x v hv ↦ ?_⟩
  have hmem : (toUnitAddTorus x, v) ∈ S :=
    ⟨mem_univ _, by simpa only [mem_closedBall, dist_zero_right] using hv⟩
  rw [← hf.descendPhasePeriodic_toUnitAddTorus x v]
  exact hmax hmem

/-- A continuous real-valued lattice-periodic function attains a global maximum on
`EuclideanSpace ℝ (Fin d)`. -/
theorem IsLatticePeriodic.exists_isMaxOn_univ {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsLatticePeriodic f) (hc : Continuous f) :
    ∃ x : EuclideanSpace ℝ (Fin d), IsMaxOn f univ x := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  obtain ⟨z₀, -, hz₀⟩ :=
    isCompact_univ.exists_isMaxOn (univ_nonempty (α := UnitAddTorus (Fin d)))
      (hf.continuous_descendLatticePeriodic hc).continuousOn
  refine ⟨torusToFundamental z₀, fun x _ ↦ ?_⟩
  change f x ≤ f (torusToFundamental z₀)
  rw [← hf.descendLatticePeriodic_toUnitAddTorus x]
  exact hz₀ (mem_univ _)

/-- A continuous real-valued lattice-periodic function attains a global minimum on
`EuclideanSpace ℝ (Fin d)`. -/
theorem IsLatticePeriodic.exists_isMinOn_univ {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsLatticePeriodic f) (hc : Continuous f) :
    ∃ x : EuclideanSpace ℝ (Fin d), IsMinOn f univ x := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  obtain ⟨z₀, -, hz₀⟩ :=
    isCompact_univ.exists_isMinOn (univ_nonempty (α := UnitAddTorus (Fin d)))
      (hf.continuous_descendLatticePeriodic hc).continuousOn
  refine ⟨torusToFundamental z₀, fun x _ ↦ ?_⟩
  change f (torusToFundamental z₀) ≤ f x
  rw [← hf.descendLatticePeriodic_toUnitAddTorus x]
  exact hz₀ (mem_univ _)

/-- The range of a continuous real-valued lattice-periodic function is bounded above. -/
theorem IsLatticePeriodic.bddAbove_range {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsLatticePeriodic f) (hc : Continuous f) : BddAbove (range f) := by
  obtain ⟨x₀, hx₀⟩ := hf.exists_isMaxOn_univ hc
  exact ⟨f x₀, by rintro _ ⟨x, rfl⟩; exact hx₀ (mem_univ x)⟩

/-- The range of a continuous real-valued lattice-periodic function is bounded below. -/
theorem IsLatticePeriodic.bddBelow_range {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsLatticePeriodic f) (hc : Continuous f) : BddBelow (range f) := by
  obtain ⟨x₀, hx₀⟩ := hf.exists_isMinOn_univ hc
  exact ⟨f x₀, by rintro _ ⟨x, rfl⟩; exact hx₀ (mem_univ x)⟩

/-- A continuous real-valued lattice-periodic function is uniformly bounded in absolute value. -/
theorem IsLatticePeriodic.exists_abs_le {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsLatticePeriodic f) (hc : Continuous f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : EuclideanSpace ℝ (Fin d), |f x| ≤ M := by
  obtain ⟨x₀, hx₀⟩ := hf.exists_isMaxOn_univ hc
  obtain ⟨x₁, hx₁⟩ := hf.exists_isMinOn_univ hc
  refine ⟨max |f x₀| |f x₁|, le_trans (abs_nonneg _) (le_max_left _ _), fun x ↦ ?_⟩
  have hmin : f x₁ ≤ f x := hx₁ (mem_univ x)
  have hmax : f x ≤ f x₀ := hx₀ (mem_univ x)
  rw [abs_le]
  exact ⟨by linarith [neg_abs_le (f x₁), le_max_right |f x₀| |f x₁|],
    by linarith [le_abs_self (f x₀), le_max_left |f x₀| |f x₁|]⟩

/-- Every continuous lattice-periodic map into a uniform space is uniformly continuous. -/
theorem IsLatticePeriodic.uniformContinuous_of_continuous {α : Type*} [UniformSpace α]
    {f : EuclideanSpace ℝ (Fin d) → α} (hf : IsLatticePeriodic f) (hc : Continuous f) :
    UniformContinuous f := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have hcomp : descendLatticePeriodic f ∘ toUnitAddTorus = f :=
    funext hf.descendLatticePeriodic_toUnitAddTorus
  rw [← hcomp]
  exact (CompactSpace.uniformContinuous_of_continuous
    (hf.continuous_descendLatticePeriodic hc)).comp uniformContinuous_toUnitAddTorus

/-- **Periodic Lipschitz oscillation bound.** A `K`-Lipschitz (`0 ≤ K`) lattice-periodic real
function on `EuclideanSpace ℝ (Fin d)` has global oscillation at most `K * √d`. -/
theorem abs_sub_le_of_isLatticePeriodic_lipschitz {f : EuclideanSpace ℝ (Fin d) → ℝ} {K : ℝ}
    (hf : IsLatticePeriodic f) (hK : 0 ≤ K)
    (hlip : ∀ x y : EuclideanSpace ℝ (Fin d), |f x - f y| ≤ K * ‖x - y‖)
    (x y : EuclideanSpace ℝ (Fin d)) : |f x - f y| ≤ K * Real.sqrt d := by
  obtain ⟨k, hk⟩ := exists_intShift_norm_sub_le x y
  calc
    |f x - f y| = |f y - f (intShift k x)| := by rw [hf x k, abs_sub_comm]
    _ ≤ K * ‖y - intShift k x‖ := hlip y (intShift k x)
    _ ≤ K * Real.sqrt d := mul_le_mul_of_nonneg_left hk hK

/-- **Arzelà–Ascoli sequential compactness for periodic Lipschitz sequences.** Every uniformly
bounded, equi-Lipschitz sequence of lattice-periodic functions on `EuclideanSpace ℝ (Fin d)` has a
uniformly convergent subsequence whose limit is lattice-periodic, continuous, and `K`-Lipschitz. -/
theorem exists_subseq_tendstoUniformly_of_isLatticePeriodic_lipschitz
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {M K : ℝ}
    (hper : ∀ n, IsLatticePeriodic (f n))
    (hbdd : ∀ n x, |f n x| ≤ M)
    (hlip : ∀ n x y, |f n x - f n y| ≤ K * ‖x - y‖) :
    ∃ (φ : ℕ → ℕ) (g : EuclideanSpace ℝ (Fin d) → ℝ),
      StrictMono φ ∧ IsLatticePeriodic g ∧ Continuous g ∧
        (∀ x y, |g x - g y| ≤ K * ‖x - y‖) ∧
        TendstoUniformly (fun n ↦ f (φ n)) g atTop := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have hcont : ∀ n, Continuous (f n) := fun n ↦ by
    refine Metric.continuous_iff.mpr fun x ε hε ↦ ⟨ε / (max K 0 + 1), by positivity, fun y hy ↦ ?_⟩
    rw [Real.dist_eq]
    have hKpos : 0 < max K 0 + 1 := by positivity
    calc
      |f n y - f n x| ≤ K * ‖y - x‖ := hlip n y x
      _ ≤ (max K 0 + 1) * ‖y - x‖ :=
        mul_le_mul_of_nonneg_right (by linarith [le_max_left K 0]) (norm_nonneg _)
      _ < (max K 0 + 1) * (ε / (max K 0 + 1)) := by
        rw [dist_eq_norm] at hy
        exact mul_lt_mul_of_pos_left hy hKpos
      _ = ε := mul_div_cancel₀ ε hKpos.ne'
  let F : ℕ → (UnitAddTorus (Fin d) →ᵇ ℝ) := fun n ↦
    BoundedContinuousFunction.mkOfBound
      ⟨descendLatticePeriodic (f n), (hper n).continuous_descendLatticePeriodic (hcont n)⟩
      (2 * max M 0) fun z₁ z₂ ↦ by
        change |f n (torusToFundamental z₁) - f n (torusToFundamental z₂)| ≤ 2 * max M 0
        have h1 := hbdd n (torusToFundamental z₁)
        have h2 := hbdd n (torusToFundamental z₂)
        calc
          |f n (torusToFundamental z₁) - f n (torusToFundamental z₂)|
            ≤ |f n (torusToFundamental z₁)| + |f n (torusToFundamental z₂)| := abs_sub _ _
          _ ≤ M + M := add_le_add h1 h2
          _ ≤ 2 * max M 0 := by linarith [le_max_left M 0]
  have hF_apply : ∀ n x, F n (toUnitAddTorus x) = f n x := fun n x ↦
    (hper n).descendLatticePeriodic_toUnitAddTorus x
  let A : Set (UnitAddTorus (Fin d) →ᵇ ℝ) := range F
  have hin : ∀ (u : UnitAddTorus (Fin d) →ᵇ ℝ) (z : UnitAddTorus (Fin d)),
      u ∈ A → u z ∈ Icc (-M) M := by
    rintro _ z ⟨n, rfl⟩
    exact abs_le.mp (hbdd n (torusToFundamental z))
  have hequi : Equicontinuous ((↑) : A → UnitAddTorus (Fin d) → ℝ) := by
    intro z₀
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    let x₀ : EuclideanSpace ℝ (Fin d) := torusToFundamental z₀
    have hKpos : 0 < max K 0 + 1 := by positivity
    let δ : ℝ := ε / (max K 0 + 1)
    have hδ : 0 < δ := div_pos hε hKpos
    let V : Set (UnitAddTorus (Fin d)) := toUnitAddTorus '' ball x₀ δ
    have hV_open : IsOpen V := isOpenQuotientMap_toUnitAddTorus.isOpenMap _ isOpen_ball
    have hz₀_mem : z₀ ∈ V := ⟨x₀, mem_ball_self hδ, toUnitAddTorus_torusToFundamental z₀⟩
    refine Filter.mem_of_superset (hV_open.mem_nhds hz₀_mem) ?_
    rintro z ⟨x, hx, rfl⟩ ⟨u, ⟨n, rfl⟩⟩
    change dist (F n z₀) (F n (toUnitAddTorus x)) < ε
    rw [hF_apply n x, show z₀ = toUnitAddTorus x₀ from (toUnitAddTorus_torusToFundamental z₀).symm,
      hF_apply n x₀, dist_comm, Real.dist_eq]
    rw [mem_ball, dist_eq_norm] at hx
    calc
      |f n x - f n x₀| ≤ K * ‖x - x₀‖ := hlip n x x₀
      _ ≤ (max K 0 + 1) * ‖x - x₀‖ :=
        mul_le_mul_of_nonneg_right (by linarith [le_max_left K 0]) (norm_nonneg _)
      _ < (max K 0 + 1) * δ := mul_lt_mul_of_pos_left hx hKpos
      _ = ε := mul_div_cancel₀ ε hKpos.ne'
  have hcomp_cl : IsCompact (closure A) :=
    BoundedContinuousFunction.arzela_ascoli (Icc (-M) M) isCompact_Icc A hin hequi
  obtain ⟨G, -, φ, hφ_mono, hφ_tendsto⟩ :=
    hcomp_cl.isSeqCompact (fun n ↦ subset_closure (mem_range_self n))
  have hG_unif : TendstoUniformly (fun n ↦ (F (φ n) : UnitAddTorus (Fin d) → ℝ)) G atTop :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hφ_tendsto
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ G (toUnitAddTorus x)
  have hg_per : IsLatticePeriodic g := fun x k ↦ by
    dsimp only [g]
    rw [toUnitAddTorus_intShift]
  have hg_cont : Continuous g := G.continuous.comp continuous_toUnitAddTorus
  have hg_unif : TendstoUniformly (fun n ↦ f (φ n)) g atTop := by
    have hcomp := hG_unif.comp (toUnitAddTorus (d := d))
    simpa only [Function.comp_def, hF_apply] using hcomp
  have hg_lip : ∀ x y, |g x - g y| ≤ K * ‖x - y‖ := fun x y ↦ by
    have htx : Tendsto (fun n ↦ f (φ n) x) atTop (𝓝 (g x)) := hg_unif.tendsto_at x
    have hty : Tendsto (fun n ↦ f (φ n) y) atTop (𝓝 (g y)) := hg_unif.tendsto_at y
    have habs : Tendsto (fun n ↦ |f (φ n) x - f (φ n) y|) atTop (𝓝 |g x - g y|) :=
      (htx.sub hty).abs
    exact le_of_tendsto habs (Eventually.of_forall fun n ↦ hlip (φ n) x y)
  exact ⟨φ, g, hφ_mono, hg_per, hg_cont, hg_lip, hg_unif⟩

end DescentAndCompactness

end Dynamics
