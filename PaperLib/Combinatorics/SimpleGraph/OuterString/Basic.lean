module

public import PaperLib.Combinatorics.StructuralDecomposition.StringGraph
public import PaperLib.Order.Circular.Defs
public import PaperLib.Order.Circular.MonotoneCircleMap
public import PaperLib.Topology.Circle.Geodesic
public import PaperLib.Topology.JordanCurve.ArcCrossing
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Order.Circular.ZMod

import PaperLib.Order.Circular.BasepointCut
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.Normed.Module.FilledHull
import TauCeti.Topology.Circle.Arc

/-!
# Constrained Outer-String Graphs, Crossing Independent Walks, and Co-Hole Obstructions

Foundational geometric and combinatorial theory of *constrained outer-string graphs* on
`SimpleGraph V` with `[CircularOrder V]` and continuous injective curves
`unitInterval → EuclideanSpace ℝ (Fin 2)` anchored on the unit circle, building directly on
`SimpleGraph.IsOuterStringGraph` (`PaperLib.Combinatorics.StructuralDecomposition.StringGraph`),
cyclic orderings (`PaperLib.Order.Circular.*`), and planar Jordan-curve separation
(`PaperLib.Topology.JordanCurve.ArcCrossing`).

## Main definitions

* **Plane–circle bridge & reflection symmetry**: `PaperLib.SimpleGraph.euclidToComplex`,
  `PaperLib.SimpleGraph.circleToEuclid`, `PaperLib.SimpleGraph.reflectX`,
  `PaperLib.SimpleGraph.reflectCircle`, `PaperLib.SimpleGraph.circleBtw`,
  `PaperLib.SimpleGraph.circleCircularOrder`.
* **Constrained outer-string graphs & Cayley bridge**:
  `PaperLib.SimpleGraph.IsConstrainedOuterString`, `PaperLib.SimpleGraph.cayleyUpper`,
  `PaperLib.SimpleGraph.cayleyBoundary`.
* **Co-holes & cyclic containment**: `PaperLib.SimpleGraph.coHole`,
  `PaperLib.SimpleGraph.IsCyclicIndContained`,
  `PaperLib.SimpleGraph.HasAlternatingEdgeObstruction`,
  `PaperLib.SimpleGraph.HasInducedCoHole`,
  `PaperLib.SimpleGraph.IsOuterStringObstruction`.

## Main results

* **Homeomorphism & reflection invariance**: `PaperLib.Homeomorph.isProperCrossing_image_iff`,
  `PaperLib.Homeomorph.weightedCrossingCount_image`, `PaperLib.SimpleGraph.reflectX_outerString`,
  `PaperLib.SimpleGraph.reflectX_weightedCrossingCount_le`,
  `PaperLib.SimpleGraph.isTotalCyclicOrder_circleBtw`.
* **Constrained outer-string characterizations & Cayley lifting**:
  `PaperLib.SimpleGraph.IsConstrainedOuterString.isOuterStringGraph`,
  `PaperLib.SimpleGraph.IsConstrainedOuterString.of_embedding`,
  `PaperLib.SimpleGraph.IsConstrainedOuterString.of_circleOrderIso`,
  `PaperLib.SimpleGraph.isConstrainedOuterString_comap_circleOrderEquiv_iff`,
  `PaperLib.SimpleGraph.isOuterStringGraph_iff_exists_circularOrder`,
  `PaperLib.SimpleGraph.isConstrainedOuterString_of_upperHalfPlane`.
* **Crossing independent walks**:
  `PaperLib.SimpleGraph.not_curveSeparates_of_independent_walks`,
  `PaperLib.SimpleGraph.not_circleSeparates_of_independent_walks`,
  `PaperLib.SimpleGraph.IsConstrainedOuterString.not_independent_walks_areCyclicallySeparated`,
  `PaperLib.SimpleGraph.IsConstrainedOuterString.not_independent_walks_alternating`,
  `PaperLib.SimpleGraph.IsConstrainedOuterString.not_independent_connected_areCyclicallySeparated`,
  `PaperLib.SimpleGraph.IsConstrainedOuterString.not_independent_connected_alternating`.
* **Co-holes & Sinden's obstruction theorem (1966)**:
  `PaperLib.SimpleGraph.hasAlternatingEdgeObstruction_iff_isCyclicIndContained_coHole_four`,
  `PaperLib.SimpleGraph.not_isConstrainedOuterString_coHole`,
  `PaperLib.SimpleGraph.isConstrainedOuterString_coHole_delete`,
  `PaperLib.SimpleGraph.isOuterStringObstruction_coHole`.
* **Boundary cases**: `PaperLib.SimpleGraph.isConstrainedOuterString_bot_fin`,
  `PaperLib.SimpleGraph.isConstrainedOuterString_coHole_three`,
  `PaperLib.SimpleGraph.not_isConstrainedOuterString_coHole_four`,
  `PaperLib.SimpleGraph.hasAlternatingEdgeObstruction_coHole_four`,
  `PaperLib.SimpleGraph.isOuterStringObstruction_coHole_four`.

## References

* F. W. Sinden, *Topology of thin film RC circuits*, Bell System Technical Journal 45 (1966),
  1639–1662.
* T. Biedl, T. M. Chan, M. Ghassemi, S. H. Poon, and A. R. Zadeh, *Outerstring graphs and
  their representations*, Computational Geometry / Graph Drawing literature.
* J. Kratochvíl, *String graphs. I. The number of critical nonstring graphs is infinite*,
  J. Combin. Theory Ser. B 52 (1991), 53–66. DOI: `10.1016/0095-8956(91)90090-7`.
* M. M. Sysło, *Characterizations of outerplanar graphs*, Discrete Math. 26 (1979), 47–53.
  DOI: `10.1016/0012-365x(79)90060-8`.
-/

public section

namespace PaperLib

namespace Homeomorph

open _root_.SimpleGraph

private lemma mem_image_homeomorph_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {s : Set X} {y : Y} : y ∈ e '' s ↔ e.symm y ∈ s :=
  ⟨fun ⟨x, hx, hxe⟩ ↦ by subst hxe; simpa using hx, fun h ↦ ⟨e.symm y, h, e.apply_symm_apply y⟩⟩

/-- Ambient plane homeomorphisms preserve and reflect `SimpleGraph.IsProperCrossing`. -/
theorem isProperCrossing_image_iff (φ : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2))
    (C₁ C₂ : Set (EuclideanSpace ℝ (Fin 2))) (p : EuclideanSpace ℝ (Fin 2)) :
    IsProperCrossing (φ '' C₁) (φ '' C₂) (φ p) ↔ IsProperCrossing C₁ C₂ p := by
  have fwd : ∀ (e : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2))
      {A₁ A₂ : Set (EuclideanSpace ℝ (Fin 2))} {q : EuclideanSpace ℝ (Fin 2)},
      IsProperCrossing A₁ A₂ q → IsProperCrossing (e '' A₁) (e '' A₂) (e q) := by
    intro e A₁ A₂ q ⟨⟨hq₁, hq₂⟩, U, hU, hqU, ψ, hψ0, hA₁, hA₂⟩
    have hmem : ∀ y : e '' U, e.symm y.val ∈ U := fun y ↦ (mem_image_homeomorph_iff e).mp y.property
    let eU : (e '' U) ≃ₜ U :=
      { toFun := fun y ↦ ⟨e.symm y.val, hmem y⟩, invFun := fun x ↦ ⟨e x.val, x.val, x.property, rfl⟩
        left_inv := fun _ ↦ Subtype.ext (e.apply_symm_apply _)
        right_inv := fun _ ↦ Subtype.ext (e.symm_apply_apply _)
        continuous_toFun := (e.symm.continuous.comp continuous_subtypeVal).subtype_mk hmem
        continuous_invFun := (e.continuous.comp continuous_subtypeVal).subtype_mk _ }
    refine ⟨⟨⟨q, hq₁, rfl⟩, ⟨q, hq₂, rfl⟩⟩, e '' U, e.isOpen_image.mpr hU, ⟨q, hqU, rfl⟩,
      eU.trans ψ, ?_, fun y ↦ (mem_image_homeomorph_iff e).trans (hA₁ (eU y)),
      fun y ↦ (mem_image_homeomorph_iff e).trans (hA₂ (eU y))⟩
    have heU : eU ⟨e q, q, hqU, rfl⟩ = ⟨q, hqU⟩ := Subtype.ext (e.symm_apply_apply q)
    simpa [heU] using hψ0
  exact ⟨fun hp ↦ by simpa [φ.symm_image_image] using fwd φ.symm hp, fwd φ⟩

/-- Ambient plane homeomorphisms preserve `SimpleGraph.weightedCrossingCount`. -/
theorem weightedCrossingCount_image (φ : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2))
    (C₁ C₂ : Set (EuclideanSpace ℝ (Fin 2))) :
    weightedCrossingCount (φ '' C₁) (φ '' C₂) = weightedCrossingCount C₁ C₂ := by
  have himg : ∀ (P : Set (EuclideanSpace ℝ (Fin 2)) → Set (EuclideanSpace ℝ (Fin 2)) →
        EuclideanSpace ℝ (Fin 2) → Prop),
      (∀ p, P (φ '' C₁) (φ '' C₂) (φ p) ↔ P C₁ C₂ p) →
      {p ∈ φ '' C₁ ∩ φ '' C₂ | P (φ '' C₁) (φ '' C₂) p} = φ '' {p ∈ C₁ ∩ C₂ | P C₁ C₂ p} := by
    intro P hP; ext q
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_image]
    refine ⟨fun ⟨⟨⟨x₁, hx₁, hq₁⟩, ⟨x₂, hx₂, hq₂⟩⟩, hpc⟩ ↦ ?_, fun ⟨x, ⟨⟨hx₁, hx₂⟩, hpc⟩, hq⟩ ↦ ?_⟩
    · have : x₁ = x₂ := φ.injective (hq₁.trans hq₂.symm)
      subst this; subst hq₁; exact ⟨x₁, ⟨⟨hx₁, hx₂⟩, (hP x₁).mp hpc⟩, rfl⟩
    · subst hq; exact ⟨⟨⟨x, hx₁, rfl⟩, ⟨x, hx₂, rfl⟩⟩, (hP x).mpr hpc⟩
  rw [weightedCrossingCount_def, weightedCrossingCount_def,
    himg IsProperCrossing (fun p ↦ isProperCrossing_image_iff φ C₁ C₂ p),
    himg (fun A B p ↦ ¬ IsProperCrossing A B p)
      (fun p ↦ not_congr (isProperCrossing_image_iff φ C₁ C₂ p)),
    φ.injective.encard_image, φ.injective.encard_image]

end Homeomorph

namespace SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Plane–circle bridge, reflection symmetry, and circular order on `Circle` -/

section PlaneCircleBridge

private lemma sq_norm_euclid (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
  simp only [Real.norm_eq_abs, sq_abs]

/-- Canonical isometric homeomorphism from `EuclideanSpace ℝ (Fin 2)` to `ℂ`, sending
`x` to `⟨x.ofLp 0, x.ofLp 1⟩`. -/
@[expose] noncomputable def euclidToComplex : EuclideanSpace ℝ (Fin 2) ≃ₜ ℂ :=
  (LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x : EuclideanSpace ℝ (Fin 2) ↦ (⟨x.ofLp 0, x.ofLp 1⟩ : ℂ)
      invFun := fun z : ℂ ↦ WithLp.toLp 2 ![z.re, z.im]
      left_inv := fun x ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun _ ↦ by apply Complex.ext <;> rfl
      map_add' := fun _ _ ↦ by apply Complex.ext <;> rfl
      map_smul' := fun (_ : ℝ) _ ↦ by apply Complex.ext <;> simp [Complex.real_smul] }).toHomeomorph

@[simp, grind =] lemma euclidToComplex_re (x : EuclideanSpace ℝ (Fin 2)) :
    (euclidToComplex x).re = x.ofLp 0 := rfl

@[simp, grind =] lemma euclidToComplex_im (x : EuclideanSpace ℝ (Fin 2)) :
    (euclidToComplex x).im = x.ofLp 1 := rfl

@[simp, grind =] lemma euclidToComplex_symm_zero (z : ℂ) :
    (euclidToComplex.symm z).ofLp 0 = z.re := rfl

@[simp, grind =] lemma euclidToComplex_symm_one (z : ℂ) :
    (euclidToComplex.symm z).ofLp 1 = z.im := rfl

@[simp] lemma euclidToComplex_zero : euclidToComplex 0 = 0 := by apply Complex.ext <;> rfl

/-- `euclidToComplex` preserves Euclidean norms. -/
@[simp, grind =]
theorem norm_euclidToComplex (x : EuclideanSpace ℝ (Fin 2)) : ‖euclidToComplex x‖ = ‖x‖ := by
  have h1 : ‖euclidToComplex x‖ ^ 2 = (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, euclidToComplex_re, euclidToComplex_im]; ring
  nlinarith [sq_norm_euclid x, norm_nonneg (euclidToComplex x), norm_nonneg x]

/-- The inverse `euclidToComplex.symm` preserves norms. -/
@[simp, grind =]
theorem norm_euclidToComplex_symm (z : ℂ) : ‖euclidToComplex.symm z‖ = ‖z‖ := by
  rw [← norm_euclidToComplex, euclidToComplex.apply_symm_apply]

/-- Canonical embedding of `Circle` into `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def circleToEuclid (z : Circle) : EuclideanSpace ℝ (Fin 2) :=
  euclidToComplex.symm (z : ℂ)

lemma circleToEuclid_def (z : Circle) : circleToEuclid z = euclidToComplex.symm (z : ℂ) := rfl

@[simp, grind =] lemma euclidToComplex_circleToEuclid (z : Circle) :
    euclidToComplex (circleToEuclid z) = (z : ℂ) := euclidToComplex.apply_symm_apply (z : ℂ)

/-- Every point in the image of `circleToEuclid` has unit Euclidean norm. -/
@[simp, grind =]
theorem norm_circleToEuclid (z : Circle) : ‖circleToEuclid z‖ = 1 := by
  rw [circleToEuclid_def, norm_euclidToComplex_symm, Circle.norm_coe]

/-- The embedding `circleToEuclid : Circle → EuclideanSpace ℝ (Fin 2)` is injective. -/
theorem circleToEuclid_injective : Function.Injective circleToEuclid :=
  fun _ _ h ↦ Subtype.ext (euclidToComplex.symm.injective h)

/-- The embedding `circleToEuclid : Circle → EuclideanSpace ℝ (Fin 2)` is continuous. -/
theorem continuous_circleToEuclid : Continuous circleToEuclid :=
  euclidToComplex.symm.continuous.comp continuous_subtypeVal

/-- Horizontal reflection `(x, y) ↦ (-x, y)` on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def reflectX : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
  (LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![-x.ofLp 0, x.ofLp 1]
      invFun := fun x : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![-x.ofLp 0, x.ofLp 1]
      left_inv := fun x ↦ by ext i; fin_cases i <;> simp
      right_inv := fun x ↦ by ext i; fin_cases i <;> simp
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> first | exact neg_add _ _ | rfl
      map_smul' := fun (_ : ℝ) _ ↦ by ext i; fin_cases i <;> simp }).toHomeomorph

@[simp, grind =] lemma reflectX_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    (reflectX x).ofLp 0 = -x.ofLp 0 := rfl

@[simp, grind =] lemma reflectX_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    (reflectX x).ofLp 1 = x.ofLp 1 := rfl

@[simp] lemma reflectX_symm : reflectX.symm = reflectX := rfl

@[simp, grind =] lemma reflectX_reflectX (x : EuclideanSpace ℝ (Fin 2)) :
    reflectX (reflectX x) = x := reflectX.left_inv x

@[simp] lemma reflectX_zero : reflectX 0 = 0 := by ext i; fin_cases i <;> simp

/-- `reflectX` is norm-preserving. -/
@[simp, grind =]
theorem norm_reflectX (x : EuclideanSpace ℝ (Fin 2)) : ‖reflectX x‖ = ‖x‖ := by
  have h1 : ‖reflectX x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [sq_norm_euclid, sq_norm_euclid, reflectX_apply_zero, reflectX_apply_one, neg_sq]
  nlinarith [norm_nonneg (reflectX x), norm_nonneg x]

/-- Horizontal reflection `reflectX` preserves `IsProperCrossing`. -/
theorem isProperCrossing_reflectX_image {C₁ C₂ : Set (EuclideanSpace ℝ (Fin 2))}
    {p : EuclideanSpace ℝ (Fin 2)} :
    IsProperCrossing (reflectX '' C₁) (reflectX '' C₂) (reflectX p) ↔
      IsProperCrossing C₁ C₂ p :=
  PaperLib.Homeomorph.isProperCrossing_image_iff reflectX C₁ C₂ p

/-- Horizontal reflection `reflectX` preserves `weightedCrossingCount`. -/
theorem weightedCrossingCount_reflectX_image (C₁ C₂ : Set (EuclideanSpace ℝ (Fin 2))) :
    weightedCrossingCount (reflectX '' C₁) (reflectX '' C₂) = weightedCrossingCount C₁ C₂ :=
  PaperLib.Homeomorph.weightedCrossingCount_image reflectX C₁ C₂

/-- Horizontal reflection of curves preserves all conditions of an outer-string representation. -/
theorem reflectX_outerString {V : Type*} {G : _root_.SimpleGraph V}
    {γ : V → unitInterval → EuclideanSpace ℝ (Fin 2)}
    (hγ : ∀ v, Continuous (γ v) ∧ Function.Injective (γ v))
    (hnorm : ∀ v, ‖γ v 0‖ = 1) (hinj : Function.Injective (fun v ↦ γ v 0))
    (hball : ∀ v (t : unitInterval), t ≠ 0 → ‖γ v t‖ < 1)
    (hadj : ∀ u v, u ≠ v → (G.Adj u v ↔ (Set.range (γ u) ∩ Set.range (γ v)).Nonempty)) :
    (∀ v, Continuous (reflectX ∘ γ v) ∧ Function.Injective (reflectX ∘ γ v)) ∧
    (∀ v, ‖(reflectX ∘ γ v) 0‖ = 1) ∧
    Function.Injective (fun v ↦ (reflectX ∘ γ v) 0) ∧
    (∀ v (t : unitInterval), t ≠ 0 → ‖(reflectX ∘ γ v) t‖ < 1) ∧
    ∀ u v, u ≠ v →
      (G.Adj u v ↔ (Set.range (reflectX ∘ γ u) ∩ Set.range (reflectX ∘ γ v)).Nonempty) := by
  refine ⟨fun v ↦ ⟨reflectX.continuous.comp (hγ v).1, reflectX.injective.comp (hγ v).2⟩,
    fun v ↦ by simp [hnorm v], fun _ _ h ↦ hinj (reflectX.injective h),
    fun v t ht ↦ by simp [hball v t ht], fun u v hne ↦ ?_⟩
  rw [hadj u v hne, Set.range_comp, Set.range_comp, ← Set.image_inter reflectX.injective]
  exact ⟨fun ⟨p, hp⟩ ↦ ⟨reflectX p, p, hp, rfl⟩, fun ⟨_, p, hp, _⟩ ↦ ⟨p, hp⟩⟩

/-- Horizontal reflection preserves the `weightedCrossingCount ≤ k` bound of an outer-`k`-string
representation. -/
theorem reflectX_weightedCrossingCount_le {V : Type*} {k : ℕ}
    {γ : V → unitInterval → EuclideanSpace ℝ (Fin 2)}
    (hcr : ∀ u v, u ≠ v → weightedCrossingCount (Set.range (γ u)) (Set.range (γ v)) ≤ k) :
    ∀ u v, u ≠ v →
      weightedCrossingCount (Set.range (reflectX ∘ γ u)) (Set.range (reflectX ∘ γ v)) ≤ k := by
  intro u v hne
  rw [Set.range_comp, Set.range_comp, weightedCrossingCount_reflectX_image]
  exact hcr u v hne

/-- Reflection across the vertical axis on `Circle`, given by `z ↦ -z⁻¹` (matching
`(x, y) ↦ (-x, y)` on `EuclideanSpace ℝ (Fin 2)`). -/
@[expose] noncomputable def reflectCircle (z : Circle) : Circle := -z⁻¹

lemma reflectCircle_def (z : Circle) : reflectCircle z = -z⁻¹ := rfl

@[simp, grind =] lemma reflectCircle_reflectCircle (z : Circle) :
    reflectCircle (reflectCircle z) = z := by simp [reflectCircle]

lemma reflectCircle_injective : Function.Injective reflectCircle :=
  Function.LeftInverse.injective reflectCircle_reflectCircle

/-- `reflectCircle` intertwines `circleToEuclid` with `reflectX`. -/
@[simp, grind =]
theorem circleToEuclid_reflectCircle (z : Circle) :
    circleToEuclid (reflectCircle z) = reflectX (circleToEuclid z) := by
  ext i; have hinv : ((z⁻¹ : Circle) : ℂ) = starRingEnd ℂ (z : ℂ) := Circle.coe_inv_eq_conj z
  fin_cases i
  · change (-((z⁻¹ : Circle) : ℂ)).re = -(z : ℂ).re; rw [hinv]; simp
  · change (-((z⁻¹ : Circle) : ℂ)).im = (z : ℂ).im; rw [hinv]; simp

/-- `reflectCircle` reverses counterclockwise strict cyclic triples on `Circle`. -/
theorem isStrictCyclicTriple_reflectCircle (x y z : Circle) :
    Circle.IsStrictCyclicTriple (reflectCircle x) (reflectCircle y) (reflectCircle z) ↔
      Circle.IsStrictCyclicTriple z y x := by
  simp only [reflectCircle, Circle.isStrictCyclicTriple_neg, Circle.isStrictCyclicTriple_inv]

/-- `reflectCircle` preserves pair separation on `Circle`. -/
theorem separates_reflectCircle (a b c d : Circle) :
    Circle.Separates (reflectCircle a) (reflectCircle b) (reflectCircle c) (reflectCircle d) ↔
      Circle.Separates a b c d := by
  simp only [reflectCircle, Circle.separates_neg, Circle.separates_inv]

/-- Non-strict counterclockwise cyclic betweenness relation on `Circle`. -/
@[expose] def circleBtw (x y z : Circle) : Prop :=
  Circle.IsStrictCyclicTriple x y z ∨ x = y ∨ y = z ∨ z = x

lemma circleBtw_def (x y z : Circle) :
    circleBtw x y z = (Circle.IsStrictCyclicTriple x y z ∨ x = y ∨ y = z ∨ z = x) := rfl

@[simp, grind =] lemma circleBtw_iff {x y z : Circle} :
    circleBtw x y z ↔ Circle.IsStrictCyclicTriple x y z ∨ x = y ∨ y = z ∨ z = x := Iff.rfl

/-- `circleBtw` defines a total cyclic order on `Circle` in the sense of Huntington–Novák. -/
theorem isTotalCyclicOrder_circleBtw : Order.Circular.IsTotalCyclicOrder circleBtw := by
  have hstrict : ∀ {x y z : Circle}, x ≠ y → y ≠ z → z ≠ x → circleBtw x y z →
      Circle.IsStrictCyclicTriple x y z := fun h1 h2 h3 h ↦ by
    rcases h with h | rfl | rfl | rfl <;> first | exact h | exact absurd rfl ‹_›
  refine ⟨⟨fun _ ↦ Or.inr (Or.inl rfl), ?_, ?_, ?_, fun _ _ _ _ ↦ Or.inr (Or.inl rfl)⟩, ?_⟩
  · intro a b c h₁ h₂; by_contra hne; push Not at hne; obtain ⟨hab, hbc, hca⟩ := hne
    exact (hstrict hab hbc hca h₁).asymm (hstrict hab.symm hca.symm hbc.symm h₂).rotate.rotate
  · intro a b c d hab hac had hbc _hbd hcd h₁ h₂
    have hs₁ := hstrict hab hbc hac.symm h₁; have hs₂ := hstrict hac hcd had.symm h₂
    exact ⟨Or.inl (hs₁.trans hs₂), Or.inl ((hs₂.rotate.trans hs₁.rotate.rotate).rotate.rotate)⟩
  · intro a b c h; rcases h with h | rfl | rfl | rfl
    · exact Or.inl h.rotate
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  · intro a b c
    by_cases hab : a = b; · exact Or.inl (Or.inr (Or.inl hab))
    by_cases hbc : b = c; · exact Or.inl (Or.inr (Or.inr (Or.inl hbc)))
    by_cases hca : c = a; · exact Or.inl (Or.inr (Or.inr (Or.inr hca)))
    exact (Circle.isStrictCyclicTriple_or_swap_of_ne hab hbc hca).imp Or.inl (fun h ↦
      Or.inl h.rotate.rotate)

/-- Canonical `CircularOrder` structure on `Circle` induced by `Circle.IsStrictCyclicTriple`. -/
@[expose, instance_reducible]
noncomputable def circleCircularOrder : CircularOrder Circle :=
  isTotalCyclicOrder_circleBtw.toCircularOrder

lemma circleCircularOrder_btw_iff {x y z : Circle} :
    @Btw.btw Circle circleCircularOrder.toBtw x y z ↔ circleBtw x y z :=
  isTotalCyclicOrder_circleBtw.toCircularOrder_btw_iff

lemma circleCircularOrder_sbtw_iff {x y z : Circle} :
    @SBtw.sbtw Circle circleCircularOrder.toSBtw x y z ↔ Circle.IsStrictCyclicTriple x y z := by
  rw [circleCircularOrder, isTotalCyclicOrder_circleBtw.toCircularOrder_sbtw_iff, circleBtw_iff]
  refine ⟨fun ⟨h, h1, h2, h3⟩ ↦ ?_,
    fun h ↦ ⟨Or.inl h, h.ne_one_two, h.ne_two_three, h.ne_three_one⟩⟩
  rcases h with h | rfl | rfl | rfl <;> first | exact h | exact absurd rfl ‹_›

end PlaneCircleBridge

/-! ### 2. Constrained outer-string graphs and half-plane Cayley bridge -/

section ConstrainedOuterString

/-- A cyclically ordered simple graph `G` on `V` (`[CircularOrder V]`) admits a *constrained
outer-string representation* (`IsConstrainedOuterString`) if it admits an outer-string
representation in the closed unit disk whose boundary anchors `a : V → Circle` appear around
`Circle` in the prescribed counterclockwise cyclic order. -/
@[expose] def IsConstrainedOuterString {V : Type*} [CircularOrder V]
    (G : _root_.SimpleGraph V) : Prop :=
  ∃ (a : V → Circle) (γ : V → unitInterval → EuclideanSpace ℝ (Fin 2)),
    (∀ v, Continuous (γ v) ∧ Function.Injective (γ v)) ∧
    (∀ v, γ v 0 = circleToEuclid (a v)) ∧
    Function.Injective a ∧
    (∀ u v w : V, sbtw u v w → Circle.IsStrictCyclicTriple (a u) (a v) (a w)) ∧
    (∀ v (t : unitInterval), t ≠ 0 → ‖γ v t‖ < 1) ∧
    ∀ u v, u ≠ v → (G.Adj u v ↔ (Set.range (γ u) ∩ Set.range (γ v)).Nonempty)

lemma isConstrainedOuterString_def {V : Type*} [CircularOrder V] (G : _root_.SimpleGraph V) :
    IsConstrainedOuterString G =
      (∃ (a : V → Circle) (γ : V → unitInterval → EuclideanSpace ℝ (Fin 2)),
        (∀ v, Continuous (γ v) ∧ Function.Injective (γ v)) ∧
        (∀ v, γ v 0 = circleToEuclid (a v)) ∧
        Function.Injective a ∧
        (∀ u v w : V, sbtw u v w → Circle.IsStrictCyclicTriple (a u) (a v) (a w)) ∧
        (∀ v (t : unitInterval), t ≠ 0 → ‖γ v t‖ < 1) ∧
        ∀ u v, u ≠ v → (G.Adj u v ↔ (Set.range (γ u) ∩ Set.range (γ v)).Nonempty)) := rfl

@[grind =]
lemma isConstrainedOuterString_iff {V : Type*} [CircularOrder V] {G : _root_.SimpleGraph V} :
    IsConstrainedOuterString G ↔
      ∃ (a : V → Circle) (γ : V → unitInterval → EuclideanSpace ℝ (Fin 2)),
        (∀ v, Continuous (γ v) ∧ Function.Injective (γ v)) ∧
        (∀ v, γ v 0 = circleToEuclid (a v)) ∧
        Function.Injective a ∧
        (∀ u v w : V, sbtw u v w → Circle.IsStrictCyclicTriple (a u) (a v) (a w)) ∧
        (∀ v (t : unitInterval), t ≠ 0 → ‖γ v t‖ < 1) ∧
        ∀ u v, u ≠ v → (G.Adj u v ↔ (Set.range (γ u) ∩ Set.range (γ v)).Nonempty) := Iff.rfl

/-- Every constrained outer-string graph is an outer-string graph (forgetting the cyclic order). -/
theorem IsConstrainedOuterString.isOuterStringGraph {V : Type*} [CircularOrder V]
    {G : _root_.SimpleGraph V} (hG : IsConstrainedOuterString G) : G.IsOuterStringGraph := by
  obtain ⟨a, γ, hγ, ha0, hainj, _, hball, hadj⟩ := hG
  refine ⟨γ, hγ, fun v ↦ by rw [ha0 v, norm_circleToEuclid], fun u v h ↦ ?_, hball, hadj⟩
  change γ u 0 = γ v 0 at h
  rw [ha0 u, ha0 v] at h
  exact hainj (circleToEuclid_injective h)

/-- Pulling back along a cyclic-order-preserving graph embedding preserves
`IsConstrainedOuterString`. -/
theorem IsConstrainedOuterString.of_embedding {V W : Type*} [CircularOrder V] [CircularOrder W]
    {G : _root_.SimpleGraph W} {H : _root_.SimpleGraph V} (hG : IsConstrainedOuterString G)
    (f : H ↪g G) (hf : Order.Circular.PreservesCyclicOrder f) : IsConstrainedOuterString H := by
  obtain ⟨a, γ, hγ, ha0, hainj, hord, hball, hadj⟩ := hG
  exact ⟨a ∘ f, fun v ↦ γ (f v), fun v ↦ hγ (f v), fun v ↦ ha0 (f v), hainj.comp f.injective,
    fun _ _ _ h ↦ hord _ _ _ ((hf.sbtw_iff_of_injective f.injective).mpr h),
    fun v t ht ↦ hball (f v) t ht, fun u v hne ↦ by
      rw [← f.map_adj_iff, hadj (f u) (f v) (f.injective.ne hne)]⟩

/-- Cyclic-order-preserving graph isomorphisms preserve and reflect `IsConstrainedOuterString`. -/
theorem IsConstrainedOuterString.of_circleOrderIso {V W : Type*} [CircularOrder V] [CircularOrder W]
    {H : _root_.SimpleGraph V} {G : _root_.SimpleGraph W} (e : H ≃g G)
    (he : Order.Circular.PreservesCyclicOrder e) :
    IsConstrainedOuterString H ↔ IsConstrainedOuterString G :=
  ⟨fun hH ↦ IsConstrainedOuterString.of_embedding hH e.symm.toEmbedding
      (Order.Circular.PreservesCyclicOrder.symm_of_equiv (e := e.toEquiv) he),
   fun hG ↦ IsConstrainedOuterString.of_embedding hG e.toEmbedding he⟩

/-- Invariance of `IsConstrainedOuterString` under pulling back along a `CircleOrderEquiv`. -/
theorem isConstrainedOuterString_comap_circleOrderEquiv_iff {V W : Type*}
    [CircularOrder V] [CircularOrder W] (G : _root_.SimpleGraph W)
    (e : Order.Circular.CircleOrderEquiv V W) :
    IsConstrainedOuterString (G.comap e) ↔ IsConstrainedOuterString G :=
  IsConstrainedOuterString.of_circleOrderIso ⟨e.toEquiv, Iff.rfl⟩ e.preservesCyclicOrder

/-- A simple graph `G` is an outer-string graph if and only if there exists a `CircularOrder` on
its vertex set making `G` a constrained outer-string graph. -/
theorem isOuterStringGraph_iff_exists_circularOrder {V : Type*} {G : _root_.SimpleGraph V} :
    G.IsOuterStringGraph ↔ ∃ (_ : CircularOrder V), IsConstrainedOuterString G := by
  refine ⟨fun hG ↦ ?_, fun ⟨_, h⟩ ↦ IsConstrainedOuterString.isOuterStringGraph h⟩
  obtain ⟨γ, hγ, hnorm, hinj, hball, hadj⟩ := hG
  let a : V → Circle := fun v ↦ ⟨euclidToComplex (γ v 0),
    mem_sphere_zero_iff_norm.mpr (by rw [norm_euclidToComplex, hnorm v])⟩
  have ha_coe : ∀ v, (a v : ℂ) = euclidToComplex (γ v 0) := fun _ ↦ rfl
  have ha_inj : Function.Injective a := fun u v huv ↦
    hinj (euclidToComplex.injective (congrArg Subtype.val huv))
  let hr := isTotalCyclicOrder_circleBtw.comap ha_inj
  refine ⟨hr.toCircularOrder, a, γ, hγ, fun v ↦ ?_, ha_inj, fun u v w h ↦ ?_, hball, hadj⟩
  · rw [circleToEuclid_def, ha_coe v, euclidToComplex.symm_apply_apply]
  · rw [hr.toCircularOrder_sbtw_iff, Order.Circular.comapRel_iff, circleBtw_iff] at h
    rcases h with ⟨ht | heq | heq | heq, huv, hvw, hwu⟩
    · exact ht
    · exact (huv (ha_inj heq)).elim
    · exact (hvw (ha_inj heq)).elim
    · exact (hwu (ha_inj heq)).elim

/-- Cayley transform mapping the closed upper half-plane `ℝ × [0, ∞)` into the closed unit disk
`closedBall (0 : ℂ) 1`: `(x, y) ↦ (i - (x + iy)) / (i + (x + iy))`. -/
@[expose] noncomputable def cayleyUpper (p : ℝ × ℝ) : ℂ :=
  (Complex.I - (p.1 + p.2 * Complex.I)) / (Complex.I + (p.1 + p.2 * Complex.I))

/-- Boundary parametrization corresponding to `cayleyUpper (x, 0)`, namely
`Circle.exp (2 * Real.arctan x)`. -/
@[expose] noncomputable def cayleyBoundary (x : ℝ) : Circle :=
  Circle.exp (2 * Real.arctan x)

lemma cayleyUpper_denom_ne_zero {p : ℝ × ℝ} (hp : 0 ≤ p.2) :
    Complex.I + ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ≠ 0 := by
  intro h
  have him : (Complex.I + ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)).im = 0 := by rw [h]; rfl
  simp only [Complex.add_im, Complex.I_im, Complex.ofReal_im, Complex.mul_im,
    Complex.ofReal_re, Complex.I_re, mul_one, mul_zero, zero_add, add_zero] at him
  linarith

lemma cayleyUpper_boundary_eq (x : ℝ) : cayleyUpper (x, 0) = (cayleyBoundary x : ℂ) := by
  have hden : Complex.I + (x : ℂ) ≠ 0 := by
    simpa using cayleyUpper_denom_ne_zero (p := (x, 0)) le_rfl
  rw [cayleyUpper, Complex.ofReal_zero, zero_mul, add_zero, div_eq_iff hden]
  have hpos : 0 < 1 + x ^ 2 := by positivity
  have hsq : √(1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt hpos.le
  have hcos : Real.cos (2 * Real.arctan x) = (1 - x ^ 2) / (1 + x ^ 2) := by
    rw [Real.cos_two_mul, Real.cos_arctan, div_pow, one_pow, hsq]; field_simp [hpos.ne']; ring
  have hsin : Real.sin (2 * Real.arctan x) = 2 * x / (1 + x ^ 2) := by
    rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
    field_simp [Real.sqrt_ne_zero'.mpr hpos]; rw [hsq]
  have hce : (cayleyBoundary x : ℂ) =
      (Real.cos (2 * Real.arctan x) : ℂ) + (Real.sin (2 * Real.arctan x) : ℂ) * Complex.I := by
    rw [cayleyBoundary, Circle.coe_exp, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  rw [hce, hcos, hsin]
  apply Complex.ext <;>
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.sub_im, Complex.add_im,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im] <;>
    (field_simp [hpos.ne']; ring)

lemma norm_cayleyUpper_lt_one {p : ℝ × ℝ} (hp : 0 < p.2) : ‖cayleyUpper p‖ < 1 := by
  have hden := cayleyUpper_denom_ne_zero hp.le
  rw [cayleyUpper, norm_div, div_lt_one (norm_pos_iff.mpr hden)]
  have h1 : ‖Complex.I - ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)‖ ^ 2 = p.1 ^ 2 + (1 - p.2) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have h2 : ‖Complex.I + ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)‖ ^ 2 = p.1 ^ 2 + (1 + p.2) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  nlinarith [norm_nonneg (Complex.I - ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)),
    norm_nonneg (Complex.I + ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))]

lemma cayleyUpper_injOn : Set.InjOn cayleyUpper {p : ℝ × ℝ | 0 ≤ p.2} := by
  rintro ⟨x₁, y₁⟩ hy₁ ⟨x₂, y₂⟩ hy₂ heq
  rw [cayleyUpper, cayleyUpper,
    div_eq_div_iff (cayleyUpper_denom_ne_zero hy₁) (cayleyUpper_denom_ne_zero hy₂)] at heq
  set z₁ : ℂ := (x₁ : ℂ) + (y₁ : ℂ) * Complex.I; set z₂ : ℂ := (x₂ : ℂ) + (y₂ : ℂ) * Complex.I
  have hdiff : 2 * Complex.I * (z₂ - z₁) = 0 := by linear_combination heq
  have hz : z₁ = z₂ :=
    (sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (by simp [Complex.I_ne_zero]))).symm
  exact Prod.ext (by simpa [z₁, z₂] using congrArg Complex.re hz)
    (by simpa [z₁, z₂] using congrArg Complex.im hz)

lemma isStrictCyclicTriple_cayleyBoundary {x y z : ℝ} (hxy : x < y) (hyz : y < z) :
    Circle.IsStrictCyclicTriple (cayleyBoundary x) (cayleyBoundary y) (cayleyBoundary z) := by
  set θ₁ := 2 * Real.arctan x; set θ₂ := 2 * Real.arctan y; set θ₃ := 2 * Real.arctan z
  have h12 : θ₁ < θ₂ := by dsimp [θ₁, θ₂]; linarith [Real.arctan_strictMono hxy]
  have h23 : θ₂ < θ₃ := by dsimp [θ₂, θ₃]; linarith [Real.arctan_strictMono hyz]
  have hlo : -Real.pi < θ₁ := by dsimp [θ₁]; linarith [Real.neg_pi_div_two_lt_arctan x]
  have hhi : θ₃ < Real.pi := by dsimp [θ₃]; linarith [Real.arctan_lt_pi_div_two z]
  have hmul : ∀ δ : ℝ, 0 ≤ δ → δ < 2 * Real.pi → Circle.angleDiff 1 (Circle.exp δ) = δ :=
    fun δ h0 h2π ↦ Circle.exp_injOn_Ico (a := 0) (b := 2 * Real.pi) (by simp)
      ⟨Circle.angleDiff_nonneg _ _, Circle.angleDiff_lt_two_pi _ _⟩ ⟨h0, h2π⟩
      (by simpa using Circle.exp_angleDiff_mul (x := 1) (y := Circle.exp δ))
  rw [cayleyBoundary, cayleyBoundary, cayleyBoundary,
    ← Circle.isStrictCyclicTriple_mul_left (Circle.exp (-θ₁))]
  have h₁ : Circle.exp (-θ₁) * Circle.exp θ₁ = 1 := by rw [← Circle.exp_add]; simp
  have h₂ : Circle.exp (-θ₁) * Circle.exp θ₂ = Circle.exp (θ₂ - θ₁) := by
    rw [← Circle.exp_add]; ring_nf
  have h₃ : Circle.exp (-θ₁) * Circle.exp θ₃ = Circle.exp (θ₃ - θ₁) := by
    rw [← Circle.exp_add]; ring_nf
  rw [h₁, h₂, h₃, Circle.isStrictCyclicTriple_iff_angleDiff_lt,
    hmul (θ₂ - θ₁) (by linarith) (by linarith), hmul (θ₃ - θ₁) (by linarith) (by linarith)]
  exact ⟨by linarith, by linarith⟩

/-- Any representation of `G : SimpleGraph (Fin m)` by continuous injective curves in the closed
upper half-plane anchored in strictly increasing order along `y = 0` lifts via `cayleyUpper` to a
constrained outer-string representation in the unit disk. -/
theorem isConstrainedOuterString_of_upperHalfPlane {m : ℕ} {G : _root_.SimpleGraph (Fin m)}
    (η : Fin m → unitInterval → ℝ × ℝ)
    (hη : ∀ v, Continuous (η v) ∧ Function.Injective (η v))
    (h0 : ∀ v, (η v 0).2 = 0)
    (hmono : StrictMono (fun v ↦ (η v 0).1))
    (hpos : ∀ v (t : unitInterval), t ≠ 0 → 0 < (η v t).2)
    (hadj : ∀ u v, u ≠ v → (G.Adj u v ↔ (Set.range (η u) ∩ Set.range (η v)).Nonempty)) :
    IsConstrainedOuterString G := by
  have hnonneg : ∀ v (t : unitInterval), 0 ≤ (η v t).2 := fun v t ↦ by
    by_cases ht : t = 0
    · rw [ht, h0 v]
    · exact (hpos v t ht).le
  let a : Fin m → Circle := fun v ↦ cayleyBoundary (η v 0).1
  let γ : Fin m → unitInterval → EuclideanSpace ℝ (Fin 2) :=
    fun v t ↦ euclidToComplex.symm (cayleyUpper (η v t))
  have ha_inj : Function.Injective a := fun u v huv ↦ by
    have h := congrArg (fun z : Circle ↦ (z : ℂ)) huv; dsimp only [a] at h
    rw [← cayleyUpper_boundary_eq, ← cayleyUpper_boundary_eq] at h
    exact hmono.injective (Prod.mk.inj (cayleyUpper_injOn
      (x₁ := ((η u 0).1, (0 : ℝ))) (by simp) (by simp) h)).1
  refine ⟨a, γ, ?_, ?_, ha_inj, ?_, ?_, ?_⟩
  · intro v
    have hc1 := Complex.continuous_ofReal.comp (continuous_fst.comp (hη v).1)
    have hc2 := Complex.continuous_ofReal.comp (continuous_snd.comp (hη v).1)
    have hcont_c : Continuous (fun t : unitInterval ↦ cayleyUpper (η v t)) :=
      (continuous_const.sub (hc1.add (hc2.mul continuous_const))).div
        (continuous_const.add (hc1.add (hc2.mul continuous_const)))
        fun t ↦ cayleyUpper_denom_ne_zero (hnonneg v t)
    exact ⟨euclidToComplex.symm.continuous.comp hcont_c, fun s t hst ↦ (hη v).2
      (cayleyUpper_injOn (hnonneg v s) (hnonneg v t) (euclidToComplex.symm.injective hst))⟩
  · intro v; dsimp only [γ, a]; rw [circleToEuclid_def, ← cayleyUpper_boundary_eq]
    exact congrArg (euclidToComplex.symm ∘ cayleyUpper) (Prod.ext rfl (h0 v))
  · intro u v w h; rw [Fin.sbtw_iff] at h
    rcases h with ⟨huv, hvw⟩ | ⟨hvw, hwu⟩ | ⟨hwu, huv⟩
    · exact isStrictCyclicTriple_cayleyBoundary (hmono huv) (hmono hvw)
    · exact (isStrictCyclicTriple_cayleyBoundary (hmono hvw) (hmono hwu)).rotate.rotate
    · exact (isStrictCyclicTriple_cayleyBoundary (hmono hwu) (hmono huv)).rotate
  · intro v t ht; dsimp only [γ]; rw [norm_euclidToComplex_symm]
    exact norm_cayleyUpper_lt_one (hpos v t ht)
  · intro u v hne; rw [hadj u v hne]
    refine ⟨fun ⟨p, ⟨s, hs⟩, ⟨t, ht⟩⟩ ↦
      ⟨euclidToComplex.symm (cayleyUpper p), ⟨s, by simp [γ, hs]⟩, ⟨t, by simp [γ, ht]⟩⟩,
      fun ⟨_, ⟨s, hs⟩, ⟨t, ht⟩⟩ ↦ ⟨η u s, ⟨s, rfl⟩, ⟨t,
        (cayleyUpper_injOn (hnonneg u s) (hnonneg v t)
          (euclidToComplex.symm.injective (hs.trans ht.symm))).symm⟩⟩⟩

end ConstrainedOuterString

/-! ### 3. Crossing independent walks and connected subgraphs (Lemma 1) -/

section CrossingWalks

private lemma joinedIn_range_unitInterval {f : unitInterval → ℂ} (hf : Continuous f)
    {x y : ℂ} (hx : x ∈ Set.range f) (hy : y ∈ Set.range f) : JoinedIn (Set.range f) x y := by
  obtain ⟨s, rfl⟩ := hx; obtain ⟨t, rfl⟩ := hy
  let g : unitInterval → unitInterval := fun u ↦
    ⟨(1 - (u : ℝ)) * s + u * t, by
      have := unitInterval.nonneg u; have := unitInterval.le_one u
      have := unitInterval.nonneg s; have := unitInterval.le_one s
      have := unitInterval.nonneg t; have := unitInterval.le_one t
      rw [Set.mem_Icc]; exact ⟨by nlinarith, by nlinarith⟩⟩
  have hg : Continuous g :=
    (((continuous_const.sub continuous_subtypeVal).mul continuous_const).add
      (continuous_subtypeVal.mul continuous_const)).subtype_mk _
  exact ⟨⟨⟨f ∘ g, hf.comp hg⟩, by simp [g], by simp [g]⟩, fun u ↦ ⟨g u, rfl⟩⟩

private lemma joinedIn_walk_union {V : Type*} {G : _root_.SimpleGraph V}
    {δ : V → unitInterval → ℂ} (hδ : ∀ v, Continuous (δ v))
    (hadj : ∀ u v, G.Adj u v → (Set.range (δ u) ∩ Set.range (δ v)).Nonempty)
    {u v : V} (p : G.Walk u v) :
    JoinedIn (⋃ x ∈ p.support, Set.range (δ x)) (δ u 0) (δ v 0) := by
  induction p with
  | nil =>
    exact JoinedIn.refl (Set.mem_iUnion₂.mpr ⟨_, Walk.start_mem_support _, Set.mem_range_self 0⟩)
  | @cons u w v h p' ih =>
    obtain ⟨z, hzu, hzw⟩ := hadj u w h
    have hsu : Set.range (δ u) ⊆ ⋃ x ∈ (Walk.cons h p').support, Set.range (δ x) :=
      fun _ hy ↦ Set.mem_iUnion₂.mpr ⟨u, Walk.start_mem_support _, hy⟩
    have hsw : Set.range (δ w) ⊆ ⋃ x ∈ (Walk.cons h p').support, Set.range (δ x) :=
      fun _ hy ↦ Set.mem_iUnion₂.mpr ⟨w, by
        rw [Walk.support_cons]; exact List.mem_cons_of_mem _ (Walk.start_mem_support _), hy⟩
    have hsp : (⋃ x ∈ p'.support, Set.range (δ x)) ⊆
        ⋃ x ∈ (Walk.cons h p').support, Set.range (δ x) :=
      Set.iUnion₂_subset fun x hx _ hy ↦ Set.mem_iUnion₂.mpr
        ⟨x, by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ hx, hy⟩
    exact (((joinedIn_range_unitInterval (hδ u) ⟨0, rfl⟩ hzu).mono hsu).trans
      ((joinedIn_range_unitInterval (hδ w) hzw ⟨0, rfl⟩).mono hsw)).trans (ih.mono hsp)

private lemma range_euclidToComplex_subset_filledHull {γ : unitInterval → EuclideanSpace ℝ (Fin 2)}
    (h0 : ‖γ 0‖ = 1) (hball : ∀ t : unitInterval, t ≠ 0 → ‖γ t‖ < 1) :
    Set.range (euclidToComplex ∘ γ) ⊆ TauCeti.filledHull (Metric.sphere (0 : ℂ) 1) := by
  rw [TauCeti.filledHull_sphere 0 zero_le_one]
  rintro _ ⟨t, rfl⟩; rw [Metric.mem_closedBall, dist_zero_right]
  change ‖euclidToComplex (γ t)‖ ≤ 1; rw [norm_euclidToComplex]
  by_cases ht : t = 0
  · rw [ht, h0]
  · exact (hball t ht).le

/-- **Unconstrained Crossing-Walks Lemma**: in any outer-string representation `γ` of `G`, the
anchors `euclidToComplex (γ v 0)` of endpoints of two independent walks `p : G.Walk u₁ v₁` and
`q : G.Walk u₂ v₂` cannot separate one another along `Metric.sphere (0 : ℂ) 1`. -/
theorem not_curveSeparates_of_independent_walks {V : Type*} {G : _root_.SimpleGraph V}
    {γ : V → unitInterval → EuclideanSpace ℝ (Fin 2)}
    (hγ : ∀ v, Continuous (γ v)) (hnorm : ∀ v, ‖γ v 0‖ = 1)
    (hball : ∀ v (t : unitInterval), t ≠ 0 → ‖γ v t‖ < 1)
    (hadj : ∀ u v, u ≠ v → (G.Adj u v ↔ (Set.range (γ u) ∩ Set.range (γ v)).Nonempty))
    {u₁ v₁ u₂ v₂ : V} (p : G.Walk u₁ v₁) (q : G.Walk u₂ v₂)
    (hind : ∀ x ∈ p.support, ∀ y ∈ q.support, x ≠ y ∧ ¬ G.Adj x y) :
    ¬ TauCeti.CurveSeparates (Metric.sphere (0 : ℂ) 1)
      (euclidToComplex (γ u₁ 0)) (euclidToComplex (γ v₁ 0))
      (euclidToComplex (γ u₂ 0)) (euclidToComplex (γ v₂ 0)) := by
  intro hsep
  let δ : V → unitInterval → ℂ := fun v ↦ euclidToComplex ∘ γ v
  have hδ_cont : ∀ v, Continuous (δ v) := fun v ↦ euclidToComplex.continuous.comp (hγ v)
  have hδ_adj : ∀ x y, G.Adj x y → (Set.range (δ x) ∩ Set.range (δ y)).Nonempty :=
    fun x y hxy ↦ by
      obtain ⟨w, ⟨s, hs⟩, ⟨t, ht⟩⟩ := (hadj x y (G.ne_of_adj hxy)).mp hxy
      exact ⟨euclidToComplex w, ⟨s, congrArg euclidToComplex hs⟩, ⟨t, congrArg euclidToComplex ht⟩⟩
  have hδ_sub : ∀ v, Set.range (δ v) ⊆ TauCeti.filledHull (Metric.sphere (0 : ℂ) 1) := fun v ↦
    range_euclidToComplex_subset_filledHull (hnorm v) (hball v)
  have hjp := joinedIn_walk_union hδ_cont hδ_adj p
  have hjq := joinedIn_walk_union hδ_cont hδ_adj q
  have hp_sub : Set.range hjp.somePath ⊆ ⋃ x ∈ p.support, Set.range (δ x) := by
    rintro _ ⟨t, rfl⟩; exact hjp.somePath_mem t
  have hq_sub : Set.range hjq.somePath ⊆ ⋃ y ∈ q.support, Set.range (δ y) := by
    rintro _ ⟨t, rfl⟩; exact hjq.somePath_mem t
  obtain ⟨z, hzp, hzq⟩ :=
    (TauCeti.isJordanCurve_sphere 0 one_pos).range_inter_nonempty_of_curveSeparates_filledHull
      hsep (hp_sub.trans (Set.iUnion₂_subset fun x _ ↦ hδ_sub x))
      (hq_sub.trans (Set.iUnion₂_subset fun y _ ↦ hδ_sub y))
  obtain ⟨x, hx, ⟨s, hxs⟩⟩ := Set.mem_iUnion₂.mp (hp_sub hzp)
  obtain ⟨y, hy, ⟨t, hyt⟩⟩ := Set.mem_iUnion₂.mp (hq_sub hzq)
  obtain ⟨hne, hna⟩ := hind x hx y hy
  exact hna ((hadj x y hne).mpr ⟨euclidToComplex.symm z,
    ⟨s, by simp [← hxs, δ]⟩, ⟨t, by simp [← hyt, δ]⟩⟩)

private lemma curveSeparates_sphere_of_circleSeparates {u₁ v₁ u₂ v₂ : Circle}
    (hsep : Circle.Separates u₁ v₁ u₂ v₂) :
    TauCeti.CurveSeparates (Metric.sphere (0 : ℂ) 1)
      (u₁ : ℂ) (v₁ : ℂ) (u₂ : ℂ) (v₂ : ℂ) := by
  rw [TauCeti.curveSeparates_iff_circleSeparates Circle.homeomorphSphere.symm
    u₁.property v₁.property u₂.property v₂.property]
  have hsymm : ∀ z : Circle, Circle.homeomorphSphere.symm ⟨(z : ℂ), z.property⟩ = z :=
    fun z ↦ by ext; simp
  simpa only [hsymm] using hsep

/-- `Circle.Separates` form of `not_curveSeparates_of_independent_walks`. -/
theorem not_circleSeparates_of_independent_walks {V : Type*} {G : _root_.SimpleGraph V}
    {a : V → Circle} {γ : V → unitInterval → EuclideanSpace ℝ (Fin 2)}
    (hγ : ∀ v, Continuous (γ v)) (ha0 : ∀ v, γ v 0 = circleToEuclid (a v))
    (hball : ∀ v (t : unitInterval), t ≠ 0 → ‖γ v t‖ < 1)
    (hadj : ∀ u v, u ≠ v → (G.Adj u v ↔ (Set.range (γ u) ∩ Set.range (γ v)).Nonempty))
    {u₁ v₁ u₂ v₂ : V} (p : G.Walk u₁ v₁) (q : G.Walk u₂ v₂)
    (hind : ∀ x ∈ p.support, ∀ y ∈ q.support, x ≠ y ∧ ¬ G.Adj x y) :
    ¬ Circle.Separates (a u₁) (a v₁) (a u₂) (a v₂) := fun hsep ↦ by
  have hnot := not_curveSeparates_of_independent_walks hγ
    (fun v ↦ by rw [ha0 v, norm_circleToEuclid]) hball hadj p q hind
  simp only [ha0, euclidToComplex_circleToEuclid] at hnot
  exact hnot (curveSeparates_sphere_of_circleSeparates hsep)

/-- **Crossing-Walks Separation Lemma (`AreCyclicallySeparated` form)**: in a constrained
outer-string graph `G`, the endpoints of two independent walks `p : G.Walk u₁ v₁` and
`q : G.Walk u₂ v₂` cannot be cyclically separated. -/
theorem IsConstrainedOuterString.not_independent_walks_areCyclicallySeparated
    {V : Type*} [CircularOrder V] {G : _root_.SimpleGraph V} (hG : IsConstrainedOuterString G)
    {u₁ v₁ u₂ v₂ : V} (p : G.Walk u₁ v₁) (q : G.Walk u₂ v₂)
    (hind : ∀ x ∈ p.support, ∀ y ∈ q.support, x ≠ y ∧ ¬ G.Adj x y) :
    ¬ Order.Circular.AreCyclicallySeparated u₁ u₂ v₁ v₂ := by
  obtain ⟨a, γ, hγ, ha0, _, hord, hball, hadj⟩ := hG
  intro hsep
  refine not_circleSeparates_of_independent_walks (fun v ↦ (hγ v).1) ha0 hball hadj p q hind ?_
  rw [Circle.separates_iff]
  rcases Order.Circular.areCyclicallySeparated_iff.mp hsep with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨hord _ _ _ h1, hord _ _ _ h2⟩
  · exact Or.inr ⟨hord _ _ _ h1, hord _ _ _ h2⟩

/-- **Crossing-Walks Separation Lemma (alternating-order form)**: in a constrained outer-string
graph `G`, two independent walks `p : G.Walk u₁ v₁` and `q : G.Walk u₂ v₂` cannot satisfy
`sbtw u₁ u₂ v₁ ∧ sbtw v₁ v₂ u₁`. -/
theorem IsConstrainedOuterString.not_independent_walks_alternating
    {V : Type*} [CircularOrder V] {G : _root_.SimpleGraph V} (hG : IsConstrainedOuterString G)
    {u₁ v₁ u₂ v₂ : V} (p : G.Walk u₁ v₁) (q : G.Walk u₂ v₂)
    (hind : ∀ x ∈ p.support, ∀ y ∈ q.support, x ≠ y ∧ ¬ G.Adj x y) :
    ¬ (sbtw u₁ u₂ v₁ ∧ sbtw v₁ v₂ u₁) :=
  fun h ↦ IsConstrainedOuterString.not_independent_walks_areCyclicallySeparated
    hG p q hind (Or.inl h)

/-- **Biedl et al. Lemma (`AreCyclicallySeparated` form)**: in a constrained outer-string graph
`G`, two independent connected induced subgraphs `S₁, S₂` cannot have cyclically separated
vertices `u₁, v₁ ∈ S₁` and `u₂, v₂ ∈ S₂`. -/
theorem IsConstrainedOuterString.not_independent_connected_areCyclicallySeparated
    {V : Type*} [CircularOrder V] {G : _root_.SimpleGraph V} (hG : IsConstrainedOuterString G)
    {S₁ S₂ : Set V} (hC₁ : (G.induce S₁).Connected) (hC₂ : (G.induce S₂).Connected)
    (hind : ∀ x ∈ S₁, ∀ y ∈ S₂, x ≠ y ∧ ¬ G.Adj x y)
    {u₁ v₁ u₂ v₂ : V} (hu₁ : u₁ ∈ S₁) (hv₁ : v₁ ∈ S₁) (hu₂ : u₂ ∈ S₂) (hv₂ : v₂ ∈ S₂) :
    ¬ Order.Circular.AreCyclicallySeparated u₁ u₂ v₁ v₂ := by
  obtain ⟨p₀⟩ := hC₁ ⟨u₁, hu₁⟩ ⟨v₁, hv₁⟩
  obtain ⟨q₀⟩ := hC₂ ⟨u₂, hu₂⟩ ⟨v₂, hv₂⟩
  have hmem_ind : ∀ {S : Set V} {a b : S} (r : (G.induce S).Walk a b) {z : V},
      z ∈ (r.map (Embedding.induce S).toHom).support → z ∈ S := by
    intro S a b r z hz
    induction r with
    | @nil a => simp only [Walk.map_nil, Walk.support_nil, List.mem_singleton] at hz; exact hz ▸
        a.property
    | @cons a _ _ _ r' ih =>
      simp only [Walk.map_cons, Walk.support_cons, List.mem_cons] at hz
      exact hz.elim (fun h ↦ h ▸ a.property) ih
  refine IsConstrainedOuterString.not_independent_walks_areCyclicallySeparated hG
    (p₀.map (Embedding.induce S₁).toHom) (q₀.map (Embedding.induce S₂).toHom) fun x hx y hy ↦
    hind x (hmem_ind p₀ hx) y (hmem_ind q₀ hy)

/-- **Biedl et al. Lemma (alternating-order form)**: in a constrained outer-string graph `G`,
two independent connected induced subgraphs `S₁, S₂` cannot contain vertices `u₁, v₁ ∈ S₁` and
`u₂, v₂ ∈ S₂` satisfying `sbtw u₁ u₂ v₁ ∧ sbtw v₁ v₂ u₁`. -/
theorem IsConstrainedOuterString.not_independent_connected_alternating
    {V : Type*} [CircularOrder V] {G : _root_.SimpleGraph V} (hG : IsConstrainedOuterString G)
    {S₁ S₂ : Set V} (hC₁ : (G.induce S₁).Connected) (hC₂ : (G.induce S₂).Connected)
    (hind : ∀ x ∈ S₁, ∀ y ∈ S₂, x ≠ y ∧ ¬ G.Adj x y)
    {u₁ v₁ u₂ v₂ : V} (hu₁ : u₁ ∈ S₁) (hv₁ : v₁ ∈ S₁) (hu₂ : u₂ ∈ S₂) (hv₂ : v₂ ∈ S₂) :
    ¬ (sbtw u₁ u₂ v₁ ∧ sbtw v₁ v₂ u₁) :=
  fun h ↦ IsConstrainedOuterString.not_independent_connected_areCyclicallySeparated
    hG hC₁ hC₂ hind hu₁ hv₁ hu₂ hv₂ (Or.inl h)

end CrossingWalks

/-! ### 4. Co-holes, alternating-edge obstructions, and Sinden's theorem -/

section CoHolesAndSinden

/-- The *co-hole* of length `n`: the complement of the cycle graph `cycleGraph n` on `Fin n`
equipped with its canonical cyclic order. -/
@[expose] def coHole (n : ℕ) : _root_.SimpleGraph (Fin n) := (cycleGraph n)ᶜ

lemma coHole_def (n : ℕ) : coHole n = (cycleGraph n)ᶜ := rfl

@[simp, grind =] lemma coHole_adj_iff {n : ℕ} {u v : Fin n} :
    (coHole n).Adj u v ↔ u ≠ v ∧ ¬ (cycleGraph n).Adj u v :=
  _root_.SimpleGraph.compl_adj _ _ _

instance instDecidableRelCoHoleAdj (n : ℕ) : DecidableRel (coHole n).Adj :=
  fun _ _ ↦ decidable_of_iff' _ coHole_adj_iff

/-- Explicit modular-difference characterization of adjacency in `coHole n`. -/
theorem coHole_adj_iff_sub {n : ℕ} {u v : Fin n} :
    (coHole n).Adj u v ↔ u ≠ v ∧ (u - v).val ≠ 1 ∧ (v - u).val ≠ 1 := by
  rw [coHole_adj_iff, cycleGraph_adj', not_or]

/-- `coHole 3` is the edgeless graph `⊥` on `Fin 3`. -/
@[simp] theorem coHole_three_eq_bot : coHole 3 = ⊥ := by
  rw [coHole_def, cycleGraph_three_eq_top, compl_top]

/-- `F` is *cyclically induced-contained* in `G` if there is a cyclic-order-preserving graph
embedding `f : F ↪g G`. -/
@[expose] def IsCyclicIndContained {V W : Type*} [CircularOrder V] [CircularOrder W]
    (F : _root_.SimpleGraph V) (G : _root_.SimpleGraph W) : Prop :=
  ∃ f : F ↪g G, Order.Circular.PreservesCyclicOrder f

lemma isCyclicIndContained_def {V W : Type*} [CircularOrder V] [CircularOrder W]
    (F : _root_.SimpleGraph V) (G : _root_.SimpleGraph W) :
    IsCyclicIndContained F G = (∃ f : F ↪g G, Order.Circular.PreservesCyclicOrder f) := rfl

@[grind =] lemma isCyclicIndContained_iff {V W : Type*} [CircularOrder V] [CircularOrder W]
    {F : _root_.SimpleGraph V} {G : _root_.SimpleGraph W} :
    IsCyclicIndContained F G ↔ ∃ f : F ↪g G, Order.Circular.PreservesCyclicOrder f := Iff.rfl

theorem IsCyclicIndContained.refl {V : Type*} [CircularOrder V] (G : _root_.SimpleGraph V) :
    IsCyclicIndContained G G := ⟨Embedding.refl, Order.Circular.PreservesCyclicOrder.id⟩

theorem IsCyclicIndContained.trans {U V W : Type*}
    [CircularOrder U] [CircularOrder V] [CircularOrder W]
    {F : _root_.SimpleGraph U} {G : _root_.SimpleGraph V} {H : _root_.SimpleGraph W}
    (h1 : IsCyclicIndContained F G) (h2 : IsCyclicIndContained G H) :
    IsCyclicIndContained F H :=
  let ⟨f, hf⟩ := h1; let ⟨g, hg⟩ := h2; ⟨g.comp f, hg.comp hf⟩

/-- A cyclically ordered graph `G` has an *alternating-edge obstruction* (a co-hole of length `4`)
if there exist four vertices `a, b, c, d` in strict cyclic order (`sbtw a b c ∧ sbtw c d a`) such
that `ac` and `bd` are edges of `G` while `ab, bc, cd, da` are non-edges of `G`. -/
@[expose] def HasAlternatingEdgeObstruction {V : Type*} [CircularOrder V]
    (G : _root_.SimpleGraph V) : Prop :=
  ∃ a b c d : V, sbtw a b c ∧ sbtw c d a ∧
    G.Adj a c ∧ G.Adj b d ∧ ¬ G.Adj a b ∧ ¬ G.Adj b c ∧ ¬ G.Adj c d ∧ ¬ G.Adj d a

lemma hasAlternatingEdgeObstruction_def {V : Type*} [CircularOrder V]
    (G : _root_.SimpleGraph V) :
    HasAlternatingEdgeObstruction G =
      (∃ a b c d : V, sbtw a b c ∧ sbtw c d a ∧
        G.Adj a c ∧ G.Adj b d ∧ ¬ G.Adj a b ∧ ¬ G.Adj b c ∧ ¬ G.Adj c d ∧ ¬ G.Adj d a) := rfl

@[grind =] lemma hasAlternatingEdgeObstruction_iff {V : Type*} [CircularOrder V]
    {G : _root_.SimpleGraph V} :
    HasAlternatingEdgeObstruction G ↔
      ∃ a b c d : V, sbtw a b c ∧ sbtw c d a ∧
        G.Adj a c ∧ G.Adj b d ∧ ¬ G.Adj a b ∧ ¬ G.Adj b c ∧ ¬ G.Adj c d ∧ ¬ G.Adj d a := Iff.rfl

/-- `HasAlternatingEdgeObstruction` expressed equivalently using `AreCyclicallySeparated`. -/
theorem hasAlternatingEdgeObstruction_iff_areCyclicallySeparated {V : Type*} [CircularOrder V]
    {G : _root_.SimpleGraph V} :
    HasAlternatingEdgeObstruction G ↔
      ∃ a b c d : V, Order.Circular.AreCyclicallySeparated a b c d ∧
        G.Adj a c ∧ G.Adj b d ∧ ¬ G.Adj a b ∧ ¬ G.Adj b c ∧ ¬ G.Adj c d ∧ ¬ G.Adj d a := by
  refine ⟨fun ⟨a, b, c, d, h1, h2, h⟩ ↦ ⟨a, b, c, d, Or.inl ⟨h1, h2⟩, h⟩, ?_⟩
  rintro ⟨a, b, c, d, ⟨h1, h2⟩ | ⟨h1, h2⟩, hac, hbd, hab, hbc, hcd, hda⟩
  · exact ⟨a, b, c, d, h1, h2, hac, hbd, hab, hbc, hcd, hda⟩
  · exact ⟨a, d, c, b, h1, h2, hac, hbd.symm, fun h ↦ hda h.symm, fun h ↦ hcd h.symm,
      fun h ↦ hbc h.symm, fun h ↦ hab h.symm⟩

/-- `HasAlternatingEdgeObstruction` is equivalent to cyclic induced containment of `coHole 4`. -/
theorem hasAlternatingEdgeObstruction_iff_isCyclicIndContained_coHole_four
    {V : Type*} [CircularOrder V] {G : _root_.SimpleGraph V} :
    HasAlternatingEdgeObstruction G ↔ IsCyclicIndContained (coHole 4) G := by
  refine ⟨fun ⟨a, b, c, d, habc, hcda, hac, hbd, hab, hbc, hcd, hda⟩ ↦ ?_, fun ⟨f, hf⟩ ↦ ?_⟩
  · have h_ab : a ≠ b := Order.Circular.ne_left_of_sbtw habc
    have h_bc : b ≠ c := Order.Circular.ne_right_of_sbtw habc
    have h_ca : c ≠ a := (Order.Circular.ne_endpoints_of_sbtw habc).symm
    have h_cd : c ≠ d := Order.Circular.ne_left_of_sbtw hcda
    have h_da : d ≠ a := Order.Circular.ne_right_of_sbtw hcda
    have h_bd : b ≠ d := fun h ↦ (h ▸ habc).not_sbtw hcda
    have h_bcd : sbtw b c d := (hcda.trans_right habc.cyclic_right).cyclic_right
    have h_abd : sbtw a b d := habc.trans_right hcda.cyclic_right
    let fn : Fin 4 → V
      | 0 => a | 1 => b | 2 => c | 3 => d
    have hfn_inj : Function.Injective fn := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first
        | rfl | exact (h_ab hij).elim | exact (h_ab hij.symm).elim
        | exact (h_bc hij).elim | exact (h_bc hij.symm).elim
        | exact (h_ca hij).elim | exact (h_ca hij.symm).elim
        | exact (h_cd hij).elim | exact (h_cd hij.symm).elim
        | exact (h_da hij).elim | exact (h_da hij.symm).elim
        | exact (h_bd hij).elim | exact (h_bd hij.symm).elim
    have hmap : ∀ {i j : Fin 4}, G.Adj (fn i) (fn j) ↔ (coHole 4).Adj i j := fun {i j} ↦ by
      fin_cases i <;> fin_cases j <;> first
        | exact iff_of_false (G.loopless.irrefl _) (by decide)
        | exact iff_of_false hab (by decide) | exact iff_of_false (fun h ↦ hab h.symm) (by decide)
        | exact iff_of_false hbc (by decide) | exact iff_of_false (fun h ↦ hbc h.symm) (by decide)
        | exact iff_of_false hcd (by decide) | exact iff_of_false (fun h ↦ hcd h.symm) (by decide)
        | exact iff_of_false hda (by decide) | exact iff_of_false (fun h ↦ hda h.symm) (by decide)
        | exact iff_of_true hac (by decide) | exact iff_of_true hac.symm (by decide)
        | exact iff_of_true hbd (by decide) | exact iff_of_true hbd.symm (by decide)
    refine ⟨⟨⟨fn, hfn_inj⟩, hmap⟩, fun i j k hijk ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> first
      | exact btw_refl_left _ _ | exact btw_refl_right _ _ | exact btw_refl_left_right _ _
      | exact habc.btw | exact habc.btw.cyclic_left | exact habc.btw.cyclic_right
      | exact hcda.btw | exact hcda.btw.cyclic_left | exact hcda.btw.cyclic_right
      | exact h_bcd.btw | exact h_bcd.btw.cyclic_left | exact h_bcd.btw.cyclic_right
      | exact h_abd.btw | exact h_abd.btw.cyclic_left | exact h_abd.btw.cyclic_right
      | exact absurd hijk (by rw [Fin.btw_iff]; decide)
  · have h_sbtw := fun {i j k : Fin 4} (h : sbtw i j k) ↦
      (hf.sbtw_iff_of_injective f.injective).mpr h
    refine ⟨f 0, f 1, f 2, f 3, h_sbtw (by rw [Fin.sbtw_iff]; decide),
      h_sbtw (by rw [Fin.sbtw_iff]; decide), f.map_adj_iff.mpr (by decide),
      f.map_adj_iff.mpr (by decide), ?_, ?_, ?_, ?_⟩ <;> (rw [f.map_adj_iff]; decide)

/-- `HasAlternatingEdgeObstruction` is inherited upward under cyclic induced containment. -/
theorem HasAlternatingEdgeObstruction.of_cyclicIndContained {V W : Type*}
    [CircularOrder V] [CircularOrder W] {F : _root_.SimpleGraph V} {G : _root_.SimpleGraph W}
    (hF : HasAlternatingEdgeObstruction F) (hFG : IsCyclicIndContained F G) :
    HasAlternatingEdgeObstruction G :=
  hasAlternatingEdgeObstruction_iff_isCyclicIndContained_coHole_four.mpr
    ((hasAlternatingEdgeObstruction_iff_isCyclicIndContained_coHole_four.mp hF).trans hFG)

/-- No constrained outer-string graph contains an alternating-edge obstruction. -/
theorem IsConstrainedOuterString.not_hasAlternatingEdgeObstruction {V : Type*} [CircularOrder V]
    {G : _root_.SimpleGraph V} (hG : IsConstrainedOuterString G) :
    ¬ HasAlternatingEdgeObstruction G := by
  rintro ⟨a, b, c, d, habc, hcda, hac, hbd, hab, hbc, hcd, hda⟩
  have hne : a ≠ b ∧ a ≠ d ∧ c ≠ b ∧ c ≠ d :=
    ⟨Order.Circular.ne_left_of_sbtw habc, (Order.Circular.ne_right_of_sbtw hcda).symm,
      (Order.Circular.ne_right_of_sbtw habc).symm, Order.Circular.ne_left_of_sbtw hcda⟩
  refine IsConstrainedOuterString.not_independent_walks_alternating hG
    (Walk.cons hac .nil) (Walk.cons hbd .nil) (fun x hx y hy ↦ ?_) ⟨habc, hcda⟩
  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact ⟨hne.1, hab⟩
  · exact ⟨hne.2.1, fun h ↦ hda h.symm⟩
  · exact ⟨hne.2.2.1, fun h ↦ hbc h.symm⟩
  · exact ⟨hne.2.2.2, hcd⟩

/-- Decidability of `HasAlternatingEdgeObstruction` on finite cyclically ordered graphs with
decidable strict cyclic betweenness and adjacency. -/
instance instDecidableHasAlternatingEdgeObstruction {V : Type*} [Fintype V]
    [CircularOrder V] [∀ a b c : V, Decidable (sbtw a b c)] (G : _root_.SimpleGraph V)
    [DecidableRel G.Adj] : Decidable (HasAlternatingEdgeObstruction G) :=
  decidable_of_iff' _ hasAlternatingEdgeObstruction_iff

/-- A cyclically ordered graph `G` has an *induced co-hole* if it contains `coHole n` as a
cyclically ordered induced subgraph for some `n ≥ 4`. -/
@[expose] def HasInducedCoHole {V : Type*} [CircularOrder V] (G : _root_.SimpleGraph V) : Prop :=
  ∃ n ≥ 4, IsCyclicIndContained (coHole n) G

lemma hasInducedCoHole_def {V : Type*} [CircularOrder V] (G : _root_.SimpleGraph V) :
    HasInducedCoHole G = (∃ n ≥ 4, IsCyclicIndContained (coHole n) G) := rfl

@[grind =] lemma hasInducedCoHole_iff {V : Type*} [CircularOrder V] {G : _root_.SimpleGraph V} :
    HasInducedCoHole G ↔ ∃ n ≥ 4, IsCyclicIndContained (coHole n) G := Iff.rfl

theorem hasInducedCoHole_iff_gt_three {V : Type*} [CircularOrder V] {G : _root_.SimpleGraph V} :
    HasInducedCoHole G ↔ ∃ n : ℕ, 3 < n ∧ IsCyclicIndContained (coHole n) G := by
  simp only [hasInducedCoHole_iff, Nat.lt_iff_add_one_le]

theorem HasAlternatingEdgeObstruction.hasInducedCoHole {V : Type*} [CircularOrder V]
    {G : _root_.SimpleGraph V} (h : HasAlternatingEdgeObstruction G) : HasInducedCoHole G :=
  ⟨4, le_rfl, hasAlternatingEdgeObstruction_iff_isCyclicIndContained_coHole_four.mp h⟩

theorem HasInducedCoHole.of_cyclicIndContained {V W : Type*} [CircularOrder V] [CircularOrder W]
    {F : _root_.SimpleGraph V} {G : _root_.SimpleGraph W} (hF : HasInducedCoHole F)
    (hFG : IsCyclicIndContained F G) : HasInducedCoHole G :=
  let ⟨n, hn, hcn⟩ := hF; ⟨n, hn, hcn.trans hFG⟩

theorem hasInducedCoHole_comap_circleOrderEquiv_iff {V W : Type*}
    [CircularOrder V] [CircularOrder W] (G : _root_.SimpleGraph W)
    (e : Order.Circular.CircleOrderEquiv V W) :
    HasInducedCoHole (G.comap e) ↔ HasInducedCoHole G := by
  refine ⟨fun h ↦ HasInducedCoHole.of_cyclicIndContained h
      ⟨⟨e.toEquiv.toEmbedding, Iff.rfl⟩, e.preservesCyclicOrder⟩,
    fun h ↦ HasInducedCoHole.of_cyclicIndContained h
      ⟨⟨e.symm.toEquiv.toEmbedding, ?_⟩, e.preservesCyclicOrder_symm⟩⟩
  intro _ _; simp [_root_.SimpleGraph.comap_adj]

/-- A cyclically ordered graph `F` is a (minimal) *outer-string obstruction* if `F` does not admit
a constrained outer-string representation, while deleting any single vertex yields a representable
constrained outer-string graph. -/
@[expose] def IsOuterStringObstruction {V : Type*} [CircularOrder V]
    (F : _root_.SimpleGraph V) : Prop :=
  ¬ IsConstrainedOuterString F ∧
    ∀ v : V, @IsConstrainedOuterString {u : V // u ≠ v}
      Order.Circular.instSubtypeCircularOrder (F.induce {u | u ≠ v})

lemma isOuterStringObstruction_def {V : Type*} [CircularOrder V] (F : _root_.SimpleGraph V) :
    IsOuterStringObstruction F =
      (¬ IsConstrainedOuterString F ∧
        ∀ v : V, @IsConstrainedOuterString {u : V // u ≠ v}
          Order.Circular.instSubtypeCircularOrder (F.induce {u | u ≠ v})) := rfl

@[grind =] lemma isOuterStringObstruction_iff {V : Type*} [CircularOrder V]
    {F : _root_.SimpleGraph V} :
    IsOuterStringObstruction F ↔
      ¬ IsConstrainedOuterString F ∧
        ∀ v : V, @IsConstrainedOuterString {u : V // u ≠ v}
          Order.Circular.instSubtypeCircularOrder (F.induce {u | u ≠ v}) := Iff.rfl

private lemma fin_sub_val_eq_one_of_succ {n : ℕ} (hn : 2 ≤ n) {a b : Fin n}
    (h : a.val + 1 = b.val ∨ (a.val + 1 = n ∧ b.val = 0)) : (b - a).val = 1 := by
  rw [Fin.val_sub]
  rcases h with h | ⟨h1, h2⟩
  · rw [show n - a.val + b.val = 1 + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · rw [show n - a.val + b.val = 1 by omega, Nat.mod_eq_of_lt (by omega)]

/-- **Sinden's Obstruction Theorem (1966)**: for every `n ≥ 4`, the co-hole `coHole n` does not
admit a constrained outer-string representation.

*Proof*: Suppose `(a, γ)` represents `coHole n`. The compact set
`S = ⋃ k ∈ [2, n - 2], (γ 0) ⁻¹' (Set.range (γ k)) ⊆ unitInterval` is nonempty (`0 ~ 2`) and
attains a minimum `t₀ ∈ S`, witnessed by `k ∈ [2, n - 2]` with `γ 0 t₀ ∈ Set.range (γ k)`.
Minimality of `t₀` and non-adjacency of consecutive cycle vertices force
`γ 0 '' {t ≤ t₀} ∪ range (γ k)` to be disjoint from `range (γ (k - 1)) ∪ range (γ (k + 1))`.
Yet `0 < k - 1 < k < k + 1` separates `{a 0, a k}` from `{a (k - 1), a (k + 1)}` on `Circle`,
while `(k - 1) ~ (k + 1)`, contradicting Jordan-curve interior arc crossing. -/
theorem not_isConstrainedOuterString_coHole {n : ℕ} (hn : 4 ≤ n) :
    ¬ IsConstrainedOuterString (coHole n) := by
  rintro ⟨a, γ, hγ, ha0, _, hord, hball, hadj⟩
  let z0 : Fin n := ⟨0, by omega⟩
  let I : Set (Fin n) := {k : Fin n | 2 ≤ k.val ∧ k.val ≤ n - 2}
  let S : Set unitInterval := ⋃ k ∈ I, (γ z0) ⁻¹' Set.range (γ k)
  have hS_closed : IsClosed S := Set.Finite.isClosed_biUnion (Set.toFinite I) fun k _ ↦
    (isCompact_range (hγ k).1).isClosed.preimage (hγ z0).1
  have h02_adj : (coHole n).Adj z0 ⟨2, by omega⟩ := by
    rw [coHole_adj_iff_sub]; refine ⟨by simp [Fin.ext_iff, z0], ?_, ?_⟩
    · rw [Fin.val_sub]; dsimp [z0]; rw [Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Fin.val_sub]; dsimp [z0]; rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
  have hS_ne : S.Nonempty := by
    let k2 : Fin n := ⟨2, by omega⟩
    obtain ⟨_, ⟨t, ht⟩, hp2⟩ := (hadj z0 k2 (by simp [Fin.ext_iff, z0, k2])).mp h02_adj
    exact ⟨t, Set.mem_biUnion (show k2 ∈ I from ⟨le_rfl, by dsimp [k2]; omega⟩)
      (by simpa [ht] using hp2)⟩
  obtain ⟨t₀, ht₀_mem, ht₀_min⟩ := hS_closed.isCompact.exists_isMinOn hS_ne continuousOn_id
  obtain ⟨k, ⟨hk_lo, hk_hi⟩, hk_hit⟩ := Set.mem_iUnion₂.mp ht₀_mem
  let km : Fin n := ⟨k.val - 1, by omega⟩; let kp : Fin n := ⟨k.val + 1, by omega⟩
  have hdisj : ∀ {u v : Fin n}, u ≠ v →
      (u.val + 1 = v.val ∨ (u.val + 1 = n ∧ v.val = 0)) →
      Set.range (γ u) ∩ Set.range (γ v) = ∅ := fun {u v} huv hc ↦
    Set.eq_empty_iff_forall_notMem.mpr fun p hp ↦
      (coHole_adj_iff_sub.mp ((hadj u v huv).mpr ⟨p, hp⟩)).2.2
        (fin_sub_val_eq_one_of_succ (by omega) hc)
  have hdisj_km_k : Set.range (γ km) ∩ Set.range (γ k) = ∅ :=
    hdisj (Fin.ne_of_val_ne (by dsimp [km]; omega)) (Or.inl (by dsimp [km]; omega))
  have hdisj_k_kp : Set.range (γ k) ∩ Set.range (γ kp) = ∅ :=
    hdisj (Fin.ne_of_val_ne (by dsimp [kp]; omega)) (Or.inl rfl)
  have h_km_kp_adj : (coHole n).Adj km kp := by
    rw [coHole_adj_iff_sub]; refine ⟨Fin.ne_of_val_ne (by dsimp [km, kp]; omega), ?_, ?_⟩
    · rw [Fin.val_sub, show n - kp.val + km.val = n - 2 by dsimp [km, kp]; omega,
        Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Fin.val_sub, show n - km.val + kp.val = 2 + n by dsimp [km, kp]; omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
  have hdisj_pref_km : ∀ t : unitInterval, t ≤ t₀ → γ z0 t ∉ Set.range (γ km) := fun t htle hm ↦ by
    by_cases hk2 : k.val = 2
    · exact Set.eq_empty_iff_forall_notMem.mp
        (hdisj (u := z0) (v := km) (Fin.ne_of_val_ne (by dsimp [z0, km]; omega))
          (Or.inl (by dsimp [z0, km]; omega))) (γ z0 t) ⟨⟨t, rfl⟩, hm⟩
    · have hteq : t = t₀ := le_antisymm htle (ht₀_min (Set.mem_biUnion
        (show km ∈ I from ⟨by dsimp [km]; omega, by dsimp [km]; omega⟩) hm))
      exact Set.eq_empty_iff_forall_notMem.mp hdisj_km_k (γ z0 t₀) ⟨hteq ▸ hm, hk_hit⟩
  have hdisj_pref_kp : ∀ t : unitInterval, t ≤ t₀ → γ z0 t ∉ Set.range (γ kp) := fun t htle hm ↦ by
    by_cases hkn : k.val = n - 2
    · exact Set.eq_empty_iff_forall_notMem.mp
        (hdisj (u := kp) (v := z0) (Fin.ne_of_val_ne (by dsimp [z0, kp]; omega))
          (Or.inr ⟨by dsimp [kp]; omega, rfl⟩)) (γ z0 t) ⟨hm, ⟨t, rfl⟩⟩
    · have hteq : t = t₀ := le_antisymm htle (ht₀_min (Set.mem_biUnion
        (show kp ∈ I from ⟨by dsimp [kp]; omega, by dsimp [kp]; omega⟩) hm))
      exact Set.eq_empty_iff_forall_notMem.mp hdisj_k_kp (γ z0 t₀) ⟨hk_hit, hteq ▸ hm⟩
  let δ : Fin n → unitInterval → ℂ := fun v ↦ euclidToComplex ∘ γ v
  have hδ_cont : ∀ v, Continuous (δ v) := fun v ↦ euclidToComplex.continuous.comp (hγ v).1
  have hδ_sub : ∀ v, Set.range (δ v) ⊆ TauCeti.filledHull (Metric.sphere (0 : ℂ) 1) := fun v ↦
    range_euclidToComplex_subset_filledHull (by rw [ha0 v, norm_circleToEuclid]) (hball v)
  let pref : Set ℂ := δ z0 '' {t : unitInterval | t ≤ t₀}
  let mulT : unitInterval → unitInterval := fun u ↦
    ⟨(u : ℝ) * t₀, mul_nonneg (unitInterval.nonneg u) (unitInterval.nonneg t₀),
      (mul_le_of_le_one_left (unitInterval.nonneg t₀) (unitInterval.le_one u)).trans
        (unitInterval.le_one t₀)⟩
  have hjp₁ : JoinedIn pref (δ z0 0) (δ z0 t₀) := by
    refine ⟨⟨⟨δ z0 ∘ mulT,
      (hδ_cont z0).comp ((continuous_subtypeVal.mul continuous_const).subtype_mk _)⟩,
      congrArg (δ z0) (Subtype.ext (zero_mul (t₀ : ℝ))),
      congrArg (δ z0) (Subtype.ext (one_mul (t₀ : ℝ)))⟩, fun u ↦ ⟨mulT u, ?_, rfl⟩⟩
    exact mul_le_of_le_one_left (unitInterval.nonneg t₀) (unitInterval.le_one u)
  obtain ⟨sk, hsk⟩ := hk_hit
  have hjp : JoinedIn (pref ∪ Set.range (δ k)) (δ z0 0) (δ k 0) :=
    (hjp₁.mono Set.subset_union_left).trans
      ((joinedIn_range_unitInterval (hδ_cont k) ⟨sk, congrArg euclidToComplex hsk⟩ ⟨0, rfl⟩).mono
        Set.subset_union_right)
  obtain ⟨w, ⟨sm, hsm⟩, ⟨sp, hsp⟩⟩ :=
    (hadj km kp (Fin.ne_of_val_ne (by dsimp [km, kp]; omega))).mp h_km_kp_adj
  have hjq : JoinedIn (Set.range (δ km) ∪ Set.range (δ kp)) (δ km 0) (δ kp 0) :=
    ((joinedIn_range_unitInterval (hδ_cont km) ⟨0, rfl⟩ ⟨sm, congrArg euclidToComplex hsm⟩).mono
        Set.subset_union_left).trans
      ((joinedIn_range_unitInterval (hδ_cont kp) ⟨sp, congrArg euclidToComplex hsp⟩ ⟨0, rfl⟩).mono
        Set.subset_union_right)
  have hsep : TauCeti.CurveSeparates (Metric.sphere (0 : ℂ) 1)
      (δ z0 0) (δ k 0) (δ km 0) (δ kp 0) := by
    have hcoe : ∀ v, δ v 0 = (a v : ℂ) := fun v ↦ by
      dsimp only [δ, Function.comp_apply]; rw [ha0 v, euclidToComplex_circleToEuclid]
    simp only [hcoe]
    refine curveSeparates_sphere_of_circleSeparates
      (Circle.separates_iff.mpr (Or.inl ⟨hord z0 km k ?_, hord k kp z0 ?_⟩))
    · rw [Fin.sbtw_iff]; left
      exact ⟨Fin.lt_def.mpr (by dsimp [z0, km]; omega), Fin.lt_def.mpr (by dsimp [km]; omega)⟩
    · rw [Fin.sbtw_iff]; right; right
      exact ⟨Fin.lt_def.mpr (by dsimp [z0]; omega), Fin.lt_def.mpr (by dsimp [kp]; omega)⟩
  have hp_sub : Set.range hjp.somePath ⊆ pref ∪ Set.range (δ k) := by
    rintro _ ⟨t, rfl⟩; exact hjp.somePath_mem t
  have hq_sub : Set.range hjq.somePath ⊆ Set.range (δ km) ∪ Set.range (δ kp) := by
    rintro _ ⟨t, rfl⟩; exact hjq.somePath_mem t
  obtain ⟨z, hzp, hzq⟩ :=
    (TauCeti.isJordanCurve_sphere 0 one_pos).range_inter_nonempty_of_curveSeparates_filledHull hsep
      (hp_sub.trans (Set.union_subset ((Set.image_subset_range _ _).trans (hδ_sub z0)) (hδ_sub k)))
      (hq_sub.trans (Set.union_subset (hδ_sub km) (hδ_sub kp)))
  rcases hp_sub hzp with ⟨t, htle, htz⟩ | ⟨s, hsz⟩ <;> rcases hq_sub hzq with ⟨r, hrz⟩ | ⟨r, hrz⟩
  · exact hdisj_pref_km t htle ⟨r, euclidToComplex.injective (hrz.trans htz.symm)⟩
  · exact hdisj_pref_kp t htle ⟨r, euclidToComplex.injective (hrz.trans htz.symm)⟩
  · exact Set.eq_empty_iff_forall_notMem.mp hdisj_km_k (γ km r)
      ⟨⟨r, rfl⟩, ⟨s, euclidToComplex.injective (hsz.trans hrz.symm)⟩⟩
  · exact Set.eq_empty_iff_forall_notMem.mp hdisj_k_kp (γ k s)
      ⟨⟨s, rfl⟩, ⟨r, euclidToComplex.injective (hrz.trans hsz.symm)⟩⟩

/-- Every constrained outer-string graph avoids all induced co-holes of length `≥ 4`. -/
theorem IsConstrainedOuterString.not_hasInducedCoHole {V : Type*} [CircularOrder V]
    {G : _root_.SimpleGraph V} (hG : IsConstrainedOuterString G) : ¬ HasInducedCoHole G :=
  fun ⟨_, hn, f, hf⟩ ↦ not_isConstrainedOuterString_coHole hn
    (IsConstrainedOuterString.of_embedding hG f hf)

/-! #### Minimality of `coHole n`: the 4-segment candy-cane construction -/

private def coPath (m : ℕ) : _root_.SimpleGraph (Fin m) where
  Adj i j := i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by omega⟩

private noncomputable def candyCane (m : ℕ) (k : Fin m) (t : unitInterval) : ℝ × ℝ :=
  let B : ℝ := 2 * (m : ℝ) + 1 - (k.val : ℝ); let x : ℝ := (k.val : ℝ); let u : ℝ := (t : ℝ)
  if u ≤ 1 / 4 then (x, 4 * u * B)
  else if u ≤ 1 / 2 then (x + (4 * u - 1) * (B - x), B)
  else if u ≤ 3 / 4 then (B, B - (4 * u - 2) * (B - (x + 1)))
  else (B - (4 * u - 3) * (B - (x + 2)), x + 1)

private lemma continuous_candyCane (m : ℕ) (k : Fin m) : Continuous (candyCane m k) := by
  set B : ℝ := 2 * (m : ℝ) + 1 - (k.val : ℝ); set x : ℝ := (k.val : ℝ)
  have h1 : Continuous fun u : ℝ ↦ (x, 4 * u * B) := by fun_prop
  have h2 : Continuous fun u : ℝ ↦ (x + (4 * u - 1) * (B - x), B) := by fun_prop
  have h3 : Continuous fun u : ℝ ↦ (B, B - (4 * u - 2) * (B - (x + 1))) := by fun_prop
  have h4 : Continuous fun u : ℝ ↦ (B - (4 * u - 3) * (B - (x + 2)), x + 1) := by fun_prop
  have hc3 : Continuous fun u : ℝ ↦ if u ≤ 3 / 4 then (B, B - (4 * u - 2) * (B - (x + 1)))
      else (B - (4 * u - 3) * (B - (x + 2)), x + 1) :=
    Continuous.if_le h3 h4 continuous_id continuous_const fun u hu ↦ by subst hu; ext <;> ring
  have hc2 : Continuous fun u : ℝ ↦ if u ≤ 1 / 2 then (x + (4 * u - 1) * (B - x), B)
      else if u ≤ 3 / 4 then (B, B - (4 * u - 2) * (B - (x + 1)))
      else (B - (4 * u - 3) * (B - (x + 2)), x + 1) :=
    Continuous.if_le h2 hc3 continuous_id continuous_const fun u hu ↦ by
      subst hu; simp only [show (1 / 2 : ℝ) ≤ 3 / 4 by norm_num, ↓reduceIte]; ext <;> ring
  exact (Continuous.if_le h1 hc2 continuous_id continuous_const fun u hu ↦ by
    subst hu; simp only [show (1 / 4 : ℝ) ≤ 1 / 2 by norm_num, ↓reduceIte]; ext <;> ring).comp
    continuous_subtypeVal

private lemma candyCane_bounds (m : ℕ) (k : Fin m) (t : unitInterval) :
    let B : ℝ := 2 * (m : ℝ) + 1 - (k.val : ℝ); let x : ℝ := (k.val : ℝ); let p := candyCane m k t
    (x ≤ p.1 ∧ p.1 ≤ B ∧ 0 ≤ p.2 ∧ p.2 ≤ B) ∧
    ((p.1 = x ∧ 0 ≤ p.2 ∧ p.2 ≤ B) ∨ (x ≤ p.1 ∧ p.1 ≤ B ∧ p.2 = B) ∨
      (p.1 = B ∧ x + 1 ≤ p.2 ∧ p.2 ≤ B) ∨ (x + 2 ≤ p.1 ∧ p.1 ≤ B ∧ p.2 = x + 1)) := by
  have hk : (k.val : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast k.isLt
  have := unitInterval.nonneg t; have := unitInterval.le_one t
  dsimp only [candyCane]; split_ifs <;> first
    | exact ⟨⟨le_rfl, by linarith, by nlinarith, by nlinarith⟩,
        Or.inl ⟨rfl, by nlinarith, by nlinarith⟩⟩
    | exact ⟨⟨by nlinarith, by nlinarith, by linarith, le_rfl⟩,
        Or.inr (Or.inl ⟨by nlinarith, by nlinarith, rfl⟩)⟩
    | exact ⟨⟨by linarith, le_rfl, by nlinarith, by nlinarith⟩,
        Or.inr (Or.inr (Or.inl ⟨rfl, by nlinarith, by nlinarith⟩))⟩
    | exact ⟨⟨by nlinarith, by nlinarith, by linarith, by linarith⟩,
        Or.inr (Or.inr (Or.inr ⟨by nlinarith, by nlinarith, rfl⟩))⟩

private lemma injective_candyCane (m : ℕ) (k : Fin m) : Function.Injective (candyCane m k) := by
  have hk : (k.val : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast k.isLt
  intro s t hst
  have := unitInterval.nonneg s; have := unitInterval.le_one s
  have := unitInterval.nonneg t; have := unitInterval.le_one t
  dsimp only [candyCane] at hst
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst
  apply Subtype.ext; split_ifs at h1 h2 <;> nlinarith

private lemma isConstrainedOuterString_coPath (m : ℕ) : IsConstrainedOuterString (coPath m) := by
  refine isConstrainedOuterString_of_upperHalfPlane (candyCane m)
    (fun k ↦ ⟨continuous_candyCane m k, injective_candyCane m k⟩)
    (fun k ↦ by simp [candyCane]) (fun i j hij ↦ by
      have h0 : ∀ k : Fin m, (candyCane m k 0).1 = (k.val : ℝ) := fun k ↦ by simp [candyCane]
      dsimp only; rw [h0 i, h0 j]; exact_mod_cast hij) ?_ ?_
  · intro k t ht
    have hk : (k.val : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast k.isLt
    have ht_pos : 0 < (t : ℝ) :=
      lt_of_le_of_ne (unitInterval.nonneg t) (fun h ↦ ht (Subtype.ext h.symm))
    have _ht1 : (t : ℝ) ≤ 1 := unitInterval.le_one t
    dsimp only [candyCane]; split_ifs <;> nlinarith
  · intro i j hne
    have hpair : ∀ {a b : Fin m}, a.val < b.val → ((coPath m).Adj a b ↔
        (Set.range (candyCane m a) ∩ Set.range (candyCane m b)).Nonempty) := by
      intro a b hab
      have ha_lt : (a.val : ℝ) < (b.val : ℝ) := by exact_mod_cast hab
      have hb_lt : (b.val : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast b.isLt
      refine ⟨fun hadj ↦ ?_, fun ⟨_, ⟨s, hs⟩, ⟨t, ht⟩⟩ ↦ ?_⟩
      · have hdist : (a.val : ℝ) + 2 ≤ (b.val : ℝ) := by
          exact_mod_cast (show a.val + 2 ≤ b.val by rcases hadj with h | h <;> omega)
        set Ba : ℝ := 2 * (m : ℝ) + 1 - (a.val : ℝ); set Bb : ℝ := 2 * (m : ℝ) + 1 - (b.val : ℝ)
        have hBa_sub : 0 < Ba - ((a.val : ℝ) + 2) := by dsimp [Ba]; linarith
        have hBb_pos : 0 < Bb := by dsimp [Bb]; linarith
        let u_s : ℝ := (3 + (Ba - (b.val : ℝ)) / (Ba - ((a.val : ℝ) + 2))) / 4
        let u_t : ℝ := ((a.val : ℝ) + 1) / (4 * Bb)
        have hq0 : 0 < (Ba - (b.val : ℝ)) / (Ba - ((a.val : ℝ) + 2)) :=
          div_pos (by dsimp [Ba]; linarith) hBa_sub
        have hq1 : (Ba - (b.val : ℝ)) / (Ba - ((a.val : ℝ) + 2)) ≤ 1 :=
          (div_le_one hBa_sub).mpr (by linarith)
        have hut_le : u_t ≤ 1 / 4 := by
          dsimp [u_t]; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; dsimp [Bb]; linarith
        refine ⟨((b.val : ℝ), (a.val : ℝ) + 1),
          ⟨⟨u_s, by dsimp [u_s]; linarith, by dsimp [u_s]; linarith⟩, ?_⟩,
          ⟨⟨u_t, div_nonneg (by positivity) (by linarith), by linarith⟩, ?_⟩⟩
        · dsimp only [candyCane]
          have hgt : 3 / 4 < u_s := by dsimp [u_s]; linarith
          simp only [not_le.mpr (by linarith : (1 / 4 : ℝ) < u_s),
            not_le.mpr (by linarith : (1 / 2 : ℝ) < u_s), not_le.mpr hgt, ↓reduceIte]
          ext; · dsimp only [u_s]; change Ba - _ = _; field_simp [hBa_sub.ne']; ring
          · rfl
        · dsimp only [candyCane]; simp only [hut_le, ↓reduceIte]
          ext; · rfl
          · dsimp only [u_t]; change 4 * _ * Bb = _; field_simp [hBb_pos.ne']
      · obtain ⟨ha_box, ha_seg⟩ := candyCane_bounds m a s
        obtain ⟨hb_box, hb_seg⟩ := candyCane_bounds m b t
        rw [hs] at ha_box ha_seg; rw [ht] at hb_box hb_seg
        have hba : (a.val : ℝ) + 2 ≤ (b.val : ℝ) := by
          rcases ha_seg with h1 | h2 | h3 | h4
          · linarith [hb_box.1]
          · linarith [hb_box.2.2.2]
          · linarith [hb_box.2.1]
          · rcases hb_seg with g1 | g2 | g3 | g4 <;> linarith
        exact Or.inl (by exact_mod_cast hba)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hpair hlt
    · rw [adj_comm, Set.inter_comm]; exact hpair hgt

private lemma rotateFin_preservesCyclicOrder {n : ℕ} (c : Fin n) :
    Order.Circular.PreservesCyclicOrder (fun x : Fin n ↦ x + c) := by
  have htri : ∀ a b d : Fin n, a ≤ b → b ≤ d → btw (a + c) (b + c) (d + c) := fun a b d hab hbd ↦ by
    have h_add : ∀ w : Fin n, (w + c).val =
        if w.val + c.val < n then w.val + c.val else w.val + c.val - n := fun w ↦ by
      change (w.val + c.val) % n = _
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [Fin.btw_iff]; simp only [Fin.le_def, h_add]
    have := a.isLt; have := b.isLt; have := d.isLt; have := c.isLt
    have : a.val ≤ b.val := hab; have : b.val ≤ d.val := hbd
    split_ifs <;> omega
  intro x y z hxyz; rw [Fin.btw_iff] at hxyz
  rcases hxyz with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact htri x y z h1 h2
  · exact (htri y z x h1 h2).cyclic_right
  · exact (htri z x y h1 h2).cyclic_left

/-- Deleting any single vertex from `coHole n` (`n ≥ 4`) produces a solvable constrained
outer-string graph, establishing minimality of Sinden's co-hole obstructions. -/
theorem isConstrainedOuterString_coHole_delete {n : ℕ} (hn : 4 ≤ n) (v : Fin n) :
    @IsConstrainedOuterString {u : Fin n // u ≠ v}
      Order.Circular.instSubtypeCircularOrder ((coHole n).induce {u | u ≠ v}) := by
  let : CircularOrder {u : Fin n // u ≠ v} := Order.Circular.instSubtypeCircularOrder
  let : NeZero n := ⟨by omega⟩
  let m : ℕ := n - 1
  let inc : Fin m → Fin n := fun i ↦ ⟨i.val + 1, by omega⟩
  let fwd : Fin m → {u : Fin n // u ≠ v} := fun i ↦
    ⟨inc i + v, fun heq ↦ absurd (congrArg Fin.val (add_eq_right.mp heq)) (by dsimp [inc]; omega)⟩
  have hbij : Function.Bijective fwd := by
    refine ⟨fun i j hij ↦ Fin.ext ?_, fun u ↦ ?_⟩
    · have h := congrArg Fin.val (add_right_cancel (congrArg Subtype.val hij))
      dsimp [inc] at h; omega
    · have hne : (u.val - v).val ≠ 0 := fun h ↦ u.property (sub_eq_zero.mp (Fin.ext h))
      have hlt : (u.val - v).val < n := (u.val - v).isLt
      refine ⟨⟨(u.val - v).val - 1, by omega⟩, Subtype.ext ?_⟩
      change inc ⟨(u.val - v).val - 1, _⟩ + v = u.val
      rw [show inc ⟨(u.val - v).val - 1, by omega⟩ = u.val - v from Fin.ext (by dsimp [inc]; omega),
        sub_add_cancel]
  let e : Fin m ≃ {u : Fin n // u ≠ v} := Equiv.ofBijective fwd hbij
  have h_adj : ∀ {i j : Fin m}, ((coHole n).induce {u | u ≠ v}).Adj (e i) (e j) ↔
      (coPath m).Adj i j := fun {i j} ↦ by
    change (coHole n).Adj (inc i + v) (inc j + v) ↔ i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val
    rw [coHole_adj_iff_sub]
    have hsub : ∀ a b : Fin m, ((inc a + v) - (inc b + v)).val =
        (n - (b.val + 1) + (a.val + 1)) % n := fun a b ↦ by
      rw [add_sub_add_right_eq_sub, Fin.val_sub]
    have hne : inc i + v ≠ inc j + v ↔ i.val ≠ j.val :=
      ⟨fun h heq ↦ h (congrArg (· + v) (Fin.ext (by dsimp [inc]; omega))), fun h heq ↦ h (by
        have h1 := congrArg Fin.val (add_right_cancel heq); dsimp [inc] at h1; omega)⟩
    have hdiff : ∀ a b : Fin m,
        (n - (b.val + 1) + (a.val + 1)) % n = 1 ↔ a.val = b.val + 1 := fun a b ↦ by
      have := a.isLt; have := b.isLt
      by_cases hle : b.val ≤ a.val
      · rw [show n - (b.val + 1) + (a.val + 1) = (a.val - b.val) + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
    simp only [hsub i j, hsub j i, hne, ne_eq, hdiff i j, hdiff j i]; omega
  let iso : coPath m ≃g (coHole n).induce {u | u ≠ v} := ⟨e, h_adj⟩
  have hmono_inc : StrictMono inc := fun _ _ h ↦ Fin.lt_def.mpr (Nat.succ_lt_succ h)
  have hcyc : Order.Circular.PreservesCyclicOrder iso := fun _ _ _ h ↦
    rotateFin_preservesCyclicOrder v
      (Order.Circular.strictMono_preservesCyclicOrder_fin hmono_inc h)
  exact (IsConstrainedOuterString.of_circleOrderIso iso hcyc).mp (isConstrainedOuterString_coPath m)

/-- **Sinden's Obstruction Theorem (full form)**: for every `n ≥ 4`, `coHole n` is a minimal
outer-string obstruction (`IsOuterStringObstruction`). -/
theorem isOuterStringObstruction_coHole {n : ℕ} (hn : 4 ≤ n) :
    IsOuterStringObstruction (coHole n) :=
  ⟨not_isConstrainedOuterString_coHole hn, isConstrainedOuterString_coHole_delete hn⟩

end CoHolesAndSinden

/-! ### 5. Boundary cases -/

section BoundaryCases

/-- Every edgeless graph `⊥` on `Fin n` is a constrained outer-string graph. -/
theorem isConstrainedOuterString_bot_fin (n : ℕ) :
    IsConstrainedOuterString (⊥ : _root_.SimpleGraph (Fin n)) := by
  refine isConstrainedOuterString_of_upperHalfPlane (fun k t ↦ ((k.val : ℝ), (t : ℝ)))
    (fun _ ↦ ⟨continuous_const.prodMk continuous_subtypeVal,
      fun _ _ h ↦ Subtype.ext (congrArg Prod.snd h)⟩)
    (fun _ ↦ rfl) (fun _ _ h ↦ by dsimp only; exact_mod_cast h)
    (fun _ t ht ↦ lt_of_le_of_ne (unitInterval.nonneg t) (fun h ↦ ht (Subtype.ext h.symm)))
    (fun u v hne ↦ ⟨fun h ↦ h.elim, fun ⟨_, ⟨_, hs⟩, ⟨_, ht⟩⟩ ↦ ?_⟩)
  have hf : (u.val : ℝ) = (v.val : ℝ) := congrArg Prod.fst (hs.trans ht.symm)
  exact (hne (Fin.ext (by exact_mod_cast hf))).elim

/-- `coHole 3` (`= ⊥`) admits a constrained outer-string representation. -/
theorem isConstrainedOuterString_coHole_three : IsConstrainedOuterString (coHole 3) := by
  rw [coHole_three_eq_bot]; exact isConstrainedOuterString_bot_fin 3

/-- `coHole 4` does not admit a constrained outer-string representation. -/
theorem not_isConstrainedOuterString_coHole_four : ¬ IsConstrainedOuterString (coHole 4) :=
  not_isConstrainedOuterString_coHole le_rfl

/-- `coHole 4` contains an alternating-edge obstruction. -/
theorem hasAlternatingEdgeObstruction_coHole_four :
    HasAlternatingEdgeObstruction (coHole 4) :=
  hasAlternatingEdgeObstruction_iff_isCyclicIndContained_coHole_four.mpr
    (IsCyclicIndContained.refl (coHole 4))

/-- `coHole 3` does not contain an alternating-edge obstruction. -/
theorem not_hasAlternatingEdgeObstruction_coHole_three :
    ¬ HasAlternatingEdgeObstruction (coHole 3) :=
  IsConstrainedOuterString.not_hasAlternatingEdgeObstruction isConstrainedOuterString_coHole_three

/-- `coHole 3` does not contain any induced co-hole of length `≥ 4`. -/
theorem not_hasInducedCoHole_coHole_three : ¬ HasInducedCoHole (coHole 3) :=
  IsConstrainedOuterString.not_hasInducedCoHole isConstrainedOuterString_coHole_three

/-- `coHole 4` is a minimal outer-string obstruction. -/
theorem isOuterStringObstruction_coHole_four : IsOuterStringObstruction (coHole 4) :=
  isOuterStringObstruction_coHole le_rfl

/-- `coHole 3` is not an outer-string obstruction. -/
theorem not_isOuterStringObstruction_coHole_three : ¬ IsOuterStringObstruction (coHole 3) :=
  fun h ↦ h.1 isConstrainedOuterString_coHole_three

end BoundaryCases

end SimpleGraph

end PaperLib
