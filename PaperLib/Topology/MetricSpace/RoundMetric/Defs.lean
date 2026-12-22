module

public import PaperLib.Topology.MetricSpace.MengerConvex
public import Mathlib.Analysis.Convex.StrictConvexSpace
public import Mathlib.Topology.Metrizable.Basic

import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.Metrizable.Uniformity

/-!
# Round and Sleek Metric Spaces, Metric Convexity Subsets, and Linear Convexity Mixins

Foundational definitions, isometric and homeomorphic invariance, and canonical instances for:
1. **Round and sleek metrics and metrizable spaces**: `Metric.IsRoundMetricSpace`,
   `Metric.IsSleekMetricSpace`, `TopologicalSpace.IsRoundSpace`, and
   `TopologicalSpace.IsSleekSpace`.
2. **Metrically and externally convex subsets and segments** (built directly on
   `Metric.IsMengerConvex` and `Metric.IsExternallyConvex` from
   `PaperLib.Topology.MetricSpace.MengerConvex`): `Metric.IsMetricallyConvexSet`,
   `Metric.IsExternallyConvexSet`, `Metric.openMetricSegment`, and `Metric.externalSegment`.
3. **Linear metric convexity mixins**: `Metric.IsStrictlyConvexLinearMetric`,
   `Metric.IsBallConvexLinearMetric`, and `Metric.IsStrictlyBallConvexLinearMetric`.

## Main declarations

- `Metric.IsRoundMetricSpace`, `Metric.closure_ball_eq_closedBall`, `Metric.IsSleekMetricSpace`,
  `Metric.interior_closedBall_eq_ball`, `Metric.isRoundMetricSpace_iff_of_isometryEquiv`,
  `Metric.isSleekMetricSpace_iff_of_isometryEquiv`, `Metric.instIsRoundMetricSpaceOfNormedSpace`,
  `Metric.instIsSleekMetricSpaceOfNormedSpace`.
- `TopologicalSpace.IsRoundSpace`, `TopologicalSpace.IsSleekSpace`,
  `TopologicalSpace.instIsRoundSpaceOfIsRoundMetricSpace`,
  `TopologicalSpace.instIsSleekSpaceOfIsSleekMetricSpace`,
  `TopologicalSpace.isRoundSpace_iff_of_homeomorph`,
  `TopologicalSpace.isSleekSpace_iff_of_homeomorph`.
- `Metric.IsMetricallyConvexSet`, `Metric.IsExternallyConvexSet`, `Metric.openMetricSegment`,
  `Metric.externalSegment`, `Metric.openMetricSegment_comm`, `Metric.externalSegment_comm`,
  `Metric.nonempty_openMetricSegment`, `Metric.nonempty_externalSegment`.
- `Metric.IsStrictlyConvexLinearMetric`, `Metric.IsBallConvexLinearMetric`,
  `Metric.IsStrictlyBallConvexLinearMetric`,
  `Metric.IsStrictlyBallConvexLinearMetric.toIsBallConvexLinearMetric`,
  `Metric.instIsStrictlyConvexLinearMetricOfStrictConvexSpace`,
  `Metric.instIsStrictlyBallConvexLinearMetricOfStrictConvexSpace`.

## References

* Jitender Singh, T. D. Narang, *Round and sleek subspaces of linear metric spaces and metric
  spaces*, arXiv:2209.03101 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set

/-! ### 1. Round and Sleek Metrics and Metrizable Spaces -/

namespace Metric

/-- A pseudometric space $X$ is *round* if $\overline{B(x, r)} = \overline{B}[x, r]$ for every
$x \in X$ and $r > 0$. -/
class IsRoundMetricSpace (X : Type*) [PseudoMetricSpace X] : Prop where
  /-- The closure of every open ball of positive radius equals the closed ball. -/
  closure_ball_eq_closedBall : ∀ (x : X) ⦃r : ℝ⦄, 0 < r → closure (ball x r) = closedBall x r

/-- A pseudometric space $X$ is *sleek* if $\mathrm{int}(\overline{B}[x, r]) = B(x, r)$ for every
$x \in X$ and $r > 0$. -/
class IsSleekMetricSpace (X : Type*) [PseudoMetricSpace X] : Prop where
  /-- The interior of every closed ball of positive radius equals the open ball. -/
  interior_closedBall_eq_ball : ∀ (x : X) ⦃r : ℝ⦄, 0 < r → interior (closedBall x r) = ball x r

section RoundSleekMetricBasic

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

theorem isRoundMetricSpace_iff :
    IsRoundMetricSpace X ↔ ∀ (x : X) ⦃r : ℝ⦄, 0 < r → closure (ball x r) = closedBall x r :=
  ⟨fun h ↦ h.closure_ball_eq_closedBall, fun h ↦ ⟨h⟩⟩

/-- In a round pseudometric space, $\overline{B(x, r)} = \overline{B}[x, r]$ for $r > 0$. -/
theorem closure_ball_eq_closedBall [IsRoundMetricSpace X] (x : X) {r : ℝ} (hr : 0 < r) :
    closure (ball x r) = closedBall x r :=
  IsRoundMetricSpace.closure_ball_eq_closedBall x hr

theorem isSleekMetricSpace_iff :
    IsSleekMetricSpace X ↔ ∀ (x : X) ⦃r : ℝ⦄, 0 < r → interior (closedBall x r) = ball x r :=
  ⟨fun h ↦ h.interior_closedBall_eq_ball, fun h ↦ ⟨h⟩⟩

/-- In a sleek pseudometric space, $\mathrm{int}(\overline{B}[x, r]) = B(x, r)$ for $r > 0$. -/
theorem interior_closedBall_eq_ball [IsSleekMetricSpace X] (x : X) {r : ℝ} (hr : 0 < r) :
    interior (closedBall x r) = ball x r :=
  IsSleekMetricSpace.interior_closedBall_eq_ball x hr

private lemma isRoundMetricSpace_of_isometryEquiv [IsRoundMetricSpace X] (e : X ≃ᵢ Y) :
    IsRoundMetricSpace Y where
  closure_ball_eq_closedBall y r hr := by
    rw [← e.apply_symm_apply y, ← e.image_ball, ← IsometryEquiv.coe_toHomeomorph,
      ← e.toHomeomorph.image_closure, closure_ball_eq_closedBall (e.symm y) hr,
      IsometryEquiv.coe_toHomeomorph, e.image_closedBall]

/-- Isometric equivalences preserve `Metric.IsRoundMetricSpace`. -/
theorem isRoundMetricSpace_iff_of_isometryEquiv (e : X ≃ᵢ Y) :
    IsRoundMetricSpace X ↔ IsRoundMetricSpace Y :=
  ⟨fun _ ↦ isRoundMetricSpace_of_isometryEquiv e,
    fun _ ↦ isRoundMetricSpace_of_isometryEquiv e.symm⟩

private lemma isSleekMetricSpace_of_isometryEquiv [IsSleekMetricSpace X] (e : X ≃ᵢ Y) :
    IsSleekMetricSpace Y where
  interior_closedBall_eq_ball y r hr := by
    rw [← e.apply_symm_apply y, ← e.image_closedBall, ← IsometryEquiv.coe_toHomeomorph,
      ← e.toHomeomorph.image_interior, interior_closedBall_eq_ball (e.symm y) hr,
      IsometryEquiv.coe_toHomeomorph, e.image_ball]

/-- Isometric equivalences preserve `Metric.IsSleekMetricSpace`. -/
theorem isSleekMetricSpace_iff_of_isometryEquiv (e : X ≃ᵢ Y) :
    IsSleekMetricSpace X ↔ IsSleekMetricSpace Y :=
  ⟨fun _ ↦ isSleekMetricSpace_of_isometryEquiv e,
    fun _ ↦ isSleekMetricSpace_of_isometryEquiv e.symm⟩

/-- Every subsingleton pseudometric space is round. -/
instance (priority := 100) instIsRoundMetricSpaceOfSubsingleton [Subsingleton X] :
    IsRoundMetricSpace X := ⟨fun x r hr ↦ by
  rw [eq_univ_of_forall (s := ball x r) fun y ↦ Subsingleton.elim y x ▸ mem_ball_self hr,
    eq_univ_of_forall (s := closedBall x r) fun y ↦
      Subsingleton.elim y x ▸ mem_closedBall_self hr.le, closure_univ]⟩

/-- Every subsingleton pseudometric space is sleek. -/
instance (priority := 100) instIsSleekMetricSpaceOfSubsingleton [Subsingleton X] :
    IsSleekMetricSpace X := ⟨fun x r hr ↦ by
  rw [eq_univ_of_forall (s := ball x r) fun y ↦ Subsingleton.elim y x ▸ mem_ball_self hr,
    eq_univ_of_forall (s := closedBall x r) fun y ↦
      Subsingleton.elim y x ▸ mem_closedBall_self hr.le, interior_univ]⟩

end RoundSleekMetricBasic

/-- Every real seminormed space is a round pseudometric space. -/
instance (priority := 100) instIsRoundMetricSpaceOfNormedSpace
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] : IsRoundMetricSpace E :=
  ⟨fun x _ hr ↦ closure_ball x hr.ne'⟩

/-- Every real seminormed space is a sleek pseudometric space. -/
instance (priority := 100) instIsSleekMetricSpaceOfNormedSpace
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] : IsSleekMetricSpace E :=
  ⟨fun x _ hr ↦ interior_closedBall x hr.ne'⟩

end Metric

namespace TopologicalSpace

/-- A topological space $X$ is a *round space* if its topology is induced by a round metric. -/
class IsRoundSpace (X : Type*) [t : TopologicalSpace X] : Prop where
  /-- Existence of a compatible metric on $X$ satisfying `Metric.IsRoundMetricSpace`. -/
  exists_round_metric : ∃ m : MetricSpace X,
    m.toUniformSpace.toTopologicalSpace = t ∧ @Metric.IsRoundMetricSpace X m.toPseudoMetricSpace

/-- A topological space $X$ is a *sleek space* if its topology is induced by a sleek metric. -/
class IsSleekSpace (X : Type*) [t : TopologicalSpace X] : Prop where
  /-- Existence of a compatible metric on $X$ satisfying `Metric.IsSleekMetricSpace`. -/
  exists_sleek_metric : ∃ m : MetricSpace X,
    m.toUniformSpace.toTopologicalSpace = t ∧ @Metric.IsSleekMetricSpace X m.toPseudoMetricSpace

theorem isRoundSpace_iff {X : Type*} [t : TopologicalSpace X] :
    IsRoundSpace X ↔ ∃ m : MetricSpace X, m.toUniformSpace.toTopologicalSpace = t ∧
      @Metric.IsRoundMetricSpace X m.toPseudoMetricSpace :=
  ⟨fun h ↦ h.exists_round_metric, fun h ↦ ⟨h⟩⟩

theorem isSleekSpace_iff {X : Type*} [t : TopologicalSpace X] :
    IsSleekSpace X ↔ ∃ m : MetricSpace X, m.toUniformSpace.toTopologicalSpace = t ∧
      @Metric.IsSleekMetricSpace X m.toPseudoMetricSpace :=
  ⟨fun h ↦ h.exists_sleek_metric, fun h ↦ ⟨h⟩⟩

/-- Every round metric space is a round topological space. -/
instance (priority := 100) instIsRoundSpaceOfIsRoundMetricSpace
    {X : Type*} [m : MetricSpace X] [h : Metric.IsRoundMetricSpace X] : IsRoundSpace X :=
  ⟨⟨m, rfl, h⟩⟩

/-- Every sleek metric space is a sleek topological space. -/
instance (priority := 100) instIsSleekSpaceOfIsSleekMetricSpace
    {X : Type*} [m : MetricSpace X] [h : Metric.IsSleekMetricSpace X] : IsSleekSpace X :=
  ⟨⟨m, rfl, h⟩⟩

/-- Every round topological space is metrizable. -/
instance (priority := 100) IsRoundSpace.metrizableSpace
    {X : Type*} [t : TopologicalSpace X] [h : IsRoundSpace X] : MetrizableSpace X := by
  obtain ⟨m, rfl, -⟩ := h.exists_round_metric; let _ : MetricSpace X := m
  exact UniformSpace.metrizableSpace

/-- Every sleek topological space is metrizable. -/
instance (priority := 100) IsSleekSpace.metrizableSpace
    {X : Type*} [t : TopologicalSpace X] [h : IsSleekSpace X] : MetrizableSpace X := by
  obtain ⟨m, rfl, -⟩ := h.exists_sleek_metric; let _ : MetricSpace X := m
  exact UniformSpace.metrizableSpace

private lemma isRoundSpace_of_homeomorph {X Y : Type*} [tX : TopologicalSpace X]
    [tY : TopologicalSpace Y] [hY : IsRoundSpace Y] (e : X ≃ₜ Y) : IsRoundSpace X := by
  obtain ⟨mY, rfl, hRoundY⟩ := hY.exists_round_metric; let _ : MetricSpace Y := mY
  let mX : MetricSpace X := MetricSpace.induced e e.injective mY
  have hmX : mX.toUniformSpace.toTopologicalSpace = tX :=
    mY.toUniformSpace.toTopologicalSpace_comap.trans e.isInducing.eq_induced.symm
  let _ : MetricSpace X := mX
  exact ⟨⟨mX, hmX, (Metric.isRoundMetricSpace_iff_of_isometryEquiv
    ({ e.toEquiv with isometry_toFun := fun _ _ ↦ rfl } : X ≃ᵢ Y)).mpr hRoundY⟩⟩

/-- Homeomorphisms preserve `TopologicalSpace.IsRoundSpace`. -/
theorem isRoundSpace_iff_of_homeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) : IsRoundSpace X ↔ IsRoundSpace Y :=
  ⟨fun _ ↦ isRoundSpace_of_homeomorph e.symm, fun _ ↦ isRoundSpace_of_homeomorph e⟩

private lemma isSleekSpace_of_homeomorph {X Y : Type*} [tX : TopologicalSpace X]
    [tY : TopologicalSpace Y] [hY : IsSleekSpace Y] (e : X ≃ₜ Y) : IsSleekSpace X := by
  obtain ⟨mY, rfl, hSleekY⟩ := hY.exists_sleek_metric; let _ : MetricSpace Y := mY
  let mX : MetricSpace X := MetricSpace.induced e e.injective mY
  have hmX : mX.toUniformSpace.toTopologicalSpace = tX :=
    mY.toUniformSpace.toTopologicalSpace_comap.trans e.isInducing.eq_induced.symm
  let _ : MetricSpace X := mX
  exact ⟨⟨mX, hmX, (Metric.isSleekMetricSpace_iff_of_isometryEquiv
    ({ e.toEquiv with isometry_toFun := fun _ _ ↦ rfl } : X ≃ᵢ Y)).mpr hSleekY⟩⟩

/-- Homeomorphisms preserve `TopologicalSpace.IsSleekSpace`. -/
theorem isSleekSpace_iff_of_homeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) : IsSleekSpace X ↔ IsSleekSpace Y :=
  ⟨fun _ ↦ isSleekSpace_of_homeomorph e.symm, fun _ ↦ isSleekSpace_of_homeomorph e⟩

end TopologicalSpace

/-! ### 2. Metrically Convex Subsets, Externally Convex Subsets, and Metric Segments -/

namespace Metric

section MetricConvexityBasic

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- A subset $C \subseteq X$ is *metrically convex* in $X$ if $C$ is Menger-convex in the induced
pseudometric and contains every ambient point $z \in X$ satisfying
$\mathrm{dist}(x, z) + \mathrm{dist}(z, y) = \mathrm{dist}(x, y)$ for distinct $x, y \in C$. -/
def IsMetricallyConvexSet (C : Set X) : Prop :=
  IsMengerConvex C ∧
    ∀ ⦃x : X⦄, x ∈ C → ∀ ⦃y : X⦄, y ∈ C → x ≠ y → ∀ ⦃z : X⦄, dist x z + dist z y = dist x y → z ∈ C

theorem isMetricallyConvexSet_def (C : Set X) :
    IsMetricallyConvexSet C = (IsMengerConvex C ∧ ∀ ⦃x : X⦄, x ∈ C → ∀ ⦃y : X⦄, y ∈ C →
      x ≠ y → ∀ ⦃z : X⦄, dist x z + dist z y = dist x y → z ∈ C) := rfl

@[simp, grind =]
theorem isMetricallyConvexSet_iff {C : Set X} :
    IsMetricallyConvexSet C ↔ IsMengerConvex C ∧ ∀ ⦃x : X⦄, x ∈ C → ∀ ⦃y : X⦄, y ∈ C →
      x ≠ y → ∀ ⦃z : X⦄, dist x z + dist z y = dist x y → z ∈ C := Iff.rfl

/-- A subset $C \subseteq X$ is *externally convex* in $X$ if $C$ is externally convex in the
induced pseudometric and contains every ambient point $z \in X$ satisfying
$\mathrm{dist}(x, y) + \mathrm{dist}(y, z) = \mathrm{dist}(x, z)$ for distinct $x, y \in C$. -/
def IsExternallyConvexSet (C : Set X) : Prop :=
  IsExternallyConvex C ∧
    ∀ ⦃x : X⦄, x ∈ C → ∀ ⦃y : X⦄, y ∈ C → x ≠ y → ∀ ⦃z : X⦄, dist x y + dist y z = dist x z → z ∈ C

theorem isExternallyConvexSet_def (C : Set X) :
    IsExternallyConvexSet C = (IsExternallyConvex C ∧ ∀ ⦃x : X⦄, x ∈ C → ∀ ⦃y : X⦄, y ∈ C →
      x ≠ y → ∀ ⦃z : X⦄, dist x y + dist y z = dist x z → z ∈ C) := rfl

@[simp, grind =]
theorem isExternallyConvexSet_iff {C : Set X} :
    IsExternallyConvexSet C ↔ IsExternallyConvex C ∧ ∀ ⦃x : X⦄, x ∈ C → ∀ ⦃y : X⦄, y ∈ C →
      x ≠ y → ∀ ⦃z : X⦄, dist x y + dist y z = dist x z → z ∈ C := Iff.rfl

/-- The open metric segment $S(x, y) = \{z \in X \setminus \{x, y\} \mid
\mathrm{dist}(x, z) + \mathrm{dist}(z, y) = \mathrm{dist}(x, y)\}$ strictly between $x$ and $y$. -/
def openMetricSegment (x y : X) : Set X :=
  {z : X | z ≠ x ∧ z ≠ y ∧ dist x z + dist z y = dist x y}

theorem openMetricSegment_def (x y : X) :
    openMetricSegment x y = {z : X | z ≠ x ∧ z ≠ y ∧ dist x z + dist z y = dist x y} := rfl

@[simp, grind =]
theorem mem_openMetricSegment_iff {x y z : X} :
    z ∈ openMetricSegment x y ↔ z ≠ x ∧ z ≠ y ∧ dist x z + dist z y = dist x y := Iff.rfl

/-- Symmetry $S(x, y) = S(y, x)$ of `Metric.openMetricSegment`. -/
theorem openMetricSegment_comm (x y : X) : openMetricSegment x y = openMetricSegment y x := by
  ext z
  simp only [mem_openMetricSegment_iff, dist_comm x z, dist_comm z y, dist_comm x y, add_comm]
  tauto

/-- Isometric equivalences preserve membership in `Metric.openMetricSegment`. -/
theorem mem_openMetricSegment_iff_of_isometryEquiv (e : X ≃ᵢ Y) {x y z : X} :
    e z ∈ openMetricSegment (e x) (e y) ↔ z ∈ openMetricSegment x y := by
  simp only [mem_openMetricSegment_iff, e.injective.ne_iff, e.dist_eq]

/-- Image of `Metric.openMetricSegment` under an isometric equivalence. -/
@[simp]
theorem image_openMetricSegment_of_isometryEquiv (e : X ≃ᵢ Y) (x y : X) :
    e '' openMetricSegment x y = openMetricSegment (e x) (e y) := by
  ext z
  refine ⟨by rintro ⟨w, hw, rfl⟩; exact (mem_openMetricSegment_iff_of_isometryEquiv e).mpr hw,
    fun hz ↦ ⟨e.symm z, ?_, e.apply_symm_apply z⟩⟩
  rwa [← mem_openMetricSegment_iff_of_isometryEquiv e, e.apply_symm_apply]

/-- The external metric segment $S_c(x, y)$ consisting of all points $z \in X \setminus \{x, y\}$
lying strictly beyond $y$ from $x$ or strictly beyond $x$ from $y$. -/
def externalSegment (x y : X) : Set X :=
  {z : X | z ≠ x ∧ z ≠ y ∧ dist x y + dist y z = dist x z} ∪
    {z' : X | z' ≠ x ∧ z' ≠ y ∧ dist y x + dist x z' = dist y z'}

theorem externalSegment_def (x y : X) :
    externalSegment x y = {z : X | z ≠ x ∧ z ≠ y ∧ dist x y + dist y z = dist x z} ∪
      {z' : X | z' ≠ x ∧ z' ≠ y ∧ dist y x + dist x z' = dist y z'} := rfl

@[simp, grind =]
theorem mem_externalSegment_iff {x y z : X} :
    z ∈ externalSegment x y ↔ (z ≠ x ∧ z ≠ y ∧ dist x y + dist y z = dist x z) ∨
      (z ≠ x ∧ z ≠ y ∧ dist y x + dist x z = dist y z) := Iff.rfl

/-- Symmetry $S_c(x, y) = S_c(y, x)$ of `Metric.externalSegment`. -/
theorem externalSegment_comm (x y : X) : externalSegment x y = externalSegment y x := by
  ext z; simp only [mem_externalSegment_iff]; tauto

/-- Isometric equivalences preserve membership in `Metric.externalSegment`. -/
theorem mem_externalSegment_iff_of_isometryEquiv (e : X ≃ᵢ Y) {x y z : X} :
    e z ∈ externalSegment (e x) (e y) ↔ z ∈ externalSegment x y := by
  simp only [mem_externalSegment_iff, e.injective.ne_iff, e.dist_eq]

/-- Image of `Metric.externalSegment` under an isometric equivalence. -/
@[simp]
theorem image_externalSegment_of_isometryEquiv (e : X ≃ᵢ Y) (x y : X) :
    e '' externalSegment x y = externalSegment (e x) (e y) := by
  ext z
  refine ⟨by rintro ⟨w, hw, rfl⟩; exact (mem_externalSegment_iff_of_isometryEquiv e).mpr hw,
    fun hz ↦ ⟨e.symm z, ?_, e.apply_symm_apply z⟩⟩
  rwa [← mem_externalSegment_iff_of_isometryEquiv e, e.apply_symm_apply]

/-- In a Menger-convex pseudometric space, `Metric.openMetricSegment x y` is nonempty
whenever $x \neq y$. -/
theorem nonempty_openMetricSegment [IsMengerConvex X] {x y : X} (hxy : x ≠ y) :
    (openMetricSegment x y).Nonempty := IsMengerConvex.exists_strict_between hxy

/-- In an externally convex pseudometric space, `Metric.externalSegment x y` is nonempty
whenever $x \neq y$. -/
theorem nonempty_externalSegment [IsExternallyConvex X] {x y : X} (hxy : x ≠ y) :
    (externalSegment x y).Nonempty :=
  let ⟨z, hzx, hzy, hdist⟩ := IsExternallyConvex.exists_external hxy
  ⟨z, Or.inl ⟨hzx, hzy, hdist⟩⟩

end MetricConvexityBasic

/-- In a metric space, the open metric segment from a point to itself is empty. -/
@[simp]
theorem openMetricSegment_self {X : Type*} [MetricSpace X] (x : X) :
    openMetricSegment x x = ∅ := by
  ext z; simp only [mem_openMetricSegment_iff, dist_self, mem_empty_iff_false, iff_false, not_and]
  intro hzx _ hsum
  have h1 : 0 ≤ dist x z := dist_nonneg
  have h2 : 0 ≤ dist z x := dist_nonneg
  exact hzx (dist_eq_zero.mp (by linarith)).symm

/-! ### 3. Linear Metric Convexity Mixins -/

/-- A linear pseudometric space $X$ is *strictly convex* if for every $r > 0$ and distinct
$x, y \in \overline{B}[0, r]$, their midpoint $\frac{1}{2}(x + y)$ lies in $B(0, r)$. -/
class IsStrictlyConvexLinearMetric (X : Type*) [PseudoMetricSpace X] [AddZeroClass X]
    [SMul ℝ X] : Prop where
  /-- Distinct points in $\overline{B}[0, r]$ have midpoint in $B(0, r)$. -/
  midpoint_mem_ball : ∀ ⦃r : ℝ⦄, 0 < r → ∀ ⦃x y : X⦄,
    x ∈ closedBall (0 : X) r → y ∈ closedBall (0 : X) r → x ≠ y →
      (2⁻¹ : ℝ) • (x + y) ∈ ball (0 : X) r

/-- A linear pseudometric space $X$ is *ball convex* if for every $r > 0$ and
$x, y \in \overline{B}[0, r]$, their midpoint $\frac{1}{2}(x + y)$ lies in $\overline{B}[0, r]$. -/
class IsBallConvexLinearMetric (X : Type*) [PseudoMetricSpace X] [AddZeroClass X]
    [SMul ℝ X] : Prop where
  /-- Points in $\overline{B}[0, r]$ have midpoint in $\overline{B}[0, r]$. -/
  midpoint_mem_closedBall : ∀ ⦃r : ℝ⦄, 0 < r → ∀ ⦃x y : X⦄,
    x ∈ closedBall (0 : X) r → y ∈ closedBall (0 : X) r →
      (2⁻¹ : ℝ) • (x + y) ∈ closedBall (0 : X) r

/-- A linear pseudometric space $X$ is *strictly ball convex* if for every $r > 0$, distinct
$x, y \in \overline{B}[0, r]$, and $t \in (0, 1)$, $(1 - t)x + ty \in
\mathrm{int}(\overline{B}[0, r])$. -/
class IsStrictlyBallConvexLinearMetric (X : Type*) [PseudoMetricSpace X] [AddZeroClass X]
    [SMul ℝ X] : Prop where
  /-- Strict convex combinations of distinct points in $\overline{B}[0, r]$ lie in
  $\mathrm{int}(\overline{B}[0, r])$. -/
  combo_mem_interior_closedBall : ∀ ⦃r : ℝ⦄, 0 < r → ∀ ⦃x y : X⦄,
    x ∈ closedBall (0 : X) r → y ∈ closedBall (0 : X) r → x ≠ y → ∀ ⦃t : ℝ⦄, t ∈ Ioo (0 : ℝ) 1 →
      ((1 - t) • x + t • y) ∈ interior (closedBall (0 : X) r)

section LinearMetricConvexityBasic

variable {X : Type*} [PseudoMetricSpace X] [AddZeroClass X] [SMul ℝ X]

theorem isStrictlyConvexLinearMetric_iff :
    IsStrictlyConvexLinearMetric X ↔ ∀ ⦃r : ℝ⦄, 0 < r → ∀ ⦃x y : X⦄,
      x ∈ closedBall (0 : X) r → y ∈ closedBall (0 : X) r → x ≠ y →
        (2⁻¹ : ℝ) • (x + y) ∈ ball (0 : X) r :=
  ⟨fun h ↦ h.midpoint_mem_ball, fun h ↦ ⟨h⟩⟩

theorem isBallConvexLinearMetric_iff :
    IsBallConvexLinearMetric X ↔ ∀ ⦃r : ℝ⦄, 0 < r → ∀ ⦃x y : X⦄,
      x ∈ closedBall (0 : X) r → y ∈ closedBall (0 : X) r →
        (2⁻¹ : ℝ) • (x + y) ∈ closedBall (0 : X) r :=
  ⟨fun h ↦ h.midpoint_mem_closedBall, fun h ↦ ⟨h⟩⟩

theorem isStrictlyBallConvexLinearMetric_iff :
    IsStrictlyBallConvexLinearMetric X ↔ ∀ ⦃r : ℝ⦄, 0 < r → ∀ ⦃x y : X⦄,
      x ∈ closedBall (0 : X) r → y ∈ closedBall (0 : X) r → x ≠ y →
        ∀ ⦃t : ℝ⦄, t ∈ Ioo (0 : ℝ) 1 →
          ((1 - t) • x + t • y) ∈ interior (closedBall (0 : X) r) :=
  ⟨fun h ↦ h.combo_mem_interior_closedBall, fun h ↦ ⟨h⟩⟩

end LinearMetricConvexityBasic

/-- Every strictly ball convex real module pseudometric space is ball convex. -/
instance (priority := 100) IsStrictlyBallConvexLinearMetric.toIsBallConvexLinearMetric
    {X : Type*} [PseudoMetricSpace X] [AddCommMonoid X] [Module ℝ X]
    [IsStrictlyBallConvexLinearMetric X] : IsBallConvexLinearMetric X where
  midpoint_mem_closedBall _ hr x y hx hy := by
    by_cases hxy : x = y
    · subst hxy
      have h2 : (2⁻¹ : ℝ) • (x + x) = x := by rw [← two_smul ℝ x, smul_smul]; norm_num
      rwa [h2]
    · have hmem := IsStrictlyBallConvexLinearMetric.combo_mem_interior_closedBall hr hx hy hxy
        (show (2⁻¹ : ℝ) ∈ Ioo (0 : ℝ) 1 by norm_num)
      rw [show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num, ← smul_add] at hmem
      exact interior_subset hmem

/-- Every real seminormed space is ball convex. -/
instance (priority := 100) instIsBallConvexLinearMetricOfNormedSpace
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] : IsBallConvexLinearMetric E where
  midpoint_mem_closedBall r _ _ _ hx hy := by
    rw [smul_add]
    exact convex_closedBall (0 : E) r hx hy (by positivity) (by positivity) (by norm_num)

/-- Every strictly convex real normed space satisfies `Metric.IsStrictlyConvexLinearMetric`. -/
instance (priority := 100) instIsStrictlyConvexLinearMetricOfStrictConvexSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [StrictConvexSpace ℝ E] :
    IsStrictlyConvexLinearMetric E where
  midpoint_mem_ball _ _ _ _ hx hy hxy := by
    rw [smul_add]; exact combo_mem_ball_of_ne hx hy hxy (by norm_num) (by norm_num) (by norm_num)

/-- Every strictly convex real normed space satisfies `Metric.IsStrictlyBallConvexLinearMetric`. -/
instance (priority := 100) instIsStrictlyBallConvexLinearMetricOfStrictConvexSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [StrictConvexSpace ℝ E] :
    IsStrictlyBallConvexLinearMetric E where
  combo_mem_interior_closedBall _ _ _ _ hx hy hxy _ ht :=
    ball_subset_interior_closedBall
      (combo_mem_ball_of_ne hx hy hxy (sub_pos.mpr ht.2) ht.1 (sub_add_cancel 1 _))

end Metric
