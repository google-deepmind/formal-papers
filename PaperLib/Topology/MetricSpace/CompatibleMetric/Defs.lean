module

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.Topology.Instances.Int
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.Metrizable.Uniformity

import Mathlib.Analysis.Real.Cardinality
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Spaces of Compatible Metrics, Rigidity Predicates, and the Supremum Extended Metric

This module develops basic metric rigidity and discreteness predicates
(`PaperLib.Metric.IsStronglyRigid`, `PaperLib.Metric.IsRigid`,
`PaperLib.Metric.IsUniformlyDiscreteDist`), the space `PaperLib.TopologicalSpace.CompatibleMetric X`
of metrics generating a given topology on `X`, its extended metric space structure via the
supremum extended distance `PaperLib.TopologicalSpace.CompatibleMetric.supEDist`, canonical subsets
(`rangeSubset`, `stronglyRigidSet`, `rigidSet`, `qLinearIndepSet`, `properSet`), completeness,
properness, diameter, scaling, subspace restriction, embedding pullbacks, discrete constructors,
and concrete witnesses on `Bool`, `ℤ`, and `ℝ`.

## Main declarations

- `PaperLib.Metric.IsStronglyRigid`, `PaperLib.Metric.isStronglyRigid_def`,
  `PaperLib.Metric.isStronglyRigid_iff`, `PaperLib.Metric.IsStronglyRigid.comp_injective`,
  `PaperLib.Metric.IsStronglyRigid.subtype`, `PaperLib.Metric.IsStronglyRigid.card_le_continuum`:
  strong rigidity of distance functions and the continuum cardinality bound.
- `PaperLib.Metric.IsRigid`, `PaperLib.Metric.isRigid_def`,
  `PaperLib.Metric.isRigid_iff_bijective`, `PaperLib.Metric.isRigid_of_isStronglyRigid`,
  `PaperLib.Metric.isRigid_of_isStronglyRigid_of_two_lt_mk`:
  isometry rigidity and its deduction from strong rigidity on spaces with at least three points.
- `PaperLib.Metric.IsUniformlyDiscreteDist`, `PaperLib.Metric.isUniformlyDiscreteDist_def`,
  `PaperLib.Metric.isUniformlyDiscreteDist_iff`,
  `PaperLib.Metric.IsUniformlyDiscreteDist.discreteTopology`:
  uniform discreteness of distance functions and induced discrete topology.
- `PaperLib.TopologicalSpace.CompatibleMetric`,
  `PaperLib.TopologicalSpace.CompatibleMetric.toMetricSpace`,
  `PaperLib.TopologicalSpace.CompatibleMetric.ofMetricSpace`,
  `PaperLib.TopologicalSpace.CompatibleMetric.ofSelf`,
  `PaperLib.TopologicalSpace.CompatibleMetric.nonempty_iff_metrizableSpace`:
  compatible metrics on a topological space and their equivalence with `MetrizableSpace`.
- `PaperLib.TopologicalSpace.CompatibleMetric.supEDist`,
  `PaperLib.TopologicalSpace.CompatibleMetric.instEMetricSpace`,
  `PaperLib.TopologicalSpace.CompatibleMetric.edist_eq_supEDist`,
  `PaperLib.TopologicalSpace.CompatibleMetric.edist_le_ofReal_iff`,
  `PaperLib.TopologicalSpace.CompatibleMetric.edist_lt_ofReal_iff`,
  `PaperLib.TopologicalSpace.CompatibleMetric.tendsto_apply_of_tendsto`:
  the supremum extended metric space structure on `CompatibleMetric X` and joint evaluation
  convergence.
- `PaperLib.TopologicalSpace.CompatibleMetric.rangeSubset`,
  `PaperLib.TopologicalSpace.CompatibleMetric.IsComplete`,
  `PaperLib.TopologicalSpace.CompatibleMetric.IsProper`,
  `PaperLib.TopologicalSpace.CompatibleMetric.IsBounded`,
  `PaperLib.TopologicalSpace.CompatibleMetric.diam`,
  `PaperLib.TopologicalSpace.CompatibleMetric.IsQLinearlyIndependent`,
  `PaperLib.TopologicalSpace.CompatibleMetric.stronglyRigidSet`,
  `PaperLib.TopologicalSpace.CompatibleMetric.rigidSet`,
  `PaperLib.TopologicalSpace.CompatibleMetric.qLinearIndepSet`,
  `PaperLib.TopologicalSpace.CompatibleMetric.properSet`:
  distinguished subsets and invariants of `CompatibleMetric X`.
- `PaperLib.TopologicalSpace.CompatibleMetric.scale`,
  `PaperLib.TopologicalSpace.CompatibleMetric.restrict`,
  `PaperLib.Topology.IsEmbedding.comapCompatibleMetric`,
  `PaperLib.Topology.IsClosedEmbedding.comapCompatibleMetric_isComplete`,
  `PaperLib.TopologicalSpace.CompatibleMetric.ofDiscrete`:
  structural operations and discrete constructor.
- `PaperLib.TopologicalSpace.CompatibleMetric.boolStronglyRigidMetric`,
  `PaperLib.TopologicalSpace.CompatibleMetric.isStronglyRigid_boolStronglyRigidMetric`,
  `PaperLib.TopologicalSpace.CompatibleMetric.not_isRigid_boolStronglyRigidMetric`,
  `PaperLib.TopologicalSpace.CompatibleMetric.not_isStronglyRigid_ofSelf_int`,
  `PaperLib.TopologicalSpace.CompatibleMetric.isComplete_ofSelf_real`,
  `PaperLib.TopologicalSpace.CompatibleMetric.isProper_ofSelf_real`:
  concrete witnesses on `Bool`, `ℤ`, and `ℝ`.

## References

* Yoshito Ishiki, *Strongly rigid metrics in spaces of metrics*, arXiv:2210.02170 (2022) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Set Topology
open scoped Cardinal ENNReal

universe u

namespace PaperLib.Metric

section DistancePredicates

/-- A distance function `d : X → X → ℝ` is *strongly rigid* if equal nonzero distances force the
unordered endpoint pairs to coincide: `d x y = d u v → d x y ≠ 0 → ({x, y} : Set X) = {u, v}`. -/
@[expose]
def IsStronglyRigid {X : Type*} (d : X → X → ℝ) : Prop :=
  ∀ ⦃x y u v : X⦄, d x y = d u v → d x y ≠ 0 → ({x, y} : Set X) = {u, v}

/-- Definitional unfolding of `PaperLib.Metric.IsStronglyRigid`. -/
lemma isStronglyRigid_def {X : Type*} (d : X → X → ℝ) :
    IsStronglyRigid d =
      (∀ ⦃x y u v : X⦄, d x y = d u v → d x y ≠ 0 → ({x, y} : Set X) = {u, v}) :=
  rfl

/-- Characterization of `PaperLib.Metric.IsStronglyRigid`. -/
@[grind =]
lemma isStronglyRigid_iff {X : Type*} {d : X → X → ℝ} :
    IsStronglyRigid d ↔ ∀ ⦃x y u v : X⦄, d x y = d u v → d x y ≠ 0 → ({x, y} : Set X) = {u, v} :=
  Iff.rfl

/-- Strong rigidity pulls back along any injective map. -/
theorem IsStronglyRigid.comp_injective {X Y : Type*} {d : X → X → ℝ}
    (hd : IsStronglyRigid d) {f : Y → X} (hf : Function.Injective f) :
    IsStronglyRigid fun a b ↦ d (f a) (f b) := by
  intro a b c e hde hne
  have hpair : ({f a, f b} : Set X) = {f c, f e} := hd hde hne
  ext y
  have hmem := Set.ext_iff.mp hpair (f y)
  simpa [hf.eq_iff] using hmem

/-- Strong rigidity passes to arbitrary subtypes. -/
theorem IsStronglyRigid.subtype {X : Type*} {d : X → X → ℝ}
    (hd : IsStronglyRigid d) (s : Set X) :
    IsStronglyRigid fun x y : s ↦ d x y :=
  hd.comp_injective Subtype.coe_injective

/-- Any point-separating strongly rigid distance function on `X : Type u` forces
`#X ≤ Cardinal.continuum.{u}`. -/
theorem IsStronglyRigid.card_le_continuum {X : Type u} {d : X → X → ℝ}
    (hd : IsStronglyRigid d) (h0 : ∀ ⦃x y : X⦄, d x y = 0 → x = y) :
    #X ≤ Cardinal.continuum.{u} := by
  rcases isEmpty_or_nonempty X with hEmpty | hNe
  · simp
  · obtain ⟨x₀⟩ := hNe
    have hinj : Function.Injective (fun x : X ↦ ULift.up.{u} (d x x₀)) := by
      intro x y hxy
      have hdx : d x x₀ = d y x₀ := congrArg ULift.down hxy
      by_cases hzero : d x x₀ = 0
      · exact (h0 hzero).trans (h0 (hdx.symm.trans hzero)).symm
      · have hpair : ({x, x₀} : Set X) = {y, x₀} := hd hdx hzero
        have hx : x ∈ ({y, x₀} : Set X) := hpair ▸ (by simp)
        rcases hx with rfl | hx0
        · rfl
        · rw [hx0] at hpair ⊢
          have hy : y ∈ ({x₀, x₀} : Set X) := hpair.symm ▸ (by simp)
          exact (by simpa using hy : y = x₀).symm
    calc
      #X ≤ #(ULift.{u} ℝ) := Cardinal.mk_le_of_injective hinj
      _ = Cardinal.lift.{u} #ℝ := Cardinal.mk_uLift ℝ
      _ = Cardinal.continuum.{u} := by rw [Cardinal.mk_real, Cardinal.lift_continuum]

/-- A distance function `d : X → X → ℝ` is *rigid* if the only self-equivalence preserving `d` is
the identity. -/
@[expose]
def IsRigid {X : Type*} (d : X → X → ℝ) : Prop :=
  ∀ f : X ≃ X, (∀ x y, d (f x) (f y) = d x y) → f = Equiv.refl X

/-- Definitional unfolding of `PaperLib.Metric.IsRigid`. -/
lemma isRigid_def {X : Type*} (d : X → X → ℝ) :
    IsRigid d = (∀ f : X ≃ X, (∀ x y, d (f x) (f y) = d x y) → f = Equiv.refl X) :=
  rfl

/-- Rigidity characterized in terms of bijective self-maps `f : X → X`. -/
theorem isRigid_iff_bijective {X : Type*} {d : X → X → ℝ} :
    IsRigid d ↔ ∀ f : X → X, Function.Bijective f → (∀ x y, d (f x) (f y) = d x y) → f = id := by
  refine ⟨fun h f hf hpres ↦ ?_, fun h f hpres ↦ ?_⟩
  · have hEq := h (Equiv.ofBijective f hf) hpres
    ext x
    exact congrArg (fun g : X ≃ X ↦ g x) hEq
  · ext x
    exact congrFun (h f f.bijective hpres) x

/-- On any space with at least three distinct points, a point-separating strongly rigid distance
function is rigid. -/
theorem isRigid_of_isStronglyRigid {X : Type*} {d : X → X → ℝ}
    (hd : IsStronglyRigid d) (h0 : ∀ ⦃x y : X⦄, d x y = 0 → x = y)
    (h3 : ∃ x y z : X, x ≠ y ∧ x ≠ z ∧ y ≠ z) :
    IsRigid d := by
  intro f hpres
  ext x
  obtain ⟨a, b, c, hab, hac, hbc⟩ := h3
  have exists_two_ne : ∃ y z : X, x ≠ y ∧ x ≠ z ∧ y ≠ z := by
    by_cases hxa : x = a
    · subst hxa; exact ⟨b, c, hab, hac, hbc⟩
    · by_cases hxb : x = b
      · subst hxb; exact ⟨a, c, hab.symm, hbc, hac⟩
      · exact ⟨a, b, hxa, hxb, hab⟩
  obtain ⟨y, z, hxy, hxz, hyz⟩ := exists_two_ne
  have hdy : d (f x) (f y) ≠ 0 := by rw [hpres x y]; exact fun h ↦ hxy (h0 h)
  have hdz : d (f x) (f z) ≠ 0 := by rw [hpres x z]; exact fun h ↦ hxz (h0 h)
  have hpy : ({f x, f y} : Set X) = {x, y} := hd (hpres x y) hdy
  have hpz : ({f x, f z} : Set X) = {x, z} := hd (hpres x z) hdz
  have hmemy : f x ∈ ({x, y} : Set X) := hpy ▸ (by simp)
  have hmemz : f x ∈ ({x, z} : Set X) := hpz ▸ (by simp)
  rcases hmemy with hfx | rfl
  · exact hfx
  · rcases hmemz with hfx | hfx
    · exact hfx
    · exact (hyz hfx).elim

/-- Cardinality version of `PaperLib.Metric.isRigid_of_isStronglyRigid`: if `2 < #X`, then a
point-separating strongly rigid distance function is rigid. -/
theorem isRigid_of_isStronglyRigid_of_two_lt_mk {X : Type u} {d : X → X → ℝ}
    (hd : IsStronglyRigid d) (h0 : ∀ ⦃x y : X⦄, d x y = 0 → x = y)
    (hcard : 2 < #X) :
    IsRigid d := by
  refine isRigid_of_isStronglyRigid hd h0 ?_
  by_contra! hno
  rcases isEmpty_or_nonempty X with hEmpty | hNe
  · simp at hcard
  · obtain ⟨a⟩ := hNe
    by_cases hsub : Subsingleton X
    · have hle : #X ≤ 1 := Cardinal.le_one_iff_subsingleton.mpr hsub
      exact (lt_of_lt_of_le (by norm_num : (1 : Cardinal) < 2) hcard.le).not_ge hle
    · obtain ⟨b, hab⟩ : ∃ b : X, a ≠ b := by
        by_contra h
        push Not at h
        exact hsub ⟨fun x y ↦ (h x).symm.trans (h y)⟩
      have hcov : ∀ z : X, z = a ∨ z = b := fun z ↦ by
        by_contra h
        push Not at h
        exact h.2 (hno a b z hab (Ne.symm h.1)).symm
      classical
      have hinj :
          Function.Injective (fun z : X ↦ ULift.up.{u} (if z = a then true else false)) := by
        intro x y hxy
        have h' : (if x = a then true else false) = (if y = a then true else false) :=
          congrArg ULift.down hxy
        rcases hcov x with rfl | rfl <;> rcases hcov y with rfl | rfl <;> simp_all [hab.symm]
      have hle : #X ≤ 2 := by
        calc
          #X ≤ #(ULift.{u} Bool) := Cardinal.mk_le_of_injective hinj
          _ = Cardinal.lift.{u} #Bool := Cardinal.mk_uLift Bool
          _ = 2 := by simp
      exact hcard.not_ge hle

/-- A distance function `d : X → X → ℝ` is *uniformly discrete* if there exists `c > 0` such that
`c < d x y` for all distinct `x, y : X`. -/
@[expose]
def IsUniformlyDiscreteDist {X : Type*} (d : X → X → ℝ) : Prop :=
  ∃ c > 0, ∀ ⦃x y : X⦄, x ≠ y → c < d x y

/-- Definitional unfolding of `PaperLib.Metric.IsUniformlyDiscreteDist`. -/
lemma isUniformlyDiscreteDist_def {X : Type*} (d : X → X → ℝ) :
    IsUniformlyDiscreteDist d = (∃ c > 0, ∀ ⦃x y : X⦄, x ≠ y → c < d x y) :=
  rfl

/-- Characterization of `PaperLib.Metric.IsUniformlyDiscreteDist`. -/
@[grind =]
lemma isUniformlyDiscreteDist_iff {X : Type*} {d : X → X → ℝ} :
    IsUniformlyDiscreteDist d ↔ ∃ c > 0, ∀ ⦃x y : X⦄, x ≠ y → c < d x y :=
  Iff.rfl

/-- Any topology generated by a uniformly discrete distance function is discrete. -/
theorem IsUniformlyDiscreteDist.discreteTopology {X : Type*} [TopologicalSpace X]
    {d : X → X → ℝ} (hd : IsUniformlyDiscreteDist d)
    (hopen : ∀ s : Set X, IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, d x y < ε → y ∈ s) :
    DiscreteTopology X := by
  obtain ⟨c, hc, hdist⟩ := hd
  refine discreteTopology_iff_isOpen_singleton.mpr fun x ↦ (hopen {x}).mpr fun z hz ↦ ?_
  rcases mem_singleton_iff.mp hz with rfl
  refine ⟨c, hc, fun y hy ↦ mem_singleton_iff.mpr ?_⟩
  by_contra hne
  exact (hdist (Ne.symm hne)).not_gt hy

end DistancePredicates

end PaperLib.Metric

namespace PaperLib.TopologicalSpace

/-- A *compatible metric* on a topological space `X` is a real-valued metric `dist` on `X` whose
open balls characterize the open sets of `X`. -/
@[ext]
structure CompatibleMetric (X : Type*) [t : TopologicalSpace X] where
  /-- Distance function `dist : X → X → ℝ`. -/
  dist : X → X → ℝ
  /-- Distance from a point to itself vanishes. -/
  dist_self : ∀ x, dist x x = 0
  /-- Points at distance zero coincide. -/
  eq_of_dist_eq_zero : ∀ ⦃x y : X⦄, dist x y = 0 → x = y
  /-- Symmetry of `dist`. -/
  dist_comm : ∀ x y, dist x y = dist y x
  /-- Triangle inequality for `dist`. -/
  dist_triangle : ∀ x y z, dist x z ≤ dist x y + dist y z
  /-- Compatibility of open sets with open metric balls. -/
  isOpen_iff : ∀ s : Set X, IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, dist x y < ε → y ∈ s

namespace CompatibleMetric

section Basic

variable {X : Type*} [t : TopologicalSpace X]

/-- Coercion from `CompatibleMetric X` to distance functions `X → X → ℝ`. -/
instance instCoeFun : CoeFun (CompatibleMetric X) (fun _ ↦ X → X → ℝ) where
  coe d := d.dist

/-- Evaluation of a `CompatibleMetric.mk` constructor via function coercion. -/
@[simp]
lemma coe_mk (dist : X → X → ℝ) (h1 h2 h3 h4 h5) (x y : X) :
    (⟨dist, h1, h2, h3, h4, h5⟩ : CompatibleMetric X) x y = dist x y :=
  rfl

/-- Extensionality characterization of `CompatibleMetric X` in terms of pointwise distances. -/
lemma ext_iff' {d e : CompatibleMetric X} : d = e ↔ ∀ x y, d x y = e x y :=
  ⟨fun h _ _ ↦ h ▸ rfl, fun h ↦ CompatibleMetric.ext (funext₂ h)⟩

/-- Distance from a point to itself is zero for a compatible metric. -/
@[simp]
lemma dist_self' (d : CompatibleMetric X) (x : X) : d x x = 0 :=
  d.dist_self x

/-- Symmetry of a compatible metric via function coercion. -/
lemma dist_comm' (d : CompatibleMetric X) (x y : X) : d x y = d y x :=
  d.dist_comm x y

/-- Nonnegativity of a compatible metric. -/
lemma dist_nonneg (d : CompatibleMetric X) (x y : X) : 0 ≤ d x y := by
  have h := d.dist_triangle x y x
  rw [d.dist_self x, d.dist_comm y x] at h
  linarith

/-- Vanishing of a compatible metric characterizes equality. -/
@[simp]
lemma dist_eq_zero' (d : CompatibleMetric X) {x y : X} : d x y = 0 ↔ x = y :=
  ⟨fun h ↦ d.eq_of_dist_eq_zero h, fun h ↦ h ▸ d.dist_self x⟩

/-- Positivity of a compatible metric characterizes distinctness. -/
@[simp]
lemma dist_pos' (d : CompatibleMetric X) {x y : X} : 0 < d x y ↔ x ≠ y := by
  refine ⟨fun h heq ↦ ?_, fun hne ↦ ?_⟩
  · subst heq; simp at h
  · exact lt_of_le_of_ne (d.dist_nonneg x y) (Ne.symm (mt (@d.eq_of_dist_eq_zero x y) hne))

/-- The `MetricSpace X` instance induced by a compatible metric `d`, definitionally preserving the
ambient `TopologicalSpace X`. -/
@[expose, instance_reducible]
noncomputable def toMetricSpace (d : CompatibleMetric X) : MetricSpace X :=
  MetricSpace.ofDistTopology d.dist d.dist_self d.dist_comm d.dist_triangle d.isOpen_iff
    d.eq_of_dist_eq_zero

/-- The distance of `d.toMetricSpace` equals `d`. -/
@[simp]
lemma toMetricSpace_dist (d : CompatibleMetric X) (x y : X) :
    @Dist.dist X d.toMetricSpace.toDist x y = d x y :=
  rfl

/-- The topology induced by `d.toMetricSpace` is definitionally equal to `‹TopologicalSpace X›`.
-/
lemma toMetricSpace_toTopologicalSpace (d : CompatibleMetric X) :
    d.toMetricSpace.toUniformSpace.toTopologicalSpace = t :=
  rfl

/-- Construct a `CompatibleMetric X` from a `MetricSpace X` whose topology equals `t`. -/
@[expose]
def ofMetricSpace (m : MetricSpace X) (hm : m.toUniformSpace.toTopologicalSpace = t) :
    CompatibleMetric X where
  dist := @Dist.dist X m.toDist
  dist_self := @_root_.dist_self X m.toPseudoMetricSpace
  eq_of_dist_eq_zero _ _ h := @_root_.eq_of_dist_eq_zero X m _ _ h
  dist_comm := @_root_.dist_comm X m.toPseudoMetricSpace
  dist_triangle := @_root_.dist_triangle X m.toPseudoMetricSpace
  isOpen_iff s := by
    rw [← hm]
    let _ : MetricSpace X := m
    refine Metric.isOpen_iff.trans ?_
    refine forall₂_congr fun x _ ↦ exists_congr fun ε ↦ and_congr_right fun _ ↦ ?_
    refine ⟨fun h y hy ↦ h ?_, fun h y hy ↦ h y ?_⟩
    · rwa [Metric.mem_ball, _root_.dist_comm]
    · rwa [Metric.mem_ball, _root_.dist_comm] at hy

/-- Pointwise evaluation of `CompatibleMetric.ofMetricSpace`. -/
@[simp]
lemma ofMetricSpace_apply (m : MetricSpace X) (hm : m.toUniformSpace.toTopologicalSpace = t)
    (x y : X) :
    ofMetricSpace m hm x y = @Dist.dist X m.toDist x y :=
  rfl

/-- The canonical compatible metric on a preexisting `MetricSpace X`. -/
@[expose]
def ofSelf (Y : Type*) [m : MetricSpace Y] : CompatibleMetric Y :=
  ofMetricSpace m rfl

/-- Pointwise evaluation of `CompatibleMetric.ofSelf`. -/
@[simp]
lemma ofSelf_apply {Y : Type*} [MetricSpace Y] (x y : Y) :
    ofSelf Y x y = Dist.dist x y :=
  rfl

/-- A topological space admits a compatible metric if and only if it is metrizable. -/
theorem nonempty_iff_metrizableSpace :
    Nonempty (CompatibleMetric X) ↔ _root_.TopologicalSpace.MetrizableSpace X where
  mp := fun ⟨d⟩ ↦
    let _ : MetricSpace X := d.toMetricSpace
    inferInstance
  mpr _ := ⟨ofMetricSpace (_root_.TopologicalSpace.metrizableSpaceMetric X) rfl⟩

end Basic

section EMetric

variable {X : Type*} [t : TopologicalSpace X]

/-- The extended supremum distance `D_X(d, e) = ⨆ (x, y), |d x y - e x y|` in `ℝ≥0∞` between
two compatible metrics on `X`. -/
@[expose]
noncomputable def supEDist (d e : CompatibleMetric X) : ℝ≥0∞ :=
  ⨆ p : X × X, ENNReal.ofReal |d p.1 p.2 - e p.1 p.2|

/-- Definitional unfolding of `CompatibleMetric.supEDist`. -/
lemma supEDist_def (d e : CompatibleMetric X) :
    supEDist d e = ⨆ p : X × X, ENNReal.ofReal |d p.1 p.2 - e p.1 p.2| :=
  rfl

/-- Triangle inequality for `CompatibleMetric.supEDist`. -/
theorem supEDist_triangle (d e f : CompatibleMetric X) :
    supEDist d f ≤ supEDist d e + supEDist e f := by
  refine iSup_le fun p ↦ ?_
  have htri : |d p.1 p.2 - f p.1 p.2| ≤ |d p.1 p.2 - e p.1 p.2| + |e p.1 p.2 - f p.1 p.2| :=
    abs_sub_le (d p.1 p.2) (e p.1 p.2) (f p.1 p.2)
  calc
    ENNReal.ofReal |d p.1 p.2 - f p.1 p.2|
        ≤ ENNReal.ofReal (|d p.1 p.2 - e p.1 p.2| + |e p.1 p.2 - f p.1 p.2|) :=
      ENNReal.ofReal_le_ofReal htri
    _ = ENNReal.ofReal |d p.1 p.2 - e p.1 p.2| + ENNReal.ofReal |e p.1 p.2 - f p.1 p.2| :=
      ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
    _ ≤ supEDist d e + supEDist e f :=
      add_le_add (le_iSup (fun q : X × X ↦ ENNReal.ofReal |d q.1 q.2 - e q.1 q.2|) p)
        (le_iSup (fun q : X × X ↦ ENNReal.ofReal |e q.1 q.2 - f q.1 q.2|) p)

/-- Extended metric space instance on `CompatibleMetric X` induced by `supEDist`. -/
noncomputable instance instEMetricSpace : EMetricSpace (CompatibleMetric X) where
  edist := supEDist
  edist_self d := by simp [supEDist]
  edist_comm d e := by simp only [supEDist, abs_sub_comm]
  edist_triangle := supEDist_triangle
  eq_of_edist_eq_zero {d e} h := by
    rw [ext_iff']
    intro x y
    have h0 : ENNReal.ofReal |d x y - e x y| ≤ 0 :=
      (le_iSup (fun q : X × X ↦ ENNReal.ofReal |d q.1 q.2 - e q.1 q.2|) (x, y)).trans_eq h
    have hle : |d x y - e x y| ≤ 0 := ENNReal.ofReal_eq_zero.mp (le_antisymm h0 zero_le)
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)

/-- The extended distance on `CompatibleMetric X` equals `supEDist`. -/
@[simp]
lemma edist_eq_supEDist (d e : CompatibleMetric X) : edist d e = supEDist d e :=
  rfl

/-- Characterization of `edist d e ≤ ENNReal.ofReal ε` for `0 ≤ ε`. -/
theorem edist_le_ofReal_iff {d e : CompatibleMetric X} {ε : ℝ} (hε : 0 ≤ ε) :
    edist d e ≤ ENNReal.ofReal ε ↔ ∀ x y, |d x y - e x y| ≤ ε := by
  rw [edist_eq_supEDist, supEDist_def, iSup_le_iff, Prod.forall]
  refine forall₂_congr fun x y ↦ ?_
  exact ENNReal.ofReal_le_ofReal_iff hε

/-- Characterization of `edist d e < ENNReal.ofReal ε` for `0 < ε`. -/
theorem edist_lt_ofReal_iff {d e : CompatibleMetric X} {ε : ℝ} (hε : 0 < ε) :
    edist d e < ENNReal.ofReal ε ↔ ∃ δ, 0 ≤ δ ∧ δ < ε ∧ ∀ x y, |d x y - e x y| ≤ δ := by
  refine ⟨fun h ↦ ?_, fun ⟨δ, hδ0, hδε, hle⟩ ↦ ?_⟩
  · have htop : edist d e ≠ ⊤ := ne_top_of_lt h
    refine ⟨(edist d e).toReal, ENNReal.toReal_nonneg, ?_, ?_⟩
    · rw [← ENNReal.ofReal_lt_ofReal_iff hε, ENNReal.ofReal_toReal htop]
      exact h
    · rw [← edist_le_ofReal_iff ENNReal.toReal_nonneg, ENNReal.ofReal_toReal htop]
  · exact ((edist_le_ofReal_iff hδ0).mpr hle).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).mpr hδε)

/-- Pointwise bound `|d x y - e x y| < ε` deduced from `edist d e < ENNReal.ofReal ε`. -/
theorem abs_sub_lt_of_edist_lt {d e : CompatibleMetric X} {ε : ℝ}
    (h : edist d e < ENNReal.ofReal ε) (x y : X) :
    |d x y - e x y| < ε := by
  have hε : 0 < ε := by
    by_contra! hle
    rw [ENNReal.ofReal_of_nonpos hle] at h
    exact not_lt_zero h
  obtain ⟨_, _, hδε, hle⟩ := (edist_lt_ofReal_iff hε).mp h
  exact (hle x y).trans_lt hδε

/-- Joint convergence of evaluations: if `e l → d` in `(CompatibleMetric X, supEDist)` and
`p l → x`, `q l → y` in `X`, then `e l (p l) (q l) → d x y` in `ℝ`. -/
theorem tendsto_apply_of_tendsto_filter {ι : Type*} {l : Filter ι}
    {e : ι → CompatibleMetric X} {d : CompatibleMetric X}
    {p q : ι → X} {x y : X}
    (he : Tendsto e l (𝓝 d)) (hp : Tendsto p l (𝓝 x)) (hq : Tendsto q l (𝓝 y)) :
    Tendsto (fun i ↦ e i (p i) (q i)) l (𝓝 (d x y)) := by
  let _ : MetricSpace X := d.toMetricSpace
  rw [Metric.tendsto_nhds] at hp hq ⊢
  rw [EMetric.tendsto_nhds] at he
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  filter_upwards [he (ENNReal.ofReal (ε / 3)) (ENNReal.ofReal_pos.mpr hε3),
    hp (ε / 3) hε3, hq (ε / 3) hε3] with i hei hpi hqi
  have h1 : |e i (p i) (q i) - d (p i) (q i)| < ε / 3 :=
    abs_sub_lt_of_edist_lt hei (p i) (q i)
  have h2 : |d (p i) (q i) - d x y| ≤ d (p i) x + d (q i) y := by
    have ha : d (p i) (q i) - d x y ≤ d (p i) x + d (q i) y := by
      have htri1 := d.dist_triangle (p i) x (q i)
      have htri2 := d.dist_triangle x y (q i)
      linarith [d.dist_comm y (q i)]
    have hb : -(d (p i) x + d (q i) y) ≤ d (p i) (q i) - d x y := by
      have htri1 := d.dist_triangle x (p i) (q i)
      have htri2 := d.dist_triangle x (q i) y
      linarith [d.dist_comm x (p i), d.dist_comm (q i) y]
    exact abs_le.mpr ⟨hb, ha⟩
  have h3 : |e i (p i) (q i) - d x y| ≤
      |e i (p i) (q i) - d (p i) (q i)| + |d (p i) (q i) - d x y| :=
    abs_sub_le (e i (p i) (q i)) (d (p i) (q i)) (d x y)
  have hp' : d (p i) x < ε / 3 := hpi
  have hq' : d (q i) y < ε / 3 := hqi
  rw [Real.dist_eq]
  linarith

/-- Sequential joint convergence of evaluations `e n (p n) (q n) → d x y`. -/
theorem tendsto_apply_of_tendsto {e : ℕ → CompatibleMetric X} {d : CompatibleMetric X}
    {p q : ℕ → X} {x y : X}
    (he : Tendsto e atTop (𝓝 d)) (hp : Tendsto p atTop (𝓝 x)) (hq : Tendsto q atTop (𝓝 y)) :
    Tendsto (fun n ↦ e n (p n) (q n)) atTop (𝓝 (d x y)) :=
  tendsto_apply_of_tendsto_filter he hp hq

end EMetric

section SubsetsAndInvariants

variable {X : Type*} [TopologicalSpace X]

variable (X) in
/-- The subset `Met(X; S)` of compatible metrics whose pairwise distances all lie in `S ⊆ ℝ`. -/
@[expose]
def rangeSubset (S : Set ℝ) : Set (CompatibleMetric X) :=
  {d | ∀ x y, d x y ∈ S}

variable (X) in
/-- Definitional unfolding of `CompatibleMetric.rangeSubset`. -/
lemma rangeSubset_def (S : Set ℝ) :
    rangeSubset X S = {d : CompatibleMetric X | ∀ x y, d x y ∈ S} :=
  rfl

/-- Membership characterization for `CompatibleMetric.rangeSubset`. -/
@[grind =]
lemma mem_rangeSubset_iff {S : Set ℝ} {d : CompatibleMetric X} :
    d ∈ rangeSubset X S ↔ ∀ x y, d x y ∈ S :=
  Iff.rfl

/-- Completeness of a compatible metric `d` on `X`. -/
@[expose]
def IsComplete (d : CompatibleMetric X) : Prop :=
  @CompleteSpace X d.toMetricSpace.toUniformSpace

/-- Definitional unfolding of `CompatibleMetric.IsComplete`. -/
lemma isComplete_def (d : CompatibleMetric X) :
    d.IsComplete = @CompleteSpace X d.toMetricSpace.toUniformSpace :=
  rfl

/-- Characterization of `CompatibleMetric.IsComplete`. -/
lemma isComplete_iff (d : CompatibleMetric X) :
    d.IsComplete ↔ @CompleteSpace X d.toMetricSpace.toUniformSpace :=
  Iff.rfl

/-- Properness of a compatible metric `d` on `X` (compactness of all closed balls). -/
@[expose]
def IsProper (d : CompatibleMetric X) : Prop :=
  @ProperSpace X d.toMetricSpace.toPseudoMetricSpace

/-- Definitional unfolding of `CompatibleMetric.IsProper`. -/
lemma isProper_def (d : CompatibleMetric X) :
    d.IsProper = @ProperSpace X d.toMetricSpace.toPseudoMetricSpace :=
  rfl

/-- Characterization of `CompatibleMetric.IsProper`. -/
lemma isProper_iff (d : CompatibleMetric X) :
    d.IsProper ↔ ∀ x : X, ∀ r : ℝ, IsCompact {y : X | d x y ≤ r} := by
  let _ : MetricSpace X := d.toMetricSpace
  refine ⟨fun h x r ↦ ?_, fun h ↦ ⟨fun x r ↦ ?_⟩⟩
  · have hc := @ProperSpace.isCompact_closedBall X _ h x r
    convert hc using 1
    ext y
    simp only [mem_ofPred_eq, Metric.mem_closedBall, d.toMetricSpace_dist, d.dist_comm]
  · convert h x r using 1
    ext y
    simp only [Metric.mem_closedBall, mem_ofPred_eq, d.toMetricSpace_dist, d.dist_comm]

/-- Boundedness of a subset `s ⊆ X` with respect to a compatible metric `d`. -/
@[expose]
def IsBounded (d : CompatibleMetric X) (s : Set X) : Prop :=
  @Bornology.IsBounded X d.toMetricSpace.toPseudoMetricSpace.toBornology s

/-- Definitional unfolding of `CompatibleMetric.IsBounded`. -/
lemma isBounded_def (d : CompatibleMetric X) (s : Set X) :
    d.IsBounded s = @Bornology.IsBounded X d.toMetricSpace.toPseudoMetricSpace.toBornology s :=
  rfl

/-- Characterization of `CompatibleMetric.IsBounded`. -/
lemma isBounded_iff (d : CompatibleMetric X) (s : Set X) :
    d.IsBounded s ↔ ∃ C : ℝ, ∀ x ∈ s, ∀ y ∈ s, d x y ≤ C := by
  let _ : MetricSpace X := d.toMetricSpace
  exact Metric.isBounded_iff

/-- Diameter of a subset `s ⊆ X` with respect to a compatible metric `d`. -/
@[expose]
noncomputable def diam (d : CompatibleMetric X) (s : Set X) : ℝ :=
  @Metric.diam X d.toMetricSpace.toPseudoMetricSpace s

/-- Definitional unfolding of `CompatibleMetric.diam`. -/
lemma diam_def (d : CompatibleMetric X) (s : Set X) :
    d.diam s = @Metric.diam X d.toMetricSpace.toPseudoMetricSpace s :=
  rfl

/-- Diameter with respect to a compatible metric is nonnegative. -/
lemma diam_nonneg (d : CompatibleMetric X) (s : Set X) : 0 ≤ d.diam s := by
  let _ : MetricSpace X := d.toMetricSpace
  exact Metric.diam_nonneg

/-- Guarded diameter upper bound: if `0 ≤ ε` and `∀ x ∈ s, ∀ y ∈ s, d x y ≤ ε`, then
`d.diam s ≤ ε`. -/
theorem diam_le_of_forall_dist_le (d : CompatibleMetric X) {s : Set X} {ε : ℝ}
    (hε : 0 ≤ ε) (h : ∀ x ∈ s, ∀ y ∈ s, d x y ≤ ε) :
    d.diam s ≤ ε := by
  let _ : MetricSpace X := d.toMetricSpace
  exact Metric.diam_le_of_forall_dist_le hε h

/-- Guarded pairwise distance bound by diameter for `d`-bounded subsets. -/
theorem dist_le_diam_of_mem (d : CompatibleMetric X) {s : Set X} (hs : d.IsBounded s)
    {x y : X} (hx : x ∈ s) (hy : y ∈ s) :
    d x y ≤ d.diam s := by
  let _ : MetricSpace X := d.toMetricSpace
  exact Metric.dist_le_diam_of_mem hs hx hy

/-- A compatible metric `d` is *`ℚ`-linearly independent* if for any two distinct unordered pairs of
distinct points `{x, y} ≠ {u, v}`, the distances `d x y` and `d u v` are linearly independent over
`ℚ`. -/
@[expose]
def IsQLinearlyIndependent (d : CompatibleMetric X) : Prop :=
  ∀ ⦃x y u v : X⦄, x ≠ y → u ≠ v → ({x, y} : Set X) ≠ {u, v} →
    LinearIndependent ℚ ![d x y, d u v]

/-- Definitional unfolding of `CompatibleMetric.IsQLinearlyIndependent`. -/
lemma isQLinearlyIndependent_def (d : CompatibleMetric X) :
    d.IsQLinearlyIndependent =
      (∀ ⦃x y u v : X⦄, x ≠ y → u ≠ v → ({x, y} : Set X) ≠ {u, v} →
        LinearIndependent ℚ ![d x y, d u v]) :=
  rfl

/-- Characterization of `IsQLinearlyIndependent` in terms of two-coefficient `ℚ`-relations. -/
theorem isQLinearlyIndependent_iff {d : CompatibleMetric X} :
    d.IsQLinearlyIndependent ↔
      ∀ ⦃x y u v : X⦄, x ≠ y → u ≠ v → ({x, y} : Set X) ≠ {u, v} →
        ∀ q₁ q₂ : ℚ, (q₁ : ℝ) * d x y + (q₂ : ℝ) * d u v = 0 → q₁ = 0 ∧ q₂ = 0 := by
  refine ⟨fun hd x y u v hxy huv hne q₁ q₂ hcomb ↦ ?_, fun hd x y u v hxy huv hne ↦ ?_⟩
  · have hlin := (Fintype.linearIndependent_iff (R := ℚ)).mp (hd hxy huv hne) ![q₁, q₂]
    have hsum : ∑ i : Fin 2, (![q₁, q₂] i : ℚ) • ![d x y, d u v] i = 0 := by
      simpa [Fin.sum_univ_two, Rat.smul_def] using hcomb
    have hz := hlin hsum
    exact ⟨hz 0, hz 1⟩
  · refine (Fintype.linearIndependent_iff (R := ℚ)).mpr fun g hg ↦ ?_
    have hcomb : (g 0 : ℝ) * d x y + (g 1 : ℝ) * d u v = 0 := by
      simpa [Fin.sum_univ_two, Rat.smul_def] using hg
    obtain ⟨hg0, hg1⟩ := hd hxy huv hne (g 0) (g 1) hcomb
    intro i
    fin_cases i <;> assumption

/-- Every `ℚ`-linearly independent compatible metric is strongly rigid. -/
theorem IsQLinearlyIndependent.isStronglyRigid {d : CompatibleMetric X}
    (hd : d.IsQLinearlyIndependent) : PaperLib.Metric.IsStronglyRigid d := by
  intro x y u v heq hne
  have hxy : x ≠ y := fun h ↦ hne (h ▸ d.dist_self x)
  have huv : u ≠ v := fun h ↦ hne (heq.trans (h ▸ d.dist_self u))
  by_contra hpair
  have hcomb : ((1 : ℚ) : ℝ) * d x y + ((-1 : ℚ) : ℝ) * d u v = 0 := by
    push_cast
    linarith
  obtain ⟨h1, -⟩ := (isQLinearlyIndependent_iff.mp hd) hxy huv hpair 1 (-1) hcomb
  norm_num at h1

variable (X)

/-- The set of strongly rigid compatible metrics on `X`. -/
@[expose]
def stronglyRigidSet : Set (CompatibleMetric X) :=
  {d | PaperLib.Metric.IsStronglyRigid d}

/-- The set of rigid compatible metrics on `X`. -/
@[expose]
def rigidSet : Set (CompatibleMetric X) :=
  {d | PaperLib.Metric.IsRigid d}

/-- The set of `ℚ`-linearly independent compatible metrics on `X`. -/
@[expose]
def qLinearIndepSet : Set (CompatibleMetric X) :=
  {d | d.IsQLinearlyIndependent}

/-- The set of proper compatible metrics on `X`. -/
@[expose]
def properSet : Set (CompatibleMetric X) :=
  {d | d.IsProper}

variable {X}

/-- Membership characterization for `CompatibleMetric.stronglyRigidSet`. -/
@[simp, grind =]
lemma mem_stronglyRigidSet_iff {d : CompatibleMetric X} :
    d ∈ stronglyRigidSet X ↔ PaperLib.Metric.IsStronglyRigid d :=
  Iff.rfl

/-- Membership characterization for `CompatibleMetric.rigidSet`. -/
@[simp, grind =]
lemma mem_rigidSet_iff {d : CompatibleMetric X} :
    d ∈ rigidSet X ↔ PaperLib.Metric.IsRigid d :=
  Iff.rfl

/-- Membership characterization for `CompatibleMetric.qLinearIndepSet`. -/
@[simp, grind =]
lemma mem_qLinearIndepSet_iff {d : CompatibleMetric X} :
    d ∈ qLinearIndepSet X ↔ d.IsQLinearlyIndependent :=
  Iff.rfl

/-- Membership characterization for `CompatibleMetric.properSet`. -/
@[simp, grind =]
lemma mem_properSet_iff {d : CompatibleMetric X} :
    d ∈ properSet X ↔ d.IsProper :=
  Iff.rfl

end SubsetsAndInvariants

section Operations

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Positive scalar rescaling `c * d` (`0 < c`) of a compatible metric `d`. -/
@[expose]
def scale (d : CompatibleMetric X) {c : ℝ} (hc : 0 < c) : CompatibleMetric X where
  dist x y := c * d x y
  dist_self x := by simp
  eq_of_dist_eq_zero _ _ h := d.eq_of_dist_eq_zero ((mul_eq_zero.mp h).resolve_left hc.ne')
  dist_comm x y := by rw [d.dist_comm x y]
  dist_triangle x y z := by
    calc
      c * d x z ≤ c * (d x y + d y z) := mul_le_mul_of_nonneg_left (d.dist_triangle x y z) hc.le
      _ = c * d x y + c * d y z := mul_add c (d x y) (d y z)
  isOpen_iff s := by
    rw [d.isOpen_iff]
    refine forall₂_congr fun x _ ↦ ⟨fun ⟨ε, hε, hs⟩ ↦ ?_, fun ⟨ε, hε, hs⟩ ↦ ?_⟩
    · refine ⟨c * ε, mul_pos hc hε, fun y hy ↦ hs y ?_⟩
      exact (mul_lt_mul_iff_right₀ hc).mp hy
    · refine ⟨ε / c, div_pos hε hc, fun y hy ↦ hs y ?_⟩
      exact (lt_div_iff₀' hc).mp hy

/-- Pointwise evaluation of `CompatibleMetric.scale`. -/
@[simp]
lemma scale_apply (d : CompatibleMetric X) {c : ℝ} (hc : 0 < c) (x y : X) :
    d.scale hc x y = c * d x y :=
  rfl

end Operations

end CompatibleMetric

end PaperLib.TopologicalSpace

namespace PaperLib.Topology

section EmbeddingPullback

open PaperLib.TopologicalSpace PaperLib.TopologicalSpace.CompatibleMetric

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Pullback of a compatible metric along a topological embedding `f : Y → X`. -/
@[expose]
def IsEmbedding.comapCompatibleMetric {f : Y → X} (hf : IsEmbedding f)
    (d : CompatibleMetric X) : CompatibleMetric Y where
  dist a b := d (f a) (f b)
  dist_self _ := d.dist_self _
  eq_of_dist_eq_zero _ _ h := hf.injective (d.eq_of_dist_eq_zero h)
  dist_comm _ _ := d.dist_comm _ _
  dist_triangle _ _ _ := d.dist_triangle _ _ _
  isOpen_iff s := by
    rw [hf.isOpen_iff]
    refine ⟨fun ⟨U, hUo, hUs⟩ a ha ↦ ?_, fun h ↦ ?_⟩
    · have hfa : f a ∈ U := by rw [← hUs] at ha; exact ha
      obtain ⟨ε, hε, hball⟩ := (d.isOpen_iff U).mp hUo (f a) hfa
      exact ⟨ε, hε, fun b hb ↦ by rw [← hUs]; exact hball (f b) hb⟩
    · let U : Set X :=
        ⋃ (x : s) (ε : {ε : ℝ // 0 < ε ∧ ∀ b, d (f x.val) (f b) < ε → b ∈ s}),
          {z : X | d (f x.val) z < ε.val}
      have hUo : IsOpen U := isOpen_iUnion fun x ↦ isOpen_iUnion fun ε ↦ by
        let _ : MetricSpace X := d.toMetricSpace
        convert Metric.isOpen_ball (x := f x.val) (ε := ε.val) using 1
        ext z
        simp only [mem_ofPred_eq, Metric.mem_ball, d.toMetricSpace_dist, d.dist_comm]
      refine ⟨U, hUo, ?_⟩
      ext a
      simp only [mem_preimage, mem_iUnion, mem_ofPred_eq, U]
      refine ⟨fun ⟨x, ε, hda⟩ ↦ ε.property.2 a hda, fun ha ↦ ?_⟩
      obtain ⟨ε, hε, hsub⟩ := h a ha
      exact ⟨⟨a, ha⟩, ⟨ε, hε, hsub⟩, by simpa [d.dist_self] using hε⟩

/-- Pointwise evaluation of `PaperLib.Topology.IsEmbedding.comapCompatibleMetric`. -/
@[simp]
lemma IsEmbedding.comapCompatibleMetric_apply {f : Y → X} (hf : IsEmbedding f)
    (d : CompatibleMetric X) (a b : Y) :
    IsEmbedding.comapCompatibleMetric hf d a b = d (f a) (f b) :=
  rfl

/-- Pulling back a complete compatible metric along a closed embedding yields a complete compatible
metric. -/
theorem IsClosedEmbedding.comapCompatibleMetric_isComplete {f : Y → X}
    (hf : IsClosedEmbedding f) {d : CompatibleMetric X} (hd : d.IsComplete) :
    (IsEmbedding.comapCompatibleMetric hf.isEmbedding d).IsComplete := by
  rw [isComplete_iff]
  let _ : MetricSpace X := d.toMetricSpace
  have _ : CompleteSpace X := hd
  let mY : MetricSpace Y := (IsEmbedding.comapCompatibleMetric hf.isEmbedding d).toMetricSpace
  have hiso : @Isometry Y X mY.toPseudoEMetricSpace d.toMetricSpace.toPseudoEMetricSpace f := by
    intro a b
    exact @edist_dist Y mY.toPseudoMetricSpace a b ▸
      @edist_dist X d.toMetricSpace.toPseudoMetricSpace (f a) (f b) ▸ rfl
  let _ : MetricSpace Y := mY
  exact (completeSpace_iff_isComplete_range hiso.isUniformInducing).mpr hf.isClosed_range.isComplete

end EmbeddingPullback

end PaperLib.Topology

namespace PaperLib.TopologicalSpace

namespace CompatibleMetric

section Operations

variable {X : Type*} [TopologicalSpace X]

/-- Restriction of a compatible metric `d` to a subset `s ⊆ X`. -/
@[expose]
def restrict (d : CompatibleMetric X) (s : Set X) : CompatibleMetric s :=
  PaperLib.Topology.IsEmbedding.comapCompatibleMetric IsEmbedding.subtypeVal d

/-- Pointwise evaluation of `CompatibleMetric.restrict`. -/
@[simp]
lemma restrict_apply (d : CompatibleMetric X) (s : Set X) (x y : s) :
    d.restrict s x y = d x y :=
  rfl

/-- Construct a `CompatibleMetric X` on a discrete topological space `X` from any metric whose
points are each separated from all other points by some positive constant. -/
@[expose]
def ofDiscrete [DiscreteTopology X] (dist : X → X → ℝ)
    (dist_self : ∀ x, dist x x = 0)
    (eq_of_dist_eq_zero : ∀ ⦃x y : X⦄, dist x y = 0 → x = y)
    (dist_comm : ∀ x y, dist x y = dist y x)
    (dist_triangle : ∀ x y z, dist x z ≤ dist x y + dist y z)
    (hsep : ∀ x : X, ∃ c > 0, ∀ y : X, y ≠ x → c ≤ dist x y) :
    CompatibleMetric X where
  dist := dist
  dist_self := dist_self
  eq_of_dist_eq_zero := eq_of_dist_eq_zero
  dist_comm := dist_comm
  dist_triangle := dist_triangle
  isOpen_iff s := by
    refine ⟨fun _ x hx ↦ ?_, fun _ ↦ isOpen_discrete s⟩
    obtain ⟨c, hc, hcx⟩ := hsep x
    refine ⟨c, hc, fun y hy ↦ ?_⟩
    by_cases hyx : y = x
    · exact hyx ▸ hx
    · exact ((hcx y hyx).not_gt hy).elim

/-- Pointwise evaluation of `CompatibleMetric.ofDiscrete`. -/
@[simp]
lemma ofDiscrete_apply [DiscreteTopology X] (dist : X → X → ℝ)
    (h1 h2 h3 h4 h5) (x y : X) :
    ofDiscrete dist h1 h2 h3 h4 h5 x y = dist x y :=
  rfl

/-- Construct a `CompatibleMetric X` on a discrete topological space `X` from any uniformly
discrete metric. -/
@[expose]
def ofDiscreteOfIsUniformlyDiscrete [DiscreteTopology X] (dist : X → X → ℝ)
    (dist_self : ∀ x, dist x x = 0)
    (eq_of_dist_eq_zero : ∀ ⦃x y : X⦄, dist x y = 0 → x = y)
    (dist_comm : ∀ x y, dist x y = dist y x)
    (dist_triangle : ∀ x y z, dist x z ≤ dist x y + dist y z)
    (hud : PaperLib.Metric.IsUniformlyDiscreteDist dist) :
    CompatibleMetric X :=
  ofDiscrete dist dist_self eq_of_dist_eq_zero dist_comm dist_triangle fun _ ↦
    let ⟨c, hc, hdist⟩ := hud
    ⟨c, hc, fun _ hyx ↦ (hdist hyx.symm).le⟩

/-- A space admitting a uniformly discrete compatible metric is discrete. -/
theorem discreteTopology {d : CompatibleMetric X}
    (hd : PaperLib.Metric.IsUniformlyDiscreteDist d) : DiscreteTopology X :=
  hd.discreteTopology d.isOpen_iff

end Operations

section Witnesses

/-- Explicit compatible discrete metric on `Bool`. -/
@[expose]
def boolStronglyRigidMetric : CompatibleMetric Bool :=
  ofDiscrete (fun a b : Bool ↦ if a = b then 0 else 1)
    (fun a ↦ by simp)
    (fun a b h ↦ by by_cases hab : a = b <;> simp_all)
    (fun a b ↦ by by_cases hab : a = b <;> simp [hab, eq_comm])
    (fun a b c ↦ by by_cases a = b <;> by_cases b = c <;> by_cases a = c <;> simp_all)
    (fun a ↦ ⟨1, zero_lt_one, fun b hb ↦ by simp [hb.symm]⟩)

/-- The discrete metric on `Bool` is strongly rigid. -/
theorem isStronglyRigid_boolStronglyRigidMetric :
    PaperLib.Metric.IsStronglyRigid boolStronglyRigidMetric := by
  intro x y u v heq hne
  have hxy : x ≠ y := fun h ↦ hne (h ▸ boolStronglyRigidMetric.dist_self x)
  have huv : u ≠ v := fun h ↦ hne (heq.trans (h ▸ boolStronglyRigidMetric.dist_self u))
  have h1 : ({x, y} : Set Bool) = Set.univ := by
    ext b; cases x <;> cases y <;> cases b <;> simp_all
  have h2 : ({u, v} : Set Bool) = Set.univ := by
    ext b; cases u <;> cases v <;> cases b <;> simp_all
  exact h1.trans h2.symm

/-- The discrete metric on `Bool` is not rigid (showing the three-point hypothesis in
`PaperLib.Metric.isRigid_of_isStronglyRigid` is sharp). -/
theorem not_isRigid_boolStronglyRigidMetric :
    ¬ PaperLib.Metric.IsRigid boolStronglyRigidMetric := by
  intro hrig
  have hid := hrig (Equiv.swap false true) fun a b ↦ by
    cases a <;> cases b <;> simp [boolStronglyRigidMetric]
  have hf : Equiv.swap false true false = Equiv.refl Bool false :=
    congrArg (fun f : Bool ≃ Bool ↦ f false) hid
  simp at hf

/-- The standard compatible metric on `ℤ` is not strongly rigid. -/
theorem not_isStronglyRigid_ofSelf_int :
    ¬ PaperLib.Metric.IsStronglyRigid (ofSelf ℤ) := by
  intro hsr
  have heq : ofSelf ℤ (0 : ℤ) 1 = ofSelf ℤ 1 2 := by
    simp only [ofSelf_apply, Int.dist_eq]
    norm_num
  have hne : ofSelf ℤ (0 : ℤ) 1 ≠ 0 := by
    simp only [ofSelf_apply, Int.dist_eq]
    norm_num
  have hpair := hsr heq hne
  have h0 : (0 : ℤ) ∈ ({(1 : ℤ), 2} : Set ℤ) := hpair ▸ (by simp)
  simp at h0

/-- The standard compatible metric on `ℝ` is complete. -/
theorem isComplete_ofSelf_real : (ofSelf ℝ).IsComplete := by
  rw [isComplete_iff]
  let m : MetricSpace ℝ := (ofSelf ℝ).toMetricSpace
  have heq : m.toUniformSpace = (inferInstance : UniformSpace ℝ) := by
    refine UniformSpace.ext ?_
    rw [@PseudoMetricSpace.uniformity_dist ℝ m.toPseudoMetricSpace,
      @PseudoMetricSpace.uniformity_dist ℝ inferInstance]
    rfl
  change @CompleteSpace ℝ m.toUniformSpace
  rw [heq]
  infer_instance

/-- The standard compatible metric on `ℝ` is proper. -/
theorem isProper_ofSelf_real : (ofSelf ℝ).IsProper := by
  rw [isProper_iff]
  intro x r
  convert isCompact_Icc (a := x - r) (b := x + r) using 1
  ext y
  simp only [mem_ofPred_eq, mem_Icc, ofSelf_apply, Real.dist_eq, abs_sub_le_iff]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

end Witnesses

end CompatibleMetric

end PaperLib.TopologicalSpace
