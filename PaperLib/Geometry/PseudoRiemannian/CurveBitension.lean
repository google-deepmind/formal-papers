module

public import TauCeti.Geometry.Manifold.Riemannian.LieGroup.LeftInvariant
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.NondegenerateMetric
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity
public import TauCeti.LinearAlgebra.BilinearForm.CausalCharacter

import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

/-!
# Causal Character, Left-Invariant Nondegenerate Metrics, and Curve Bitension

Domain-agnostic pseudo-Riemannian infrastructure for causal classification of tangent vectors and
curves (built on `TauCeti.LinearAlgebra.BilinearForm.CausalCharacter`), left-invariant
nondegenerate metrics and Milnor's Koszul formula on Lie groups, and higher-order covariant
calculus (tension, bitension, harmonicity, and biharmonicity) along curves on smooth manifolds.

## Main declarations

- `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsSpacelikeAt`,
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsTimelikeAt`,
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsNullAt`,
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsCausalAt`,
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsNonNullAt`
- `TauCeti.Manifold.IsConstantSpeedCurveWithin`, `TauCeti.Manifold.IsConstantSpeedCurve`,
  `TauCeti.Manifold.IsUnitSpeedCurveWithin`, `TauCeti.Manifold.IsUnitSpeedCurve`,
  `IsMetricCompatible.apply_accelerationWithin_curveVelocityWithin_eq_zero`
- `TauCeti.Manifold.leftInvariantNondegenerateMetric`,
  `TauCeti.Manifold.eq_leftInvariantNondegenerateMetric`,
  `TauCeti.Manifold.leftInvariantNondegenerateMetric_mfderiv_mul_left`,
  `IsLeviCivitaConnection.two_apply_mulInvariantVectorField`,
  `IsLeviCivitaConnection.apply_mulInvariantVectorField_eq`
- `TauCeti.Manifold.curveTensionWithin`, `TauCeti.Manifold.curveTension`,
  `TauCeti.Manifold.curveBitensionWithin`, `TauCeti.Manifold.curveBitension`,
  `TauCeti.Manifold.IsHarmonicCurveWithin`, `TauCeti.Manifold.IsHarmonicCurve`,
  `TauCeti.Manifold.IsBiharmonicCurveWithin`, `TauCeti.Manifold.IsBiharmonicCurve`,
  `TauCeti.Manifold.IsHarmonicCurveWithin.isBiharmonicCurveWithin`
- `TauCeti.Manifold.curveTensionWithin_leviCivita_model_space`,
  `TauCeti.Manifold.curveBitensionWithin_leviCivita_model_space`,
  `TauCeti.Manifold.exists_causal_witnesses_fin3`,
  `TauCeti.Manifold.exists_isUnitSpeedCurve_isHarmonicCurve_euclidean3`,
  `TauCeti.Manifold.exists_isBiharmonicCurve_not_isHarmonicCurve_euclidean3`,
  `TauCeti.Manifold.exists_isUnitSpeedCurve_not_isBiharmonicCurve_euclidean3`
-/

public section

open Bundle CovariantDerivative Filter Manifold Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold

/-! ### 1. Causal Character of Tangent Vectors and Curves -/

namespace ContMDiffNondegenerateMetric

section ManifoldCausal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- A tangent vector `v` at `x` is *spacelike* with respect to `g` if `0 < g x v v` or `v = 0`
(O'Neill's convention, matching `LinearMap.BilinForm.IsSpacelike`). -/
def IsSpacelikeAt (x : M) (v : TangentSpace I x) : Prop := (g x).toBilinForm.IsSpacelike v

/-- A tangent vector `v` at `x` is *timelike* with respect to `g` if `g x v v < 0`. -/
def IsTimelikeAt (x : M) (v : TangentSpace I x) : Prop := (g x).toBilinForm.IsTimelike v

/-- A tangent vector `v` at `x` is *null* (or lightlike) with respect to `g` if `g x v v = 0`
and `v ≠ 0`. -/
def IsNullAt (x : M) (v : TangentSpace I x) : Prop := (g x).toBilinForm.IsNull v

/-- A tangent vector `v` at `x` is *causal* with respect to `g` if it is timelike or null. -/
def IsCausalAt (x : M) (v : TangentSpace I x) : Prop := (g x).toBilinForm.IsCausal v

/-- A tangent vector `v` at `x` is *non-null* with respect to `g` if `g x v v ≠ 0`. -/
def IsNonNullAt (x : M) (v : TangentSpace I x) : Prop := g x v v ≠ 0

theorem isSpacelikeAt_def (x : M) (v : TangentSpace I x) :
    g.IsSpacelikeAt x v ↔ (g x).toBilinForm.IsSpacelike v := Iff.rfl

theorem isTimelikeAt_def (x : M) (v : TangentSpace I x) :
    g.IsTimelikeAt x v ↔ (g x).toBilinForm.IsTimelike v := Iff.rfl

theorem isNullAt_def (x : M) (v : TangentSpace I x) :
    g.IsNullAt x v ↔ (g x).toBilinForm.IsNull v := Iff.rfl

theorem isCausalAt_def (x : M) (v : TangentSpace I x) :
    g.IsCausalAt x v ↔ (g x).toBilinForm.IsCausal v := Iff.rfl

theorem isNonNullAt_def (x : M) (v : TangentSpace I x) : g.IsNonNullAt x v ↔ g x v v ≠ 0 :=
  Iff.rfl

@[simp, grind =]
theorem isSpacelikeAt_iff (x : M) (v : TangentSpace I x) :
    g.IsSpacelikeAt x v ↔ 0 < g x v v ∨ v = 0 :=
  LinearMap.BilinForm.isSpacelike_iff

@[simp, grind =]
theorem isTimelikeAt_iff (x : M) (v : TangentSpace I x) : g.IsTimelikeAt x v ↔ g x v v < 0 :=
  LinearMap.BilinForm.isTimelike_iff

@[simp, grind =]
theorem isNullAt_iff (x : M) (v : TangentSpace I x) :
    g.IsNullAt x v ↔ g x v v = 0 ∧ v ≠ 0 :=
  LinearMap.BilinForm.isNull_iff

@[simp, grind =]
theorem isCausalAt_iff (x : M) (v : TangentSpace I x) :
    g.IsCausalAt x v ↔ g x v v ≤ 0 ∧ v ≠ 0 :=
  LinearMap.BilinForm.isCausal_iff

@[simp, grind =]
theorem isNonNullAt_iff (x : M) (v : TangentSpace I x) : g.IsNonNullAt x v ↔ g x v v ≠ 0 :=
  Iff.rfl

/-- **Causal trichotomy** for a smooth nondegenerate metric: every tangent vector is spacelike,
timelike, or null. -/
theorem isSpacelikeAt_or_isTimelikeAt_or_isNullAt (x : M) (v : TangentSpace I x) :
    g.IsSpacelikeAt x v ∨ g.IsTimelikeAt x v ∨ g.IsNullAt x v := by
  rcases (g x).toBilinForm.isCausal_or_isSpacelike v with hc | hsp
  · rcases LinearMap.BilinForm.isCausal_iff_or.mp hc with htl | hnl
    · exact Or.inr (Or.inl htl)
    · exact Or.inr (Or.inr hnl)
  · exact Or.inl hsp

theorem isNonNullAt_iff_isSpacelikeAt_and_ne_zero_or_isTimelikeAt (x : M) (v : TangentSpace I x) :
    g.IsNonNullAt x v ↔ (g.IsSpacelikeAt x v ∧ v ≠ 0) ∨ g.IsTimelikeAt x v := by
  constructor
  · intro hv
    have hv0 : v ≠ 0 := by rintro rfl; simp [isNonNullAt_iff] at hv
    rcases lt_or_gt_of_ne hv with hlt | hgt
    · exact Or.inr ((g.isTimelikeAt_iff x v).mpr hlt)
    · exact Or.inl ⟨(g.isSpacelikeAt_iff x v).mpr (Or.inl hgt), hv0⟩
  · rintro (⟨hsp, hv0⟩ | htl)
    · rcases (g.isSpacelikeAt_iff x v).mp hsp with hpos | rfl
      · exact hpos.ne'
      · exact absurd rfl hv0
    · exact ((g.isTimelikeAt_iff x v).mp htl).ne

theorem isSpacelikeAt_zero (x : M) : g.IsSpacelikeAt x 0 :=
  (g x).toBilinForm.isSpacelike_zero

theorem not_isTimelikeAt_zero (x : M) : ¬ g.IsTimelikeAt x 0 :=
  (g x).toBilinForm.not_isTimelike_zero

theorem not_isNullAt_zero (x : M) : ¬ g.IsNullAt x 0 :=
  (g x).toBilinForm.not_isNull_zero

theorem not_isCausalAt_zero (x : M) : ¬ g.IsCausalAt x 0 :=
  (g x).toBilinForm.not_isCausal_zero

variable {g} {x : M} {v : TangentSpace I x}

theorem IsSpacelikeAt.not_isTimelikeAt (hv : g.IsSpacelikeAt x v) : ¬ g.IsTimelikeAt x v :=
  fun h ↦ h.not_isSpacelike hv

theorem IsSpacelikeAt.not_isNullAt (hv : g.IsSpacelikeAt x v) : ¬ g.IsNullAt x v :=
  fun h ↦ h.not_isSpacelike hv

theorem IsTimelikeAt.not_isSpacelikeAt (hv : g.IsTimelikeAt x v) : ¬ g.IsSpacelikeAt x v :=
  LinearMap.BilinForm.IsTimelike.not_isSpacelike hv

theorem IsTimelikeAt.not_isNullAt (hv : g.IsTimelikeAt x v) : ¬ g.IsNullAt x v :=
  LinearMap.BilinForm.IsTimelike.not_isNull hv

theorem IsTimelikeAt.isCausalAt (hv : g.IsTimelikeAt x v) : g.IsCausalAt x v :=
  LinearMap.BilinForm.IsTimelike.isCausal hv

theorem IsNullAt.not_isSpacelikeAt (hv : g.IsNullAt x v) : ¬ g.IsSpacelikeAt x v :=
  LinearMap.BilinForm.IsNull.not_isSpacelike hv

theorem IsNullAt.not_isTimelikeAt (hv : g.IsNullAt x v) : ¬ g.IsTimelikeAt x v :=
  fun h ↦ h.not_isNullAt hv

theorem IsNullAt.isCausalAt (hv : g.IsNullAt x v) : g.IsCausalAt x v :=
  LinearMap.BilinForm.IsNull.isCausal hv

theorem IsCausalAt.not_isSpacelikeAt (hv : g.IsCausalAt x v) : ¬ g.IsSpacelikeAt x v :=
  LinearMap.BilinForm.IsCausal.not_isSpacelike hv

theorem IsSpacelikeAt.isNonNullAt (hv : g.IsSpacelikeAt x v) (hv0 : v ≠ 0) : g.IsNonNullAt x v :=
  (g.isNonNullAt_iff_isSpacelikeAt_and_ne_zero_or_isTimelikeAt x v).mpr (Or.inl ⟨hv, hv0⟩)

theorem IsTimelikeAt.isNonNullAt (hv : g.IsTimelikeAt x v) : g.IsNonNullAt x v :=
  ((g.isTimelikeAt_iff x v).mp hv).ne

theorem IsNonNullAt.ne_zero (hv : g.IsNonNullAt x v) : v ≠ 0 := by
  rintro rfl; exact hv (by simp)

theorem IsNonNullAt.not_isNullAt (hv : g.IsNonNullAt x v) : ¬ g.IsNullAt x v :=
  fun h ↦ hv ((g.isNullAt_iff x v).mp h).1

end ManifoldCausal

end ContMDiffNondegenerateMetric

section CurveCausal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- A curve `γ : ℝ → M` has *constant squared speed* `c` on `s` with respect to `g` if
`g (γ t) (γ'(t)) (γ'(t)) = c` for all `t ∈ s`. -/
def IsConstantSpeedCurveWithin (γ : ℝ → M) (s : Set ℝ) (c : ℝ) : Prop :=
  ∀ t ∈ s, g (γ t) (curveVelocityWithin I γ s t) (curveVelocityWithin I γ s t) = c

/-- A curve `γ : ℝ → M` has *constant squared speed* `c` on `ℝ` with respect to `g`. -/
def IsConstantSpeedCurve (γ : ℝ → M) (c : ℝ) : Prop :=
  IsConstantSpeedCurveWithin g γ Set.univ c

/-- A curve `γ : ℝ → M` is *unit-speed* of causal sign `ε` on `s` with respect to `g` if
`ε ^ 2 = 1` (so `ε = 1` or `ε = -1`) and `g (γ t) (γ'(t)) (γ'(t)) = ε` for all `t ∈ s`. -/
def IsUnitSpeedCurveWithin (γ : ℝ → M) (s : Set ℝ) (ε : ℝ) : Prop :=
  ε ^ 2 = 1 ∧
    ∀ t ∈ s, g (γ t) (curveVelocityWithin I γ s t) (curveVelocityWithin I γ s t) = ε

/-- A curve `γ : ℝ → M` is *unit-speed* of causal sign `ε` on `ℝ` with respect to `g`. -/
def IsUnitSpeedCurve (γ : ℝ → M) (ε : ℝ) : Prop :=
  IsUnitSpeedCurveWithin g γ Set.univ ε

theorem isConstantSpeedCurveWithin_def (γ : ℝ → M) (s : Set ℝ) (c : ℝ) :
    IsConstantSpeedCurveWithin g γ s c ↔
      ∀ t ∈ s, g (γ t) (curveVelocityWithin I γ s t) (curveVelocityWithin I γ s t) = c := Iff.rfl

@[simp, grind =]
theorem isConstantSpeedCurveWithin_iff (γ : ℝ → M) (s : Set ℝ) (c : ℝ) :
    IsConstantSpeedCurveWithin g γ s c ↔
      ∀ t ∈ s, g (γ t) (curveVelocityWithin I γ s t) (curveVelocityWithin I γ s t) = c := Iff.rfl

theorem isConstantSpeedCurveWithin_univ (γ : ℝ → M) (c : ℝ) :
    IsConstantSpeedCurveWithin g γ Set.univ c ↔ IsConstantSpeedCurve g γ c := Iff.rfl

theorem isConstantSpeedCurve_def (γ : ℝ → M) (c : ℝ) :
    IsConstantSpeedCurve g γ c ↔ IsConstantSpeedCurveWithin g γ Set.univ c := Iff.rfl

@[simp, grind =]
theorem isConstantSpeedCurve_iff (γ : ℝ → M) (c : ℝ) :
    IsConstantSpeedCurve g γ c ↔
      ∀ t : ℝ, g (γ t) (curveVelocity I γ t) (curveVelocity I γ t) = c := by
  simp [IsConstantSpeedCurve, curveVelocityWithin_univ]

theorem isUnitSpeedCurveWithin_def (γ : ℝ → M) (s : Set ℝ) (ε : ℝ) :
    IsUnitSpeedCurveWithin g γ s ε ↔
      ε ^ 2 = 1 ∧
        ∀ t ∈ s, g (γ t) (curveVelocityWithin I γ s t) (curveVelocityWithin I γ s t) = ε := Iff.rfl

@[simp, grind =]
theorem isUnitSpeedCurveWithin_iff (γ : ℝ → M) (s : Set ℝ) (ε : ℝ) :
    IsUnitSpeedCurveWithin g γ s ε ↔
      ε ^ 2 = 1 ∧
        ∀ t ∈ s, g (γ t) (curveVelocityWithin I γ s t) (curveVelocityWithin I γ s t) = ε := Iff.rfl

theorem isUnitSpeedCurveWithin_univ (γ : ℝ → M) (ε : ℝ) :
    IsUnitSpeedCurveWithin g γ Set.univ ε ↔ IsUnitSpeedCurve g γ ε := Iff.rfl

theorem isUnitSpeedCurve_def (γ : ℝ → M) (ε : ℝ) :
    IsUnitSpeedCurve g γ ε ↔ IsUnitSpeedCurveWithin g γ Set.univ ε := Iff.rfl

@[simp, grind =]
theorem isUnitSpeedCurve_iff (γ : ℝ → M) (ε : ℝ) :
    IsUnitSpeedCurve g γ ε ↔
      ε ^ 2 = 1 ∧ ∀ t : ℝ, g (γ t) (curveVelocity I γ t) (curveVelocity I γ t) = ε := by
  simp [IsUnitSpeedCurve, curveVelocityWithin_univ]

variable {g} {γ : ℝ → M} {s : Set ℝ} {c ε : ℝ}

theorem IsUnitSpeedCurveWithin.sq_eq_one (h : IsUnitSpeedCurveWithin g γ s ε) : ε ^ 2 = 1 := h.1

theorem IsUnitSpeedCurveWithin.eq_one_or_eq_neg_one (h : IsUnitSpeedCurveWithin g γ s ε) :
    ε = 1 ∨ ε = -1 := sq_eq_one_iff.mp h.1

theorem IsUnitSpeedCurveWithin.isConstantSpeedCurveWithin (h : IsUnitSpeedCurveWithin g γ s ε) :
    IsConstantSpeedCurveWithin g γ s ε := h.2

theorem IsUnitSpeedCurve.isConstantSpeedCurve (h : IsUnitSpeedCurve g γ ε) :
    IsConstantSpeedCurve g γ ε := h.2

theorem IsUnitSpeedCurveWithin.isNonNullAt (h : IsUnitSpeedCurveWithin g γ s ε) {t : ℝ}
    (ht : t ∈ s) : g.IsNonNullAt (γ t) (curveVelocityWithin I γ s t) := by
  rw [ContMDiffNondegenerateMetric.isNonNullAt_iff, h.2 t ht]
  have hsq := h.1
  intro hε; rw [hε] at hsq; norm_num at hsq

theorem IsConstantSpeedCurveWithin.mono {u : Set ℝ} (h : IsConstantSpeedCurveWithin g γ s c)
    (hu : UniqueDiffOn ℝ u) (hus : u ⊆ s) (hγ : MDifferentiableOn 𝓘(ℝ, ℝ) I γ s) :
    IsConstantSpeedCurveWithin g γ u c := fun t ht ↦ by
  rw [curveVelocityWithin_subset hus (hu t ht) (hγ t (hus ht))]; exact h t (hus ht)

theorem IsUnitSpeedCurveWithin.mono {u : Set ℝ} (h : IsUnitSpeedCurveWithin g γ s ε)
    (hu : UniqueDiffOn ℝ u) (hus : u ⊆ s) (hγ : MDifferentiableOn 𝓘(ℝ, ℝ) I γ s) :
    IsUnitSpeedCurveWithin g γ u ε :=
  ⟨h.1, h.isConstantSpeedCurveWithin.mono hu hus hγ⟩

end CurveCausal

namespace ContMDiffNondegenerateMetric

section Orthogonality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}

/-- **Orthogonality of acceleration to velocity for constant-speed curves.** If `cov` is
compatible with a nondegenerate metric `g`, `γ` is `C²` on a set `s` with unique derivatives, and
`g (γ t) (γ'(t)) (γ'(t))` is constant on `s`, then the covariant acceleration `D_t γ'` is
everywhere `g`-orthogonal to the velocity `γ'` on `s`. -/
theorem IsMetricCompatible.apply_accelerationWithin_curveVelocityWithin_eq_zero
    (h : g.IsMetricCompatible cov) {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    {γ : ℝ → M} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ s) {c : ℝ}
    (hconst : ∀ t ∈ s,
      g (γ t) (curveVelocityWithin I γ s t) (curveVelocityWithin I γ s t) = c) :
    ∀ t ∈ s, g (γ t) (accelerationWithin cov γ s t) (curveVelocityWithin I γ s t) = 0 := by
  intro t ht
  have hcoord : DifferentiableWithinAt ℝ
      (sectionCoord ℝ (F := E) γ (curveVelocityWithin I γ s) (γ t)) s t :=
    differentiableWithinAt_sectionCoord_curveVelocityWithin γ hs hγ ht
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t))
  have hprod := h.hasDerivWithinAt_apply_alongCurveWithin
    ((hγ.mdifferentiableOn (by norm_num)) t ht) hcoord hcoord
  have hzero : HasDerivWithinAt
      (fun r ↦ g (γ r) (curveVelocityWithin I γ s r) (curveVelocityWithin I γ s r)) 0 s t :=
    (hasDerivWithinAt_const t s c).congr (fun r hr ↦ hconst r hr) (hconst t ht)
  have hsum := (hs t ht).eq_deriv s hprod hzero
  rw [← accelerationWithin_def,
    g.apply_comm (γ t) (curveVelocityWithin I γ s t) (accelerationWithin cov γ s t)] at hsum
  linarith

/-- Along a `C²` curve of constant squared speed for a compatible nondegenerate metric `g`, the
unrestricted covariant acceleration is everywhere `g`-orthogonal to the velocity. -/
theorem IsMetricCompatible.apply_acceleration_curveVelocity_eq_zero
    (h : g.IsMetricCompatible cov) {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I 2 γ)
    {c : ℝ} (hconst : ∀ t, g (γ t) (curveVelocity I γ t) (curveVelocity I γ t) = c) (t : ℝ) :
    g (γ t) (acceleration cov γ t) (curveVelocity I γ t) = 0 := by
  have hconst' : ∀ r ∈ Set.univ,
      g (γ r) (curveVelocityWithin I γ Set.univ r) (curveVelocityWithin I γ Set.univ r) = c :=
    fun r _ ↦ by rw [curveVelocityWithin_univ]; exact hconst r
  simpa only [accelerationWithin_univ, curveVelocityWithin_univ] using
    h.apply_accelerationWithin_curveVelocityWithin_eq_zero uniqueDiffOn_univ hγ.contMDiffOn
      hconst' t (Set.mem_univ t)

end Orthogonality

end ContMDiffNondegenerateMetric

/-! ### 2. Left-Invariant Nondegenerate Metrics & Milnor Koszul Formula on Lie Groups -/

section LeftInvariant

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

/-- The **left-invariant smooth nondegenerate metric** on a smooth Lie group determined by a
symmetric nondegenerate continuous bilinear form `b` on its Lie algebra `T₁G`. -/
def leftInvariantNondegenerateMetric
    (b : TangentSpace I (1 : G) →L[ℝ] TangentSpace I (1 : G) →L[ℝ] ℝ)
    (hsymm : b.toBilinForm.IsSymm) (hnd : b.toBilinForm.Nondegenerate) :
    ContMDiffNondegenerateMetric (I := I) (M := G) :=
  have hmn : (∞ : ℕ∞ω) + 1 ≤ ∞ := by simp
  { toContMDiffSection :=
      ⟨TauCeti.leftInvariantBilinearForm b,
        TauCeti.contMDiff_leftInvariantBilinearForm (m := ∞) (n := ∞) hmn b⟩
    symm := fun x ↦ ⟨fun v w ↦ by
      change TauCeti.leftInvariantBilinearForm b x v w = TauCeti.leftInvariantBilinearForm b x w v
      rw [TauCeti.leftInvariantBilinearForm_apply, TauCeti.leftInvariantBilinearForm_apply]
      exact hsymm.eq _ _⟩
    nondegenerate := fun x ↦ by
      have : ContMDiffMul I 1 G := ContMDiffMul.of_le (n := ∞) (by simp)
      -- Left translation by `x` and `x⁻¹` give inverse linear maps between `T₁G` and `T_x G`.
      let e : TangentSpace I (1 : G) ≃ₗ[ℝ] TangentSpace I x :=
        { toFun := fun a ↦ mulInvariantVectorField a x
          invFun := mfderiv I I (x⁻¹ * ·) x
          left_inv := fun a ↦ TauCeti.mfderiv_inv_mul_mulInvariantVectorField a x
          right_inv := fun v ↦ TauCeti.mulInvariantVectorField_mfderiv_inv_mul v
          map_add' := fun a a' ↦ by rw [mulInvariantVectorField_add, Pi.add_apply]
          map_smul' := fun r a ↦ by rw [mulInvariantVectorField_smul, Pi.smul_apply]; rfl }
      have hcongr : (TauCeti.leftInvariantBilinearForm b x).toBilinForm =
          LinearMap.BilinForm.congr e b.toBilinForm := by
        ext v w
        simp only [ContinuousLinearMap.toBilinForm_apply, TauCeti.leftInvariantBilinearForm_apply,
          LinearMap.BilinForm.congr_apply]
        rfl
      change (TauCeti.leftInvariantBilinearForm b x).toBilinForm.Nondegenerate
      rw [hcongr]
      exact hnd.congr e }

variable (b : TangentSpace I (1 : G) →L[ℝ] TangentSpace I (1 : G) →L[ℝ] ℝ)
  (hsymm : b.toBilinForm.IsSymm) (hnd : b.toBilinForm.Nondegenerate)

@[simp low]
theorem leftInvariantNondegenerateMetric_apply (x : G) (v w : TangentSpace I x) :
    leftInvariantNondegenerateMetric b hsymm hnd x v w =
      b (mfderiv I I (x⁻¹ * ·) x v) (mfderiv I I (x⁻¹ * ·) x w) :=
  TauCeti.leftInvariantBilinearForm_apply b x v w

@[simp]
theorem leftInvariantNondegenerateMetric_one :
    leftInvariantNondegenerateMetric b hsymm hnd 1 = b := by
  ext v w
  rw [leftInvariantNondegenerateMetric_apply, show ((1 : G)⁻¹ * ·) = id by funext y; simp,
    mfderiv_id]
  rfl

@[simp]
theorem leftInvariantNondegenerateMetric_mulInvariantVectorField (x : G)
    (a c : TangentSpace I (1 : G)) :
    leftInvariantNondegenerateMetric b hsymm hnd x
        (mulInvariantVectorField a x) (mulInvariantVectorField c x) = b a c := by
  have : ContMDiffMul I 1 G := ContMDiffMul.of_le (n := ∞) (by simp)
  rw [leftInvariantNondegenerateMetric_apply, TauCeti.mfderiv_inv_mul_mulInvariantVectorField,
    TauCeti.mfderiv_inv_mul_mulInvariantVectorField]

/-- Left translations preserve the left-invariant nondegenerate metric of `b`. -/
theorem leftInvariantNondegenerateMetric_mfderiv_mul_left (g x : G) (v w : TangentSpace I x) :
    leftInvariantNondegenerateMetric b hsymm hnd (g * x)
        (mfderiv I I (g * ·) x v) (mfderiv I I (g * ·) x w) =
      leftInvariantNondegenerateMetric b hsymm hnd x v w := by
  have : ContMDiffMul I 1 G := ContMDiffMul.of_le (n := ∞) (by simp)
  obtain ⟨a, rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq v
  obtain ⟨c, rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq w
  rw [mfderiv_mul_left_mulInvariantVectorField, mfderiv_mul_left_mulInvariantVectorField,
    leftInvariantNondegenerateMetric_mulInvariantVectorField,
    leftInvariantNondegenerateMetric_mulInvariantVectorField]

/-- A smooth nondegenerate metric on a Lie group in which left-invariant vector fields have
constant pairing `b a c` equals `TauCeti.Manifold.leftInvariantNondegenerateMetric b hsymm hnd`. -/
theorem eq_leftInvariantNondegenerateMetric
    (g : ContMDiffNondegenerateMetric (I := I) (M := G))
    (hg : ∀ (x : G) (a c : TangentSpace I (1 : G)),
      g x (mulInvariantVectorField a x) (mulInvariantVectorField c x) = b a c) :
    g = leftInvariantNondegenerateMetric b hsymm hnd := by
  have : ContMDiffMul I 1 G := ContMDiffMul.of_le (n := ∞) (by simp)
  ext x v w
  obtain ⟨a, rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq v
  obtain ⟨c, rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq w
  rw [hg, leftInvariantNondegenerateMetric_mulInvariantVectorField]

end LeftInvariant

namespace ContMDiffNondegenerateMetric

section MilnorKoszul

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {g : ContMDiffNondegenerateMetric (I := I) (M := G)}
  {cov : CovariantDerivative I E (fun x : G ↦ TangentSpace I x)}

/-- **Milnor's indefinite Koszul formula** on left-invariant vector fields: if `cov` is a
Levi-Civita connection of a left-invariant nondegenerate metric `g`, then
`2 g(∇_{X_a} X_b, X_c) = g₁([a, b], c) - g₁([b, c], a) + g₁([c, a], b)`. -/
theorem IsLeviCivitaConnection.two_apply_mulInvariantVectorField
    (hcov : g.IsLeviCivitaConnection cov)
    (hL : ∀ (x : G) (a c : GroupLieAlgebra I G),
      g x (mulInvariantVectorField a x) (mulInvariantVectorField c x) = g 1 a c)
    (a b c : GroupLieAlgebra I G) (x : G) :
    2 * g x (cov (mulInvariantVectorField b) x (mulInvariantVectorField a x))
        (mulInvariantVectorField c x) =
      g 1 ⁅a, b⁆ c - g 1 ⁅b, c⁆ a + g 1 ⁅c, a⁆ b := by
  have : LieGroup I 3 G := LieGroup.of_le (n := ∞) (by simp)
  refine (hcov.two_apply_eq_koszul (mdifferentiableAt_mulInvariantVectorField a)
    (mdifferentiableAt_mulInvariantVectorField b)
    (mdifferentiableAt_mulInvariantVectorField c)).trans ?_
  rw [g.koszul_apply, ← mulInvariantVectorField_mlieBracket a b,
    ← mulInvariantVectorField_mlieBracket a c,
    ← mulInvariantVectorField_mlieBracket b c]
  simp only [hL, mvfderiv_const, zero_apply, ← GroupLieAlgebra.bracket_def]
  rw [← lie_skew c a, map_neg, neg_apply]
  ring

/-- Nondegeneracy determination of the Levi-Civita connection on left-invariant vector fields:
if `c ∈ GroupLieAlgebra I G` satisfies the Milnor Koszul identity against all `d`, then
`∇_{X_a} X_b = X_c` everywhere. -/
theorem IsLeviCivitaConnection.apply_mulInvariantVectorField_eq
    (hcov : g.IsLeviCivitaConnection cov)
    (hL : ∀ (x : G) (a c : GroupLieAlgebra I G),
      g x (mulInvariantVectorField a x) (mulInvariantVectorField c x) = g 1 a c)
    {a b c : GroupLieAlgebra I G}
    (hc : ∀ d : GroupLieAlgebra I G,
      2 * g 1 c d = g 1 ⁅a, b⁆ d - g 1 ⁅b, d⁆ a + g 1 ⁅d, a⁆ b)
    (x : G) :
    cov (mulInvariantVectorField b) x (mulInvariantVectorField a x) =
      mulInvariantVectorField c x := by
  have : ContMDiffMul I 1 G := ContMDiffMul.of_le (n := ∞) (by simp)
  rw [← sub_eq_zero]
  refine (g.nondegenerate x).1 _ fun u ↦ ?_
  obtain ⟨d, rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq u
  have h1 := hcov.two_apply_mulInvariantVectorField hL a b d x
  have h2 := hc d
  have h3 := hL x c d
  rw [ContinuousLinearMap.toBilinForm_apply, map_sub, sub_apply]
  linarith

end MilnorKoszul

end ContMDiffNondegenerateMetric

/-! ### 3. Tension, Bitension, Harmonic Curves, and Biharmonic Curves -/

section CurveTension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]

variable (I) (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))

/-- The **tension field** `τ(γ) = D_t γ'` of a curve `γ : ℝ → M` within a parameter set `s`,
equal to its covariant acceleration `CovariantDerivative.accelerationWithin`. -/
def curveTensionWithin (γ : ℝ → M) (s : Set ℝ) (t : ℝ) : TangentSpace I (γ t) :=
  CovariantDerivative.accelerationWithin cov γ s t

/-- The unrestricted **tension field** `τ(γ) = D_t γ'` of a curve `γ : ℝ → M`. -/
def curveTension (γ : ℝ → M) (t : ℝ) : TangentSpace I (γ t) :=
  curveTensionWithin I cov γ Set.univ t

theorem curveTensionWithin_def (γ : ℝ → M) (s : Set ℝ) (t : ℝ) :
    curveTensionWithin I cov γ s t = CovariantDerivative.accelerationWithin cov γ s t := by rfl

@[simp]
theorem curveTensionWithin_univ (γ : ℝ → M) (t : ℝ) :
    curveTensionWithin I cov γ Set.univ t = curveTension I cov γ t := by rfl

theorem curveTension_def (γ : ℝ → M) (t : ℝ) :
    curveTension I cov γ t = CovariantDerivative.acceleration cov γ t := by
  rw [← curveTensionWithin_univ, curveTensionWithin_def, accelerationWithin_univ]

@[simp]
theorem curveTensionWithin_const (x : M) (s : Set ℝ) (t : ℝ) :
    curveTensionWithin I cov (fun _ : ℝ ↦ x) s t = 0 := by
  rw [curveTensionWithin_def]; exact CovariantDerivative.accelerationWithin_const cov x s t

@[simp]
theorem curveTension_const (x : M) (t : ℝ) :
    curveTension I cov (fun _ : ℝ ↦ x) t = 0 := by
  rw [← curveTensionWithin_univ, curveTensionWithin_const]

theorem curveTensionWithin_of_mem_nhds {γ : ℝ → M} {s : Set ℝ} {t : ℝ} (hs : s ∈ 𝓝 t) :
    curveTensionWithin I cov γ s t = curveTension I cov γ t := by
  rw [curveTensionWithin_def, curveTension_def]
  exact CovariantDerivative.accelerationWithin_of_mem_nhds cov γ hs

variable {I}

private theorem eventually_eqOn_nhdsWithin {α : Type*} {γ₁ γ₂ : ℝ → α} {s : Set ℝ} {t : ℝ}
    (h : γ₁ =ᶠ[𝓝[s] t] γ₂) : ∀ᶠ r in 𝓝[s] t, γ₁ =ᶠ[𝓝[s] r] γ₂ ∧ γ₁ r = γ₂ r := by
  obtain ⟨U, hUsub, hUopen, htU⟩ := mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
  refine Filter.eventually_of_mem (inter_mem_nhdsWithin s (hUopen.mem_nhds htU))
    fun r ⟨hrs, hrU⟩ ↦
      ⟨Filter.eventually_of_mem (inter_mem_nhdsWithin s (hUopen.mem_nhds hrU))
          fun y ⟨hys, hyU⟩ ↦ hUsub hyU hys,
        hUsub hrU hrs⟩

private theorem mk_alongCurveWithin_congr_curve
    {γ₁ γ₂ : ℝ → M} {V₁ : ∀ y, TangentSpace I (γ₁ y)} {V₂ : ∀ y, TangentSpace I (γ₂ y)}
    {s : Set ℝ} {r : ℝ} (hγ : γ₁ =ᶠ[𝓝[s] r] γ₂) (hγr : γ₁ r = γ₂ r)
    (hV : (fun y ↦ TotalSpace.mk' E (γ₁ y) (V₁ y)) =ᶠ[𝓝[s] r]
      (fun y ↦ TotalSpace.mk' E (γ₂ y) (V₂ y)))
    (hVr : TotalSpace.mk' E (γ₁ r) (V₁ r) = TotalSpace.mk' E (γ₂ r) (V₂ r)) :
    TotalSpace.mk' E (γ₁ r) (alongCurveWithin cov γ₁ V₁ s r) =
      TotalSpace.mk' E (γ₂ r) (alongCurveWithin cov γ₂ V₂ s r) := by
  let x₀ : M := γ₂ r
  have hchart_ev : (extChartAt I x₀ ∘ γ₁) =ᶠ[𝓝[s] r] (extChartAt I x₀ ∘ γ₂) :=
    hγ.mono fun y hy ↦ congrArg (extChartAt I x₀) hy
  have hchart_r : (extChartAt I x₀ ∘ γ₁) r = (extChartAt I x₀ ∘ γ₂) r :=
    congrArg (extChartAt I x₀) hγr
  let readCoord : TangentBundle I M → E :=
    fun z ↦ (trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ z.proj z.snd
  have hcoord_ev : sectionCoord ℝ (F := E) γ₁ V₁ x₀ =ᶠ[𝓝[s] r] sectionCoord ℝ (F := E) γ₂ V₂ x₀ :=
    hV.mono fun y hy ↦ by simp only [sectionCoord_apply]; exact congrArg readCoord hy
  have hcoord_r : sectionCoord ℝ (F := E) γ₁ V₁ x₀ r = sectionCoord ℝ (F := E) γ₂ V₂ x₀ r := by
    simp only [sectionCoord_apply]; exact congrArg readCoord hVr
  have hin : alongCurveInChartWithin cov γ₁ V₁ s x₀ r =
      alongCurveInChartWithin cov γ₂ V₂ s x₀ r := by
    rw [alongCurveInChartWithin_apply, alongCurveInChartWithin_apply,
      hcoord_ev.derivWithin_eq hcoord_r, hchart_ev.derivWithin_eq hchart_r, hcoord_r, hγr]
  have hin' : alongCurveInChartWithin cov γ₁ V₁ s (γ₁ r) r =
      alongCurveInChartWithin cov γ₂ V₂ s (γ₂ r) r := by
    change alongCurveInChartWithin cov γ₁ V₁ s (γ₁ r) r =
      alongCurveInChartWithin cov γ₂ V₂ s x₀ r
    rw [← hin, hγr]
  have hlift (x₁ x₂ : M) (hx : x₁ = x₂) (w₁ w₂ : E) (hw : w₁ = w₂) :
      TotalSpace.mk' E x₁ ((trivializationAt E (TangentSpace I) x₁).symmL ℝ x₁ w₁) =
        TotalSpace.mk' E x₂ ((trivializationAt E (TangentSpace I) x₂).symmL ℝ x₂ w₂) := by
    subst hx; subst hw; rfl
  rw [alongCurveWithin_apply, alongCurveWithin_apply]
  exact hlift (γ₁ r) (γ₂ r) hγr _ _ hin'

omit [FiniteDimensional ℝ E] [IsManifold I 1 M]
  [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I] in
private theorem eq_tangentSpaceCast_of_mk_eq
    {x₁ x₂ : M} (hx : x₁ = x₂) {v₁ : TangentSpace I x₁} {v₂ : TangentSpace I x₂}
    (h : TotalSpace.mk' E x₁ v₁ = TotalSpace.mk' E x₂ v₂) :
    v₁ = tangentSpaceCast I x₂ x₁ v₂ :=
  eq_of_heq ((TotalSpace.ext_iff.mp h).2.trans (TauCeti.heq_tangentSpaceCast hx.symm v₂).symm)

omit [FiniteDimensional ℝ E] [IsManifold I 1 M]
  [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I] in
private theorem eq_zero_of_zero_eq_tangentSpaceCast
    {x₁ x₂ : M} (hx : x₁ = x₂) {v : TangentSpace I x₂}
    (h : (0 : TangentSpace I x₁) = tangentSpaceCast I x₂ x₁ v) : v = 0 := by
  subst hx; exact h.symm

private theorem mk_curveTensionWithin_congr
    {γ₁ γ₂ : ℝ → M} {s : Set ℝ} {t : ℝ} (h : γ₁ =ᶠ[𝓝[s] t] γ₂) (ht : γ₁ t = γ₂ t) :
    TotalSpace.mk' E (γ₁ t) (curveTensionWithin I cov γ₁ s t) =
      TotalSpace.mk' E (γ₂ t) (curveTensionWithin I cov γ₂ s t) := by
  have hvel : (fun y ↦ TotalSpace.mk' E (γ₁ y) (curveVelocityWithin I γ₁ s y)) =ᶠ[𝓝[s] t]
      (fun y ↦ TotalSpace.mk' E (γ₂ y) (curveVelocityWithin I γ₂ s y)) :=
    (eventually_eqOn_nhdsWithin h).mono fun _ ⟨hrev, hreq⟩ ↦ by
      simpa only [← curveVelocityLiftWithin_apply] using hrev.curveVelocityLiftWithin_eq hreq
  rw [curveTensionWithin_def, curveTensionWithin_def, accelerationWithin_def,
    accelerationWithin_def]
  exact mk_alongCurveWithin_congr_curve cov h ht hvel
    (by simpa only [← curveVelocityLiftWithin_apply] using h.curveVelocityLiftWithin_eq ht)

/-- Two curves agreeing on `𝓝[s] t` and at `t` have the same tension within `s` at `t`. -/
theorem curveTensionWithin_congr {γ₁ γ₂ : ℝ → M} {s : Set ℝ} {t : ℝ}
    (h : γ₁ =ᶠ[𝓝[s] t] γ₂) (ht : γ₁ t = γ₂ t) :
    curveTensionWithin I cov γ₁ s t =
      tangentSpaceCast I (γ₂ t) (γ₁ t) (curveTensionWithin I cov γ₂ s t) :=
  eq_tangentSpaceCast_of_mk_eq ht (mk_curveTensionWithin_congr cov h ht)

variable (I)

/-- A curve `γ : ℝ → M` is **harmonic** (a geodesic of `cov`) on `s` if its tension field
`curveTensionWithin` vanishes everywhere on `s`. -/
def IsHarmonicCurveWithin (γ : ℝ → M) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, curveTensionWithin I cov γ s t = 0

/-- A curve `γ : ℝ → M` is **harmonic** (an all-time geodesic of `cov`) if its tension field
vanishes everywhere on `ℝ`. -/
def IsHarmonicCurve (γ : ℝ → M) : Prop :=
  IsHarmonicCurveWithin I cov γ Set.univ

theorem isHarmonicCurveWithin_def (γ : ℝ → M) (s : Set ℝ) :
    IsHarmonicCurveWithin I cov γ s ↔ ∀ t ∈ s, curveTensionWithin I cov γ s t = 0 := Iff.rfl

@[simp, grind =]
theorem isHarmonicCurveWithin_iff (γ : ℝ → M) (s : Set ℝ) :
    IsHarmonicCurveWithin I cov γ s ↔ ∀ t ∈ s, curveTensionWithin I cov γ s t = 0 := Iff.rfl

theorem isHarmonicCurveWithin_univ (γ : ℝ → M) :
    IsHarmonicCurveWithin I cov γ Set.univ ↔ IsHarmonicCurve I cov γ := Iff.rfl

theorem isHarmonicCurve_def (γ : ℝ → M) :
    IsHarmonicCurve I cov γ ↔ IsHarmonicCurveWithin I cov γ Set.univ := Iff.rfl

@[simp, grind =]
theorem isHarmonicCurve_iff (γ : ℝ → M) :
    IsHarmonicCurve I cov γ ↔ ∀ t : ℝ, curveTension I cov γ t = 0 := by simp [IsHarmonicCurve]

variable {I cov}

theorem IsHarmonicCurveWithin.congr {γ₁ γ₂ : ℝ → M} {s : Set ℝ}
    (h : IsHarmonicCurveWithin I cov γ₁ s) (heq : Set.EqOn γ₁ γ₂ s) :
    IsHarmonicCurveWithin I cov γ₂ s := fun t ht ↦ by
  have hev : γ₁ =ᶠ[𝓝[s] t] γ₂ := Filter.eventually_of_mem self_mem_nhdsWithin heq
  have hcast := curveTensionWithin_congr cov hev (heq ht)
  rw [h t ht] at hcast
  exact eq_zero_of_zero_eq_tangentSpaceCast (heq ht) hcast

end CurveTension

section CurveBitension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
variable (I) (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
  [ContMDiffCovariantDerivative cov ∞]

/-- The **bitension field** `τ₂(γ) = D_t² τ(γ) - R(γ', τ(γ)) γ'` of a curve `γ : ℝ → M` within a
parameter set `s`, for a smooth covariant derivative `cov`. -/
def curveBitensionWithin (γ : ℝ → M) (s : Set ℝ) (t : ℝ) : TangentSpace I (γ t) :=
  CovariantDerivative.alongCurveWithin cov γ
      (CovariantDerivative.alongCurveWithin cov γ (curveTensionWithin I cov γ s) s) s t -
    cov.curvatureTensor (γ t) (curveVelocityWithin I γ s t)
      (curveTensionWithin I cov γ s t) (curveVelocityWithin I γ s t)

/-- The unrestricted **bitension field** `τ₂(γ) = D_t² τ(γ) - R(γ', τ(γ)) γ'` of `γ : ℝ → M`. -/
def curveBitension (γ : ℝ → M) (t : ℝ) : TangentSpace I (γ t) :=
  curveBitensionWithin I cov γ Set.univ t

theorem curveBitensionWithin_def (γ : ℝ → M) (s : Set ℝ) (t : ℝ) :
    curveBitensionWithin I cov γ s t =
      CovariantDerivative.alongCurveWithin cov γ
          (CovariantDerivative.alongCurveWithin cov γ (curveTensionWithin I cov γ s) s) s t -
        cov.curvatureTensor (γ t) (curveVelocityWithin I γ s t)
          (curveTensionWithin I cov γ s t) (curveVelocityWithin I γ s t) := by rfl

@[simp]
theorem curveBitensionWithin_univ (γ : ℝ → M) (t : ℝ) :
    curveBitensionWithin I cov γ Set.univ t = curveBitension I cov γ t := by rfl

theorem curveBitension_def (γ : ℝ → M) (t : ℝ) :
    curveBitension I cov γ t =
      CovariantDerivative.alongCurve cov γ
          (CovariantDerivative.alongCurve cov γ (curveTension I cov γ)) t -
        cov.curvatureTensor (γ t) (curveVelocity I γ t)
          (curveTension I cov γ t) (curveVelocity I γ t) := by
  rw [← curveBitensionWithin_univ, curveBitensionWithin_def, curveVelocityWithin_univ]
  have hτ : curveTensionWithin I cov γ Set.univ = curveTension I cov γ :=
    funext fun r ↦ curveTensionWithin_univ I cov γ r
  rw [hτ]
  have hd : alongCurveWithin cov γ (curveTension I cov γ) Set.univ =
      alongCurve cov γ (curveTension I cov γ) :=
    funext fun r ↦ alongCurveWithin_univ cov γ _ r
  rw [hd, alongCurveWithin_univ]

@[simp]
theorem curveBitensionWithin_const (x : M) (s : Set ℝ) (t : ℝ) :
    curveBitensionWithin I cov (fun _ : ℝ ↦ x) s t = 0 := by
  have hτ : curveTensionWithin I cov (fun _ : ℝ ↦ x) s =
      fun r : ℝ ↦ (0 : TangentSpace I ((fun _ : ℝ ↦ x) r)) :=
    funext fun r ↦ curveTensionWithin_const I cov x s r
  have hdt : CovariantDerivative.alongCurveWithin cov (fun _ : ℝ ↦ x)
        (curveTensionWithin I cov (fun _ : ℝ ↦ x) s) s =
      fun r : ℝ ↦ (0 : TangentSpace I ((fun _ : ℝ ↦ x) r)) := by
    rw [hτ]
    exact funext fun r ↦ CovariantDerivative.alongCurveWithin_zero cov (fun _ : ℝ ↦ x) s r
  rw [curveBitensionWithin_def, hdt, CovariantDerivative.alongCurveWithin_zero,
    curveVelocityWithin_const, curveTensionWithin_const]
  simp

@[simp]
theorem curveBitension_const (x : M) (t : ℝ) :
    curveBitension I cov (fun _ : ℝ ↦ x) t = 0 := by
  rw [← curveBitensionWithin_univ, curveBitensionWithin_const]

theorem curveBitensionWithin_of_mem_nhds {γ : ℝ → M} {s : Set ℝ} {t : ℝ} (hs : s ∈ 𝓝 t) :
    curveBitensionWithin I cov γ s t = curveBitension I cov γ t := by
  have hint : interior s ∈ 𝓝 t := interior_mem_nhds.mpr hs
  have hτ_int : ∀ r ∈ interior s, curveTensionWithin I cov γ s r = curveTension I cov γ r :=
    fun r hr ↦ curveTensionWithin_of_mem_nhds I cov (mem_interior_iff_mem_nhds.mp hr)
  have hτ_ev : curveTensionWithin I cov γ s =ᶠ[𝓝[s] t] curveTension I cov γ :=
    Filter.eventually_of_mem (mem_nhdsWithin_of_mem_nhds hint) hτ_int
  have hd_int : ∀ r ∈ interior s,
      alongCurveWithin cov γ (curveTensionWithin I cov γ s) s r =
        alongCurve cov γ (curveTension I cov γ) r := fun r hr ↦ by
    have hcongr : curveTensionWithin I cov γ s =ᶠ[𝓝[s] r] curveTension I cov γ :=
      Filter.eventually_of_mem (mem_nhdsWithin_of_mem_nhds (isOpen_interior.mem_nhds hr)) hτ_int
    rw [alongCurveWithin_congr cov γ _ hcongr (hτ_int r hr),
      alongCurveWithin_of_mem_nhds cov γ _ (mem_interior_iff_mem_nhds.mp hr)]
  have hd_ev : alongCurveWithin cov γ (curveTensionWithin I cov γ s) s =ᶠ[𝓝[s] t]
      alongCurve cov γ (curveTension I cov γ) :=
    Filter.eventually_of_mem (mem_nhdsWithin_of_mem_nhds hint) hd_int
  have hdt : alongCurveWithin cov γ (curveTensionWithin I cov γ s) s t =
      alongCurve cov γ (curveTension I cov γ) t := by
    rw [alongCurveWithin_congr cov γ _ hτ_ev (curveTensionWithin_of_mem_nhds I cov hs),
      alongCurveWithin_of_mem_nhds cov γ _ hs]
  rw [curveBitensionWithin_def, curveBitension_def, alongCurveWithin_congr cov γ _ hd_ev hdt,
    alongCurveWithin_of_mem_nhds cov γ _ hs, curveVelocityWithin_of_mem_nhds hs,
    curveTensionWithin_of_mem_nhds I cov hs]

private theorem mk_curvatureTensor_eq {x₁ x₂ : M} (hx : x₁ = x₂)
    {u₁ v₁ w₁ : TangentSpace I x₁} {u₂ v₂ w₂ : TangentSpace I x₂}
    (hu : TotalSpace.mk' E x₁ u₁ = TotalSpace.mk' E x₂ u₂)
    (hv : TotalSpace.mk' E x₁ v₁ = TotalSpace.mk' E x₂ v₂)
    (hw : TotalSpace.mk' E x₁ w₁ = TotalSpace.mk' E x₂ w₂) :
    TotalSpace.mk' E x₁ (cov.curvatureTensor x₁ u₁ v₁ w₁) =
      TotalSpace.mk' E x₂ (cov.curvatureTensor x₂ u₂ v₂ w₂) := by
  subst hx
  obtain rfl := eq_of_heq (TotalSpace.ext_iff.mp hu).2
  obtain rfl := eq_of_heq (TotalSpace.ext_iff.mp hv).2
  obtain rfl := eq_of_heq (TotalSpace.ext_iff.mp hw).2
  rfl

/-- Two curves agreeing on `𝓝[s] t` and at `t` have the same bitension within `s` at `t`. -/
theorem curveBitensionWithin_congr {γ₁ γ₂ : ℝ → M} {s : Set ℝ} {t : ℝ}
    (h : γ₁ =ᶠ[𝓝[s] t] γ₂) (ht : γ₁ t = γ₂ t) :
    curveBitensionWithin I cov γ₁ s t =
      tangentSpaceCast I (γ₂ t) (γ₁ t) (curveBitensionWithin I cov γ₂ s t) := by
  have hτ_ev : (fun r ↦ TotalSpace.mk' E (γ₁ r) (curveTensionWithin I cov γ₁ s r)) =ᶠ[𝓝[s] t]
      (fun r ↦ TotalSpace.mk' E (γ₂ r) (curveTensionWithin I cov γ₂ s r)) :=
    (eventually_eqOn_nhdsWithin h).mono fun _ ⟨hrev, hreq⟩ ↦
      mk_curveTensionWithin_congr cov hrev hreq
  have hτt := mk_curveTensionWithin_congr cov h ht
  have hd_ev : (fun r ↦ TotalSpace.mk' E (γ₁ r)
        (alongCurveWithin cov γ₁ (curveTensionWithin I cov γ₁ s) s r)) =ᶠ[𝓝[s] t]
      (fun r ↦ TotalSpace.mk' E (γ₂ r)
        (alongCurveWithin cov γ₂ (curveTensionWithin I cov γ₂ s) s r)) :=
    (eventually_eqOn_nhdsWithin h).mono fun _ ⟨hrev, hreq⟩ ↦
      mk_alongCurveWithin_congr_curve cov hrev hreq
        ((eventually_eqOn_nhdsWithin hrev).mono fun _ ⟨hyev, hyeq⟩ ↦
          mk_curveTensionWithin_congr cov hyev hyeq)
        (mk_curveTensionWithin_congr cov hrev hreq)
  have hdt := mk_alongCurveWithin_congr_curve cov h ht hτ_ev hτt
  have hddt := mk_alongCurveWithin_congr_curve cov h ht hd_ev hdt
  have hvt : TotalSpace.mk' E (γ₁ t) (curveVelocityWithin I γ₁ s t) =
      TotalSpace.mk' E (γ₂ t) (curveVelocityWithin I γ₂ s t) := by
    simpa only [← curveVelocityLiftWithin_apply] using h.curveVelocityLiftWithin_eq ht
  have h1 := eq_tangentSpaceCast_of_mk_eq ht hddt
  have h2 := eq_tangentSpaceCast_of_mk_eq ht (mk_curvatureTensor_eq I cov ht hvt hτt hvt)
  rw [curveBitensionWithin_def, curveBitensionWithin_def, h1, h2, ← map_sub]

/-- Two curves agreeing near `t` have the same unrestricted bitension at `t`. -/
theorem curveBitension_congr {γ₁ γ₂ : ℝ → M} {t : ℝ} (h : γ₁ =ᶠ[𝓝 t] γ₂) :
    curveBitension I cov γ₁ t =
      tangentSpaceCast I (γ₂ t) (γ₁ t) (curveBitension I cov γ₂ t) := by
  simpa only [← curveBitensionWithin_univ] using
    curveBitensionWithin_congr I cov (by rwa [nhdsWithin_univ]) h.self_of_nhds

/-- A curve `γ : ℝ → M` is **biharmonic** on `s` with respect to `cov` if its bitension field
`curveBitensionWithin` vanishes everywhere on `s`. -/
def IsBiharmonicCurveWithin (γ : ℝ → M) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, curveBitensionWithin I cov γ s t = 0

/-- A curve `γ : ℝ → M` is **biharmonic** on `ℝ` with respect to `cov` if its bitension field
vanishes everywhere. -/
def IsBiharmonicCurve (γ : ℝ → M) : Prop :=
  IsBiharmonicCurveWithin I cov γ Set.univ

theorem isBiharmonicCurveWithin_def (γ : ℝ → M) (s : Set ℝ) :
    IsBiharmonicCurveWithin I cov γ s ↔ ∀ t ∈ s, curveBitensionWithin I cov γ s t = 0 := Iff.rfl

@[simp, grind =]
theorem isBiharmonicCurveWithin_iff (γ : ℝ → M) (s : Set ℝ) :
    IsBiharmonicCurveWithin I cov γ s ↔ ∀ t ∈ s, curveBitensionWithin I cov γ s t = 0 := Iff.rfl

theorem isBiharmonicCurveWithin_univ (γ : ℝ → M) :
    IsBiharmonicCurveWithin I cov γ Set.univ ↔ IsBiharmonicCurve I cov γ := Iff.rfl

theorem isBiharmonicCurve_def (γ : ℝ → M) :
    IsBiharmonicCurve I cov γ ↔ IsBiharmonicCurveWithin I cov γ Set.univ := Iff.rfl

@[simp, grind =]
theorem isBiharmonicCurve_iff (γ : ℝ → M) :
    IsBiharmonicCurve I cov γ ↔ ∀ t : ℝ, curveBitension I cov γ t = 0 := by
  simp [IsBiharmonicCurve]

variable {I cov}

theorem IsBiharmonicCurveWithin.congr {γ₁ γ₂ : ℝ → M} {s : Set ℝ}
    (h : IsBiharmonicCurveWithin I cov γ₁ s) (heq : Set.EqOn γ₁ γ₂ s) :
    IsBiharmonicCurveWithin I cov γ₂ s := fun t ht ↦ by
  have hev : γ₁ =ᶠ[𝓝[s] t] γ₂ := Filter.eventually_of_mem self_mem_nhdsWithin heq
  have hcast := curveBitensionWithin_congr I cov hev (heq ht)
  rw [h t ht] at hcast
  exact eq_zero_of_zero_eq_tangentSpaceCast (heq ht) hcast

/-- Every harmonic curve on an arbitrary parameter set `s` is biharmonic on `s`. -/
theorem IsHarmonicCurveWithin.isBiharmonicCurveWithin {γ : ℝ → M} {s : Set ℝ}
    (h : IsHarmonicCurveWithin I cov γ s) : IsBiharmonicCurveWithin I cov γ s := by
  intro t ht
  have hd_zero : ∀ r ∈ s,
      CovariantDerivative.alongCurveWithin cov γ (curveTensionWithin I cov γ s) s r = 0 := by
    intro r hr
    have hev : curveTensionWithin I cov γ s =ᶠ[𝓝[s] r] fun y ↦ (0 : TangentSpace I (γ y)) :=
      Filter.eventually_of_mem self_mem_nhdsWithin fun y hy ↦ h y hy
    rw [CovariantDerivative.alongCurveWithin_congr cov γ _ hev (h r hr),
      CovariantDerivative.alongCurveWithin_zero]
  have hd_ev : CovariantDerivative.alongCurveWithin cov γ (curveTensionWithin I cov γ s) s
      =ᶠ[𝓝[s] t] fun y ↦ (0 : TangentSpace I (γ y)) :=
    Filter.eventually_of_mem self_mem_nhdsWithin hd_zero
  rw [curveBitensionWithin_def,
    CovariantDerivative.alongCurveWithin_congr cov γ _ hd_ev (hd_zero t ht),
    CovariantDerivative.alongCurveWithin_zero, h t ht]
  simp

/-- Every all-time harmonic curve is biharmonic. -/
theorem IsHarmonicCurve.isBiharmonicCurve {γ : ℝ → M}
    (h : IsHarmonicCurve I cov γ) : IsBiharmonicCurve I cov γ :=
  IsHarmonicCurveWithin.isBiharmonicCurveWithin h

end CurveBitension

/-! ### 4. Model-Space Reduction and Nontrivial Separation Witnesses -/

section ModelSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

private theorem alongCurveWithin_leviCivita_model_space
    (γ : ℝ → F) (V : ∀ r, TangentSpace 𝓘(ℝ, F) (γ r)) (s : Set ℝ) (t : ℝ) :
    NormedSpace.fromTangentSpace (γ t)
        (CovariantDerivative.alongCurveWithin (leviCivitaConnection 𝓘(ℝ, F) F) γ V s t) =
      derivWithin (fun r ↦ NormedSpace.fromTangentSpace (γ r) (V r)) s t := by
  have hcoord : sectionCoord ℝ (F := F) γ V (γ t) =
      fun r ↦ NormedSpace.fromTangentSpace (γ r) (V r) := by
    ext r
    rw [sectionCoord_apply,
      Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ (by simp),
      trivializationAt_model_space_apply]
    rfl
  rw [alongCurveWithin_apply, symmL_trivializationAt_self, alongCurveInChartWithin_apply,
    christoffelMap_leviCivita_model_space, zero_apply, zero_apply, add_zero, hcoord]
  rfl

/-- In a finite-dimensional real inner-product space `F`, the tension field of a curve within `s`
reduces to `derivWithin (derivWithin γ s) s t`. -/
theorem curveTensionWithin_leviCivita_model_space (γ : ℝ → F) (s : Set ℝ) (t : ℝ) :
    NormedSpace.fromTangentSpace (γ t)
        (curveTensionWithin 𝓘(ℝ, F) (leviCivitaConnection 𝓘(ℝ, F) F) γ s t) =
      derivWithin (derivWithin γ s) s t := by
  rw [curveTensionWithin_def, accelerationWithin_def, alongCurveWithin_leviCivita_model_space]
  simp only [curveVelocityWithin_eq_derivWithin]; rfl

/-- In a finite-dimensional real inner-product space `F`, the unrestricted tension field of `γ`
reduces to `deriv (deriv γ) t`. -/
theorem curveTension_leviCivita_model_space (γ : ℝ → F) (t : ℝ) :
    NormedSpace.fromTangentSpace (γ t)
        (curveTension 𝓘(ℝ, F) (leviCivitaConnection 𝓘(ℝ, F) F) γ t) =
      deriv (deriv γ) t := by
  simpa only [← curveTensionWithin_univ, derivWithin_univ] using
    curveTensionWithin_leviCivita_model_space γ Set.univ t

/-- In a finite-dimensional real inner-product space `F`, the bitension field within `s` reduces
to the fourth iterated derivative `derivWithin` of `γ` within `s`. -/
theorem curveBitensionWithin_leviCivita_model_space (γ : ℝ → F) (s : Set ℝ) (t : ℝ) :
    NormedSpace.fromTangentSpace (γ t)
        (curveBitensionWithin 𝓘(ℝ, F) (leviCivitaConnection 𝓘(ℝ, F) F) γ s t) =
      derivWithin (derivWithin (derivWithin (derivWithin γ s) s) s) s t := by
  rw [curveBitensionWithin_def, curvatureTensor_leviCivitaConnection_model_space]
  simp only [LinearMap.zero_apply, sub_zero]
  rw [alongCurveWithin_leviCivita_model_space]
  simp only [alongCurveWithin_leviCivita_model_space, curveTensionWithin_leviCivita_model_space]

/-- In a finite-dimensional real inner-product space `F`, the unrestricted bitension field of `γ`
reduces to `deriv (deriv (deriv (deriv γ))) t`. -/
theorem curveBitension_leviCivita_model_space (γ : ℝ → F) (t : ℝ) :
    NormedSpace.fromTangentSpace (γ t)
        (curveBitension 𝓘(ℝ, F) (leviCivitaConnection 𝓘(ℝ, F) F) γ t) =
      deriv (deriv (deriv (deriv γ))) t := by
  simpa only [← curveBitensionWithin_univ, derivWithin_univ] using
    curveBitensionWithin_leviCivita_model_space γ Set.univ t

end ModelSpace

section Witnesses

private def minkowskiBilin3 : LinearMap.BilinForm ℝ (Fin 3 → ℝ) :=
  LinearMap.mk₂ ℝ (fun u v ↦ u 0 * v 0 + u 1 * v 1 - u 2 * v 2)
    (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)

private theorem minkowskiBilin3_symm : minkowskiBilin3.IsSymm :=
  ⟨fun _ _ ↦ by simp only [minkowskiBilin3, LinearMap.mk₂_apply]; ring⟩

private theorem minkowskiBilin3_nondegenerate : minkowskiBilin3.Nondegenerate := by
  have hleft : minkowskiBilin3.SeparatingLeft := fun u hu ↦ by
    have h0 : u 0 = 0 := by simpa [minkowskiBilin3] using hu (Pi.single 0 1)
    have h1 : u 1 = 0 := by simpa [minkowskiBilin3] using hu (Pi.single 1 1)
    have h2 : u 2 = 0 := by
      have := hu (Pi.single 2 1)
      simp only [minkowskiBilin3, LinearMap.mk₂_apply, Pi.single_apply, Fin.reduceEq,
        ↓reduceIte, mul_zero, mul_one, add_zero, zero_sub, neg_eq_zero] at this
      exact this
    ext i; fin_cases i <;> assumption
  exact ⟨hleft, fun v hv ↦ hleft v fun w ↦ (minkowskiBilin3_symm.eq v w).trans (hv w)⟩

/-- On `Fin 3 → ℝ`, the Minkowski bilinear form realizes spacelike, timelike, and null vectors
with strict mutual exclusivity. -/
theorem exists_causal_witnesses_fin3 :
    ∃ B : LinearMap.BilinForm ℝ (Fin 3 → ℝ), B.IsSymm ∧ B.Nondegenerate ∧
      (∃ v, B.IsSpacelike v ∧ v ≠ 0 ∧ ¬ B.IsTimelike v ∧ ¬ B.IsNull v) ∧
      (∃ v, B.IsTimelike v ∧ ¬ B.IsSpacelike v ∧ ¬ B.IsNull v) ∧
      (∃ v, B.IsNull v ∧ ¬ B.IsSpacelike v ∧ ¬ B.IsTimelike v) := by
  refine ⟨minkowskiBilin3, minkowskiBilin3_symm, minkowskiBilin3_nondegenerate, ?_, ?_, ?_⟩
  · refine ⟨![1, 0, 0], ?_⟩
    have hv0 : (![1, 0, 0] : Fin 3 → ℝ) ≠ 0 := by
      intro h; have := congrFun h 0; norm_num at this
    have hv : minkowskiBilin3.IsSpacelike ![1, 0, 0] := by
      simp [LinearMap.BilinForm.isSpacelike_iff, minkowskiBilin3]
    exact ⟨hv, hv0, fun h ↦ h.not_isSpacelike hv, fun h ↦ h.not_isSpacelike hv⟩
  · refine ⟨![0, 0, 1], ?_⟩
    have hv : minkowskiBilin3.IsTimelike ![0, 0, 1] := by
      simp [LinearMap.BilinForm.isTimelike_iff, minkowskiBilin3]
    exact ⟨hv, hv.not_isSpacelike, hv.not_isNull⟩
  · refine ⟨![1, 0, 1], ?_⟩
    have hv0 : (![1, 0, 1] : Fin 3 → ℝ) ≠ 0 := by
      intro h; have := congrFun h 0; norm_num at this
    have hv : minkowskiBilin3.IsNull ![1, 0, 1] := by
      simp [LinearMap.BilinForm.isNull_iff, minkowskiBilin3, hv0]
    exact ⟨hv, hv.not_isSpacelike, fun h ↦ h.not_isNull hv⟩

private theorem deriv_smul_const_id (v : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    deriv (fun r : ℝ ↦ r • v) t = v := by
  simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).deriv

/-- In flat `EuclideanSpace ℝ (Fin 3)`, a straight line `t ↦ t • e₀` is unit-speed, harmonic,
and therefore biharmonic. -/
theorem exists_isUnitSpeedCurve_isHarmonicCurve_euclidean3 :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 3),
      IsUnitSpeedCurve (ContMDiffNondegenerateMetric.ofRiemannianBundle
        𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))) γ 1 ∧
      IsHarmonicCurve 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))) γ ∧
      IsBiharmonicCurve 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))) γ := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ t • b 0
  have hd : deriv γ = fun _ : ℝ ↦ b 0 := funext fun t ↦ deriv_smul_const_id (b 0) t
  have hharm : IsHarmonicCurve 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))) γ := by
    rw [isHarmonicCurve_iff]; intro t
    apply (NormedSpace.fromTangentSpace (γ t)).injective
    rw [map_zero, curveTension_leviCivita_model_space, hd, deriv_const' (c := b 0)]
  refine ⟨γ, ?_, hharm, hharm.isBiharmonicCurve⟩
  rw [isUnitSpeedCurve_iff]
  refine ⟨by norm_num, fun t ↦ ?_⟩
  rw [ContMDiffNondegenerateMetric.ofRiemannianBundle_apply, curveVelocity_eq_deriv, hd]
  change inner ℝ (b 0) (b 0) = 1
  rw [real_inner_self_eq_norm_sq, b.orthonormal.1 0, one_pow]

/-- In flat `EuclideanSpace ℝ (Fin 3)`, the quadratic curve `t ↦ (t ^ 2 / 2) • e₀` is
biharmonic (`γ⁽⁴⁾ = 0`, `R = 0`) yet not harmonic (`γ'' = e₀ ≠ 0`). -/
theorem exists_isBiharmonicCurve_not_isHarmonicCurve_euclidean3 :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 3),
      IsBiharmonicCurve 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))) γ ∧
      ¬ IsHarmonicCurve 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))) γ := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ (t ^ 2 / 2) • b 0
  have hd1 : deriv γ = fun t : ℝ ↦ t • b 0 := funext fun t ↦
    ((by simpa using ((hasDerivAt_pow 2 t).div_const 2) :
      HasDerivAt (fun r : ℝ ↦ r ^ 2 / 2) t t).smul_const (b 0)).deriv
  have hd2 : deriv (deriv γ) = fun _ : ℝ ↦ b 0 := by
    rw [hd1]; exact funext fun t ↦ deriv_smul_const_id (b 0) t
  have hbih : IsBiharmonicCurve 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))) γ := by
    rw [isBiharmonicCurve_iff]; intro t
    apply (NormedSpace.fromTangentSpace (γ t)).injective
    rw [map_zero, curveBitension_leviCivita_model_space, hd2,
      deriv_const' (c := b 0), deriv_const' (c := (0 : EuclideanSpace ℝ (Fin 3)))]
  refine ⟨γ, hbih, fun hharm ↦ ?_⟩
  have h0 := congrArg (NormedSpace.fromTangentSpace (γ 0)) ((isHarmonicCurve_iff _ _ _).mp hharm 0)
  rw [map_zero, curveTension_leviCivita_model_space, hd2] at h0
  exact (b.orthonormal.ne_zero 0) h0

/-- In flat `EuclideanSpace ℝ (Fin 3)`, the circle `t ↦ cos t • e₀ + sin t • e₁` is unit-speed
and fails to be biharmonic (`τ₂(0) = e₀ ≠ 0`). -/
theorem exists_isUnitSpeedCurve_not_isBiharmonicCurve_euclidean3 :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 3),
      IsUnitSpeedCurve (ContMDiffNondegenerateMetric.ofRiemannianBundle
        𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))) γ 1 ∧
      ¬ IsBiharmonicCurve 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))) γ := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ Real.cos t • b 0 + Real.sin t • b 1
  have hd1 : deriv γ = fun t : ℝ ↦ (-Real.sin t) • b 0 + Real.cos t • b 1 := funext fun t ↦
    (((Real.hasDerivAt_cos t).smul_const (b 0)).add
      ((Real.hasDerivAt_sin t).smul_const (b 1))).deriv
  have hd2 : deriv (deriv γ) = fun t : ℝ ↦ (-Real.cos t) • b 0 + (-Real.sin t) • b 1 := by
    rw [hd1]; exact funext fun t ↦
      ((((Real.hasDerivAt_sin t).neg).smul_const (b 0)).add
        ((Real.hasDerivAt_cos t).smul_const (b 1))).deriv
  have hd3 : deriv (deriv (deriv γ)) = fun t : ℝ ↦ Real.sin t • b 0 + (-Real.cos t) • b 1 := by
    rw [hd2]; exact funext fun t ↦
      ((((Real.hasDerivAt_cos t).neg.congr_deriv (neg_neg _)).smul_const (b 0)).add
        (((Real.hasDerivAt_sin t).neg).smul_const (b 1))).deriv
  have hd4 : deriv (deriv (deriv (deriv γ))) = γ := by
    rw [hd3]; exact funext fun t ↦
      (((Real.hasDerivAt_sin t).smul_const (b 0)).add
        (((Real.hasDerivAt_cos t).neg.congr_deriv (neg_neg _)).smul_const (b 1))).deriv
  refine ⟨γ, ?_, fun hbih ↦ ?_⟩
  · rw [isUnitSpeedCurve_iff]; refine ⟨by norm_num, fun t ↦ ?_⟩
    rw [ContMDiffNondegenerateMetric.ofRiemannianBundle_apply, curveVelocity_eq_deriv, hd1]
    change inner ℝ ((-Real.sin t) • b 0 + Real.cos t • b 1)
      ((-Real.sin t) • b 0 + Real.cos t • b 1) = 1
    have h00 : inner ℝ (b 0) (b 0) = 1 := by
      rw [real_inner_self_eq_norm_sq, b.orthonormal.1 0, one_pow]
    have h11 : inner ℝ (b 1) (b 1) = 1 := by
      rw [real_inner_self_eq_norm_sq, b.orthonormal.1 1, one_pow]
    have h01 : inner ℝ (b 0) (b 1) = 0 := b.orthonormal.2 (by decide)
    have h10 : inner ℝ (b 1) (b 0) = 0 := b.orthonormal.2 (by decide)
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      h00, h11, h01, h10]
    nlinarith [Real.sin_sq_add_cos_sq t]
  · have h0 := congrArg (NormedSpace.fromTangentSpace (γ 0))
      ((isBiharmonicCurve_iff _ _ _).mp hbih 0)
    rw [map_zero, curveBitension_leviCivita_model_space, hd4] at h0
    simp only [γ, Real.cos_zero, one_smul, Real.sin_zero, zero_smul, add_zero] at h0
    exact (b.orthonormal.ne_zero 0) h0

end Witnesses

end TauCeti.Manifold

end
