module

public import PaperLib.Optimization.VariationalAnalysis.ClarkeInverse
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# Vector-Valued Clarke Mean Value Inequality and Uniform Generalized Jacobian Bounds

This module establishes the vector-valued Clarke mean value inequality along line segments for
locally Lipschitz maps between finite-dimensional real normed spaces, together with the regionwise
operator-norm supremum of Clarke generalized Jacobians in arbitrary real normed spaces, the uniform
bounded Clarke Jacobian predicate `HasUniformClarkeJacobianBound`, convex-region Lipschitz bounds,
and multi-step contraction estimates for iterates.

## Main declarations

* `VariationalAnalysis.clarkeJacobianNormSup`: Regionwise supremum of operator norms of all Clarke
  generalized Jacobian elements $\sup_{x \in D} \sup_{A \in \partial_C T(x)} \|A\|$.
* `VariationalAnalysis.HasUniformClarkeJacobianBound`: Predicate asserting that $T$ is locally
  Lipschitz at every point of $D$ and satisfies $\|A\| \le \rho$ for all $x \in D$ and
  $A \in \partial_C T(x)$, with $\rho \ge 0$.
* `VariationalAnalysis.bddAbove_norm_image_biUnion_clarkeJacobian_of_isCompact` and
  `VariationalAnalysis.hasUniformClarkeJacobianBound_of_isCompact_of_clarkeJacobianNormSup_le`:
  Operator-norm boundedness and uniform Clarke Jacobian bound criterion over compact regions in
  arbitrary real normed spaces.
* `VariationalAnalysis.exists_mem_segment_clarkeJacobian_norm_sub_le`: Vector-valued Clarke mean
  value inequality producing $z \in [x, y]$ and $A \in \partial_C T(z)$ with
  $\|T(x) - T(y)\| \le \|A(x - y)\| \le \|A\| \|x - y\|$.
* `VariationalAnalysis.norm_sub_le_clarkeJacobianNormSup_segment`: Supremum form of Clarke's mean
  value inequality along a line segment $[x, y]$.
* `VariationalAnalysis.HasUniformClarkeJacobianBound.norm_sub_le_of_segment_subset` and
  `VariationalAnalysis.HasUniformClarkeJacobianBound.norm_sub_le_of_convex`: Segmentwise and
  convex-region Lipschitz bounds under a uniform Clarke Jacobian norm bound.
* `VariationalAnalysis.HasUniformClarkeJacobianBound.norm_seq_sub_le_of_convex`,
  `VariationalAnalysis.HasUniformClarkeJacobianBound.norm_iterate_sub_le_of_convex`, and
  `VariationalAnalysis.HasUniformClarkeJacobianBound.tendsto_norm_iterate_sub_zero_of_convex`:
  Multi-step perturbation stability and exponential contraction for iterates remaining in a convex
  region.
* `VariationalAnalysis.exists_nontrivial_hasUniformClarkeJacobianBound_contraction`,
  `VariationalAnalysis.exists_nonconvex_counterexample_uniformClarkeJacobianBound`, and
  `VariationalAnalysis.exists_nonconvex_counterexample_uniformClarkeJacobianBound_of_nontrivial`:
  Non-degenerate positive strict-contraction witness in arbitrary nontrivial real normed spaces and
  negative non-convexity sharpness witnesses on $\mathbb{R}$ and on arbitrary nontrivial real
  inner product spaces.

## References

* F. H. Clarke, *Optimization and Nonsmooth Analysis*, 2nd ed., SIAM, 1990, Section 2.6
  (Proposition 2.6.5).
* R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Springer, 1998.
* Ronald Katende, *Why Smooth Stability Assumptions Fail for ReLU Learning*, arXiv:2512.22055
  (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Real Set
open scoped NNReal RealInnerProductSpace Topology

namespace VariationalAnalysis

/-! ### Regionwise Clarke Generalized Jacobian Operator-Norm Supremum -/

/-- Supremum of the operator norms of all Clarke generalized Jacobians of $T : E \to F$ over a
region $D \subseteq E$:
$\sup_{x \in D} \sup_{A \in \partial_C T(x)} \|A\|$. -/
noncomputable def clarkeJacobianNormSup {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E → F) (D : Set E) : ℝ :=
  sSup ((fun A : E →L[ℝ] F ↦ ‖A‖) '' (⋃ x ∈ D, clarkeJacobian T x))

/-- Unfolding lemma for `clarkeJacobianNormSup`. -/
theorem clarkeJacobianNormSup_def {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E → F) (D : Set E) :
    clarkeJacobianNormSup T D =
      sSup ((fun A : E →L[ℝ] F ↦ ‖A‖) '' (⋃ x ∈ D, clarkeJacobian T x)) := by rfl

/-- The regionwise Clarke Jacobian operator-norm supremum is always non-negative. -/
theorem clarkeJacobianNormSup_nonneg {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E → F) (D : Set E) :
    0 ≤ clarkeJacobianNormSup T D := by
  rw [clarkeJacobianNormSup_def]
  refine Real.sSup_nonneg ?_
  rintro r ⟨A, _, rfl⟩
  exact norm_nonneg A

/-- If every operator $A \in \partial_C T(x)$ with $x \in D$ has operator norm at most $\rho$, then
the image of operator norms over $D$ is bounded above. -/
theorem bddAbove_norm_image_biUnion_clarkeJacobian_of_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : E → F} {D : Set E} {ρ : ℝ}
    (h : ∀ x ∈ D, ∀ A ∈ clarkeJacobian T x, ‖A‖ ≤ ρ) :
    BddAbove ((fun A : E →L[ℝ] F ↦ ‖A‖) '' (⋃ x ∈ D, clarkeJacobian T x)) := by
  refine ⟨ρ, ?_⟩
  rintro r ⟨A, hA, rfl⟩
  rcases mem_iUnion₂.mp hA with ⟨x, hx, hAx⟩
  exact h x hx A hAx

/-- Over a compact region $D$ on which $T$ is pointwise locally Lipschitz in arbitrary real normed
spaces, the union $\bigcup_{x \in D} \partial_C T(x)$ has bounded operator norms. -/
theorem bddAbove_norm_image_biUnion_clarkeJacobian_of_isCompact {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : E → F} {D : Set E} (hD : IsCompact D)
    (hT : ∀ x ∈ D, LocallyLipschitzAt T x) :
    BddAbove ((fun A : E →L[ℝ] F ↦ ‖A‖) '' (⋃ x ∈ D, clarkeJacobian T x)) := by
  have h_ball : ∀ x : D, ∃ K : ℝ≥0, ∃ r > (0 : ℝ),
      LipschitzOnWith K T (Metric.ball x.val r) :=
    fun x ↦ (hT x.val x.property).exists_ball_lipschitzOnWith
  choose K r hr hlip using h_ball
  obtain ⟨t, ht⟩ := hD.elim_finite_subcover (fun x : D ↦ Metric.ball x.val (r x))
    (fun _ ↦ Metric.isOpen_ball)
    (fun y hy ↦ mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (hr ⟨y, hy⟩)⟩)
  let Kmax : ℝ≥0 := t.sup K
  refine bddAbove_norm_image_biUnion_clarkeJacobian_of_le (ρ := (Kmax : ℝ)) fun y hy A hA ↦ ?_
  have hy_cov := ht hy
  simp only [mem_iUnion, exists_prop] at hy_cov
  rcases hy_cov with ⟨x, hxt, hyx⟩
  have h_nhds : Metric.ball x.val (r x) ∈ 𝓝 y := Metric.isOpen_ball.mem_nhds hyx
  have h_lip_y : LipschitzOnWith Kmax T (Metric.ball x.val (r x)) :=
    (hlip x).weaken (Finset.le_sup hxt)
  exact norm_le_of_mem_clarkeJacobian h_nhds h_lip_y hA

/-- If the Clarke Jacobian norms on $D$ are bounded above, every $A \in \partial_C T(x)$ with
$x \in D$ satisfies $\|A\| \le \mathrm{clarkeJacobianNormSup}\,T\,D$. -/
theorem norm_le_clarkeJacobianNormSup {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : E → F} {D : Set E}
    (hbdd : BddAbove ((fun A : E →L[ℝ] F ↦ ‖A‖) '' (⋃ x ∈ D, clarkeJacobian T x)))
    {x : E} (hx : x ∈ D) {A : E →L[ℝ] F} (hA : A ∈ clarkeJacobian T x) :
    ‖A‖ ≤ clarkeJacobianNormSup T D :=
  le_csSup hbdd (mem_image_of_mem _ (mem_biUnion hx hA))

/-! ### Uniform Bounded Clarke Generalized Jacobian Hypothesis -/

/-- Uniform bounded Clarke generalized Jacobian hypothesis on a region $D \subseteq E$ with bound
$\rho \ge 0$: the map $T : E \to F$ is locally Lipschitz at every point of $D$ and every Clarke
generalized Jacobian element $A \in \partial_C T(x)$ for $x \in D$ satisfies $\|A\| \le \rho$. -/
structure HasUniformClarkeJacobianBound {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E → F) (D : Set E) (ρ : ℝ) : Prop where
  /-- The uniform Clarke Jacobian norm bound $\rho$ is non-negative. -/
  rho_nonneg : 0 ≤ ρ
  /-- The map $T$ is locally Lipschitz at every point $x \in D$. -/
  locallyLipschitzOn : ∀ x ∈ D, LocallyLipschitzAt T x
  /-- Every Clarke generalized Jacobian element $A \in \partial_C T(x)$ on $D$ has operator norm
  at most $\rho$. -/
  norm_le : ∀ x ∈ D, ∀ A ∈ clarkeJacobian T x, ‖A‖ ≤ ρ

/-- Logical characterization of `HasUniformClarkeJacobianBound`. -/
theorem hasUniformClarkeJacobianBound_iff {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : E → F} {D : Set E} {ρ : ℝ} :
    HasUniformClarkeJacobianBound T D ρ ↔
      0 ≤ ρ ∧ (∀ x ∈ D, LocallyLipschitzAt T x) ∧
        ∀ x ∈ D, ∀ A ∈ clarkeJacobian T x, ‖A‖ ≤ ρ :=
  ⟨fun h ↦ ⟨h.rho_nonneg, h.locallyLipschitzOn, h.norm_le⟩,
    fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-- Restriction of a uniform Clarke Jacobian bound to a subregion $D' \subseteq D$. -/
theorem HasUniformClarkeJacobianBound.mono_set {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : E → F} {D D' : Set E} {ρ : ℝ}
    (h : HasUniformClarkeJacobianBound T D ρ) (hsub : D' ⊆ D) :
    HasUniformClarkeJacobianBound T D' ρ where
  rho_nonneg := h.rho_nonneg
  locallyLipschitzOn x hx := h.locallyLipschitzOn x (hsub hx)
  norm_le x hx A hA := h.norm_le x (hsub hx) A hA

/-- Relaxation of a uniform Clarke Jacobian bound to a larger constant $\rho' \ge \rho$. -/
theorem HasUniformClarkeJacobianBound.mono_rho {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : E → F} {D : Set E} {ρ ρ' : ℝ}
    (h : HasUniformClarkeJacobianBound T D ρ) (hρ : ρ ≤ ρ') :
    HasUniformClarkeJacobianBound T D ρ' where
  rho_nonneg := h.rho_nonneg.trans hρ
  locallyLipschitzOn := h.locallyLipschitzOn
  norm_le x hx A hA := (h.norm_le x hx A hA).trans hρ

/-- Under `HasUniformClarkeJacobianBound T D ρ`, the regionwise supremum of Clarke Jacobian operator
norms satisfies $\sup_{x \in D} \sup_{A \in \partial_C T(x)} \|A\| \le \rho$. -/
theorem HasUniformClarkeJacobianBound.clarkeJacobianNormSup_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : E → F} {D : Set E} {ρ : ℝ}
    (h : HasUniformClarkeJacobianBound T D ρ) :
    clarkeJacobianNormSup T D ≤ ρ := by
  rw [clarkeJacobianNormSup_def]
  refine Real.sSup_le ?_ h.rho_nonneg
  rintro r ⟨A, hA, rfl⟩
  rcases mem_iUnion₂.mp hA with ⟨x, hx, hAx⟩
  exact h.norm_le x hx A hAx

/-- Converse characterization: if $T$ is locally Lipschitz on $D$, the Clarke Jacobian operator
norms over $D$ are bounded above, and `clarkeJacobianNormSup T D ≤ ρ` with `0 ≤ ρ`, then
`HasUniformClarkeJacobianBound T D ρ` holds. -/
theorem hasUniformClarkeJacobianBound_of_clarkeJacobianNormSup_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : E → F} {D : Set E} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hT : ∀ x ∈ D, LocallyLipschitzAt T x)
    (hbdd : BddAbove ((fun A : E →L[ℝ] F ↦ ‖A‖) '' (⋃ x ∈ D, clarkeJacobian T x)))
    (hsup : clarkeJacobianNormSup T D ≤ ρ) :
    HasUniformClarkeJacobianBound T D ρ where
  rho_nonneg := hρ
  locallyLipschitzOn := hT
  norm_le _ hx _ hA := (norm_le_clarkeJacobianNormSup hbdd hx hA).trans hsup

/-- On a compact region $D$ in arbitrary real normed spaces, local Lipschitz continuity of $T$ on
$D$ together with `clarkeJacobianNormSup T D ≤ ρ` (`0 ≤ ρ`) implies
`HasUniformClarkeJacobianBound T D ρ`. -/
theorem hasUniformClarkeJacobianBound_of_isCompact_of_clarkeJacobianNormSup_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : E → F} {D : Set E} (hD : IsCompact D) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hT : ∀ x ∈ D, LocallyLipschitzAt T x)
    (hsup : clarkeJacobianNormSup T D ≤ ρ) :
    HasUniformClarkeJacobianBound T D ρ :=
  hasUniformClarkeJacobianBound_of_clarkeJacobianNormSup_le hρ hT
    (bddAbove_norm_image_biUnion_clarkeJacobian_of_isCompact hD hT) hsup

/-! ### Vector-Valued Clarke Mean Value Inequality -/

/-- Pointwise vector-valued Clarke mean value inequality along a line segment: if $T : E \to F$
between finite-dimensional real normed spaces is locally Lipschitz at every point of the closed
segment $[x, y]$, then there exist $z \in [x, y]$ and $A \in \partial_C T(z)$ such that
$\|T(x) - T(y)\| \le \|A(x - y)\| \le \|A\| \|x - y\|$. -/
theorem exists_mem_segment_clarkeJacobian_norm_sub_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {T : E → F} {x y : E}
    (hT : ∀ z ∈ segment ℝ x y, LocallyLipschitzAt T z) :
    ∃ z ∈ segment ℝ x y, ∃ A ∈ clarkeJacobian T z,
      ‖T x - T y‖ ≤ ‖A (x - y)‖ ∧ ‖A (x - y)‖ ≤ ‖A‖ * ‖x - y‖ := by
  by_cases hxy : x = y
  · subst hxy
    obtain ⟨A, hA⟩ := (hT x (left_mem_segment ℝ x x)).nonempty_clarkeJacobian
    exact ⟨x, left_mem_segment ℝ x x, A, hA, by simp, by simp⟩
  · by_cases hT_eq : T x - T y = 0
    · obtain ⟨A, hA⟩ := (hT x (left_mem_segment ℝ x y)).nonempty_clarkeJacobian
      refine ⟨x, left_mem_segment ℝ x y, A, hA, ?_, A.le_opNorm (x - y)⟩
      rw [hT_eq, norm_zero]
      exact norm_nonneg _
    · obtain ⟨w, hw_norm, hw_apply⟩ := exists_dual_vector ℝ (T x - T y) (norm_ne_zero_iff.2 hT_eq)
      have hw_val : w (T x - T y) = ‖T x - T y‖ := by
        simpa using hw_apply
      have h_lip_comp : ∀ z ∈ segment ℝ y x, IsLocallyLipschitzAt (w ∘ T) z := by
        intro z hz
        rw [segment_symm ℝ y x] at hz
        exact locallyLipschitzAt_iff_isLocallyLipschitzAt.mp
          ((w.lipschitzWith.locallyLipschitzAt (T z)).comp (hT z hz))
      obtain ⟨z, hz_open, ξ, hξ, h_mvt⟩ :=
        exists_mem_openSegment_clarkeSubdiff_eq (Ne.symm hxy) h_lip_comp
      have hz_seg : z ∈ segment ℝ x y := by
        rw [segment_symm ℝ x y]
        exact openSegment_subset_segment ℝ y x hz_open
      obtain ⟨KG, UG, hUG, hGlip⟩ := hT z hz_seg
      have h_chain := clarkeSubdiff_comp_eq_of_hasStrictFDerivAt hUG hGlip
        (w.hasStrictFDerivAt (x := T z))
      rw [h_chain] at hξ
      rcases hξ with ⟨A, hA, rfl⟩
      refine ⟨z, hz_seg, A, hA, ?_, A.le_opNorm (x - y)⟩
      have h_eq : ‖T x - T y‖ = w (A (x - y)) := by
        calc
          ‖T x - T y‖ = w (T x - T y) := hw_val.symm
          _ = (w ∘ T) x - (w ∘ T) y := by simp [Function.comp_apply, map_sub]
          _ = (w.comp A) (x - y) := h_mvt
          _ = w (A (x - y)) := rfl
      calc
        ‖T x - T y‖ = w (A (x - y)) := h_eq
        _ ≤ ‖w (A (x - y))‖ := Real.le_norm_self _
        _ ≤ ‖w‖ * ‖A (x - y)‖ := w.le_opNorm (A (x - y))
        _ = ‖A (x - y)‖ := by rw [hw_norm, one_mul]

/-- The closed line segment $[x, y]$ in any real normed space is compact. -/
private theorem isCompact_segment_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x y : E) : IsCompact (segment ℝ x y) := by
  rw [segment_eq_image' ℝ x y]
  exact isCompact_Icc.image (continuous_const.add (continuous_id.smul continuous_const))

/-- Clarke's mean value inequality in supremum form: if $T : E \to F$ between finite-dimensional
real normed spaces is locally Lipschitz at every point of $[x, y]$, then
$\|T(x) - T(y)\| \le
  \left(\sup_{z \in [x, y]} \sup_{A \in \partial_C T(z)} \|A\|\right) \|x - y\|$. -/
theorem norm_sub_le_clarkeJacobianNormSup_segment {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {T : E → F} {x y : E}
    (hT : ∀ z ∈ segment ℝ x y, LocallyLipschitzAt T z) :
    ‖T x - T y‖ ≤ clarkeJacobianNormSup T (segment ℝ x y) * ‖x - y‖ := by
  obtain ⟨z, hz, A, hA, h1, h2⟩ := exists_mem_segment_clarkeJacobian_norm_sub_le hT
  have hbdd : BddAbove
      ((fun M : E →L[ℝ] F ↦ ‖M‖) '' (⋃ w ∈ segment ℝ x y, clarkeJacobian T w)) :=
    bddAbove_norm_image_biUnion_clarkeJacobian_of_isCompact (isCompact_segment_real x y) hT
  have hA_le : ‖A‖ ≤ clarkeJacobianNormSup T (segment ℝ x y) :=
    norm_le_clarkeJacobianNormSup hbdd hz hA
  exact (h1.trans h2).trans (mul_le_mul_of_nonneg_right hA_le (norm_nonneg _))

/-! ### Segmentwise and Convex-Region Lipschitz and Contraction Criteria -/

/-- Segmentwise Lipschitz bound under a uniform Clarke generalized Jacobian bound: if $T$ satisfies
`HasUniformClarkeJacobianBound T D ρ` and $[x, y] \subseteq D$, then
$\|T(x) - T(y)\| \le \rho \|x - y\|$. -/
theorem HasUniformClarkeJacobianBound.norm_sub_le_of_segment_subset {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {T : E → F} {D : Set E} {ρ : ℝ}
    (h : HasUniformClarkeJacobianBound T D ρ) {x y : E}
    (hseg : segment ℝ x y ⊆ D) :
    ‖T x - T y‖ ≤ ρ * ‖x - y‖ := by
  have h_sub := h.mono_set hseg
  exact (norm_sub_le_clarkeJacobianNormSup_segment h_sub.locallyLipschitzOn).trans
    (mul_le_mul_of_nonneg_right h_sub.clarkeJacobianNormSup_le (norm_nonneg _))

/-- Convex-region Lipschitz bound under a uniform Clarke generalized Jacobian bound: if $D$ is
convex and $T$ satisfies `HasUniformClarkeJacobianBound T D ρ`, then for all $x, y \in D$,
$\|T(x) - T(y)\| \le \rho \|x - y\|$. -/
theorem HasUniformClarkeJacobianBound.norm_sub_le_of_convex {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {T : E → F} {D : Set E} {ρ : ℝ}
    (h : HasUniformClarkeJacobianBound T D ρ) (hD : Convex ℝ D)
    {x y : E} (hx : x ∈ D) (hy : y ∈ D) :
    ‖T x - T y‖ ≤ ρ * ‖x - y‖ :=
  h.norm_sub_le_of_segment_subset (hD.segment_subset hx hy)

/-- On a convex region $D$, `HasUniformClarkeJacobianBound T D ρ` implies that $T$ is Lipschitz on
$D$ with constant $\rho$. -/
theorem HasUniformClarkeJacobianBound.lipschitzOnWith_of_convex {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {T : E → F} {D : Set E} {ρ : ℝ}
    (h : HasUniformClarkeJacobianBound T D ρ) (hD : Convex ℝ D) :
    LipschitzOnWith ρ.toNNReal T D := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  simpa [dist_eq_norm, Real.coe_toNNReal ρ h.rho_nonneg] using
    h.norm_sub_le_of_convex hD hx hy

/-- Multi-step trajectory perturbation bound on a convex region $D$: for any two iterate sequences
$x_{k+1} = T(x_k)$ and $y_{k+1} = T(y_k)$ that remain in $D$ for all $k < t$,
`HasUniformClarkeJacobianBound T D ρ` implies $\|x_t - y_t\| \le \rho^t \|x_0 - y_0\|$. -/
theorem HasUniformClarkeJacobianBound.norm_seq_sub_le_of_convex {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {T : E → E} {D : Set E} {ρ : ℝ}
    (h : HasUniformClarkeJacobianBound T D ρ) (hD : Convex ℝ D)
    {x_seq y_seq : ℕ → E} {t : ℕ}
    (hx_step : ∀ k < t, x_seq (k + 1) = T (x_seq k))
    (hy_step : ∀ k < t, y_seq (k + 1) = T (y_seq k))
    (hmem : ∀ k < t, x_seq k ∈ D ∧ y_seq k ∈ D) :
    ‖x_seq t - y_seq t‖ ≤ ρ ^ t * ‖x_seq 0 - y_seq 0‖ := by
  induction t with
  | zero => simp
  | succ t ih =>
    have ht_lt : t < t + 1 := Nat.lt_succ_self t
    have h_ih : ‖x_seq t - y_seq t‖ ≤ ρ ^ t * ‖x_seq 0 - y_seq 0‖ :=
      ih (fun k hk ↦ hx_step k (Nat.lt_succ_of_lt hk))
        (fun k hk ↦ hy_step k (Nat.lt_succ_of_lt hk))
        (fun k hk ↦ hmem k (Nat.lt_succ_of_lt hk))
    rw [hx_step t ht_lt, hy_step t ht_lt]
    calc
      ‖T (x_seq t) - T (y_seq t)‖
        ≤ ρ * ‖x_seq t - y_seq t‖ :=
          h.norm_sub_le_of_convex hD (hmem t ht_lt).1 (hmem t ht_lt).2
      _ ≤ ρ * (ρ ^ t * ‖x_seq 0 - y_seq 0‖) :=
          mul_le_mul_of_nonneg_left h_ih h.rho_nonneg
      _ = ρ ^ (t + 1) * ‖x_seq 0 - y_seq 0‖ := by rw [pow_succ']; ring

/-- Multi-step perturbation bound for functional iterates $T^{[t]}(x_0)$ and $T^{[t]}(y_0)$ on a
convex region $D$: $\|T^{[t]}(x_0) - T^{[t]}(y_0)\| \le \rho^t \|x_0 - y_0\|$ whenever both
trajectories remain in $D$ for all $k < t$. -/
theorem HasUniformClarkeJacobianBound.norm_iterate_sub_le_of_convex {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {T : E → E} {D : Set E} {ρ : ℝ}
    (h : HasUniformClarkeJacobianBound T D ρ) (hD : Convex ℝ D)
    {x₀ y₀ : E} {t : ℕ}
    (hmem : ∀ k < t, T^[k] x₀ ∈ D ∧ T^[k] y₀ ∈ D) :
    ‖T^[t] x₀ - T^[t] y₀‖ ≤ ρ ^ t * ‖x₀ - y₀‖ :=
  h.norm_seq_sub_le_of_convex hD
    (x_seq := fun k ↦ T^[k] x₀) (y_seq := fun k ↦ T^[k] y₀)
    (fun k _ ↦ Function.iterate_succ_apply' T k x₀)
    (fun k _ ↦ Function.iterate_succ_apply' T k y₀)
    hmem

/-- Exponential decay of iterate separation under strict nonsmooth contraction ($\rho < 1$): if
`HasUniformClarkeJacobianBound T D ρ` holds on a convex region $D$ with $\rho < 1$ and both
trajectories remain in $D$ for all $t \in \mathbb{N}$, then $\|T^{[t]}(x_0) - T^{[t]}(y_0)\| \to 0$
as $t \to \infty$. -/
theorem HasUniformClarkeJacobianBound.tendsto_norm_iterate_sub_zero_of_convex {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {T : E → E} {D : Set E} {ρ : ℝ}
    (h : HasUniformClarkeJacobianBound T D ρ) (hD : Convex ℝ D) (hρ : ρ < 1)
    {x₀ y₀ : E} (hmem : ∀ t : ℕ, T^[t] x₀ ∈ D ∧ T^[t] y₀ ∈ D) :
    Tendsto (fun t : ℕ ↦ ‖T^[t] x₀ - T^[t] y₀‖) atTop (𝓝 0) := by
  have h_zero : Tendsto (fun t : ℕ ↦ ρ ^ t * ‖x₀ - y₀‖) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h.rho_nonneg hρ).mul_const ‖x₀ - y₀‖
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun t ↦ h.norm_iterate_sub_le_of_convex hD (fun k _ ↦ hmem k)) h_zero

/-! ### Non-Degenerate Positive and Negative Witnesses -/

/-- Helper bound: the operator norm of $\frac{1}{2} I : \mathbb{R} \toL[\mathbb{R}] \mathbb{R}$ is
at most $1/2$. -/
private theorem norm_half_id_real_le :
    ‖(1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ‖ ≤ (1 / 2 : ℝ) := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  exact mul_le_of_le_one_right (by norm_num) ContinuousLinearMap.norm_id_le

/-- Non-degenerate positive witness: on any nontrivial real normed space $E$, the linear scaling
$T(x) = \frac{1}{2} x$ satisfies `HasUniformClarkeJacobianBound T univ (1/2)` with $\rho = 1/2 < 1$,
and admits distinct points $x_0 \neq y_0$ with $T(x_0) \neq T(y_0)$ whose iterates contract
strictly to $0$. -/
theorem exists_nontrivial_hasUniformClarkeJacobianBound_contraction (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] :
    let T : E → E := fun x ↦ (1 / 2 : ℝ) • x
    HasUniformClarkeJacobianBound T Set.univ (1 / 2) ∧
      ∃ x₀ y₀ : E, x₀ ≠ y₀ ∧ T x₀ ≠ T y₀ ∧
        (∀ t : ℕ, ‖T^[t] x₀ - T^[t] y₀‖ ≤ (1 / 2 : ℝ) ^ t * ‖x₀ - y₀‖) ∧
        Tendsto (fun t : ℕ ↦ ‖T^[t] x₀ - T^[t] y₀‖) atTop (𝓝 0) := by
  dsimp only
  let T : E → E := fun x ↦ (1 / 2 : ℝ) • x
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let L : E →L[ℝ] E := (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ E
  have hL_eq : T = fun x : E ↦ L x := rfl
  have hL_norm : ‖L‖ ≤ (1 / 2 : ℝ) := by
    dsimp [L]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact mul_le_of_le_one_right (by norm_num) ContinuousLinearMap.norm_id_le
  have hbound : HasUniformClarkeJacobianBound T Set.univ (1 / 2) := by
    rw [hL_eq]
    refine ⟨by norm_num, fun x _ ↦ (L.hasStrictFDerivAt (x := x)).locallyLipschitzAt,
      fun x _ A hA ↦ ?_⟩
    rw [(L.hasStrictFDerivAt (x := x)).clarkeJacobian_eq_singleton, mem_singleton_iff] at hA
    subst hA
    exact hL_norm
  have h_iter : ∀ (t : ℕ) (x : E), T^[t] x = ((1 / 2 : ℝ) ^ t) • x := by
    intro t
    induction t with
    | zero => intro x; simp [T]
    | succ t ih =>
      intro x
      rw [Function.iterate_succ_apply', ih]
      dsimp [T]
      rw [smul_smul, ← pow_succ']
  have h_sep : ∀ t : ℕ, ‖T^[t] v - T^[t] 0‖ ≤ (1 / 2 : ℝ) ^ t * ‖v - 0‖ := by
    intro t
    rw [h_iter t v, h_iter t 0, smul_zero, sub_zero, sub_zero, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (by norm_num) t)]
  have h_zero : Tendsto (fun t : ℕ ↦ (1 / 2 : ℝ) ^ t * ‖v - 0‖) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).mul_const ‖v - 0‖
  have hTv_ne : T v ≠ T 0 := by
    dsimp [T]
    rw [smul_zero]
    exact smul_ne_zero (by norm_num) hv
  refine ⟨hbound, v, 0, hv, hTv_ne, h_sep,
    squeeze_zero (fun _ ↦ norm_nonneg _) h_sep h_zero⟩

/-- Sharpness witness for the convexity / segment-containment hypothesis: on the disconnected
non-convex region $D = (-\infty, -1] \cup [1, \infty) \subset \mathbb{R}$, the piecewise-affine map
$T(x) = \frac{1}{2} x + 3 \max(-1/2, \min(1/2, x))$ satisfies
`HasUniformClarkeJacobianBound T D (1/2)` with $\rho = 1/2 < 1$ and leaves $x_0 = 3 \in D$ and
$y_0 = -3 \in D$ fixed, yet $\|T^{[t]}(x_0) - T^{[t]}(y_0)\| = 6 > (1/2)^t \|x_0 - y_0\|$ for all
$t \ge 1$. -/
theorem exists_nonconvex_counterexample_uniformClarkeJacobianBound :
    let T : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * x + 3 * max (-1 / 2 : ℝ) (min (1 / 2 : ℝ) x)
    let D : Set ℝ := Iic (-1) ∪ Ici 1
    let x₀ : ℝ := 3
    let y₀ : ℝ := -3
    HasUniformClarkeJacobianBound T D (1 / 2) ∧
      (∀ t : ℕ, T^[t] x₀ = x₀ ∧ T^[t] y₀ = y₀) ∧
      (∀ t : ℕ, T^[t] x₀ ∈ D ∧ T^[t] y₀ ∈ D) ∧
      (∀ t ≥ 1, ‖T^[t] x₀ - T^[t] y₀‖ = 6 ∧
        (1 / 2 : ℝ) ^ t * ‖x₀ - y₀‖ < ‖T^[t] x₀ - T^[t] y₀‖) := by
  dsimp only
  let T : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * x + 3 * max (-1 / 2 : ℝ) (min (1 / 2 : ℝ) x)
  let D : Set ℝ := Iic (-1) ∪ Ici 1
  have hT_pos : ∀ {x : ℝ}, (1 / 2 : ℝ) < x → T x = (1 / 2 : ℝ) * x + 3 / 2 := by
    intro x hx
    dsimp [T]
    rw [min_eq_left hx.le, max_eq_right (by norm_num)]
    ring
  have hT_neg : ∀ {x : ℝ}, x < (-1 / 2 : ℝ) → T x = (1 / 2 : ℝ) * x - 3 / 2 := by
    intro x hx
    dsimp [T]
    rw [min_eq_right (by linarith), max_eq_left hx.le]
    ring
  have h_pos_strict (x : ℝ) :
      HasStrictFDerivAt (fun z : ℝ ↦ (1 / 2 : ℝ) * z + 3 / 2)
        ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) x := by
    simpa [smul_eq_mul] using
      ((ContinuousLinearMap.id ℝ ℝ).hasStrictFDerivAt (x := x)).const_smul (1 / 2 : ℝ) |>.add_const
        (3 / 2 : ℝ)
  have h_neg_strict (x : ℝ) :
      HasStrictFDerivAt (fun z : ℝ ↦ (1 / 2 : ℝ) * z - 3 / 2)
        ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) x := by
    simpa [smul_eq_mul, sub_eq_add_neg] using
      ((ContinuousLinearMap.id ℝ ℝ).hasStrictFDerivAt (x := x)).const_smul (1 / 2 : ℝ) |>.add_const
        (-3 / 2 : ℝ)
  have h_ev_pos {x : ℝ} (hx : 1 ≤ x) :
      T =ᶠ[𝓝 x] fun z : ℝ ↦ (1 / 2 : ℝ) * z + 3 / 2 := by
    filter_upwards [isOpen_Ioi.mem_nhds (by linarith : (1 / 2 : ℝ) < x)] with z hz
    exact hT_pos hz
  have h_ev_neg {x : ℝ} (hx : x ≤ -1) :
      T =ᶠ[𝓝 x] fun z : ℝ ↦ (1 / 2 : ℝ) * z - 3 / 2 := by
    filter_upwards [isOpen_Iio.mem_nhds (by linarith : x < (-1 / 2 : ℝ))] with z hz
    exact hT_neg hz
  have hbound : HasUniformClarkeJacobianBound T D (1 / 2) := by
    refine ⟨by norm_num, fun x hx ↦ ?_, fun x hx A hA ↦ ?_⟩
    · rcases hx with h_le | h_ge
      · exact (h_neg_strict x).locallyLipschitzAt.congr (h_ev_neg h_le).symm
      · exact (h_pos_strict x).locallyLipschitzAt.congr (h_ev_pos h_ge).symm
    · rcases hx with h_le | h_ge
      · rw [clarkeJacobian_congr (h_ev_neg h_le),
            (h_neg_strict x).clarkeJacobian_eq_singleton, mem_singleton_iff] at hA
        subst hA
        exact norm_half_id_real_le
      · rw [clarkeJacobian_congr (h_ev_pos h_ge),
            (h_pos_strict x).clarkeJacobian_eq_singleton, mem_singleton_iff] at hA
        subst hA
        exact norm_half_id_real_le
  have h_fix_pos : Function.IsFixedPt T 3 := by
    change T 3 = 3
    rw [hT_pos (by norm_num)]
    norm_num
  have h_fix_neg : Function.IsFixedPt T (-3) := by
    change T (-3) = -3
    rw [hT_neg (by norm_num)]
    norm_num
  refine ⟨hbound, fun t ↦ ⟨h_fix_pos.iterate t, h_fix_neg.iterate t⟩, fun t ↦ ?_, fun t ht ↦ ?_⟩
  · rw [h_fix_pos.iterate t, h_fix_neg.iterate t]
    exact ⟨Or.inr (by norm_num), Or.inl (by norm_num)⟩
  · rw [h_fix_pos.iterate t, h_fix_neg.iterate t]
    have h_norm : ‖(3 : ℝ) - (-3 : ℝ)‖ = 6 := by
      rw [Real.norm_eq_abs]
      norm_num
    refine ⟨h_norm, ?_⟩
    rw [h_norm]
    have h_pow_le : (1 / 2 : ℝ) ^ t ≤ (1 / 2 : ℝ) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) ht
    linarith

/-- Sharpness witness for the convexity / segment-containment hypothesis in an arbitrary nontrivial
real inner product space $E$: choosing a unit vector $v \in E$, on the disconnected union of half-
spaces $D = \{x \in E \mid \langle v, x \rangle \le -1 \text{ or } \langle v, x \rangle \ge 1\}$,
the map $T(x) = \frac{1}{2} x + 3 \max(-1/2, \min(1/2, \langle v, x \rangle)) v$ satisfies
`HasUniformClarkeJacobianBound T D (1/2)` with $\rho = 1/2 < 1$ and leaves $x_0 = 3 v \in D$ and
$y_0 = -3 v \in D$ fixed, yet $\|T^{[t]}(x_0) - T^{[t]}(y_0)\| = 6 > (1/2)^t \|x_0 - y_0\|$ for all
$t \ge 1$. -/
theorem exists_nonconvex_counterexample_uniformClarkeJacobianBound_of_nontrivial (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E] :
    ∃ v : E, ‖v‖ = 1 ∧
      let T : E → E := fun x ↦
        (1 / 2 : ℝ) • x + (3 * max (-1 / 2 : ℝ) (min (1 / 2 : ℝ) ⟪v, x⟫)) • v
      let D : Set E := {x : E | ⟪v, x⟫ ≤ -1 ∨ 1 ≤ ⟪v, x⟫}
      let x₀ : E := (3 : ℝ) • v
      let y₀ : E := (-3 : ℝ) • v
      HasUniformClarkeJacobianBound T D (1 / 2) ∧
        (∀ t : ℕ, T^[t] x₀ = x₀ ∧ T^[t] y₀ = y₀) ∧
        (∀ t : ℕ, T^[t] x₀ ∈ D ∧ T^[t] y₀ ∈ D) ∧
        (∀ t ≥ 1, ‖T^[t] x₀ - T^[t] y₀‖ = 6 ∧
          (1 / 2 : ℝ) ^ t * ‖x₀ - y₀‖ < ‖T^[t] x₀ - T^[t] y₀‖) := by
  obtain ⟨v, hv⟩ := exists_norm_eq (E := E) zero_le_one
  refine ⟨v, hv, ?_⟩
  dsimp only
  let T : E → E := fun x ↦
    (1 / 2 : ℝ) • x + (3 * max (-1 / 2 : ℝ) (min (1 / 2 : ℝ) ⟪v, x⟫)) • v
  let D : Set E := {x : E | ⟪v, x⟫ ≤ -1 ∨ 1 ≤ ⟪v, x⟫}
  let L : E →L[ℝ] E := (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ E
  have hL_norm : ‖L‖ ≤ (1 / 2 : ℝ) := by
    dsimp [L]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact mul_le_of_le_one_right (by norm_num) ContinuousLinearMap.norm_id_le
  have hT_pos : ∀ {x : E}, (1 / 2 : ℝ) < ⟪v, x⟫ → T x = L x + (3 / 2 : ℝ) • v := by
    intro x hx
    dsimp [T, L]
    rw [min_eq_left hx.le, max_eq_right (by norm_num)]
    norm_num
  have hT_neg : ∀ {x : E}, ⟪v, x⟫ < (-1 / 2 : ℝ) → T x = L x + (-3 / 2 : ℝ) • v := by
    intro x hx
    dsimp [T, L]
    rw [min_eq_right (by linarith), max_eq_left hx.le]
    norm_num
  have h_ev_pos {x : E} (hx : 1 ≤ ⟪v, x⟫) :
      T =ᶠ[𝓝 x] fun z : E ↦ L z + (3 / 2 : ℝ) • v := by
    have hopen : IsOpen {z : E | (1 / 2 : ℝ) < innerSL ℝ v z} :=
      isOpen_lt continuous_const (innerSL ℝ v).continuous
    have hmem : x ∈ {z : E | (1 / 2 : ℝ) < innerSL ℝ v z} := by
      simp only [mem_ofPred_eq, innerSL_apply_apply]
      linarith
    filter_upwards [hopen.mem_nhds hmem] with z hz
    simp only [innerSL_apply_apply] at hz
    exact hT_pos hz
  have h_ev_neg {x : E} (hx : ⟪v, x⟫ ≤ -1) :
      T =ᶠ[𝓝 x] fun z : E ↦ L z + (-3 / 2 : ℝ) • v := by
    have hopen : IsOpen {z : E | innerSL ℝ v z < (-1 / 2 : ℝ)} :=
      isOpen_lt (innerSL ℝ v).continuous continuous_const
    have hmem : x ∈ {z : E | innerSL ℝ v z < (-1 / 2 : ℝ)} := by
      simp only [mem_ofPred_eq, innerSL_apply_apply]
      linarith
    filter_upwards [hopen.mem_nhds hmem] with z hz
    simp only [innerSL_apply_apply] at hz
    exact hT_neg hz
  have hbound : HasUniformClarkeJacobianBound T D (1 / 2) := by
    refine ⟨by norm_num, fun x hx ↦ ?_, fun x hx A hA ↦ ?_⟩
    · rcases hx with h_le | h_ge
      · exact ((L.hasStrictFDerivAt (x := x)).add_const ((-3 / 2 : ℝ) • v)).locallyLipschitzAt.congr
          (h_ev_neg h_le).symm
      · exact ((L.hasStrictFDerivAt (x := x)).add_const ((3 / 2 : ℝ) • v)).locallyLipschitzAt.congr
          (h_ev_pos h_ge).symm
    · rcases hx with h_le | h_ge
      · rw [clarkeJacobian_congr (h_ev_neg h_le),
            ((L.hasStrictFDerivAt (x := x)).add_const
              ((-3 / 2 : ℝ) • v)).clarkeJacobian_eq_singleton,
            mem_singleton_iff] at hA
        subst hA
        exact hL_norm
      · rw [clarkeJacobian_congr (h_ev_pos h_ge),
            ((L.hasStrictFDerivAt (x := x)).add_const
              ((3 / 2 : ℝ) • v)).clarkeJacobian_eq_singleton,
            mem_singleton_iff] at hA
        subst hA
        exact hL_norm
  have hvv : ⟪v, v⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hv, one_pow]
  have h_in_pos : ⟪v, (3 : ℝ) • v⟫ = 3 := by
    rw [real_inner_smul_right, hvv, mul_one]
  have h_in_neg : ⟪v, (-3 : ℝ) • v⟫ = -3 := by
    rw [real_inner_smul_right, hvv, mul_one]
  have h_fix_pos : Function.IsFixedPt T ((3 : ℝ) • v) := by
    change T ((3 : ℝ) • v) = (3 : ℝ) • v
    rw [hT_pos (by linarith)]
    dsimp [L]
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_smul]
    rw [← add_smul]
    norm_num
  have h_fix_neg : Function.IsFixedPt T ((-3 : ℝ) • v) := by
    change T ((-3 : ℝ) • v) = (-3 : ℝ) • v
    rw [hT_neg (by linarith)]
    dsimp [L]
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_smul]
    rw [← add_smul]
    norm_num
  refine ⟨hbound, fun t ↦ ⟨h_fix_pos.iterate t, h_fix_neg.iterate t⟩, fun t ↦ ?_, fun t ht ↦ ?_⟩
  · rw [h_fix_pos.iterate t, h_fix_neg.iterate t]
    exact ⟨Or.inr (by linarith), Or.inl (by linarith)⟩
  · rw [h_fix_pos.iterate t, h_fix_neg.iterate t]
    have h_norm : ‖(3 : ℝ) • v - (-3 : ℝ) • v‖ = 6 := by
      rw [← sub_smul, norm_smul, Real.norm_eq_abs, hv, mul_one]
      norm_num
    refine ⟨h_norm, ?_⟩
    rw [h_norm]
    have h_pow_le : (1 / 2 : ℝ) ^ t ≤ (1 / 2 : ℝ) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) ht
    linarith

end VariationalAnalysis
