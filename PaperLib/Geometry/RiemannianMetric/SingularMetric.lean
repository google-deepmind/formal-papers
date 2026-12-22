/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Geometry.Manifold.PiecewisePath
public import TauCeti.Geometry.Manifold.Riemannian.PiecewisePath
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.MFDeriv.Curve.Lift

/-!
# Singular Riemannian Metrics, Pullbacks, and Piecewise $C^1$ Pseudolength

This module develops the differential-geometric theory of $C^n$ singular Riemannian metrics on
smooth manifolds modelled on real normed spaces: fiberwise positive semidefinite symmetric
continuous bilinear forms on tangent spaces, the induced fiberwise seminorm and null (vertical)
subspace, positive definiteness and compatibility with `Bundle.ContMDiffRiemannianMetric`,
simplified constructors on normed spaces and open subsets, functorial pullback along $C^{n+1}$
maps, curve energy, and pseudolength along piecewise $C^1$ curves.

## Main declarations

* `Manifold.SingularRiemannianMetric`: $C^n$ family of positive semidefinite symmetric continuous
  bilinear forms on the tangent spaces of a $C^1$ manifold.
* `Manifold.SingularRiemannianMetric.seminorm`, `form_apply_sq_le`, `abs_form_apply_le`,
  `seminorm_add_le`: fiberwise seminorm, Cauchy–Schwarz inequality, and triangle inequality.
* `Manifold.SingularRiemannianMetric.nullSubspace`, `form_eq_zero_of_mem_nullSubspace`,
  `exists_isCompl_nullSubspace`, `IsPosDef`, `isPosDef_iff_nullSubspace_eq_bot`: null subspace,
  positive-definite complements, and non-degeneracy characterization.
* `Manifold.SingularRiemannianMetric.ofRiemannianMetric`, `ofSimplified`, `ofOpens`: bridges from
  non-degenerate Riemannian metrics and bilinear-form maps on normed spaces and open subsets.
* `Manifold.SingularRiemannianMetric.pullback`, `pullback_id`, `pullback_comp`,
  `isPosDef_pullback`, `mem_nullSubspace_pullback_iff`: functorial pullback along $C^{n+1}$ maps.
* `Manifold.SingularRiemannianMetric.curveEnergy`, `pseudoLength`, `concatPath`,
  `integrableOn_seminorm_of_isPiecewiseContMDiffOn`, `pseudoLength_add`, `pseudoLength_concatPath`,
  `pseudoLength_sq_le_curveEnergy`, `pseudoLength_pullback`,
  `pseudoLength_ofRiemannianMetric_eq_toReal_pathELength`, `eqOn_const_of_pseudoLength_eq_zero`:
  piecewise $C^1$ curve energy, pseudolength calculus, invariance under reparametrization and
  pullback, comparison with `Manifold.pathELength`, and constancy of zero-length curves for
  positive definite metrics.
* `Manifold.SingularRiemannianMetric.euclideanReal`, `fstPullbackMetric`: concrete non-degenerate
  and degenerate singular Riemannian metric benchmarks on $\mathbb{R}$ and $\mathbb{R} \times
  \mathbb{R}$.

## References

* Alessandro Benfenati, Alessio Marta, *A singular Riemannian geometry approach to Deep Neural
  Networks I. Theoretical foundations*, arXiv:2201.09656 (2021) (source licensed under CC BY
  4.0).
-/

public noncomputable section

open Bundle Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace Manifold

/-! ### Singular Riemannian metrics on smooth manifolds -/

/-- A $C^n$ singular Riemannian metric on a manifold `M`: a $C^n$ family of positive semidefinite
symmetric continuous bilinear forms on the tangent spaces of `M`. -/
@[ext]
structure SingularRiemannianMetric
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (n : ℕ∞ω)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] where
  /-- The symmetric positive semidefinite bilinear form on each tangent space. -/
  form (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ
  /-- Symmetry of the bilinear form at each point. -/
  symm (x : M) (v w : TangentSpace I x) : form x v w = form x w v
  /-- Positive semidefiniteness of the bilinear form at each point. -/
  nonneg (x : M) (v : TangentSpace I x) : 0 ≤ form x v v
  /-- Regularity ($C^n$) of the metric as a section of the bilinear-form bundle on $T M$. -/
  contMDiff : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n
    (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (form x))

namespace SingularRiemannianMetric

section SeminormAndNull

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n : ℕ∞ω}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The fiberwise seminorm $\|v\|_x = \sqrt{g_x(v, v)}$ induced by a singular Riemannian
metric. -/
def seminorm (g : SingularRiemannianMetric I n M) (x : M) (v : TangentSpace I x) : ℝ :=
  Real.sqrt (g.form x v v)

/-- Unfolding formula for `Manifold.SingularRiemannianMetric.seminorm`. -/
theorem seminorm_def (g : SingularRiemannianMetric I n M) (x : M) (v : TangentSpace I x) :
    g.seminorm x v = Real.sqrt (g.form x v v) := by
  rfl

@[simp]
theorem seminorm_zero (g : SingularRiemannianMetric I n M) (x : M) :
    g.seminorm x 0 = 0 := by
  simp [seminorm_def]

@[simp]
theorem seminorm_nonneg (g : SingularRiemannianMetric I n M) (x : M) (v : TangentSpace I x) :
    0 ≤ g.seminorm x v := by
  exact Real.sqrt_nonneg _

@[simp]
theorem seminorm_sq (g : SingularRiemannianMetric I n M) (x : M) (v : TangentSpace I x) :
    g.seminorm x v ^ 2 = g.form x v v := by
  exact Real.sq_sqrt (g.nonneg x v)

@[simp]
theorem seminorm_smul (g : SingularRiemannianMetric I n M) (x : M) (c : ℝ)
    (v : TangentSpace I x) : g.seminorm x (c • v) = |c| * g.seminorm x v := by
  rw [seminorm_def, map_smul, map_smul]
  change √(c * (c * g.form x v v)) = _
  rw [← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, ← seminorm_def]

@[simp]
theorem seminorm_neg (g : SingularRiemannianMetric I n M) (x : M) (v : TangentSpace I x) :
    g.seminorm x (-v) = g.seminorm x v := by
  rw [← neg_one_smul ℝ v, seminorm_smul, abs_neg, abs_one, one_mul]

@[simp]
theorem seminorm_eq_zero_iff (g : SingularRiemannianMetric I n M) (x : M)
    (v : TangentSpace I x) : g.seminorm x v = 0 ↔ g.form x v v = 0 := by
  exact Real.sqrt_eq_zero (g.nonneg x v)

/-- Cauchy–Schwarz inequality for a positive semidefinite symmetric bilinear form. -/
theorem form_apply_sq_le (g : SingularRiemannianMetric I n M) (x : M)
    (v w : TangentSpace I x) : g.form x v w ^ 2 ≤ g.form x v v * g.form x w w := by
  rcases (g.nonneg x w).eq_or_lt with hw | hw
  · have hvw : g.form x v w = 0 := by_contra fun hne ↦ by
      let t := -(g.form x v v + 1) / (2 * g.form x v w)
      have h0 := g.nonneg x (v + t • w)
      have hexp : g.form x (v + t • w) (v + t • w) =
          g.form x v v + 2 * t * g.form x v w + t ^ 2 * g.form x w w := by
        simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul, g.symm x w v]
        ring
      have hlin : g.form x v v + 2 * t * g.form x v w = -1 := by
        dsimp only [t]
        field_simp [hne]
        ring
      rw [hexp, ← hw, mul_zero, add_zero, hlin] at h0
      linarith
    rw [hvw, ← hw]
    simp
  · have h0 := g.nonneg x (g.form x w w • v - g.form x v w • w)
    have hexp : g.form x (g.form x w w • v - g.form x v w • w)
        (g.form x w w • v - g.form x v w • w) =
        g.form x w w * (g.form x v v * g.form x w w - g.form x v w ^ 2) := by
      simp only [map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul, g.symm x w v]
      ring
    rw [hexp] at h0
    linarith [(mul_nonneg_iff_of_pos_left hw).mp h0]

/-- Cauchy–Schwarz inequality expressed in terms of `SingularRiemannianMetric.seminorm`. -/
theorem abs_form_apply_le (g : SingularRiemannianMetric I n M) (x : M)
    (v w : TangentSpace I x) : |g.form x v w| ≤ g.seminorm x v * g.seminorm x w := by
  rw [← abs_of_nonneg (mul_nonneg (g.seminorm_nonneg x v) (g.seminorm_nonneg x w)), ← sq_le_sq,
    mul_pow, seminorm_sq, seminorm_sq]
  exact g.form_apply_sq_le x v w

/-- Triangle inequality for the fiberwise seminorm of a singular Riemannian metric. -/
theorem seminorm_add_le (g : SingularRiemannianMetric I n M) (x : M)
    (v w : TangentSpace I x) : g.seminorm x (v + w) ≤ g.seminorm x v + g.seminorm x w := by
  have hnonneg := add_nonneg (g.seminorm_nonneg x v) (g.seminorm_nonneg x w)
  have hsq : g.seminorm x (v + w) ^ 2 ≤ (g.seminorm x v + g.seminorm x w) ^ 2 := by
    have hexp : g.form x (v + w) (v + w) =
        g.form x v v + 2 * g.form x v w + g.form x w w := by
      simp only [map_add, add_apply, g.symm x w v]
      ring
    rw [seminorm_sq, hexp, ← g.seminorm_sq x v, ← g.seminorm_sq x w]
    have hcs := (le_abs_self _).trans (g.abs_form_apply_le x v w)
    nlinarith
  nlinarith [g.seminorm_nonneg x (v + w)]

/-- The null (or vertical) subspace at `x : M`, consisting of tangent vectors `v` with
$g_x(v, v) = 0$. -/
def nullSubspace (g : SingularRiemannianMetric I n M) (x : M) :
    Submodule ℝ (TangentSpace I x) where
  carrier := {v | g.form x v v = 0}
  zero_mem' := by simp
  add_mem' {v w} hv hw := by
    have hsum : g.seminorm x (v + w) = 0 := le_antisymm
      ((g.seminorm_add_le x v w).trans_eq (by
        rw [(g.seminorm_eq_zero_iff x v).mpr hv, (g.seminorm_eq_zero_iff x w).mpr hw, add_zero]))
      (g.seminorm_nonneg x (v + w))
    exact (g.seminorm_eq_zero_iff x (v + w)).mp hsum
  smul_mem' c {v} hv := (g.seminorm_eq_zero_iff x (c • v)).mp
    (by rw [g.seminorm_smul, (g.seminorm_eq_zero_iff x v).mpr hv, mul_zero])

@[simp]
theorem mem_nullSubspace_iff (g : SingularRiemannianMetric I n M) (x : M)
    (v : TangentSpace I x) : v ∈ g.nullSubspace x ↔ g.form x v v = 0 := by
  rfl

/-- Any vector in the null subspace is orthogonal (with respect to $g_x$) to every tangent
vector. -/
theorem form_eq_zero_of_mem_nullSubspace (g : SingularRiemannianMetric I n M) {x : M}
    {v : TangentSpace I x} (hv : v ∈ g.nullSubspace x) (w : TangentSpace I x) :
    g.form x v w = 0 := by
  have hcs := g.form_apply_sq_le x v w
  rw [(g.mem_nullSubspace_iff x v).mp hv, zero_mul] at hcs
  exact sq_eq_zero_iff.mp (le_antisymm hcs (sq_nonneg _))

/-- At every point `x : M`, the null subspace admits a complementary subspace on which $g_x$ is
positive definite. -/
theorem exists_isCompl_nullSubspace (g : SingularRiemannianMetric I n M) (x : M) :
    ∃ P : Submodule ℝ (TangentSpace I x),
      IsCompl P (g.nullSubspace x) ∧ ∀ v ∈ P, v ≠ 0 → 0 < g.form x v v := by
  obtain ⟨P, hP⟩ := Submodule.exists_isCompl (g.nullSubspace x)
  exact ⟨P, hP.symm, fun v hvP hv0 ↦ (g.nonneg x v).lt_of_ne' fun h0 ↦ hv0 <|
    (Submodule.mem_bot (R := ℝ)).mp (hP.inf_eq_bot ▸ ⟨(g.mem_nullSubspace_iff x v).mpr h0, hvP⟩)⟩

/-- Positive definiteness (non-degeneracy) of a singular Riemannian metric. -/
def IsPosDef (g : SingularRiemannianMetric I n M) : Prop :=
  ∀ x v, v ≠ 0 → 0 < g.form x v v

@[simp]
theorem isPosDef_iff (g : SingularRiemannianMetric I n M) :
    g.IsPosDef ↔ ∀ x v, v ≠ 0 → 0 < g.form x v v := by
  rfl

/-- A singular Riemannian metric is positive definite if and only if every null subspace is
trivial. -/
theorem isPosDef_iff_nullSubspace_eq_bot (g : SingularRiemannianMetric I n M) :
    g.IsPosDef ↔ ∀ x, g.nullSubspace x = ⊥ :=
  ⟨fun hg x ↦ (Submodule.eq_bot_iff _).mpr fun v hv ↦ by_contra fun hv0 ↦
      (hg x v hv0).ne' ((g.mem_nullSubspace_iff x v).mp hv),
    fun hbot x v hv0 ↦ (g.nonneg x v).lt_of_ne' fun h0 ↦ hv0 <|
      (Submodule.mem_bot (R := ℝ)).mp (hbot x ▸ (g.mem_nullSubspace_iff x v).mpr h0)⟩

/-- View a $C^n$ non-degenerate Riemannian metric as a singular Riemannian metric. -/
def ofRiemannianMetric
    (g : Bundle.ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) :
    SingularRiemannianMetric I n M where
  form := g.inner
  symm := g.symm
  nonneg x v := (eq_or_ne v 0).elim (fun h ↦ by simp [h]) (fun hv ↦ (g.pos x v hv).le)
  contMDiff := g.contMDiff

@[simp]
theorem ofRiemannianMetric_form
    (g : Bundle.ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (x : M) (v w : TangentSpace I x) :
    (ofRiemannianMetric g).form x v w = g.inner x v w := by
  rfl

/-- Every Riemannian metric defines a positive definite singular Riemannian metric. -/
theorem isPosDef_ofRiemannianMetric
    (g : Bundle.ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) :
    (ofRiemannianMetric g).IsPosDef := by
  exact fun x v hv ↦ g.pos x v hv

end SeminormAndNull

/-! ### Simplified singular metrics on normed spaces and open subsets -/

section Simplified

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ∞ω}

/-- Simplified singular Riemannian metric on a real normed space `E`, induced by a $C^n$ map
`B : E → E →L[ℝ] E →L[ℝ] ℝ` of positive semidefinite symmetric bilinear forms. -/
def ofSimplified (B : E → E →L[ℝ] E →L[ℝ] ℝ)
    (hsymm : ∀ x v w, B x v w = B x w v) (hnonneg : ∀ x v, 0 ≤ B x v v)
    (hB : ContDiff ℝ n B) : SingularRiemannianMetric 𝓘(ℝ, E) n E where
  form := B
  symm := hsymm
  nonneg := hnonneg
  contMDiff x := by
    refine (contMDiffAt_section_iff x).mpr ?_
    refine (contMDiffAt_iff_contDiffAt.mpr hB.contDiffAt).congr_of_eventuallyEq ?_
    filter_upwards with y
    ext v w
    rw [Bundle.trivializationAt_bilinearForm_apply (x₀ := x) (x := y) (mem_univ y) (B y) v w,
      tangentCoordChange_def]
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, PartialEquiv.refl_symm,
      Function.comp_id, modelWithCornersSelf_coe, range_id, fderivWithin_univ, fderiv_id,
      ContinuousLinearMap.id_apply]
    rfl

@[simp]
theorem ofSimplified_form (B : E → E →L[ℝ] E →L[ℝ] ℝ)
    (hsymm : ∀ x v w, B x v w = B x w v) (hnonneg : ∀ x v, 0 ≤ B x v v)
    (hB : ContDiff ℝ n B) (x : E) (v w : TangentSpace 𝓘(ℝ, E) x) :
    (ofSimplified B hsymm hnonneg hB).form x v w = B x v w := by
  rfl

/-- Singular Riemannian metric on an open subset `U` of a real normed space `E`, induced by a
$C^n$ map on `U` of positive semidefinite symmetric bilinear forms. -/
def ofOpens (U : TopologicalSpace.Opens E) (B : E → E →L[ℝ] E →L[ℝ] ℝ)
    (hsymm : ∀ x ∈ U, ∀ v w, B x v w = B x w v) (hnonneg : ∀ x ∈ U, ∀ v, 0 ≤ B x v v)
    (hB : ContDiffOn ℝ n B U) : SingularRiemannianMetric 𝓘(ℝ, E) n U where
  form x := (B x.val : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ)
  symm x v w := hsymm x.val x.property v w
  nonneg x v := hnonneg x.val x.property v
  contMDiff x := by
    refine (contMDiffAt_section_iff x).mpr ?_
    refine (((contMDiffWithinAt_iff_contDiffWithinAt.mpr (hB x.val x.property)).comp x
      (contMDiff_subtypeVal x).contMDiffWithinAt (fun y _ ↦ y.property)).contMDiffAt
      Filter.univ_mem).congr_of_eventuallyEq ?_
    filter_upwards [(chartAt E x).open_source.mem_nhds (mem_chart_source E x)] with y hy
    ext v w
    rw [Bundle.trivializationAt_bilinearForm_apply (x₀ := x) (x := y) hy (B y.val) v w,
      tangentCoordChange_def]
    have hU : (chartAt E x).target ∈ 𝓝 y.val := (chartAt E x).open_target.mem_nhds
      ((OpenPartialHomeomorph.refl E).map_subtype_source ⟨x⟩ (x := y) (mem_univ y.val))
    have hev : extChartAt 𝓘(ℝ, E) y ∘ (extChartAt 𝓘(ℝ, E) x).symm =ᶠ[𝓝 y.val] id :=
      Filter.eventuallyEq_of_mem hU fun z hz ↦ by
        simp only [Function.comp_apply, extChartAt, OpenPartialHomeomorph.extend_coe,
          OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
          modelWithCornersSelf_coe_symm, id_eq]
        exact (chartAt E x).right_inv hz
    have hyx : extChartAt 𝓘(ℝ, E) x y = y.val := rfl
    rw [hyx, modelWithCornersSelf_coe, range_id, fderivWithin_univ, hev.fderiv_eq, fderiv_id]
    rfl

@[simp]
theorem ofOpens_form (U : TopologicalSpace.Opens E) (B : E → E →L[ℝ] E →L[ℝ] ℝ)
    (hsymm : ∀ x ∈ U, ∀ v w, B x v w = B x w v) (hnonneg : ∀ x ∈ U, ∀ v, 0 ≤ B x v v)
    (hB : ContDiffOn ℝ n B U) (x : U) (v w : TangentSpace 𝓘(ℝ, E) x) :
    (ofOpens U B hsymm hnonneg hB).form x v w = B x.val v w := by
  rfl

end Simplified

/-! ### Pullback of singular Riemannian metrics -/

section Pullback

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N] {n : ℕ∞ω}

/-- Pull back a $C^n$ singular Riemannian metric `g` on `N` along a $C^{n+1}$ map `f : M → N`.
At `x : M`, the pulled-back form is $(f^* g)_x(v, w) = g_{f(x)}(df_x v, df_x w)$. -/
def pullback (g : SingularRiemannianMetric J n N) (f : M → N)
    (hf : ContMDiff I J (n + 1) f) : SingularRiemannianMetric I n M where
  form x := (ContinuousLinearMap.precomp ℝ (mfderiv I J f x)).comp
    ((g.form (f x)).comp (mfderiv I J f x))
  symm x v w := g.symm (f x) (mfderiv I J f x v) (mfderiv I J f x w)
  nonneg x v := g.nonneg (f x) (mfderiv I J f x v)
  contMDiff x := Bundle.contMDiffAt_bilinearForm_pullback (g.contMDiff (f x)) (hf x)

@[simp]
theorem pullback_form (g : SingularRiemannianMetric J n N) (f : M → N)
    (hf : ContMDiff I J (n + 1) f) (x : M) (v w : TangentSpace I x) :
    (g.pullback f hf).form x v w = g.form (f x) (mfderiv I J f x v) (mfderiv I J f x w) := by
  rfl

@[simp]
theorem pullback_seminorm (g : SingularRiemannianMetric J n N) (f : M → N)
    (hf : ContMDiff I J (n + 1) f) (x : M) (v : TangentSpace I x) :
    (g.pullback f hf).seminorm x v = g.seminorm (f x) (mfderiv I J f x v) := by
  rfl

/-- Pulling back a singular Riemannian metric along the identity map leaves it unchanged. -/
@[simp]
theorem pullback_id (g : SingularRiemannianMetric I n M) (hf : ContMDiff I I (n + 1) id) :
    g.pullback id hf = g := by
  ext x v w
  rw [pullback_form]
  simp only [mfderiv_id, ContinuousLinearMap.id_apply, id_eq]

/-- Functoriality of pullback for singular Riemannian metrics along a composition `h ∘ f`. -/
theorem pullback_comp
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners ℝ G H''}
    {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P] [IsManifold K 1 P]
    (g : SingularRiemannianMetric K n P) (h : N → P) (f : M → N)
    (hh : ContMDiff J K (n + 1) h) (hf : ContMDiff I J (n + 1) f) :
    g.pullback (h ∘ f) (hh.comp hf) = (g.pullback h hh).pullback f hf := by
  ext x v w
  rw [pullback_form, pullback_form, pullback_form,
    mfderiv_comp x (hh.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))]
  simp only [ContinuousLinearMap.comp_apply, Function.comp_apply]

/-- Pulling back a positive definite metric along an immersion yields a positive definite
metric. -/
theorem isPosDef_pullback (g : SingularRiemannianMetric J n N)
    (hg : g.IsPosDef) {f : M → N} (hf : ContMDiff I J (n + 1) f)
    (hinj : ∀ x, Function.Injective (mfderiv I J f x)) :
    (g.pullback f hf).IsPosDef := fun x _ hv ↦ by
  rw [pullback_form]
  exact hg (f x) _ ((map_ne_zero_iff (mfderiv I J f x) (hinj x)).mpr hv)

/-- For the pullback of a positive definite metric, the null subspace at `x` is the kernel of
$df_x$. -/
theorem mem_nullSubspace_pullback_iff (g : SingularRiemannianMetric J n N)
    (hg : g.IsPosDef) {f : M → N} (hf : ContMDiff I J (n + 1) f) (x : M)
    (v : TangentSpace I x) :
    v ∈ (g.pullback f hf).nullSubspace x ↔ mfderiv I J f x v = 0 := by
  rw [mem_nullSubspace_iff, pullback_form]
  exact ⟨fun h0 ↦ by_contra fun hne ↦ (hg (f x) _ hne).ne' h0, fun h0 ↦ by rw [h0]; simp⟩

end Pullback

/-! ### Curve energy, piecewise $C^1$ paths, and pseudolength calculus -/

section LengthAndEnergy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n : ℕ∞ω}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The energy of a curve `γ : ℝ → M` over `[a, b]` with respect to a singular Riemannian metric
`g`, defined as $\int_a^b g_{\gamma(t)}(\dot{\gamma}(t), \dot{\gamma}(t)) \, dt$. -/
def curveEnergy (g : SingularRiemannianMetric I n M) (γ : ℝ → M) (a b : ℝ) : ℝ :=
  ∫ t in Icc a b, g.form (γ t) (mfderiv 𝓘(ℝ) I γ t 1) (mfderiv 𝓘(ℝ) I γ t 1)

/-- Unfolding formula for `Manifold.SingularRiemannianMetric.curveEnergy`. -/
theorem curveEnergy_def (g : SingularRiemannianMetric I n M) (γ : ℝ → M) (a b : ℝ) :
    g.curveEnergy γ a b =
      ∫ t in Icc a b, g.form (γ t) (mfderiv 𝓘(ℝ) I γ t 1) (mfderiv 𝓘(ℝ) I γ t 1) := by
  rfl

/-- The energy of any curve is nonnegative. -/
theorem curveEnergy_nonneg (g : SingularRiemannianMetric I n M) (γ : ℝ → M) (a b : ℝ) :
    0 ≤ g.curveEnergy γ a b := by
  exact integral_nonneg fun t ↦ g.nonneg (γ t) _

/-- The pseudolength of a curve `γ : ℝ → M` over `[a, b]` with respect to a singular Riemannian
metric `g`, defined as $\int_a^b \|\dot{\gamma}(t)\|_{\gamma(t)} \, dt$. -/
def pseudoLength (g : SingularRiemannianMetric I n M) (γ : ℝ → M) (a b : ℝ) : ℝ :=
  ∫ t in Icc a b, g.seminorm (γ t) (mfderiv 𝓘(ℝ) I γ t 1)

/-- Unfolding formula for `Manifold.SingularRiemannianMetric.pseudoLength`. -/
theorem pseudoLength_def (g : SingularRiemannianMetric I n M) (γ : ℝ → M) (a b : ℝ) :
    g.pseudoLength γ a b = ∫ t in Icc a b, g.seminorm (γ t) (mfderiv 𝓘(ℝ) I γ t 1) := by
  rfl

@[simp]
theorem pseudoLength_nonneg (g : SingularRiemannianMetric I n M) (γ : ℝ → M) (a b : ℝ) :
    0 ≤ g.pseudoLength γ a b := by
  exact integral_nonneg fun t ↦ g.seminorm_nonneg (γ t) _

@[simp]
theorem pseudoLength_self (g : SingularRiemannianMetric I n M) (γ : ℝ → M) (a : ℝ) :
    g.pseudoLength γ a a = 0 := by
  simp [pseudoLength_def]

/-- Pseudolength on `[a, b]` depends only on the values of `γ` on `[a, b]`. -/
theorem pseudoLength_congr (g : SingularRiemannianMetric I n M) {γ₁ γ₂ : ℝ → M} {a b : ℝ}
    (h : EqOn γ₁ γ₂ (Icc a b)) : g.pseudoLength γ₁ a b = g.pseudoLength γ₂ a b := by
  rw [pseudoLength_def, pseudoLength_def,
    ← setIntegral_congr_set (Ioo_ae_eq_Icc (μ := volume)),
    ← setIntegral_congr_set (Ioo_ae_eq_Icc (μ := volume))]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have heq : γ₁ =ᶠ[𝓝 t] γ₂ :=
    Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦ h ⟨hs.1.le, hs.2.le⟩
  have hval : γ₁ t = γ₂ t := h ⟨ht.1.le, ht.2.le⟩
  have hderiv : mfderiv 𝓘(ℝ) I γ₁ t 1 =
      tangentSpaceCast I (γ₂ t) (γ₁ t) (mfderiv 𝓘(ℝ) I γ₂ t 1) := by
    rw [heq.mfderiv_eq]
    rfl
  revert hderiv
  generalize γ₁ t = x₁, γ₂ t = x₂ at hval ⊢
  subst hval
  intro hderiv
  simp [hderiv, tangentSpaceCast]

omit [IsManifold I 1 M] in
private theorem mfderiv_comp_affine_ne_zero (γ : ℝ → M) {c : ℝ} (hc : c ≠ 0) (d t : ℝ) :
    mfderiv 𝓘(ℝ) I (fun s ↦ γ (c * s + d)) t 1 = c • mfderiv 𝓘(ℝ) I γ (c * t + d) 1 := by
  let φ : ℝ → ℝ := fun s ↦ c * s + d
  have hφ : HasDerivAt φ c t := by simpa [φ] using ((hasDerivAt_id t).const_mul c).add_const d
  by_cases hγ : MDifferentiableAt 𝓘(ℝ) I γ (c * t + d)
  · have hcomp := mfderiv_comp (I := 𝓘(ℝ)) (I' := 𝓘(ℝ)) (I'' := I) t hγ
      hφ.differentiableAt.mdifferentiableAt
    have hφ_mf : mfderiv 𝓘(ℝ) 𝓘(ℝ) φ t 1 = c := by
      rw [mfderiv_eq_fderiv]
      change fderiv ℝ φ t 1 = c
      rw [hφ.hasFDerivAt.fderiv]
      simp
    change mfderiv 𝓘(ℝ) I (γ ∘ φ) t 1 = _
    rw [hcomp, ContinuousLinearMap.comp_apply, hφ_mf]
    exact (congrArg (mfderiv 𝓘(ℝ) I γ (φ t))
      (show (c : TangentSpace 𝓘(ℝ) (φ t)) = c • (1 : TangentSpace 𝓘(ℝ) (φ t)) by
        change c = c * 1; ring)).trans (map_smul _ _ _)
  · have hnot : ¬ MDifferentiableAt 𝓘(ℝ) I (γ ∘ φ) t := fun hcomp ↦ by
      let ψ : ℝ → ℝ := fun u ↦ (u - d) / c
      have hψ : HasDerivAt ψ c⁻¹ (c * t + d) := by
        simpa [ψ] using ((hasDerivAt_id (c * t + d)).sub_const d).div_const c
      have hcomp_eq : (γ ∘ φ) ∘ ψ = γ := funext fun u ↦ by
        dsimp only [Function.comp_apply, φ, ψ]
        congr 1
        field_simp [hc]
        ring
      have hψ_at : ψ (c * t + d) = t := by
        dsimp only [ψ]
        field_simp [hc]
        ring
      exact hγ (hcomp_eq ▸ (hψ_at ▸ hcomp).comp
        (c * t + d) hψ.differentiableAt.mdifferentiableAt)
    change mfderiv 𝓘(ℝ) I (γ ∘ φ) t 1 = _
    rw [mfderiv_zero_of_not_mdifferentiableAt hnot, mfderiv_zero_of_not_mdifferentiableAt hγ]
    simp

/-- Pseudolength is invariant under time reversal `t ↦ γ (a + b - t)` on `[a, b]`. -/
theorem pseudoLength_rev (g : SingularRiemannianMetric I n M) (γ : ℝ → M) (a b : ℝ) :
    g.pseudoLength (fun t ↦ γ (a + b - t)) a b = g.pseudoLength γ a b := by
  rcases lt_or_ge b a with hba | hab
  · simp [pseudoLength_def, Icc_eq_empty (not_le.mpr hba)]
  · rw [pseudoLength_def, pseudoLength_def, integral_Icc_eq_integral_Ioc,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
      ← intervalIntegral.integral_of_le hab]
    have hpt : ∀ t, g.seminorm (γ (a + b - t))
        (mfderiv 𝓘(ℝ) I (fun s ↦ γ (a + b - s)) t 1) =
        g.seminorm (γ (a + b - t)) (mfderiv 𝓘(ℝ) I γ (a + b - t) 1) := fun t ↦ by
      have hrev : (fun s ↦ γ (a + b - s)) = (fun s ↦ γ ((-1) * s + (a + b))) :=
        funext fun s ↦ congrArg γ (by ring)
      have harg : (-1) * t + (a + b) = a + b - t := by ring
      refine (congrArg (fun f : ℝ → M ↦ g.seminorm (f t) (mfderiv 𝓘(ℝ) I f t 1)) hrev).trans ?_
      rw [mfderiv_comp_affine_ne_zero γ (by norm_num) (a + b) t,
        g.seminorm_smul, abs_neg, abs_one, one_mul, harg]
    simp_rw [hpt]
    rw [intervalIntegral.integral_comp_sub_left
      (fun u ↦ g.seminorm (γ u) (mfderiv 𝓘(ℝ) I γ u 1)) (a + b)]
    ring_nf

/-- Pseudolength under a positively scaled affine change of parameter `t ↦ c * t + d`
($c > 0$). -/
theorem pseudoLength_comp_linear (g : SingularRiemannianMetric I n M) (γ : ℝ → M)
    {c : ℝ} (hc : 0 < c) (d a b : ℝ) :
    g.pseudoLength (fun t ↦ γ (c * t + d)) a b = g.pseudoLength γ (c * a + d) (c * b + d) := by
  rcases lt_or_ge b a with hba | hab
  · simp [pseudoLength_def, Icc_eq_empty (not_le.mpr hba),
      Icc_eq_empty (not_le.mpr (by nlinarith : c * b + d < c * a + d))]
  · rw [pseudoLength_def, pseudoLength_def, integral_Icc_eq_integral_Ioc,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
      ← intervalIntegral.integral_of_le (by nlinarith : c * a + d ≤ c * b + d)]
    have hpt : ∀ t, g.seminorm (γ (c * t + d))
        (mfderiv 𝓘(ℝ) I (fun s ↦ γ (c * s + d)) t 1) =
        c * g.seminorm (γ (c * t + d)) (mfderiv 𝓘(ℝ) I γ (c * t + d) 1) := fun t ↦ by
      rw [mfderiv_comp_affine_ne_zero γ hc.ne' d t, g.seminorm_smul, abs_of_pos hc]
    simp_rw [hpt, intervalIntegral.integral_const_mul]
    simpa [smul_eq_mul] using intervalIntegral.smul_integral_comp_mul_add
      (fun u ↦ g.seminorm (γ u) (mfderiv 𝓘(ℝ) I γ u 1)) c d (a := a) (b := b)

/-- Pseudolength is invariant under the affine reparametrization `t ↦ a + t * (b - a)` from
`[0, 1]` to `[a, b]` for $a \le b$. -/
theorem pseudoLength_comp_affine (g : SingularRiemannianMetric I n M) (γ : ℝ → M)
    {a b : ℝ} (hab : a ≤ b) :
    g.pseudoLength (fun t ↦ γ (a + t * (b - a))) 0 1 = g.pseudoLength γ a b := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp [pseudoLength_def]
  · have hfn : (fun t ↦ γ (a + t * (b - a))) = (fun t ↦ γ ((b - a) * t + a)) :=
      funext fun t ↦ by ring_nf
    rw [hfn, g.pseudoLength_comp_linear γ (sub_pos.mpr hlt) a 0 1]
    ring_nf

omit [IsManifold I 1 M] in
/-- Time reversal preserves piecewise $C^m$ regularity on `[a, b]`. -/
theorem isPiecewiseContMDiffOn_rev {m : ℕ∞ω} {γ : ℝ → M} {a b : ℝ}
    (hγ : TauCeti.Manifold.IsPiecewiseContMDiffOn I m γ a b) :
    TauCeti.Manifold.IsPiecewiseContMDiffOn I m (fun t ↦ γ (a + b - t)) a b := by
  suffices h : TauCeti.Manifold.IsPiecewiseContMDiffOn I m
      (fun t ↦ γ (a + b - t)) (a + b - b) (a + b - a) by simpa using h
  refine hγ.induction_on (P := fun u v ↦ TauCeti.Manifold.IsPiecewiseContMDiffOn I m
    (fun t ↦ γ (a + b - t)) (a + b - v) (a + b - u))
    (fun u v huv hpiece ↦ .of_contMDiffOn (by linarith)
      (hpiece.comp ((contMDiff_iff_contDiff.mpr (contDiff_const.sub contDiff_id)).of_le
        le_top).contMDiffOn fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩))
    (fun _ _ _ _ _ ih₁ ih₂ ↦ ih₂.trans ih₁)

omit [IsManifold I 1 M] in
private theorem isPiecewiseContMDiffOn_comp_linear_pos {m : ℕ∞ω} {γ : ℝ → M}
    {a b c d : ℝ} (hc : 0 < c)
    (hγ : TauCeti.Manifold.IsPiecewiseContMDiffOn I m γ (c * a + d) (c * b + d)) :
    TauCeti.Manifold.IsPiecewiseContMDiffOn I m (fun t ↦ γ (c * t + d)) a b := by
  suffices h : TauCeti.Manifold.IsPiecewiseContMDiffOn I m
      (fun t ↦ γ (c * t + d)) (((c * a + d) - d) / c) (((c * b + d) - d) / c) by
    rwa [show ((c * a + d) - d) / c = a by field_simp [hc.ne']; ring,
      show ((c * b + d) - d) / c = b by field_simp [hc.ne']; ring] at h
  refine hγ.induction_on (P := fun u v ↦ TauCeti.Manifold.IsPiecewiseContMDiffOn I m
    (fun t ↦ γ (c * t + d)) ((u - d) / c) ((v - d) / c))
    (fun u v huv hpiece ↦ .of_contMDiffOn (div_lt_div_of_pos_right (sub_lt_sub_right huv d) hc)
      (hpiece.comp ((contMDiff_iff_contDiff.mpr
        ((contDiff_const.mul contDiff_id).add contDiff_const)).of_le le_top).contMDiffOn
        fun t ht ↦ ⟨by linarith [(div_le_iff₀ hc).mp ht.1],
          by linarith [(le_div_iff₀ hc).mp ht.2]⟩))
    (fun _ _ _ _ _ ih₁ ih₂ ↦ ih₁.trans ih₂)

omit [IsManifold I 1 M] in
/-- Affine reparametrization `t ↦ a + t * (b - a)` from `[0, 1]` to `[a, b]` preserves piecewise
$C^m$ regularity. -/
theorem isPiecewiseContMDiffOn_comp_affine {m : ℕ∞ω} {γ : ℝ → M} {a b : ℝ}
    (hγ : TauCeti.Manifold.IsPiecewiseContMDiffOn I m γ a b) :
    TauCeti.Manifold.IsPiecewiseContMDiffOn I m (fun t ↦ γ (a + t * (b - a))) 0 1 := by
  rw [show (fun t ↦ γ (a + t * (b - a))) = (fun t ↦ γ ((b - a) * t + a)) from
    funext fun t ↦ by ring_nf]
  exact isPiecewiseContMDiffOn_comp_linear_pos (I := I) (sub_pos.mpr hγ.lt) (by simpa)

omit [IsManifold I 1 M] in
/-- Composing a piecewise $C^m$ curve with a $C^m$ manifold map preserves piecewise $C^m$
regularity. -/
theorem isPiecewiseContMDiffOn_comp_contMDiff {m : ℕ∞ω}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    {γ : ℝ → M} {a b : ℝ} (hγ : TauCeti.Manifold.IsPiecewiseContMDiffOn I m γ a b)
    {f : M → N} (hf : ContMDiff I J m f) :
    TauCeti.Manifold.IsPiecewiseContMDiffOn J m (f ∘ γ) a b :=
  hγ.induction_on (P := fun u v ↦ TauCeti.Manifold.IsPiecewiseContMDiffOn J m (f ∘ γ) u v)
    (fun _ _ huv hpiece ↦ .of_contMDiffOn huv (hf.comp_contMDiffOn hpiece))
    (fun _ _ _ _ _ ih₁ ih₂ ↦ ih₁.trans ih₂)

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] in
/-- Concatenation of two curves on `[0, 1]`, traversing `γ₁` on `[0, 1/2]` and `γ₂` on
`[1/2, 1]`. -/
def concatPath (γ₁ γ₂ : ℝ → M) (t : ℝ) : M :=
  if t ≤ 1 / 2 then γ₁ (2 * t) else γ₂ (2 * t - 1)

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] in
/-- Unfolding formula for `Manifold.SingularRiemannianMetric.concatPath`. -/
theorem concatPath_def (γ₁ γ₂ : ℝ → M) (t : ℝ) :
    concatPath γ₁ γ₂ t = if t ≤ 1 / 2 then γ₁ (2 * t) else γ₂ (2 * t - 1) := by
  rfl

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] in
@[simp]
theorem concatPath_zero (γ₁ γ₂ : ℝ → M) : concatPath γ₁ γ₂ 0 = γ₁ 0 := by
  norm_num [concatPath_def]

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] in
@[simp]
theorem concatPath_one (γ₁ γ₂ : ℝ → M) : concatPath γ₁ γ₂ 1 = γ₂ 1 := by
  norm_num [concatPath_def]

omit [IsManifold I 1 M] in
/-- Concatenating two piecewise $C^m$ curves on `[0, 1]` with `γ₁ 1 = γ₂ 0` produces a
piecewise $C^m$ curve on `[0, 1]`. -/
theorem isPiecewiseContMDiffOn_concatPath {m : ℕ∞ω} {γ₁ γ₂ : ℝ → M}
    (hγ₁ : TauCeti.Manifold.IsPiecewiseContMDiffOn I m γ₁ 0 1)
    (hγ₂ : TauCeti.Manifold.IsPiecewiseContMDiffOn I m γ₂ 0 1) (hjoin : γ₁ 1 = γ₂ 0) :
    TauCeti.Manifold.IsPiecewiseContMDiffOn I m (concatPath γ₁ γ₂) 0 1 :=
  ((isPiecewiseContMDiffOn_comp_linear_pos (I := I) (a := 0) (b := 1 / 2) (c := 2) (d := 0)
      (by norm_num) (by simpa using hγ₁)).congr fun t ht ↦ by
    simp only [concatPath_def, ht.2, ↓reduceIte, add_zero]).trans
  ((isPiecewiseContMDiffOn_comp_linear_pos (I := I) (a := 1 / 2) (b := 1) (c := 2) (d := -1)
      (by norm_num) (by norm_num; exact hγ₂)).congr fun t ht ↦ by
    rw [concatPath_def]
    split_ifs with hle
    · obtain rfl : t = 1 / 2 := le_antisymm hle ht.1
      norm_num [hjoin]
    · ring_nf)

section ManifoldIntegrability

omit [IsManifold I 1 M] in
private theorem integrableOn_of_continuousOn_curveVelocityWithin
    {γ : ℝ → M} {u v : ℝ} (F : ∀ x : M, TangentSpace I x → ℝ)
    (hcont : ContinuousOn (fun t ↦ F (γ t) (TauCeti.Manifold.curveVelocityWithin I γ (Icc u v) t))
      (Icc u v)) :
    IntegrableOn (fun t ↦ F (γ t) (mfderiv 𝓘(ℝ) I γ t 1)) (Icc u v) := by
  refine ((hcont.integrableOn_Icc.congr_set_ae (Ioo_ae_eq_Icc (μ := volume))).congr_fun
    (fun t ht ↦ ?_) measurableSet_Ioo).congr_set_ae (Ioo_ae_eq_Icc (μ := volume)).symm
  rw [TauCeti.Manifold.curveVelocityWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2),
    TauCeti.Manifold.curveVelocity_apply]
  rfl

private theorem continuousOn_form_curveVelocityWithin (g : SingularRiemannianMetric I n M)
    {γ : ℝ → M} {u v : ℝ} (huv : u < v) (hγ : ContMDiffOn 𝓘(ℝ) I 1 γ (Icc u v)) :
    ContinuousOn (fun t ↦ g.form (γ t) (TauCeti.Manifold.curveVelocityWithin I γ (Icc u v) t)
      (TauCeti.Manifold.curveVelocityWithin I γ (Icc u v) t)) (Icc u v) := by
  have hlift : ContinuousOn
      (fun t ↦ TotalSpace.mk' E (γ t) (TauCeti.Manifold.curveVelocityWithin I γ (Icc u v) t))
      (Icc u v) := by
    simpa only [← TauCeti.Manifold.curveVelocityLiftWithin_apply] using
      (hγ.contMDiffOn_curveVelocityLiftWithin (m := 0) (by simp)
        (uniqueDiffOn_Icc huv).uniqueMDiffOn).continuousOn
  have hg0 : ContinuousOn
      (fun t ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ)
        (γ t) (g.form (γ t))) (Icc u v) :=
    g.contMDiff.continuous.comp_continuousOn hγ.continuousOn
  exact continuous_snd.comp_continuousOn
    ((Bundle.Trivial.homeomorphProd M ℝ).continuous.comp_continuousOn
      (hg0.clm_bundle_apply₂ (F₁ := E) (F₂ := E) hlift hlift))

/-- Along any piecewise $C^1$ curve on `[a, b]`, the fiberwise seminorm is integrable on
`Icc a b`. -/
theorem integrableOn_seminorm_of_isPiecewiseContMDiffOn (g : SingularRiemannianMetric I n M)
    {γ : ℝ → M} {a b : ℝ} (hγ : TauCeti.Manifold.IsPiecewiseContMDiffOn I 1 γ a b) :
    IntegrableOn (fun t ↦ g.seminorm (γ t) (mfderiv 𝓘(ℝ) I γ t 1)) (Icc a b) :=
  hγ.induction_on (P := fun u v ↦ IntegrableOn _ (Icc u v))
    (fun _ _ huv hpiece ↦ integrableOn_of_continuousOn_curveVelocityWithin
      (fun x v ↦ g.seminorm x v) (Real.continuous_sqrt.continuousOn.comp
        (g.continuousOn_form_curveVelocityWithin huv hpiece) fun _ _ ↦ Set.mem_univ _))
    fun _ _ _ huv hvw ih₁ ih₂ ↦ by
      rw [← Icc_union_Icc_eq_Icc huv.le hvw.le]
      exact ih₁.union ih₂

/-- Along any piecewise $C^1$ curve on `[a, b]`, the quadratic form along the velocity is
integrable on `Icc a b`. -/
theorem integrableOn_form_of_isPiecewiseContMDiffOn (g : SingularRiemannianMetric I n M)
    {γ : ℝ → M} {a b : ℝ} (hγ : TauCeti.Manifold.IsPiecewiseContMDiffOn I 1 γ a b) :
    IntegrableOn (fun t ↦ g.form (γ t) (mfderiv 𝓘(ℝ) I γ t 1) (mfderiv 𝓘(ℝ) I γ t 1))
      (Icc a b) :=
  hγ.induction_on (P := fun u v ↦ IntegrableOn _ (Icc u v))
    (fun _ _ huv hpiece ↦ integrableOn_of_continuousOn_curveVelocityWithin
      (fun x v ↦ g.form x v v) (g.continuousOn_form_curveVelocityWithin huv hpiece))
    fun _ _ _ huv hvw ih₁ ih₂ ↦ by
      rw [← Icc_union_Icc_eq_Icc huv.le hvw.le]
      exact ih₁.union ih₂

/-- Additivity of pseudolength over $a \le b \le c$ for a piecewise $C^1$ curve on `[a, c]`. -/
theorem pseudoLength_add_of_le (g : SingularRiemannianMetric I n M) {γ : ℝ → M}
    {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hγ : TauCeti.Manifold.IsPiecewiseContMDiffOn I 1 γ a c) :
    g.pseudoLength γ a b + g.pseudoLength γ b c = g.pseudoLength γ a c := by
  have hint := g.integrableOn_seminorm_of_isPiecewiseContMDiffOn hγ
  rw [pseudoLength_def, pseudoLength_def, pseudoLength_def, integral_Icc_eq_integral_Ioc,
    integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← setIntegral_union (Set.disjoint_left.mpr fun _ (h1 : _ ∈ Ioc a b) (h2 : _ ∈ Ioc b c) ↦
        not_lt.mpr h1.2 h2.1)
      measurableSet_Ioc ((hint.mono_set (Icc_subset_Icc_right hbc)).mono_set Ioc_subset_Icc_self)
      ((hint.mono_set (Icc_subset_Icc_left hab)).mono_set Ioc_subset_Icc_self),
    Ioc_union_Ioc_eq_Ioc hab hbc]

/-- Additivity of pseudolength when concatenating adjacent piecewise $C^1$ restrictions. -/
theorem pseudoLength_add (g : SingularRiemannianMetric I n M) {γ : ℝ → M} {a b c : ℝ}
    (h1 : TauCeti.Manifold.IsPiecewiseContMDiffOn I 1 γ a b)
    (h2 : TauCeti.Manifold.IsPiecewiseContMDiffOn I 1 γ b c) :
    g.pseudoLength γ a b + g.pseudoLength γ b c = g.pseudoLength γ a c :=
  g.pseudoLength_add_of_le h1.lt.le h2.lt.le (h1.trans h2)

/-- Pseudolength of `concatPath γ₁ γ₂` on `[0, 1]` is the sum of the pseudolengths of `γ₁` and
`γ₂`. -/
theorem pseudoLength_concatPath (g : SingularRiemannianMetric I n M) {γ₁ γ₂ : ℝ → M}
    (hγ₁ : TauCeti.Manifold.IsPiecewiseContMDiffOn I 1 γ₁ 0 1)
    (hγ₂ : TauCeti.Manifold.IsPiecewiseContMDiffOn I 1 γ₂ 0 1) (hjoin : γ₁ 1 = γ₂ 0) :
    g.pseudoLength (concatPath γ₁ γ₂) 0 1 = g.pseudoLength γ₁ 0 1 + g.pseudoLength γ₂ 0 1 := by
  rw [← g.pseudoLength_add_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1) (isPiecewiseContMDiffOn_concatPath hγ₁ hγ₂ hjoin),
    g.pseudoLength_congr (γ₁ := concatPath γ₁ γ₂) (γ₂ := fun t ↦ γ₁ (2 * t + 0)) fun t ht ↦ by
      simp only [concatPath_def, ht.2, ↓reduceIte, add_zero],
    g.pseudoLength_congr (γ₁ := concatPath γ₁ γ₂) (γ₂ := fun t ↦ γ₂ (2 * t + (-1))) fun t ht ↦ by
      rw [concatPath_def]
      split_ifs with hle
      · obtain rfl : t = 1 / 2 := le_antisymm hle ht.1
        norm_num [hjoin]
      · ring_nf,
    g.pseudoLength_comp_linear γ₁ (by norm_num) 0 0 (1 / 2),
    g.pseudoLength_comp_linear γ₂ (by norm_num) (-1) (1 / 2) 1]
  norm_num

/-- Cauchy–Schwarz inequality relating pseudolength and curve energy on `[a, b]`:
$L(\gamma)^2 \le (b - a) E(\gamma)$. -/
theorem pseudoLength_sq_le_curveEnergy (g : SingularRiemannianMetric I n M)
    {γ : ℝ → M} {a b : ℝ} (hγ : TauCeti.Manifold.IsPiecewiseContMDiffOn I 1 γ a b) :
    g.pseudoLength γ a b ^ 2 ≤ (b - a) * g.curveEnergy γ a b := by
  have hint_s := g.integrableOn_seminorm_of_isPiecewiseContMDiffOn hγ
  have hint_e := g.integrableOn_form_of_isPiecewiseContMDiffOn hγ
  let c := g.pseudoLength γ a b / (b - a)
  have hba : 0 < b - a := sub_pos.mpr hγ.lt
  have h0 : 0 ≤ ∫ t in Icc a b, (g.seminorm (γ t) (mfderiv 𝓘(ℝ) I γ t 1) - c) ^ 2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : ∀ t, (g.seminorm (γ t) (mfderiv 𝓘(ℝ) I γ t 1) - c) ^ 2 =
      g.form (γ t) (mfderiv 𝓘(ℝ) I γ t 1) (mfderiv 𝓘(ℝ) I γ t 1) -
        2 * c * g.seminorm (γ t) (mfderiv 𝓘(ℝ) I γ t 1) + c ^ 2 := fun t ↦ by
    rw [sub_sq, seminorm_sq]
    ring
  simp_rw [hexp] at h0
  have hint_diff : Integrable
      (fun t ↦ g.form (γ t) (mfderiv 𝓘(ℝ) I γ t 1) (mfderiv 𝓘(ℝ) I γ t 1) -
        2 * c * g.seminorm (γ t) (mfderiv 𝓘(ℝ) I γ t 1))
      (volume.restrict (Icc a b)) :=
    Integrable.sub hint_e (Integrable.const_mul hint_s (2 * c))
  rw [integral_add hint_diff (integrableOn_const (hs := measure_Icc_lt_top.ne)),
    integral_sub hint_e (Integrable.const_mul hint_s (2 * c)), integral_const_mul,
    setIntegral_const, Real.volume_real_Icc_of_le hγ.lt.le, smul_eq_mul,
    ← curveEnergy_def, ← pseudoLength_def] at h0
  nlinarith [show (b - a) * c = g.pseudoLength γ a b by
    dsimp only [c]; exact mul_div_cancel₀ _ hba.ne']

/-- Pseudolength is invariant under pullback along a $C^{n+1}$ map on piecewise $C^1$ curves. -/
theorem pseudoLength_pullback
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
    (g : SingularRiemannianMetric J n N) (f : M → N) (hf : ContMDiff I J (n + 1) f)
    {γ : ℝ → M} {a b : ℝ} (hγ : TauCeti.Manifold.IsPiecewiseContMDiffOn I 1 γ a b) :
    (g.pullback f hf).pseudoLength γ a b = g.pseudoLength (f ∘ γ) a b := by
  refine hγ.induction_on (P := fun u v ↦ a ≤ u → v ≤ b →
    (g.pullback f hf).pseudoLength γ u v = g.pseudoLength (f ∘ γ) u v) ?_ ?_ le_rfl le_rfl
  · intro u v huv hpiece _ _
    rw [pseudoLength_def, pseudoLength_def,
      ← setIntegral_congr_set (Ioo_ae_eq_Icc (μ := volume)),
      ← setIntegral_congr_set (Ioo_ae_eq_Icc (μ := volume))]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [pullback_seminorm, mfderiv_comp t (hf.mdifferentiableAt (by simp))
      ((hpiece.mdifferentiableOn one_ne_zero t (Ioo_subset_Icc_self ht)).mdifferentiableAt
        (Icc_mem_nhds ht.1 ht.2)), ContinuousLinearMap.comp_apply, Function.comp_apply]
  · intro u v w huv hvw ih₁ ih₂ hau hwb
    have hγ_uv := hγ.mono hau huv (hvw.le.trans hwb)
    have hγ_vw := hγ.mono (hau.trans huv.le) hvw hwb
    rw [← (g.pullback f hf).pseudoLength_add hγ_uv hγ_vw,
      ← g.pseudoLength_add (isPiecewiseContMDiffOn_comp_contMDiff hγ_uv (hf.of_le (by simp)))
        (isPiecewiseContMDiffOn_comp_contMDiff hγ_vw (hf.of_le (by simp))),
      ih₁ hau (hvw.le.trans hwb), ih₂ (hau.trans huv.le) hwb]

/-- For a Riemannian metric `g`, the pseudolength of a piecewise $C^1$ curve agrees with the
real part of `Manifold.pathELength`. -/
theorem pseudoLength_ofRiemannianMetric_eq_toReal_pathELength
    (g : Bundle.ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    {γ : ℝ → M} {a b : ℝ} (hγ : TauCeti.Manifold.IsPiecewiseContMDiffOn I 1 γ a b) :
    (ofRiemannianMetric g).pseudoLength γ a b =
      (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
       Manifold.pathELength I γ a b).toReal := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  rw [pseudoLength_def, Manifold.pathELength_eq_lintegral_mfderiv_Icc,
    integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun t ↦ (ofRiemannianMetric g).seminorm_nonneg (γ t) _)
      ((ofRiemannianMetric g).integrableOn_seminorm_of_isPiecewiseContMDiffOn
        hγ).aestronglyMeasurable]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
  rw [seminorm_def, ofRiemannianMetric_form]
  change ENNReal.ofReal √(inner ℝ (mfderiv 𝓘(ℝ) I γ t 1) (mfderiv 𝓘(ℝ) I γ t 1)) = _
  rw [← norm_eq_sqrt_real_inner, ofReal_norm]

/-- Along a piecewise $C^1$ curve on `[a, b]` with respect to a positive definite singular
Riemannian metric on a Hausdorff manifold, vanishing pseudolength implies the curve is constant
on `[a, b]`. -/
theorem eqOn_const_of_pseudoLength_eq_zero [T2Space M]
    (g : SingularRiemannianMetric I n M) (hg : g.IsPosDef)
    {γ : ℝ → M} {a b : ℝ} (hγ : TauCeti.Manifold.IsPiecewiseContMDiffOn I 1 γ a b)
    (hlen : g.pseudoLength γ a b = 0) : ∀ t ∈ Icc a b, γ t = γ a := by
  refine hγ.induction_on
    (P := fun r s ↦ a ≤ r → s ≤ b → g.pseudoLength γ r s = 0 → ∀ t ∈ Icc r s, γ t = γ r)
    ?_ ?_ le_rfl le_rfl hlen
  · intro r s hrs hpiece _ _ hlen_rs
    have hsqrt : ContinuousOn
        (fun t ↦ g.seminorm (γ t) (TauCeti.Manifold.curveVelocityWithin I γ (Icc r s) t))
        (Icc r s) :=
      Real.continuous_sqrt.continuousOn.comp
        (g.continuousOn_form_curveVelocityWithin hrs hpiece) fun _ _ ↦ Set.mem_univ _
    have hae : (fun u ↦ g.seminorm (γ u) (mfderiv 𝓘(ℝ) I γ u 1)) =ᵐ[volume.restrict (Ioo r s)]
        0 :=
      (setIntegral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall fun u ↦ g.seminorm_nonneg (γ u) _)
        ((integrableOn_of_continuousOn_curveVelocityWithin _ hsqrt).congr_set_ae
          (Ioo_ae_eq_Icc (μ := volume)))).mp (by
        rwa [pseudoLength_def, ← setIntegral_congr_set (Ioo_ae_eq_Icc (μ := volume))] at hlen_rs)
    have hcont_ioo : ContinuousOn (fun u ↦ g.seminorm (γ u) (mfderiv 𝓘(ℝ) I γ u 1)) (Ioo r s) :=
      (hsqrt.mono Ioo_subset_Icc_self).congr fun u hu ↦ by
        dsimp only
        rw [TauCeti.Manifold.curveVelocityWithin_of_mem_nhds (Icc_mem_nhds hu.1 hu.2),
          TauCeti.Manifold.curveVelocity_apply]
        rfl
    have hmf_zero : ∀ t ∈ Ioo r s, mfderiv 𝓘(ℝ) I γ t = 0 := fun t ht ↦
      ContinuousLinearMap.ext_ring <| by_contra fun hne ↦ (hg (γ t) _ hne).ne' <|
        (g.seminorm_eq_zero_iff _ _).mp <|
          MeasureTheory.Measure.eqOn_Ioo_of_ae_eq (μ := volume) hae hcont_ioo
            continuousOn_const ht
    have hlc : IsLocallyConstant (fun t : Ioo r s ↦ γ t.val) :=
      (IsLocallyConstant.iff_eventually_eq _).mpr fun ⟨t, ht⟩ ↦ by
        change {y : Ioo r s | γ y.val = γ t} ∈ 𝓝 (⟨t, ht⟩ : Ioo r s)
        rw [nhds_subtype_eq_comap]
        exact Filter.mem_comap.mpr ⟨{x | γ x = γ t},
          ((hpiece.mdifferentiableOn one_ne_zero).mono Ioo_subset_Icc_self
            ).eventuallyEq_const_of_mfderiv_eq_zero isOpen_Ioo hmf_zero ht, fun _ h ↦ h⟩
    have _ : PreconnectedSpace (Ioo r s) :=
      isPreconnected_iff_preconnectedSpace.mp (isPreconnected_Ioo (a := r) (b := s))
    have hconst_ioo : EqOn γ (fun _ ↦ γ ((r + s) / 2)) (Ioo r s) := fun t ht ↦
      hlc.apply_eq_of_preconnectedSpace ⟨t, ht⟩ ⟨(r + s) / 2, ⟨by linarith, by linarith⟩⟩
    have hconst_closed := hconst_ioo.of_subset_closure hpiece.continuousOn continuousOn_const
      Ioo_subset_Icc_self (closure_Ioo hrs.ne).superset
    exact fun t ht ↦ (hconst_closed ht).trans (hconst_closed (left_mem_Icc.mpr hrs.le)).symm
  · intro r m s hrm hms ih₁ ih₂ har hsb hlen_rs
    have hsum : g.pseudoLength γ r m + g.pseudoLength γ m s = 0 := by
      rw [g.pseudoLength_add (hγ.mono har hrm (hms.le.trans hsb))
        (hγ.mono (har.trans hrm.le) hms hsb), hlen_rs]
    have hlen1 := le_antisymm (by linarith [g.pseudoLength_nonneg γ m s])
      (g.pseudoLength_nonneg γ r m)
    have hlen2 := le_antisymm (by linarith [g.pseudoLength_nonneg γ r m])
      (g.pseudoLength_nonneg γ m s)
    intro t ht
    rcases le_or_gt t m with htm | hmt
    · exact ih₁ har (hms.le.trans hsb) hlen1 t ⟨ht.1, htm⟩
    · exact (ih₂ (har.trans hrm.le) hsb hlen2 t ⟨hmt.le, ht.2⟩).trans
        (ih₁ har (hms.le.trans hsb) hlen1 m (right_mem_Icc.mpr hrm.le))

end ManifoldIntegrability

end LengthAndEnergy

/-! ### Concrete Euclidean and degenerate pullback benchmarks on $\mathbb{R}$ and $\mathbb{R}^2$ -/

section Benchmarks

/-- The standard Euclidean singular Riemannian metric $g_x(v, w) = v w$ on $\mathbb{R}$. -/
def euclideanReal : SingularRiemannianMetric 𝓘(ℝ) ∞ ℝ :=
  ofSimplified (fun _ ↦ ContinuousLinearMap.mul ℝ ℝ)
    (fun _ v w ↦ mul_comm v w) (fun _ v ↦ mul_self_nonneg v) contDiff_const

@[simp]
theorem euclideanReal_form (x v w : ℝ) :
    euclideanReal.form x v w = v * w := by
  rfl

@[simp]
theorem euclideanReal_seminorm (x v : ℝ) :
    euclideanReal.seminorm x v = |v| := by
  change √(v * v) = |v|
  rw [← sq, Real.sqrt_sq_eq_abs]

/-- The standard Euclidean singular metric on $\mathbb{R}$ is positive definite. -/
theorem isPosDef_euclideanReal : euclideanReal.IsPosDef := by
  intro x v hv
  let u : ℝ := v
  have hu : u ≠ 0 := hv
  exact mul_self_pos.mpr hu

/-- On $\mathbb{R}$, the Euclidean pseudolength of the identity curve on $[a, b]$ ($a \le b$)
equals $b - a$. -/
theorem euclideanReal_pseudoLength_segment {a b : ℝ} (hab : a ≤ b) :
    euclideanReal.pseudoLength id a b = b - a := by
  rw [pseudoLength_def]
  have hpt : ∀ t : ℝ, euclideanReal.seminorm (id t) (mfderiv 𝓘(ℝ) 𝓘(ℝ) id t 1) = 1 := fun t ↦ by
    rw [mfderiv_id, ContinuousLinearMap.id_apply]
    change euclideanReal.seminorm t (1 : ℝ) = 1
    rw [euclideanReal_seminorm, abs_one]
  simp_rw [hpt]
  rw [setIntegral_const, Real.volume_real_Icc_of_le hab, smul_eq_mul, mul_one]

/-- Degenerate rank-$1$ singular Riemannian metric on $\mathbb{R} \times \mathbb{R}$ obtained by
pulling back `euclideanReal` along `Prod.fst`. -/
def fstPullbackMetric : SingularRiemannianMetric 𝓘(ℝ, ℝ × ℝ) ∞ (ℝ × ℝ) :=
  euclideanReal.pullback Prod.fst (contMDiff_iff_contDiff.mpr contDiff_fst)

/-- Unfolding formula for `Manifold.SingularRiemannianMetric.fstPullbackMetric`. -/
theorem fstPullbackMetric_def :
    fstPullbackMetric =
      euclideanReal.pullback Prod.fst (contMDiff_iff_contDiff.mpr contDiff_fst) := by
  rfl

@[simp]
theorem fstPullbackMetric_form (p v w : ℝ × ℝ) :
    fstPullbackMetric.form p v w = v.1 * w.1 := by
  change euclideanReal.form p.1 (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) Prod.fst p v)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) Prod.fst p w) = v.1 * w.1
  rw [mfderiv_eq_fderiv, fderiv_fst]
  rfl

/-- The null subspace of `fstPullbackMetric` at every $p \in \mathbb{R} \times \mathbb{R}$ is the
vertical axis $\{v \mid v_1 = 0\}$. -/
theorem mem_nullSubspace_fstPullbackMetric_iff (p v : ℝ × ℝ) :
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) ∈ fstPullbackMetric.nullSubspace p ↔ v.1 = 0 := by
  let vt : TangentSpace 𝓘(ℝ, ℝ × ℝ) p := v
  change vt ∈ (euclideanReal.pullback Prod.fst
    (contMDiff_iff_contDiff.mpr contDiff_fst)).nullSubspace p ↔ v.1 = 0
  rw [mem_nullSubspace_pullback_iff euclideanReal isPosDef_euclideanReal
    (contMDiff_iff_contDiff.mpr contDiff_fst) p vt, mfderiv_eq_fderiv, fderiv_fst]
  rfl

/-- The degenerate rank-$1$ metric `fstPullbackMetric` on $\mathbb{R} \times \mathbb{R}$ is not
positive definite. -/
theorem not_isPosDef_fstPullbackMetric : ¬ fstPullbackMetric.IsPosDef := by
  rw [isPosDef_iff]
  push Not
  let p₀ : ℝ × ℝ := (0, 0)
  let v₀ : TangentSpace 𝓘(ℝ, ℝ × ℝ) p₀ := ((0 : ℝ), (1 : ℝ))
  refine ⟨p₀, v₀, ?_, ?_⟩
  · intro h0
    have h1 : ((0 : ℝ), (1 : ℝ)).2 = (0 : ℝ × ℝ).2 := congrArg Prod.snd h0
    norm_num at h1
  · change fstPullbackMetric.form p₀ ((0 : ℝ), (1 : ℝ)) ((0 : ℝ), (1 : ℝ)) ≤ 0
    rw [fstPullbackMetric_form]
    norm_num

/-- Along the nonconstant vertical curve $t \mapsto (0, t)$ on $[0, 1]$, `fstPullbackMetric`
assigns vanishing pseudolength, demonstrating sharpness of `IsPosDef` in
`eqOn_const_of_pseudoLength_eq_zero`. -/
theorem fstPullbackMetric_pseudoLength_vertical_eq_zero :
    fstPullbackMetric.pseudoLength (fun t : ℝ ↦ ((0 : ℝ), t)) 0 1 = 0 := by
  have hγ : TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, ℝ × ℝ) 1
      (fun t : ℝ ↦ ((0 : ℝ), t)) 0 1 :=
    .of_contMDiffOn zero_lt_one
      (contMDiff_iff_contDiff.mpr (contDiff_const.prodMk contDiff_id)).contMDiffOn
  rw [fstPullbackMetric,
    euclideanReal.pseudoLength_pullback Prod.fst (contMDiff_iff_contDiff.mpr contDiff_fst) hγ]
  have hcomp : Prod.fst ∘ (fun t : ℝ ↦ ((0 : ℝ), t)) = fun _ : ℝ ↦ (0 : ℝ) := rfl
  rw [hcomp, pseudoLength_def]
  have h0 : ∀ t : ℝ,
      euclideanReal.seminorm (0 : ℝ) (mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun _ : ℝ ↦ (0 : ℝ)) t 1) = 0 :=
    fun t ↦ by rw [mfderiv_const, zero_apply, seminorm_zero]
  simp_rw [h0, integral_zero]

end Benchmarks

end SingularRiemannianMetric

end Manifold
