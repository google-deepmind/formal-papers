/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import PaperLib.Geometry.Riemannian.PullbackConnection
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Coordinate.Frame
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Splitting
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Musical
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Curved-Ambient Pseudo-Riemannian Submanifold Geometry

Curved-ambient submanifold theory for smooth pseudo-Riemannian isometric immersions
`f : C^∞⟮I, M; J, N⟯` between arbitrary-signature nondegenerate metrics `gM`, `gN` without
`[RiemannianBundle]` or positivity assumptions. All constructions work for any smooth ambient
covariant derivative `cov` on `TN` and specialize to `gN.leviCivitaConnection` and
`cov.addOneForm A`. Higher-order van der Waerden--Bortolotti derivatives and the curved-ambient
Gauss/Codazzi curvature equations are developed in
`PaperLib.Geometry.PseudoRiemannian.SubmanifoldCurvature`.

## Main declarations

- `TauCeti.Manifold.IsPseudoIsometricImmersion`,
  `TauCeti.Manifold.IsPseudoIsometricImmersion.injective_mfderiv`: isometric immersions.
- `TauCeti.Manifold.IsNormalAt`, `TauCeti.Manifold.IsNormalSection`,
  `TauCeti.Manifold.pushforwardVec`, `TauCeti.Manifold.tanPull`, `TauCeti.Manifold.tanProj`,
  `TauCeti.Manifold.norProj` and smoothness: orthogonal tangential/normal splitting.
- `TauCeti.Manifold.inducedConn`, `TauCeti.Manifold.contMDiffCovariantDerivative_inducedConn`,
  `TauCeti.Manifold.inducedConn_isMetricCompatible`, `TauCeti.Manifold.inducedConn_torsion_eq_zero`,
  `TauCeti.Manifold.inducedConn_leviCivitaConnection_eq`, `TauCeti.Manifold.inducedConn_addOneForm`,
  `TauCeti.Manifold.secondFundForm`, `TauCeti.Manifold.secondFundFormBilin`,
  `TauCeti.Manifold.pullback_pushforwardVec_eq_add_secondFundForm`,
  `TauCeti.Manifold.secondFundForm_comm_of_torsion_eq_zero`,
  `TauCeti.Manifold.secondFundForm_addOneForm_eq`: induced connection, SFF, and Gauss formula.
- `TauCeti.Manifold.submanifoldShapeOp`,
  `TauCeti.Manifold.gM_submanifoldShapeOp_eq_gN_secondFundForm`,
  `TauCeti.Manifold.normalConn`, `TauCeti.Manifold.normalConn_smul_section`,
  `TauCeti.Manifold.pullback_normal_eq_neg_submanifoldShapeOp_add_normalConn`: shape
  operator, normal connection, and Weingarten formula.
- `TauCeti.Manifold.meanCurvature`, `TauCeti.Manifold.meanCurvature_eq_sum_pseudoOrthonormal`,
  `TauCeti.Manifold.IsTotallyGeodesic`, `TauCeti.Manifold.IsMinimal`,
  `TauCeti.Manifold.IsTotallyUmbilical`: mean curvature and extrinsic curvature classes.

## References

* Shyamal Kumar Hui, Laurian-Ioan Piscoran, Tanumoy Pal, *Invariant submanifolds of
  (LCS)n-Manifolds with respect to quarter symmetric metric connection*, arXiv:1706.09159 (2017)
  (source licensed under CC BY 4.0).
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Module Set VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold

/-! ### 1. Pseudo-Riemannian Isometric Immersions and Orthogonal Splitting -/

section ImmersionAndBasic

variable {EM HM M EN HN N : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {I : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M]
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  {J : ModelWithCorners ℝ EN HN} [TopologicalSpace N] [ChartedSpace HN N]

section Immersion
variable [IsManifold I ∞ M] [IsManifold J ∞ N]

/-- A smooth map `f : C^∞⟮I, M; J, N⟯` is a **pseudo-Riemannian isometric immersion** from
`(M, gM)` to `(N, gN)` if `gN (f x) (df_x u) (df_x v) = gM x u v` for all `x, u, v`. -/
def IsPseudoIsometricImmersion (gM : ContMDiffNondegenerateMetric (I := I) (M := M))
    (gN : ContMDiffNondegenerateMetric (I := J) (M := N)) (f : C^∞⟮I, M; J, N⟯) : Prop :=
  ∀ (x : M) (u v : TangentSpace I x), gN (f x) (mfderiv I J f x u) (mfderiv I J f x v) = gM x u v

theorem isPseudoIsometricImmersion_def
    (gM : ContMDiffNondegenerateMetric (I := I) (M := M))
    (gN : ContMDiffNondegenerateMetric (I := J) (M := N)) (f : C^∞⟮I, M; J, N⟯) :
    IsPseudoIsometricImmersion gM gN f ↔ ∀ (x : M) (u v : TangentSpace I x),
      gN (f x) (mfderiv I J f x u) (mfderiv I J f x v) = gM x u v := Iff.rfl

@[grind =] theorem isPseudoIsometricImmersion_iff
    (gM : ContMDiffNondegenerateMetric (I := I) (M := M))
    (gN : ContMDiffNondegenerateMetric (I := J) (M := N)) (f : C^∞⟮I, M; J, N⟯) :
    IsPseudoIsometricImmersion gM gN f ↔ ∀ (x : M) (u v : TangentSpace I x),
      gN (f x) (mfderiv I J f x u) (mfderiv I J f x v) = gM x u v := Iff.rfl

/-- The differential of a pseudo-Riemannian isometric immersion is injective at every point. -/
theorem IsPseudoIsometricImmersion.injective_mfderiv
    {gM : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {gN : ContMDiffNondegenerateMetric (I := J) (M := N)} {f : C^∞⟮I, M; J, N⟯}
    (hf : IsPseudoIsometricImmersion gM gN f) (x : M) : Function.Injective (mfderiv I J f x) := by
  intro u v huv; rw [← sub_eq_zero]; refine (gM.nondegenerate x).1 (u - v) fun w ↦ ?_
  change gM x (u - v) w = 0
  rw [← hf x (u - v) w, map_sub, huv, sub_self, map_zero, zero_apply]
end Immersion

section NormalPred
variable [IsManifold J ∞ N] (gN : ContMDiffNondegenerateMetric (I := J) (M := N))
  (f : C^∞⟮I, M; J, N⟯)

/-- Pointwise normality: `w ∈ T_{f x} N` is normal when `gN`-orthogonal to `df_x(T_x M)`. -/
def IsNormalAt (x : M) (w : TangentSpace J (f x)) : Prop :=
  ∀ v : TangentSpace I x, gN (f x) w (mfderiv I J f x v) = 0

theorem isNormalAt_def (x : M) (w : TangentSpace J (f x)) :
    IsNormalAt gN f x w ↔ ∀ v : TangentSpace I x, gN (f x) w (mfderiv I J f x v) = 0 := Iff.rfl

@[simp, grind =] theorem isNormalAt_iff (x : M) (w : TangentSpace J (f x)) :
    IsNormalAt gN f x w ↔ ∀ v : TangentSpace I x, gN (f x) w (mfderiv I J f x v) = 0 := Iff.rfl

/-- A section `V` of `f *ᵖ TN` is a **normal section** if `V x` is normal at every `x : M`. -/
def IsNormalSection (V : Π x : M, ((f : M → N) *ᵖ (TangentSpace J)) x) : Prop :=
  ∀ x : M, IsNormalAt gN f x (V x)

theorem isNormalSection_def (V : Π x : M, ((f : M → N) *ᵖ (TangentSpace J)) x) :
    IsNormalSection gN f V ↔ ∀ x : M, IsNormalAt gN f x (V x) := Iff.rfl

@[simp, grind =] theorem isNormalSection_iff (V : Π x : M, ((f : M → N) *ᵖ (TangentSpace J)) x) :
    IsNormalSection gN f V ↔ ∀ x : M, IsNormalAt gN f x (V x) := Iff.rfl

/-- Sum of two normal vectors at `x` is normal at `x`. -/
theorem isNormalAt_add {x : M} {w₁ w₂ : TangentSpace J (f x)} (h₁ : IsNormalAt gN f x w₁)
    (h₂ : IsNormalAt gN f x w₂) : IsNormalAt gN f x (w₁ + w₂) := fun v ↦ by simp [h₁ v, h₂ v]

/-- Difference of two normal vectors at `x` is normal at `x`. -/
theorem isNormalAt_sub {x : M} {w₁ w₂ : TangentSpace J (f x)} (h₁ : IsNormalAt gN f x w₁)
    (h₂ : IsNormalAt gN f x w₂) : IsNormalAt gN f x (w₁ - w₂) := fun v ↦ by simp [h₁ v, h₂ v]

/-- Scalar multiple of a normal vector at `x` is normal at `x`. -/
theorem isNormalAt_smul {x : M} (c : ℝ) {w : TangentSpace J (f x)} (h : IsNormalAt gN f x w) :
    IsNormalAt gN f x (c • w) := fun v ↦ by simp [h v]
end NormalPred

/-- The **pushforward vector field** `y ↦ df_y(Y y)` along `f`, as a section of `f *ᵖ TN`. -/
def pushforwardVec (f : C^∞⟮I, M; J, N⟯) (Y : Π x : M, TangentSpace I x) :
    Π x : M, ((f : M → N) *ᵖ (TangentSpace J)) x := fun x ↦ mfderiv I J f x (Y x)

theorem pushforwardVec_def (f : C^∞⟮I, M; J, N⟯)
    (Y : Π x : M, TangentSpace I x) (x : M) : pushforwardVec f Y x = mfderiv I J f x (Y x) := by rfl

@[simp, grind =] theorem pushforwardVec_apply (f : C^∞⟮I, M; J, N⟯)
    (Y : Π x : M, TangentSpace I x) (x : M) : pushforwardVec f Y x = mfderiv I J f x (Y x) := by rfl

section SmoothPushforward
variable [IsManifold I ∞ M] [IsManifold J ∞ N] (f : C^∞⟮I, M; J, N⟯)

/-- Pushing forward a `C^n` (`n ≤ ∞`) vector field along `f` yields a `C^n` section on `u`. -/
theorem contMDiffOn_pushforwardVec {n : ℕ∞ω} (hn : n ≤ ∞) {u : Set M}
    {Y : Π x : M, TangentSpace I x} (hY : CMDiff[u] n (T% Y)) :
    ContMDiffOn I (I.prod 𝓘(ℝ, EN)) n
      (fun x ↦ TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J)) x (pushforwardVec f Y x))
      u := by
  have hn1 : n + 1 ≤ ∞ := by simpa only [show (∞ : ℕ∞ω) + 1 = ∞ by simp] using add_le_add_left hn 1
  have htan := (f.contMDiff.contMDiff_tangentMap hn1).comp_contMDiffOn hY
  intro x hx; rw [Bundle.contMDiffWithinAt_totalSpace_iff]
  exact ⟨contMDiffWithinAt_id, (Bundle.contMDiffWithinAt_totalSpace_iff.mp (htan x hx)).2⟩

/-- Pushing forward a `C^n` (`n ≤ ∞`) vector field along `f` yields a `C^n` section of `f *ᵖ TN`. -/
theorem contMDiff_pushforwardVec {n : ℕ∞ω} (hn : n ≤ ∞) {Y : Π x : M, TangentSpace I x}
    (hY : CMDiff n (T% Y)) :
    ContMDiff I (I.prod 𝓘(ℝ, EN)) n (fun x ↦
      TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J)) x (pushforwardVec f Y x)) :=
  contMDiffOn_univ.mp (contMDiffOn_pushforwardVec f hn hY.contMDiffOn)

/-- Pushing forward a differentiable vector field yields a differentiable section of `f *ᵖ TN`. -/
theorem mdifferentiableAt_pushforwardVec {Y : Π x : M, TangentSpace I x} {x : M}
    (hY : MDiffAt (T% Y) x) :
    MDifferentiableAt I (I.prod 𝓘(ℝ, EN))
      (fun y ↦ TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J)) y (pushforwardVec f Y y))
      x := by
  have hcomp : MDifferentiableAt I (J.prod 𝓘(ℝ, EN))
      (fun y ↦ TotalSpace.mk' EN (E := TangentSpace J) (f y) (mfderiv I J f y (Y y))) x :=
    (((f.contMDiff.contMDiff_tangentMap (m := 1) (by simp)).mdifferentiable one_ne_zero) _).comp x
      hY
  rw [mdifferentiableAt_section_iff]
  exact ((mdifferentiableAt_totalSpace_iff (IB := J) (F := EN) (E := TangentSpace J)
    (fun y ↦ TotalSpace.mk' EN (E := TangentSpace J) (f y) (mfderiv I J f y (Y y)))).mp hcomp).2
end SmoothPushforward
end ImmersionAndBasic

section Splitting
variable {EM HM M EN HN N : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
  [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]
  [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN}
  [TopologicalSpace N] [ChartedSpace HN N] [IsManifold J ∞ N]
  (gM : ContMDiffNondegenerateMetric (I := I) (M := M))
  (gN : ContMDiffNondegenerateMetric (I := J) (M := N)) (f : C^∞⟮I, M; J, N⟯)

/-- The **tangential pullback** `tanPull gM gN f x w ∈ T_x M`, characterized by
`gM x (tanPull gM gN f x w) v = gN (f x) w (df_x v)`. -/
def tanPull (x : M) (w : TangentSpace J (f x)) : TangentSpace I x :=
  gM.sharp x ((gN (f x) w).comp (mfderiv I J f x)).toLinearMap

theorem tanPull_def (x : M) (w : TangentSpace J (f x)) :
    tanPull gM gN f x w = gM.sharp x ((gN (f x) w).comp (mfderiv I J f x)).toLinearMap := by rfl

/-- The **tangential projection** `tanProj gM gN f x w = df_x (tanPull gM gN f x w)`. -/
def tanProj (x : M) (w : TangentSpace J (f x)) : TangentSpace J (f x) :=
  mfderiv I J f x (tanPull gM gN f x w)

theorem tanProj_def (x : M) (w : TangentSpace J (f x)) :
    tanProj gM gN f x w = mfderiv I J f x (tanPull gM gN f x w) := by rfl

/-- The **normal projection** `norProj gM gN f x w = w - tanProj gM gN f x w`. -/
def norProj (x : M) (w : TangentSpace J (f x)) : TangentSpace J (f x) := w - tanProj gM gN f x w

theorem norProj_def (x : M) (w : TangentSpace J (f x)) :
    norProj gM gN f x w = w - tanProj gM gN f x w := by rfl

@[simp, grind =] theorem gM_tanPull (x : M) (w : TangentSpace J (f x)) (v : TangentSpace I x) :
    gM x (tanPull gM gN f x w) v = gN (f x) w (mfderiv I J f x v) := by
  rw [tanPull_def, gM.apply_sharp_apply]; rfl

/-- Metric characterization of `tanPull` via nondegeneracy of `gM`. -/
theorem tanPull_eq_iff (x : M) (w : TangentSpace J (f x)) (u : TangentSpace I x) :
    tanPull gM gN f x w = u ↔
      ∀ v : TangentSpace I x, gN (f x) w (mfderiv I J f x v) = gM x u v := by
  rw [eq_comm, tanPull_def, gM.eq_sharp_iff]; exact forall_congr' fun _ ↦ eq_comm

@[simp, grind =] theorem tanProj_add_norProj (x : M) (w : TangentSpace J (f x)) :
    tanProj gM gN f x w + norProj gM gN f x w = w := by rw [norProj_def, add_sub_cancel]

/-- Continuous linear map bundling `tanPull` at `x`. -/
def tanPullCLM (x : M) : TangentSpace J (f x) →L[ℝ] TangentSpace I x :=
  (gM x).inverse.comp ((ContinuousLinearMap.precomp ℝ (mfderiv I J f x)).comp (gN (f x)))

@[simp] theorem tanPullCLM_apply (x : M) (w : TangentSpace J (f x)) :
    tanPullCLM gM gN f x w = tanPull gM gN f x w := by
  change (gM x).inverse ((gN (f x) w).comp (mfderiv I J f x)) = tanPull gM gN f x w
  rw [gM.inverse_apply, tanPull_def]

@[simp] theorem tanPull_zero (x : M) : tanPull gM gN f x 0 = 0 := by
  rw [← tanPullCLM_apply, map_zero]

@[simp] theorem tanPull_add (x : M) (w₁ w₂ : TangentSpace J (f x)) :
    tanPull gM gN f x (w₁ + w₂) = tanPull gM gN f x w₁ + tanPull gM gN f x w₂ := by
  simp only [← tanPullCLM_apply, map_add]

@[simp] theorem tanPull_sub (x : M) (w₁ w₂ : TangentSpace J (f x)) :
    tanPull gM gN f x (w₁ - w₂) = tanPull gM gN f x w₁ - tanPull gM gN f x w₂ := by
  simp only [← tanPullCLM_apply, map_sub]

@[simp] theorem tanPull_smul (x : M) (c : ℝ) (w : TangentSpace J (f x)) :
    tanPull gM gN f x (c • w) = c • tanPull gM gN f x w := by
  simp only [← tanPullCLM_apply, map_smul]

@[simp] theorem norProj_zero (x : M) : norProj gM gN f x 0 = 0 := by simp [norProj_def, tanProj_def]

@[simp] theorem norProj_add (x : M) (w₁ w₂ : TangentSpace J (f x)) :
    norProj gM gN f x (w₁ + w₂) = norProj gM gN f x w₁ + norProj gM gN f x w₂ := by
  simp only [norProj_def, tanProj_def, tanPull_add, map_add]; abel

@[simp] theorem norProj_sub (x : M) (w₁ w₂ : TangentSpace J (f x)) :
    norProj gM gN f x (w₁ - w₂) = norProj gM gN f x w₁ - norProj gM gN f x w₂ := by
  simp only [norProj_def, tanProj_def, tanPull_sub, map_sub]; abel

@[simp] theorem norProj_smul (x : M) (c : ℝ) (w : TangentSpace J (f x)) :
    norProj gM gN f x (c • w) = c • norProj gM gN f x w := by
  simp only [norProj_def, tanProj_def, tanPull_smul, map_smul, smul_sub]

/-- Tangential pullback vanishes on any vector normal at `x`. -/
theorem tanPull_of_isNormalAt {x : M} {w : TangentSpace J (f x)}
    (hw : IsNormalAt gN f x w) : tanPull gM gN f x w = 0 :=
  (tanPull_eq_iff gM gN f x w 0).2 fun v ↦ by rw [hw v, map_zero, zero_apply]

/-- Tangential projection vanishes on any vector normal at `x`. -/
theorem tanProj_of_isNormalAt {x : M} {w : TangentSpace J (f x)}
    (hw : IsNormalAt gN f x w) : tanProj gM gN f x w = 0 := by
  rw [tanProj_def, tanPull_of_isNormalAt gM gN f hw, map_zero]

/-- Normal projection fixes any vector normal at `x`. -/
theorem norProj_of_isNormalAt {x : M} {w : TangentSpace J (f x)}
    (hw : IsNormalAt gN f x w) : norProj gM gN f x w = w := by
  rw [norProj_def, tanProj_of_isNormalAt gM gN f hw, sub_zero]

/-- Smoothness of `tanPull` at a point for a `C^n` (`n ≤ ∞`) section of `f *ᵖ TN`. -/
theorem contMDiffAt_tanPull {n : ℕ∞ω} (hn : n ≤ ∞) {x : M}
    {V : Π y : M, ((f : M → N) *ᵖ (TangentSpace J)) y}
    (hV : ContMDiffAt I (I.prod 𝓘(ℝ, EN)) n
      (fun y ↦ TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J)) y (V y)) x) :
    ContMDiffAt I (I.prod 𝓘(ℝ, EM)) n
      (fun y ↦ TotalSpace.mk' EM (E := TangentSpace I) y (tanPull gM gN f y (V y))) x := by
  have hn1 : n + 1 ≤ ∞ := by simpa only [show (∞ : ℕ∞ω) + 1 = ∞ by simp] using add_le_add_left hn 1
  have hVN : ContMDiffAt I (J.prod 𝓘(ℝ, EN)) n
      (fun y ↦ TotalSpace.mk' EN (E := TangentSpace J) (f y) (V y)) x :=
    (Bundle.Pullback.contMDiffAt_lift f ((f.contMDiff.of_le hn) x)).comp x hV
  have hgNf : ContMDiffAt I (J.prod 𝓘(ℝ, EN →L[ℝ] EN →L[ℝ] ℝ)) n
      (fun y ↦ TotalSpace.mk' (EN →L[ℝ] EN →L[ℝ] ℝ)
        (E := fun z ↦ TangentSpace J z →L[ℝ] TangentSpace J z →L[ℝ] ℝ) (f y) (gN (f y))) x :=
    ((gN.contMDiff.of_le hn) (f x)).comp x ((f.contMDiff.of_le hn) x)
  exact gM.contMDiffAt_sharp hn (TauCeti.CotangentBundle.contMDiffAt_mk_comp_mfderiv (g := id)
    (f := f) (fun _ ↦ rfl) (hgNf.clm_bundle_apply hVN) contMDiffAt_id (f.contMDiff x) hn1)

/-- Smoothness of `tanPull` on any global `C^n` (`n ≤ ∞`) section of `f *ᵖ TN`. -/
theorem contMDiff_tanPull {n : ℕ∞ω} (hn : n ≤ ∞) {V : Π x : M, ((f : M → N) *ᵖ (TangentSpace J)) x}
    (hV : ContMDiff I (I.prod 𝓘(ℝ, EN)) n
      (fun x ↦ TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J)) x (V x))) :
    CMDiff n (T% (fun x ↦ tanPull gM gN f x (V x))) := fun x ↦ contMDiffAt_tanPull gM gN f hn (hV x)

/-- Smoothness of `tanProj` on any global `C^n` (`n ≤ ∞`) section of `f *ᵖ TN`. -/
theorem contMDiff_tanProj {n : ℕ∞ω} (hn : n ≤ ∞) {V : Π x : M, ((f : M → N) *ᵖ (TangentSpace J)) x}
    (hV : ContMDiff I (I.prod 𝓘(ℝ, EN)) n
      (fun x ↦ TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J)) x (V x))) :
    ContMDiff I (I.prod 𝓘(ℝ, EN)) n (fun x ↦
      TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J)) x (tanProj gM gN f x (V x))) :=
  contMDiff_pushforwardVec f hn (contMDiff_tanPull gM gN f hn hV)

/-- Smoothness of `norProj` on any global `C^n` (`n ≤ ∞`) section of `f *ᵖ TN`. -/
theorem contMDiff_norProj {n : ℕ∞ω} (hn : n ≤ ∞) {V : Π x : M, ((f : M → N) *ᵖ (TangentSpace J)) x}
    (hV : ContMDiff I (I.prod 𝓘(ℝ, EN)) n
      (fun x ↦ TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J)) x (V x))) :
    ContMDiff I (I.prod 𝓘(ℝ, EN)) n (fun x ↦
      TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J)) x (norProj gM gN f x (V x))) :=
  hV.sub_section (contMDiff_tanProj gM gN f hn hV)

private def pbEquiv (x : M) : ((f : M → N) *ᵖ (TangentSpace J)) x ≃L[ℝ] TangentSpace J (f x) where
  toFun w := w; invFun w := w; left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  continuous_toFun := continuous_id; continuous_invFun := continuous_id

private lemma norProj_pb_add (x : M) (a b : ((f : M → N) *ᵖ (TangentSpace J)) x) :
    norProj gM gN f x (a + b) = norProj gM gN f x a + norProj gM gN f x b :=
  norProj_add gM gN f x a b

private lemma norProj_pb_sub (x : M) (a b : ((f : M → N) *ᵖ (TangentSpace J)) x) :
    norProj gM gN f x (a - b) = norProj gM gN f x a - norProj gM gN f x b :=
  norProj_sub gM gN f x a b

private lemma norProj_pb_smul (x : M) (c : ℝ) (a : ((f : M → N) *ᵖ (TangentSpace J)) x) :
    norProj gM gN f x (c • a) = c • norProj gM gN f x a := norProj_smul gM gN f x c a

private lemma tanPull_pb_sub (x : M) (a b : ((f : M → N) *ᵖ (TangentSpace J)) x) :
    tanPull gM gN f x (a - b) = tanPull gM gN f x a - tanPull gM gN f x b :=
  tanPull_sub gM gN f x a b

section IsometricSplitting
variable {gM gN f}
@[simp, grind =] theorem tanPull_mfderiv (hf : IsPseudoIsometricImmersion gM gN f) (x : M)
    (u : TangentSpace I x) : tanPull gM gN f x (mfderiv I J f x u) = u :=
  (tanPull_eq_iff gM gN f x _ u).2 fun v ↦ hf x u v

@[simp, grind =] theorem tanProj_mfderiv (hf : IsPseudoIsometricImmersion gM gN f) (x : M)
    (u : TangentSpace I x) : tanProj gM gN f x (mfderiv I J f x u) = mfderiv I J f x u := by
  rw [tanProj_def, tanPull_mfderiv hf]

@[simp, grind =] theorem norProj_mfderiv (hf : IsPseudoIsometricImmersion gM gN f) (x : M)
    (u : TangentSpace I x) : norProj gM gN f x (mfderiv I J f x u) = 0 := by
  rw [norProj_def, tanProj_mfderiv hf, sub_self]

/-- For any pseudo-isometric immersion, `norProj` maps every ambient tangent vector into the
normal space at `x`. -/
theorem isNormalAt_norProj (hf : IsPseudoIsometricImmersion gM gN f) (x : M)
    (w : TangentSpace J (f x)) : IsNormalAt gN f x (norProj gM gN f x w) := fun v ↦ by
  rw [norProj_def, tanProj_def, map_sub, sub_apply, hf x, gM_tanPull, sub_self]

@[simp, grind =] theorem gN_norProj_mfderiv (hf : IsPseudoIsometricImmersion gM gN f) (x : M)
    (w : TangentSpace J (f x)) (v : TangentSpace I x) :
    gN (f x) (norProj gM gN f x w) (mfderiv I J f x v) = 0 := isNormalAt_norProj hf x w v

@[simp] theorem norProj_norProj (hf : IsPseudoIsometricImmersion gM gN f) (x : M)
    (w : TangentSpace J (f x)) : norProj gM gN f x (norProj gM gN f x w) = norProj gM gN f x w :=
  norProj_of_isNormalAt gM gN f (isNormalAt_norProj hf x w)

/-- Two ambient tangent vectors at `f x` coincide when their tangential pullbacks and normal
projections agree. -/
theorem eq_of_tanPull_eq_of_norProj_eq {x : M} {w₁ w₂ : TangentSpace J (f x)}
    (htan : tanPull gM gN f x w₁ = tanPull gM gN f x w₂)
    (hnor : norProj gM gN f x w₁ = norProj gM gN f x w₂) : w₁ = w₂ := by
  rw [← tanProj_add_norProj gM gN f x w₁, ← tanProj_add_norProj gM gN f x w₂,
    tanProj_def, tanProj_def, htan, hnor]
end IsometricSplitting
end Splitting

/-! ### 2. Induced Connection, Second Fundamental Form, and Gauss Formula -/

section InducedAndSFF

variable {EM HM M EN HN N : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
  [TopologicalSpace M] [ChartedSpace HM M]
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN}
  [TopologicalSpace N] [ChartedSpace HN N] [IsManifold J ∞ N]

/-- Metric product rule for `cov.pullback I f` on `f *ᵖ TN` when `cov` is `gN`-compatible. -/
theorem mvfderiv_gN_pullback_eq {gN : ContMDiffNondegenerateMetric (I := J) (M := N)}
    {cov : CovariantDerivative J EN (TangentSpace J : N → Type _)}
    (hcov : gN.IsMetricCompatible cov) (f : C^∞⟮I, M; J, N⟯)
    {V W : Π x : M, ((f : M → N) *ᵖ (TangentSpace J)) x} {x : M}
    (hV : MDifferentiableAt I (I.prod 𝓘(ℝ, EN))
      (fun y ↦ TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J)) y (V y)) x)
    (hW : MDifferentiableAt I (I.prod 𝓘(ℝ, EN))
      (fun y ↦ TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J)) y (W y)) x)
    (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ gN (f y) (V y) (W y)) x u =
      gN (f x) (cov.pullback I f V x u) (W x) + gN (f x) (V x) (cov.pullback I f W x u) := by
  let b := Module.finBasis ℝ EN; let e := trivializationAt EN (TangentSpace J : N → Type _) (f x)
  have hx : f x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt EN (TangentSpace J) (f x)
  have hnb : ∀ᶠ y in 𝓝 x, f y ∈ e.baseSet :=
    f.contMDiff.continuous.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds hx)
  have hfrN (i : Fin (Module.finrank ℝ EN)) : MDiffAt (T% (e.localFrame b i)) (f x) :=
    ((e.contMDiffOn_localFrame_baseSet 1 b i).mdifferentiableOn one_ne_zero).mdifferentiableAt
      (e.open_baseSet.mem_nhds hx)
  let fr (i : Fin (Module.finrank ℝ EN)) : Π y : M, ((f : M → N) *ᵖ (TangentSpace J)) y :=
    fun y ↦ e.localFrame b i (f y)
  have hfrM (i : Fin (Module.finrank ℝ EN)) : MDifferentiableAt I (I.prod 𝓘(ℝ, EN))
      (fun y ↦ TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J)) y (fr i y)) x := by
    rw [mdifferentiableAt_section_iff (IB := I) (F := EN) (s := fr i)]
    exact ((mdifferentiableAt_section_iff (IB := J) (F := EN) (s := e.localFrame b i)).mp
      (hfrN i)).comp x (f.contMDiff.mdifferentiable (by simp) x)
  let coord (S : Π y : M, ((f : M → N) *ᵖ (TangentSpace J)) y) (i : Fin (Module.finrank ℝ EN))
      (y : M) : ℝ := b.coord i (e.continuousLinearMapAt ℝ (f y) (S y))
  have hcoord (S : Π y : M, ((f : M → N) *ᵖ (TangentSpace J)) y)
      (hS : MDifferentiableAt I (I.prod 𝓘(ℝ, EN))
        (fun y ↦ TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J)) y (S y)) x)
      (i : Fin (Module.finrank ℝ EN)) : MDifferentiableAt I 𝓘(ℝ) (coord S i) x := by
    have hS0 : MDifferentiableAt I 𝓘(ℝ, EN) (fun y ↦ e.continuousLinearMapAt ℝ (f y) (S y)) x :=
      ((mdifferentiableAt_section_iff (IB := I) (F := EN) (s := S)).mp hS).congr_of_eventuallyEq
        (hnb.mono fun y hy ↦ e.continuousLinearMapAt_apply_of_mem ℝ hy (S y : TangentSpace J (f y)))
    exact (LinearMap.toContinuousLinearMap (b.coord i)).mdifferentiableAt.comp x hS0
  have hrep (S : Π y : M, ((f : M → N) *ᵖ (TangentSpace J)) y) : ∀ᶠ y in 𝓝 x,
      (S y : TangentSpace J (f y)) = ∑ i, coord S i y • e.localFrame b i (f y) :=
    hnb.mono fun y hy ↦ b.eq_sum_repr_continuousLinearMapAt_smul_localFrame (e := e) hy (S y)
  have hpb_expand (S : Π y : M, ((f : M → N) *ᵖ (TangentSpace J)) y)
      (hS : MDifferentiableAt I (I.prod 𝓘(ℝ, EN))
        (fun y ↦ TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J)) y (S y)) x) :
      (cov.pullback I f S x u : TangentSpace J (f x)) =
        ∑ i, (coord S i x • cov (e.localFrame b i) (f x) (mfderiv I J f x u) +
          mvfderiv I (coord S i) x u • e.localFrame b i (f x)) := by
    have hsum_md : MDifferentiableAt I (I.prod 𝓘(ℝ, EN))
        (fun y ↦ TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J)) y
          ((∑ i, coord S i • fr i) y)) x := by
      simpa [Finset.sum_apply] using MDifferentiableAt.sum_section
        (t := fun i ↦ coord S i • fr i) (s := Finset.univ)
        fun i _ ↦ (hcoord S hS i).smul_section (hfrM i)
    rw [(cov.pullback I f).isCovariantDerivativeOnUniv.congr_of_eventuallyEq hS hsum_md
        Filter.univ_mem ((hrep S).mono fun y hy ↦ by
          change S y = ∑ i, coord S i y • fr i y at hy
          simpa only [Finset.sum_apply, Pi.smul_apply'] using hy),
      (cov.pullback I f).isCovariantDerivativeOnUniv.sum fun i _ ↦
        (hcoord S hS i).smul_section (hfrM i)]
    simp only [FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(cov.pullback I f).isCovariantDerivativeOnUniv.leibniz_apply (hfrM i) (hcoord S hS i) u,
      pullback_comp_apply cov f (f.contMDiff.mdifferentiable (by simp) x) (hfrN i) u]; rfl
  have hsum_bilin (y : M) (A B : Fin (Module.finrank ℝ EN) → TangentSpace J (f y)) :
      gN (f y) (∑ i, A i) (∑ j, B j) = ∑ i, ∑ j, gN (f y) (A i) (B j) := by
    rw [map_sum]; simp only [map_sum, sum_apply]; exact Finset.sum_comm
  let gij (i j : Fin (Module.finrank ℝ EN)) (y : M) : ℝ :=
    gN (f y) (e.localFrame b i (f y)) (e.localFrame b j (f y))
  have hgij (i j : Fin (Module.finrank ℝ EN)) : MDifferentiableAt I 𝓘(ℝ) (gij i j) x :=
    (gN.mdifferentiableAt_apply (by simp) (hfrN i) (hfrN j)).comp x
      (f.contMDiff.mdifferentiable (by simp) x)
  have hterm (i j : Fin (Module.finrank ℝ EN)) :
      MDifferentiableAt I 𝓘(ℝ) (fun y ↦ coord V i y * coord W j y * gij i j y) x :=
    ((hcoord V hV i).mul (hcoord W hW j)).mul (hgij i j)
  have hmd_sum (s : Finset (Fin (Module.finrank ℝ EN))) (F : Fin (Module.finrank ℝ EN) → M → ℝ)
      (hF : ∀ k ∈ s, MDiffAt (F k) x) : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ ∑ k ∈ s, F k y) x := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using mdifferentiableAt_const
    | insert a s ha ih =>
        rw [show (fun y ↦ ∑ k ∈ insert a s, F k y) = F a + fun y ↦ ∑ k ∈ s, F k y from
          funext fun y ↦ Finset.sum_insert ha]
        exact (hF a (Finset.mem_insert_self a s)).add
          (ih fun k hk ↦ hF k (Finset.mem_insert_of_mem hk))
  have hpair_ev : (fun y ↦ gN (f y) (V y) (W y)) =ᶠ[𝓝 x]
      fun y ↦ ∑ i, ∑ j, coord V i y * coord W j y * gij i j y := by
    filter_upwards [hrep V, hrep W] with y hVy hWy
    rw [hVy, hWy, hsum_bilin]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      simp only [map_smul, smul_apply, smul_eq_mul, gij]; ring
  rw [hpair_ev.mvfderiv_eq, mvfderiv_fun_sum (I := I)
    (f := fun i y ↦ ∑ j, coord V i y * coord W j y * gij i j y)
    (fun i _ ↦ hmd_sum Finset.univ _ fun j _ ↦ hterm i j), sum_apply]
  change ∑ i, mvfderiv I (fun y ↦ ∑ j, coord V i y * coord W j y * gij i j y) x u =
    gN (f x) (cov.pullback I f V x u : TangentSpace J (f x)) (W x : TangentSpace J (f x)) +
      gN (f x) (V x : TangentSpace J (f x)) (cov.pullback I f W x u : TangentSpace J (f x))
  rw [hpb_expand V hV, hpb_expand W hW, (hrep V).self_of_nhds, (hrep W).self_of_nhds,
    hsum_bilin, hsum_bilin, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mvfderiv_fun_sum (I := I) (fun j _ ↦ hterm i j), sum_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hd2 : mvfderiv I (gij i j) x u =
      gN (f x) (cov (e.localFrame b i) (f x) (mfderiv I J f x u)) (e.localFrame b j (f x)) +
        gN (f x) (e.localFrame b i (f x)) (cov (e.localFrame b j) (f x) (mfderiv I J f x u)) := by
    change mfderiv I 𝓘(ℝ) ((fun z ↦ gN z (e.localFrame b i z) (e.localFrame b j z)) ∘ f) x u = _
    rw [mfderiv_comp_apply x (gN.mdifferentiableAt_apply (by simp) (hfrN i) (hfrN j))
      (f.contMDiff.mdifferentiable (by simp) x) u]
    exact hcov.mvfderiv_eq (hfrN i) (hfrN j) (mfderiv I J f x u)
  have h1' : mvfderiv I (fun y ↦ coord V i y * coord W j y * gij i j y) x u =
      (coord V i x * coord W j x) * mvfderiv I (gij i j) x u +
        (coord V i x * mvfderiv I (coord W j) x u + mvfderiv I (coord V i) x u * coord W j x) *
          gij i j x := by
    change mvfderiv I (coord V i * coord W j * gij i j) x u = _
    rw [mvfderiv_mul ((hcoord V hV i).mul (hcoord W hW j)) (hgij i j),
      mvfderiv_mul (hcoord V hV i) (hcoord W hW j)]
    simp only [Pi.mul_apply, add_apply, smul_apply, smul_eq_mul]; ring
  rw [h1', hd2]; simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul, gij]; ring

/-- Difference formula for the pullback of `cov.addOneForm A`. -/
theorem pullback_addOneForm_sub
    (cov : CovariantDerivative J EN (TangentSpace J : N → Type _))
    (f : C^∞⟮I, M; J, N⟯)
    (A : Π y : N, TangentSpace J y →L[ℝ] TangentSpace J y →L[ℝ] TangentSpace J y)
    {V : Π x : M, ((f : M → N) *ᵖ (TangentSpace J)) x} {x : M}
    (hV : MDifferentiableAt I (I.prod 𝓘(ℝ, EN))
      (fun y ↦ TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J)) y (V y)) x)
    (u : TangentSpace I x) :
    (cov.addOneForm A).pullback I f V x u - cov.pullback I f V x u =
      A (f x) (V x) (mfderiv I J f x u) := by
  let term (S : Π y : M, ((f : M → N) *ᵖ (TangentSpace J)) y) (y : M) :
      TangentSpace I y →L[ℝ] ((f : M → N) *ᵖ (TangentSpace J)) y :=
    ((pbEquiv f y).symm.toContinuousLinearMap.comp (A (f y) (S y))).comp (mfderiv I J f y)
  let cov' : CovariantDerivative I EN ((f : M → N) *ᵖ (TangentSpace J)) :=
    { toFun := fun S y ↦ (cov.pullback I f) S y + term S y
      isCovariantDerivativeOnUniv :=
        { add := fun {S₁ S₂ y} hS₁ hS₂ _ ↦ by
            ext v
            have hadd := congrArg (fun L ↦ L v)
              ((cov.pullback I f).isCovariantDerivativeOnUniv.add hS₁ hS₂)
            have ht : term (S₁ + S₂) y v = term S₁ y v + term S₂ y v := by
              let a₁ : TangentSpace J (f y) := S₁ y; let a₂ : TangentSpace J (f y) := S₂ y
              change (pbEquiv f y).symm (A (f y) (a₁ + a₂) (mfderiv I J f y v)) = _
              rw [map_add, add_apply, map_add]; rfl
            simp only [add_apply] at hadd ⊢; rw [hadd, ht]; abel
          leibniz := fun {S φ y} hS hφ _ ↦ by
            ext v
            have hsm := (cov.pullback I f).isCovariantDerivativeOnUniv.leibniz_apply hS hφ v
            have ht : term (φ • S) y v = φ y • term S y v := by
              let a : TangentSpace J (f y) := S y
              change (pbEquiv f y).symm (A (f y) (φ y • a) (mfderiv I J f y v)) = _
              rw [map_smul, smul_apply, map_smul]; rfl
            simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_add]
            rw [hsm, ht]; abel } }
  have huniq := CovariantDerivative.eq_pullback_of_comp_eq (cov.addOneForm A) f (cov' := cov')
    (f.contMDiff.mdifferentiable (by simp) x) (fun σ hσ ↦ by
      ext v; let lhs1 : TangentSpace J (f x) := cov.pullback I f (fun y ↦ σ (f y)) x v
      change lhs1 + A (f x) (σ (f x)) (mfderiv I J f x v) =
        cov σ (f x) (mfderiv I J f x v) + A (f x) (σ (f x)) (mfderiv I J f x v)
      exact congrArg (· + _)
        (pullback_comp_apply cov f (f.contMDiff.mdifferentiable (by simp) x) hσ v)) hV
  have hpt : (cov.addOneForm A).pullback I f V x u = cov.pullback I f V x u + term V x u :=
    (congrArg (fun L ↦ L u) huniq).symm
  rw [hpt, add_sub_cancel_left]; rfl

variable [FiniteDimensional ℝ EM] [IsManifold I ∞ M]

/-- Torsion-free symmetry identity for the pullback connection on pushforward vector fields. -/
theorem pullback_pushforwardVec_sub_of_torsion_eq_zero
    {cov : CovariantDerivative J EN (TangentSpace J : N → Type _)} (ht : cov.torsion = 0)
    (f : C^∞⟮I, M; J, N⟯) {X Y : Π x : M, TangentSpace I x} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    (cov.pullback I f (pushforwardVec f Y) x (X x) : TangentSpace J (f x)) -
        (cov.pullback I f (pushforwardVec f X) x (Y x) : TangentSpace J (f x)) =
      mfderiv I J f x (mlieBracket I X Y x) := by
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold J (minSmoothness ℝ 2) N := IsManifold.of_le (n := ∞) (by simp)
  let e := trivializationAt EN (TangentSpace J : N → Type _) (f x)
  have hx : f x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt EN (TangentSpace J) (f x)
  have hx_chart : f x ∈ (chartAt HN (f x)).source := mem_chart_source HN (f x)
  let a : TangentSpace J (f x) := cov.pullback I f (pushforwardVec f Y) x (X x)
  let b : TangentSpace J (f x) := cov.pullback I f (pushforwardVec f X) x (Y x)
  change a - b = mfderiv I J f x (mlieBracket I X Y x)
  apply (e.continuousLinearEquivAt ℝ (f x) hx).injective
  rw [map_sub, Trivialization.coe_continuousLinearEquivAt_eq _ hx]
  have hf1 : MDifferentiableAt I J f x := f.contMDiff.mdifferentiable (by simp) x
  have hψ : ContMDiffAt I 𝓘(ℝ, EN) ∞ (extChartAt J (f x) ∘ f) x :=
    (contMDiffAt_extChartAt' (I := J) (n := ∞) hx_chart).comp x (f.contMDiff x)
  have hcoord : ∀ᶠ y in 𝓝 x, ∀ w : TangentSpace I y,
      e.continuousLinearMapAt ℝ (f y) (mfderiv I J f y w) =
        mvfderiv I (extChartAt J (f x) ∘ f) y w := by
    filter_upwards [f.contMDiff.continuous.continuousAt.preimage_mem_nhds
      ((chartAt HN (f x)).open_source.mem_nhds hx_chart)] with y hy w
    rw [TangentBundle.continuousLinearMapAt_trivializationAt hy]
    exact (mfderiv_comp_apply y (mdifferentiableAt_extChartAt hy)
      (f.contMDiff.mdifferentiable (by simp) y) w).symm
  have hY_ev : (fun y ↦ e.continuousLinearMapAt ℝ (f y) (pushforwardVec f Y y)) =ᶠ[𝓝 x]
      fun y ↦ mvfderiv I (extChartAt J (f x) ∘ f) y (Y y) := hcoord.mono fun y hy ↦ hy (Y y)
  have hX_ev : (fun y ↦ e.continuousLinearMapAt ℝ (f y) (pushforwardVec f X y)) =ᶠ[𝓝 x]
      fun y ↦ mvfderiv I (extChartAt J (f x) ∘ f) y (X y) := hcoord.mono fun y hy ↦ hy (X y)
  have hΓ_symm := TauCeti.Manifold.christoffelMap_comm
    ((CovariantDerivative.isTorsionFree_iff_torsion_eq_zero cov).2 ht) (Module.finBasis ℝ EN)
    (f x) (mem_extChartAt_source (f x))
  dsimp only [a, b]
  rw [continuousLinearMapAt_pullback_tangentSpace_apply cov f e hx hf1
      (mdifferentiableAt_pushforwardVec f hY) (X x),
    continuousLinearMapAt_pullback_tangentSpace_apply cov f e hx hf1
      (mdifferentiableAt_pushforwardVec f hX) (Y x), hY_ev.mvfderiv_eq, hX_ev.mvfderiv_eq]
  simp only [pushforwardVec_def]
  rw [hΓ_symm (e.continuousLinearMapAt ℝ (f x) (mfderiv I J f x (Y x)))
      (e.continuousLinearMapAt ℝ (f x) (mfderiv I J f x (X x))),
    hcoord.self_of_nhds (mlieBracket I X Y x), mvfderiv_mlieBracket hψ (by simp) hX hY]; abel

variable (cov : CovariantDerivative J EN (TangentSpace J : N → Type _))
  (gM : ContMDiffNondegenerateMetric (I := I) (M := M))
  (gN : ContMDiffNondegenerateMetric (I := J) (M := N)) (f : C^∞⟮I, M; J, N⟯)

/-- The **induced tangential connection** `inducedConn cov gM gN f hf` on `(M, gM)`. -/
def inducedConn (hf : IsPseudoIsometricImmersion gM gN f) :
    CovariantDerivative I EM (TangentSpace I : M → Type _) where
  toFun Y x := ((tanPullCLM gM gN f x).comp (pbEquiv f x : _ →L[ℝ] _)).comp
    ((cov.pullback I f) (pushforwardVec f Y) x)
  isCovariantDerivativeOnUniv :=
    { add := fun {Y₁ Y₂ x} hY₁ hY₂ _ ↦ by
        ext u
        have hpadd : pushforwardVec f (Y₁ + Y₂) = pushforwardVec f Y₁ + pushforwardVec f Y₂ :=
          funext fun y ↦ map_add (mfderiv I J f y) (Y₁ y) (Y₂ y)
        change ((tanPullCLM gM gN f x).comp (pbEquiv f x : _ →L[ℝ] _))
            ((cov.pullback I f) (pushforwardVec f (Y₁ + Y₂)) x u) = _
        rw [hpadd, (cov.pullback I f).isCovariantDerivativeOnUniv.add
          (mdifferentiableAt_pushforwardVec f hY₁) (mdifferentiableAt_pushforwardVec f hY₂),
          add_apply, map_add]; rfl
      leibniz := fun {Y φ x} hY hφ _ ↦ by
        ext u
        have hpsmul : pushforwardVec f (φ • Y) = φ • pushforwardVec f Y :=
          funext fun y ↦ map_smul (mfderiv I J f y) (φ y) (Y y)
        change ((tanPullCLM gM gN f x).comp (pbEquiv f x : _ →L[ℝ] _))
            ((cov.pullback I f) (pushforwardVec f (φ • Y)) x u) = _
        rw [hpsmul, (cov.pullback I f).isCovariantDerivativeOnUniv.leibniz_apply
          (mdifferentiableAt_pushforwardVec f hY) hφ u, map_add, map_smul, map_smul]
        congr 1; exact congrArg (mvfderiv I φ x u • ·) (by
          change tanPullCLM gM gN f x (mfderiv I J f x (Y x)) = Y x
          rw [tanPullCLM_apply, tanPull_mfderiv hf]) }

theorem inducedConn_def (hf : IsPseudoIsometricImmersion gM gN f)
    (Y : Π x : M, TangentSpace I x) (x : M) (u : TangentSpace I x) :
    inducedConn cov gM gN f hf Y x u =
      tanPull gM gN f x ((cov.pullback I f) (pushforwardVec f Y) x u) := by
  change tanPullCLM gM gN f x ((cov.pullback I f) (pushforwardVec f Y) x u) = _
  exact tanPullCLM_apply gM gN f x _

@[simp, grind =] theorem inducedConn_apply (hf : IsPseudoIsometricImmersion gM gN f)
    (Y : Π x : M, TangentSpace I x) (x : M) (u : TangentSpace I x) :
    inducedConn cov gM gN f hf Y x u =
      tanPull gM gN f x ((cov.pullback I f) (pushforwardVec f Y) x u) :=
  inducedConn_def cov gM gN f hf Y x u

/-- Smoothness of the induced tangential connection for any smooth ambient connection `cov`. -/
theorem contMDiffCovariantDerivative_inducedConn [T2Space N] [ContMDiffCovariantDerivative cov ∞]
    (hf : IsPseudoIsometricImmersion gM gN f) :
    ContMDiffCovariantDerivative (inducedConn cov gM gN f hf) ∞ := by
  have : ContMDiffVectorBundle ∞ EN ((f : M → N) *ᵖ (TangentSpace J)) I :=
    ContMDiffVectorBundle.pullback EN (TangentSpace J : N → Type _) I f
  have hpb := CovariantDerivative.contMDiffCovariantDerivative_pullback cov f f.contMDiff
  refine ⟨⟨fun {Y} hY ↦ contMDiffOn_univ.mpr fun x₀ ↦ ?_⟩⟩
  let eM := trivializationAt EM (TangentSpace I : M → Type _) x₀; let bM := Module.finBasis ℝ EM
  have hx₀ : x₀ ∈ eM.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  have hloc : ContMDiffOn I (I.prod 𝓘(ℝ, EM →L[ℝ] EM)) ∞
      (fun x ↦ TotalSpace.mk' (EM →L[ℝ] EM) (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y)
        x (inducedConn cov gM gN f hf Y x)) eM.baseSet := by
    refine TauCeti.Manifold.contMDiffOn_hom_of_localFrame (b := bM) (e := eM) (e' := eM)
      (f := id) (u := eM.baseSet) contMDiffOn_id (fun y hy ↦ ⟨hy, hy⟩) fun j ↦ ?_
    have hXj : CMDiff[eM.baseSet] ∞ (T% (eM.localFrame bM j)) :=
      eM.contMDiffOn_localFrame_baseSet ∞ bM j
    have hdfY : ContMDiff I (I.prod 𝓘(ℝ, EN)) (∞ + 1) (fun x ↦
        TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J)) x (pushforwardVec f Y x)) := by
      simpa only [show (∞ : ℕ∞ω) + 1 = ∞ by simp] using
        contMDiff_pushforwardVec f le_rfl (contMDiffOn_univ.mp hY)
    have hD : ContMDiff I (I.prod 𝓘(ℝ, EM →L[ℝ] EN)) ∞
        (fun x ↦ TotalSpace.mk' (EM →L[ℝ] EN)
          (E := fun y ↦ TangentSpace I y →L[ℝ] ((f : M → N) *ᵖ (TangentSpace J)) y)
          x ((cov.pullback I f) (pushforwardVec f Y) x)) :=
      contMDiffOn_univ.mp (hpb.contMDiff.contMDiff hdfY.contMDiffOn)
    have hDXj := hD.contMDiffOn.clm_bundle_apply hXj
    intro x hx
    exact ((contMDiffAt_tanPull gM gN f le_rfl
        ((hDXj x hx).contMDiffAt (eM.open_baseSet.mem_nhds hx))).contMDiffWithinAt).congr
      (fun y _ ↦ congrArg (TotalSpace.mk' EM (E := TangentSpace I) y)
        (inducedConn_def cov gM gN f hf Y y (eM.localFrame bM j y)))
      (congrArg (TotalSpace.mk' EM (E := TangentSpace I) x)
        (inducedConn_def cov gM gN f hf Y x (eM.localFrame bM j x)))
  exact (hloc x₀ hx₀).contMDiffAt (eM.open_baseSet.mem_nhds hx₀)

/-- Typeclass instance registering smoothness of `inducedConn` for smooth `cov`. -/
instance instContMDiffCovariantDerivativeInducedConn [T2Space N]
    [ContMDiffCovariantDerivative cov ∞] (hf : IsPseudoIsometricImmersion gM gN f) :
    ContMDiffCovariantDerivative (inducedConn cov gM gN f hf) ∞ :=
  contMDiffCovariantDerivative_inducedConn cov gM gN f hf

/-- If `cov` is `gN`-metric-compatible, then `inducedConn cov gM gN f hf` is `gM`-compatible. -/
theorem inducedConn_isMetricCompatible (hcov : gN.IsMetricCompatible cov)
    (hf : IsPseudoIsometricImmersion gM gN f) :
    gM.IsMetricCompatible (inducedConn cov gM gN f hf) := by
  rw [ContMDiffNondegenerateMetric.isMetricCompatible_def]; intro x Y Z hY hZ u
  have hfun : (fun y ↦ gM y (Y y) (Z y)) =
      fun y ↦ gN (f y) (pushforwardVec f Y y) (pushforwardVec f Z y) :=
    funext fun y ↦ (hf y (Y y) (Z y)).symm
  rw [hfun, mvfderiv_gN_pullback_eq hcov f (mdifferentiableAt_pushforwardVec f hY)
      (mdifferentiableAt_pushforwardVec f hZ) u, inducedConn_def, inducedConn_def,
    gM.apply_comm x (Y x), gM_tanPull gM gN f x ((cov.pullback I f) (pushforwardVec f Y) x u) (Z x),
    gM_tanPull gM gN f x ((cov.pullback I f) (pushforwardVec f Z) x u) (Y x)]
  exact congrArg (gN (f x) _ _ + ·) (gN.apply_comm (f x) _ _)

/-- If `cov` is torsion-free, then `inducedConn cov gM gN f hf` is torsion-free. -/
theorem inducedConn_torsion_eq_zero (ht : cov.torsion = 0)
    (hf : IsPseudoIsometricImmersion gM gN f) : (inducedConn cov gM gN f hf).torsion = 0 := by
  rw [CovariantDerivative.torsion_eq_zero_iff]; intro X Y x hX hY
  rw [inducedConn_def, inducedConn_def, ← tanPull_pb_sub gM gN f x,
    pullback_pushforwardVec_sub_of_torsion_eq_zero ht f hX hY, tanPull_mfderiv hf]

/-- **Levi-Civita identification**: `inducedConn gN.leviCivitaConnection` agrees with
`gM.leviCivitaConnection` on every differentiable vector field. -/
theorem inducedConn_leviCivitaConnection_eq (hf : IsPseudoIsometricImmersion gM gN f)
    {Y : Π x : M, TangentSpace I x} {x : M} (hY : MDiffAt (T% Y) x) (u : TangentSpace I x) :
    inducedConn gN.leviCivitaConnection gM gN f hf Y x u = gM.leviCivitaConnection Y x u :=
  (⟨inducedConn_isMetricCompatible _ gM gN f
      gN.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible hf,
    inducedConn_torsion_eq_zero _ gM gN f
      gN.isLeviCivitaConnection_leviCivitaConnection.torsion hf⟩ :
    gM.IsLeviCivitaConnection (inducedConn gN.leviCivitaConnection gM gN f hf)).uniqueness
    gM.isLeviCivitaConnection_leviCivitaConnection hY u

/-- The **vector-valued second fundamental form** `secondFundForm cov gM gN f x u v ∈ T_{f x} N`. -/
def secondFundForm (x : M) (u v : TangentSpace I x) : TangentSpace J (f x) :=
  norProj gM gN f x ((cov.pullback I f) (pushforwardVec f (FiberBundle.extend EM v)) x u)

theorem secondFundForm_def (x : M) (u v : TangentSpace I x) :
    secondFundForm cov gM gN f x u v =
      norProj gM gN f x ((cov.pullback I f) (pushforwardVec f (FiberBundle.extend EM v)) x u) :=
  by rfl

/-- Extension independence of `secondFundForm` for any vector field `Y` differentiable at `x`. -/
theorem secondFundForm_eq_norProj_pullback (hf : IsPseudoIsometricImmersion gM gN f)
    {Y : Π y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x) (u : TangentSpace I x) :
    secondFundForm cov gM gN f x u (Y x) =
      norProj gM gN f x ((cov.pullback I f) (pushforwardVec f Y) x u) := by
  let Z : Π y : M, TangentSpace I y := Y - FiberBundle.extend EM (Y x)
  have hZ : MDiffAt (T% Z) x := mdifferentiableAt_sub_section hY (mdifferentiableAt_extend I EM _)
  have hsub : pushforwardVec f Z =
      pushforwardVec f Y - pushforwardVec f (FiberBundle.extend EM (Y x)) :=
    funext fun y ↦ map_sub (mfderiv I J f y) (Y y) (FiberBundle.extend EM (Y x) y)
  have hdiff : (cov.pullback I f) (pushforwardVec f Z) x u =
      (cov.pullback I f) (pushforwardVec f Y) x u -
        (cov.pullback I f) (pushforwardVec f (FiberBundle.extend EM (Y x))) x u := by
    rw [hsub, (cov.pullback I f).isCovariantDerivativeOnUniv.sub
      (mdifferentiableAt_pushforwardVec f hY)
      (mdifferentiableAt_pushforwardVec f (mdifferentiableAt_extend I EM (Y x))), sub_apply]
  suffices h0 : norProj gM gN f x ((cov.pullback I f) (pushforwardVec f Z) x u) = 0 by
    rw [hdiff, norProj_pb_sub, sub_eq_zero] at h0; rw [secondFundForm_def, h0]
  let eM := trivializationAt EM (TangentSpace I : M → Type _) x; let bM := Module.finBasis ℝ EM
  have hnbM : ∀ᶠ y in 𝓝 x, y ∈ eM.baseSet :=
    eM.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x)
  let c (i : Fin (Module.finrank ℝ EM)) (y : M) : ℝ :=
    bM.coord i (eM.continuousLinearMapAt ℝ y (Z y))
  have hc (i : Fin (Module.finrank ℝ EM)) : MDifferentiableAt I 𝓘(ℝ) (c i) x := by
    have hZ0 : MDifferentiableAt I 𝓘(ℝ, EM) (fun y ↦ eM.continuousLinearMapAt ℝ y (Z y)) x :=
      ((mdifferentiableAt_section_iff (IB := I) (F := EM) (s := Z)).mp hZ).congr_of_eventuallyEq
        (hnbM.mono fun y hy ↦ eM.continuousLinearMapAt_apply_of_mem ℝ hy _)
    exact (LinearMap.toContinuousLinearMap (bM.coord i)).mdifferentiableAt.comp x hZ0
  have hfr (i : Fin (Module.finrank ℝ EM)) : MDiffAt (T% (eM.localFrame bM i)) x :=
    ((eM.contMDiffOn_localFrame_baseSet 1 bM i).mdifferentiableOn
      one_ne_zero).mdifferentiableAt hnbM
  have hsum_ev : ∀ᶠ y in 𝓝 x, pushforwardVec f Z y =
      (∑ i, c i • pushforwardVec f (eM.localFrame bM i)) y := by
    filter_upwards [hnbM] with y hy
    simp only [Finset.sum_apply, Pi.smul_apply', pushforwardVec_def]
    conv_lhs =>
      rw [bM.eq_sum_repr_continuousLinearMapAt_smul_localFrame (e := eM) hy (Z y), map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ map_smul (mfderiv I J f y) _ _
  have hsum_md : MDifferentiableAt I (I.prod 𝓘(ℝ, EN))
      (fun y ↦ TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J)) y
        ((∑ i, c i • pushforwardVec f (eM.localFrame bM i)) y)) x := by
    simpa [Finset.sum_apply] using MDifferentiableAt.sum_section
      (t := fun i ↦ c i • pushforwardVec f (eM.localFrame bM i)) (s := Finset.univ)
      fun i _ ↦ (hc i).smul_section (mdifferentiableAt_pushforwardVec f (hfr i))
  rw [(cov.pullback I f).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (mdifferentiableAt_pushforwardVec f hZ) hsum_md Filter.univ_mem hsum_ev,
    (cov.pullback I f).isCovariantDerivativeOnUniv.sum fun i _ ↦
      (hc i).smul_section (mdifferentiableAt_pushforwardVec f (hfr i))]
  simp only [FunLike.coe_sum, Finset.sum_apply]
  let norLM : ((f : M → N) *ᵖ (TangentSpace J)) x →ₗ[ℝ] TangentSpace J (f x) :=
    { toFun := fun w ↦ norProj gM gN f x w
      map_add' := norProj_pb_add gM gN f x, map_smul' := norProj_pb_smul gM gN f x }
  change norLM (∑ i, (cov.pullback I f) (c i • pushforwardVec f (eM.localFrame bM i)) x u) = 0
  rw [map_sum]; refine Finset.sum_eq_zero fun i _ ↦ ?_
  change norProj gM gN f x
    ((cov.pullback I f) (c i • pushforwardVec f (eM.localFrame bM i)) x u) = 0
  rw [(cov.pullback I f).isCovariantDerivativeOnUniv.leibniz_apply
      (mdifferentiableAt_pushforwardVec f (hfr i)) (hc i) u, show c i x = 0 by simp [c, Z],
    zero_smul, zero_add, norProj_pb_smul, pushforwardVec_def, norProj_mfderiv hf, smul_zero]

/-- **Gauss formula**: `(f^* ∇)_u (df Y) = df_x (∇^M_u Y) + σ(u, Y x)`. -/
theorem pullback_pushforwardVec_eq_add_secondFundForm (hf : IsPseudoIsometricImmersion gM gN f)
    {Y : Π y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x) (u : TangentSpace I x) :
    ((cov.pullback I f) (pushforwardVec f Y) x u : TangentSpace J (f x)) =
      mfderiv I J f x (inducedConn cov gM gN f hf Y x u) +
        secondFundForm cov gM gN f x u (Y x) := by
  let w : TangentSpace J (f x) := (cov.pullback I f) (pushforwardVec f Y) x u
  have h : w = mfderiv I J f x (tanPull gM gN f x w) + norProj gM gN f x w :=
    (tanProj_add_norProj gM gN f x w).symm
  rw [inducedConn_def, secondFundForm_eq_norProj_pullback cov gM gN f hf hY u]; exact h

/-- Values of `secondFundForm` lie in the normal space at `x`. -/
theorem isNormalAt_secondFundForm (hf : IsPseudoIsometricImmersion gM gN f) (x : M)
    (u v : TangentSpace I x) : IsNormalAt gN f x (secondFundForm cov gM gN f x u v) :=
  isNormalAt_norProj hf x _

/-- Additivity of `secondFundForm` in its first tangent argument. -/
theorem secondFundForm_add_left (x : M) (u₁ u₂ v : TangentSpace I x) :
    secondFundForm cov gM gN f x (u₁ + u₂) v =
      secondFundForm cov gM gN f x u₁ v + secondFundForm cov gM gN f x u₂ v := by
  rw [secondFundForm_def, secondFundForm_def, secondFundForm_def, map_add, norProj_pb_add]

/-- Scalar homogeneity of `secondFundForm` in its first tangent argument. -/
theorem secondFundForm_smul_left (x : M) (c : ℝ) (u v : TangentSpace I x) :
    secondFundForm cov gM gN f x (c • u) v = c • secondFundForm cov gM gN f x u v := by
  rw [secondFundForm_def, secondFundForm_def, map_smul, norProj_pb_smul]

/-- Additivity of `secondFundForm` in its second tangent argument. -/
theorem secondFundForm_add_right (hf : IsPseudoIsometricImmersion gM gN f) (x : M)
    (u v₁ v₂ : TangentSpace I x) :
    secondFundForm cov gM gN f x u (v₁ + v₂) =
      secondFundForm cov gM gN f x u v₁ + secondFundForm cov gM gN f x u v₂ := by
  let Y₁ := FiberBundle.extend EM v₁; let Y₂ := FiberBundle.extend EM v₂
  have hY₁ := mdifferentiableAt_extend I EM v₁; have hY₂ := mdifferentiableAt_extend I EM v₂
  have hpadd : pushforwardVec f (Y₁ + Y₂) = pushforwardVec f Y₁ + pushforwardVec f Y₂ :=
    funext fun y ↦ map_add (mfderiv I J f y) (Y₁ y) (Y₂ y)
  rw [show v₁ + v₂ = (Y₁ + Y₂) x by simp [Y₁, Y₂],
    secondFundForm_eq_norProj_pullback cov gM gN f hf (mdifferentiableAt_add_section hY₁ hY₂) u,
    hpadd, (cov.pullback I f).isCovariantDerivativeOnUniv.add
      (mdifferentiableAt_pushforwardVec f hY₁) (mdifferentiableAt_pushforwardVec f hY₂),
    add_apply, norProj_pb_add, ← secondFundForm_eq_norProj_pullback cov gM gN f hf hY₁ u,
    ← secondFundForm_eq_norProj_pullback cov gM gN f hf hY₂ u]
  simp only [FiberBundle.extend_apply_self]

/-- Scalar homogeneity of `secondFundForm` in its second tangent argument. -/
theorem secondFundForm_smul_right (hf : IsPseudoIsometricImmersion gM gN f) (x : M) (c : ℝ)
    (u v : TangentSpace I x) :
    secondFundForm cov gM gN f x u (c • v) = c • secondFundForm cov gM gN f x u v := by
  let Y := (fun _ : M ↦ c) • FiberBundle.extend EM v
  have hY : MDiffAt (T% Y) x :=
    mdifferentiableAt_const.smul_section (mdifferentiableAt_extend I EM v)
  have hpsmul : pushforwardVec f Y = (fun _ : M ↦ c) • pushforwardVec f (FiberBundle.extend EM v) :=
    funext fun y ↦ map_smul (mfderiv I J f y) c _
  rw [show c • v = Y x by simp [Y], secondFundForm_eq_norProj_pullback cov gM gN f hf hY u, hpsmul,
    (cov.pullback I f).isCovariantDerivativeOnUniv.leibniz_apply
      (mdifferentiableAt_pushforwardVec f (mdifferentiableAt_extend I EM v))
      mdifferentiableAt_const u,
    mvfderiv_const, zero_apply, zero_smul, add_zero, norProj_pb_smul, secondFundForm_def]

/-- The second fundamental form bundled as `T_x M →ₗ[ℝ] T_x M →ₗ[ℝ] T_{f x} N`. -/
def secondFundFormBilin (hf : IsPseudoIsometricImmersion gM gN f) (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace J (f x) :=
  LinearMap.mk₂ ℝ (secondFundForm cov gM gN f x) (secondFundForm_add_left cov gM gN f x)
    (secondFundForm_smul_left cov gM gN f x) (secondFundForm_add_right cov gM gN f hf x)
    (fun c u v ↦ secondFundForm_smul_right cov gM gN f hf x c u v)

@[simp, grind =] theorem secondFundFormBilin_apply (hf : IsPseudoIsometricImmersion gM gN f)
    (x : M) (u v : TangentSpace I x) :
    secondFundFormBilin cov gM gN f hf x u v = secondFundForm cov gM gN f x u v := by rfl

/-- **Symmetry of the second fundamental form** for any torsion-free ambient connection `cov`. -/
theorem secondFundForm_comm_of_torsion_eq_zero (ht : cov.torsion = 0)
    (hf : IsPseudoIsometricImmersion gM gN f) (x : M) (u v : TangentSpace I x) :
    secondFundForm cov gM gN f x u v = secondFundForm cov gM gN f x v u := by
  let X := FiberBundle.extend EM u; let Y := FiberBundle.extend EM v
  have hX := mdifferentiableAt_extend I EM u; have hY := mdifferentiableAt_extend I EM v
  rw [← sub_eq_zero]
  calc secondFundForm cov gM gN f x u v - secondFundForm cov gM gN f x v u
      = secondFundForm cov gM gN f x (X x) (Y x) - secondFundForm cov gM gN f x (Y x) (X x) := by
          simp [X, Y]
    _ = norProj gM gN f x ((cov.pullback I f) (pushforwardVec f Y) x (X x) -
          (cov.pullback I f) (pushforwardVec f X) x (Y x)) := by
          rw [secondFundForm_eq_norProj_pullback cov gM gN f hf hY (X x),
            secondFundForm_eq_norProj_pullback cov gM gN f hf hX (Y x), norProj_pb_sub]
    _ = norProj gM gN f x (mfderiv I J f x (mlieBracket I X Y x)) :=
          congrArg (norProj gM gN f x) (pullback_pushforwardVec_sub_of_torsion_eq_zero ht f hX hY)
    _ = 0 := norProj_mfderiv hf x _

/-- Smoothness of `x ↦ secondFundForm cov gM gN f x (X x) (Y x)` as a section of `f *ᵖ TN`. -/
theorem contMDiff_secondFundForm_apply [T2Space N] [ContMDiffCovariantDerivative cov ∞]
    (hf : IsPseudoIsometricImmersion gM gN f) {X Y : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) :
    ContMDiff I (I.prod 𝓘(ℝ, EN)) ∞
      (fun x ↦ TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J)) x
        (secondFundForm cov gM gN f x (X x) (Y x))) := by
  have : ContMDiffVectorBundle ∞ EN ((f : M → N) *ᵖ (TangentSpace J)) I :=
    ContMDiffVectorBundle.pullback EN (TangentSpace J : N → Type _) I f
  have hpb := CovariantDerivative.contMDiffCovariantDerivative_pullback cov f f.contMDiff
  have hdfY : ContMDiff I (I.prod 𝓘(ℝ, EN)) (∞ + 1) (fun x ↦
      TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J)) x (pushforwardVec f Y x)) := by
    simpa only [show (∞ : ℕ∞ω) + 1 = ∞ by simp] using contMDiff_pushforwardVec f le_rfl hY
  refine (contMDiff_norProj gM gN f le_rfl ((cov.pullback I f).contMDiff_apply hX hdfY)).congr
    fun x ↦ congrArg (TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J)) x)
      (secondFundForm_eq_norProj_pullback cov gM gN f hf (hY.mdifferentiable (by simp) x) (X x))

/-- **Induced connection under one-form perturbation**. -/
theorem inducedConn_addOneForm (hf : IsPseudoIsometricImmersion gM gN f)
    (A : Π y : N, TangentSpace J y →L[ℝ] TangentSpace J y →L[ℝ] TangentSpace J y)
    {Y : Π x : M, TangentSpace I x} {x : M} (hY : MDiffAt (T% Y) x) (u : TangentSpace I x) :
    inducedConn (cov.addOneForm A) gM gN f hf Y x u =
      inducedConn cov gM gN f hf Y x u +
        tanPull gM gN f x (A (f x) (mfderiv I J f x (Y x)) (mfderiv I J f x u)) := by
  rw [← sub_eq_iff_eq_add', inducedConn_def, inducedConn_def, ← tanPull_pb_sub]
  exact congrArg (tanPull gM gN f x)
    (pullback_addOneForm_sub cov f A (mdifferentiableAt_pushforwardVec f hY) u)

/-- **Invariance of `secondFundForm` under tangent-preserving one-form perturbations**. -/
theorem secondFundForm_addOneForm_eq
    (A : Π y : N, TangentSpace J y →L[ℝ] TangentSpace J y →L[ℝ] TangentSpace J y)
    (hA : ∀ (x : M) (u v : TangentSpace I x),
      norProj gM gN f x (A (f x) (mfderiv I J f x v) (mfderiv I J f x u)) = 0)
    (x : M) (u v : TangentSpace I x) :
    secondFundForm (cov.addOneForm A) gM gN f x u v = secondFundForm cov gM gN f x u v := by
  rw [← sub_eq_zero, secondFundForm_def, secondFundForm_def, ← norProj_pb_sub,
    congrArg (norProj gM gN f x) (pullback_addOneForm_sub cov f A
      (mdifferentiableAt_pushforwardVec f (mdifferentiableAt_extend I EM v)) u)]
  simpa only [pushforwardVec_def, FiberBundle.extend_apply_self] using hA x u v

/-! ### 3. Shape Operator, Normal Connection, Weingarten, and Mean Curvature -/

/-- The **shape operator** `submanifoldShapeOp cov gM gN f hf x V u ∈ T_x M`, uniquely
characterized by
`gM x (submanifoldShapeOp ... x V u) w = gN (f x) (secondFundForm ... x u w) V`. -/
def submanifoldShapeOp (hf : IsPseudoIsometricImmersion gM gN f) (x : M)
    (V : TangentSpace J (f x)) (u : TangentSpace I x) : TangentSpace I x :=
  gM.sharp x (((gN (f x)).toBilinForm.flip V).comp (secondFundFormBilin cov gM gN f hf x u))

theorem submanifoldShapeOp_def (hf : IsPseudoIsometricImmersion gM gN f) (x : M)
    (V : TangentSpace J (f x)) (u : TangentSpace I x) :
    submanifoldShapeOp cov gM gN f hf x V u =
      gM.sharp x (((gN (f x)).toBilinForm.flip V).comp (secondFundFormBilin cov gM gN f hf x u)) :=
  by rfl

@[simp, grind =]
theorem gM_submanifoldShapeOp_eq_gN_secondFundForm (hf : IsPseudoIsometricImmersion gM gN f)
    (x : M) (V : TangentSpace J (f x)) (u w : TangentSpace I x) :
    gM x (submanifoldShapeOp cov gM gN f hf x V u) w =
      gN (f x) (secondFundForm cov gM gN f x u w) V := by
  rw [submanifoldShapeOp_def, gM.apply_sharp_apply]; rfl

/-- Metric characterization of `submanifoldShapeOp` via nondegeneracy of `gM`. -/
theorem submanifoldShapeOp_eq_iff (hf : IsPseudoIsometricImmersion gM gN f) (x : M)
    (V : TangentSpace J (f x)) (u z : TangentSpace I x) :
    submanifoldShapeOp cov gM gN f hf x V u = z ↔
      ∀ w : TangentSpace I x, gN (f x) (secondFundForm cov gM gN f x u w) V = gM x z w := by
  rw [eq_comm, submanifoldShapeOp_def, gM.eq_sharp_iff]; exact forall_congr' fun _ ↦ eq_comm

@[simp]
theorem submanifoldShapeOp_zero_left (hf : IsPseudoIsometricImmersion gM gN f) (x : M)
    (u : TangentSpace I x) : submanifoldShapeOp cov gM gN f hf x 0 u = 0 :=
  (submanifoldShapeOp_eq_iff cov gM gN f hf x 0 u 0).2 fun _ ↦ by simp

@[simp]
theorem submanifoldShapeOp_add_left (hf : IsPseudoIsometricImmersion gM gN f) (x : M)
    (V₁ V₂ : TangentSpace J (f x)) (u : TangentSpace I x) :
    submanifoldShapeOp cov gM gN f hf x (V₁ + V₂) u =
      submanifoldShapeOp cov gM gN f hf x V₁ u + submanifoldShapeOp cov gM gN f hf x V₂ u :=
  (submanifoldShapeOp_eq_iff cov gM gN f hf x _ u _).2 fun w ↦ by
    simp [gM_submanifoldShapeOp_eq_gN_secondFundForm]

@[simp]
theorem submanifoldShapeOp_smul_left (hf : IsPseudoIsometricImmersion gM gN f) (x : M) (c : ℝ)
    (V : TangentSpace J (f x)) (u : TangentSpace I x) :
    submanifoldShapeOp cov gM gN f hf x (c • V) u =
      c • submanifoldShapeOp cov gM gN f hf x V u :=
  (submanifoldShapeOp_eq_iff cov gM gN f hf x _ u _).2 fun w ↦ by
    simp [gM_submanifoldShapeOp_eq_gN_secondFundForm]

@[simp]
theorem submanifoldShapeOp_add_right (hf : IsPseudoIsometricImmersion gM gN f) (x : M)
    (V : TangentSpace J (f x)) (u₁ u₂ : TangentSpace I x) :
    submanifoldShapeOp cov gM gN f hf x V (u₁ + u₂) =
      submanifoldShapeOp cov gM gN f hf x V u₁ + submanifoldShapeOp cov gM gN f hf x V u₂ :=
  (submanifoldShapeOp_eq_iff cov gM gN f hf x V _ _).2 fun w ↦ by
    simp [secondFundForm_add_left, gM_submanifoldShapeOp_eq_gN_secondFundForm]

@[simp]
theorem submanifoldShapeOp_smul_right (hf : IsPseudoIsometricImmersion gM gN f) (x : M) (c : ℝ)
    (V : TangentSpace J (f x)) (u : TangentSpace I x) :
    submanifoldShapeOp cov gM gN f hf x V (c • u) =
      c • submanifoldShapeOp cov gM gN f hf x V u :=
  (submanifoldShapeOp_eq_iff cov gM gN f hf x V _ _).2 fun w ↦ by
    simp [secondFundForm_smul_left, gM_submanifoldShapeOp_eq_gN_secondFundForm]

/-- Shape operators of two ambient connections coincide whenever their second fundamental forms at
`x` coincide. -/
theorem submanifoldShapeOp_eq_of_secondFundForm_eq
    {cov₁ cov₂ : CovariantDerivative J EN (TangentSpace J : N → Type _)}
    (hf : IsPseudoIsometricImmersion gM gN f) {x : M}
    (hσ : ∀ u w, secondFundForm cov₁ gM gN f x u w = secondFundForm cov₂ gM gN f x u w)
    (V : TangentSpace J (f x)) (u : TangentSpace I x) :
    submanifoldShapeOp cov₁ gM gN f hf x V u = submanifoldShapeOp cov₂ gM gN f hf x V u :=
  (submanifoldShapeOp_eq_iff cov₁ gM gN f hf x V u _).2 fun w ↦ by
    rw [hσ u w, gM_submanifoldShapeOp_eq_gN_secondFundForm]

/-- The **normal connection** `normalConn cov gM gN f V x u = norProj ((f^* ∇)_u V)`. -/
def normalConn (V : Π x : M, TangentSpace J (f x)) (x : M) (u : TangentSpace I x) :
    TangentSpace J (f x) := norProj gM gN f x ((cov.pullback I f) V x u)

theorem normalConn_def (V : Π x : M, TangentSpace J (f x)) (x : M)
    (u : TangentSpace I x) :
    normalConn cov gM gN f V x u = norProj gM gN f x ((cov.pullback I f) V x u) := by rfl

@[simp, grind =] theorem normalConn_apply (V : Π x : M, TangentSpace J (f x)) (x : M)
    (u : TangentSpace I x) :
    normalConn cov gM gN f V x u = norProj gM gN f x ((cov.pullback I f) V x u) := by rfl

/-- Additivity of `normalConn` in the differentiating tangent direction. -/
theorem normalConn_add_dir (V : Π x : M, TangentSpace J (f x)) (x : M) (u₁ u₂ : TangentSpace I x) :
    normalConn cov gM gN f V x (u₁ + u₂) =
      normalConn cov gM gN f V x u₁ + normalConn cov gM gN f V x u₂ := by
  rw [normalConn_def, normalConn_def, normalConn_def, map_add, norProj_pb_add]

/-- Scalar homogeneity of `normalConn` in the differentiating tangent direction. -/
theorem normalConn_smul_dir (V : Π x : M, TangentSpace J (f x)) (x : M) (c : ℝ)
    (u : TangentSpace I x) :
    normalConn cov gM gN f V x (c • u) = c • normalConn cov gM gN f V x u := by
  rw [normalConn_def, normalConn_def, map_smul, norProj_pb_smul]

/-- Additivity of `normalConn` in a pair of differentiable pullback sections. -/
theorem normalConn_add_section {V W : Π x : M, TangentSpace J (f x)} {x : M}
    (hV : MDifferentiableAt I (I.prod 𝓘(ℝ, EN))
      (fun y ↦ TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J)) y (V y)) x)
    (hW : MDifferentiableAt I (I.prod 𝓘(ℝ, EN))
      (fun y ↦ TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J)) y (W y)) x)
    (u : TangentSpace I x) :
    normalConn cov gM gN f (V + W) x u =
      normalConn cov gM gN f V x u + normalConn cov gM gN f W x u := by
  let V' : Π y : M, ((f : M → N) *ᵖ (TangentSpace J)) y := V
  let W' : Π y : M, ((f : M → N) *ᵖ (TangentSpace J)) y := W
  have h := congrArg (fun L ↦ L u)
    ((cov.pullback I f).isCovariantDerivativeOnUniv.add (σ := V') (σ' := W') hV hW)
  change norProj gM gN f x ((cov.pullback I f) (V' + W') x u) = _
  rw [h, add_apply, norProj_pb_add]; rfl

/-- Leibniz rule for the normal connection on a normal section `V`. -/
theorem normalConn_smul_section {φ : M → ℝ} {V : Π x : M, TangentSpace J (f x)} {x : M}
    (hφ : MDiffAt φ x)
    (hV : MDifferentiableAt I (I.prod 𝓘(ℝ, EN))
      (fun y ↦ TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J)) y (V y)) x)
    (hVn : IsNormalAt gN f x (V x)) (u : TangentSpace I x) :
    normalConn cov gM gN f (φ • V) x u =
      φ x • normalConn cov gM gN f V x u + mvfderiv I φ x u • V x := by
  let V' : Π y : M, ((f : M → N) *ᵖ (TangentSpace J)) y := V
  have h := (cov.pullback I f).isCovariantDerivativeOnUniv.leibniz_apply (f := φ) (σ := V')
    hV hφ u
  change norProj gM gN f x ((cov.pullback I f) (φ • V') x u) = _
  rw [h, norProj_pb_add, norProj_pb_smul, norProj_pb_smul, norProj_of_isNormalAt gM gN f hVn]; rfl

/-- Values of `normalConn` lie in the normal space at `x`. -/
theorem isNormalAt_normalConn (hf : IsPseudoIsometricImmersion gM gN f)
    (V : Π x : M, TangentSpace J (f x)) (x : M) (u : TangentSpace I x) :
    IsNormalAt gN f x (normalConn cov gM gN f V x u) := isNormalAt_norProj hf x _

/-- Smoothness of `x ↦ normalConn cov gM gN f V x (X x)` as a section of `f *ᵖ TN`. -/
theorem contMDiff_normalConn_apply [T2Space N] [ContMDiffCovariantDerivative cov ∞]
    {X : Π x : M, TangentSpace I x} {V : Π x : M, TangentSpace J (f x)} (hX : CMDiff ∞ (T% X))
    (hV : ContMDiff I (I.prod 𝓘(ℝ, EN)) ∞
      (fun x ↦ TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J)) x (V x))) :
    ContMDiff I (I.prod 𝓘(ℝ, EN)) ∞
      (fun x ↦ TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J)) x
        (normalConn cov gM gN f V x (X x))) := by
  have : ContMDiffVectorBundle ∞ EN ((f : M → N) *ᵖ (TangentSpace J)) I :=
    ContMDiffVectorBundle.pullback EN (TangentSpace J : N → Type _) I f
  have hpb := CovariantDerivative.contMDiffCovariantDerivative_pullback cov f f.contMDiff
  have hV' : ContMDiff I (I.prod 𝓘(ℝ, EN)) (∞ + 1)
      (fun x ↦ TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J)) x (V x)) := by
    simpa only [show (∞ : ℕ∞ω) + 1 = ∞ by simp] using hV
  exact contMDiff_norProj gM gN f le_rfl ((cov.pullback I f).contMDiff_apply hX hV')

/-- Invariance of `normalConn` under one-form perturbations annihilating `V` along `df u`. -/
theorem normalConn_addOneForm_eq
    (A : Π y : N, TangentSpace J y →L[ℝ] TangentSpace J y →L[ℝ] TangentSpace J y)
    {V : Π x : M, TangentSpace J (f x)} {x : M}
    (hV : MDifferentiableAt I (I.prod 𝓘(ℝ, EN))
      (fun y ↦ TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J)) y (V y)) x)
    (u : TangentSpace I x) (hA : A (f x) (V x) (mfderiv I J f x u) = 0) :
    normalConn (cov.addOneForm A) gM gN f V x u = normalConn cov gM gN f V x u := by
  rw [← sub_eq_zero, normalConn_def, normalConn_def, ← norProj_pb_sub,
    congrArg (norProj gM gN f x) (pullback_addOneForm_sub cov f A hV u), hA, norProj_zero]

/-- **Weingarten formula**: `(f^* ∇)_u V = -df_x (A_{V x} u) + ∇^⊥_u V` for any `gN`-compatible
connection `cov` and differentiable normal section `V`. -/
theorem pullback_normal_eq_neg_submanifoldShapeOp_add_normalConn
    (hcov : gN.IsMetricCompatible cov) (hf : IsPseudoIsometricImmersion gM gN f)
    {V : Π x : M, ((f : M → N) *ᵖ (TangentSpace J)) x} (hVn : IsNormalSection gN f V) {x : M}
    (hV : MDifferentiableAt I (I.prod 𝓘(ℝ, EN))
      (fun y ↦ TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J)) y (V y)) x)
    (u : TangentSpace I x) :
    ((cov.pullback I f) V x u : TangentSpace J (f x)) =
      -(mfderiv I J f x (submanifoldShapeOp cov gM gN f hf x (V x) u)) +
        normalConn cov gM gN f V x u := by
  have htan : tanPull gM gN f x ((cov.pullback I f) V x u) =
      -(submanifoldShapeOp cov gM gN f hf x (V x) u) := by
    apply (tanPull_eq_iff gM gN f x _ _).2; intro w
    let Z := FiberBundle.extend EM w; have hZ : MDiffAt (T% Z) x := mdifferentiableAt_extend I EM w
    have hprod := mvfderiv_gN_pullback_eq hcov f hV (mdifferentiableAt_pushforwardVec f hZ) u
    rw [show (fun y ↦ gN (f y) (V y) (pushforwardVec f Z y)) = fun _ ↦ 0 from
      funext fun y ↦ hVn y (Z y), mvfderiv_const, zero_apply] at hprod
    have hZ_val : Z x = w := FiberBundle.extend_apply_self EM w
    rw [pullback_pushforwardVec_eq_add_secondFundForm cov gM gN f hf hZ u, hZ_val, map_add,
      hVn x, zero_add, gN.apply_comm (f x) (V x)] at hprod
    rw [map_neg, neg_apply,
      gM_submanifoldShapeOp_eq_gN_secondFundForm cov gM gN f hf x (V x) u w]
    have hprod' : 0 = gN (f x) ((cov.pullback I f) V x u : TangentSpace J (f x))
        (mfderiv I J f x w) + gN (f x) (secondFundForm cov gM gN f x u w) (V x) := by
      simpa only [pushforwardVec_def, hZ_val] using hprod
    linarith
  let w : TangentSpace J (f x) := (cov.pullback I f) V x u
  have hsplit : w = mfderiv I J f x (tanPull gM gN f x w) + norProj gM gN f x w :=
    (tanProj_add_norProj gM gN f x w).symm
  rw [htan, map_neg] at hsplit; exact hsplit

/-- The **mean curvature vector** `(1 / dim M) • tr_{gM}(secondFundForm)` at `x`. -/
def meanCurvature (hf : IsPseudoIsometricImmersion gM gN f) (x : M) : TangentSpace J (f x) :=
  (1 / (Module.finrank ℝ EM : ℝ)) •
    (gM x).toBilinForm.metricContract (gM.nondegenerate x) (secondFundFormBilin cov gM gN f hf x)

theorem meanCurvature_def (hf : IsPseudoIsometricImmersion gM gN f) (x : M) :
    meanCurvature cov gM gN f hf x = (1 / (Module.finrank ℝ EM : ℝ)) •
      (gM x).toBilinForm.metricContract (gM.nondegenerate x)
        (secondFundFormBilin cov gM gN f hf x) := by rfl

/-- Pseudo-orthonormal basis formula for `meanCurvature`. -/
theorem meanCurvature_eq_sum_pseudoOrthonormal (hf : IsPseudoIsometricImmersion gM gN f)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (x : M) (b : Module.Basis ι ℝ (TangentSpace I x))
    (ε : ι → ℝ) (hε : ∀ i, ε i ^ 2 = 1) (hb : ∀ i j, gM x (b i) (b j) = if i = j then ε i else 0) :
    meanCurvature cov gM gN f hf x =
      (1 / (Module.finrank ℝ EM : ℝ)) • ∑ i, ε i • secondFundForm cov gM gN f x (b i) (b i) := by
  rw [meanCurvature_def, LinearMap.BilinForm.metricContract_eq_sum_pseudoOrthonormal _
    (gM.nondegenerate x) _ b ε hε
    (fun i j ↦ by simpa only [ContinuousLinearMap.toBilinForm_apply] using hb i j)]; rfl

/-- The mean curvature vector at `x` lies in the normal space at `x`. -/
theorem isNormalAt_meanCurvature (hf : IsPseudoIsometricImmersion gM gN f) (x : M) :
    IsNormalAt gN f x (meanCurvature cov gM gN f hf x) := by
  rw [meanCurvature_def]; refine isNormalAt_smul gN f _ fun v ↦ ?_
  rw [LinearMap.BilinForm.metricContract_eq_sum_dualBasis _ (gM.nondegenerate x) _
    (Module.finBasis ℝ (TangentSpace I x)), map_sum, sum_apply]
  exact Finset.sum_eq_zero fun i _ ↦ isNormalAt_secondFundForm cov gM gN f hf x _ _ v

/-- An immersion is **totally geodesic** for `cov` if `secondFundForm` vanishes identically. -/
def IsTotallyGeodesic : Prop :=
  ∀ (x : M) (u v : TangentSpace I x), secondFundForm cov gM gN f x u v = 0

theorem isTotallyGeodesic_def : IsTotallyGeodesic cov gM gN f ↔
    ∀ (x : M) (u v : TangentSpace I x), secondFundForm cov gM gN f x u v = 0 := Iff.rfl

@[simp, grind =] theorem isTotallyGeodesic_iff : IsTotallyGeodesic cov gM gN f ↔
    ∀ (x : M) (u v : TangentSpace I x), secondFundForm cov gM gN f x u v = 0 := Iff.rfl

/-- An immersion is **minimal** for `cov` if `meanCurvature` vanishes identically. -/
def IsMinimal (hf : IsPseudoIsometricImmersion gM gN f) : Prop :=
  ∀ x : M, meanCurvature cov gM gN f hf x = 0

theorem isMinimal_def (hf : IsPseudoIsometricImmersion gM gN f) :
    IsMinimal cov gM gN f hf ↔ ∀ x : M, meanCurvature cov gM gN f hf x = 0 := Iff.rfl

@[simp, grind =] theorem isMinimal_iff (hf : IsPseudoIsometricImmersion gM gN f) :
    IsMinimal cov gM gN f hf ↔ ∀ x : M, meanCurvature cov gM gN f hf x = 0 := Iff.rfl

/-- An immersion is **totally umbilical** for `cov` if `σ(u, v) = gM(u, v) • H`. -/
def IsTotallyUmbilical (hf : IsPseudoIsometricImmersion gM gN f) : Prop :=
  ∀ (x : M) (u v : TangentSpace I x),
    secondFundForm cov gM gN f x u v = gM x u v • meanCurvature cov gM gN f hf x

theorem isTotallyUmbilical_def (hf : IsPseudoIsometricImmersion gM gN f) :
    IsTotallyUmbilical cov gM gN f hf ↔ ∀ (x : M) (u v : TangentSpace I x),
      secondFundForm cov gM gN f x u v = gM x u v • meanCurvature cov gM gN f hf x := Iff.rfl

@[simp, grind =] theorem isTotallyUmbilical_iff (hf : IsPseudoIsometricImmersion gM gN f) :
    IsTotallyUmbilical cov gM gN f hf ↔ ∀ (x : M) (u v : TangentSpace I x),
      secondFundForm cov gM gN f x u v = gM x u v • meanCurvature cov gM gN f hf x := Iff.rfl

/-- Every totally geodesic pseudo-isometric immersion is minimal. -/
theorem isMinimal_of_isTotallyGeodesic (hf : IsPseudoIsometricImmersion gM gN f)
    (htg : IsTotallyGeodesic cov gM gN f) : IsMinimal cov gM gN f hf := fun x ↦ by
  rw [meanCurvature_def, LinearMap.BilinForm.metricContract_eq_sum_dualBasis _ (gM.nondegenerate x)
    _ (Module.finBasis ℝ (TangentSpace I x))]
  simp only [secondFundFormBilin_apply]; rw [Finset.sum_eq_zero fun i _ ↦ htg x _ _, smul_zero]

/-- Every totally geodesic pseudo-isometric immersion is totally umbilical. -/
theorem isTotallyUmbilical_of_isTotallyGeodesic (hf : IsPseudoIsometricImmersion gM gN f)
    (htg : IsTotallyGeodesic cov gM gN f) : IsTotallyUmbilical cov gM gN f hf := fun x u v ↦ by
  rw [htg x u v, isMinimal_of_isTotallyGeodesic cov gM gN f hf htg x, smul_zero]

/-- Two ambient connections with identical second fundamental form at `x` have identical mean
curvature vector at `x`. -/
theorem meanCurvature_eq_of_secondFundForm_eq
    {cov₁ cov₂ : CovariantDerivative J EN (TangentSpace J : N → Type _)}
    (hf : IsPseudoIsometricImmersion gM gN f) {x : M}
    (hσ : ∀ u v, secondFundForm cov₁ gM gN f x u v = secondFundForm cov₂ gM gN f x u v) :
    meanCurvature cov₁ gM gN f hf x = meanCurvature cov₂ gM gN f hf x := by
  have hB : secondFundFormBilin cov₁ gM gN f hf x = secondFundFormBilin cov₂ gM gN f hf x := by
    ext u v; exact hσ u v
  rw [meanCurvature_def, meanCurvature_def, hB]

/-- Two ambient connections with identical second fundamental form define equivalent `IsMinimal`
predicates. -/
theorem isMinimal_iff_of_secondFundForm_eq
    {cov₁ cov₂ : CovariantDerivative J EN (TangentSpace J : N → Type _)}
    (hf : IsPseudoIsometricImmersion gM gN f)
    (hσ : ∀ x u v, secondFundForm cov₁ gM gN f x u v = secondFundForm cov₂ gM gN f x u v) :
    IsMinimal cov₁ gM gN f hf ↔ IsMinimal cov₂ gM gN f hf :=
  forall_congr' fun x ↦ by rw [meanCurvature_eq_of_secondFundForm_eq gM gN f hf (hσ x)]

/-- Two ambient connections with identical second fundamental form define equivalent
`IsTotallyUmbilical` predicates. -/
theorem isTotallyUmbilical_iff_of_secondFundForm_eq
    {cov₁ cov₂ : CovariantDerivative J EN (TangentSpace J : N → Type _)}
    (hf : IsPseudoIsometricImmersion gM gN f)
    (hσ : ∀ x u v, secondFundForm cov₁ gM gN f x u v = secondFundForm cov₂ gM gN f x u v) :
    IsTotallyUmbilical cov₁ gM gN f hf ↔ IsTotallyUmbilical cov₂ gM gN f hf :=
  forall_congr' fun x ↦ forall_congr' fun u ↦ forall_congr' fun v ↦ by
    rw [hσ x u v, meanCurvature_eq_of_secondFundForm_eq gM gN f hf (hσ x)]

end InducedAndSFF

end TauCeti.Manifold

end
