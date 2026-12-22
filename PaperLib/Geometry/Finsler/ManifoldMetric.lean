module

public import PaperLib.Geometry.Finsler.Basic
public import PaperLib.Geometry.Finsler.Reversibility
public import Mathlib.Basic.Real.Basic
public import Mathlib.Geometry.Manifold.Instances.Real
public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.PathELength

import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Smooth Manifold Finsler Structures, Co-Metrics, and Asymmetric Distance

Smooth manifold Finsler structures on `n`-dimensional manifolds modelled on
`EuclideanSpace ℝ (Fin n)` (`𝓡 n`), local chart pullbacks, compact Euclidean bi-Lipschitz
comparisons, compact reversibility bounds, fiberwise Finsler co-metrics, asymmetric curve length
and Finsler distance, forward/backward metric balls, thickenings, and Minkowski exterior boundary
contents, together with the smooth Riemannian specialization and a concrete non-reversible Randers
witness on `ℝ²`, proved under standard Lean axioms.

## Main declarations

- **Manifold Finsler structures & reversibility**: `IsTangentMinkowskiNorm`, `IsFinslerStructure`,
  `reverseFinsler`, `IsFinslerStructure.reverse`, `IsReversibleStructure`, `chartFinsler`,
  `IsFinslerStructure.isSmoothFinslerMetricOn_chartFinsler`, `IsFinslerStructure.continuous`,
  `IsFinslerStructure.exists_chartFinsler_norm_bounds_of_isCompact`,
  `IsFinslerStructure.exists_reversibility_bound`.
- **Finsler co-metric**: `finslerCoMetric`, `finslerCoMetric_eq_dualNorm`,
  `finslerCoMetric_eq_dualNorm_chartFinsler`, `finslerCoMetric_nonneg`,
  `finslerCoMetric_eq_zero_iff`, `finslerCoMetric_smul_nonneg`, `finslerCoMetric_add_le`,
  `apply_le_finslerCoMetric_mul`.
- **Curve length & asymmetric distance**: `finslerCurveELength`, `finslerEDist`, `finslerDist`,
  `finslerEDist_self`, `finslerEDist_triangle`, `finslerEDist_reverseFinsler`,
  `finslerEDist_lt_top`, `finslerEDist_eq_zero_iff`, `finslerDist_eq_zero_iff`,
  `finslerDist_triangle`, `continuous_finslerDist`, `exists_finslerDist_reversibility_bound`.
- **Balls, thickenings & Minkowski content**: `finslerForwardBall`, `finslerBackwardBall`,
  `finslerForwardThickening`, `finslerBackwardThickening`, `mem_finslerForwardThickening_iff`,
  `subset_finslerForwardThickening`, `finslerForwardThickening_finslerForwardThickening_subset`,
  `finslerForwardMinkowskiContent`, `finslerBackwardMinkowskiContent`.
- **Riemannian specialization & Randers witness**: `riemannianFinsler`,
  `isFinslerStructure_riemannianFinsler`, `finslerCoMetric_riemannianFinsler`,
  `finslerEDist_riemannianFinsler_eq`, `euclideanFinsler`, `randersPlaneFinsler`,
  `isFinslerStructure_randersPlaneFinsler`, `not_isReversibleStructure_randersPlaneFinsler`.

## Source correspondence

- D. Bao, S.-S. Chern, and Z. Shen, *An Introduction to Riemann-Finsler Geometry*, GTM 200,
  Springer, 2000, Ch. 1, 6; Z. Shen, *Lectures on Finsler Geometry*, World Scientific, 2001,
  Ch. 1–3; S. Ohta, *Comparison Finsler Geometry*, Springer, 2021, Ch. 1–2.

## References

* Xinyue Cheng, Yalu Feng, *Concentration and relevant properties of Finsler metric measure
  manifolds*, arXiv:2512.00703 (2025) (source licensed under CC BY 4.0).
-/

public section

open Bundle Filter Function MeasureTheory Metric Set Topology
open scoped Bundle ContDiff ENNReal Manifold NNReal RealInnerProductSpace Topology

namespace FinslerGeometry

/-! ### 1. Smooth Manifold Finsler Structures, Chart Pullbacks, and Reversibility -/

section ManifoldStructure
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- A functional `f : TangentSpace (𝓡 n) x → ℝ` is a *Minkowski norm* on `T_x M`. -/
def IsTangentMinkowskiNorm {x : M} (f : TangentSpace (𝓡 n) x → ℝ) : Prop :=
  IsMinkowskiNorm (f ∘ (tangentSpaceCastModel (𝓡 n) x).symm)

theorem isTangentMinkowskiNorm_def {x : M} (f : TangentSpace (𝓡 n) x → ℝ) :
    IsTangentMinkowskiNorm f =
      IsMinkowskiNorm (f ∘ (tangentSpaceCastModel (𝓡 n) x).symm) := by rfl

@[simp, grind =] theorem isTangentMinkowskiNorm_iff {x : M} {f : TangentSpace (𝓡 n) x → ℝ} :
    IsTangentMinkowskiNorm f ↔
      IsMinkowskiNorm (f ∘ (tangentSpaceCastModel (𝓡 n) x).symm) := by rfl

/-- A tangent Minkowski norm is everywhere nonnegative. -/
theorem IsTangentMinkowskiNorm.nonneg {x : M} {f : TangentSpace (𝓡 n) x → ℝ}
    (hf : IsTangentMinkowskiNorm f) (y : TangentSpace (𝓡 n) x) : 0 ≤ f y := by
  exact hf.1 (tangentSpaceCastModel (𝓡 n) x y)

/-- A tangent Minkowski norm vanishes at `0`. -/
theorem IsTangentMinkowskiNorm.map_zero {x : M} {f : TangentSpace (𝓡 n) x → ℝ}
    (hf : IsTangentMinkowskiNorm f) : f 0 = 0 := by simpa using IsMinkowskiNorm.map_zero hf

/-- A tangent Minkowski norm is strictly positive on nonzero tangent vectors. -/
theorem IsTangentMinkowskiNorm.pos_of_ne_zero {x : M} {f : TangentSpace (𝓡 n) x → ℝ}
    (hf : IsTangentMinkowskiNorm f) {y : TangentSpace (𝓡 n) x} (hy : y ≠ 0) : 0 < f y := by
  exact IsMinkowskiNorm.pos_of_ne_zero hf fun h0 ↦
    hy ((tangentSpaceCastModel (𝓡 n) x).map_eq_zero_iff.mp h0)

/-- A tangent Minkowski norm vanishes if and only if the tangent vector is zero. -/
theorem IsTangentMinkowskiNorm.eq_zero_iff {x : M} {f : TangentSpace (𝓡 n) x → ℝ}
    (hf : IsTangentMinkowskiNorm f) {y : TangentSpace (𝓡 n) x} : f y = 0 ↔ y = 0 :=
  ⟨fun h0 ↦ by_contra fun hy ↦ (hf.pos_of_ne_zero hy).ne' h0, fun h ↦ h ▸ hf.map_zero⟩

/-- Positive `1`-homogeneity of a tangent Minkowski norm for `0 < t`. -/
theorem IsTangentMinkowskiNorm.smul_pos {x : M} {f : TangentSpace (𝓡 n) x → ℝ}
    (hf : IsTangentMinkowskiNorm f) {t : ℝ} (ht : 0 < t) (y : TangentSpace (𝓡 n) x) :
    f (t • y) = t * f y := by
  simpa using IsMinkowskiNorm.smul_pos hf ht (tangentSpaceCastModel (𝓡 n) x y)

/-- Nonnegative `1`-homogeneity of a tangent Minkowski norm for `0 ≤ t`. -/
theorem IsTangentMinkowskiNorm.smul_nonneg {x : M} {f : TangentSpace (𝓡 n) x → ℝ}
    (hf : IsTangentMinkowskiNorm f) {t : ℝ} (ht : 0 ≤ t) (y : TangentSpace (𝓡 n) x) :
    f (t • y) = t * f y := by
  simpa using IsMinkowskiNorm.smul_nonneg hf ht (tangentSpaceCastModel (𝓡 n) x y)

/-- Subadditivity of a tangent Minkowski norm. -/
theorem IsTangentMinkowskiNorm.add_le {x : M} {f : TangentSpace (𝓡 n) x → ℝ}
    (hf : IsTangentMinkowskiNorm f) (u v : TangentSpace (𝓡 n) x) : f (u + v) ≤ f u + f v := by
  simpa using IsMinkowskiNorm.add_le hf
    (tangentSpaceCastModel (𝓡 n) x u) (tangentSpaceCastModel (𝓡 n) x v)

/-- Negating vectors preserves the tangent Minkowski norm property. -/
theorem IsTangentMinkowskiNorm.neg {x : M} {f : TangentSpace (𝓡 n) x → ℝ}
    (hf : IsTangentMinkowskiNorm f) : IsTangentMinkowskiNorm (fun y ↦ f (-y)) := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := -ContinuousLinearMap.id ℝ _
  simpa [IsTangentMinkowskiNorm, Function.comp_def, L] using
    hf.comp_continuousLinearMap (L := L) neg_injective

/-- The *reverse Finsler metric* `reverseFinsler F x y = F x (-y)` negating tangent vectors. -/
noncomputable def reverseFinsler (F : Π x : M, TangentSpace (𝓡 n) x → ℝ)
    (x : M) (y : TangentSpace (𝓡 n) x) : ℝ := F x (-y)

theorem reverseFinsler_def (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) :
    reverseFinsler F = fun x y ↦ F x (-y) := by rfl

@[simp, grind =] theorem reverseFinsler_apply (F : Π x : M, TangentSpace (𝓡 n) x → ℝ)
    (x : M) (y : TangentSpace (𝓡 n) x) : reverseFinsler F x y = F x (-y) := by rfl

@[simp, grind =] theorem reverseFinsler_reverseFinsler (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) :
    reverseFinsler (reverseFinsler F) = F := by ext x y; simp [reverseFinsler]

/-- A tangent-bundle functional `F` is *reversible* if `F x (-y) = F x y` for all `x` and `y`. -/
def IsReversibleStructure (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) : Prop :=
  ∀ (x : M) (y : TangentSpace (𝓡 n) x), F x (-y) = F x y

theorem isReversibleStructure_def (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) :
    IsReversibleStructure F = ∀ (x : M) (y : TangentSpace (𝓡 n) x), F x (-y) = F x y := by rfl

@[simp, grind =] theorem isReversibleStructure_iff {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} :
    IsReversibleStructure F ↔ ∀ (x : M) (y : TangentSpace (𝓡 n) x), F x (-y) = F x y := by rfl

/-- For a reversible Finsler functional, `reverseFinsler F` equals `F`. -/
theorem IsReversibleStructure.reverseFinsler_eq {F : Π x : M, TangentSpace (𝓡 n) x → ℝ}
    (hF : IsReversibleStructure F) : reverseFinsler F = F := by ext x y; exact hF x y
end ManifoldStructure

section SmoothManifoldStructureDefs
variable (n : ℕ) {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) 1 M]
/-- A *smooth Finsler structure* assigns a Minkowski norm to each `T_x M`, `C^∞` on `TM \ 0`. -/
def IsFinslerStructure (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) : Prop :=
  (∀ x : M, IsTangentMinkowskiNorm (F x)) ∧
    ContMDiffOn (𝓡 n).tangent 𝓘(ℝ) ∞ (fun p : TangentBundle (𝓡 n) M ↦ F p.proj p.snd)
      {p : TangentBundle (𝓡 n) M | p.snd ≠ 0}

theorem isFinslerStructure_def (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) :
    IsFinslerStructure n F = ((∀ x : M, IsTangentMinkowskiNorm (F x)) ∧
      ContMDiffOn (𝓡 n).tangent 𝓘(ℝ) ∞ (fun p : TangentBundle (𝓡 n) M ↦ F p.proj p.snd)
        {p : TangentBundle (𝓡 n) M | p.snd ≠ 0}) := by rfl

/-- Local chart pullback of `F` on `(extChartAt (𝓡 n) α).target` via `trivializationAt`. -/
noncomputable def chartFinsler (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) (α : M)
    (u v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  F ((extChartAt (𝓡 n) α).symm u)
    ((trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) α).symm
      ((extChartAt (𝓡 n) α).symm u) v)
end SmoothManifoldStructureDefs

section SmoothManifoldStructure
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) 1 M]
@[simp, grind =] theorem isFinslerStructure_iff {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} :
    IsFinslerStructure n F ↔ (∀ x : M, IsTangentMinkowskiNorm (F x)) ∧
      ContMDiffOn (𝓡 n).tangent 𝓘(ℝ) ∞ (fun p : TangentBundle (𝓡 n) M ↦ F p.proj p.snd)
        {p : TangentBundle (𝓡 n) M | p.snd ≠ 0} := by rfl

/-- Each fiber norm of a smooth Finsler structure is a tangent Minkowski norm. -/
theorem IsFinslerStructure.isTangentMinkowskiNorm {F : Π x : M, TangentSpace (𝓡 n) x → ℝ}
    (hF : IsFinslerStructure n F) (x : M) : IsTangentMinkowskiNorm (F x) := by exact hF.1 x

/-- A smooth Finsler structure is `C^∞` on the slit tangent bundle. -/
theorem IsFinslerStructure.contMDiffOn {F : Π x : M, TangentSpace (𝓡 n) x → ℝ}
    (hF : IsFinslerStructure n F) :
    ContMDiffOn (𝓡 n).tangent 𝓘(ℝ) ∞ (fun p : TangentBundle (𝓡 n) M ↦ F p.proj p.snd)
      {p : TangentBundle (𝓡 n) M | p.snd ≠ 0} := by exact hF.2

/-- The slit tangent bundle `{p : TangentBundle (𝓡 n) M | p.snd ≠ 0}` is open. -/
theorem isOpen_tangentBundle_snd_ne_zero : IsOpen {p : TangentBundle (𝓡 n) M | p.snd ≠ 0} := by
  rw [isOpen_iff_mem_nhds]; intro p hp
  let e := trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) p.proj
  have hp_base : p.proj ∈ e.baseSet := mem_baseSet_trivializationAt _ _ p.proj
  have hp_src : p ∈ e.source := e.mem_source.mpr hp_base
  have he_ne : (e p).2 ≠ 0 := fun h0 ↦ hp (by
    rw [(e.symm_apply_apply_mk hp_base p.snd).symm, h0, ← e.symmL_apply (R := ℝ) hp_base]
    exact map_zero _)
  have hev := ((continuous_snd.comp_continuousOn e.continuousOn).continuousAt
    (e.open_source.mem_nhds hp_src)).eventually (isOpen_compl_singleton.mem_nhds he_ne)
  filter_upwards [e.open_source.mem_nhds hp_src, hev] with q hq hq_ne hq0
  exact hq_ne (show (e ⟨q.proj, q.snd⟩).2 = 0 by
    rw [hq0]; exact (e.linear ℝ (e.mem_source.mp hq)).map_zero)

theorem chartFinsler_def (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) (α : M) :
    chartFinsler n F α = fun u v ↦ F ((extChartAt (𝓡 n) α).symm u)
      ((trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) α).symm
        ((extChartAt (𝓡 n) α).symm u) v) := by rfl

@[simp, grind =] theorem chartFinsler_apply (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) (α : M)
    (u v : EuclideanSpace ℝ (Fin n)) :
    chartFinsler n F α u v = F ((extChartAt (𝓡 n) α).symm u)
      ((trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) α).symm
        ((extChartAt (𝓡 n) α).symm u) v) := by rfl

/-- Reading `y : TangentSpace (𝓡 n) x` in the chart at `α` recovers `F x y`. -/
theorem chartFinsler_extChartAt_apply (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) {α x : M}
    (hx : x ∈ (chartAt (EuclideanSpace ℝ (Fin n)) α).source) (y : TangentSpace (𝓡 n) x) :
    chartFinsler n F α (extChartAt (𝓡 n) α x)
      ((trivializationAt (EuclideanSpace ℝ (Fin n))
        (TangentSpace (𝓡 n)) α ⟨x, y⟩).2) = F x y := by
  have hxe : x ∈ (extChartAt (𝓡 n) α).source := by rwa [extChartAt_source]
  rw [chartFinsler_apply]
  have hsymm := (trivializationAt (EuclideanSpace ℝ (Fin n))
    (TangentSpace (𝓡 n)) α).symm_apply_apply_mk hx y
  generalize hz : (extChartAt (𝓡 n) α).symm (extChartAt (𝓡 n) α x) = z
  obtain rfl : z = x := hz.symm.trans ((extChartAt (𝓡 n) α).left_inv hxe)
  exact congrArg (F z) hsymm

/-- At the chart center `α`, `chartFinsler` agrees with the model-space cast of `F α`. -/
theorem chartFinsler_extChartAt_self (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) (α : M)
    (v : EuclideanSpace ℝ (Fin n)) :
    chartFinsler n F α (extChartAt (𝓡 n) α α) v =
      F α ((tangentSpaceCastModel (𝓡 n) α).symm v) := by
  have hx : α ∈ (chartAt (EuclideanSpace ℝ (Fin n)) α).source := mem_chart_source _ α
  have h1 := chartFinsler_extChartAt_apply F hx ((tangentSpaceCastModel (𝓡 n) α).symm v)
  have h2 : (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) α
      ⟨α, (tangentSpaceCastModel (𝓡 n) α).symm v⟩).2 = v := by
    rw [← (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) α
      ).continuousLinearMapAt_apply_of_mem (R := ℝ) hx]
    exact TauCeti.Manifold.continuousLinearMapAt_trivializationAt_self α _
  rwa [h2] at h1

/-- Chart-invariance of `IsTangentMinkowskiNorm` on `(extChartAt (𝓡 n) α).target`. -/
theorem isMinkowskiNorm_chartFinsler_iff (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) (α : M)
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ (extChartAt (𝓡 n) α).target) :
    IsMinkowskiNorm (chartFinsler n F α u) ↔
      IsTangentMinkowskiNorm (F ((extChartAt (𝓡 n) α).symm u)) := by
  set x := (extChartAt (𝓡 n) α).symm u
  let triv := trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) α
  have hxb : x ∈ triv.baseSet := TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet hu
  let e := (triv.continuousLinearEquivAt ℝ x hxb).symm.trans (tangentSpaceCastModel (𝓡 n) x)
  have h1 : (F x ∘ (tangentSpaceCastModel (𝓡 n) x).symm) ∘ e = chartFinsler n F α u := by
    ext v; rw [chartFinsler_apply]
    exact congrArg (F x) ((tangentSpaceCastModel (𝓡 n) x).symm_apply_apply _)
  have h2 : chartFinsler n F α u ∘ e.symm = F x ∘ (tangentSpaceCastModel (𝓡 n) x).symm := by
    ext v; dsimp only [Function.comp_apply, e, ContinuousLinearEquiv.symm_trans_apply,
      ContinuousLinearEquiv.symm_symm]; rw [chartFinsler_apply]
    exact congrArg (F x) ((triv.continuousLinearEquivAt ℝ x hxb).symm_apply_apply _)
  rw [isTangentMinkowskiNorm_iff]
  exact ⟨fun hc ↦ h2 ▸ hc.comp_continuousLinearMap (L := e.symm.toContinuousLinearMap)
      e.symm.injective,
    fun ht ↦ h1 ▸ ht.comp_continuousLinearMap (L := e.toContinuousLinearMap) e.injective⟩
end SmoothManifoldStructure

section SmoothManifoldInfty
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
private theorem contMDiff_tangentBundle_neg : ContMDiff (𝓡 n).tangent (𝓡 n).tangent ∞
    (fun p : TangentBundle (𝓡 n) M ↦
      TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) p.proj (-p.snd)) := fun p₀ ↦ by
  let e := trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) p₀.proj
  have hp₀ : p₀ ∈ e.source := e.mem_source.mpr (mem_baseSet_trivializationAt _ _ p₀.proj)
  have hmaps : MapsTo (fun p : TangentBundle (𝓡 n) M ↦
      TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) p.proj (-p.snd)) e.source e.source :=
    fun _ hp ↦ e.mem_source.mpr (e.mem_source.mp hp)
  exact ((e.contMDiffOn_iff hmaps).mpr ⟨contMDiffOn_proj _,
    (((e.contMDiffOn_iff (mapsTo_id _)).mp
      (contMDiffOn_id (I := (𝓡 n).tangent) (n := ∞))).2).neg.congr fun p hp ↦
        (e.linear ℝ (e.mem_source.mp hp)).map_neg p.snd⟩).contMDiffAt (e.open_source.mem_nhds hp₀)

/-- Reversing a smooth Finsler structure yields a smooth Finsler structure. -/
theorem IsFinslerStructure.reverse {F : Π x : M, TangentSpace (𝓡 n) x → ℝ}
    (hF : IsFinslerStructure n F) : IsFinslerStructure n (reverseFinsler F) := by
  exact ⟨fun x ↦ (hF.1 x).neg, hF.2.comp contMDiff_tangentBundle_neg.contMDiffOn
    fun _ hp ↦ neg_ne_zero.mpr hp⟩

/-- At any nonzero tangent vector `p`, `F` is `C^∞` on `TangentBundle (𝓡 n) M`. -/
theorem IsFinslerStructure.contMDiffAt {F : Π x : M, TangentSpace (𝓡 n) x → ℝ}
    (hF : IsFinslerStructure n F) {p : TangentBundle (𝓡 n) M} (hp : p.snd ≠ 0) :
    ContMDiffAt (𝓡 n).tangent 𝓘(ℝ) ∞ (fun q : TangentBundle (𝓡 n) M ↦ F q.proj q.snd) p := by
  exact hF.2.contMDiffAt (isOpen_tangentBundle_snd_ne_zero.mem_nhds hp)

/-- Pulling back a smooth Finsler structure `F` to `(extChartAt (𝓡 n) α).target` yields a smooth
Euclidean Finsler metric `IsSmoothFinslerMetricOn`. -/
theorem IsFinslerStructure.isSmoothFinslerMetricOn_chartFinsler
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F) (α : M) :
    IsSmoothFinslerMetricOn (chartFinsler n F α) (extChartAt (𝓡 n) α).target := by
  let e := extChartAt (𝓡 n) α
  let triv := trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) α
  let S : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
    e.target ×ˢ ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _)
  let Ψ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → TangentBundle (𝓡 n) M :=
    fun p ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (e.symm p.1) (triv.symm (e.symm p.1) p.2)
  have hΨ_src : MapsTo Ψ S triv.source := fun _ hp ↦
    triv.mem_source.mpr (TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet hp.1)
  have hΨ_smooth : ContMDiffOn ((𝓡 n).prod (𝓡 n)) (𝓡 n).tangent ∞ Ψ S :=
    (triv.contMDiffOn_iff hΨ_src).mpr
      ⟨(contMDiffOn_extChartAt_symm α).comp contMDiff_fst.contMDiffOn fun _ hp ↦ hp.1,
        contMDiff_snd.contMDiffOn.congr fun p hp ↦ congrArg Prod.snd (triv.apply_mk_symm
          (TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet hp.1) p.2)⟩
  have hΨ_slit : MapsTo Ψ S {q : TangentBundle (𝓡 n) M | q.snd ≠ 0} := fun p hp hzero ↦ hp.2 (by
    have hxb := TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet hp.1
    rw [← congrArg Prod.snd (triv.apply_mk_symm hxb p.2)]
    change (triv ⟨e.symm p.1, (Ψ p).snd⟩).2 = 0; rw [hzero]; exact (triv.linear ℝ hxb).map_zero)
  exact ⟨contMDiffOn_iff_contDiffOn.mp (contMDiffOn_prod_modelWithCornersSelf_iff.mp
      (hF.2.comp hΨ_smooth hΨ_slit)),
    fun _ hu ↦ (isMinkowskiNorm_chartFinsler_iff F α hu).mpr (hF.1 _)⟩

/-- **Local Bi-Lipschitz Euclidean Comparison** on compact `K ⊆ (extChartAt (𝓡 n) α).target`. -/
theorem IsFinslerStructure.exists_chartFinsler_norm_bounds_of_isCompact
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F) (α : M)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt (𝓡 n) α).target) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ u ∈ K, ∀ v : EuclideanSpace ℝ (Fin n),
      c₁ * ‖v‖ ≤ chartFinsler n F α u v ∧ chartFinsler n F α u v ≤ c₂ * ‖v‖ := by
  have hsm := hF.isSmoothFinslerMetricOn_chartFinsler α
  cases n with
  | zero =>
    refine ⟨1, 1, zero_lt_one, le_rfl, fun u hu v ↦ ?_⟩
    obtain rfl : v = 0 := Subsingleton.elim v 0
    rw [norm_zero, mul_zero, (hsm.2 u (hKt hu)).map_zero]; exact ⟨le_rfl, le_rfl⟩
  | succ k =>
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact ⟨1, 1, zero_lt_one, le_rfl, fun _ hu _ ↦ False.elim hu⟩
    let S : Set (EuclideanSpace ℝ (Fin (k + 1))) := Metric.sphere 0 1
    have hKS_comp : IsCompact (K ×ˢ S) := hK.prod (isCompact_sphere 0 1)
    have hKS_ne : (K ×ˢ S).Nonempty :=
      hKne.prod ⟨EuclideanSpace.single 0 1, by simp [S, PiLp.norm_single]⟩
    have hKS_sub : K ×ˢ S ⊆ (extChartAt (𝓡 (k + 1)) α).target ×ˢ
        ({(0 : EuclideanSpace ℝ (Fin (k + 1)))}ᶜ : Set _) := by
      rintro ⟨u, v⟩ ⟨hu, hv⟩; refine ⟨hKt hu, ?_⟩; rintro rfl; simp [S] at hv
    obtain ⟨p₁, hp₁, hmin⟩ := hKS_comp.exists_isMinOn hKS_ne (hsm.1.continuousOn.mono hKS_sub)
    obtain ⟨p₂, hp₂, hmax⟩ := hKS_comp.exists_isMaxOn hKS_ne (hsm.1.continuousOn.mono hKS_sub)
    rw [isMinOn_iff] at hmin; rw [isMaxOn_iff] at hmax
    set c₁ := Function.uncurry (chartFinsler (k + 1) F α) p₁
    set c₂ := Function.uncurry (chartFinsler (k + 1) F α) p₂
    refine ⟨c₁, c₂, (hsm.2 p₁.1 (hKt hp₁.1)).pos_of_ne_zero (hKS_sub hp₁).2, hmin p₂ hp₂,
      fun u hu v ↦ ?_⟩
    have hFu : IsMinkowskiNorm (chartFinsler (k + 1) F α u) := hsm.2 u (hKt hu)
    by_cases hv : v = 0
    · subst hv; rw [norm_zero, mul_zero, mul_zero, hFu.map_zero]; exact ⟨le_rfl, le_rfl⟩
    · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hunit : ‖v‖⁻¹ • v ∈ S := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvn.le),
          inv_mul_cancel₀ hvn.ne']
      have hlow : c₁ ≤ chartFinsler (k + 1) F α u (‖v‖⁻¹ • v) := hmin (u, ‖v‖⁻¹ • v) ⟨hu, hunit⟩
      have hhigh : chartFinsler (k + 1) F α u (‖v‖⁻¹ • v) ≤ c₂ := hmax (u, ‖v‖⁻¹ • v) ⟨hu, hunit⟩
      rw [hFu.smul_pos (inv_pos.mpr hvn)] at hlow hhigh
      have hlow' := mul_le_mul_of_nonneg_left hlow hvn.le
      have hhigh' := mul_le_mul_of_nonneg_left hhigh hvn.le
      rw [← mul_assoc, mul_inv_cancel₀ hvn.ne', one_mul, mul_comm] at hlow'
      rw [← mul_assoc, mul_inv_cancel₀ hvn.ne', one_mul, mul_comm ‖v‖ c₂] at hhigh'
      exact ⟨hlow', hhigh'⟩

private theorem exists_closedBall_chartFinsler_bounds {F : Π x : M, TangentSpace (𝓡 n) x → ℝ}
    (hF : IsFinslerStructure n F) (α : M) :
    ∃ r > 0, Metric.closedBall (extChartAt (𝓡 n) α α) r ⊆ (extChartAt (𝓡 n) α).target ∧
      ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
        ∀ u ∈ Metric.closedBall (extChartAt (𝓡 n) α α) r, ∀ v : EuclideanSpace ℝ (Fin n),
          c₁ * ‖v‖ ≤ chartFinsler n F α u v ∧ chartFinsler n F α u v ≤ c₂ * ‖v‖ := by
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp (isOpen_extChartAt_target α)
    (extChartAt (𝓡 n) α α) (mem_extChartAt_target α)
  have hK := (Metric.closedBall_subset_ball (half_lt_self hr₀)).trans hball
  exact ⟨r₀ / 2, half_pos hr₀, hK,
    hF.exists_chartFinsler_norm_bounds_of_isCompact α (isCompact_closedBall _ _) hK⟩

/-- Every smooth Finsler structure is globally continuous on `TangentBundle (𝓡 n) M`. -/
theorem IsFinslerStructure.continuous {F : Π x : M, TangentSpace (𝓡 n) x → ℝ}
    (hF : IsFinslerStructure n F) :
    Continuous (fun p : TangentBundle (𝓡 n) M ↦ F p.proj p.snd) := by
  rw [continuous_iff_continuousAt]; intro p₀
  by_cases hp₀ : p₀.snd ≠ 0
  · exact (hF.contMDiffAt hp₀).continuousAt
  · push Not at hp₀; set x₀ := p₀.proj
    let e := extChartAt (𝓡 n) x₀
    let triv := trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) x₀
    obtain ⟨r, hr, _, c₁, c₂, hc₁, hc₁₂, hbounds⟩ := exists_closedBall_chartFinsler_bounds hF x₀
    have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂
    rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
    have hp₀_val : F p₀.proj p₀.snd = 0 := by rw [hp₀, (hF.1 x₀).map_zero]
    have hp₀_src : p₀ ∈ triv.source := triv.mem_source.mpr (mem_baseSet_trivializationAt _ _ x₀)
    have hp₀_triv2 : (triv p₀).2 = 0 := by
      change (triv ⟨x₀, p₀.snd⟩).2 = 0; rw [hp₀]
      exact (triv.linear ℝ (mem_baseSet_trivializationAt _ _ x₀)).map_zero
    have hU_base := Filter.inter_mem
      ((continuousAt_extChartAt (I := 𝓡 n) x₀).preimage_mem_nhds (Metric.ball_mem_nhds _ hr))
      (extChartAt_source_mem_nhds (I := 𝓡 n) x₀)
    have hU_proj := (FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n))).continuousAt.preimage_mem_nhds hU_base
    have hU_fiber : (fun p : TangentBundle (𝓡 n) M ↦ (triv p).2) ⁻¹'
        Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (ε / c₂) ∈ 𝓝 p₀ := by
      rw [← hp₀_triv2]
      exact ((continuous_snd.comp_continuousOn triv.continuousOn).continuousAt
        (triv.open_source.mem_nhds hp₀_src)).preimage_mem_nhds
          (Metric.ball_mem_nhds _ (div_pos hε hc₂))
    filter_upwards [triv.open_source.mem_nhds hp₀_src, hU_proj, hU_fiber] with p _ hp_proj hp_fib
    have hpx_chart : p.proj ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x₀).source := by
      have hpe : p.proj ∈ (extChartAt (𝓡 n) x₀).source := hp_proj.2
      rwa [extChartAt_source] at hpe
    have hle : F p.proj p.snd ≤ c₂ * ‖(triv p).2‖ := by
      rw [← chartFinsler_extChartAt_apply F hpx_chart p.snd]
      exact (hbounds (e p.proj) (Metric.ball_subset_closedBall hp_proj.1) (triv p).2).2
    rw [hp₀_val, Real.dist_eq, sub_zero, abs_of_nonneg ((hF.1 p.proj).nonneg p.snd)]
    exact hle.trans_lt ((lt_div_iff₀' hc₂).mp (by simpa [Metric.mem_ball] using hp_fib))

/-- **Uniform Reversibility Bound on Compact Manifolds.** -/
theorem IsFinslerStructure.exists_reversibility_bound [CompactSpace M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F) :
    ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ (x : M) (y : TangentSpace (𝓡 n) x), F x (-y) ≤ Λ * F x y := by
  classical
  have hlocal : ∀ α : M, ∃ U : Set M, IsOpen U ∧ α ∈ U ∧
      ∃ Λ₀ : ℝ, 1 ≤ Λ₀ ∧ ∀ x ∈ U, ∀ y : TangentSpace (𝓡 n) x, F x (-y) ≤ Λ₀ * F x y := fun α ↦ by
    let e := extChartAt (𝓡 n) α
    let triv := trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) α
    obtain ⟨r, hr, _, c₁, c₂, hc₁, _, hbounds⟩ := exists_closedBall_chartFinsler_bounds hF α
    refine ⟨e.source ∩ e ⁻¹' Metric.ball (e α) r,
      (continuousOn_extChartAt α).isOpen_inter_preimage
        (isOpen_extChartAt_source α) Metric.isOpen_ball,
      ⟨mem_extChartAt_source α, Metric.mem_ball_self hr⟩,
      max 1 (c₂ / c₁), le_max_left _ _, fun x hx y ↦ ?_⟩
    have hx_chart : x ∈ (chartAt (EuclideanSpace ℝ (Fin n)) α).source := by
      have hxe : x ∈ (extChartAt (𝓡 n) α).source := hx.1; rwa [extChartAt_source] at hxe
    have hxK : e x ∈ Metric.closedBall (e α) r := Metric.ball_subset_closedBall hx.2
    set v := (triv ⟨x, y⟩).2
    have hfy : F x y = chartFinsler n F α (e x) v :=
      (chartFinsler_extChartAt_apply F hx_chart y).symm
    have hfny : F x (-y) = chartFinsler n F α (e x) (-v) := by
      rw [← chartFinsler_extChartAt_apply F hx_chart (-y)]
      exact congrArg _ ((triv.linear ℝ hx_chart).map_neg y)
    have hb1 : c₁ * ‖v‖ ≤ chartFinsler n F α (e x) v := (hbounds (e x) hxK v).1
    have hb2 : chartFinsler n F α (e x) (-v) ≤ c₂ * ‖v‖ := by
      simpa [norm_neg] using (hbounds (e x) hxK (-v)).2
    have hratio : chartFinsler n F α (e x) (-v) ≤ (c₂ / c₁) * chartFinsler n F α (e x) v := by
      rw [div_mul_eq_mul_div, le_div_iff₀' hc₁]; nlinarith
    rw [hfny, hfy]
    exact hratio.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hfy ▸ (hF.1 x).nonneg y))
  choose U hU_open hmemU Λ₀ _ hΛ₀_bound using hlocal
  obtain ⟨s, hs_cover⟩ := isCompact_univ.elim_finite_subcover U hU_open
    fun x _ ↦ mem_iUnion.mpr ⟨x, hmemU x⟩
  let S_vals : Finset ℝ := insert 1 (s.image Λ₀)
  have hS_ne : S_vals.Nonempty := Finset.insert_nonempty 1 _
  refine ⟨S_vals.max' hS_ne, S_vals.le_max' 1 (Finset.mem_insert_self 1 _), fun x y ↦ ?_⟩
  obtain ⟨α, hαs, hxU⟩ := mem_iUnion₂.mp (hs_cover (mem_univ x))
  exact (hΛ₀_bound α x hxU y).trans (mul_le_mul_of_nonneg_right
    (S_vals.le_max' (Λ₀ α) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem Λ₀ hαs)))
    ((hF.1 x).nonneg y))
end SmoothManifoldInfty

/-! ### 2. Finsler Co-Metric (Dual Norm) on Cotangent Fibers -/

section CoMetric
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- The *Finsler co-metric* `sup_{y ≠ 0} ξ(y) / F(x, y)` on cotangent fibers. -/
noncomputable def finslerCoMetric (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) (x : M)
    (ξ : TangentSpace (𝓡 n) x →L[ℝ] ℝ) : ℝ :=
  sSup ((fun y : TangentSpace (𝓡 n) x ↦ ξ y / F x y) '' ({0}ᶜ))

theorem finslerCoMetric_def (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) (x : M)
    (ξ : TangentSpace (𝓡 n) x →L[ℝ] ℝ) :
    finslerCoMetric F x ξ =
      sSup ((fun y : TangentSpace (𝓡 n) x ↦ ξ y / F x y) '' ({0}ᶜ)) := by rfl

/-- The Finsler co-metric vanishes at the zero covector. -/
@[simp, grind =] theorem finslerCoMetric_zero (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) (x : M) :
    finslerCoMetric F x 0 = 0 := by
  rw [finslerCoMetric_def]
  rcases ({(0 : TangentSpace (𝓡 n) x)}ᶜ : Set _).eq_empty_or_nonempty with hemp | hne
  · simp [hemp]
  · have himg : (fun y : TangentSpace (𝓡 n) x ↦ (0 : TangentSpace (𝓡 n) x →L[ℝ] ℝ) y / F x y) ''
        ({0}ᶜ) = {0} := by
      ext r; simp only [mem_image, zero_apply, zero_div, mem_singleton_iff]
      exact ⟨fun ⟨_, _, hr⟩ ↦ hr.symm, fun hr ↦ ⟨hne.some, hne.some_mem, hr.symm⟩⟩
    rw [himg, csSup_singleton]

/-- Reversing the Finsler metric negates covectors in `finslerCoMetric`. -/
@[simp, grind =] theorem finslerCoMetric_reverseFinsler (F : Π x : M, TangentSpace (𝓡 n) x → ℝ)
    (x : M) (ξ : TangentSpace (𝓡 n) x →L[ℝ] ℝ) :
    finslerCoMetric (reverseFinsler F) x ξ = finslerCoMetric F x (-ξ) := by
  rw [finslerCoMetric_def, finslerCoMetric_def]; congr 1; ext r
  exact ⟨fun ⟨y, hy, hr⟩ ↦ ⟨-y, neg_ne_zero.mpr hy, by simpa [reverseFinsler] using hr⟩,
    fun ⟨y, hy, hr⟩ ↦ ⟨-y, neg_ne_zero.mpr hy, by simpa [reverseFinsler] using hr⟩⟩

private theorem finslerCoMetric_eq_dualNorm_of_equiv {F : Π x : M, TangentSpace (𝓡 n) x → ℝ}
    {x : M} (e : TangentSpace (𝓡 n) x ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (hFx : IsMinkowskiNorm (F x ∘ e.symm)) (ξ : TangentSpace (𝓡 n) x →L[ℝ] ℝ) :
    finslerCoMetric F x ξ = dualNorm (F x ∘ e.symm)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
        (ξ.comp e.symm.toContinuousLinearMap)) := by
  set w := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
    (ξ.comp e.symm.toContinuousLinearMap)
  have hw : ∀ v, ⟪w, v⟫ = ξ (e.symm v) := fun v ↦ by
    change (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) w) v = ξ (e.symm v); simp [w]
  rw [finslerCoMetric_def, hFx.dualNorm_eq_sSup_div]; congr 1; ext r
  exact ⟨fun ⟨y, hy, hr⟩ ↦ ⟨e y, fun h0 ↦ hy (e.map_eq_zero_iff.mp h0), by
      dsimp only [Function.comp_apply]; rwa [hw (e y), e.symm_apply_apply]⟩,
    fun ⟨v, hv, hr⟩ ↦ ⟨e.symm v, fun h0 ↦ hv (e.symm.map_eq_zero_iff.mp h0), by
      dsimp only [Function.comp_apply] at hr ⊢; rwa [← hw v]⟩⟩

/-- Bridge from `finslerCoMetric` to `FinslerGeometry.dualNorm` via `InnerProductSpace.toDual`. -/
theorem finslerCoMetric_eq_dualNorm {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} {x : M}
    (hFx : IsTangentMinkowskiNorm (F x)) (ξ : TangentSpace (𝓡 n) x →L[ℝ] ℝ) :
    finslerCoMetric F x ξ = dualNorm (F x ∘ (tangentSpaceCastModel (𝓡 n) x).symm)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
        (ξ.comp (tangentSpaceCastModel (𝓡 n) x).symm.toContinuousLinearMap)) := by
  exact finslerCoMetric_eq_dualNorm_of_equiv (tangentSpaceCastModel (𝓡 n) x) hFx ξ

/-- Coordinate-chart bridge from `finslerCoMetric` to `dualNorm` of `chartFinsler`. -/
theorem finslerCoMetric_eq_dualNorm_chartFinsler [IsManifold (𝓡 n) 1 M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} {α x : M}
    (hx : x ∈ (chartAt (EuclideanSpace ℝ (Fin n)) α).source)
    (hFx : IsTangentMinkowskiNorm (F x)) (ξ : TangentSpace (𝓡 n) x →L[ℝ] ℝ) :
    finslerCoMetric F x ξ = dualNorm (chartFinsler n F α (extChartAt (𝓡 n) α x))
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
        (ξ.comp ((trivializationAt (EuclideanSpace ℝ (Fin n))
          (TangentSpace (𝓡 n)) α).symmL ℝ x))) := by
  let triv := trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) α
  have hxe : x ∈ (extChartAt (𝓡 n) α).source := by rwa [extChartAt_source]
  have hfun : chartFinsler n F α (extChartAt (𝓡 n) α x) =
      F x ∘ (triv.continuousLinearEquivAt ℝ x hx).symm := by
    ext v; rw [chartFinsler_apply]; dsimp only [Function.comp_apply]
    have hsymm : triv.symm x v = (triv.continuousLinearEquivAt ℝ x hx).symm v := rfl
    generalize hz : (extChartAt (𝓡 n) α).symm (extChartAt (𝓡 n) α x) = z
    obtain rfl : z = x := hz.symm.trans ((extChartAt (𝓡 n) α).left_inv hxe)
    exact congrArg (F z) hsymm
  have hchart : IsMinkowskiNorm (F x ∘ (triv.continuousLinearEquivAt ℝ x hx).symm) := by
    rw [← hfun, isMinkowskiNorm_chartFinsler_iff F α ((extChartAt (𝓡 n) α).map_source hxe),
      (extChartAt (𝓡 n) α).left_inv hxe]; exact hFx
  have hclm : (triv.continuousLinearEquivAt ℝ x hx).symm.toContinuousLinearMap =
      triv.symmL ℝ x := by ext v; exact (triv.symmL_apply (R := ℝ) hx v).symm
  rw [hfun, ← hclm]
  exact finslerCoMetric_eq_dualNorm_of_equiv (triv.continuousLinearEquivAt ℝ x hx) hchart ξ

/-- The Finsler co-metric is nonnegative on every covector. -/
theorem finslerCoMetric_nonneg {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} {x : M}
    (hFx : IsTangentMinkowskiNorm (F x)) (ξ : TangentSpace (𝓡 n) x →L[ℝ] ℝ) :
    0 ≤ finslerCoMetric F x ξ := by
  rw [finslerCoMetric_eq_dualNorm hFx]; exact IsMinkowskiNorm.dualNorm_nonneg hFx _

/-- The Finsler co-metric is strictly positive on every nonzero covector. -/
theorem finslerCoMetric_pos_of_ne_zero {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} {x : M}
    (hFx : IsTangentMinkowskiNorm (F x)) {ξ : TangentSpace (𝓡 n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
    0 < finslerCoMetric F x ξ := by
  rw [finslerCoMetric_eq_dualNorm hFx]
  refine IsMinkowskiNorm.dualNorm_pos_of_ne_zero hFx fun hw ↦ hξ ?_
  have hcomp := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.map_eq_zero_iff.mp hw
  ext y; simpa using DFunLike.congr_fun hcomp (tangentSpaceCastModel (𝓡 n) x y)

/-- The Finsler co-metric vanishes if and only if the covector is zero. -/
theorem finslerCoMetric_eq_zero_iff {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} {x : M}
    (hFx : IsTangentMinkowskiNorm (F x)) {ξ : TangentSpace (𝓡 n) x →L[ℝ] ℝ} :
    finslerCoMetric F x ξ = 0 ↔ ξ = 0 :=
  ⟨fun h0 ↦ by_contra fun hne ↦ (finslerCoMetric_pos_of_ne_zero hFx hne).ne' h0,
    fun h ↦ h ▸ finslerCoMetric_zero F x⟩

/-- Nonnegative `1`-homogeneity of the Finsler co-metric (`0 ≤ t`). -/
theorem finslerCoMetric_smul_nonneg {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} {x : M}
    (hFx : IsTangentMinkowskiNorm (F x)) {t : ℝ} (ht : 0 ≤ t)
    (ξ : TangentSpace (𝓡 n) x →L[ℝ] ℝ) :
    finslerCoMetric F x (t • ξ) = t * finslerCoMetric F x ξ := by
  rw [finslerCoMetric_eq_dualNorm hFx, finslerCoMetric_eq_dualNorm hFx]
  have hsmul : (t • ξ).comp (tangentSpaceCastModel (𝓡 n) x).symm.toContinuousLinearMap =
      t • (ξ.comp (tangentSpaceCastModel (𝓡 n) x).symm.toContinuousLinearMap) := rfl
  rw [hsmul, map_smul]; exact IsMinkowskiNorm.dualNorm_smul_nonneg hFx ht _

/-- Triangle inequality (subadditivity) for the Finsler co-metric. -/
theorem finslerCoMetric_add_le {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} {x : M}
    (hFx : IsTangentMinkowskiNorm (F x)) (ξ η : TangentSpace (𝓡 n) x →L[ℝ] ℝ) :
    finslerCoMetric F x (ξ + η) ≤ finslerCoMetric F x ξ + finslerCoMetric F x η := by
  rw [finslerCoMetric_eq_dualNorm hFx, finslerCoMetric_eq_dualNorm hFx,
    finslerCoMetric_eq_dualNorm hFx]
  have hadd : (ξ + η).comp (tangentSpaceCastModel (𝓡 n) x).symm.toContinuousLinearMap =
      ξ.comp (tangentSpaceCastModel (𝓡 n) x).symm.toContinuousLinearMap +
        η.comp (tangentSpaceCastModel (𝓡 n) x).symm.toContinuousLinearMap := rfl
  rw [hadd, map_add]; exact IsMinkowskiNorm.dualNorm_add_le hFx _ _

/-- **Finsler Cauchy--Schwarz Inequality on Tangent Fibers.** -/
theorem apply_le_finslerCoMetric_mul {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} {x : M}
    (hFx : IsTangentMinkowskiNorm (F x)) (ξ : TangentSpace (𝓡 n) x →L[ℝ] ℝ)
    (y : TangentSpace (𝓡 n) x) : ξ y ≤ finslerCoMetric F x ξ * F x y := by
  let e := tangentSpaceCastModel (𝓡 n) x
  let w := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
    (ξ.comp e.symm.toContinuousLinearMap)
  have hinner : ⟪w, e y⟫ = ξ y := by
    change (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) w) (e y) = ξ y; simp [w]
  rw [finslerCoMetric_eq_dualNorm hFx, ← hinner]
  exact IsMinkowskiNorm.inner_le_dualNorm_mul hFx w (e y)
end CoMetric

/-! ### 3. Curve Length and Induced Asymmetric Finsler Distance -/

section CurveLengthDefs
variable (n : ℕ) {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
/-- Forward extended Finsler length of a curve `γ : ℝ → M` over `[a, b]`. -/
noncomputable def finslerCurveELength (F : Π x : M, TangentSpace (𝓡 n) x → ℝ)
    (γ : ℝ → M) (a b : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Set.Icc a b, ENNReal.ofReal (F (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1))

/-- Asymmetric extended Finsler distance from `x₁` to `x₂` over `C^1` curves on `[0, 1]`. -/
noncomputable def finslerEDist (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) (x₁ x₂ : M) : ℝ≥0∞ :=
  ⨅ (γ : ℝ → M) (_ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) 1 γ (Set.Icc 0 1))
    (_ : γ 0 = x₁) (_ : γ 1 = x₂), finslerCurveELength n F γ 0 1

/-- Real-valued asymmetric Finsler distance `(finslerEDist n F x₁ x₂).toReal`. -/
noncomputable def finslerDist (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) (x₁ x₂ : M) : ℝ :=
  (finslerEDist n F x₁ x₂).toReal
end CurveLengthDefs

section CurveLengthBasic
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
theorem finslerCurveELength_def (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) (γ : ℝ → M) (a b : ℝ) :
    finslerCurveELength n F γ a b =
      ∫⁻ t in Set.Icc a b, ENNReal.ofReal (F (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1)) := by rfl

theorem finslerEDist_def (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) (x₁ x₂ : M) :
    finslerEDist n F x₁ x₂ = ⨅ (γ : ℝ → M) (_ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) 1 γ (Set.Icc 0 1))
      (_ : γ 0 = x₁) (_ : γ 1 = x₂), finslerCurveELength n F γ 0 1 := by rfl

theorem finslerDist_def (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) (x₁ x₂ : M) :
    finslerDist n F x₁ x₂ = (finslerEDist n F x₁ x₂).toReal := by rfl

/-- `finslerDist` is everywhere nonnegative. -/
theorem finslerDist_nonneg (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) (x₁ x₂ : M) :
    0 ≤ finslerDist n F x₁ x₂ := by exact ENNReal.toReal_nonneg

@[simp] theorem finslerCurveELength_self (F : Π x : M, TangentSpace (𝓡 n) x → ℝ)
    (γ : ℝ → M) (a : ℝ) : finslerCurveELength n F γ a a = 0 := by simp [finslerCurveELength_def]

/-- `finslerEDist` is bounded above by the forward length of any `C^1` curve from `x₁` to `x₂`. -/
theorem finslerEDist_le_finslerCurveELength {F : Π x : M, TangentSpace (𝓡 n) x → ℝ}
    {γ : ℝ → M} {x₁ x₂ : M} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) 1 γ (Set.Icc 0 1))
    (h0 : γ 0 = x₁) (h1 : γ 1 = x₂) :
    finslerEDist n F x₁ x₂ ≤ finslerCurveELength n F γ 0 1 := by
  rw [finslerEDist_def]; exact iInf₂_le_of_le γ hγ (iInf₂_le h0 h1)

private theorem finslerCurveELength_eq_Ioo (F : Π x : M, TangentSpace (𝓡 n) x → ℝ)
    (γ : ℝ → M) (a b : ℝ) : finslerCurveELength n F γ a b =
      ∫⁻ t in Set.Ioo a b, ENNReal.ofReal (F (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1)) := by
  rw [finslerCurveELength_def, restrict_Ioo_eq_restrict_Icc]

private theorem finslerCurveELength_eq_mfderivWithin_Icc
    (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) (γ : ℝ → M) (a b : ℝ) :
    finslerCurveELength n F γ a b = ∫⁻ t in Set.Icc a b,
      ENNReal.ofReal (F (γ t) (mfderivWithin 𝓘(ℝ, ℝ) (𝓡 n) γ (Set.Icc a b) t 1)) := by
  rw [finslerCurveELength_eq_Ioo, ← restrict_Ioo_eq_restrict_Icc]
  exact setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
    rw [mfderivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]

private theorem finslerCurveELength_congr_Ioo {F : Π x : M, TangentSpace (𝓡 n) x → ℝ}
    {γ γ' : ℝ → M} {a b : ℝ} (h : EqOn γ γ' (Set.Ioo a b)) :
    finslerCurveELength n F γ a b = finslerCurveELength n F γ' a b := by
  rw [finslerCurveELength_eq_Ioo, finslerCurveELength_eq_Ioo]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have hev : γ =ᶠ[𝓝 t] γ' := Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun _ hs ↦ h hs
  rw [Filter.EventuallyEq.mfderiv_eq hev, ContinuousLinearMap.comp_apply]
  set v := mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ' t 1; clear_value v
  generalize hx : γ t = x, hy : γ' t = y at *
  obtain rfl : x = y := hx.symm.trans ((h ht).trans hy); rfl

/-- Additivity of `finslerCurveELength` over adjacent intervals `[a, b]` and `[b, c]`. -/
theorem finslerCurveELength_add (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) (γ : ℝ → M)
    {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    finslerCurveELength n F γ a b + finslerCurveELength n F γ b c =
      finslerCurveELength n F γ a c := by
  symm; rw [finslerCurveELength_def, ← Icc_union_Ioc_eq_Icc hab hbc,
    lintegral_union measurableSet_Ioc
      (disjoint_iff_forall_ne.mpr fun _ hu _ hv ↦ (hu.2.trans_lt hv.1).ne),
    restrict_Ioc_eq_restrict_Icc, ← finslerCurveELength_def, ← finslerCurveELength_def]

private theorem mfderivWithin_comp_Icc_apply_one {γ : ℝ → M} {f : ℝ → ℝ} {a b : ℝ} {J : Set ℝ}
    (hlt : a < b) (f_im : f '' Set.Icc a b = J) (h'f : DifferentiableOn ℝ f (Set.Icc a b))
    (hγ : MDifferentiableOn 𝓘(ℝ, ℝ) (𝓡 n) γ J) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡 n) (γ ∘ f) (Set.Icc a b) t 1 =
      derivWithin f (Set.Icc a b) t • mfderivWithin 𝓘(ℝ, ℝ) (𝓡 n) γ J (f t) 1 := by
  have hcomp : mfderivWithin 𝓘(ℝ, ℝ) (𝓡 n) (γ ∘ f) (Set.Icc a b) t =
      (mfderivWithin 𝓘(ℝ, ℝ) (𝓡 n) γ J (f t)).comp
        (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f (Set.Icc a b) t) := by
    rw [← f_im] at hγ ⊢
    exact mfderivWithin_comp t (hγ _ (mem_image_of_mem _ ht))
      (mdifferentiableWithinAt_iff_differentiableWithinAt.mpr (h'f _ ht))
      (subset_preimage_image _ _)
      (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr (uniqueDiffOn_Icc hlt _ ht))
  have hdf1 : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f (Set.Icc a b) t 1 =
      derivWithin f (Set.Icc a b) t • (1 : TangentSpace 𝓘(ℝ, ℝ) (f t)) := by
    have h1 : ∀ u : ℝ, NormedSpace.fromTangentSpace (𝕜 := ℝ) u 1 = 1 := fun _ ↦ rfl
    rw [mfderivWithin_eq_fderivWithin]; apply (NormedSpace.fromTangentSpace (f t)).injective
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, map_smul, ← fderivWithin_derivWithin, smul_eq_mul,
      h1, mul_one]
  rw [hcomp, ContinuousLinearMap.comp_apply, hdf1, map_smul]

/-- Monotone `C^1` reparameterizations preserve forward `finslerCurveELength`. -/
theorem finslerCurveELength_comp_of_monotoneOn {F : Π x : M, TangentSpace (𝓡 n) x → ℝ}
    (hF : ∀ x, IsTangentMinkowskiNorm (F x)) {γ : ℝ → M} {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : MonotoneOn f (Set.Icc a b)) (h'f : DifferentiableOn ℝ f (Set.Icc a b))
    (hγ : MDifferentiableOn 𝓘(ℝ, ℝ) (𝓡 n) γ (Set.Icc (f a) (f b))) :
    finslerCurveELength n F (γ ∘ f) a b = finslerCurveELength n F γ (f a) (f b) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  have f_im := h'f.continuousOn.image_Icc_of_monotoneOn hlt.le hf
  rw [finslerCurveELength_eq_mfderivWithin_Icc, finslerCurveELength_eq_mfderivWithin_Icc, ← f_im,
    lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Icc
      (fun t ht ↦ (h'f t ht).hasDerivWithinAt) hf]
  refine setLIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
  have hd_nn : 0 ≤ derivWithin f (Set.Icc a b) t := hf.derivWithin_nonneg
  dsimp only [Function.comp_apply]
  rw [f_im, mfderivWithin_comp_Icc_apply_one hlt f_im h'f hγ ht,
    (hF (γ (f t))).smul_nonneg hd_nn, ENNReal.ofReal_mul hd_nn]

/-- Antitone `C^1` reparameterizations swap `finslerCurveELength` with `reverseFinsler`. -/
theorem finslerCurveELength_reverseFinsler_comp_of_antitoneOn
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : ∀ x, IsTangentMinkowskiNorm (F x))
    {γ : ℝ → M} {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : AntitoneOn f (Set.Icc a b))
    (h'f : DifferentiableOn ℝ f (Set.Icc a b))
    (hγ : MDifferentiableOn 𝓘(ℝ, ℝ) (𝓡 n) γ (Set.Icc (f b) (f a))) :
    finslerCurveELength n (reverseFinsler F) (γ ∘ f) a b =
      finslerCurveELength n F γ (f b) (f a) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  have f_im := h'f.continuousOn.image_Icc_of_antitoneOn hlt.le hf
  rw [finslerCurveELength_eq_mfderivWithin_Icc, finslerCurveELength_eq_mfderivWithin_Icc, ← f_im,
    lintegral_image_eq_lintegral_deriv_mul_of_antitoneOn measurableSet_Icc
      (fun t ht ↦ (h'f t ht).hasDerivWithinAt) hf]
  refine setLIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
  have hd_nn : 0 ≤ -derivWithin f (Set.Icc a b) t := neg_nonneg.mpr hf.derivWithin_nonpos
  dsimp only [Function.comp_apply]
  rw [f_im, reverseFinsler_apply, mfderivWithin_comp_Icc_apply_one hlt f_im h'f hγ ht,
    ← neg_smul, (hF (γ (f t))).smul_nonneg hd_nn, ENNReal.ofReal_mul hd_nn]

private theorem exists_contMDiff_finslerCurveELength_eq
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : ∀ x, IsTangentMinkowskiNorm (F x))
    {γ : ℝ → M} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) 1 γ (Set.Icc 0 1)) :
    ∃ η : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) 1 η ∧ η 0 = γ 0 ∧ η 1 = γ 1 ∧
      finslerCurveELength n F η 0 1 = finslerCurveELength n F γ 0 1 ∧
      η =ᶠ[𝓝 0] (fun _ ↦ γ 0) ∧ η =ᶠ[𝓝 1] (fun _ ↦ γ 1) := by
  let f : ℝ → ℝ := fun t ↦ Real.smoothTransition (3 * t - 1)
  have hf_smooth : ContDiff ℝ (1 : ℕ∞) f := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hf_range : ∀ t, f t ∈ Set.Icc (0 : ℝ) 1 := fun _ ↦
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hf0 : f 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
  have hf1 : f 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  have hf_mono : Monotone f := Real.smoothTransition.monotone.comp fun _ _ hst ↦ by linarith
  refine ⟨γ ∘ f,
    contMDiffOn_univ.mp (hγ.comp hf_smooth.contMDiff.contMDiffOn fun t _ ↦ hf_range t),
    by simp [hf0], by simp [hf1], ?_, ?_, ?_⟩
  · simpa [hf0, hf1] using finslerCurveELength_comp_of_monotoneOn hF zero_le_one
      (hf_mono.monotoneOn _) (hf_smooth.differentiable one_ne_zero).differentiableOn
      (by simpa [hf0, hf1] using hγ.mdifferentiableOn one_ne_zero)
  · filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 1 / 3 by norm_num)] with t ht
    simp only [Function.comp_apply,
      Real.smoothTransition.zero_of_nonpos (show 3 * t - 1 ≤ 0 by linarith [mem_Iio.mp ht]), f]
  · filter_upwards [Ioi_mem_nhds (show (2 / 3 : ℝ) < 1 by norm_num)] with t ht
    simp only [Function.comp_apply,
      Real.smoothTransition.one_of_one_le (show 1 ≤ 3 * t - 1 by linarith [mem_Ioi.mp ht]), f]
end CurveLengthBasic

section FinslerDistanceManifold1
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) 1 M]
/-- The extended Finsler distance from any point to itself is zero. -/
theorem finslerEDist_self {F : Π x : M, TangentSpace (𝓡 n) x → ℝ}
    (hF : IsFinslerStructure n F) (x : M) : finslerEDist n F x x = 0 := by
  refine le_antisymm ((finslerEDist_le_finslerCurveELength contMDiffOn_const rfl rfl).trans ?_)
    bot_le
  simp [finslerCurveELength_def, (hF.1 x).map_zero]

/-- **Triangle Inequality for Asymmetric Extended Finsler Distance.** -/
theorem finslerEDist_triangle {F : Π x : M, TangentSpace (𝓡 n) x → ℝ}
    (hF : IsFinslerStructure n F) (x₁ x₂ x₃ : M) :
    finslerEDist n F x₁ x₃ ≤ finslerEDist n F x₁ x₂ + finslerEDist n F x₂ x₃ := by
  refine le_of_forall_gt fun r hr ↦ ?_
  obtain ⟨u, hu, v, hv, huv⟩ := ENNReal.exists_add_lt_of_add_lt hr
  simp only [finslerEDist_def, iInf_lt_iff, exists_prop] at hu hv
  obtain ⟨γ₁, hγ₁, hγ₁0, hγ₁1, hlen₁⟩ := hu; obtain ⟨γ₂, hγ₂, hγ₂0, hγ₂1, hlen₂⟩ := hv
  obtain ⟨α, hα, hα0, _, hαlen, _, hα1c⟩ := exists_contMDiff_finslerCurveELength_eq hF.1 hγ₁
  obtain ⟨β, hβ, _, hβ1, hβlen, hβ0c, _⟩ := exists_contMDiff_finslerCurveELength_eq hF.1 hγ₂
  let η : ℝ → M := Set.piecewise (Set.Iic (1 / 2 : ℝ)) (fun t ↦ α (2 * t)) (fun t ↦ β (2 * t - 1))
  have hf_c : (fun t : ℝ ↦ α (2 * t)) =ᶠ[𝓝 (1 / 2 : ℝ)] (fun _ ↦ x₂) :=
    (hγ₁1 ▸ hα1c).comp_tendsto
      ((by fun_prop : Continuous fun t : ℝ ↦ 2 * t).tendsto' _ _ (by norm_num))
  have hg_c : (fun t : ℝ ↦ β (2 * t - 1)) =ᶠ[𝓝 (1 / 2 : ℝ)] (fun _ ↦ x₂) :=
    (hγ₂0 ▸ hβ0c).comp_tendsto
      ((by fun_prop : Continuous fun t : ℝ ↦ 2 * t - 1).tendsto' _ _ (by norm_num))
  have hη_smooth : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) 1 η :=
    (hα.comp (contMDiff_iff_contDiff.mpr (by fun_prop))).piecewise_Iic
      (hβ.comp (contMDiff_iff_contDiff.mpr (by fun_prop))) (hf_c.trans hg_c.symm)
  have hη0 : η 0 = x₁ := by
    dsimp only [η]; rw [(Set.Iic (1 / 2 : ℝ)).piecewise_eq_of_mem _ _ (by norm_num)]
    simpa [hγ₁0] using hα0
  have hη1 : η 1 = x₃ := by
    dsimp only [η]; rw [(Set.Iic (1 / 2 : ℝ)).piecewise_eq_of_notMem _ _ (by norm_num)]
    norm_num [hβ1, hγ₂1]
  have hleft : finslerCurveELength n F η 0 (1 / 2) = finslerCurveELength n F α 0 1 := by
    rw [finslerCurveELength_congr_Ioo (γ' := fun t ↦ α (2 * t))
      fun t ht ↦ (Set.Iic _).piecewise_eq_of_mem _ _ ht.2.le]
    have hcomp := finslerCurveELength_comp_of_monotoneOn hF.1 (γ := α) (f := fun t : ℝ ↦ 2 * t)
      (a := 0) (b := 1 / 2) (by norm_num) (fun _ _ _ _ h ↦ by linarith) (by fun_prop)
      (hα.mdifferentiable one_ne_zero).mdifferentiableOn
    norm_num at hcomp; exact hcomp
  have hright : finslerCurveELength n F η (1 / 2) 1 = finslerCurveELength n F β 0 1 := by
    rw [finslerCurveELength_congr_Ioo (γ' := fun t ↦ β (2 * t - 1))
      fun t ht ↦ (Set.Iic _).piecewise_eq_of_notMem _ _ (not_le_of_gt ht.1)]
    have hcomp := finslerCurveELength_comp_of_monotoneOn hF.1 (γ := β)
      (f := fun t : ℝ ↦ 2 * t - 1) (a := 1 / 2) (b := 1) (by norm_num)
      (fun _ _ _ _ h ↦ by linarith) (by fun_prop)
      (hβ.mdifferentiable one_ne_zero).mdifferentiableOn
    norm_num at hcomp; exact hcomp
  refine (finslerEDist_le_finslerCurveELength hη_smooth.contMDiffOn hη0 hη1).trans_lt ?_
  rw [← finslerCurveELength_add F η (by norm_num) (by norm_num : (1 / 2 : ℝ) ≤ 1),
    hleft, hright, hαlen, hβlen]
  exact (ENNReal.add_lt_add hlen₁ hlen₂).trans huv

/-- Reversing the Finsler metric reverses the arguments of `finslerEDist`. -/
theorem finslerEDist_reverseFinsler {F : Π x : M, TangentSpace (𝓡 n) x → ℝ}
    (hF : IsFinslerStructure n F) (x₁ x₂ : M) :
    finslerEDist n (reverseFinsler F) x₁ x₂ = finslerEDist n F x₂ x₁ := by
  have aux : ∀ (G : Π x : M, TangentSpace (𝓡 n) x → ℝ),
      (∀ x, IsTangentMinkowskiNorm (G x)) → ∀ a b : M,
        finslerEDist n (reverseFinsler G) b a ≤ finslerEDist n G a b := by
    intro G hG a b; rw [finslerEDist_def]
    refine le_iInf₂ fun γ hγ ↦ le_iInf₂ fun h0 h1 ↦ ?_
    let rev : ℝ → ℝ := fun t ↦ 1 - t
    have hrev_cd : ContDiff ℝ (1 : ℕ∞) rev := by fun_prop
    have hγ' : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) 1 (γ ∘ rev) (Set.Icc 0 1) :=
      hγ.comp hrev_cd.contMDiff.contMDiffOn fun _ ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hlen : finslerCurveELength n (reverseFinsler G) (γ ∘ rev) 0 1 =
        finslerCurveELength n G γ 0 1 := by
      simpa [rev] using finslerCurveELength_reverseFinsler_comp_of_antitoneOn hG zero_le_one
        (fun _ _ _ _ h ↦ by linarith) (hrev_cd.differentiable one_ne_zero).differentiableOn
        (by simpa [rev] using hγ.mdifferentiableOn one_ne_zero)
    exact (finslerEDist_le_finslerCurveELength hγ' (by simp [rev, h1])
      (by simp [rev, h0])).trans_eq hlen
  refine le_antisymm (aux F hF.1 x₂ x₁) ?_
  simpa only [reverseFinsler_reverseFinsler] using
    aux (reverseFinsler F) (fun x ↦ (hF.1 x).neg) x₁ x₂

/-- The real-valued Finsler distance from any point to itself is zero. -/
theorem finslerDist_self {F : Π x : M, TangentSpace (𝓡 n) x → ℝ}
    (hF : IsFinslerStructure n F) (x : M) : finslerDist n F x x = 0 := by
  rw [finslerDist_def, finslerEDist_self hF, ENNReal.toReal_zero]

/-- Reversing the Finsler metric reverses the arguments of `finslerDist`. -/
theorem finslerDist_reverseFinsler {F : Π x : M, TangentSpace (𝓡 n) x → ℝ}
    (hF : IsFinslerStructure n F) (x₁ x₂ : M) :
    finslerDist n (reverseFinsler F) x₁ x₂ = finslerDist n F x₂ x₁ := by
  rw [finslerDist_def, finslerDist_def, finslerEDist_reverseFinsler hF]

/-- Pointwise reversibility bound `F x (-y) ≤ Λ * F x y` (`0 ≤ Λ`) transfers to `finslerDist`. -/
theorem finslerDist_symm_le_of_reversibility_bound {F : Π x : M, TangentSpace (𝓡 n) x → ℝ}
    (hF : IsFinslerStructure n F) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hrev : ∀ (x : M) (y : TangentSpace (𝓡 n) x), F x (-y) ≤ Λ * F x y) (x₁ x₂ : M) :
    finslerDist n F x₂ x₁ ≤ Λ * finslerDist n F x₁ x₂ := by
  have hbound : ∀ (G H : Π x : M, TangentSpace (𝓡 n) x → ℝ),
      (∀ x y, G x y ≤ Λ * H x y) → ∀ a b : M, finslerEDist n H a b ≠ ⊤ →
        finslerEDist n G a b ≤ ENNReal.ofReal Λ * finslerEDist n H a b := by
    intro G H hGH a b hfin
    have hmul : ∀ γ : ℝ → M, finslerCurveELength n G γ 0 1 ≤
        ENNReal.ofReal Λ * finslerCurveELength n H γ 0 1 := fun γ ↦ by
      rw [finslerCurveELength_def, finslerCurveELength_def,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' measurableSet_Icc fun _ _ ↦ ?_
      rw [← ENNReal.ofReal_mul hΛ]; exact ENNReal.ofReal_le_ofReal (hGH _ _)
    rcases hΛ.eq_or_lt with rfl | hΛ_pos
    · obtain ⟨γ, hγ, h0, h1, _⟩ : ∃ γ, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) 1 γ (Set.Icc 0 1) ∧
          γ 0 = a ∧ γ 1 = b ∧ finslerCurveELength n H γ 0 1 < ⊤ := by
        simpa only [finslerEDist_def, iInf_lt_iff, exists_prop] using lt_top_iff_ne_top.mpr hfin
      exact (finslerEDist_le_finslerCurveELength hγ h0 h1).trans (by simpa using hmul γ)
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / Λ) :=
        ENNReal.ofReal_pos.mpr (div_pos (NNReal.coe_pos.mpr hε) hΛ_pos)
      obtain ⟨γ, hγ, h0, h1, hlt⟩ : ∃ γ, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) 1 γ (Set.Icc 0 1) ∧
          γ 0 = a ∧ γ 1 = b ∧
            finslerCurveELength n H γ 0 1 < finslerEDist n H a b + ENNReal.ofReal (ε / Λ) := by
        simpa only [finslerEDist_def, iInf_lt_iff, exists_prop] using
          ENNReal.lt_add_right hfin hpos.ne'
      refine (finslerEDist_le_finslerCurveELength hγ h0 h1).trans
        ((hmul γ).trans ((mul_le_mul_right hlt.le _).trans_eq ?_))
      rw [mul_add, ← ENNReal.ofReal_mul hΛ, mul_div_cancel₀ _ hΛ_pos.ne',
        ENNReal.ofReal_coe_nnreal]
  by_cases htop : finslerEDist n F x₁ x₂ = ⊤
  · by_cases htop2 : finslerEDist n F x₂ x₁ = ⊤
    · simp [finslerDist_def, htop, htop2]
    · have hedist2 := hbound F (reverseFinsler F)
        (fun x y ↦ by simpa [reverseFinsler] using hrev x (-y)) x₁ x₂
        (by rwa [finslerEDist_reverseFinsler hF])
      rw [finslerEDist_reverseFinsler hF] at hedist2
      exact False.elim ((ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (lt_top_iff_ne_top.mpr htop2)).ne (top_unique (htop ▸ hedist2)))
  · have hedist : finslerEDist n F x₂ x₁ ≤ ENNReal.ofReal Λ * finslerEDist n F x₁ x₂ := by
      rw [← finslerEDist_reverseFinsler hF]; exact hbound (reverseFinsler F) F hrev x₁ x₂ htop
    rw [finslerDist_def, finslerDist_def]
    have hle := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top htop) hedist
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hΛ] at hle
end FinslerDistanceManifold1

section FinslerDistanceSmooth
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
private theorem exists_nhds_finslerEDist_le_chart {F : Π x : M, TangentSpace (𝓡 n) x → ℝ}
    (hF : IsFinslerStructure n F) (x₀ : M) :
    ∃ U ∈ 𝓝 x₀, IsOpen U ∧ ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ y₁ ∈ U, ∀ y₂ ∈ U,
      finslerEDist n F y₁ y₂ ≤
        ENNReal.ofReal (c₂ * ‖extChartAt (𝓡 n) x₀ y₂ - extChartAt (𝓡 n) x₀ y₁‖) := by
  let e := extChartAt (𝓡 n) x₀
  let triv := trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) x₀
  obtain ⟨r, hr, hK_sub, c₁, c₂, hc₁, hc₁₂, hbounds⟩ :=
    exists_closedBall_chartFinsler_bounds hF x₀
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂
  let U : Set M := e.source ∩ e ⁻¹' Metric.ball (e x₀) r
  have hU_open : IsOpen U := (continuousOn_extChartAt x₀).isOpen_inter_preimage
    (isOpen_extChartAt_source x₀) Metric.isOpen_ball
  refine ⟨U, hU_open.mem_nhds ⟨mem_extChartAt_source x₀, Metric.mem_ball_self hr⟩,
    hU_open, c₂, hc₂, fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
  let η := ContinuousAffineMap.lineMap (R := ℝ) (e y₁) (e y₂); let γ : ℝ → M := e.symm ∘ η
  have hη_ball : ∀ t ∈ Set.Icc (0 : ℝ) 1, η t ∈ Metric.ball (e x₀) r := fun t ht ↦ by
    have hseg : ⇑η '' Set.Icc (0 : ℝ) 1 ⊆ Metric.ball (e x₀) r := by
      rw [ContinuousAffineMap.coe_lineMap_eq, ← segment_eq_image_lineMap]
      exact (convex_ball _ _).segment_subset hy₁.2 hy₂.2
    exact hseg (mem_image_of_mem _ ht)
  have hη_tgt : MapsTo η (Set.Icc 0 1) e.target :=
    fun t ht ↦ hK_sub (Metric.ball_subset_closedBall (hη_ball t ht))
  have hη_smooth : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) 1 η := contMDiff_iff_contDiff.mpr η.contDiff
  have hγ_smooth : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) 1 γ (Set.Icc 0 1) :=
    (contMDiffOn_extChartAt_symm x₀).comp hη_smooth.contMDiffOn hη_tgt
  have hγ0 : γ 0 = y₁ := by simp [γ, η, ContinuousAffineMap.coe_lineMap_eq, e.left_inv hy₁.1]
  have hγ1 : γ 1 = y₂ := by simp [γ, η, ContinuousAffineMap.coe_lineMap_eq, e.left_inv hy₂.1]
  refine (finslerEDist_le_finslerCurveELength hγ_smooth hγ0 hγ1).trans ?_
  rw [finslerCurveELength_eq_Ioo]
  have hle_const : ∫⁻ t in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (F (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1)) ≤
      ∫⁻ _ in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (c₂ * ‖e y₂ - e y₁‖) := by
    refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ENNReal.ofReal_le_ofReal ?_
    have ht_cc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    have hηt_tgt : η t ∈ e.target := hη_tgt ht_cc
    have hγt_chart : γ t ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x₀).source := by
      have hsrc : γ t ∈ e.source := e.map_target hηt_tgt; rwa [extChartAt_source] at hsrc
    have hmd_symm : MDifferentiableAt (𝓡 n) (𝓡 n) e.symm (η t) :=
      ((contMDiffOn_extChartAt_symm x₀).contMDiffAt
        ((isOpen_extChartAt_target x₀).mem_nhds hηt_tgt)).mdifferentiableAt one_ne_zero
    have hcomp_mf : mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1 = mfderiv (𝓡 n) (𝓡 n) e.symm (η t)
        ((NormedSpace.fromTangentSpace (η t)).symm (e y₂ - e y₁)) := by
      have h1 := mfderiv_comp t hmd_symm (hη_smooth.mdifferentiable one_ne_zero t)
      have h2 : mfderiv 𝓘(ℝ, ℝ) (𝓡 n) η t 1 =
          (NormedSpace.fromTangentSpace (η t)).symm (e y₂ - e y₁) := by
        have h1' : NormedSpace.fromTangentSpace (𝕜 := ℝ) t 1 = 1 := rfl
        rw [mfderiv_eq_fderiv]
        apply (NormedSpace.fromTangentSpace (η t)).injective; simp [η, h1']
      simpa [γ, h2] using DFunLike.congr_fun h1 1
    have hsymmL : triv.symm (γ t) (e y₂ - e y₁) = mfderiv (𝓡 n) (𝓡 n) e.symm (η t)
        ((NormedSpace.fromTangentSpace (η t)).symm (e y₂ - e y₁)) := by
      rw [← triv.symmL_apply (R := ℝ) hγt_chart, TangentBundle.symmL_trivializationAt hγt_chart,
        (𝓡 n).range_eq_univ, mfderivWithin_univ]; dsimp only [e]
      rw [show extChartAt (𝓡 n) x₀ (γ t) = η t from e.right_inv hηt_tgt]; rfl
    have hF_eq : F (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) =
        chartFinsler n F x₀ (η t) (e y₂ - e y₁) := by rw [hcomp_mf, ← hsymmL]; rfl
    rw [hF_eq]
    exact (hbounds (η t) (Metric.ball_subset_closedBall (hη_ball t ht_cc)) (e y₂ - e y₁)).2
  refine hle_const.trans ?_; rw [setLIntegral_const, Real.volume_Ioo]; simp [e]

private theorem eventually_finslerEDist_right_lt {F : Π x : M, TangentSpace (𝓡 n) x → ℝ}
    (hF : IsFinslerStructure n F) (x₀ : M) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x₀, finslerEDist n F x₀ y < ε := by
  obtain ⟨U, hU, _, c₂, hc₂, hbound⟩ := exists_nhds_finslerEDist_le_chart hF x₀
  obtain ⟨δ, hδ, hδ_lt⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ < ε := by
    rcases eq_or_ne ε ⊤ with rfl | hne
    · exact ⟨1, zero_lt_one, ENNReal.ofReal_lt_top⟩
    · have hpos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hne
      refine ⟨ε.toReal / 2, half_pos hpos, ?_⟩
      conv_rhs => rw [← ENNReal.ofReal_toReal hne]
      exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr (half_lt_self hpos)
  filter_upwards [hU, (continuousAt_extChartAt (I := 𝓡 n) x₀).preimage_mem_nhds
      (Metric.ball_mem_nhds _ (div_pos hδ hc₂))] with y hyU hyB
  refine (hbound x₀ (mem_of_mem_nhds hU) y hyU).trans_lt ?_
  have hn : ‖extChartAt (𝓡 n) x₀ y - extChartAt (𝓡 n) x₀ x₀‖ < δ / c₂ := by
    simpa [Metric.mem_ball, dist_eq_norm] using hyB
  exact ((ENNReal.ofReal_lt_ofReal_iff hδ).mpr ((lt_div_iff₀' hc₂).mp hn)).trans hδ_lt

private theorem eventually_finslerEDist_left_lt {F : Π x : M, TangentSpace (𝓡 n) x → ℝ}
    (hF : IsFinslerStructure n F) (x₀ : M) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x₀, finslerEDist n F y x₀ < ε := by
  simpa only [finslerEDist_reverseFinsler hF] using
    eventually_finslerEDist_right_lt hF.reverse x₀ hε

/-- On a preconnected smooth Finsler manifold, `finslerEDist n F x₁ x₂ < ⊤` for all `x₁, x₂`. -/
theorem finslerEDist_lt_top [PreconnectedSpace M] {F : Π x : M, TangentSpace (𝓡 n) x → ℝ}
    (hF : IsFinslerStructure n F) (x₁ x₂ : M) : finslerEDist n F x₁ x₂ < ⊤ := by
  have hopen : IsOpen {y : M | finslerEDist n F x₁ y < ⊤} := by
    rw [isOpen_iff_mem_nhds]; intro y hy
    filter_upwards [eventually_finslerEDist_right_lt hF y zero_lt_one] with z hz
    exact (finslerEDist_triangle hF x₁ y z).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hy, hz.trans_le le_top⟩)
  have hclosed : IsClosed {y : M | finslerEDist n F x₁ y < ⊤} := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]; intro y hy
    filter_upwards [eventually_finslerEDist_left_lt hF y zero_lt_one] with z hz hz'
    exact hy ((finslerEDist_triangle hF x₁ z y).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hz', hz.trans_le le_top⟩))
  exact isPreconnected_univ.subset_isClopen ⟨hclosed, hopen⟩
    ⟨x₁, mem_univ x₁, by simp [finslerEDist_self hF]⟩ (mem_univ x₂)

/-- On a preconnected smooth Finsler manifold, `finslerEDist` is never `⊤`. -/
theorem finslerEDist_ne_top [PreconnectedSpace M] {F : Π x : M, TangentSpace (𝓡 n) x → ℝ}
    (hF : IsFinslerStructure n F) (x₁ x₂ : M) : finslerEDist n F x₁ x₂ ≠ ⊤ :=
  (finslerEDist_lt_top hF x₁ x₂).ne

/-- **Non-Degeneracy of Extended Finsler Distance** on a Hausdorff smooth manifold. -/
theorem finslerEDist_eq_zero_iff [T2Space M] {F : Π x : M, TangentSpace (𝓡 n) x → ℝ}
    (hF : IsFinslerStructure n F) {x₁ x₂ : M} : finslerEDist n F x₁ x₂ = 0 ↔ x₁ = x₂ := by
  refine ⟨fun h0 ↦ by_contra fun hne ↦ ?_, fun h ↦ h ▸ finslerEDist_self hF x₁⟩
  let e := extChartAt (𝓡 n) x₁
  let triv := trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) x₁
  have hopen_src : IsOpen (e.source \ {x₂}) :=
    (isOpen_extChartAt_source x₁).sdiff isClosed_singleton
  have hx₁_mem : x₁ ∈ e.source \ {x₂} := ⟨mem_extChartAt_source x₁, hne⟩
  have hV_nhds : e.target ∩ e.symm ⁻¹' (e.source \ {x₂}) ∈ 𝓝 (e x₁) :=
    Filter.inter_mem ((isOpen_extChartAt_target x₁).mem_nhds (mem_extChartAt_target x₁))
      ((continuousAt_extChartAt_symm x₁).preimage_mem_nhds
        (hopen_src.mem_nhds (by simpa [e.left_inv (mem_extChartAt_source x₁)] using hx₁_mem)))
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.mem_nhds_iff.mp hV_nhds
  set r := r₀ / 2; have hr : 0 < r := half_pos hr₀
  let K := Metric.closedBall (e x₁) r
  have hKV : K ⊆ e.target ∩ e.symm ⁻¹' (e.source \ {x₂}) :=
    (Metric.closedBall_subset_ball (half_lt_self hr₀)).trans hr₀_sub
  have hKt : K ⊆ e.target := fun _ hu ↦ (hKV hu).1
  obtain ⟨c₁, _, hc₁, _, hbounds⟩ :=
    hF.exists_chartFinsler_norm_bounds_of_isCompact x₁ (isCompact_closedBall _ _) hKt
  let W : Set M := e.symm '' K
  have hW_closed : IsClosed W := ((isCompact_closedBall (e x₁) r).image_of_continuousOn
    ((continuousOn_extChartAt_symm x₁).mono hKt)).isClosed
  have hx₂_not_W : x₂ ∉ W := by rintro ⟨u, huK, rfl⟩; exact (hKV huK).2.2 rfl
  have hlt : finslerEDist n F x₁ x₂ < ENNReal.ofReal (c₁ * r) :=
    h0 ▸ ENNReal.ofReal_pos.mpr (mul_pos hc₁ hr)
  simp only [finslerEDist_def, iInf_lt_iff, exists_prop] at hlt
  obtain ⟨γ₀, hγ₀, hγ₀0, hγ₀1, hlen₀⟩ := hlt
  obtain ⟨γ, hγ, hγ0, hγ1, hlen, -, -⟩ := exists_contMDiff_finslerCurveELength_eq hF.1 hγ₀
  rw [← hlen] at hlen₀; rw [hγ₀0] at hγ0; rw [hγ₀1] at hγ1
  let A : Set ℝ := γ ⁻¹' W
  have h0A : (0 : ℝ) ∈ A := ⟨e x₁, Metric.mem_closedBall_self hr.le,
    (e.left_inv (mem_extChartAt_source x₁)).trans hγ0.symm⟩
  have hA_closed : IsClosed (A ∩ Set.Icc 0 1) :=
    (hW_closed.preimage hγ.continuous).inter isClosed_Icc
  have hsub : Set.Icc (0 : ℝ) 1 ⊆ A := by
    refine hA_closed.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset h0A ?_
    rintro t₁ ⟨ht₁0, ht₁1⟩ ht₁_sub
    let W_open : Set M := e.source ∩ e ⁻¹' Metric.ball (e x₁) r
    have hWo_open : IsOpen W_open := (continuousOn_extChartAt x₁).isOpen_inter_preimage
      (isOpen_extChartAt_source x₁) Metric.isOpen_ball
    have hWo_sub : W_open ⊆ W :=
      fun z hz ↦ ⟨e z, Metric.ball_subset_closedBall hz.2, e.left_inv hz.1⟩
    suffices hmem_open : γ t₁ ∈ W_open from
      hγ.continuous.continuousWithinAt <| mem_of_superset (hWo_open.mem_nhds hmem_open) hWo_sub
    have hW_src : W ⊆ e.source := by rintro _ ⟨u, huK, rfl⟩; exact e.map_target (hKt huK)
    refine ⟨hW_src (ht₁_sub ⟨ht₁0, le_rfl⟩), ?_⟩
    rw [mem_preimage, Metric.mem_ball, dist_eq_norm]
    rcases ht₁0.eq_or_lt with rfl | _
    · simpa [hγ0] using hr
    let γ' : ℝ → EuclideanSpace ℝ (Fin n) := e ∘ γ
    have hγ'_cd : ContDiffOn ℝ 1 γ' (Set.Icc 0 t₁) := by
      rw [← contMDiffOn_iff_contDiffOn]
      refine contMDiffOn_extChartAt.comp hγ.contMDiffOn fun t' ht' ↦ ?_
      have hs : γ t' ∈ e.source := hW_src (ht₁_sub ht'); rwa [extChartAt_source] at hs
    have henorm_le := eNorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc hγ'_cd ht₁0
    have hmul_le : ENNReal.ofReal c₁ *
          ∫⁻ t' in Set.Icc 0 t₁, ‖derivWithin γ' (Set.Icc 0 t₁) t'‖ₑ ≤
        finslerCurveELength n F γ 0 t₁ := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← restrict_Ioo_eq_restrict_Icc, finslerCurveELength_eq_Ioo]
      refine setLIntegral_mono' measurableSet_Ioo fun t' ht' ↦ ?_
      obtain ⟨u', hu'K, hu'_eq⟩ := ht₁_sub ⟨ht'.1.le, ht'.2.le⟩
      have hγt'_src : γ t' ∈ e.source := hu'_eq ▸ e.map_target (hKt hu'K)
      have hγt'_chart : γ t' ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x₁).source := by
        rwa [extChartAt_source] at hγt'_src
      have hderiv_eq : derivWithin γ' (Set.Icc 0 t₁) t' =
          (triv ⟨γ t', mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t' 1⟩).2 := by
        rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht'.1 ht'.2), ← fderiv_apply_one_eq_deriv]
        have hmf : NormedSpace.fromTangentSpace (γ' t') (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ' t' 1) =
            fderiv ℝ γ' t' 1 := by
          have h1' : NormedSpace.fromTangentSpace (𝕜 := ℝ) t' 1 = 1 := rfl
          rw [mfderiv_eq_fderiv]; simp [h1']
        rw [← hmf]
        have hcomp_mf := mfderiv_comp t' (mdifferentiableAt_extChartAt hγt'_chart)
          (hγ.mdifferentiable one_ne_zero t')
        have htriv_mf : (triv ⟨γ t', mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t' 1⟩).2 =
            mfderiv (𝓡 n) (𝓡 n) e (γ t') (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t' 1) := by
          have h := triv.continuousLinearMapAt_apply_of_mem (R := ℝ) hγt'_chart
            (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t' 1)
          rw [TangentBundle.continuousLinearMapAt_trivializationAt hγt'_chart] at h; exact h.symm
        rw [htriv_mf]; exact DFunLike.congr_fun hcomp_mf 1
      have hγ't'_K : γ' t' ∈ K := by simpa [γ', ← hu'_eq, e.right_inv (hKt hu'K)] using hu'K
      rw [← ofReal_norm, ← ENNReal.ofReal_mul hc₁.le,
        ← chartFinsler_extChartAt_apply F hγt'_chart _, ← hderiv_eq]
      exact ENNReal.ofReal_le_ofReal (hbounds (γ' t') hγ't'_K _).1
    have htotal : ENNReal.ofReal (c₁ * ‖γ' t₁ - γ' 0‖) < ENNReal.ofReal (c₁ * r) := by
      rw [ENNReal.ofReal_mul hc₁.le, ofReal_norm]
      refine (mul_le_mul_right henorm_le _).trans_lt (hmul_le.trans_lt ?_)
      rw [finslerCurveELength_def]; rw [finslerCurveELength_def] at hlen₀
      exact (lintegral_mono_set (Set.Icc_subset_Icc le_rfl ht₁1.le)).trans_lt hlen₀
    have hn_lt : ‖γ' t₁ - γ' 0‖ < r :=
      lt_of_mul_lt_mul_left ((ENNReal.ofReal_lt_ofReal_iff (mul_pos hc₁ hr)).mp htotal) hc₁.le
    simpa [γ', hγ0] using hn_lt
  exact hx₂_not_W (hγ1 ▸ hsub ⟨zero_le_one, le_rfl⟩)

/-- On a preconnected Hausdorff smooth manifold, `finslerDist n F x₁ x₂ = 0 ↔ x₁ = x₂`. -/
theorem finslerDist_eq_zero_iff [T2Space M] [PreconnectedSpace M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F) {x₁ x₂ : M} :
    finslerDist n F x₁ x₂ = 0 ↔ x₁ = x₂ := by
  rw [finslerDist_def, ENNReal.toReal_eq_zero_iff, or_iff_left (finslerEDist_ne_top hF x₁ x₂),
    finslerEDist_eq_zero_iff hF]

/-- **Triangle Inequality for Real-Valued Asymmetric Finsler Distance.** -/
theorem finslerDist_triangle [PreconnectedSpace M] {F : Π x : M, TangentSpace (𝓡 n) x → ℝ}
    (hF : IsFinslerStructure n F) (x₁ x₂ x₃ : M) :
    finslerDist n F x₁ x₃ ≤ finslerDist n F x₁ x₂ + finslerDist n F x₂ x₃ := by
  rw [finslerDist_def, finslerDist_def, finslerDist_def,
    ← ENNReal.toReal_add (finslerEDist_ne_top hF x₁ x₂) (finslerEDist_ne_top hF x₂ x₃)]
  exact ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨finslerEDist_ne_top hF x₁ x₂, finslerEDist_ne_top hF x₂ x₃⟩)
    (finslerEDist_triangle hF x₁ x₂ x₃)

/-- Joint continuity of `(x₁, x₂) ↦ finslerDist n F x₁ x₂` on a preconnected smooth manifold. -/
theorem continuous_finslerDist [PreconnectedSpace M] {F : Π x : M, TangentSpace (𝓡 n) x → ℝ}
    (hF : IsFinslerStructure n F) :
    Continuous (fun p : M × M ↦ finslerDist n F p.1 p.2) := by
  rw [continuous_iff_continuousAt]; rintro ⟨x₁, x₂⟩
  rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  have hε2 : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.mpr (half_pos hε)
  have hev1 := Filter.inter_mem (eventually_finslerEDist_right_lt hF x₁ hε2)
    (eventually_finslerEDist_left_lt hF x₁ hε2)
  have hev2 := Filter.inter_mem (eventually_finslerEDist_right_lt hF x₂ hε2)
    (eventually_finslerEDist_left_lt hF x₂ hε2)
  filter_upwards [prod_mem_nhds hev1 hev2] with ⟨y₁, y₂⟩ ⟨⟨hx₁y₁, hy₁x₁⟩, ⟨hx₂y₂, hy₂x₂⟩⟩
  have toReal_lt : ∀ {a b : M}, finslerEDist n F a b < ENNReal.ofReal (ε / 2) →
      finslerDist n F a b < ε / 2 := fun h ↦ by
    rw [finslerDist_def]
    exact ((ENNReal.toReal_lt_toReal (finslerEDist_ne_top hF _ _) ENNReal.ofReal_ne_top).mpr
      h).trans_eq (ENNReal.toReal_ofReal (half_pos hε).le)
  have h1 := toReal_lt hx₁y₁; have h2 := toReal_lt hy₁x₁
  have h3 := toReal_lt hx₂y₂; have h4 := toReal_lt hy₂x₂
  have ht1 := finslerDist_triangle hF y₁ x₁ y₂; have ht2 := finslerDist_triangle hF x₁ x₂ y₂
  have ht3 := finslerDist_triangle hF x₁ y₁ x₂; have ht4 := finslerDist_triangle hF y₁ y₂ x₂
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- **Compact Distance Reversibility Bound.** -/
theorem exists_finslerDist_reversibility_bound [CompactSpace M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F) :
    ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ x₁ x₂ : M, finslerDist n F x₂ x₁ ≤ Λ * finslerDist n F x₁ x₂ := by
  obtain ⟨Λ, hΛ1, hrev⟩ := hF.exists_reversibility_bound
  exact ⟨Λ, hΛ1, finslerDist_symm_le_of_reversibility_bound hF (zero_le_one.trans hΛ1) hrev⟩
end FinslerDistanceSmooth

/-! ### 4. Forward/Backward Balls, Thickenings, and Minkowski Exterior Boundary Content -/

section BallsAndThickeningsDefs
variable (n : ℕ) {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
/-- Forward Finsler open ball `{z : M | finslerDist n F x z < r}` centered at `x`. -/
def finslerForwardBall (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) (x : M) (r : ℝ) : Set M :=
  {z : M | finslerDist n F x z < r}

/-- Backward Finsler open ball `{z : M | finslerDist n F z x < r}` centered at `x`. -/
def finslerBackwardBall (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) (x : M) (r : ℝ) : Set M :=
  {z : M | finslerDist n F z x < r}

/-- Forward `r`-thickening `{x | ⨅ z ∈ A, ofReal (finslerDist n F z x) < ofReal r}` of `A`. -/
def finslerForwardThickening (F : Π x : M, TangentSpace (𝓡 n) x → ℝ)
    (A : Set M) (r : ℝ) : Set M :=
  {x : M | ⨅ z ∈ A, ENNReal.ofReal (finslerDist n F z x) < ENNReal.ofReal r}

/-- Backward `r`-thickening `{x | ⨅ z ∈ A, ofReal (finslerDist n F x z) < ofReal r}` of `A`. -/
def finslerBackwardThickening (F : Π x : M, TangentSpace (𝓡 n) x → ℝ)
    (A : Set M) (r : ℝ) : Set M :=
  {x : M | ⨅ z ∈ A, ENNReal.ofReal (finslerDist n F x z) < ENNReal.ofReal r}

/-- Forward exterior Minkowski boundary content `liminf_{ε → 0⁺} (𝔪(E_ε⁺) - 𝔪(E)) / ε`. -/
noncomputable def finslerForwardMinkowskiContent [MeasurableSpace M]
    (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) (𝔪 : MeasureTheory.Measure M) (E : Set M) : ℝ≥0∞ :=
  Filter.liminf
    (fun ε : ℝ ↦ (𝔪 (finslerForwardThickening n F E ε) - 𝔪 E) / ENNReal.ofReal ε) (𝓝[>] 0)

/-- Backward exterior Minkowski boundary content `liminf_{ε → 0⁺} (𝔪(E_ε⁻) - 𝔪(E)) / ε`. -/
noncomputable def finslerBackwardMinkowskiContent [MeasurableSpace M]
    (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) (𝔪 : MeasureTheory.Measure M) (E : Set M) : ℝ≥0∞ :=
  Filter.liminf
    (fun ε : ℝ ↦ (𝔪 (finslerBackwardThickening n F E ε) - 𝔪 E) / ENNReal.ofReal ε) (𝓝[>] 0)
end BallsAndThickeningsDefs

section BallsAndThickenings
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
theorem finslerForwardBall_def (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) (x : M) (r : ℝ) :
    finslerForwardBall n F x r = {z : M | finslerDist n F x z < r} := by rfl

@[simp, grind =] theorem mem_finslerForwardBall {F : Π x : M, TangentSpace (𝓡 n) x → ℝ}
    {x z : M} {r : ℝ} : z ∈ finslerForwardBall n F x r ↔ finslerDist n F x z < r := by rfl

theorem finslerBackwardBall_def (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) (x : M) (r : ℝ) :
    finslerBackwardBall n F x r = {z : M | finslerDist n F z x < r} := by rfl

@[simp, grind =] theorem mem_finslerBackwardBall {F : Π x : M, TangentSpace (𝓡 n) x → ℝ}
    {x z : M} {r : ℝ} : z ∈ finslerBackwardBall n F x r ↔ finslerDist n F z x < r := by rfl

theorem finslerForwardThickening_def (F : Π x : M, TangentSpace (𝓡 n) x → ℝ)
    (A : Set M) (r : ℝ) : finslerForwardThickening n F A r =
      {x : M | ⨅ z ∈ A, ENNReal.ofReal (finslerDist n F z x) < ENNReal.ofReal r} := by rfl

theorem finslerBackwardThickening_def (F : Π x : M, TangentSpace (𝓡 n) x → ℝ)
    (A : Set M) (r : ℝ) : finslerBackwardThickening n F A r =
      {x : M | ⨅ z ∈ A, ENNReal.ofReal (finslerDist n F x z) < ENNReal.ofReal r} := by rfl

private theorem infi_ofReal_lt_iff {α : Type*} {A : Set α} {f : α → ℝ} (hf : ∀ z, 0 ≤ f z)
    {r : ℝ} : ⨅ z ∈ A, ENNReal.ofReal (f z) < ENNReal.ofReal r ↔ ∃ z ∈ A, f z < r := by
  rcases le_or_gt r 0 with hr | hr
  · rw [ENNReal.ofReal_of_nonpos hr]
    exact ⟨fun h ↦ False.elim (not_lt_zero h),
      fun ⟨z, _, hz⟩ ↦ False.elim ((hf z).not_gt (hz.trans_le hr))⟩
  · simp [iInf_lt_iff, ENNReal.ofReal_lt_ofReal_iff hr]

/-- Membership in `finslerForwardThickening n F A r` iff some `z ∈ A` has `d_F(z, x) < r`. -/
@[simp, grind =] theorem mem_finslerForwardThickening_iff {F : Π x : M, TangentSpace (𝓡 n) x → ℝ}
    {A : Set M} {r : ℝ} {x : M} :
    x ∈ finslerForwardThickening n F A r ↔ ∃ z ∈ A, finslerDist n F z x < r := by
  exact infi_ofReal_lt_iff fun z ↦ finslerDist_nonneg F z x

/-- Membership in `finslerBackwardThickening n F A r` iff some `z ∈ A` has `d_F(x, z) < r`. -/
@[simp, grind =] theorem mem_finslerBackwardThickening_iff {F : Π x : M, TangentSpace (𝓡 n) x → ℝ}
    {A : Set M} {r : ℝ} {x : M} :
    x ∈ finslerBackwardThickening n F A r ↔ ∃ z ∈ A, finslerDist n F x z < r := by
  exact infi_ofReal_lt_iff fun z ↦ finslerDist_nonneg F x z

/-- Forward `r`-thickening expressed as the union of forward open `r`-balls around `A`. -/
theorem finslerForwardThickening_eq_biUnion (F : Π x : M, TangentSpace (𝓡 n) x → ℝ)
    (A : Set M) (r : ℝ) :
    finslerForwardThickening n F A r = ⋃ z ∈ A, finslerForwardBall n F z r := by ext x; simp

/-- Backward `r`-thickening expressed as the union of backward open `r`-balls around `A`. -/
theorem finslerBackwardThickening_eq_biUnion (F : Π x : M, TangentSpace (𝓡 n) x → ℝ)
    (A : Set M) (r : ℝ) :
    finslerBackwardThickening n F A r = ⋃ z ∈ A, finslerBackwardBall n F z r := by ext x; simp

/-- Every set `A` is contained in its forward `r`-thickening for `0 < r`. -/
theorem subset_finslerForwardThickening [IsManifold (𝓡 n) 1 M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    (A : Set M) {r : ℝ} (hr : 0 < r) : A ⊆ finslerForwardThickening n F A r := by
  intro x hx; exact mem_finslerForwardThickening_iff.mpr ⟨x, hx, by rwa [finslerDist_self hF]⟩

/-- Backward `r`-thickening under `F` equals forward `r`-thickening under `reverseFinsler F`. -/
theorem finslerBackwardThickening_eq_forwardThickening_reverseFinsler [IsManifold (𝓡 n) 1 M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    (A : Set M) (r : ℝ) :
    finslerBackwardThickening n F A r = finslerForwardThickening n (reverseFinsler F) A r := by
  ext x; simp [finslerDist_reverseFinsler hF]

/-- Forward Finsler balls are open on a preconnected smooth manifold. -/
theorem isOpen_finslerForwardBall [IsManifold (𝓡 n) ∞ M] [PreconnectedSpace M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F) (x : M) (r : ℝ) :
    IsOpen (finslerForwardBall n F x r) := by
  exact isOpen_Iio.preimage
    ((continuous_finslerDist hF).comp (continuous_const.prodMk continuous_id))

/-- Backward Finsler balls are open on a preconnected smooth manifold. -/
theorem isOpen_finslerBackwardBall [IsManifold (𝓡 n) ∞ M] [PreconnectedSpace M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F) (x : M) (r : ℝ) :
    IsOpen (finslerBackwardBall n F x r) := by
  exact isOpen_Iio.preimage
    ((continuous_finslerDist hF).comp (continuous_id.prodMk continuous_const))

/-- Forward Finsler thickenings are open on a preconnected smooth manifold. -/
theorem isOpen_finslerForwardThickening [IsManifold (𝓡 n) ∞ M] [PreconnectedSpace M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F) (A : Set M) (r : ℝ) :
    IsOpen (finslerForwardThickening n F A r) := by
  rw [finslerForwardThickening_eq_biUnion]
  exact isOpen_biUnion fun z _ ↦ isOpen_finslerForwardBall hF z r

/-- Backward Finsler thickenings are open on a preconnected smooth manifold. -/
theorem isOpen_finslerBackwardThickening [IsManifold (𝓡 n) ∞ M] [PreconnectedSpace M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F) (A : Set M) (r : ℝ) :
    IsOpen (finslerBackwardThickening n F A r) := by
  rw [finslerBackwardThickening_eq_biUnion]
  exact isOpen_biUnion fun z _ ↦ isOpen_finslerBackwardBall hF z r

/-- **Semigroup Inclusion for Forward Finsler Thickenings.** -/
theorem finslerForwardThickening_finslerForwardThickening_subset
    [IsManifold (𝓡 n) ∞ M] [PreconnectedSpace M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    (A : Set M) (s ε : ℝ) :
    finslerForwardThickening n F (finslerForwardThickening n F A s) ε ⊆
      finslerForwardThickening n F A (s + ε) := by
  intro x hx
  obtain ⟨y, hy, hyx⟩ := mem_finslerForwardThickening_iff.mp hx
  obtain ⟨z, hz, hzy⟩ := mem_finslerForwardThickening_iff.mp hy
  exact mem_finslerForwardThickening_iff.mpr
    ⟨z, hz, (finslerDist_triangle hF z y x).trans_lt (add_lt_add hzy hyx)⟩

theorem finslerForwardMinkowskiContent_def [MeasurableSpace M]
    (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) (𝔪 : MeasureTheory.Measure M) (E : Set M) :
    finslerForwardMinkowskiContent n F 𝔪 E = Filter.liminf
      (fun ε : ℝ ↦ (𝔪 (finslerForwardThickening n F E ε) - 𝔪 E) /
        ENNReal.ofReal ε) (𝓝[>] 0) := by rfl

theorem finslerBackwardMinkowskiContent_def [MeasurableSpace M]
    (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) (𝔪 : MeasureTheory.Measure M) (E : Set M) :
    finslerBackwardMinkowskiContent n F 𝔪 E = Filter.liminf
      (fun ε : ℝ ↦ (𝔪 (finslerBackwardThickening n F E ε) - 𝔪 E) /
        ENNReal.ofReal ε) (𝓝[>] 0) := by rfl

/-- Reversing `F` converts backward Minkowski boundary content into forward Minkowski content. -/
theorem finslerBackwardMinkowskiContent_eq_forward_reverseFinsler
    [MeasurableSpace M] [IsManifold (𝓡 n) 1 M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    (𝔪 : MeasureTheory.Measure M) (E : Set M) :
    finslerBackwardMinkowskiContent n F 𝔪 E =
      finslerForwardMinkowskiContent n (reverseFinsler F) 𝔪 E := by
  simp only [finslerBackwardMinkowskiContent_def, finslerForwardMinkowskiContent_def,
    finslerBackwardThickening_eq_forwardThickening_reverseFinsler hF]
end BallsAndThickenings

/-! ### 5. Riemannian Specialization and Non-Reversible Witness -/

section RiemannianSpecializationDef
variable (n : ℕ) {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
/-- Smooth Finsler functional `riemannianFinsler n x v = ‖v‖` induced by a `RiemannianBundle`. -/
noncomputable def riemannianFinsler (x : M) (v : TangentSpace (𝓡 n) x) : ℝ := ‖v‖
end RiemannianSpecializationDef

section RiemannianSpecialization
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
theorem riemannianFinsler_def : riemannianFinsler n (M := M) = fun _ v ↦ ‖v‖ := by rfl

@[simp, grind =] theorem riemannianFinsler_apply (x : M) (v : TangentSpace (𝓡 n) x) :
    riemannianFinsler n x v = ‖v‖ := by rfl

/-- Every Riemannian Finsler functional is reversible. -/
theorem isReversibleStructure_riemannianFinsler :
    IsReversibleStructure (riemannianFinsler n (M := M)) := by intro _ v; exact norm_neg v

/-- Every smooth Riemannian metric on `M` defines a smooth `riemannianFinsler` structure. -/
theorem isFinslerStructure_riemannianFinsler [IsManifold (𝓡 n) ∞ M]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M ↦ TangentSpace (𝓡 n) x)] :
    IsFinslerStructure n (riemannianFinsler n (M := M)) := by
  refine ⟨fun x ↦ (isMinkowskiNorm_norm (E := TangentSpace (𝓡 n) x)).comp_continuousLinearMap
    (L := (tangentSpaceCastModel (𝓡 n) x).symm.toContinuousLinearMap)
    (tangentSpaceCastModel (𝓡 n) x).symm.injective, fun p hp ↦ ?_⟩
  have hinner_smooth : ContMDiff (𝓡 n).tangent 𝓘(ℝ) ∞
      (fun q : TangentBundle (𝓡 n) M ↦ ⟪q.snd, q.snd⟫) :=
    ContMDiff.inner_bundle (IB := 𝓡 n) (F := EuclideanSpace ℝ (Fin n))
      (E := fun x : M ↦ TangentSpace (𝓡 n) x) (b := TotalSpace.proj) (v := TotalSpace.snd)
      (w := TotalSpace.snd) contMDiff_id contMDiff_id
  have hsqrt : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ Real.sqrt ⟪p.snd, p.snd⟫ :=
    contMDiffAt_iff_contDiffAt.mpr (Real.contDiffAt_sqrt (real_inner_self_pos.mpr hp).ne')
  refine (hsqrt.comp p (hinner_smooth p)).contMDiffWithinAt.congr (fun _ _ ↦ ?_) ?_ <;>
    simp only [Function.comp_apply, riemannianFinsler_apply, norm_eq_sqrt_real_inner]

/-- For `riemannianFinsler n`, `finslerCoMetric` coincides with the dual operator norm `‖ξ‖`. -/
@[simp] theorem finslerCoMetric_riemannianFinsler (x : M) (ξ : TangentSpace (𝓡 n) x →L[ℝ] ℝ) :
    finslerCoMetric (riemannianFinsler n) x ξ = ‖ξ‖ := by
  have : FiniteDimensional ℝ (TangentSpace (𝓡 n) x) :=
    Module.Finite.equiv (tangentSpaceCastModel (𝓡 n) x).symm.toLinearEquiv
  have : CompleteSpace (TangentSpace (𝓡 n) x) := FiniteDimensional.completeSpace ℝ _
  let w : TangentSpace (𝓡 n) x := (InnerProductSpace.toDual ℝ (TangentSpace (𝓡 n) x)).symm ξ
  by_cases hw : w = 0
  · have hξ0 : ξ = 0 := by
      simpa [w] using congrArg (InnerProductSpace.toDual ℝ (TangentSpace (𝓡 n) x)) hw
    rw [hξ0, finslerCoMetric_zero, norm_zero]
  · have hw_norm : ‖w‖ = ‖ξ‖ := LinearIsometryEquiv.norm_map _ ξ
    have hξw : ∀ y, ξ y = ⟪w, y⟫ := fun y ↦ by
      change ξ y = (InnerProductSpace.toDual ℝ (TangentSpace (𝓡 n) x) w) y; simp [w]
    have hmem : ‖ξ‖ ∈
        (fun y : TangentSpace (𝓡 n) x ↦ ξ y / riemannianFinsler n x y) '' ({0}ᶜ) := by
      refine ⟨w, hw, ?_⟩; dsimp only
      rw [riemannianFinsler_apply, hξw w, real_inner_self_eq_norm_sq, sq,
        mul_div_cancel_right₀ _ (norm_pos_iff.mpr hw).ne', hw_norm]
    have hle : ∀ r ∈ (fun y : TangentSpace (𝓡 n) x ↦ ξ y / riemannianFinsler n x y) '' ({0}ᶜ),
        r ≤ ‖ξ‖ := by
      rintro _ ⟨y, hy, rfl⟩; dsimp only
      rw [riemannianFinsler_apply, div_le_iff₀ (norm_pos_iff.mpr hy)]
      exact (le_abs_self _).trans (ξ.le_opNorm y)
    rw [finslerCoMetric_def]
    exact le_antisymm (csSup_le ⟨‖ξ‖, hmem⟩ hle) (le_csSup ⟨‖ξ‖, hle⟩ hmem)

/-- Curve length under `riemannianFinsler n` equals `Manifold.pathELength (𝓡 n)`. -/
theorem finslerCurveELength_riemannianFinsler_eq (γ : ℝ → M) (a b : ℝ) :
    finslerCurveELength n (riemannianFinsler n) γ a b = Manifold.pathELength (𝓡 n) γ a b := by
  rw [finslerCurveELength_def, Manifold.pathELength_eq_lintegral_mfderiv_Icc]
  exact setLIntegral_congr_fun measurableSet_Icc fun _ _ ↦ by
    rw [riemannianFinsler_apply, ofReal_norm]

/-- On any Riemannian manifold, `finslerEDist n (riemannianFinsler n)` coincides with
`Manifold.riemannianEDist (𝓡 n)`. -/
theorem finslerEDist_riemannianFinsler_eq (x₁ x₂ : M) :
    finslerEDist n (riemannianFinsler n) x₁ x₂ = Manifold.riemannianEDist (𝓡 n) x₁ x₂ := by
  refine le_antisymm
    (TauCeti.Manifold.le_riemannianEDist_of_forall_le_pathELength fun γ h0 h1 hγ ↦ ?_) ?_
  · rw [← finslerCurveELength_riemannianFinsler_eq]
    exact finslerEDist_le_finslerCurveELength hγ h0 h1
  · rw [finslerEDist_def]; refine le_iInf₂ fun γ hγ ↦ le_iInf₂ fun h0 h1 ↦ ?_
    rw [finslerCurveELength_riemannianFinsler_eq]
    exact Manifold.riemannianEDist_le_pathELength hγ h0 h1 zero_le_one
end RiemannianSpecialization

section EuclideanAndNonReversibleWitness
/-- Viewing a Euclidean Finsler metric `G : ℝⁿ → ℝⁿ → ℝ` as a tangent-bundle functional on
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def euclideanFinsler {n : ℕ}
    (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (v : TangentSpace (𝓡 n) x) : ℝ :=
  G x (NormedSpace.fromTangentSpace x v)

theorem euclideanFinsler_def {n : ℕ}
    (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) :
    euclideanFinsler G = fun x v ↦ G x (NormedSpace.fromTangentSpace x v) := by rfl

@[simp, grind =] theorem euclideanFinsler_apply {n : ℕ}
    (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (v : TangentSpace (𝓡 n) x) :
    euclideanFinsler G x v = G x (NormedSpace.fromTangentSpace x v) := by rfl

/-- Every global smooth Finsler metric `IsSmoothFinslerMetric G` on `EuclideanSpace ℝ (Fin n)`
induces a manifold `IsFinslerStructure n (euclideanFinsler G)`. -/
theorem IsSmoothFinslerMetric.isFinslerStructure {n : ℕ}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hG : IsSmoothFinslerMetric G) : IsFinslerStructure n (euclideanFinsler G) := by
  refine ⟨fun x ↦ ?_, ?_⟩
  · rw [isTangentMinkowskiNorm_iff]
    have hfun : euclideanFinsler G x ∘ (tangentSpaceCastModel (𝓡 n) x).symm = G x := by ext v; rfl
    rw [hfun]; exact hG.2 x (mem_univ x)
  · let E := EuclideanSpace ℝ (Fin n)
    let toPair : TangentBundle (𝓡 n) E → E × E :=
      fun p ↦ (p.proj, NormedSpace.fromTangentSpace p.proj p.snd)
    have htoPair : ContMDiff (𝓡 n).tangent ((𝓡 n).prod (𝓡 n)) ∞ toPair :=
      (contMDiff_proj _).prodMk (contMDiff_snd_tangentBundle_modelSpace E (𝓡 n))
    have hG_cmd : ContMDiffOn ((𝓡 n).prod (𝓡 n)) 𝓘(ℝ) ∞ (Function.uncurry G)
        (Set.univ ×ˢ ({(0 : E)}ᶜ : Set E)) :=
      contMDiffOn_prod_modelWithCornersSelf_iff.mpr (contMDiffOn_iff_contDiffOn.mpr hG.1)
    exact hG_cmd.comp htoPair.contMDiffOn fun p hp ↦
      ⟨mem_univ p.proj, fun h0 ↦ hp ((NormedSpace.fromTangentSpace p.proj).map_eq_zero_iff.mp h0)⟩

/-- Concrete non-reversible Randers Finsler structure on `EuclideanSpace ℝ (Fin 2)` with drift
covector `(1 / 2) e₀`. -/
noncomputable def randersPlaneFinsler
    (x : EuclideanSpace ℝ (Fin 2)) (v : TangentSpace (𝓡 2) x) : ℝ :=
  euclideanFinsler
    (fun _ ↦ alphaBetaNorm 1 (EuclideanSpace.single 0 (1 / 2 : ℝ)) (fun s ↦ 1 + s)) x v

theorem randersPlaneFinsler_def : randersPlaneFinsler = euclideanFinsler
    (fun _ ↦ alphaBetaNorm 1 (EuclideanSpace.single 0 (1 / 2 : ℝ)) (fun s ↦ 1 + s)) := by rfl

/-- `randersPlaneFinsler` is a genuine smooth Finsler structure on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isFinslerStructure_randersPlaneFinsler : IsFinslerStructure 2 randersPlaneFinsler := by
  let b : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 / 2 : ℝ)
  have hq : ‖b‖ ^ 2 = (1 / 4 : ℝ) := by rw [PiLp.norm_single]; norm_num
  have hprof : IsRegularGenAlphaBetaProfile (fun _ s ↦ 1 + s) (‖b‖ ^ 2) :=
    isRegularGenAlphaBetaProfile_randers (by rw [hq]; norm_num) (by rw [hq]; norm_num)
  exact (isSmoothFinslerMetric_const.mpr
    (isMinkowskiNorm_alphaBetaNorm_one_of_isRegularGenAlphaBetaProfile hprof)).isFinslerStructure

/-- Non-reversibility witness: `randersPlaneFinsler` is NOT reversible on `ℝ²`. -/
theorem not_isReversibleStructure_randersPlaneFinsler :
    ¬ IsReversibleStructure randersPlaneFinsler := by
  intro hrev
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have h := hrev 0 ((NormedSpace.fromTangentSpace 0).symm e₀)
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by
    have := congrFun (congrArg WithLp.ofLp h0) 0; simp [e₀, EuclideanSpace.single] at this
  have hne₀_ne : -e₀ ≠ 0 := neg_ne_zero.mpr he₀_ne
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have hinner : ⟪EuclideanSpace.single (0 : Fin 2) (1 / 2 : ℝ), e₀⟫ = 1 / 2 := by
    simp [e₀, EuclideanSpace.inner_single_left]
  rw [randersPlaneFinsler_def, euclideanFinsler_apply, euclideanFinsler_apply, map_neg,
    ContinuousLinearEquiv.apply_symm_apply, alphaBetaNorm_apply, alphaBetaNorm_apply,
    ite_eq_right_iff.mpr fun h0 ↦ (hne₀_ne h0).elim,
    ite_eq_right_iff.mpr fun h0 ↦ (he₀_ne h0).elim, riemannianNorm_one, riemannianNorm_one,
    norm_neg, he₀_norm, inner_neg_right, hinner] at h
  norm_num at h
end EuclideanAndNonReversibleWitness

end FinslerGeometry
