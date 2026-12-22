/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.LocalHolderSpaces
public import PaperLib.Geometry.ComplexGeometricAnalysis.ManifoldAtlas
public import TauCeti.Analysis.Holder.Iterated
public import TauCeti.Analysis.Holder.Localization
public import TauCeti.Analysis.Holder.Normed

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Topology.ContinuousMap.Compact
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.BumpFunction.HolderApproximation
import TauCeti.Analysis.Calculus.UniformLimitsDeriv
import TauCeti.Analysis.Convolution.Holder
import TauCeti.Topology.ContinuousMap.Ascoli
import TauCeti.Topology.MetricSpace.Holder

/-!
# Global `C^{k,α}` Banach Spaces on Compact Smooth Manifolds

This module constructs the unified global `C^{k,α}` Banach spaces `ManifoldCkHolder k A α` on a
compact smooth manifold `M` without boundary relative to a finite smooth atlas
`A : ManifoldAtlas I M`:

1. **Unified Banach space** `ManifoldCkHolder k A α`: defined as the closed submodule of tuples
   in `Fin A.count → CkHolderSpace k α E_d ℝ` satisfying the partition-of-unity consistency
   identity `v i = A.loc (A.reassemble v) i`, with completeness, `FunLike`, `ContMDiff`,
   `LocallyContDiffHolderOn` in every chart, and constructors `ofLocalBounds`, `ofLocal`,
   `ofSmooth`, `constCLM`, and `ofSupportedPieces`.
2. **Compactness and approximation**: Arzelà–Ascoli compactness (`exists_subseq_tendsto_Ck`) and
   smooth approximation with uniform `C^{0,α}` bounds (`exists_smooth_approx`).
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ContDiff Convolution Manifold NNReal Pointwise

namespace TauCeti.Manifold

/-! ### Part 4: The Unified Global `C^{k,α}` Banach Space on `M` -/

section ManifoldCkHolderSection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Evaluation of a `CkHolderSpace` function at a point as a continuous linear map. -/
def ckEvalCLM {k : ℕ} {α : ℝ≥0} {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (x : X) :
    CkHolderSpace k α X Y →L[ℝ] Y :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f x
      map_add' := fun f g ↦ by rw [CkHolderSpace.coe_add, Pi.add_apply]
      map_smul' := fun c f ↦ by rw [CkHolderSpace.coe_smul, Pi.smul_apply, RingHom.id_apply] }
    1 fun f ↦ by rw [one_mul]; exact f.norm_apply_le x

@[simp]
theorem ckEvalCLM_apply {k : ℕ} {α : ℝ≥0} {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (x : X) (f : CkHolderSpace k α X Y) :
    ckEvalCLM x f = f x := by
  simp [ckEvalCLM]

/-- The submodule of chart-localized `C^{k,α}` tuples satisfying the partition-of-unity consistency
condition `v i y = A.loc (A.reassemble v) i y`. -/
def manifoldCkHolderSubmodule (k : ℕ) (A : ManifoldAtlas I M) (α : ℝ≥0) :
    Submodule ℝ (Fin A.count →
      CkHolderSpace k α (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ℝ) where
  carrier := {v | ∀ i y, v i y = A.loc (A.reassemble fun j ↦ (v j : _ → ℝ)) i y}
  zero_mem' := fun i y ↦ by
    rw [Pi.zero_apply, CkHolderSpace.coe_zero, Pi.zero_apply, A.loc_eq_partitionChart_mul,
      A.reassemble_apply, Finset.sum_eq_zero, mul_zero]
    intro j _
    by_cases hx : chartInvMap (I := I) (A.center i) y ∈ A.chartOpen3 j
    · rw [A.pushforward_of_mem j _ hx, Pi.zero_apply, CkHolderSpace.coe_zero, Pi.zero_apply]
    · exact A.pushforward_of_notMem j _ hx
  add_mem' := fun {u v} hu hv i y ↦ by
    rw [Pi.add_apply, CkHolderSpace.coe_add, Pi.add_apply, hu i y, hv i y,
      A.loc_eq_partitionChart_mul, A.loc_eq_partitionChart_mul, A.loc_eq_partitionChart_mul,
      ← mul_add]
    congr 1
    rw [A.reassemble_apply, A.reassemble_apply, A.reassemble_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hx : chartInvMap (I := I) (A.center i) y ∈ A.chartOpen3 j
    · rw [A.pushforward_of_mem j _ hx, A.pushforward_of_mem j _ hx, A.pushforward_of_mem j _ hx,
        Pi.add_apply, CkHolderSpace.coe_add, Pi.add_apply]
    · rw [A.pushforward_of_notMem j _ hx, A.pushforward_of_notMem j _ hx,
        A.pushforward_of_notMem j _ hx, add_zero]
  smul_mem' := fun c {v} hv i y ↦ by
    rw [Pi.smul_apply, CkHolderSpace.coe_smul, Pi.smul_apply, smul_eq_mul, hv i y,
      A.loc_eq_partitionChart_mul, A.loc_eq_partitionChart_mul]
    have hsum : A.reassemble (fun j ↦ ((c • v) j : _ → ℝ))
          (chartInvMap (I := I) (A.center i) y) =
        c * A.reassemble (fun j ↦ (v j : _ → ℝ)) (chartInvMap (I := I) (A.center i) y) := by
      rw [A.reassemble_apply, A.reassemble_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hx : chartInvMap (I := I) (A.center i) y ∈ A.chartOpen3 j
      · rw [A.pushforward_of_mem j _ hx, A.pushforward_of_mem j _ hx,
          Pi.smul_apply, CkHolderSpace.coe_smul, Pi.smul_apply, smul_eq_mul]
      · rw [A.pushforward_of_notMem j _ hx, A.pushforward_of_notMem j _ hx, mul_zero]
    rw [hsum]
    ring

theorem isClosed_manifoldCkHolderSubmodule (k : ℕ) (A : ManifoldAtlas I M) (α : ℝ≥0) :
    IsClosed (manifoldCkHolderSubmodule k A α :
      Set (Fin A.count →
        CkHolderSpace k α (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ℝ)) := by
  classical
  let E_d := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  have hset : (manifoldCkHolderSubmodule k A α :
      Set (Fin A.count → CkHolderSpace k α E_d ℝ)) =
      ⋂ (i : Fin A.count) (y : E_d),
        {v | v i y = A.loc (A.reassemble fun j ↦ (v j : E_d → ℝ)) i y} := by
    ext v
    simp only [SetLike.mem_coe, mem_iInter]
    rfl
  rw [hset]
  refine isClosed_iInter fun i ↦ isClosed_iInter fun y ↦ ?_
  have hL : Continuous (fun v : Fin A.count → CkHolderSpace k α E_d ℝ ↦ v i y) := by
    have hEq : (fun v : Fin A.count → CkHolderSpace k α E_d ℝ ↦ v i y) =
        fun v ↦ ckEvalCLM y (v i) :=
      funext fun v ↦ (ckEvalCLM_apply y (v i)).symm
    rw [hEq]
    exact (ckEvalCLM y).continuous.comp (continuous_apply i)
  have hR : Continuous (fun v : Fin A.count → CkHolderSpace k α E_d ℝ ↦
      A.loc (A.reassemble fun j ↦ (v j : E_d → ℝ)) i y) := by
    have heq : (fun v : Fin A.count → CkHolderSpace k α E_d ℝ ↦
        A.loc (A.reassemble fun j ↦ (v j : E_d → ℝ)) i y) =
        fun v ↦ A.partitionChart i y *
          ∑ j : Fin A.count,
            (if chartInvMap (I := I) (A.center i) y ∈ A.chartOpen3 j then (1 : ℝ) else 0) *
              ckEvalCLM (A.chartCoord j (chartInvMap (I := I) (A.center i) y)) (v j) := by
      funext v
      rw [A.loc_eq_partitionChart_mul, A.reassemble_apply]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ckEvalCLM_apply]
      by_cases hx : chartInvMap (I := I) (A.center i) y ∈ A.chartOpen3 j
      · rw [A.pushforward_of_mem j _ hx]
        simp only [hx, ↓reduceIte, one_mul]
      · rw [A.pushforward_of_notMem j _ hx]
        simp only [hx, ↓reduceIte, zero_mul]
    rw [heq]
    refine continuous_const.mul (continuous_finsetSum _ fun j _ ↦ continuous_const.mul ?_)
    exact (ckEvalCLM _).continuous.comp (continuous_apply j)
  exact isClosed_eq hL hR

/-- The Banach space of global `C^{k,α}` functions on `M`, represented by their consistent family
of partition-of-unity localized chart functions in `CkHolderSpace k α E_d ℝ`. -/
@[expose]
def ManifoldCkHolder (k : ℕ) (A : ManifoldAtlas I M) (α : ℝ≥0) : Type _ :=
  manifoldCkHolderSubmodule k A α

namespace ManifoldCkHolder

variable {k : ℕ} {A : ManifoldAtlas I M} {α : ℝ≥0}

instance instNormedAddCommGroup : NormedAddCommGroup (ManifoldCkHolder k A α) := by
  unfold ManifoldCkHolder
  infer_instance

instance instNormedSpace : NormedSpace ℝ (ManifoldCkHolder k A α) := by
  unfold ManifoldCkHolder
  infer_instance

instance instCompleteSpace : CompleteSpace (ManifoldCkHolder k A α) := by
  unfold ManifoldCkHolder
  exact (isClosed_manifoldCkHolderSubmodule k A α).completeSpace_coe

/-- The `i`-th chart-localized `C^{k,α}` piece of a global `C^{k,α}` function. -/
def chart (u : ManifoldCkHolder k A α) (i : Fin A.count) :
    CkHolderSpace k α (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ℝ :=
  u.val i

/-- The underlying global function `M → ℝ`. -/
def toFun (u : ManifoldCkHolder k A α) : M → ℝ :=
  A.reassemble fun j ↦ (u.chart j : _ → ℝ)

lemma chart_eq_loc (u : ManifoldCkHolder k A α) (i : Fin A.count)
    (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    u.chart i y = A.loc u.toFun i y :=
  u.property i y

lemma toFun_injective : Function.Injective (toFun (k := k) (A := A) (α := α)) := by
  intro u v h
  apply Subtype.ext
  funext i
  exact CkHolderSpace.ext fun y ↦ by rw [← chart, ← chart, chart_eq_loc, chart_eq_loc, h]

instance instFunLike : FunLike (ManifoldCkHolder k A α) M ℝ where
  coe := toFun
  coe_injective := toFun_injective

@[ext]
theorem ext {u v : ManifoldCkHolder k A α} (h : ∀ x, u x = v x) : u = v :=
  DFunLike.ext u v h

theorem ext_chart {u v : ManifoldCkHolder k A α} (h : ∀ i, u.chart i = v.chart i) : u = v := by
  apply Subtype.ext
  funext i
  exact h i

/-- Construct a global `C^{k,α}` function from a consistent family of chart pieces. -/
def mk (v : Fin A.count → CkHolderSpace k α (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ℝ)
    (hv : ∀ i y, v i y = A.loc (A.reassemble fun j ↦ (v j : _ → ℝ)) i y) :
    ManifoldCkHolder k A α :=
  ⟨v, hv⟩

@[simp]
lemma chart_mk (v : Fin A.count →
    CkHolderSpace k α (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ℝ)
    (hv : ∀ i y, v i y = A.loc (A.reassemble fun j ↦ (v j : _ → ℝ)) i y) (i : Fin A.count) :
    (mk v hv).chart i = v i := by
  rw [chart, mk]

@[simp]
lemma coe_mk (v : Fin A.count →
    CkHolderSpace k α (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ℝ)
    (hv : ∀ i y, v i y = A.loc (A.reassemble fun j ↦ (v j : _ → ℝ)) i y) :
    ⇑(mk v hv) = A.reassemble fun j ↦ (v j : _ → ℝ) := by
  change toFun (mk v hv) = _
  rw [toFun]
  rfl

lemma chart_apply_eq_loc (u : ManifoldCkHolder k A α) (i : Fin A.count)
    (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    u.chart i y = A.loc (u : M → ℝ) i y :=
  u.chart_eq_loc i y

lemma chart_eq_zero_of_notMem (u : ManifoldCkHolder k A α) (i : Fin A.count)
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))} (hy : y ∉ A.chartSupport i) :
    u.chart i y = 0 := by
  rw [u.chart_apply_eq_loc i y]
  exact A.loc_eq_zero_of_notMem _ i hy

lemma tsupport_chart_subset (u : ManifoldCkHolder k A α) (i : Fin A.count) :
    tsupport (u.chart i : _ → ℝ) ⊆ A.chartSupport i :=
  closure_minimal (fun y hy ↦ by
    by_contra hnot
    exact hy (u.chart_eq_zero_of_notMem i hnot)) (A.isClosed_chartSupport i)

lemma iteratedFDeriv_chart_eq_zero_of_notMem (u : ManifoldCkHolder k A α) (i : Fin A.count)
    (m : ℕ) {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))} (hy : y ∉ A.chartSupport i) :
    iteratedFDeriv ℝ m (u.chart i : _ → ℝ) y = 0 := by
  have h0 : (u.chart i : _ → ℝ) =ᶠ[𝓝 y] 0 := by
    filter_upwards [(A.isClosed_chartSupport i).isOpen_compl.mem_nhds hy] with z hz
    exact u.chart_eq_zero_of_notMem i hz
  rw [(h0.iteratedFDeriv ℝ m).self_of_nhds]
  cases m with
  | zero =>
      ext v
      simp
  | succ r =>
      exact congrFun (iteratedFDeriv_const_of_ne (𝕜 := ℝ) (Nat.succ_ne_zero r) (0 : ℝ)) y

@[simp] lemma chart_zero (i : Fin A.count) : (0 : ManifoldCkHolder k A α).chart i = 0 := by
  rw [chart]
  rfl

@[simp] lemma chart_add (u v : ManifoldCkHolder k A α) (i : Fin A.count) :
    (u + v).chart i = u.chart i + v.chart i := by
  rw [chart, chart, chart]
  rfl

@[simp] lemma chart_sub (u v : ManifoldCkHolder k A α) (i : Fin A.count) :
    (u - v).chart i = u.chart i - v.chart i := by
  rw [chart, chart, chart]
  rfl

@[simp] lemma chart_neg (u : ManifoldCkHolder k A α) (i : Fin A.count) :
    (-u).chart i = -u.chart i := by
  rw [chart, chart]
  rfl

@[simp] lemma chart_smul (c : ℝ) (u : ManifoldCkHolder k A α) (i : Fin A.count) :
    (c • u).chart i = c • u.chart i := by
  rw [chart, chart]
  rfl

@[simp] lemma zero_apply (x : M) : (0 : ManifoldCkHolder k A α) x = 0 := by
  change toFun (0 : ManifoldCkHolder k A α) x = 0
  rw [toFun, A.reassemble_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hx : x ∈ A.chartOpen3 j
  · rw [A.pushforward_of_mem j _ hx, chart_zero, CkHolderSpace.coe_zero, Pi.zero_apply]
  · exact A.pushforward_of_notMem j _ hx

@[simp] lemma add_apply (u v : ManifoldCkHolder k A α) (x : M) :
    (u + v) x = u x + v x := by
  change toFun (u + v) x = toFun u x + toFun v x
  rw [toFun, toFun, toFun, A.reassemble_apply, A.reassemble_apply, A.reassemble_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hx : x ∈ A.chartOpen3 j
  · rw [A.pushforward_of_mem j _ hx, A.pushforward_of_mem j _ hx, A.pushforward_of_mem j _ hx,
      chart_add, CkHolderSpace.coe_add, Pi.add_apply]
  · rw [A.pushforward_of_notMem j _ hx, A.pushforward_of_notMem j _ hx,
      A.pushforward_of_notMem j _ hx, add_zero]

@[simp] lemma smul_apply (c : ℝ) (u : ManifoldCkHolder k A α) (x : M) :
    (c • u) x = c * u x := by
  change toFun (c • u) x = c * toFun u x
  rw [toFun, toFun, A.reassemble_apply, A.reassemble_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hx : x ∈ A.chartOpen3 j
  · rw [A.pushforward_of_mem j _ hx, A.pushforward_of_mem j _ hx,
      chart_smul, CkHolderSpace.coe_smul, Pi.smul_apply, smul_eq_mul]
  · rw [A.pushforward_of_notMem j _ hx, A.pushforward_of_notMem j _ hx, mul_zero]

@[simp] lemma neg_apply (u : ManifoldCkHolder k A α) (x : M) : (-u) x = -u x := by
  have h := smul_apply (-1 : ℝ) u x
  simpa using h

@[simp] lemma sub_apply (u v : ManifoldCkHolder k A α) (x : M) :
    (u - v) x = u x - v x := by
  rw [sub_eq_add_neg, add_apply, neg_apply, sub_eq_add_neg]

lemma norm_chart_le (u : ManifoldCkHolder k A α) (i : Fin A.count) :
    ‖u.chart i‖ ≤ ‖u‖ :=
  norm_le_pi_norm u.val i

lemma norm_le {u : ManifoldCkHolder k A α} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i, ‖u.chart i‖ ≤ C) : ‖u‖ ≤ C := by
  change ‖u.val‖ ≤ C
  exact (pi_norm_le_iff_of_nonneg hC).2 h

lemma norm_apply_le (u : ManifoldCkHolder k A α) (x : M) :
    |u x| ≤ A.count * ‖u‖ := by
  have h : |u x| = |∑ j, A.pushforward j (u.chart j) x| := by
    change |toFun u x| = _
    rw [toFun, A.reassemble_apply]
  rw [h]
  calc |∑ j, A.pushforward j (u.chart j) x|
      ≤ ∑ j, |A.pushforward j (u.chart j) x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin A.count, ‖u‖ := Finset.sum_le_sum fun j _ ↦ by
        by_cases hx : x ∈ A.chartOpen3 j
        · rw [A.pushforward_of_mem j _ hx]
          exact ((u.chart j).norm_apply_le _).trans (u.norm_chart_le j)
        · rw [A.pushforward_of_notMem j _ hx, abs_zero]
          exact norm_nonneg u
    _ = A.count * ‖u‖ := by simp

/-- The `i`-th chart piece as a continuous linear map. -/
def chartCLM (k : ℕ) (A : ManifoldAtlas I M) (α : ℝ≥0) (i : Fin A.count) :
    ManifoldCkHolder k A α →L[ℝ]
      CkHolderSpace k α (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ℝ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ u.chart i
      map_add' := fun u v ↦ chart_add u v i
      map_smul' := fun c u ↦ chart_smul c u i }
    1 fun u ↦ by rw [one_mul]; exact u.norm_chart_le i

@[simp]
lemma chartCLM_apply (i : Fin A.count) (u : ManifoldCkHolder k A α) :
    chartCLM k A α i u = u.chart i := by
  rw [chartCLM]
  rfl

lemma contMDiff [IsManifold I ∞ M] [T2Space M] (u : ManifoldCkHolder k A α) :
    ContMDiff I 𝓘(ℝ, ℝ) k (u : M → ℝ) := by
  have hfun : (u : M → ℝ) = fun x ↦ ∑ j, A.pushforward j (u.chart j) x :=
    funext fun x ↦ by
      change toFun u x = _
      rw [toFun, A.reassemble_apply]
  rw [hfun]
  refine ContMDiff.sum fun j _ ↦ ?_
  exact A.pushforward_contMDiff (by simp) j (A.isCompact_chartSupport j)
    ((A.chartSupport_subset_chartBall j).trans
      ((A.chartBall_subset_chartBall2 j).trans (A.chartBall2_subset_chartBall3 j)))
    (u.chart j).contDiff (fun y hy ↦ u.chart_eq_zero_of_notMem j hy)

lemma continuous [IsManifold I ∞ M] [T2Space M] (u : ManifoldCkHolder k A α) :
    Continuous (u : M → ℝ) :=
  u.contMDiff.continuous

/-- Right-composition of a locally `C^{m,α}` map with a smooth coordinate change is locally
`C^{m,α}`. -/
private theorem locallyContDiffHolderOn_comp_right_contDiffOn_infty {d m : ℕ} {α : ℝ≥0}
    (hα1 : α ≤ 1) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : EuclideanSpace ℝ (Fin d) → F} {τ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Ω U : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsOpen Ω) (hU : IsOpen U) (hτ : ContDiffOn ℝ ∞ τ Ω) (hmaps : MapsTo τ Ω U)
    (hf : TauCeti.PDE.LocallyContDiffHolderOn m α f U) :
    TauCeti.PDE.LocallyContDiffHolderOn m α (f ∘ τ) Ω := by
  induction m generalizing F f with
  | zero =>
    rw [TauCeti.PDE.locallyContDiffHolderOn_zero_iff] at hf ⊢
    refine ⟨hf.1.comp hτ.continuousOn hmaps, fun S hS hSc ↦ ?_⟩
    obtain ⟨L, hL⟩ := exists_lipschitzOnWith_of_contDiffOn_isCompact hΩ hSc hS
      (hτ.of_le (by simp))
    obtain ⟨K, hK⟩ := hf.2 (τ '' S) (hmaps.image_subset.trans' (image_mono hS))
      (hSc.image_of_continuousOn (hτ.continuousOn.mono hS))
    refine ⟨K * L ^ (α : ℝ), fun x hx y hy ↦ ?_⟩
    calc edist ((f ∘ τ) x) ((f ∘ τ) y)
        ≤ K * edist (τ x) (τ y) ^ (α : ℝ) := hK (τ x) ⟨x, hx, rfl⟩ (τ y) ⟨y, hy, rfl⟩
      _ ≤ K * ((L : ENNReal) * edist x y) ^ (α : ℝ) := by gcongr; exact hL hx hy
      _ = (K * L ^ (α : ℝ) : ℝ≥0) * edist x y ^ (α : ℝ) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (NNReal.coe_nonneg α), ENNReal.coe_mul,
            ENNReal.coe_rpow_of_nonneg L (NNReal.coe_nonneg α), mul_assoc]
  | succ m ih =>
    rw [TauCeti.PDE.locallyContDiffHolderOn_succ_iff_fderiv hU] at hf
    rw [TauCeti.PDE.locallyContDiffHolderOn_succ_iff_fderiv hΩ]
    have hτ_diff : DifferentiableOn ℝ τ Ω := hτ.differentiableOn (by simp)
    refine ⟨hf.1.comp hτ_diff hmaps, ?_⟩
    have hft : TauCeti.PDE.LocallyContDiffHolderOn m α (fderiv ℝ f ∘ τ) Ω := ih hf.2
    have hdt : TauCeti.PDE.LocallyContDiffHolderOn m α (fderiv ℝ τ) Ω := by
      have hcd : ContDiffOn ℝ ∞ (fderiv ℝ τ) Ω :=
        (hτ.fderivWithin hΩ.uniqueDiffOn (m := ∞) (by simp)).congr fun x hx ↦
          (fderivWithin_of_isOpen hΩ hx).symm
      exact TauCeti.PDE.LocallyContDiffHolderOn.of_contDiffOn_infty m hα1 hΩ hcd
    have hcompL : TauCeti.PDE.LocallyContDiffHolderOn m α
        (fun x ↦ (fderiv ℝ f (τ x)).comp (fderiv ℝ τ x)) Ω :=
      (hft.clm_comp hΩ (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d))
        (EuclideanSpace ℝ (Fin d)) F)).clm_apply hα1 hΩ hdt
    refine hcompL.congr_of_isOpen hΩ fun x hx ↦ ?_
    have h1 : HasFDerivAt f (fderiv ℝ f (τ x)) (τ x) :=
      (hf.1.differentiableAt (hU.mem_nhds (hmaps hx))).hasFDerivAt
    have h2 : HasFDerivAt τ (fderiv ℝ τ x) x :=
      (hτ_diff.differentiableAt (hΩ.mem_nhds hx)).hasFDerivAt
    exact (h1.comp x h2).fderiv.symm

/-- Every `u : ManifoldCkHolder k A α` is locally `C^{k,α}` in any chart coordinate system. -/
theorem locallyContDiffHolderOn_comp_chartInv [IsManifold I ∞ M] [T2Space M]
    (hα1 : α ≤ 1) (u : ManifoldCkHolder k A α) (p : M)
    {Ω : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))} (hΩ : IsOpen Ω)
    (hmaps : MapsTo (Module.finBasis ℝ E).euclideanEquivL.symm Ω (extChartAt I p).target) :
    TauCeti.PDE.LocallyContDiffHolderOn k α (u ∘ chartInvMap (I := I) p) Ω := by
  let E_d := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  have hfun : (u ∘ chartInvMap (I := I) p) =
      fun y ↦ ∑ j : Fin A.count, A.pushforward j (u.chart j) (chartInvMap (I := I) p y) :=
    funext fun y ↦ by
      change toFun u (chartInvMap (I := I) p y) = _
      rw [toFun, A.reassemble_apply]
  rw [hfun]
  refine TauCeti.PDE.LocallyContDiffHolderOn.sum hΩ fun j _ ↦ ?_
  refine TauCeti.PDE.LocallyContDiffHolderOn.of_locally fun y hy ↦ ?_
  let T : Set M := chartInvMap (I := I) (A.center j) '' A.chartSupport j
  have hT_comp : IsCompact T :=
    (A.isCompact_chartSupport j).image_of_continuousOn
      (continuousOn_chartInvMap (A.center j)
        ((A.mapsTo_chartBall j).mono_left (A.chartSupport_subset_chartBall j)))
  have hT_closed : IsClosed T := hT_comp.isClosed
  have hinv_cont : ContinuousOn (chartInvMap (I := I) p) Ω := continuousOn_chartInvMap p hmaps
  by_cases hmem : chartInvMap (I := I) p y ∈ A.chartOpen3 j
  · let V := Ω ∩ chartInvMap (I := I) p ⁻¹' A.chartOpen3 j
    have hV_open : IsOpen V := hinv_cont.isOpen_inter_preimage hΩ (A.isOpen_chartOpen3 j)
    have hV_sub : V ⊆ Ω := inter_subset_left
    have hτ : ContDiffOn ℝ ∞ (fun z ↦ A.chartCoord j (chartInvMap (I := I) p z)) V :=
      ((A.contMDiffOn_chartCoord j).comp
        (contMDiffOn_chartInvMap p (hmaps.mono_left hV_sub)) inter_subset_right).contDiffOn
    have hu_loc : TauCeti.PDE.LocallyContDiffHolderOn k α (u.chart j : E_d → ℝ) univ :=
      ⟨(u.chart j).contDiff.contDiffOn,
        fun S _ _ ↦ ⟨_, (u.chart j).memHolder_iteratedFDeriv.holderWith.holderOnWith S⟩⟩
    have hcomp := locallyContDiffHolderOn_comp_right_contDiffOn_infty hα1 hV_open isOpen_univ
      hτ (mapsTo_univ _ _) hu_loc
    refine ⟨V, hV_open, ⟨hy, hmem⟩, hV_sub, ?_⟩
    refine hcomp.congr_of_isOpen hV_open fun z hz ↦ ?_
    dsimp only [Function.comp_apply]
    rw [A.pushforward_of_mem j _ hz.2]
  · have hnotT : chartInvMap (I := I) p y ∉ T := by
      rintro ⟨w, hw, hweq⟩
      have hw3 : w ∈ A.chartBall3 j :=
        ((A.chartSupport_subset_chartBall j).trans
          ((A.chartBall_subset_chartBall2 j).trans (A.chartBall2_subset_chartBall3 j))) hw
      have hwcl3 : w ∈ A.chartClosedBall3 j := A.chartBall3_subset_chartClosedBall3 j hw3
      have hopen3 : chartInvMap (I := I) (A.center j) w ∈ A.chartOpen3 j := by
        rw [A.chartOpen3_eq_inter j]
        refine ⟨A.chartInv_mem_source_of_mem j hwcl3, ?_⟩
        simpa only [mem_preimage, A.chartCoord_chartInv j hwcl3] using hw3
      exact hmem (hweq ▸ hopen3)
    let V := Ω ∩ chartInvMap (I := I) p ⁻¹' Tᶜ
    have hV_open : IsOpen V := hinv_cont.isOpen_inter_preimage hΩ hT_closed.isOpen_compl
    refine ⟨V, hV_open, ⟨hy, hnotT⟩, inter_subset_left, ?_⟩
    have hzero : EqOn (fun _ : E_d ↦ (0 : ℝ))
        (fun z ↦ A.pushforward j (u.chart j) (chartInvMap (I := I) p z)) V := by
      intro z hz
      dsimp only
      symm
      by_cases hz3 : chartInvMap (I := I) p z ∈ A.chartOpen3 j
      · rw [A.pushforward_of_mem j _ hz3]
        apply u.chart_eq_zero_of_notMem j
        intro hcs
        exact hz.2 ⟨_, hcs, A.chartInv_chartCoord j hz3⟩
      · exact A.pushforward_of_notMem j _ hz3
    have hc0 := TauCeti.PDE.LocallyContDiffHolderOn.const (E := E_d) (m := k) (α := α) (0 : ℝ) V
    exact hc0.congr_of_isOpen hV_open hzero

/-- Build a global `C^{k,α}` function from a function `f : M → ℝ` whose pullback to every atlas
ball `A.chartBall i` satisfies explicit `C^{k,α}` bounds. -/
def ofLocalBounds [IsManifold I ∞ M] (A : ManifoldAtlas I M) (hα1 : α ≤ 1)
    (f : M → ℝ)
    (hcd : ∀ i, ContDiffOn ℝ k (f ∘ chartInvMap (I := I) (A.center i)) (A.chartBall i))
    (B H : Fin A.count → ℝ≥0)
    (hbd : ∀ i, ∀ j ≤ k, ∀ y ∈ A.chartBall i,
      ‖iteratedFDeriv ℝ j (f ∘ chartInvMap (I := I) (A.center i)) y‖ ≤ (B i : ℝ))
    (hH : ∀ i, HolderOnWith (H i) α
      (iteratedFDeriv ℝ k (f ∘ chartInvMap (I := I) (A.center i))) (A.chartBall i)) :
    ManifoldCkHolder k A α := by
  let pieces : Fin A.count →
      CkHolderSpace k α (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ℝ := fun i ↦
    let hN := A.exists_bound_iteratedFDeriv_partitionChart i (k + 1)
    CkHolderSpace.cutoff (hcd i) ((A.contDiff_partitionChart i).of_le (by simp))
      (A.isOpen_chartBall i) (A.convex_chartBall i)
      ((A.tsupport_partitionChart_subset i).trans (A.chartSupport_subset_chartBall i))
      hα1 (hbd i) (Classical.choose_spec hN) (hH i)
  have hpieces_apply : ∀ i y, pieces i y = A.loc f i y := fun i y ↦ by
    dsimp [pieces]
    rw [CkHolderSpace.cutoff_apply, smul_eq_mul, Function.comp_apply,
      A.loc_eq_partitionChart_mul]
  refine mk pieces fun i y ↦ ?_
  have hreas : A.reassemble (fun j ↦ (pieces j : _ → ℝ)) = f := by
    have hfun : (fun j ↦ (pieces j : _ → ℝ)) = A.loc f :=
      funext fun j ↦ funext fun z ↦ hpieces_apply j z
    rw [hfun, A.reassemble_loc]
  rw [hreas, hpieces_apply]

@[simp]
theorem ofLocalBounds_apply [IsManifold I ∞ M] (A : ManifoldAtlas I M) (hα1 : α ≤ 1)
    (f : M → ℝ) (hcd) (B H) (hbd) (hH) (x : M) :
    ofLocalBounds (k := k) A hα1 f hcd B H hbd hH x = f x := by
  change toFun (ofLocalBounds (k := k) A hα1 f hcd B H hbd hH) x = f x
  rw [toFun]
  have hfun : (fun j ↦ ((ofLocalBounds (k := k) A hα1 f hcd B H hbd hH).chart j : _ → ℝ)) =
      A.loc f := by
    funext j y
    rw [ofLocalBounds, chart_mk, CkHolderSpace.cutoff_apply, smul_eq_mul, Function.comp_apply,
      A.loc_eq_partitionChart_mul]
  rw [hfun, A.reassemble_loc]

/-- Build a global `C^{k,α}` function from a function `f : M → ℝ` that is locally `C^{k,α}` on
every doubled atlas ball `A.chartBall2 i`. -/
def ofLocal [IsManifold I ∞ M] (A : ManifoldAtlas I M) (hα1 : α ≤ 1)
    (f : M → ℝ)
    (hf : ∀ i, TauCeti.PDE.LocallyContDiffHolderOn k α
      (f ∘ chartInvMap (I := I) (A.center i)) (A.chartBall2 i)) :
    ManifoldCkHolder k A α := by
  have hM : ∀ i, ∃ B : ℝ≥0, ∀ j ≤ k, ∀ y ∈ A.chartBall i,
      ‖iteratedFDeriv ℝ j (f ∘ chartInvMap (I := I) (A.center i)) y‖ ≤ (B : ℝ) := fun i ↦ by
    have hsub : ∀ j : Fin (k + 1), ∃ Bj : ℝ≥0, ∀ y ∈ A.chartClosedBall i,
        ‖iteratedFDeriv ℝ j (f ∘ chartInvMap (I := I) (A.center i)) y‖ ≤ (Bj : ℝ) := fun j ↦ by
      have hcont : ContinuousOn (iteratedFDeriv ℝ j (f ∘ chartInvMap (I := I) (A.center i)))
          (A.chartClosedBall i) := by
        have h1 := ((hf i).1.continuousOn_iteratedFDerivWithin
          (by exact_mod_cast j.is_le) (A.isOpen_chartBall2 i).uniqueDiffOn).congr fun z hz ↦
            (iteratedFDerivWithin_of_isOpen j (A.isOpen_chartBall2 i) hz).symm
        exact h1.mono (A.chartClosedBall_subset_chartBall2 i)
      obtain ⟨B₀, hB₀⟩ :=
        ((A.isCompact_chartClosedBall i).image_of_continuousOn hcont.norm).bddAbove
      exact ⟨(max 0 B₀).toNNReal, fun y hy ↦ by
        rw [Real.coe_toNNReal _ (le_max_left _ _)]
        exact (hB₀ ⟨y, hy, rfl⟩).trans (le_max_right _ _)⟩
    choose Bj hBj using hsub
    refine ⟨Finset.univ.sup Bj, fun j hj y hy ↦ ?_⟩
    have hle : Bj ⟨j, Nat.lt_succ_of_le hj⟩ ≤ Finset.univ.sup Bj :=
      Finset.le_sup (f := Bj) (Finset.mem_univ (⟨j, Nat.lt_succ_of_le hj⟩ : Fin (k + 1)))
    exact (hBj ⟨j, Nat.lt_succ_of_le hj⟩ y (A.chartBall_subset_chartClosedBall i hy)).trans
      (NNReal.coe_le_coe.2 hle)
  have hH : ∀ i, ∃ H : ℝ≥0, HolderOnWith H α
      (iteratedFDeriv ℝ k (f ∘ chartInvMap (I := I) (A.center i))) (A.chartBall i) := fun i ↦ by
    obtain ⟨H, hH⟩ := (hf i).2 (A.chartClosedBall i) (A.chartClosedBall_subset_chartBall2 i)
      (A.isCompact_chartClosedBall i)
    exact ⟨H, hH.mono (A.chartBall_subset_chartClosedBall i)⟩
  exact ofLocalBounds A hα1 f (fun i ↦ (hf i).1.mono (A.chartBall_subset_chartBall2 i))
    (fun i ↦ Classical.choose (hM i)) (fun i ↦ Classical.choose (hH i))
    (fun i ↦ Classical.choose_spec (hM i)) (fun i ↦ Classical.choose_spec (hH i))

@[simp]
theorem ofLocal_apply [IsManifold I ∞ M] (A : ManifoldAtlas I M) (hα1 : α ≤ 1)
    (f : M → ℝ) (hf) (x : M) :
    ofLocal (k := k) A hα1 f hf x = f x :=
  ofLocalBounds_apply (k := k) A hα1 f _ _ _ _ _ x

/-- Embed a smooth function `f : C^∞⟮I, M; ℝ⟯` into `ManifoldCkHolder k A α`. -/
def ofSmooth [IsManifold I ∞ M] (A : ManifoldAtlas I M) (hα1 : α ≤ 1)
    (f : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) : ManifoldCkHolder k A α :=
  ofLocal A hα1 f fun i ↦
    TauCeti.PDE.LocallyContDiffHolderOn.of_contDiffOn_infty k hα1 (A.isOpen_chartBall2 i)
      ((f.contMDiff.comp_contMDiffOn
        (contMDiffOn_chartInvMap (A.center i) (A.mapsTo_chartBall2 i))).contDiffOn)

@[simp]
theorem ofSmooth_apply [IsManifold I ∞ M] (A : ManifoldAtlas I M) (hα1 : α ≤ 1)
    (f : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) (x : M) :
    (ofSmooth (k := k) A hα1 f) x = f x :=
  ofLocal_apply (k := k) A hα1 f _ x

/-- Constant functions in `ManifoldCkHolder k A α`, as a continuous linear map. -/
def constCLM [IsManifold I ∞ M] (k : ℕ) (A : ManifoldAtlas I M) (α : ℝ≥0) (hα1 : α ≤ 1) :
    ℝ →L[ℝ] ManifoldCkHolder k A α :=
  ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
    (ofSmooth A hα1 (ContMDiffMap.const (1 : ℝ)))

@[simp]
theorem constCLM_apply [IsManifold I ∞ M] (k : ℕ) (A : ManifoldAtlas I M) (α : ℝ≥0)
    (hα1 : α ≤ 1) (c : ℝ) (x : M) :
    constCLM k A α hα1 c x = c := by
  rw [constCLM, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, smul_apply,
    ofSmooth_apply]
  change c * 1 = c
  exact mul_one c

private def pieceTransferCLM [IsManifold I ∞ M] [T2Space M] (A : ManifoldAtlas I M)
    (i j : Fin A.count) {S : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))}
    (hSc : IsCompact S) (hS : S ⊆ A.chartBall3 j) (α : ℝ≥0) (hα1 : α ≤ 1) :
    supportedHolderSubmodule (Y := ℝ) α S →L[ℝ]
      CkHolderSpace 0 α (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ℝ :=
  ((c0HolderEquiv α (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ℝ).symm : _ →L[ℝ] _).comp
    (A.chartTransferCLM i j hSc hS α hα1)

private lemma pieceTransferCLM_apply [IsManifold I ∞ M] [T2Space M] (A : ManifoldAtlas I M)
    (i j : Fin A.count) {S : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))}
    (hSc : IsCompact S) (hS : S ⊆ A.chartBall3 j) (α : ℝ≥0) (hα1 : α ≤ 1)
    (g : supportedHolderSubmodule (Y := ℝ) α S)
    (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    pieceTransferCLM A i j hSc hS α hα1 g y =
      A.loc (A.pushforward j (g : HolderSpace α _ ℝ)) i y := by
  rw [pieceTransferCLM, ContinuousLinearMap.comp_apply]
  change ((c0HolderEquiv α _ ℝ).symm (A.chartTransferCLM i j hSc hS α hα1 g)) y = _
  rw [c0HolderEquiv_symm_apply, A.chartTransferCLM_apply]

private def supportedPiecesCompCLM [IsManifold I ∞ M] [T2Space M] (A : ManifoldAtlas I M)
    (S : Fin A.count → Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
    (hSc : ∀ j, IsCompact (S j)) (hS : ∀ j, S j ⊆ A.chartBall3 j)
    (α : ℝ≥0) (hα1 : α ≤ 1) (i : Fin A.count) :
    (∀ j, supportedHolderSubmodule (Y := ℝ) α (S j)) →L[ℝ]
      CkHolderSpace 0 α (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ℝ :=
  ∑ j : Fin A.count,
    (pieceTransferCLM A i j (hSc j) (hS j) α hα1).comp (ContinuousLinearMap.proj (R := ℝ) j)

private lemma supportedPiecesCompCLM_apply [IsManifold I ∞ M] [T2Space M] (A : ManifoldAtlas I M)
    (S : Fin A.count → Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
    (hSc : ∀ j, IsCompact (S j)) (hS : ∀ j, S j ⊆ A.chartBall3 j)
    (α : ℝ≥0) (hα1 : α ≤ 1) (i : Fin A.count)
    (g : ∀ j, supportedHolderSubmodule (Y := ℝ) α (S j))
    (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    supportedPiecesCompCLM A S hSc hS α hα1 i g y =
      A.loc (fun x ↦ ∑ j, A.pushforward j (g j : HolderSpace α _ ℝ) x) i y := by
  rw [supportedPiecesCompCLM, sum_apply]
  have heval : ∀ (f : Fin A.count → CkHolderSpace 0 α _ ℝ), (∑ j, f j) y = ∑ j, f j y :=
    fun f ↦ by simpa only [ckEvalCLM_apply] using map_sum (ckEvalCLM y) f Finset.univ
  rw [heval, A.loc_eq_partitionChart_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, pieceTransferCLM_apply,
    A.loc_eq_partitionChart_mul]

/-- Assemble a family of compactly supported chart `HolderSpace` functions into a global
`ManifoldCkHolder 0 A α` function via a continuous linear map. -/
def ofSupportedPieces [IsManifold I ∞ M] [T2Space M] (A : ManifoldAtlas I M)
    (S : Fin A.count → Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
    (hSc : ∀ j, IsCompact (S j)) (hS : ∀ j, S j ⊆ A.chartBall3 j)
    (α : ℝ≥0) (hα1 : α ≤ 1) :
    (∀ j, supportedHolderSubmodule (Y := ℝ) α (S j)) →L[ℝ] ManifoldCkHolder 0 A α := by
  let compCLM := supportedPiecesCompCLM A S hSc hS α hα1
  let C : ℝ := ∑ i : Fin A.count, ‖compCLM i‖
  let fLin : (∀ j, supportedHolderSubmodule (Y := ℝ) α (S j)) →ₗ[ℝ] ManifoldCkHolder 0 A α :=
    { toFun := fun g ↦ mk (fun i ↦ compCLM i g) fun i y ↦ by
        have hfun : (fun j ↦ (compCLM j g : _ → ℝ)) =
            A.loc (fun x ↦ ∑ j, A.pushforward j (g j : HolderSpace α _ ℝ) x) :=
          funext fun j ↦ funext fun z ↦ supportedPiecesCompCLM_apply A S hSc hS α hα1 j g z
        rw [hfun, A.reassemble_loc]
        exact supportedPiecesCompCLM_apply A S hSc hS α hα1 i g y
      map_add' := fun g₁ g₂ ↦ ext_chart fun i ↦ by
        rw [chart_mk, chart_add, chart_mk, chart_mk, map_add]
      map_smul' := fun c g ↦ ext_chart fun i ↦ by
        rw [chart_mk, RingHom.id_apply, chart_smul, chart_mk, map_smul] }
  have hfLin_chart : ∀ g i, (fLin g).chart i = compCLM i g := fun g i ↦ chart_mk _ _ i
  exact LinearMap.mkContinuous fLin C fun g ↦
    norm_le (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (norm_nonneg g)) fun i ↦ by
      rw [hfLin_chart]
      calc ‖compCLM i g‖ ≤ ‖compCLM i‖ * ‖g‖ := (compCLM i).le_opNorm g
        _ ≤ C * ‖g‖ := mul_le_mul_of_nonneg_right
            (Finset.single_le_sum (fun j _ ↦ norm_nonneg (compCLM j)) (Finset.mem_univ i))
            (norm_nonneg g)

@[simp]
theorem ofSupportedPieces_apply [IsManifold I ∞ M] [T2Space M] (A : ManifoldAtlas I M)
    (S : Fin A.count → Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
    (hSc : ∀ j, IsCompact (S j)) (hS : ∀ j, S j ⊆ A.chartBall3 j)
    (α : ℝ≥0) (hα1 : α ≤ 1)
    (g : ∀ j, supportedHolderSubmodule (Y := ℝ) α (S j)) (x : M) :
    ofSupportedPieces A S hSc hS α hα1 g x =
      ∑ j, A.pushforward j (g j : HolderSpace α _ ℝ) x := by
  have hfun : (fun j ↦ ((ofSupportedPieces A S hSc hS α hα1 g).chart j : _ → ℝ)) =
      A.loc (fun z ↦ ∑ j, A.pushforward j (g j : HolderSpace α _ ℝ) z) := by
    funext i y
    rw [ofSupportedPieces, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
      chart_mk]
    exact supportedPiecesCompCLM_apply A S hSc hS α hα1 i g y
  change toFun (ofSupportedPieces A S hSc hS α hα1 g) x = _
  rw [toFun, hfun, A.reassemble_loc]

end ManifoldCkHolder

end ManifoldCkHolderSection

/-! ### Part 5: Arzelà–Ascoli Compactness and Smooth Approximation -/

section CompactnessAndApprox

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Uniformly `α`-Hölder functions with `0 < α` are equicontinuous. -/
private lemma equicontinuous_of_holderWith {X Y ι : Type*} [MetricSpace X] [MetricSpace Y]
    {α C : ℝ≥0} (hα : 0 < α) {f : ι → X → Y} (hf : ∀ i, HolderWith C α (f i)) :
    Equicontinuous f := by
  intro x
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  by_cases hC : (C : ℝ) = 0
  · refine ⟨1, zero_lt_one, fun y _ i ↦ ?_⟩
    have h0 := (hf i).dist_le x y
    rw [hC, zero_mul] at h0
    exact h0.trans_lt hε
  · have hCpos : 0 < (C : ℝ) := lt_of_le_of_ne C.coe_nonneg (Ne.symm hC)
    have hαpos : 0 < (α : ℝ) := NNReal.coe_pos.2 hα
    let δ : ℝ := (ε / (2 * (C : ℝ))) ^ ((α : ℝ)⁻¹)
    have hδ : 0 < δ := Real.rpow_pos_of_pos (by positivity) _
    refine ⟨δ, hδ, fun y hy i ↦ ?_⟩
    calc dist (f i x) (f i y) ≤ (C : ℝ) * dist x y ^ (α : ℝ) := (hf i).dist_le x y
      _ ≤ (C : ℝ) * δ ^ (α : ℝ) := by
          gcongr
          rw [dist_comm]
          exact hy.le
      _ = (C : ℝ) * (ε / (2 * (C : ℝ))) := by
          congr 1
          rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hαpos.ne', Real.rpow_one]
      _ = ε / 2 := by field_simp [hCpos.ne']
      _ < ε := half_lt_self hε

/-- **Arzelà–Ascoli compactness for `ManifoldCkHolder k A α`**: every bounded sequence in
`ManifoldCkHolder k A α` (`0 < α ≤ 1`) has a subsequence whose chart derivative fields through
order `k` converge uniformly on `E_d` to those of a limit `w : ManifoldCkHolder k A α` with
`‖w‖ ≤ B`. -/
theorem ManifoldCkHolder.exists_subseq_tendsto_Ck {k : ℕ} {A : ManifoldAtlas I M} {α : ℝ≥0}
    (hα : 0 < α) (hα1 : α ≤ 1) {u : ℕ → ManifoldCkHolder k A α} {B : ℝ}
    (hB : ∀ n, ‖u n‖ ≤ B) :
    ∃ (w : ManifoldCkHolder k A α) (φ : ℕ → ℕ), StrictMono φ ∧ ‖w‖ ≤ B ∧
      (∀ i (m : Fin (k + 1)),
        Tendsto (fun n ↦ ((u (φ n)).chart i).iteratedFDeriv m) atTop
          (𝓝 ((w.chart i).iteratedFDeriv m))) ∧
      TendstoUniformly (fun n ↦ (u (φ n) : M → ℝ)) (w : M → ℝ) atTop := by
  let E_d := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  have hB0 : 0 ≤ B := (norm_nonneg (u 0)).trans (hB 0)
  let Bnn : ℝ≥0 := ⟨B, hB0⟩
  let Idx := Fin A.count × Fin (k + 1)
  let K : Fin A.count → Type _ := fun i ↦ A.chartSupport i
  let _ : ∀ i, CompactSpace (K i) := fun i ↦
    isCompact_iff_compactSpace.1 (A.isCompact_chartSupport i)
  let Y : Fin (k + 1) → Type _ := fun m ↦ E_d [×m]→L[ℝ] ℝ
  let bE := (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ).toBasis
  let _ : ∀ m : Fin (k + 1), FiniteDimensional ℝ (Y m) := fun m ↦ by
    let ev : Y m →ₗ[ℝ] ((Fin m → Fin (Module.finrank ℝ E)) → ℝ) :=
      { toFun := fun L ι ↦ L (fun r ↦ bE (ι r))
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hev : Function.Injective ev := fun L₁ L₂ h ↦ by
      apply ContinuousMultilinearMap.toMultilinearMap_injective
      refine Module.Basis.ext_multilinear (fun _ ↦ bE) fun ι ↦ ?_
      exact congrFun h ι
    exact Module.Finite.of_injective ev hev
  let _ : ∀ m : Fin (k + 1), ProperSpace (Y m) := fun m ↦ FiniteDimensional.proper ℝ (Y m)
  let seqC : ℕ → ∀ p : Idx, C(K p.1, Y p.2) := fun n p ↦
    ⟨fun y ↦ ((u n).chart p.1).iteratedFDeriv p.2 y.val,
      (((u n).chart p.1).iteratedFDeriv p.2).continuous.comp continuous_subtypeVal⟩
  have hcomp_p : ∀ p : Idx, IsCompact (closure (range fun n ↦ seqC n p)) := fun p ↦ by
    refine ArzelaAscoli.isCompact_closure_range_of_equicontinuous ?_ fun y ↦ ?_
    · refine equicontinuous_of_holderWith (C := 3 * Bnn) hα fun n ↦ ?_
      have h1 := ((u n).chart p.1).holderWith_iteratedFDeriv_of_le hα1 p.2.is_le
      have h2 : 3 * ‖(u n).chart p.1‖₊ ≤ 3 * Bnn := by
        gcongr
        exact_mod_cast ((u n).norm_chart_le p.1).trans (hB n)
      have h3 : HolderWith (3 * Bnn) α (iteratedFDeriv ℝ p.2 ((u n).chart p.1 : E_d → ℝ)) :=
        h1.mono h2
      intro x z
      have hfx : seqC n p x = iteratedFDeriv ℝ p.2 ((u n).chart p.1 : E_d → ℝ) x.val :=
        (((u n).chart p.1).iteratedFDeriv_eq p.2 x.val).symm
      have hfz : seqC n p z = iteratedFDeriv ℝ p.2 ((u n).chart p.1 : E_d → ℝ) z.val :=
        (((u n).chart p.1).iteratedFDeriv_eq p.2 z.val).symm
      rw [hfx, hfz]
      exact h3 x.val z.val
    · refine ⟨closedBall (0 : Y p.2) B, isCompact_closedBall 0 B, fun n ↦ ?_⟩
      rw [mem_closedBall_zero_iff]
      change ‖((u n).chart p.1).iteratedFDeriv p.2 y.val‖ ≤ B
      rw [← ((u n).chart p.1).iteratedFDeriv_eq p.2 y.val]
      exact (((u n).chart p.1).norm_iteratedFDeriv_apply_le p.2.is_le y.val).trans
        (((u n).norm_chart_le p.1).trans (hB n))
  let Sprod : Set (∀ p : Idx, C(K p.1, Y p.2)) :=
    Set.univ.pi fun p ↦ closure (range fun n ↦ seqC n p)
  have hSprod : IsCompact Sprod := isCompact_univ_pi hcomp_p
  obtain ⟨gC, -, φ, hφ, hlimC⟩ := hSprod.tendsto_subseq fun n p _ ↦
    subset_closure (mem_range_self n)
  have hcauchy_bcf : ∀ i (m : Fin (k + 1)),
      CauchySeq (fun n ↦ ((u (φ n)).chart i).iteratedFDeriv m) := fun i m ↦ by
    have hlim_p : Tendsto (fun n ↦ seqC (φ n) (i, m)) atTop (𝓝 (gC (i, m))) :=
      (continuous_apply (i, m)).continuousAt.tendsto.comp hlimC
    have hc_p : CauchySeq (fun n ↦ seqC (φ n) (i, m)) := hlim_p.cauchySeq
    rw [Metric.cauchySeq_iff] at hc_p ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hc_p (ε / 2) (half_pos hε)
    refine ⟨N, fun a ha b hb ↦ ?_⟩
    have hdist_K : dist (seqC (φ a) (i, m)) (seqC (φ b) (i, m)) < ε / 2 := hN a ha b hb
    rw [dist_eq_norm]
    have hle : ‖((u (φ a)).chart i).iteratedFDeriv m - ((u (φ b)).chart i).iteratedFDeriv m‖ ≤
        ε / 2 := by
      refine (BoundedContinuousFunction.norm_le (half_pos hε).le).2 fun y ↦ ?_
      change ‖((u (φ a)).chart i).iteratedFDeriv m y - ((u (φ b)).chart i).iteratedFDeriv m y‖ ≤ _
      by_cases hy : y ∈ A.chartSupport i
      · rw [← dist_eq_norm]
        have hpt : dist (seqC (φ a) (i, m) (⟨y, hy⟩ : K i)) (seqC (φ b) (i, m) (⟨y, hy⟩ : K i)) ≤
            dist (seqC (φ a) (i, m)) (seqC (φ b) (i, m)) :=
          ContinuousMap.dist_apply_le_dist (⟨y, hy⟩ : K i)
        exact hpt.trans hdist_K.le
      · rw [← ((u (φ a)).chart i).iteratedFDeriv_eq m y,
          ← ((u (φ b)).chart i).iteratedFDeriv_eq m y,
          (u (φ a)).iteratedFDeriv_chart_eq_zero_of_notMem i m hy,
          (u (φ b)).iteratedFDeriv_chart_eq_zero_of_notMem i m hy, sub_self, norm_zero]
        exact (half_pos hε).le
    linarith
  have hex_G : ∀ i (m : Fin (k + 1)), ∃ G : E_d →ᵇ Y m,
      Tendsto (fun n ↦ ((u (φ n)).chart i).iteratedFDeriv m) atTop (𝓝 G) :=
    fun i m ↦ cauchySeq_tendsto_of_complete (hcauchy_bcf i m)
  choose G hG using hex_G
  have hG_fderiv : ∀ i (j : Fin k) (y : E_d),
      HasFDerivAt (G i j.castSucc : E_d → Y j.castSucc)
        ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ E_d) ℝ)
          (G i j.succ y)) y := fun i j y ↦ by
    let curryL :=
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ E_d) ℝ).toContinuousLinearEquiv
    have hclosed := TauCeti.isClosed_setOf_hasFDerivAt_comp (E := E_d) (Y := Y j.castSucc)
      (Z := Y j.succ) curryL curryL.toContinuousLinearMap.uniformContinuous
    have hmem : ∀ n, (((u (φ n)).chart i).iteratedFDeriv j.castSucc,
        ((u (φ n)).chart i).iteratedFDeriv j.succ) ∈
        {J : (E_d →ᵇ Y j.castSucc) × (E_d →ᵇ Y j.succ) |
          ∀ z, HasFDerivAt (J.1 : E_d → Y j.castSucc) (curryL (J.2 z)) z} := fun n z ↦ by
      have hcd := ((u (φ n)).chart i).contDiff
      have hd :=
        (hcd.differentiable_iteratedFDeriv (m := j) (by exact_mod_cast j.isLt) z).hasFDerivAt
      rw [fderiv_iteratedFDeriv, Function.comp_apply] at hd
      have h1 : (((u (φ n)).chart i).iteratedFDeriv j.castSucc : E_d → Y j.castSucc) =
          iteratedFDeriv ℝ j ((u (φ n)).chart i : E_d → ℝ) :=
        ((u (φ n)).chart i).coe_iteratedFDeriv j.castSucc
      have h2 : ((u (φ n)).chart i).iteratedFDeriv j.succ z =
          iteratedFDeriv ℝ (j + 1) ((u (φ n)).chart i : E_d → ℝ) z :=
        (((u (φ n)).chart i).iteratedFDeriv_eq j.succ z).symm
      rw [h1, h2]
      exact hd
    exact hclosed.mem_of_tendsto ((hG i j.castSucc).prodMk_nhds (hG i j.succ))
      (Eventually.of_forall hmem) y
  let wFun : Fin A.count → E_d → ℝ := fun i y ↦
    continuousMultilinearCurryFin0 ℝ E_d ℝ (G i 0 y)
  have hTaylor : ∀ i, HasFTaylorSeriesUpTo k (wFun i)
      (fun y m ↦ if h : m < k + 1 then G i ⟨m, h⟩ y else 0) := fun i ↦
    { zero_eq := fun y ↦ by
        change continuousMultilinearCurryFin0 ℝ E_d ℝ
            (if h : 0 < k + 1 then G i ⟨0, h⟩ y else 0) = wFun i y
        simp only [Nat.zero_lt_succ, ↓reduceDIte]
        rfl
      fderiv := fun m hm y ↦ by
        have hmk : m < k := by exact_mod_cast hm
        have hfun : (fun z ↦ if h : m < k + 1 then G i ⟨m, h⟩ z else 0) =
            (G i (⟨m, hmk⟩ : Fin k).castSucc : E_d → Y (⟨m, hmk⟩ : Fin k).castSucc) :=
          funext fun z ↦ by simp [Nat.lt_succ_of_lt hmk]
        rw [hfun]
        have hsucc : (if h : m + 1 < k + 1 then G i ⟨m + 1, h⟩ y else 0) =
            G i (⟨m, hmk⟩ : Fin k).succ y := by
          simp [Nat.succ_lt_succ hmk]
        rw [hsucc]
        exact hG_fderiv i ⟨m, hmk⟩ y
      cont := fun m hm ↦ by
        have hmk : m < k + 1 := by
          have : m ≤ k := by exact_mod_cast hm
          omega
        have hfun : (fun z ↦ if h : m < k + 1 then G i ⟨m, h⟩ z else 0) =
            (G i ⟨m, hmk⟩ : E_d → Y ⟨m, hmk⟩) :=
          funext fun z ↦ by simp [hmk]
        rw [hfun]
        exact (G i ⟨m, hmk⟩).continuous }
  have hiter_eq : ∀ i (m : Fin (k + 1)) (y : E_d),
      iteratedFDeriv ℝ m (wFun i) y = G i m y := fun i m y ↦ by
    rw [← (hTaylor i).eq_iteratedFDeriv (by exact_mod_cast m.is_le) y]
    simp [m.isLt]
  have hiter_k : ∀ i (y : E_d),
      iteratedFDeriv ℝ k (wFun i) y = G i (Fin.last k) y := fun i y ↦ by
    simpa only [Fin.val_last] using hiter_eq i (Fin.last k) y
  have hG_holder : ∀ i, HolderWith Bnn α (iteratedFDeriv ℝ k (wFun i)) := fun i ↦ by
    intro x y
    have hx : Tendsto (fun n ↦ ((u (φ n)).chart i).iteratedFDeriv (Fin.last k) x) atTop
        (𝓝 (G i (Fin.last k) x)) :=
      ((BoundedContinuousFunction.evalCLM ℝ x).continuous.tendsto _).comp (hG i (Fin.last k))
    have hy : Tendsto (fun n ↦ ((u (φ n)).chart i).iteratedFDeriv (Fin.last k) y) atTop
        (𝓝 (G i (Fin.last k) y)) :=
      ((BoundedContinuousFunction.evalCLM ℝ y).continuous.tendsto _).comp (hG i (Fin.last k))
    rw [hiter_k i x, hiter_k i y]
    refine le_of_tendsto (hx.edist hy) (Eventually.of_forall fun n ↦ ?_)
    have hnx : ((u (φ n)).chart i).iteratedFDeriv (Fin.last k) x =
        iteratedFDeriv ℝ k ((u (φ n)).chart i : E_d → ℝ) x := by
      simpa only [Fin.val_last] using (((u (φ n)).chart i).iteratedFDeriv_eq (Fin.last k) x).symm
    have hny : ((u (φ n)).chart i).iteratedFDeriv (Fin.last k) y =
        iteratedFDeriv ℝ k ((u (φ n)).chart i : E_d → ℝ) y := by
      simpa only [Fin.val_last] using (((u (φ n)).chart i).iteratedFDeriv_eq (Fin.last k) y).symm
    rw [hnx, hny]
    have hH := ((u (φ n)).chart i).memHolder_iteratedFDeriv.holderWith
    have hle : nnHolderNorm α (iteratedFDeriv ℝ k ((u (φ n)).chart i : E_d → ℝ)) ≤ Bnn := by
      exact_mod_cast (((u (φ n)).chart i).nnHolderNorm_iteratedFDeriv_le.trans
        (((u (φ n)).norm_chart_le i).trans (hB (φ n))))
    exact (hH.mono hle) x y
  let wChart : Fin A.count → CkHolderSpace k α E_d ℝ := fun i ↦
    CkHolderSpace.ofContDiff (wFun i) (hTaylor i).contDiff
      (fun m hm ↦ ⟨‖G i ⟨m, Nat.lt_succ_of_le hm⟩‖, fun y ↦ by
        rw [hiter_eq i ⟨m, Nat.lt_succ_of_le hm⟩ y]
        exact (G i ⟨m, Nat.lt_succ_of_le hm⟩).norm_coe_le_norm y⟩)
      (hG_holder i).memHolder
  have hwChart_coe : ∀ i, (wChart i : E_d → ℝ) = wFun i := fun i ↦
    funext fun y ↦ by dsimp [wChart]; rw [CkHolderSpace.coe_ofContDiff]
  have hwChart_iter : ∀ i (m : Fin (k + 1)), (wChart i).iteratedFDeriv m = G i m := fun i m ↦ by
    ext y
    rw [← (wChart i).iteratedFDeriv_eq m y, hwChart_coe i, hiter_eq i m y]
  have hwChart_pt : ∀ i y, Tendsto (fun n ↦ (u (φ n)).chart i y) atTop (𝓝 (wChart i y)) :=
    fun i y ↦ by
      have h0 := ((BoundedContinuousFunction.evalCLM ℝ y).continuous.tendsto _).comp (hG i 0)
      have h1 := ((continuousMultilinearCurryFin0 ℝ E_d ℝ).continuous.tendsto _).comp h0
      refine h1.congr' (Eventually.of_forall fun n ↦ ?_) |>.trans ?_
      · change continuousMultilinearCurryFin0 ℝ E_d ℝ
          (((u (φ n)).chart i).iteratedFDeriv 0 y) = (u (φ n)).chart i y
        have h0eq : ((u (φ n)).chart i).iteratedFDeriv 0 y =
            iteratedFDeriv ℝ 0 ((u (φ n)).chart i : E_d → ℝ) y := by
          simpa only [Fin.val_zero] using (((u (φ n)).chart i).iteratedFDeriv_eq 0 y).symm
        rw [h0eq, continuousMultilinearCurryFin0_apply]
        exact iteratedFDeriv_zero_apply (𝕜 := ℝ) ![]
      · have hval : wChart i y = continuousMultilinearCurryFin0 ℝ E_d ℝ (G i 0 y) := by
          rw [hwChart_coe i]
        simp only [BoundedContinuousFunction.evalCLM_apply, hval]
        exact le_rfl
  have hw_cons : ∀ i y, wChart i y = A.loc (A.reassemble fun j ↦ (wChart j : E_d → ℝ)) i y := by
    intro i y
    have hL : Tendsto (fun n ↦ (u (φ n)).chart i y) atTop (𝓝 (wChart i y)) := hwChart_pt i y
    have hR : Tendsto (fun n ↦ A.loc (A.reassemble fun j ↦ ((u (φ n)).chart j : E_d → ℝ)) i y)
        atTop (𝓝 (A.loc (A.reassemble fun j ↦ (wChart j : E_d → ℝ)) i y)) := by
      simp_rw [A.loc_eq_partitionChart_mul]
      refine tendsto_const_nhds.mul ?_
      simp_rw [A.reassemble_apply]
      refine tendsto_finsetSum _ fun j _ ↦ ?_
      by_cases hx : chartInvMap (I := I) (A.center i) y ∈ A.chartOpen3 j
      · simp_rw [A.pushforward_of_mem j _ hx]
        exact hwChart_pt j _
      · simp_rw [A.pushforward_of_notMem j _ hx]
        exact tendsto_const_nhds
    have hEq : (fun n ↦ (u (φ n)).chart i y) =
        (fun n ↦ A.loc (A.reassemble fun j ↦ ((u (φ n)).chart j : E_d → ℝ)) i y) :=
      funext fun n ↦ (u (φ n)).property i y
    rw [hEq] at hL
    exact tendsto_nhds_unique hL hR
  let w : ManifoldCkHolder k A α := ManifoldCkHolder.mk wChart hw_cons
  have hw_norm : ‖w‖ ≤ B := by
    refine ManifoldCkHolder.norm_le hB0 fun i ↦ ?_
    rw [ManifoldCkHolder.chart_mk, CkHolderSpace.norm_eq]
    have hsum_tend : Tendsto (fun n ↦ ∑ m : Fin (k + 1), ‖((u (φ n)).chart i).iteratedFDeriv m‖)
        atTop (𝓝 (∑ m : Fin (k + 1), ‖(wChart i).iteratedFDeriv m‖)) :=
      tendsto_finsetSum _ fun m _ ↦ by
        rw [hwChart_iter i m]
        exact (hG i m).norm
    have hsemi_le : ∀ x y, dist (iteratedFDeriv ℝ k (wChart i : E_d → ℝ) x)
        (iteratedFDeriv ℝ k (wChart i : E_d → ℝ) y) ≤
        max 0 (B - ∑ m : Fin (k + 1), ‖(wChart i).iteratedFDeriv m‖) * dist x y ^ (α : ℝ) := by
      intro x y
      have hD : Tendsto (fun n ↦ dist (((u (φ n)).chart i).iteratedFDeriv (Fin.last k) x)
          (((u (φ n)).chart i).iteratedFDeriv (Fin.last k) y)) atTop
          (𝓝 (dist (iteratedFDeriv ℝ k (wChart i : E_d → ℝ) x)
            (iteratedFDeriv ℝ k (wChart i : E_d → ℝ) y))) := by
        have hx : Tendsto (fun n ↦ ((u (φ n)).chart i).iteratedFDeriv (Fin.last k) x) atTop
            (𝓝 (G i (Fin.last k) x)) :=
          ((BoundedContinuousFunction.evalCLM ℝ x).continuous.tendsto _).comp (hG i (Fin.last k))
        have hy : Tendsto (fun n ↦ ((u (φ n)).chart i).iteratedFDeriv (Fin.last k) y) atTop
            (𝓝 (G i (Fin.last k) y)) :=
          ((BoundedContinuousFunction.evalCLM ℝ y).continuous.tendsto _).comp (hG i (Fin.last k))
        have h1 := hx.dist hy
        rw [hwChart_coe i, hiter_k i x, hiter_k i y]
        exact h1
      have hR : Tendsto (fun n ↦ (B - ∑ m : Fin (k + 1), ‖((u (φ n)).chart i).iteratedFDeriv m‖) *
          dist x y ^ (α : ℝ)) atTop
          (𝓝 ((B - ∑ m : Fin (k + 1), ‖(wChart i).iteratedFDeriv m‖) * dist x y ^ (α : ℝ))) :=
        (tendsto_const_nhds.sub hsum_tend).mul tendsto_const_nhds
      have hle_raw := le_of_tendsto_of_tendsto hD hR (Eventually.of_forall fun n ↦ ?_)
      · exact hle_raw.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
      · dsimp only
        have hnx : ((u (φ n)).chart i).iteratedFDeriv (Fin.last k) x =
            iteratedFDeriv ℝ k ((u (φ n)).chart i : E_d → ℝ) x := by
          simpa only [Fin.val_last] using
            (((u (φ n)).chart i).iteratedFDeriv_eq (Fin.last k) x).symm
        have hny : ((u (φ n)).chart i).iteratedFDeriv (Fin.last k) y =
            iteratedFDeriv ℝ k ((u (φ n)).chart i : E_d → ℝ) y := by
          simpa only [Fin.val_last] using
            (((u (φ n)).chart i).iteratedFDeriv_eq (Fin.last k) y).symm
        rw [hnx, hny]
        have hHn := ((u (φ n)).chart i).memHolder_iteratedFDeriv.holderWith.dist_le x y
        have hnorm_n := ((u (φ n)).norm_chart_le i).trans (hB (φ n))
        rw [CkHolderSpace.norm_eq] at hnorm_n
        have hsub : (nnHolderNorm α (iteratedFDeriv ℝ k ((u (φ n)).chart i : E_d → ℝ)) : ℝ) ≤
            B - ∑ m : Fin (k + 1), ‖((u (φ n)).chart i).iteratedFDeriv m‖ := by linarith
        exact hHn.trans (mul_le_mul_of_nonneg_right hsub (by positivity))
    have hsum_le : ∑ m : Fin (k + 1), ‖(wChart i).iteratedFDeriv m‖ ≤ B := by
      refine le_of_tendsto hsum_tend (Eventually.of_forall fun n ↦ ?_)
      have hnorm_n := ((u (φ n)).norm_chart_le i).trans (hB (φ n))
      rw [CkHolderSpace.norm_eq] at hnorm_n
      have h0 : 0 ≤ (nnHolderNorm α (iteratedFDeriv ℝ k ((u (φ n)).chart i : E_d → ℝ)) : ℝ) :=
        NNReal.coe_nonneg _
      linarith
    have hHfin : HolderWith (B - ∑ m : Fin (k + 1), ‖(wChart i).iteratedFDeriv m‖).toNNReal α
        (iteratedFDeriv ℝ k (wChart i : E_d → ℝ)) := by
      rw [← holderOnWith_univ]
      refine HolderOnWith.of_dist_le fun x _ y _ ↦ ?_
      have := hsemi_le x y
      rwa [max_eq_right (sub_nonneg.2 hsum_le),
        ← Real.coe_toNNReal _ (sub_nonneg.2 hsum_le)] at this
    have hnn : (nnHolderNorm α (iteratedFDeriv ℝ k (wChart i : E_d → ℝ)) : ℝ) ≤
        B - ∑ m : Fin (k + 1), ‖(wChart i).iteratedFDeriv m‖ := by
      have h := hHfin.nnholderNorm_le
      have h' : (nnHolderNorm α (iteratedFDeriv ℝ k (wChart i : E_d → ℝ)) : ℝ) ≤
          ((B - ∑ m : Fin (k + 1), ‖(wChart i).iteratedFDeriv m‖).toNNReal : ℝ) := by
        exact_mod_cast h
      rwa [Real.coe_toNNReal _ (sub_nonneg.2 hsum_le)] at h'
    linarith
  have hunif : TendstoUniformly (fun n ↦ (u (φ n) : M → ℝ)) (w : M → ℝ) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have hchart0 : ∀ j : Fin A.count, ∀ᶠ n in atTop,
        ‖((u (φ n)).chart j).iteratedFDeriv 0 - (w.chart j).iteratedFDeriv 0‖ <
          ε / (A.count + 1 : ℝ) := fun j ↦ by
      have ht : ∀ᶠ n in atTop,
          dist (((u (φ n)).chart j).iteratedFDeriv 0) (G j 0) < ε / (A.count + 1 : ℝ) :=
        (Metric.tendsto_nhds.1 (hG j 0)) (ε / (A.count + 1 : ℝ)) (by positivity)
      filter_upwards [ht] with n hn
      rwa [← dist_eq_norm, ManifoldCkHolder.chart_mk, hwChart_iter j 0]
    filter_upwards [Filter.eventually_all.2 hchart0] with n hn x
    rw [dist_comm, dist_eq_norm, Real.norm_eq_abs]
    have hdiff : (u (φ n)) x - w x =
        ∑ j : Fin A.count, A.pushforward j (fun y ↦ (u (φ n)).chart j y - w.chart j y) x := by
      change ManifoldCkHolder.toFun (u (φ n)) x - ManifoldCkHolder.toFun w x = _
      rw [ManifoldCkHolder.toFun, ManifoldCkHolder.toFun, A.reassemble_apply, A.reassemble_apply,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hx : x ∈ A.chartOpen3 j
      · rw [A.pushforward_of_mem j _ hx, A.pushforward_of_mem j _ hx, A.pushforward_of_mem j _ hx]
      · rw [A.pushforward_of_notMem j _ hx, A.pushforward_of_notMem j _ hx,
          A.pushforward_of_notMem j _ hx, sub_self]
    rw [hdiff]
    calc |∑ j : Fin A.count, A.pushforward j (fun y ↦ (u (φ n)).chart j y - w.chart j y) x|
        ≤ ∑ j : Fin A.count,
            |A.pushforward j (fun y ↦ (u (φ n)).chart j y - w.chart j y) x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin A.count, (ε / (A.count + 1 : ℝ)) := Finset.sum_le_sum fun j _ ↦ by
          by_cases hx : x ∈ A.chartOpen3 j
          · rw [A.pushforward_of_mem j _ hx]
            have hsub :=
              ((u (φ n) - w).chart j).norm_apply_le_iteratedFDeriv_zero (A.chartCoord j x)
            have heq : (u (φ n) - w).chart j = (u (φ n)).chart j - w.chart j :=
              ManifoldCkHolder.chart_sub (u (φ n)) w j
            have h0 : ((u (φ n)).chart j - w.chart j).iteratedFDeriv 0 =
                ((u (φ n)).chart j).iteratedFDeriv 0 - (w.chart j).iteratedFDeriv 0 := by
              rw [sub_eq_add_neg, CkHolderSpace.iteratedFDeriv_add, ← neg_one_smul ℝ,
                CkHolderSpace.iteratedFDeriv_smul, neg_one_smul, ← sub_eq_add_neg]
            rw [heq, h0] at hsub
            have hsub' : |(u (φ n)).chart j (A.chartCoord j x) - w.chart j (A.chartCoord j x)| ≤
                ‖((u (φ n)).chart j).iteratedFDeriv 0 - (w.chart j).iteratedFDeriv 0‖ := by
              have hval : ((u (φ n)).chart j - w.chart j) (A.chartCoord j x) =
                  (u (φ n)).chart j (A.chartCoord j x) - w.chart j (A.chartCoord j x) := by
                rw [sub_eq_add_neg, ← neg_one_smul ℝ (w.chart j), CkHolderSpace.coe_add,
                  Pi.add_apply, CkHolderSpace.coe_smul, Pi.smul_apply, neg_one_smul,
                  ← sub_eq_add_neg]
              rw [← hval, ← Real.norm_eq_abs]
              exact hsub
            exact hsub'.trans (hn j).le
          · rw [A.pushforward_of_notMem j _ hx, abs_zero]
            positivity
      _ = A.count * (ε / (A.count + 1 : ℝ)) := by simp
      _ < ε := by
          have hpos : (0 : ℝ) < A.count + 1 := by positivity
          rw [mul_div_assoc', div_lt_iff₀ hpos]
          nlinarith
  exact ⟨w, φ, hφ, hw_norm,
    fun i m ↦ by rw [ManifoldCkHolder.chart_mk, hwChart_iter i m]; exact hG i m, hunif⟩

/-- **Smooth approximation in `ManifoldCkHolder 0 A α`**: every `f : ManifoldCkHolder 0 A α`
(`0 < α ≤ 1`) is the uniform limit of a sequence of smooth functions `φ_n : C^∞⟮I, M; ℝ⟯` whose
`ManifoldCkHolder 0 A α` norms are uniformly bounded. -/
theorem ManifoldCkHolder.exists_smooth_approx [IsManifold I ∞ M] [T2Space M]
    {A : ManifoldAtlas I M} {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1)
    (f : ManifoldCkHolder 0 A α) :
    ∃ (φ : ℕ → C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) (C : ℝ),
      (∀ n, ‖ManifoldCkHolder.ofSmooth (k := 0) A hα1 (φ n)‖ ≤ C) ∧
      TendstoUniformly (fun n ↦ (φ n : M → ℝ)) (f : M → ℝ) atTop := by
  let E_d := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let ρ : Fin A.count → ℕ → ContDiffBump (0 : E_d) := fun j n ↦
    ContDiffBump.shrinking (A.radius_pos j) n
  let g : Fin A.count → ℕ → E_d → ℝ := fun j n ↦
    (ρ j n).normed volume ⋆[lsmul ℝ ℝ, volume] (f.chart j : E_d → ℝ)
  have hg_cd : ∀ j n, ContDiff ℝ ∞ (g j n) := fun j n ↦
    (ρ j n).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
      (ρ j n).contDiff_normed (f.chart j).contDiff.continuous.locallyIntegrable
  have hg_supp : ∀ j n, tsupport (g j n) ⊆ A.chartClosedBall2 j := fun j n y hy ↦ by
    have h1 := (ρ j n).tsupport_normed_convolution_subset (μ := volume) hy
    rcases h1 with ⟨a, ha, b, hb, rfl⟩
    have ha' : ‖a‖ ≤ A.radius j := by
      rw [mem_closedBall, dist_zero_right] at ha
      exact ha.trans (by
        rw [ContDiffBump.rOut_shrinking]
        exact div_le_self (A.radius_pos j).le (by linarith [Nat.cast_nonneg (α := ℝ) n]))
    have hb' : b ∈ A.chartBall j :=
      A.chartSupport_subset_chartBall j ((f.tsupport_chart_subset j) hb)
    rw [A.mem_chartClosedBall2, dist_eq_norm]
    have hsplit : a + b - A.chartOrigin j = a + (b - A.chartOrigin j) := by abel
    rw [hsplit]
    have hb_norm : ‖b - A.chartOrigin j‖ < A.radius j := by
      simpa [dist_eq_norm] using (A.mem_chartBall j).1 hb'
    calc ‖a + (b - A.chartOrigin j)‖ ≤ ‖a‖ + ‖b - A.chartOrigin j‖ := norm_add_le _ _
      _ ≤ A.radius j + A.radius j := add_le_add ha' hb_norm.le
      _ = 2 * A.radius j := by ring
  have hg_bd : ∀ j n y, ‖g j n y‖ ≤ ‖f.chart j‖ := fun j n y ↦
    (ρ j n).norm_normed_convolution_le (M := ‖f.chart j‖)
      (Eventually.of_forall fun z ↦ (f.chart j).norm_apply_le z) y
  have hg_holder : ∀ j n, HolderWith ‖f.chart j‖₊ α (g j n) := fun j n ↦ by
    have hInt : ∫ z : E_d, ‖(ρ j n).normed volume z‖ = 1 := by
      have heq : (fun z : E_d ↦ ‖(ρ j n).normed volume z‖) = (ρ j n).normed volume :=
        funext fun z ↦ Real.norm_of_nonneg ((ρ j n).nonneg_normed z)
      rw [heq]
      exact (ρ j n).integral_normed
    have hfH : HolderWith ‖f.chart j‖₊ α (f.chart j : E_d → ℝ) := by
      have h1 := (c0HolderEquiv α E_d ℝ (f.chart j)).holderWith_nnnorm
      have hnorm : ‖c0HolderEquiv α E_d ℝ (f.chart j)‖₊ = ‖f.chart j‖₊ := by
        rw [← NNReal.coe_inj, coe_nnNorm, coe_nnNorm, (c0HolderEquiv α E_d ℝ).norm_map]
      rw [hnorm] at h1
      convert h1 using 1
      funext y
      exact (c0HolderEquiv_apply (f.chart j) y).symm
    have h := holderWith_integral_kernel_smul_sub (μ := volume) (ρ j n).integrable_normed hα hfH
    have heq : g j n = fun w ↦ ∫ z, (ρ j n).normed volume z • (f.chart j) (w - z) := by
      funext w
      dsimp only [g]
      rw [convolution_def]
      rfl
    rw [heq]
    simpa only [hInt, Real.toNNReal_one, one_mul] using h
  have hg_unif : ∀ j, TendstoUniformly (g j) (f.chart j : E_d → ℝ) atTop := fun j ↦ by
    have hfH : HolderWith ‖f.chart j‖₊ α (f.chart j : E_d → ℝ) := by
      have h1 := (c0HolderEquiv α E_d ℝ (f.chart j)).holderWith_nnnorm
      have hnorm : ‖c0HolderEquiv α E_d ℝ (f.chart j)‖₊ = ‖f.chart j‖₊ := by
        rw [← NNReal.coe_inj, coe_nnNorm, coe_nnNorm, (c0HolderEquiv α E_d ℝ).norm_map]
      rw [hnorm] at h1
      convert h1 using 1
      funext y
      exact (c0HolderEquiv_apply (f.chart j) y).symm
    exact ContDiffBump.tendstoUniformly_normed_convolution
      (ContDiffBump.tendsto_rOut_shrinking (A.radius_pos j)) (hfH.uniformContinuous hα)
  let gSupp : ℕ → ∀ j, supportedHolderSubmodule (Y := ℝ) α (A.chartClosedBall2 j) := fun n j ↦
    ⟨HolderSpace.ofBoundedContinuousFunction
      (BoundedContinuousFunction.ofNormedAddCommGroup (g j n) (hg_cd j n).continuous
        ‖f.chart j‖ (hg_bd j n))
      (by simpa using (hg_holder j n).memHolder),
    mem_supportedHolderSubmodule_iff.2 fun y hy ↦ by
      rw [HolderSpace.ofBoundedContinuousFunction_apply]
      change g j n y = 0
      exact image_eq_zero_of_notMem_tsupport fun h ↦ hy (hg_supp j n h)⟩
  have hgSupp_coe : ∀ n j, ((gSupp n j : HolderSpace α E_d ℝ) : E_d → ℝ) = g j n := fun n j ↦
    funext fun y ↦ by
      dsimp [gSupp]
      rw [HolderSpace.ofBoundedContinuousFunction_apply]
      rfl
  have hgSupp_norm : ∀ n, ‖gSupp n‖ ≤ 2 * ‖f‖ := fun n ↦ by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j ↦ ?_
    change ‖(gSupp n j : HolderSpace α E_d ℝ)‖ ≤ 2 * ‖f‖
    have hbd' : ∀ y, ‖(gSupp n j : HolderSpace α E_d ℝ) y‖ ≤ ‖f.chart j‖ := fun y ↦ by
      rw [hgSupp_coe n j]
      exact hg_bd j n y
    have hH' : HolderWith ‖f.chart j‖₊ α ((gSupp n j : HolderSpace α E_d ℝ) : E_d → ℝ) := by
      rw [hgSupp_coe n j]
      exact hg_holder j n
    have h1 := HolderSpace.norm_le_of_norm_le_of_holderWith (f := (gSupp n j : HolderSpace α E_d ℝ))
      (M := ‖f.chart j‖) (K := ‖f.chart j‖₊) (norm_nonneg _) hbd' hH'
    rw [coe_nnNorm] at h1
    have h2 : ‖f.chart j‖ ≤ ‖f‖ := f.norm_chart_le j
    linarith
  let φFun : ℕ → M → ℝ := fun n x ↦ ∑ j : Fin A.count, A.pushforward j (g j n) x
  have hφ_md : ∀ n, ContMDiff I 𝓘(ℝ, ℝ) ∞ (φFun n) := fun n ↦
    ContMDiff.sum fun j _ ↦ A.pushforward_contMDiff le_rfl j (A.isCompact_chartClosedBall2 j)
      (A.chartClosedBall2_subset_chartBall3 j) (hg_cd j n)
      fun y hy ↦ image_eq_zero_of_notMem_tsupport fun h ↦ hy (hg_supp j n h)
  let φ : ℕ → C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯ := fun n ↦ ⟨φFun n, hφ_md n⟩
  let P := ManifoldCkHolder.ofSupportedPieces A A.chartClosedBall2 A.isCompact_chartClosedBall2
    A.chartClosedBall2_subset_chartBall3 α hα1
  refine ⟨φ, ‖P‖ * (2 * ‖f‖), fun n ↦ ?_, ?_⟩
  · have heq : ManifoldCkHolder.ofSmooth (k := 0) A hα1 (φ n) = P (gSupp n) := by
      ext x
      rw [ManifoldCkHolder.ofSmooth_apply, ManifoldCkHolder.ofSupportedPieces_apply]
      change ∑ j : Fin A.count, A.pushforward j (g j n) x = _
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hgSupp_coe n j]
    rw [heq]
    exact (P.le_opNorm (gSupp n)).trans (mul_le_mul_of_nonneg_left (hgSupp_norm n) (norm_nonneg P))
  · rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have hgj : ∀ j : Fin A.count, ∀ᶠ n in atTop, ∀ y : E_d,
        dist (f.chart j y) (g j n y) < ε / (A.count + 1 : ℝ) := fun j ↦
      (Metric.tendstoUniformly_iff.1 (hg_unif j)) (ε / (A.count + 1 : ℝ)) (by positivity)
    filter_upwards [Filter.eventually_all.2 hgj] with n hn x
    rw [dist_eq_norm, Real.norm_eq_abs]
    have hdiff : f x - φ n x =
        ∑ j : Fin A.count, A.pushforward j (fun y ↦ f.chart j y - g j n y) x := by
      change ManifoldCkHolder.toFun f x - φFun n x = _
      rw [ManifoldCkHolder.toFun, A.reassemble_apply]
      dsimp only [φFun]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hx : x ∈ A.chartOpen3 j
      · rw [A.pushforward_of_mem j _ hx, A.pushforward_of_mem j _ hx, A.pushforward_of_mem j _ hx]
      · rw [A.pushforward_of_notMem j _ hx, A.pushforward_of_notMem j _ hx,
          A.pushforward_of_notMem j _ hx, sub_self]
    rw [hdiff]
    calc |∑ j : Fin A.count, A.pushforward j (fun y ↦ f.chart j y - g j n y) x|
        ≤ ∑ j : Fin A.count, |A.pushforward j (fun y ↦ f.chart j y - g j n y) x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin A.count, (ε / (A.count + 1 : ℝ)) := Finset.sum_le_sum fun j _ ↦ by
          by_cases hx : x ∈ A.chartOpen3 j
          · rw [A.pushforward_of_mem j _ hx]
            simpa [dist_eq_norm, Real.norm_eq_abs] using (hn j (A.chartCoord j x)).le
          · rw [A.pushforward_of_notMem j _ hx, abs_zero]
            positivity
      _ = A.count * (ε / (A.count + 1 : ℝ)) := by simp
      _ < ε := by
          have hpos : (0 : ℝ) < A.count + 1 := by positivity
          rw [mul_div_assoc', div_lt_iff₀ hpos]
          nlinarith

end CompactnessAndApprox

end TauCeti.Manifold
