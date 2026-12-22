module

public import PaperLib.Geometry.GeometricFlowsMinMax.DeTurckAtlas

import PaperLib.Analysis.ParabolicEllipticSchauder.Stationary

/-!
# Global Parabolic Tensor Banach Spaces for Ricci–DeTurck Flow

On top of a `DeTurckAtlas` on a compact boundaryless smooth Riemannian manifold `(M, g₀)`, this
module builds the closed Banach submodules `TensorX` (`C^{2+α, 1+α/2}` symmetric `(0, 2)`-tensors
with zero initial trace) and `TensorY` (`C^{α, α/2}` symmetric `(0, 2)`-tensors), together with
time-uniform pullback, reconstruction (`recX`, `recY`), and re-gluing (`glueXRaw`, `glueYRaw`)
operators.
-/

public noncomputable section

open Bundle CovariantDerivative Set Filter Topology Module TauCeti ParabolicSpaceTime
open scoped NNReal ENNReal BoundedContinuousFunction ContDiff Manifold Matrix

namespace TauCeti.Manifold

section TensorSpacesSection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M]

namespace DeTurckAtlas

variable {g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
  (A : DeTurckAtlas I M g₀)

private theorem opNorm_pi3_le {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    (L : ι₁ → ι₂ → ι₃ → X →L[ℝ] Y) {C : ℝ} (hC : 0 ≤ C) (hL : ∀ i j k, ‖L i j k‖ ≤ C) :
    ‖ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦
      ContinuousLinearMap.pi fun k ↦ L i j k‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x ↦ ?_
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hC (norm_nonneg x))]; intro i
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hC (norm_nonneg x))]; intro j
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hC (norm_nonneg x))]; intro k
  exact (L i j k).le_of_opNorm_le (hL i j k) x

/-! ### 5. Closed Banach Submodules `TensorX` and `TensorY` -/

section TensorSpaces

/-- Ambient `C^{2+α, 1+α/2}` chart-component product space over `[0, T]`. -/
abbrev AmbX {T : ℝ} (hT : 0 < T) : Type _ :=
  Fin A.N → Fin A.n → Fin A.n →
    ParabolicC2HolderSpace dtAlpha (EuclideanSpace ℝ (Fin A.n)) ℝ hT

/-- Ambient `C^{α, α/2}` chart-component product space over `[0, T]`. -/
abbrev AmbY {T : ℝ} (_hT : 0 < T) : Type _ :=
  Fin A.N → Fin A.n → Fin A.n →
    HolderSpace dtAlpha (slab (E := EuclideanSpace ℝ (Fin A.n)) 0 T) ℝ

/-- Component projection on `AmbX`. -/
def projAmbX {T : ℝ} (hT : 0 < T) (r : Fin A.N) (a c : Fin A.n) :
    A.AmbX hT →L[ℝ] ParabolicC2HolderSpace dtAlpha (EuclideanSpace ℝ (Fin A.n)) ℝ hT :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin A.n ↦
      ParabolicC2HolderSpace dtAlpha (EuclideanSpace ℝ (Fin A.n)) ℝ hT) c).comp
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin A.n ↦ Fin A.n →
        ParabolicC2HolderSpace dtAlpha (EuclideanSpace ℝ (Fin A.n)) ℝ hT) a).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin A.N ↦ Fin A.n → Fin A.n →
          ParabolicC2HolderSpace dtAlpha (EuclideanSpace ℝ (Fin A.n)) ℝ hT) r))

@[simp]
theorem projAmbX_apply {T : ℝ} (hT : 0 < T) (r : Fin A.N) (a c : Fin A.n) (u : A.AmbX hT) :
    A.projAmbX hT r a c u = u r a c := by rfl

/-- Component projection on `AmbY`. -/
def projAmbY {T : ℝ} (hT : 0 < T) (r : Fin A.N) (a c : Fin A.n) :
    A.AmbY hT →L[ℝ] HolderSpace dtAlpha (slab (E := EuclideanSpace ℝ (Fin A.n)) 0 T) ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin A.n ↦
      HolderSpace dtAlpha (slab (E := EuclideanSpace ℝ (Fin A.n)) 0 T) ℝ) c).comp
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin A.n ↦ Fin A.n →
        HolderSpace dtAlpha (slab (E := EuclideanSpace ℝ (Fin A.n)) 0 T) ℝ) a).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin A.N ↦ Fin A.n → Fin A.n →
          HolderSpace dtAlpha (slab (E := EuclideanSpace ℝ (Fin A.n)) 0 T) ℝ) r))

@[simp]
theorem projAmbY_apply {T : ℝ} (hT : 0 < T) (r : Fin A.N) (a c : Fin A.n) (f : A.AmbY hT) :
    A.projAmbY hT r a c f = f r a c := by rfl

/-- Closed submodule `X_T ⊆ AmbX` of symmetric, zero-initial-trace, overlap-compatible
chart-cutoff `(0, 2)`-tensors in `ParabolicC2HolderSpace`. -/
def TensorXSub {T : ℝ} (hT : 0 < T) : Submodule ℝ (A.AmbX hT) where
  carrier := {u |
    (∀ r j k, u r j k = u r k j) ∧
    (∀ r j k z, u r j k (slabMk z ⟨0, left_mem_Icc.2 hT.le⟩) = 0) ∧
    (∀ r j k z t, z ∉ tsupport (A.χ r) → u r j k (slabMk z t) = 0) ∧
    (∀ r s y, y ∈ A.U r → y ∈ A.U s → ∀ j k t,
      A.χ r (A.φ r y) * u s j k (slabMk (A.φ s y) t) =
      A.χ s (A.φ s y) * ∑ a : Fin A.n, ∑ c : Fin A.n,
        A.J r s (A.φ s y) a j * A.J r s (A.φ s y) c k * u r a c (slabMk (A.φ r y) t))}
  zero_mem' := by
    refine ⟨fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ by simp, fun _ _ _ _ _ _ ↦ by simp,
      fun _ _ _ _ _ _ _ _ ↦ by simp⟩
  add_mem' := by
    intro u v hu hv
    refine ⟨fun r j k ↦ by simp [hu.1 r j k, hv.1 r j k],
      fun r j k z ↦ by simp [hu.2.1 r j k z, hv.2.1 r j k z],
      fun r j k z t hz ↦ by simp [hu.2.2.1 r j k z t hz, hv.2.2.1 r j k z t hz],
      fun r s y hr hs j k t ↦ ?_⟩
    simp only [Pi.add_apply, ParabolicC2HolderSpace.add_apply, mul_add]
    rw [hu.2.2.2 r s y hr hs j k t, hv.2.2.2 r s y hr hs j k t, ← mul_add]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_add_distrib]
  smul_mem' := by
    intro c u hu
    refine ⟨fun r j k ↦ by simp [hu.1 r j k],
      fun r j k z ↦ by simp [hu.2.1 r j k z],
      fun r j k z t hz ↦ by simp [hu.2.2.1 r j k z t hz],
      fun r s y hr hs j k t ↦ ?_⟩
    simp only [Pi.smul_apply, ParabolicC2HolderSpace.smul_apply, smul_eq_mul]
    have h1 := congrArg (c * ·) (hu.2.2.2 r s y hr hs j k t)
    calc A.χ r (A.φ r y) * (c * u s j k (slabMk (A.φ s y) t))
        = c * (A.χ r (A.φ r y) * u s j k (slabMk (A.φ s y) t)) := by ring
      _ = c * (A.χ s (A.φ s y) * ∑ a, ∑ d,
            A.J r s (A.φ s y) a j * A.J r s (A.φ s y) d k * u r a d (slabMk (A.φ r y) t)) := h1
      _ = A.χ s (A.φ s y) * ∑ a, ∑ d,
            A.J r s (A.φ s y) a j * A.J r s (A.φ s y) d k *
              (c * u r a d (slabMk (A.φ r y) t)) := by
          rw [mul_left_comm, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ ↦ by ring

/-- Closed submodule `Y_T ⊆ AmbY` of symmetric, overlap-compatible chart-cutoff `(0, 2)`-tensors
in `HolderSpace`. -/
def TensorYSub {T : ℝ} (hT : 0 < T) : Submodule ℝ (A.AmbY hT) where
  carrier := {f |
    (∀ r j k, f r j k = f r k j) ∧
    (∀ r j k z t, z ∉ tsupport (A.χ r) → f r j k (slabMk z t) = 0) ∧
    (∀ r s y, y ∈ A.U r → y ∈ A.U s → ∀ j k t,
      A.χ r (A.φ r y) * f s j k (slabMk (A.φ s y) t) =
      A.χ s (A.φ s y) * ∑ a : Fin A.n, ∑ c : Fin A.n,
        A.J r s (A.φ s y) a j * A.J r s (A.φ s y) c k * f r a c (slabMk (A.φ r y) t))}
  zero_mem' := ⟨fun _ _ _ ↦ rfl, fun _ _ _ _ _ _ ↦ by simp, fun _ _ _ _ _ _ _ _ ↦ by simp⟩
  add_mem' := by
    intro u v hu hv
    refine ⟨fun r j k ↦ by simp [hu.1 r j k, hv.1 r j k],
      fun r j k z t hz ↦ by simp [hu.2.1 r j k z t hz, hv.2.1 r j k z t hz],
      fun r s y hr hs j k t ↦ ?_⟩
    simp only [Pi.add_apply, HolderSpace.add_apply, mul_add]
    rw [hu.2.2 r s y hr hs j k t, hv.2.2 r s y hr hs j k t, ← mul_add]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_add_distrib]
  smul_mem' := by
    intro c u hu
    refine ⟨fun r j k ↦ by simp [hu.1 r j k],
      fun r j k z t hz ↦ by simp [hu.2.1 r j k z t hz],
      fun r s y hr hs j k t ↦ ?_⟩
    simp only [Pi.smul_apply, HolderSpace.smul_apply, smul_eq_mul]
    have h1 := congrArg (c * ·) (hu.2.2 r s y hr hs j k t)
    calc A.χ r (A.φ r y) * (c * u s j k (slabMk (A.φ s y) t))
        = c * (A.χ r (A.φ r y) * u s j k (slabMk (A.φ s y) t)) := by ring
      _ = c * (A.χ s (A.φ s y) * ∑ a, ∑ d,
            A.J r s (A.φ s y) a j * A.J r s (A.φ s y) d k * u r a d (slabMk (A.φ r y) t)) := h1
      _ = A.χ s (A.φ s y) * ∑ a, ∑ d,
            A.J r s (A.φ s y) a j * A.J r s (A.φ s y) d k *
              (c * u r a d (slabMk (A.φ r y) t)) := by
          rw [mul_left_comm, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ ↦ by ring

theorem isClosed_tensorXSub {T : ℝ} (hT : 0 < T) :
    IsClosed (A.TensorXSub hT : Set (A.AmbX hT)) := by
  have hev (r : Fin A.N) (j k : Fin A.n)
      (p : slab (E := EuclideanSpace ℝ (Fin A.n)) 0 T) :
      Continuous (fun u : A.AmbX hT ↦ u r j k p) :=
    ((BoundedContinuousFunction.evalCLM ℝ p).continuous.comp
      ParabolicC2HolderSpace.valueL.continuous).comp (A.projAmbX hT r j k).continuous
  have h1 : IsClosed {u : A.AmbX hT | ∀ r j k, u r j k = u r k j} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun r ↦ isClosed_iInter fun j ↦ isClosed_iInter fun k ↦
      isClosed_eq (A.projAmbX hT r j k).continuous (A.projAmbX hT r k j).continuous
  have h2 : IsClosed {u : A.AmbX hT |
      ∀ r j k z, u r j k (slabMk z ⟨0, left_mem_Icc.2 hT.le⟩) = 0} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun r ↦ isClosed_iInter fun j ↦ isClosed_iInter fun k ↦
      isClosed_iInter fun z ↦ isClosed_eq (hev r j k _) continuous_const
  have h3 : IsClosed {u : A.AmbX hT |
      ∀ r j k z t, z ∉ tsupport (A.χ r) → u r j k (slabMk z t) = 0} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun r ↦ isClosed_iInter fun j ↦ isClosed_iInter fun k ↦
      isClosed_iInter fun z ↦ isClosed_iInter fun t ↦ isClosed_iInter fun _ ↦
        isClosed_eq (hev r j k _) continuous_const
  have h4 : IsClosed {u : A.AmbX hT |
      ∀ r s y, y ∈ A.U r → y ∈ A.U s → ∀ j k t,
        A.χ r (A.φ r y) * u s j k (slabMk (A.φ s y) t) =
        A.χ s (A.φ s y) * ∑ a : Fin A.n, ∑ c : Fin A.n,
          A.J r s (A.φ s y) a j * A.J r s (A.φ s y) c k *
            u r a c (slabMk (A.φ r y) t)} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun r ↦ isClosed_iInter fun s ↦ isClosed_iInter fun y ↦
      isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun j ↦
      isClosed_iInter fun k ↦ isClosed_iInter fun t ↦
        isClosed_eq (continuous_const.mul (hev s j k _))
          (continuous_const.mul (continuous_finsetSum _ fun a _ ↦
            continuous_finsetSum _ fun c _ ↦ continuous_const.mul (hev r a c _)))
  exact h1.inter (h2.inter (h3.inter h4))

theorem isClosed_tensorYSub {T : ℝ} (hT : 0 < T) :
    IsClosed (A.TensorYSub hT : Set (A.AmbY hT)) := by
  have hev (r : Fin A.N) (j k : Fin A.n)
      (p : slab (E := EuclideanSpace ℝ (Fin A.n)) 0 T) :
      Continuous (fun f : A.AmbY hT ↦ f r j k p) :=
    ((HolderSpace.evalCLM p).continuous.comp (A.projAmbY hT r j k).continuous).congr fun f ↦ by
      simp [HolderSpace.evalCLM_apply]
  have h1 : IsClosed {f : A.AmbY hT | ∀ r j k, f r j k = f r k j} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun r ↦ isClosed_iInter fun j ↦ isClosed_iInter fun k ↦
      isClosed_eq (A.projAmbY hT r j k).continuous (A.projAmbY hT r k j).continuous
  have h2 : IsClosed {f : A.AmbY hT |
      ∀ r j k z t, z ∉ tsupport (A.χ r) → f r j k (slabMk z t) = 0} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun r ↦ isClosed_iInter fun j ↦ isClosed_iInter fun k ↦
      isClosed_iInter fun z ↦ isClosed_iInter fun t ↦ isClosed_iInter fun _ ↦
        isClosed_eq (hev r j k _) continuous_const
  have h3 : IsClosed {f : A.AmbY hT |
      ∀ r s y, y ∈ A.U r → y ∈ A.U s → ∀ j k t,
        A.χ r (A.φ r y) * f s j k (slabMk (A.φ s y) t) =
        A.χ s (A.φ s y) * ∑ a : Fin A.n, ∑ c : Fin A.n,
          A.J r s (A.φ s y) a j * A.J r s (A.φ s y) c k *
            f r a c (slabMk (A.φ r y) t)} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun r ↦ isClosed_iInter fun s ↦ isClosed_iInter fun y ↦
      isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun j ↦
      isClosed_iInter fun k ↦ isClosed_iInter fun t ↦
        isClosed_eq (continuous_const.mul (hev s j k _))
          (continuous_const.mul (continuous_finsetSum _ fun a _ ↦
            continuous_finsetSum _ fun c _ ↦ continuous_const.mul (hev r a c _)))
  exact h1.inter (h2.inter h3)

/-- Banach space `X_T` of global `C^{2+α, 1+α/2}` symmetric `(0, 2)`-tensors with zero trace
at `t = 0`. -/
abbrev TensorX {T : ℝ} (hT : 0 < T) : Type _ := ↥(A.TensorXSub hT)

/-- Banach space `Y_T` of global `C^{α, α/2}` symmetric `(0, 2)`-tensors. -/
abbrev TensorY {T : ℝ} (hT : 0 < T) : Type _ := ↥(A.TensorYSub hT)

instance {T : ℝ} (hT : 0 < T) : CompleteSpace (A.TensorX hT) :=
  (A.isClosed_tensorXSub hT).completeSpace_coe

instance {T : ℝ} (hT : 0 < T) : CompleteSpace (A.TensorY hT) :=
  (A.isClosed_tensorYSub hT).completeSpace_coe

theorem TensorX.spatialTrace_zero {T : ℝ} {hT : 0 < T} (u : A.TensorX hT) (r : Fin A.N)
    (j k : Fin A.n) :
    ParabolicC2HolderSpace.spatialTraceL ⟨0, left_mem_Icc.2 hT.le⟩ (u.val r j k) = 0 := by
  ext z
  simpa [ParabolicC2HolderSpace.spatialTraceL_apply] using u.property.2.1 r j k z

theorem TensorX.symm {T : ℝ} {hT : 0 < T} (u : A.TensorX hT) (r : Fin A.N) (j k : Fin A.n) :
    u.val r j k = u.val r k j :=
  u.property.1 r j k

theorem TensorX.val_zero {T : ℝ} {hT : 0 < T} (u : A.TensorX hT) (r : Fin A.N) (j k : Fin A.n)
    (z : EuclideanSpace ℝ (Fin A.n)) :
    u.val r j k (slabMk z ⟨0, left_mem_Icc.2 hT.le⟩) = 0 :=
  u.property.2.1 r j k z

theorem TensorX.support {T : ℝ} {hT : 0 < T} (u : A.TensorX hT) (r : Fin A.N) (j k : Fin A.n)
    (z : EuclideanSpace ℝ (Fin A.n)) (t : Icc 0 T) (hz : z ∉ tsupport (A.χ r)) :
    u.val r j k (slabMk z t) = 0 :=
  u.property.2.2.1 r j k z t hz

theorem TensorX.compat {T : ℝ} {hT : 0 < T} (u : A.TensorX hT) {r s : Fin A.N} {y : M}
    (hr : y ∈ A.U r) (hs : y ∈ A.U s) (j k : Fin A.n) (t : Icc 0 T) :
    A.χ r (A.φ r y) * u.val s j k (slabMk (A.φ s y) t) =
      A.χ s (A.φ s y) * ∑ a : Fin A.n, ∑ c : Fin A.n,
        A.J r s (A.φ s y) a j * A.J r s (A.φ s y) c k *
          u.val r a c (slabMk (A.φ r y) t) :=
  u.property.2.2.2 r s y hr hs j k t

theorem TensorY.symm {T : ℝ} {hT : 0 < T} (f : A.TensorY hT) (r : Fin A.N) (j k : Fin A.n) :
    f.val r j k = f.val r k j :=
  f.property.1 r j k

theorem TensorY.support {T : ℝ} {hT : 0 < T} (f : A.TensorY hT) (r : Fin A.N) (j k : Fin A.n)
    (z : EuclideanSpace ℝ (Fin A.n)) (t : Icc 0 T) (hz : z ∉ tsupport (A.χ r)) :
    f.val r j k (slabMk z t) = 0 :=
  f.property.2.1 r j k z t hz

theorem TensorY.compat {T : ℝ} {hT : 0 < T} (f : A.TensorY hT) {r s : Fin A.N} {y : M}
    (hr : y ∈ A.U r) (hs : y ∈ A.U s) (j k : Fin A.n) (t : Icc 0 T) :
    A.χ r (A.φ r y) * f.val s j k (slabMk (A.φ s y) t) =
      A.χ s (A.φ s y) * ∑ a : Fin A.n, ∑ c : Fin A.n,
        A.J r s (A.φ s y) a j * A.J r s (A.φ s y) c k *
          f.val r a c (slabMk (A.φ r y) t) :=
  f.property.2.2 r s y hr hs j k t

/-! ### 6. Time-Uniform Pullback, Reconstruction (`recX`, `recY`), and Gluing (`glueX`, `glueY`) -/

/-- Smooth spatial pullback operator along `A.ΦExt r s` on `ParabolicC2HolderSpace`, chosen with
a `T`-uniform operator-norm bound. -/
def pullbackC2L {T : ℝ} (hT : 0 < T) (r s : Fin A.N) :
    ParabolicC2HolderSpace dtAlpha (EuclideanSpace ℝ (Fin A.n)) ℝ hT →L[ℝ]
      ParabolicC2HolderSpace dtAlpha (EuclideanSpace ℝ (Fin A.n)) ℝ hT :=
  Classical.choose ((Classical.choose_spec (ParabolicC2HolderSpace.exists_compSmoothSpatialL
    (α := dtAlpha) (F := ℝ) dtAlpha_le_one ((A.hΦ_cd r s).of_le (by simp))
    (A.hΦ_supp r s))).2 hT)

theorem pullbackC2L_apply {T : ℝ} (hT : 0 < T) (r s : Fin A.N)
    (u : ParabolicC2HolderSpace dtAlpha (EuclideanSpace ℝ (Fin A.n)) ℝ hT)
    (p : slab (E := EuclideanSpace ℝ (Fin A.n)) 0 T) :
    A.pullbackC2L hT r s u p = u (slabSpaceMap (A.ΦExt r s) p) :=
  (Classical.choose_spec ((Classical.choose_spec (ParabolicC2HolderSpace.exists_compSmoothSpatialL
    (α := dtAlpha) (F := ℝ) dtAlpha_le_one ((A.hΦ_cd r s).of_le (by simp))
    (A.hΦ_supp r s))).2 hT)).2 u p

theorem exists_norm_pullbackC2L_le (r s : Fin A.N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : ℝ} (hT : 0 < T), ‖A.pullbackC2L hT r s‖ ≤ C := by
  let hspec := Classical.choose_spec (ParabolicC2HolderSpace.exists_compSmoothSpatialL
    (α := dtAlpha) (F := ℝ) dtAlpha_le_one ((A.hΦ_cd r s).of_le (by simp)) (A.hΦ_supp r s))
  exact ⟨_, hspec.1, fun {T} hT ↦ (Classical.choose_spec (hspec.2 hT)).1⟩

/-- Smooth spatial pullback operator along `A.ΦExt r s` on `HolderSpace`. -/
def pullbackYL {T : ℝ} (_hT : 0 < T) (r s : Fin A.N) :
    HolderSpace dtAlpha (slab (E := EuclideanSpace ℝ (Fin A.n)) 0 T) ℝ →L[ℝ]
      HolderSpace dtAlpha (slab (E := EuclideanSpace ℝ (Fin A.n)) 0 T) ℝ :=
  HolderSpace.compLipschitzL _ (lipschitzWith_slabSpaceMap (Classical.choose_spec
    (ContDiff.lipschitzWith_of_hasCompactSupport (A.hΦ_supp r s)
      ((A.hΦ_cd r s).of_le (m := 1) (by simp)) (by simp))))

@[simp]
theorem pullbackYL_apply {T : ℝ} (hT : 0 < T) (r s : Fin A.N)
    (f : HolderSpace dtAlpha (slab (E := EuclideanSpace ℝ (Fin A.n)) 0 T) ℝ)
    (p : slab (E := EuclideanSpace ℝ (Fin A.n)) 0 T) :
    A.pullbackYL hT r s f p = f (slabSpaceMap (A.ΦExt r s) p) := by
  simp [pullbackYL]

theorem exists_norm_pullbackYL_le (r s : Fin A.N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : ℝ} (hT : 0 < T), ‖A.pullbackYL hT r s‖ ≤ C := by
  let K := Classical.choose (ContDiff.lipschitzWith_of_hasCompactSupport (A.hΦ_supp r s)
    ((A.hΦ_cd r s).of_le (m := 1) (by simp)) (by simp))
  have hK := Classical.choose_spec (ContDiff.lipschitzWith_of_hasCompactSupport (A.hΦ_supp r s)
    ((A.hΦ_cd r s).of_le (m := 1) (by simp)) (by simp))
  refine ⟨max 1 (((max K 1 : ℝ≥0) : ℝ) ^ (dtAlpha : ℝ)),
    by positivity, fun {T} hT ↦ ?_⟩
  exact HolderSpace.norm_compLipschitzL_le (lipschitzWith_slabSpaceMap hK)

/-- Component operator of `recX` for chart `s` and indices `(j, k)`. -/
def recXComp {T : ℝ} (hT : 0 < T) (s : Fin A.N) (j k : Fin A.n) :
    A.AmbX hT →L[ℝ] ParabolicC2HolderSpace dtAlpha (EuclideanSpace ℝ (Fin A.n)) ℝ hT :=
  ∑ r : Fin A.N, ∑ a : Fin A.n, ∑ c : Fin A.n,
    (mulSmoothC2L (hab := hT) dtAlpha_le_one (A.contDiff_weight s r a c j k)
      (A.hasCompactSupport_weight s r a c j k)).comp
      ((A.pullbackC2L hT r s).comp (A.projAmbX hT r a c))

/-- Reconstruction operator `recX : AmbX →L[ℝ] AmbX` assembling the un-cutoff chart tensor
`(recX u)_s^{jk} = ∑_r ∑_{a,c} weight_{sr}^{ac,jk} * (u_r^{ac} ∘ ΦExt r s)`. -/
def recX {T : ℝ} (hT : 0 < T) : A.AmbX hT →L[ℝ] A.AmbX hT :=
  ContinuousLinearMap.pi fun s ↦ ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.pi fun k ↦
    A.recXComp hT s j k

theorem recX_eq_sum {T : ℝ} (hT : 0 < T) (u : A.AmbX hT) (s : Fin A.N) (j k : Fin A.n) :
    A.recX hT u s j k = ∑ r : Fin A.N, ∑ a : Fin A.n, ∑ c : Fin A.n,
      mulSmoothC2L (hab := hT) dtAlpha_le_one (A.contDiff_weight s r a c j k)
        (A.hasCompactSupport_weight s r a c j k) (A.pullbackC2L hT r s (u r a c)) := by
  have hpi : A.recX hT u s j k = A.recXComp hT s j k u := by
    simp only [recX, ContinuousLinearMap.pi_apply]
  rw [hpi]
  unfold recXComp
  rw [FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, A.projAmbX_apply]

theorem recX_apply {T : ℝ} (hT : 0 < T) (u : A.AmbX hT) (s : Fin A.N) (j k : Fin A.n)
    (p : slab (E := EuclideanSpace ℝ (Fin A.n)) 0 T) :
    A.recX hT u s j k p = ∑ r : Fin A.N, ∑ a : Fin A.n, ∑ c : Fin A.n,
      A.weight s r a c j k (p : ParabolicSpaceTime _).space *
        u r a c (slabSpaceMap (A.ΦExt r s) p) := by
  have heval_sum {ι : Type} (t : Finset ι)
      (g : ι → ParabolicC2HolderSpace dtAlpha (EuclideanSpace ℝ (Fin A.n)) ℝ hT) :
      (∑ i ∈ t, g i) p = ∑ i ∈ t, g i p := by
    induction t using Finset.cons_induction with
    | empty => simp
    | cons x t hx ih =>
      rw [Finset.sum_cons, Finset.sum_cons, ParabolicC2HolderSpace.add_apply, ih]
  rw [A.recX_eq_sum, heval_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [heval_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [heval_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [mulSmoothC2L_apply, A.pullbackC2L_apply]

/-- Reconstruction operator `recY : AmbY →L[ℝ] AmbY` on Hölder tensors. -/
def recY {T : ℝ} (hT : 0 < T) : A.AmbY hT →L[ℝ] A.AmbY hT :=
  ContinuousLinearMap.pi fun s ↦ ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.pi fun k ↦
    ∑ r : Fin A.N, ∑ a : Fin A.n, ∑ c : Fin A.n,
      (ContinuousLinearMap.mul ℝ (HolderSpace dtAlpha
          (slab (E := EuclideanSpace ℝ (Fin A.n)) 0 T) ℝ)
        (HolderSpace.compSlabSpaceL (HolderSpace.ofCompactSupportContDiff dtAlpha_le_one
          ((A.contDiff_weight s r a c j k).of_le (m := 1) (by simp))
          (A.hasCompactSupport_weight s r a c j k)))).comp
        ((A.pullbackYL hT r s).comp (A.projAmbY hT r a c))

theorem recY_apply {T : ℝ} (hT : 0 < T) (f : A.AmbY hT) (s : Fin A.N) (j k : Fin A.n)
    (p : slab (E := EuclideanSpace ℝ (Fin A.n)) 0 T) :
    A.recY hT f s j k p = ∑ r : Fin A.N, ∑ a : Fin A.n, ∑ c : Fin A.n,
      A.weight s r a c j k (p : ParabolicSpaceTime _).space *
        f r a c (slabSpaceMap (A.ΦExt r s) p) := by
  have heval_sum {ι : Type} (t : Finset ι)
      (g : ι → HolderSpace dtAlpha (slab (E := EuclideanSpace ℝ (Fin A.n)) 0 T) ℝ) :
      (∑ i ∈ t, g i) p = ∑ i ∈ t, g i p := by
    simpa only [HolderSpace.evalA_apply] using map_sum (HolderSpace.evalA p) g t
  have hcomp : A.recY hT f s j k = ∑ r : Fin A.N, ∑ a : Fin A.n, ∑ c : Fin A.n,
      HolderSpace.compSlabSpaceL (HolderSpace.ofCompactSupportContDiff dtAlpha_le_one
        ((A.contDiff_weight s r a c j k).of_le (m := 1) (by simp))
        (A.hasCompactSupport_weight s r a c j k)) * A.pullbackYL hT r s (f r a c) := by
    change (∑ r : Fin A.N, ∑ a : Fin A.n, ∑ c : Fin A.n,
        (ContinuousLinearMap.mul ℝ (HolderSpace dtAlpha
            (slab (E := EuclideanSpace ℝ (Fin A.n)) 0 T) ℝ)
          (HolderSpace.compSlabSpaceL (HolderSpace.ofCompactSupportContDiff dtAlpha_le_one
            ((A.contDiff_weight s r a c j k).of_le (m := 1) (by simp))
            (A.hasCompactSupport_weight s r a c j k)))).comp
          ((A.pullbackYL hT r s).comp (A.projAmbY hT r a c))) f = _
    rw [FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, A.projAmbY_apply, ContinuousLinearMap.mul_apply']
  rw [hcomp, heval_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [heval_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [heval_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp [HolderSpace.mul_apply]

theorem exists_norm_recX_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : ℝ} (hT : 0 < T), ‖A.recX hT‖ ≤ C := by
  choose Cm hCm0 hCm using fun s r a c j k ↦
    exists_norm_mulSmoothC2L_le (α := dtAlpha) dtAlpha_le_one
      (A.contDiff_weight s r a c j k) (A.hasCompactSupport_weight s r a c j k)
  choose Cp hCp0 hCp using fun r s ↦ A.exists_norm_pullbackC2L_le r s
  let C : ℝ := ∑ s : Fin A.N, ∑ j : Fin A.n, ∑ k : Fin A.n,
    ∑ r : Fin A.N, ∑ a : Fin A.n, ∑ c : Fin A.n, Cm s r a c j k * Cp r s
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hCm0 _ _ _ _ _ _) (hCp0 _ _)
  have hproj {T : ℝ} (hT : 0 < T) (r : Fin A.N) (a c : Fin A.n) :
      ‖A.projAmbX hT r a c‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
    rw [one_mul, A.projAmbX_apply]
    exact ((norm_le_pi_norm (u r a) c).trans (norm_le_pi_norm (u r) a)).trans (norm_le_pi_norm u r)
  refine ⟨C, hC0, fun {T} hT ↦ opNorm_pi3_le (A.recXComp hT) hC0 fun s j k ↦ ?_⟩
  have hL_norm :
      ‖A.recXComp hT s j k‖ ≤
        ∑ r : Fin A.N, ∑ a : Fin A.n, ∑ c : Fin A.n, Cm s r a c j k * Cp r s := by
    unfold recXComp
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
    have h1 := ContinuousLinearMap.opNorm_comp_le
      (mulSmoothC2L (hab := hT) dtAlpha_le_one (A.contDiff_weight s r a c j k)
        (A.hasCompactSupport_weight s r a c j k))
      ((A.pullbackC2L hT r s).comp (A.projAmbX hT r a c))
    have h2 := ContinuousLinearMap.opNorm_comp_le (A.pullbackC2L hT r s) (A.projAmbX hT r a c)
    have h3 : ‖(A.pullbackC2L hT r s).comp (A.projAmbX hT r a c)‖ ≤ Cp r s :=
      h2.trans ((mul_le_mul (hCp r s hT) (hproj hT r a c) (norm_nonneg _) (hCp0 r s)).trans_eq
        (mul_one _))
    exact h1.trans (mul_le_mul (hCm s r a c j k hT) h3 (norm_nonneg _) (hCm0 s r a c j k))
  have hsum_le :
      ∑ r : Fin A.N, ∑ a : Fin A.n, ∑ c : Fin A.n, Cm s r a c j k * Cp r s ≤ C := by
    have hnn : ∀ s' j' k', 0 ≤ ∑ r : Fin A.N, ∑ a : Fin A.n, ∑ c : Fin A.n,
        Cm s' r a c j' k' * Cp r s' := fun _ _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (hCm0 _ _ _ _ _ _) (hCp0 _ _)
    exact (Finset.single_le_sum (fun k' _ ↦ hnn s j k') (Finset.mem_univ k)).trans <|
      (Finset.single_le_sum (fun j' _ ↦ Finset.sum_nonneg fun k' _ ↦ hnn s j' k')
        (Finset.mem_univ j)).trans <|
      Finset.single_le_sum (fun s' _ ↦ Finset.sum_nonneg fun j' _ ↦
        Finset.sum_nonneg fun k' _ ↦ hnn s' j' k') (Finset.mem_univ s)
  exact hL_norm.trans hsum_le

theorem exists_norm_recY_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : ℝ} (hT : 0 < T), ‖A.recY hT‖ ≤ C := by
  let wH (s r : Fin A.N) (a c j k : Fin A.n) :=
    HolderSpace.ofCompactSupportContDiff dtAlpha_le_one
      ((A.contDiff_weight s r a c j k).of_le (m := 1) (by simp))
      (A.hasCompactSupport_weight s r a c j k)
  choose Cp hCp0 hCp using fun r s ↦ A.exists_norm_pullbackYL_le r s
  let C : ℝ := ∑ s : Fin A.N, ∑ j : Fin A.n, ∑ k : Fin A.n,
    ∑ r : Fin A.N, ∑ a : Fin A.n, ∑ c : Fin A.n, ‖wH s r a c j k‖ * Cp r s
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (hCp0 _ _)
  refine ⟨C, hC0, fun {T} hT ↦ ContinuousLinearMap.opNorm_le_bound _ hC0 fun f ↦ ?_⟩
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hC0 (norm_nonneg f))]; intro s
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hC0 (norm_nonneg f))]; intro j
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hC0 (norm_nonneg f))]; intro k
  have hcomp_eq : A.recY hT f s j k = ∑ r : Fin A.N, ∑ a : Fin A.n, ∑ c : Fin A.n,
      HolderSpace.compSlabSpaceL (wH s r a c j k) * A.pullbackYL hT r s (f r a c) := by
    simp [recY, projAmbY, wH, sum_apply]
  have hcomp : ‖A.recY hT f s j k‖ ≤
      (∑ r : Fin A.N, ∑ a : Fin A.n, ∑ c : Fin A.n,
        ‖wH s r a c j k‖ * Cp r s) * ‖f‖ := by
    rw [hcomp_eq, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
    have hf_le : ‖f r a c‖ ≤ ‖f‖ :=
      ((norm_le_pi_norm (f r a) c).trans (norm_le_pi_norm (f r) a)).trans (norm_le_pi_norm f r)
    calc ‖HolderSpace.compSlabSpaceL (wH s r a c j k) * A.pullbackYL hT r s (f r a c)‖
        ≤ ‖HolderSpace.compSlabSpaceL (wH s r a c j k)‖ *
            ‖A.pullbackYL hT r s (f r a c)‖ :=
          norm_mul_le _ _
      _ ≤ ‖wH s r a c j k‖ * (Cp r s * ‖f r a c‖) :=
          mul_le_mul (HolderSpace.norm_compSlabSpaceL_apply_le_stationary _)
            (ContinuousLinearMap.le_of_opNorm_le _ (hCp r s hT) _) (norm_nonneg _) (norm_nonneg _)
      _ ≤ ‖wH s r a c j k‖ * (Cp r s * ‖f‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf_le (hCp0 _ _)) (norm_nonneg _)
      _ = ‖wH s r a c j k‖ * Cp r s * ‖f‖ := by ring
  have hnn : ∀ s' j' k', 0 ≤ ∑ r : Fin A.N, ∑ a : Fin A.n, ∑ c : Fin A.n,
      ‖wH s' r a c j' k'‖ * Cp r s' := fun _ _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (norm_nonneg _) (hCp0 _ _)
  have hsum_le : ∑ r : Fin A.N, ∑ a : Fin A.n, ∑ c : Fin A.n,
      ‖wH s r a c j k‖ * Cp r s ≤ C :=
    (Finset.single_le_sum (fun k' _ ↦ hnn s j k') (Finset.mem_univ k)).trans <|
    (Finset.single_le_sum (fun j' _ ↦ Finset.sum_nonneg fun k' _ ↦ hnn s j' k')
      (Finset.mem_univ j)).trans <|
    Finset.single_le_sum (fun s' _ ↦ Finset.sum_nonneg fun j' _ ↦
      Finset.sum_nonneg fun k' _ ↦ hnn s' j' k') (Finset.mem_univ s)
  exact hcomp.trans (mul_le_mul_of_nonneg_right hsum_le (norm_nonneg f))

/-- Pointwise evaluation of a weighted pullback sum `∑ r a c, weight * g(ΦExt)` at `z ∈ V s`,
collapsing to `ζ s z * ∑ r, ρ r y * ∑ a c, J * J * g(φ r y)` on `Kov s r`. -/
theorem sum_weight_apply {s : Fin A.N} {z : EuclideanSpace ℝ (Fin A.n)} (hz : z ∈ A.V s)
    (g : Fin A.N → Fin A.n → Fin A.n → EuclideanSpace ℝ (Fin A.n) → ℝ) (j k : Fin A.n) :
    (∑ r : Fin A.N, ∑ a : Fin A.n, ∑ c : Fin A.n,
        A.weight s r a c j k z * g r a c (A.ΦExt r s z)) =
      A.ζ s z * ∑ r : Fin A.N, A.ρ r (A.φInv s z) *
        (A.U r).indicator
          (fun _ ↦ ∑ a : Fin A.n, ∑ c : Fin A.n,
            A.J r s z a j * A.J r s z c k * g r a c (A.φ r (A.φInv s z)))
          (A.φInv s z) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases hK : z ∈ A.Kov s r
  · have hW : z ∈ A.W s r := A.Kov_subset_W s r hK
    have hyU : A.φInv s z ∈ A.U r := (A.mem_W_iff.mp hW).2
    have hΦ : A.ΦExt r s z = A.φ r (A.φInv s z) :=
      (A.ΦExt_eventuallyEq_of_mem_Kov hK).eq_of_nhds.trans (A.Φ_def r s z)
    simp only [A.weight_def, Set.indicator_of_mem hW, A.partWgt_def, Set.indicator_of_mem hz,
      Set.indicator_of_mem hyU, hΦ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    refine Finset.sum_congr rfl fun c _ ↦ by ring
  · have hw0 (a c : Fin A.n) : A.weight s r a c j k z = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h ↦ hK (A.tsupport_weight_subset_Kov s r a c j k h))
    have hω0 : A.ζ s z * A.ρ r (A.φInv s z) = 0 := by
      have := image_eq_zero_of_notMem_tsupport
        (fun h ↦ hK (A.tsupport_partWgt_subset_Kov s r h))
      simpa [A.partWgt_def, Set.indicator_of_mem hz] using this
    simp only [hw0, zero_mul, Finset.sum_const_zero]
    rw [← mul_assoc, hω0, zero_mul]

/-- Universal tensor overlap transformation for any weighted pullback sum at `y ∈ U s ∩ U m`
when `ζ s (φ s y) = 1` and `ζ m (φ m y) = 1`. -/
theorem sum_weight_overlap {s m : Fin A.N} {y : M} (hs : y ∈ A.U s) (hm : y ∈ A.U m)
    (hζs : A.ζ s (A.φ s y) = 1) (hζm : A.ζ m (A.φ m y) = 1)
    (g : Fin A.N → Fin A.n → Fin A.n → EuclideanSpace ℝ (Fin A.n) → ℝ) (j k : Fin A.n) :
    (∑ r : Fin A.N, ∑ a : Fin A.n, ∑ c : Fin A.n,
        A.weight s r a c j k (A.φ s y) * g r a c (A.ΦExt r s (A.φ s y))) =
      ∑ p : Fin A.n, ∑ q : Fin A.n,
        A.J m s (A.φ s y) p j * A.J m s (A.φ s y) q k *
          (∑ r : Fin A.N, ∑ a : Fin A.n, ∑ c : Fin A.n,
            A.weight m r a c p q (A.φ m y) * g r a c (A.ΦExt r m (A.φ m y))) := by
  rw [A.sum_weight_apply (A.φ_mem_V hs), A.φInv_φ hs, hζs, one_mul]
  simp_rw [A.sum_weight_apply (A.φ_mem_V hm), A.φInv_φ hm, hζm, one_mul]
  calc ∑ r : Fin A.N, A.ρ r y * (A.U r).indicator
          (fun _ ↦ ∑ a, ∑ c, A.J r s (A.φ s y) a j * A.J r s (A.φ s y) c k *
            g r a c (A.φ r y)) y
      = ∑ r : Fin A.N, A.ρ r y * (A.U r).indicator
          (fun _ ↦ ∑ p, ∑ q, A.J m s (A.φ s y) p j * A.J m s (A.φ s y) q k *
            ∑ a, ∑ c, A.J r m (A.φ m y) a p * A.J r m (A.φ m y) c q *
              g r a c (A.φ r y)) y := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        congr 1
        by_cases hr : y ∈ A.U r
        · simp only [Set.indicator_of_mem hr]
          simp_rw [A.J_cocycle hs hm hr]
          have hexp (a c : Fin A.n) :
              (∑ p, A.J r m (A.φ m y) a p * A.J m s (A.φ s y) p j) *
                (∑ q, A.J r m (A.φ m y) c q * A.J m s (A.φ s y) q k) * g r a c (A.φ r y) =
              ∑ p, ∑ q, A.J m s (A.φ s y) p j * A.J m s (A.φ s y) q k *
                (A.J r m (A.φ m y) a p * A.J r m (A.φ m y) c q * g r a c (A.φ r y)) := by
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun q _ ↦ by ring
          simp_rw [hexp]
          conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum]
        · simp [Set.indicator_of_notMem hr]
    _ = ∑ p : Fin A.n, ∑ q : Fin A.n, A.J m s (A.φ s y) p j * A.J m s (A.φ s y) q k *
          ∑ r : Fin A.N, A.ρ r y * (A.U r).indicator
            (fun _ ↦ ∑ a, ∑ c, A.J r m (A.φ m y) a p * A.J r m (A.φ m y) c q *
              g r a c (A.φ r y)) y := by
        have hstep (r : Fin A.N) :
            A.ρ r y * (A.U r).indicator
              (fun _ ↦ ∑ p, ∑ q, A.J m s (A.φ s y) p j * A.J m s (A.φ s y) q k *
                ∑ a, ∑ c, A.J r m (A.φ m y) a p * A.J r m (A.φ m y) c q *
                  g r a c (A.φ r y)) y =
            ∑ p, ∑ q, A.J m s (A.φ s y) p j * A.J m s (A.φ s y) q k *
              (A.ρ r y * (A.U r).indicator
                (fun _ ↦ ∑ a, ∑ c, A.J r m (A.φ m y) a p * A.J r m (A.φ m y) c q *
                  g r a c (A.φ r y)) y) := by
          by_cases hr : y ∈ A.U r
          · rw [Set.indicator_of_mem hr, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            rw [Set.indicator_of_mem hr]
            ring
          · simp [Set.indicator_of_notMem hr]
        simp_rw [hstep]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [Finset.mul_sum]

/-- `χ_s * recX u s j k = u s j k` for every `u ∈ TensorX`. -/
theorem χ_mul_recX_eq {T : ℝ} (hT : 0 < T) (u : A.TensorX hT) (s : Fin A.N) (j k : Fin A.n)
    (p : slab (E := EuclideanSpace ℝ (Fin A.n)) 0 T) :
    A.χ s (p : ParabolicSpaceTime _).space * A.recX hT u.val s j k p = u.val s j k p := by
  obtain ⟨z, t, rfl⟩ : ∃ z t, slabMk z t = p := ⟨_, _, slabMk_space_slabTime p⟩
  simp only [space_slabMk]
  by_cases hzχ : z ∈ tsupport (A.χ s)
  · have hzV : z ∈ A.V s := A.mem_V_of_mem_tsupport_χ hzχ
    have hζ1 : A.ζ s z = 1 := A.ζ_eq_one_of_mem_tsupport_χ hzχ
    let y := A.φInv s z
    have hys : y ∈ A.U s := A.φInv_mem_U hzV
    have hφy : A.φ s y = z := A.φ_φInv hzV
    rw [A.recX_apply]
    simp only [space_slabMk, slabSpaceMap_slabMk]
    rw [A.sum_weight_apply hzV (fun r a c w ↦ u.val r a c (slabMk w t)) j k, hζ1, one_mul,
      Finset.mul_sum]
    have hterm (r : Fin A.N) :
        A.χ s z * (A.ρ r y * (A.U r).indicator
          (fun _ ↦ ∑ a, ∑ c, A.J r s z a j * A.J r s z c k *
            u.val r a c (slabMk (A.φ r y) t)) y) =
        A.ρ r y * u.val s j k (slabMk z t) := by
      by_cases hyρ : y ∈ tsupport (A.ρ r)
      · have hyr : y ∈ A.U r := A.mem_U_of_mem_tsupport_ρ hyρ
        have hχr1 : A.χ r (A.φ r y) = 1 :=
          A.χ_eq_one_of_mem_K₀ (A.φ_mem_K₀_of_mem_tsupport_ρ hyρ)
        simp only [Set.indicator_of_mem hyr]
        have hcomp := u.property.2.2.2 r s y hyr hys j k t
        rw [hχr1, one_mul, hφy] at hcomp
        rw [mul_left_comm, ← hcomp]
      · have hρ0 : A.ρ r y = 0 := image_eq_zero_of_notMem_tsupport hyρ
        rw [hρ0, zero_mul, mul_zero, zero_mul]
    rw [Finset.sum_congr rfl fun r _ ↦ hterm r, ← Finset.sum_mul]
    have hsum1 : ∑ r : Fin A.N, A.ρ r y = 1 := by
      have := A.ρ.sum_eq_one (mem_univ y)
      rwa [finsum_eq_sum_of_fintype] at this
    rw [hsum1, one_mul]
  · rw [image_eq_zero_of_notMem_tsupport hzχ, zero_mul, u.property.2.2.1 s j k z t hzχ]

/-- `χ_s * recY f s j k = f s j k` for every `f ∈ TensorY`. -/
theorem χ_mul_recY_eq {T : ℝ} (hT : 0 < T) (f : A.TensorY hT) (s : Fin A.N) (j k : Fin A.n)
    (p : slab (E := EuclideanSpace ℝ (Fin A.n)) 0 T) :
    A.χ s (p : ParabolicSpaceTime _).space * A.recY hT f.val s j k p = f.val s j k p := by
  obtain ⟨z, t, rfl⟩ : ∃ z t, slabMk z t = p := ⟨_, _, slabMk_space_slabTime p⟩
  simp only [space_slabMk]
  by_cases hzχ : z ∈ tsupport (A.χ s)
  · have hzV : z ∈ A.V s := A.mem_V_of_mem_tsupport_χ hzχ
    have hζ1 : A.ζ s z = 1 := A.ζ_eq_one_of_mem_tsupport_χ hzχ
    let y := A.φInv s z
    have hys : y ∈ A.U s := A.φInv_mem_U hzV
    have hφy : A.φ s y = z := A.φ_φInv hzV
    rw [A.recY_apply]
    simp only [space_slabMk, slabSpaceMap_slabMk]
    rw [A.sum_weight_apply hzV (fun r a c w ↦ f.val r a c (slabMk w t)) j k, hζ1, one_mul,
      Finset.mul_sum]
    have hterm (r : Fin A.N) :
        A.χ s z * (A.ρ r y * (A.U r).indicator
          (fun _ ↦ ∑ a, ∑ c, A.J r s z a j * A.J r s z c k *
            f.val r a c (slabMk (A.φ r y) t)) y) =
        A.ρ r y * f.val s j k (slabMk z t) := by
      by_cases hyρ : y ∈ tsupport (A.ρ r)
      · have hyr : y ∈ A.U r := A.mem_U_of_mem_tsupport_ρ hyρ
        have hχr1 : A.χ r (A.φ r y) = 1 :=
          A.χ_eq_one_of_mem_K₀ (A.φ_mem_K₀_of_mem_tsupport_ρ hyρ)
        simp only [Set.indicator_of_mem hyr]
        have hcomp := f.property.2.2 r s y hyr hys j k t
        rw [hχr1, one_mul, hφy] at hcomp
        rw [mul_left_comm, ← hcomp]
      · have hρ0 : A.ρ r y = 0 := image_eq_zero_of_notMem_tsupport hyρ
        rw [hρ0, zero_mul, mul_zero, zero_mul]
    rw [Finset.sum_congr rfl fun r _ ↦ hterm r, ← Finset.sum_mul]
    have hsum1 : ∑ r : Fin A.N, A.ρ r y = 1 := by
      have := A.ρ.sum_eq_one (mem_univ y)
      rwa [finsum_eq_sum_of_fintype] at this
    rw [hsum1, one_mul]
  · rw [image_eq_zero_of_notMem_tsupport hzχ, zero_mul, f.property.2.1 s j k z t hzχ]

/-- Raw re-gluing operator `AmbX →L[ℝ] AmbX` multiplying `recX` by `χ_s`. -/
def glueXRaw {T : ℝ} (hT : 0 < T) : A.AmbX hT →L[ℝ] A.AmbX hT :=
  (ContinuousLinearMap.pi fun s ↦ ContinuousLinearMap.pi fun j ↦
    ContinuousLinearMap.pi fun k ↦
      (mulSmoothC2L (hab := hT) dtAlpha_le_one (A.hχ_cd s) (A.hχ_supp s)).comp
        (A.projAmbX hT s j k)).comp (A.recX hT)

theorem glueXRaw_apply {T : ℝ} (hT : 0 < T) (v : A.AmbX hT) (s : Fin A.N) (j k : Fin A.n)
    (p : slab (E := EuclideanSpace ℝ (Fin A.n)) 0 T) :
    A.glueXRaw hT v s j k p = A.χ s (p : ParabolicSpaceTime _).space * A.recX hT v s j k p := by
  simp [glueXRaw]

theorem glueXRaw_eq_self {T : ℝ} (hT : 0 < T) (u : A.TensorX hT) :
    A.glueXRaw hT u.val = u.val := by
  funext s j k
  ext p
  rw [A.glueXRaw_apply, A.χ_mul_recX_eq]

theorem glueXRaw_mem_tensorXSub {T : ℝ} (hT : 0 < T) {v : A.AmbX hT}
    (hsym : ∀ r j k, v r j k = v r k j)
    (h0 : ∀ r j k z, v r j k (slabMk z ⟨0, left_mem_Icc.2 hT.le⟩) = 0) :
    A.glueXRaw hT v ∈ A.TensorXSub hT := by
  refine ⟨fun s j k ↦ ?_, fun s j k z ↦ ?_, fun s j k z t hz ↦ ?_,
    fun r s y hr hs j k t ↦ ?_⟩
  · ext p
    rw [A.glueXRaw_apply, A.glueXRaw_apply, A.recX_apply, A.recX_apply]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    rw [A.weight_symm, hsym m c a]
  · rw [A.glueXRaw_apply, A.recX_apply]
    simp [slabSpaceMap_slabMk, h0]
  · rw [A.glueXRaw_apply, space_slabMk, image_eq_zero_of_notMem_tsupport hz, zero_mul]
  · by_cases hχ0 : A.χ r (A.φ r y) = 0 ∨ A.χ s (A.φ s y) = 0
    · rcases hχ0 with hr0 | hs0
      · simp [A.glueXRaw_apply, hr0]
      · simp [A.glueXRaw_apply, hs0]
    · rcases not_or.mp hχ0 with ⟨hχr_ne, hχs_ne⟩
      have hζr : A.ζ r (A.φ r y) = 1 :=
        A.ζ_eq_one_of_mem_tsupport_χ (subset_tsupport _ hχr_ne)
      have hζs : A.ζ s (A.φ s y) = 1 :=
        A.ζ_eq_one_of_mem_tsupport_χ (subset_tsupport _ hχs_ne)
      simp only [A.glueXRaw_apply, space_slabMk, A.recX_apply, slabSpaceMap_slabMk]
      rw [A.sum_weight_overlap hs hr hζs hζr (fun m a c w ↦ v m a c (slabMk w t)) j k,
        mul_left_comm]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ by ring

/-- Raw re-gluing operator `AmbY →L[ℝ] AmbY` multiplying `recY` by `χ_s`. -/
def glueYRaw {T : ℝ} (hT : 0 < T) : A.AmbY hT →L[ℝ] A.AmbY hT :=
  (ContinuousLinearMap.pi fun s ↦ ContinuousLinearMap.pi fun j ↦
    ContinuousLinearMap.pi fun k ↦
      (ContinuousLinearMap.mul ℝ (HolderSpace dtAlpha
          (slab (E := EuclideanSpace ℝ (Fin A.n)) 0 T) ℝ)
        (HolderSpace.compSlabSpaceL (HolderSpace.ofCompactSupportContDiff dtAlpha_le_one
          ((A.hχ_cd s).of_le (m := 1) (by simp)) (A.hχ_supp s)))).comp
        (A.projAmbY hT s j k)).comp (A.recY hT)

theorem glueYRaw_apply {T : ℝ} (hT : 0 < T) (f : A.AmbY hT) (s : Fin A.N) (j k : Fin A.n)
    (p : slab (E := EuclideanSpace ℝ (Fin A.n)) 0 T) :
    A.glueYRaw hT f s j k p = A.χ s (p : ParabolicSpaceTime _).space * A.recY hT f s j k p := by
  simp [glueYRaw, HolderSpace.mul_apply]

theorem glueYRaw_eq_self {T : ℝ} (hT : 0 < T) (f : A.TensorY hT) :
    A.glueYRaw hT f.val = f.val := by
  funext s j k
  ext p
  rw [A.glueYRaw_apply, A.χ_mul_recY_eq]

theorem glueYRaw_mem_tensorYSub {T : ℝ} (hT : 0 < T) {f : A.AmbY hT}
    (hsym : ∀ r j k, f r j k = f r k j) :
    A.glueYRaw hT f ∈ A.TensorYSub hT := by
  refine ⟨fun s j k ↦ ?_, fun s j k z t hz ↦ ?_, fun r s y hr hs j k t ↦ ?_⟩
  · ext p
    rw [A.glueYRaw_apply, A.glueYRaw_apply, A.recY_apply, A.recY_apply]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    rw [A.weight_symm, hsym m c a]
  · rw [A.glueYRaw_apply, space_slabMk, image_eq_zero_of_notMem_tsupport hz, zero_mul]
  · by_cases hχ0 : A.χ r (A.φ r y) = 0 ∨ A.χ s (A.φ s y) = 0
    · rcases hχ0 with hr0 | hs0
      · simp [A.glueYRaw_apply, hr0]
      · simp [A.glueYRaw_apply, hs0]
    · rcases not_or.mp hχ0 with ⟨hχr_ne, hχs_ne⟩
      have hζr : A.ζ r (A.φ r y) = 1 :=
        A.ζ_eq_one_of_mem_tsupport_χ (subset_tsupport _ hχr_ne)
      have hζs : A.ζ s (A.φ s y) = 1 :=
        A.ζ_eq_one_of_mem_tsupport_χ (subset_tsupport _ hχs_ne)
      simp only [A.glueYRaw_apply, space_slabMk, A.recY_apply, slabSpaceMap_slabMk]
      rw [A.sum_weight_overlap hs hr hζs hζr (fun m a c w ↦ f m a c (slabMk w t)) j k,
        mul_left_comm]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ by ring

/-- On `ζ r ⁻¹' {1}`, reconstructing `glueXRaw v` recovers `recX v` verbatim. -/
theorem recX_glueXRaw_eq_of_ζ_eq_one {T : ℝ} (hT : 0 < T) (v : A.AmbX hT) {r : Fin A.N}
    {z : EuclideanSpace ℝ (Fin A.n)} (hz : z ∈ A.V r) (hζ : A.ζ r z = 1)
    (a c : Fin A.n) (t : Icc 0 T) :
    A.recX hT (A.glueXRaw hT v) r a c (slabMk z t) = A.recX hT v r a c (slabMk z t) := by
  let y := A.φInv r z
  have hyr : y ∈ A.U r := A.φInv_mem_U hz
  have hφy : A.φ r y = z := A.φ_φInv hz
  rw [A.recX_apply, A.recX_apply]
  simp only [space_slabMk, slabSpaceMap_slabMk]
  rw [A.sum_weight_apply hz (fun m p q w ↦ A.glueXRaw hT v m p q (slabMk w t)) a c, hζ, one_mul]
  have hterm (m : Fin A.N) :
      A.ρ m y * (A.U m).indicator
        (fun _ ↦ ∑ p, ∑ q, A.J m r z p a * A.J m r z q c *
          A.glueXRaw hT v m p q (slabMk (A.φ m y) t)) y =
      A.ρ m y * (∑ l, ∑ α, ∑ β, A.weight r l α β a c z *
        v l α β (slabMk (A.ΦExt l r z) t)) := by
    by_cases hym : y ∈ tsupport (A.ρ m)
    · have hyUm : y ∈ A.U m := A.mem_U_of_mem_tsupport_ρ hym
      have hK0 : A.φ m y ∈ A.K₀ m := A.φ_mem_K₀_of_mem_tsupport_ρ hym
      have hχm : A.χ m (A.φ m y) = 1 := A.χ_eq_one_of_mem_K₀ hK0
      have hζm : A.ζ m (A.φ m y) = 1 := A.ζ_eq_one_of_mem_K₀ hK0
      simp only [Set.indicator_of_mem hyUm]
      congr 1
      have hgs (p q : Fin A.n) :
          A.glueXRaw hT v m p q (slabMk (A.φ m y) t) =
            ∑ l, ∑ α, ∑ β, A.weight m l α β p q (A.φ m y) *
              v l α β (slabMk (A.ΦExt l m (A.φ m y)) t) := by
        rw [A.glueXRaw_apply, space_slabMk, hχm, one_mul, A.recX_apply]
        simp [space_slabMk, slabSpaceMap_slabMk]
      simp_rw [hgs, ← hφy]
      exact (A.sum_weight_overlap hyr hyUm (by rwa [hφy]) hζm
        (fun l α β w ↦ v l α β (slabMk w t)) a c).symm
    · have hρ0 : A.ρ m y = 0 := image_eq_zero_of_notMem_tsupport hym
      rw [hρ0, zero_mul, zero_mul]
  rw [Finset.sum_congr rfl fun m _ ↦ hterm m, ← Finset.sum_mul]
  have hsum1 : ∑ m : Fin A.N, A.ρ m y = 1 := by
    have := A.ρ.sum_eq_one (mem_univ y)
    rwa [finsum_eq_sum_of_fintype] at this
  rw [hsum1, one_mul]

/-- Re-gluing `recY f` for any `f ∈ TensorY` recovers `f` verbatim. -/
theorem glueYRaw_recY_eq {T : ℝ} (hT : 0 < T) (f : A.TensorY hT) :
    A.glueYRaw hT (A.recY hT f.val) = f.val := by
  funext s j k
  ext p
  obtain ⟨z, t, rfl⟩ : ∃ z t, slabMk z t = p := ⟨_, _, slabMk_space_slabTime p⟩
  rw [A.glueYRaw_apply, space_slabMk]
  by_cases hzχ : z ∈ tsupport (A.χ s)
  · have hzV : z ∈ A.V s := A.mem_V_of_mem_tsupport_χ hzχ
    have hrec_eq : A.recY hT (A.recY hT f.val) s j k (slabMk z t) =
        A.recY hT f.val s j k (slabMk z t) := by
      rw [A.recY_apply, A.recY_apply]
      simp only [space_slabMk, slabSpaceMap_slabMk]
      rw [A.sum_weight_apply hzV (fun m a c w ↦ A.recY hT f.val m a c (slabMk w t)) j k,
        A.sum_weight_apply hzV (fun m a c w ↦ f.val m a c (slabMk w t)) j k]
      congr 1
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      by_cases hym : A.φInv s z ∈ tsupport (A.ρ m)
      · have hyUm : A.φInv s z ∈ A.U m := A.mem_U_of_mem_tsupport_ρ hym
        have hχm : A.χ m (A.φ m (A.φInv s z)) = 1 :=
          A.χ_eq_one_of_mem_K₀ (A.φ_mem_K₀_of_mem_tsupport_ρ hym)
        rw [Set.indicator_of_mem hyUm, Set.indicator_of_mem hyUm]
        congr 1
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
        have h1 := A.χ_mul_recY_eq hT f m a c (slabMk (A.φ m (A.φInv s z)) t)
        rw [space_slabMk, hχm, one_mul] at h1
        rw [h1]
      · rw [image_eq_zero_of_notMem_tsupport hym, zero_mul, zero_mul]
    rw [hrec_eq]
    simpa [space_slabMk] using A.χ_mul_recY_eq hT f s j k (slabMk z t)
  · rw [image_eq_zero_of_notMem_tsupport hzχ, zero_mul, f.property.2.1 s j k z t hzχ]

/-- `glueYRaw` depends on `f m a c` only through values at spatial points in `K₀ m`. -/
theorem glueYRaw_congr_on_K₀ {T : ℝ} (hT : 0 < T) {f₁ f₂ : A.AmbY hT}
    (h : ∀ m a c z, z ∈ A.K₀ m → ∀ t : Icc 0 T,
      f₁ m a c (slabMk z t) = f₂ m a c (slabMk z t)) :
    A.glueYRaw hT f₁ = A.glueYRaw hT f₂ := by
  funext s j k
  ext p
  obtain ⟨z, t, rfl⟩ : ∃ z t, slabMk z t = p := ⟨_, _, slabMk_space_slabTime p⟩
  rw [A.glueYRaw_apply, A.glueYRaw_apply, space_slabMk]
  by_cases hzχ : z ∈ tsupport (A.χ s)
  · have hzV : z ∈ A.V s := A.mem_V_of_mem_tsupport_χ hzχ
    congr 1
    rw [A.recY_apply, A.recY_apply]
    simp only [space_slabMk, slabSpaceMap_slabMk]
    rw [A.sum_weight_apply hzV (fun m a c w ↦ f₁ m a c (slabMk w t)) j k,
      A.sum_weight_apply hzV (fun m a c w ↦ f₂ m a c (slabMk w t)) j k]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hym : A.φInv s z ∈ tsupport (A.ρ m)
    · have hyUm : A.φInv s z ∈ A.U m := A.mem_U_of_mem_tsupport_ρ hym
      have hK0 : A.φ m (A.φInv s z) ∈ A.K₀ m := A.φ_mem_K₀_of_mem_tsupport_ρ hym
      rw [Set.indicator_of_mem hyUm, Set.indicator_of_mem hyUm]
      congr 1
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
      rw [h m a c _ hK0 t]
    · rw [image_eq_zero_of_notMem_tsupport hym, zero_mul, zero_mul]
  · rw [image_eq_zero_of_notMem_tsupport hzχ, zero_mul, zero_mul]

theorem exists_norm_glueXRaw_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : ℝ} (hT : 0 < T), ‖A.glueXRaw hT‖ ≤ C := by
  choose Cχ hCχ0 hCχ using fun s ↦
    exists_norm_mulSmoothC2L_le (α := dtAlpha) dtAlpha_le_one (A.hχ_cd s) (A.hχ_supp s)
  obtain ⟨Crec, hCrec0, hCrec⟩ := A.exists_norm_recX_le
  let C_m : ℝ := ∑ s : Fin A.N, Cχ s
  have hCm0 : 0 ≤ C_m := Finset.sum_nonneg fun s _ ↦ hCχ0 s
  refine ⟨C_m * Crec, mul_nonneg hCm0 hCrec0, fun {T} hT ↦ ?_⟩
  let M : A.AmbX hT →L[ℝ] A.AmbX hT :=
    ContinuousLinearMap.pi fun s ↦ ContinuousLinearMap.pi fun j ↦
      ContinuousLinearMap.pi fun k ↦
        (mulSmoothC2L (hab := hT) dtAlpha_le_one (A.hχ_cd s) (A.hχ_supp s)).comp
          (A.projAmbX hT s j k)
  have hM_norm : ‖M‖ ≤ C_m := by
    refine opNorm_pi3_le (fun s j k ↦
      (mulSmoothC2L (hab := hT) dtAlpha_le_one (A.hχ_cd s) (A.hχ_supp s)).comp
        (A.projAmbX hT s j k)) hCm0 fun s j k ↦ ?_
    have hproj : ‖A.projAmbX hT s j k‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ ?_
      rw [one_mul, A.projAmbX_apply]
      exact ((norm_le_pi_norm (w s j) k).trans (norm_le_pi_norm (w s) j)).trans
        (norm_le_pi_norm w s)
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
      (mul_le_mul (hCχ s hT) hproj (norm_nonneg _) (hCχ0 s)).trans <|
        (mul_one _).le.trans (Finset.single_le_sum (fun s' _ ↦ hCχ0 s') (Finset.mem_univ s))
  have hcomp : A.glueXRaw hT = M.comp (A.recX hT) := rfl
  rw [hcomp]
  exact (ContinuousLinearMap.opNorm_comp_le M (A.recX hT)).trans
    (mul_le_mul hM_norm (hCrec hT) (norm_nonneg _) hCm0)

theorem exists_norm_glueYRaw_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : ℝ} (hT : 0 < T), ‖A.glueYRaw hT‖ ≤ C := by
  let χH (s : Fin A.N) :=
    HolderSpace.ofCompactSupportContDiff dtAlpha_le_one ((A.hχ_cd s).of_le (m := 1) (by simp))
      (A.hχ_supp s)
  obtain ⟨Crec, hCrec0, hCrec⟩ := A.exists_norm_recY_le
  let C_m : ℝ := ∑ s : Fin A.N, ‖χH s‖
  have hCm0 : 0 ≤ C_m := Finset.sum_nonneg fun s _ ↦ norm_nonneg _
  refine ⟨C_m * Crec, mul_nonneg hCm0 hCrec0, fun {T} hT ↦ ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hCm0 hCrec0) fun f ↦ ?_
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg hCm0 hCrec0) (norm_nonneg f))]; intro s
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg hCm0 hCrec0) (norm_nonneg f))]; intro j
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg hCm0 hCrec0) (norm_nonneg f))]; intro k
  have hrec_le : ‖A.recY hT f s j k‖ ≤ Crec * ‖f‖ :=
    (((norm_le_pi_norm (A.recY hT f s j) k).trans (norm_le_pi_norm (A.recY hT f s) j)).trans
      (norm_le_pi_norm (A.recY hT f) s)).trans
      ((A.recY hT).le_of_opNorm_le (hCrec hT) f)
  have hχ_le : ‖χH s‖ ≤ C_m :=
    Finset.single_le_sum (fun s' _ ↦ norm_nonneg _) (Finset.mem_univ s)
  have heq : A.glueYRaw hT f s j k = HolderSpace.compSlabSpaceL (χH s) * A.recY hT f s j k := by
    simp [glueYRaw, χH]
  rw [heq]
  calc ‖HolderSpace.compSlabSpaceL (χH s) * A.recY hT f s j k‖
      ≤ ‖HolderSpace.compSlabSpaceL (χH s)‖ * ‖A.recY hT f s j k‖ := norm_mul_le _ _
    _ ≤ ‖χH s‖ * ‖A.recY hT f s j k‖ :=
        mul_le_mul_of_nonneg_right (HolderSpace.norm_compSlabSpaceL_apply_le_stationary _)
          (norm_nonneg _)
    _ ≤ C_m * (Crec * ‖f‖) := mul_le_mul hχ_le hrec_le (norm_nonneg _) hCm0
    _ = C_m * Crec * ‖f‖ := by ring

end TensorSpaces

end DeTurckAtlas

end TensorSpacesSection

end TauCeti.Manifold
